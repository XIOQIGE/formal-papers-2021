module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitava Bhattacharya, Aloysius Godinho,
   Pritam Majumder, Navin Singhi, "Reconstruction of hypergraphs from line graphs and degree
   sequences", arXiv:2104.14863, https://arxiv.org/abs/2104.14863. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Hypergraph.Uniform
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Combinatorics.Network.Rounding

/-!
# Constant Degree Sequences of Uniform Hypergraphs

This module formalizes Section 3 of Bhattacharya, Godinho, Majumder, and Singhi on regular
$k$-uniform hypergraphs via Baranyai-type generalized partitions and network flow rounding.

## Main declarations

- `Papers.arxiv_2104_14863.baranyai_generalized_partition_prefix`: inductive prefix theorem
  producing $M = k \binom{N}{k} / \mathrm{lcm}(N, k)$ multisets of subsets of $[\ell]$ for
  $0 \le \ell \le N$, each of size $\mathrm{lcm}(N, k) / k$ and covering each vertex in $[\ell]$
  exactly $\mathrm{lcm}(N, k) / N$ times, with total multiplicity $\binom{N - \ell}{k - |T|}$ for
  each $T \subseteq [\ell]$.
- `Papers.arxiv_2104_14863.baranyai_generalized_partition`: the $\ell = N$ specialization
  partitioning $\binom{[N]}{k}$ into $M$ regular $(L / k)$-collections of $k$-subsets.
- `Papers.arxiv_2104_14863.exists_regular_uniform_multiHypergraph_iff`: characterization
  $k \mid dN$ for $d$-regular $k$-uniform multi-hypergraphs on $N$ vertices.
- `Papers.arxiv_2104_14863.exists_regular_uniform_hypergraph_iff`: characterization
  $k \mid dN \land d \le \binom{N - 1}{k - 1}$ for simple $d$-regular $k$-uniform hypergraphs on
  $N$ vertices, together with `regular_uniform_multi_vs_simple_sharpness` separating the multi-
  and simple-hypergraph regimes.

## Source correspondence

- `main.tex` (arXiv:2104.14863):
  - Section 3 (``): `baranyai_generalized_partition_prefix`,
    `baranyai_generalized_partition`.
  - Section 3 (``):
    `exists_regular_uniform_multiHypergraph_iff`, `exists_regular_uniform_hypergraph_iff`.

## Formalization Notes

None (routine boundary assumptions `1 ≤ k`, `2 ≤ k`, `k ≤ N`, and the simple-versus-multi
hypergraph distinction for `d > (N - 1).choose (k - 1)` are made explicit in the signatures).
-/

public section

open scoped Finset

namespace Papers.arxiv_2104_14863

/-! ### Arithmetic and binomial divisibility lemmas -/

section Arithmetic

private lemma mul_choose_eq_mul_choose_pred {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    k * N.choose k = N * (N - 1).choose (k - 1) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' (hk.trans hkN)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel, Nat.mul_comm] using
    (Nat.add_one_mul_choose_eq N' k').symm

private lemma lcm_pos {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) : 0 < Nat.lcm N k :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

private lemma dvd_lcm_left (N k : ℕ) : N ∣ Nat.lcm N k :=
  Nat.dvd_lcm_left N k

private lemma dvd_lcm_right (N k : ℕ) : k ∣ Nat.lcm N k :=
  Nat.dvd_lcm_right N k

/-- For `1 ≤ k ≤ N`, `Nat.lcm N k` divides `k * N.choose k`. -/
lemma lcm_dvd_mul_choose {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    Nat.lcm N k ∣ k * N.choose k := by
  refine Nat.lcm_dvd ?_ (dvd_mul_right k _)
  rw [mul_choose_eq_mul_choose_pred hk hkN]
  exact dvd_mul_right N _

/-- For `1 ≤ k ≤ N`, `M = k * N.choose k / Nat.lcm N k` is strictly positive. -/
lemma mul_choose_div_lcm_pos {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    0 < k * N.choose k / Nat.lcm N k := by
  have hdvd := lcm_dvd_mul_choose hk hkN
  have hpos : 0 < k * N.choose k := Nat.mul_pos hk (Nat.choose_pos hkN)
  exact Nat.div_pos (Nat.le_of_dvd hpos hdvd) (lcm_pos hk hkN)

/-- Product identity `M * (L / k) = N.choose k` for `L = Nat.lcm N k` and
`M = k * N.choose k / L`. -/
lemma mul_lcm_div_right_eq_choose {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (k * N.choose k / Nat.lcm N k) * (Nat.lcm N k / k) = N.choose k := by
  have hdvd := lcm_dvd_mul_choose hk hkN
  have hkL : k ∣ Nat.lcm N k := Nat.dvd_lcm_right N k
  apply Nat.eq_of_mul_eq_mul_left hk
  calc
    k * ((k * N.choose k / Nat.lcm N k) * (Nat.lcm N k / k))
        = (k * N.choose k / Nat.lcm N k) * (k * (Nat.lcm N k / k)) := by ring
    _ = (k * N.choose k / Nat.lcm N k) * Nat.lcm N k := by rw [Nat.mul_div_cancel' hkL]
    _ = k * N.choose k := Nat.div_mul_cancel hdvd

/-- Product identity `M * (L / N) = (N - 1).choose (k - 1)` for `L = Nat.lcm N k` and
`M = k * N.choose k / L`. -/
lemma mul_lcm_div_left_eq_choose_pred {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (k * N.choose k / Nat.lcm N k) * (Nat.lcm N k / N) = (N - 1).choose (k - 1) := by
  have hdvd := lcm_dvd_mul_choose hk hkN
  have hNL : N ∣ Nat.lcm N k := Nat.dvd_lcm_left N k
  have hNpos : 0 < N := hk.trans hkN
  apply Nat.eq_of_mul_eq_mul_left hNpos
  calc
    N * ((k * N.choose k / Nat.lcm N k) * (Nat.lcm N k / N))
        = (k * N.choose k / Nat.lcm N k) * (N * (Nat.lcm N k / N)) := by ring
    _ = (k * N.choose k / Nat.lcm N k) * Nat.lcm N k := by rw [Nat.mul_div_cancel' hNL]
    _ = k * N.choose k := Nat.div_mul_cancel hdvd
    _ = N * (N - 1).choose (k - 1) := mul_choose_eq_mul_choose_pred hk hkN

/-- `M = k * N.choose k / Nat.lcm N k` divides `(N - 1).choose (k - 1)`. -/
lemma mul_choose_div_lcm_dvd_choose_pred {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (k * N.choose k / Nat.lcm N k) ∣ (N - 1).choose (k - 1) :=
  ⟨Nat.lcm N k / N, (mul_lcm_div_left_eq_choose_pred hk hkN).symm⟩

/-- Quotient identity `(N - 1).choose (k - 1) / M = L / N`. -/
lemma choose_pred_div_mul_choose_div_lcm {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (N - 1).choose (k - 1) / (k * N.choose k / Nat.lcm N k) = Nat.lcm N k / N := by
  rw [← mul_lcm_div_left_eq_choose_pred hk hkN,
    Nat.mul_div_cancel_left _ (mul_choose_div_lcm_pos hk hkN)]

/-- `M = k * N.choose k / Nat.lcm N k` divides `(N - 1).choose k`. -/
lemma mul_choose_div_lcm_dvd_choose_sub_one {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (k * N.choose k / Nat.lcm N k) ∣ (N - 1).choose k := by
  let M := k * N.choose k / Nat.lcm N k
  have hM1 : M ∣ N.choose k := ⟨Nat.lcm N k / k, (mul_lcm_div_right_eq_choose hk hkN).symm⟩
  have hM2 : M ∣ (N - 1).choose (k - 1) := mul_choose_div_lcm_dvd_choose_pred hk hkN
  have hpascal : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' (hk.trans hkN)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [Nat.add_sub_cancel] using (Nat.choose_succ_succ N' k').symm
  have hsub : (N - 1).choose k = N.choose k - (N - 1).choose (k - 1) := by omega
  rw [hsub]
  exact Nat.dvd_sub hM1 hM2

end Arithmetic

/-! ### Prefix induction via rational flow rounding -/

section PrefixPartition

private def prefixSet (N ℓ : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < ℓ)

private lemma mem_prefixSet {N ℓ : ℕ} {j : Fin N} : j ∈ prefixSet N ℓ ↔ (j : ℕ) < ℓ := by
  simp [prefixSet]

private lemma prefixSet_zero (N : ℕ) : prefixSet N 0 = ∅ := by
  ext j; simp [mem_prefixSet]

private lemma prefixSet_eq_univ {N : ℕ} : prefixSet N N = Finset.univ := by
  ext j; simp [mem_prefixSet, j.isLt]

private lemma card_prefixSet {N ℓ : ℕ} (hℓ : ℓ ≤ N) : (prefixSet N ℓ).card = ℓ := by
  have hbij : prefixSet N ℓ = (Finset.range ℓ).attach.image
      (fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hℓ⟩) := by
    ext j
    simp only [mem_prefixSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro hj
      exact ⟨j.1, Finset.mem_range.mpr hj, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_range.mp ha
  rw [hbij, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

private lemma prefixSet_succ {N ℓ : ℕ} (hℓ : ℓ < N) :
    prefixSet N (ℓ + 1) = insert ⟨ℓ, hℓ⟩ (prefixSet N ℓ) := by
  ext j
  simp only [mem_prefixSet, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma mem_prefixSet_not_self {N ℓ : ℕ} (hℓ : ℓ < N) :
    (⟨ℓ, hℓ⟩ : Fin N) ∉ prefixSet N ℓ := by
  simp [mem_prefixSet]

private lemma countP_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (s : Multiset α) (p : α → Prop) [DecidablePred p] :
    s.countP p = ∑ x : α, if p x then s.count x else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, ih]
    simp only [Multiset.count_cons]
    have hsplit : (∑ x : α, if p x then s.count x + (if x = a then 1 else 0) else 0) =
        (∑ x : α, if p x then s.count x else 0) +
          (∑ x : α, if p x then (if x = a then 1 else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> omega
    rw [hsplit]
    congr 1
    have hpt :
        (∑ x : α, if p x then (if x = a then 1 else 0) else 0) = if p a then 1 else 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [hxa]
      · simp
    exact hpt.symm

private lemma countP_mem_prefix_sum {N M L ℓ : ℕ}
    (S : Fin M → Multiset (Finset (Fin N)))
    (ha : ∀ i T, T ∈ S i → T ⊆ prefixSet N ℓ)
    (hc : ∀ i (j : Fin N), (j : ℕ) < ℓ → (S i).countP (fun T ↦ j ∈ T) = L / N)
    (hℓ : ℓ ≤ N) (i : Fin M) :
    ((S i).map Finset.card).sum = ℓ * (L / N) := by
  have h1 : ∀ T ∈ S i, T.card = ∑ j ∈ prefixSet N ℓ, if j ∈ T then 1 else 0 := by
    intro T hT
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨ha i T hT hj, hj⟩, fun ⟨_, hj⟩ ↦ hj⟩
  have h2 : ((S i).map Finset.card).sum =
      ((S i).map (fun T ↦ ∑ j ∈ prefixSet N ℓ, if j ∈ T then 1 else 0)).sum := by
    congr 1
    exact Multiset.map_congr rfl h1
  rw [h2]
  have hsum_swap : ∀ (m : Multiset (Finset (Fin N))),
      (m.map (fun T ↦ ∑ j ∈ prefixSet N ℓ, if j ∈ T then 1 else 0)).sum =
        ∑ j ∈ prefixSet N ℓ, m.countP (fun T ↦ j ∈ T) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons T m ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      simp_rw [Multiset.countP_cons]
      rw [Finset.sum_add_distrib]
      ring_nf
  rw [hsum_swap]
  have hconst : ∑ j ∈ prefixSet N ℓ, (S i).countP (fun T ↦ j ∈ T) =
      ∑ _j ∈ prefixSet N ℓ, (L / N) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact hc i j (mem_prefixSet.mp hj)
  rw [hconst, Finset.sum_const, card_prefixSet hℓ, smul_eq_mul]

private lemma sum_k_sub_card {N k M L ℓ : ℕ}
    (S : Fin M → Multiset (Finset (Fin N)))
    (ha : ∀ i T, T ∈ S i → T ⊆ prefixSet N ℓ)
    (hb : ∀ i, (S i).card = L / k)
    (hc : ∀ i (j : Fin N), (j : ℕ) < ℓ → (S i).countP (fun T ↦ j ∈ T) = L / N)
    (hd : ∀ T, T ⊆ prefixSet N ℓ →
      ∑ i : Fin M, (S i).count T = if T.card ≤ k then (N - ℓ).choose (k - T.card) else 0)
    (hL : L = Nat.lcm N k) (hℓ : ℓ ≤ N) (i : Fin M) :
    ((S i).map (fun T ↦ k - T.card)).sum = (N - ℓ) * (L / N) := by
  have hcard_le : ∀ T ∈ S i, T.card ≤ k := by
    intro T hT
    by_contra hgt
    have hgt' : k < T.card := Nat.lt_of_not_le hgt
    have hsum0 := hd T (ha i T hT)
    simp only [not_le_of_gt hgt', ↓reduceIte] at hsum0
    have hpos : 0 < (S i).count T := Multiset.count_pos.mpr hT
    have hle : (S i).count T ≤ ∑ i' : Fin M, (S i').count T :=
      Finset.single_le_sum (f := fun i' : Fin M ↦ (S i').count T)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hadd_aux : ∀ (m : Multiset (Finset (Fin N))), (∀ T ∈ m, T.card ≤ k) →
      (m.map (fun T ↦ k - T.card)).sum + (m.map Finset.card).sum = m.card * k := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons T m' ih =>
      have hTk : T.card ≤ k := hm T (Multiset.mem_cons_self _ _)
      have ihm := ih (fun T' hT' ↦ hm T' (Multiset.mem_cons_of_mem hT'))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.add_mul]
      omega
  have hadd := hadd_aux (S i) hcard_le
  rw [countP_mem_prefix_sum S ha hc hℓ i, hb i] at hadd
  have hNL : N ∣ L := hL ▸ dvd_lcm_left N k
  have hkL : k ∣ L := hL ▸ dvd_lcm_right N k
  have hLk : (L / k) * k = L := Nat.div_mul_cancel hkL
  have hLN : N * (L / N) = L := Nat.mul_div_cancel' hNL
  have hmul_eq : (L / k) * k = N * (L / N) := hLk.trans hLN.symm
  rw [hmul_eq] at hadd
  have hsplit : N * (L / N) = (N - ℓ) * (L / N) + ℓ * (L / N) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hℓ]
  omega

private lemma countP_replicate_of_mem {α : Type*} (p : α → Prop) [DecidablePred p]
    (n : ℕ) {a : α} (ha : p a) : (Multiset.replicate n a).countP p = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.countP_cons_of_pos _ ha, ih]

private lemma countP_replicate_of_notMem {α : Type*} (p : α → Prop) [DecidablePred p]
    (n : ℕ) {a : α} (ha : ¬ p a) : (Multiset.replicate n a).countP p = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.countP_cons_of_neg _ ha, ih]

private lemma countP_sum_finset {ι α : Type*} (s : Finset ι) (F : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, F x).countP p = ∑ x ∈ s, (F x).countP p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.countP_add, ih]

private lemma sum_tsub_eq_sub_sum {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hle : ∀ i ∈ s, b i ≤ a i) :
    ∑ i ∈ s, (a i - b i) = (∑ i ∈ s, a i) - ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hle i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, b j ≤ a j := fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)
    have hsum : ∑ j ∈ s, b j ≤ ∑ j ∈ s, a j := Finset.sum_le_sum h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih h2]
    omega

private lemma vandermonde_prefix_sink_sum (N k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : ℓ < N) :
    ∑ T : {T : Finset (Fin N) // T ⊆ prefixSet N ℓ ∧ T.card ≤ k},
      (if T.1.card < k then (N - 1 - ℓ).choose (k - T.1.card - 1) else 0) =
      (N - 1).choose (k - 1) := by
  classical
  let A := prefixSet N ℓ
  have hA : A.card = ℓ := card_prefixSet hℓ.le
  let f : ℕ → ℕ := fun c ↦ if c < k then (N - 1 - ℓ).choose (k - c - 1) else 0
  let S : Finset (Finset (Fin N)) := A.powerset.filter (fun T ↦ T.card ≤ k)
  let e : {T : Finset (Fin N) // T ⊆ A ∧ T.card ≤ k} ≃ S :=
    Equiv.subtypeEquivRight fun T ↦ by simp [S, Finset.mem_powerset]
  have hsub :
      (∑ T : {T : Finset (Fin N) // T ⊆ A ∧ T.card ≤ k}, f T.1.card) =
      ∑ T ∈ S, f T.card := by
    rw [Fintype.sum_equiv e (fun T ↦ f T.1.card) (fun T : S ↦ f T.1.card) (fun _ ↦ rfl)]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun T ↦ f T.card)]
  have hpow : ∑ T ∈ S, f T.card = ∑ T ∈ A.powerset, f T.card := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hTA hTn ↦ ?_
    simp only [S, Finset.mem_filter, not_and, not_le] at hTn
    have hnot : ¬ T.card < k := not_lt_of_gt (hTn hTA)
    simp [f, hnot]
  change (∑ T : {T : Finset (Fin N) // T ⊆ A ∧ T.card ≤ k}, f T.1.card) = _
  rw [hsub, hpow, Finset.sum_powerset_apply_card, hA]
  simp only [smul_eq_mul]
  have hvan : (N - 1).choose (k - 1) =
      ∑ c ∈ Finset.range k, ℓ.choose c * (N - 1 - ℓ).choose (k - 1 - c) := by
    have hsum : ℓ + (N - 1 - ℓ) = N - 1 := by omega
    have hk1 : (k - 1).succ = k := by omega
    rw [← hsum, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hk1]
    simp
  rw [hvan]
  let m := max (ℓ + 1) k
  have hsub_left : Finset.range (ℓ + 1) ⊆ Finset.range m :=
    Finset.range_subset_range.mpr (le_max_left (ℓ + 1) k)
  have hsub_right : Finset.range k ⊆ Finset.range m :=
    Finset.range_subset_range.mpr (le_max_right (ℓ + 1) k)
  have h1 : ∑ c ∈ Finset.range (ℓ + 1), ℓ.choose c * f c =
      ∑ c ∈ Finset.range m, ℓ.choose c * f c := by
    refine Finset.sum_subset hsub_left fun c _ hc ↦ ?_
    rw [Finset.mem_range, not_lt] at hc
    rw [Nat.choose_eq_zero_of_lt hc, zero_mul]
  have h2 : ∑ c ∈ Finset.range k, ℓ.choose c * (N - 1 - ℓ).choose (k - 1 - c) =
      ∑ c ∈ Finset.range m, ℓ.choose c * f c := by
    have hsub1 : ∑ c ∈ Finset.range k, ℓ.choose c * (N - 1 - ℓ).choose (k - 1 - c) =
        ∑ c ∈ Finset.range k, ℓ.choose c * f c := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hck : c < k := Finset.mem_range.mp hc
      simp only [f, hck, ↓reduceIte]
      congr 2
      omega
    rw [hsub1]
    refine Finset.sum_subset hsub_right fun c _ hc ↦ ?_
    rw [Finset.mem_range, not_lt] at hc
    simp [f, not_lt_of_ge hc]
  exact h1.trans h2.symm

/-! #### Network flow construction for the induction step -/

private abbrev BNode (N k ℓ : ℕ) :=
  {T : Finset (Fin N) // T ⊆ prefixSet N ℓ ∧ T.card ≤ k}

private abbrev NetV (M N k ℓ : ℕ) := (Fin M ⊕ BNode N k ℓ) ⊕ Bool

private abbrev netS {M N k ℓ : ℕ} : NetV M N k ℓ := Sum.inr false
private abbrev netT {M N k ℓ : ℕ} : NetV M N k ℓ := Sum.inr true
private abbrev netA {M N k ℓ : ℕ} (i : Fin M) : NetV M N k ℓ := Sum.inl (Sum.inl i)
private abbrev netB {M N k ℓ : ℕ} (T : BNode N k ℓ) : NetV M N k ℓ := Sum.inl (Sum.inr T)

private abbrev NetHom (M N k ℓ : ℕ) (x y : NetV M N k ℓ) : Type :=
  match x, y with
  | Sum.inr false, Sum.inl (Sum.inl _) => Unit
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => Unit
  | Sum.inl (Sum.inr _), Sum.inr true => Unit
  | _, _ => Empty

private instance (M N k ℓ : ℕ) (x y : NetV M N k ℓ) : Fintype (NetHom M N k ℓ x y) :=
  match x, y with
  | Sum.inr false, Sum.inl (Sum.inl _) => inferInstanceAs (Fintype Unit)
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => inferInstanceAs (Fintype Unit)
  | Sum.inl (Sum.inr _), Sum.inr true => inferInstanceAs (Fintype Unit)
  | Sum.inr false, Sum.inr _ => inferInstanceAs (Fintype Empty)
  | Sum.inr false, Sum.inl (Sum.inr _) => inferInstanceAs (Fintype Empty)
  | Sum.inr true, _ => inferInstanceAs (Fintype Empty)
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _) => inferInstanceAs (Fintype Empty)
  | Sum.inl (Sum.inl _), Sum.inr _ => inferInstanceAs (Fintype Empty)
  | Sum.inl (Sum.inr _), Sum.inl _ => inferInstanceAs (Fintype Empty)
  | Sum.inl (Sum.inr _), Sum.inr false => inferInstanceAs (Fintype Empty)

private def netCap {N k M L ℓ : ℕ} (S : Fin M → Multiset (Finset (Fin N))) :
    TauCeti.Assignment (NetHom M N k ℓ) ℤ
  | Sum.inr false, Sum.inl (Sum.inl _), () => ((L / N : ℕ) : ℤ)
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inr T), () => ((S i).count T.1 : ℤ)
  | Sum.inl (Sum.inr T), Sum.inr true, () =>
      if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℤ) else 0
  | Sum.inr false, Sum.inr _, e => Empty.elim e
  | Sum.inr false, Sum.inl (Sum.inr _), e => Empty.elim e
  | Sum.inr true, _, e => Empty.elim e
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _), e => Empty.elim e
  | Sum.inl (Sum.inl _), Sum.inr _, e => Empty.elim e
  | Sum.inl (Sum.inr _), Sum.inl _, e => Empty.elim e
  | Sum.inl (Sum.inr _), Sum.inr false, e => Empty.elim e

private def netRatFlow {N k M L ℓ : ℕ} (S : Fin M → Multiset (Finset (Fin N))) :
    TauCeti.Assignment (NetHom M N k ℓ) ℚ
  | Sum.inr false, Sum.inl (Sum.inl _), () => ((L / N : ℕ) : ℚ)
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inr T), () =>
      if k - T.1.card ≤ N - ℓ then
        ((S i).count T.1 : ℚ) * ((k - T.1.card : ℚ) / (N - ℓ : ℚ))
      else 0
  | Sum.inl (Sum.inr T), Sum.inr true, () =>
      if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℚ) else 0
  | Sum.inr false, Sum.inr _, e => Empty.elim e
  | Sum.inr false, Sum.inl (Sum.inr _), e => Empty.elim e
  | Sum.inr true, _, e => Empty.elim e
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _), e => Empty.elim e
  | Sum.inl (Sum.inl _), Sum.inr _, e => Empty.elim e
  | Sum.inl (Sum.inr _), Sum.inl _, e => Empty.elim e
  | Sum.inl (Sum.inr _), Sum.inr false, e => Empty.elim e

private lemma sum_netV {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (F : NetV M N k ℓ → K) :
    (∑ w : NetV M N k ℓ, F w) =
      (∑ i : Fin M, F (netA i)) + (∑ T : BNode N k ℓ, F (netB T)) +
        (F netS + F netT) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  abel

private lemma sum_in_netS {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) :
    ∑ w, ∑ e : NetHom M N k ℓ w netS, A e = 0 := by
  rw [sum_netV]
  have h1 : ∀ i : Fin M, (∑ e : NetHom M N k ℓ (netA i) netS, A e) = 0 :=
    fun i ↦ Fintype.sum_empty _
  have h2 : ∀ T : BNode N k ℓ, (∑ e : NetHom M N k ℓ (netB T) netS, A e) = 0 :=
    fun T ↦ Fintype.sum_empty _
  have h3 : (∑ e : NetHom M N k ℓ netS netS, A e) = 0 := Fintype.sum_empty _
  have h4 : (∑ e : NetHom M N k ℓ netT netS, A e) = 0 := Fintype.sum_empty _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, add_zero]

private lemma sum_out_netS {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) :
    ∑ w, ∑ e : NetHom M N k ℓ netS w, A e =
      ∑ i : Fin M, A (show NetHom M N k ℓ netS (netA i) from ()) := by
  rw [sum_netV]
  have h1 : ∀ i : Fin M, (∑ e : NetHom M N k ℓ netS (netA i), A e) =
      A (show NetHom M N k ℓ netS (netA i) from ()) := fun i ↦ Fintype.sum_unique _
  have h2 : ∀ T : BNode N k ℓ, (∑ e : NetHom M N k ℓ netS (netB T), A e) = 0 :=
    fun T ↦ Fintype.sum_empty _
  have h3 : (∑ e : NetHom M N k ℓ netS netS, A e) = 0 := Fintype.sum_empty _
  have h4 : (∑ e : NetHom M N k ℓ netS netT, A e) = 0 := Fintype.sum_empty _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, add_zero]

private lemma sum_out_netT {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) :
    ∑ w, ∑ e : NetHom M N k ℓ netT w, A e = 0 := by
  rw [sum_netV]
  have h1 : ∀ i : Fin M, (∑ e : NetHom M N k ℓ netT (netA i), A e) = 0 :=
    fun i ↦ Fintype.sum_empty _
  have h2 : ∀ T : BNode N k ℓ, (∑ e : NetHom M N k ℓ netT (netB T), A e) = 0 :=
    fun T ↦ Fintype.sum_empty _
  have h3 : (∑ e : NetHom M N k ℓ netT netS, A e) = 0 := Fintype.sum_empty _
  have h4 : (∑ e : NetHom M N k ℓ netT netT, A e) = 0 := Fintype.sum_empty _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, add_zero]

private lemma sum_in_netT {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) :
    ∑ w, ∑ e : NetHom M N k ℓ w netT, A e =
      ∑ T : BNode N k ℓ, A (show NetHom M N k ℓ (netB T) netT from ()) := by
  rw [sum_netV]
  have h1 : ∀ i : Fin M, (∑ e : NetHom M N k ℓ (netA i) netT, A e) = 0 :=
    fun i ↦ Fintype.sum_empty _
  have h2 : ∀ T : BNode N k ℓ, (∑ e : NetHom M N k ℓ (netB T) netT, A e) =
      A (show NetHom M N k ℓ (netB T) netT from ()) := fun T ↦ Fintype.sum_unique _
  have h3 : (∑ e : NetHom M N k ℓ netS netT, A e) = 0 := Fintype.sum_empty _
  have h4 : (∑ e : NetHom M N k ℓ netT netT, A e) = 0 := Fintype.sum_empty _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, zero_add, add_zero]

private lemma sum_in_netA {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) (i : Fin M) :
    ∑ w, ∑ e : NetHom M N k ℓ w (netA i), A e =
      A (show NetHom M N k ℓ netS (netA i) from ()) := by
  rw [sum_netV]
  have h1 : ∀ i' : Fin M, (∑ e : NetHom M N k ℓ (netA i') (netA i), A e) = 0 :=
    fun i' ↦ Fintype.sum_empty _
  have h2 : ∀ T : BNode N k ℓ, (∑ e : NetHom M N k ℓ (netB T) (netA i), A e) = 0 :=
    fun T ↦ Fintype.sum_empty _
  have h3 : (∑ e : NetHom M N k ℓ netS (netA i), A e) =
      A (show NetHom M N k ℓ netS (netA i) from ()) := Fintype.sum_unique _
  have h4 : (∑ e : NetHom M N k ℓ netT (netA i), A e) = 0 := Fintype.sum_empty _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, zero_add, add_zero]

private lemma sum_out_netA {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) (i : Fin M) :
    ∑ w, ∑ e : NetHom M N k ℓ (netA i) w, A e =
      ∑ T : BNode N k ℓ, A (show NetHom M N k ℓ (netA i) (netB T) from ()) := by
  rw [sum_netV]
  have h1 : ∀ i' : Fin M, (∑ e : NetHom M N k ℓ (netA i) (netA i'), A e) = 0 :=
    fun i' ↦ Fintype.sum_empty _
  have h2 : ∀ T : BNode N k ℓ, (∑ e : NetHom M N k ℓ (netA i) (netB T), A e) =
      A (show NetHom M N k ℓ (netA i) (netB T) from ()) := fun T ↦ Fintype.sum_unique _
  have h3 : (∑ e : NetHom M N k ℓ (netA i) netS, A e) = 0 := Fintype.sum_empty _
  have h4 : (∑ e : NetHom M N k ℓ (netA i) netT, A e) = 0 := Fintype.sum_empty _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, zero_add, add_zero]

private lemma sum_in_netB {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) (T : BNode N k ℓ) :
    ∑ w, ∑ e : NetHom M N k ℓ w (netB T), A e =
      ∑ i : Fin M, A (show NetHom M N k ℓ (netA i) (netB T) from ()) := by
  rw [sum_netV]
  have h1 : ∀ i : Fin M, (∑ e : NetHom M N k ℓ (netA i) (netB T), A e) =
      A (show NetHom M N k ℓ (netA i) (netB T) from ()) := fun i ↦ Fintype.sum_unique _
  have h2 : ∀ T' : BNode N k ℓ, (∑ e : NetHom M N k ℓ (netB T') (netB T), A e) = 0 :=
    fun T' ↦ Fintype.sum_empty _
  have h3 : (∑ e : NetHom M N k ℓ netS (netB T), A e) = 0 := Fintype.sum_empty _
  have h4 : (∑ e : NetHom M N k ℓ netT (netB T), A e) = 0 := Fintype.sum_empty _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, add_zero]

private lemma sum_out_netB {M N k ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (A : TauCeti.Assignment (NetHom M N k ℓ) K) (T : BNode N k ℓ) :
    ∑ w, ∑ e : NetHom M N k ℓ (netB T) w, A e =
      A (show NetHom M N k ℓ (netB T) netT from ()) := by
  rw [sum_netV]
  have h1 : ∀ i : Fin M, (∑ e : NetHom M N k ℓ (netB T) (netA i), A e) = 0 :=
    fun i ↦ Fintype.sum_empty _
  have h2 : ∀ T' : BNode N k ℓ, (∑ e : NetHom M N k ℓ (netB T) (netB T'), A e) = 0 :=
    fun T' ↦ Fintype.sum_empty _
  have h3 : (∑ e : NetHom M N k ℓ (netB T) netS, A e) = 0 := Fintype.sum_empty _
  have h4 : (∑ e : NetHom M N k ℓ (netB T) netT, A e) =
      A (show NetHom M N k ℓ (netB T) netT from ()) := Fintype.sum_unique _
  simp_rw [h1, h2, h3, h4, Finset.sum_const_zero, zero_add]

private lemma baranyai_generalized_partition_step {N k M L ℓ : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ N) (hL : L = Nat.lcm N k) (hM : M = k * N.choose k / L)
    (hℓ : ℓ < N)
    (S : Fin M → Multiset (Finset (Fin N)))
    (ha : ∀ i T, T ∈ S i → T ⊆ prefixSet N ℓ)
    (hb : ∀ i, (S i).card = L / k)
    (hc : ∀ i (j : Fin N), (j : ℕ) < ℓ → (S i).countP (fun T ↦ j ∈ T) = L / N)
    (hd : ∀ T, T ⊆ prefixSet N ℓ →
      ∑ i : Fin M, (S i).count T = if T.card ≤ k then (N - ℓ).choose (k - T.card) else 0) :
    ∃ S' : Fin M → Multiset (Finset (Fin N)),
      (∀ i T, T ∈ S' i → T ⊆ prefixSet N (ℓ + 1)) ∧
      (∀ i, (S' i).card = L / k) ∧
      (∀ i (j : Fin N), (j : ℕ) < ℓ + 1 → (S' i).countP (fun T ↦ j ∈ T) = L / N) ∧
      (∀ T, T ⊆ prefixSet N (ℓ + 1) →
        ∑ i : Fin M, (S' i).count T =
          if T.card ≤ k then (N - (ℓ + 1)).choose (k - T.card) else 0) := by
  classical
  have hMpos : 0 < M := by rw [hM, hL]; exact mul_choose_div_lcm_pos hk hkN
  have hMN : M * (L / N) = (N - 1).choose (k - 1) := by
    rw [hM, hL]; exact mul_lcm_div_left_eq_choose_pred hk hkN
  have hNℓ_pos : (0 : ℚ) < (N - ℓ : ℚ) := by
    have : (ℓ : ℚ) < (N : ℚ) := by exact_mod_cast hℓ
    linarith
  let cap : TauCeti.Assignment (NetHom M N k ℓ) ℤ := netCap (L := L) S
  let fAss : TauCeti.Assignment (NetHom M N k ℓ) ℚ := netRatFlow (L := L) S
  have hmem : fAss ∈ Set.Icc 0 (cap.map (Int.castAddHom ℚ)) := by
    refine ⟨?_, ?_⟩
    · intro x y e
      rcases x with (i | T) | (_ | _) <;> rcases y with (i' | T') | (_ | _)
      all_goals try exact Empty.elim e
      · simp only [fAss, netRatFlow, Pi.zero_apply]
        split_ifs
        · have hkT : (0 : ℚ) ≤ (k : ℚ) - (T'.1.card : ℚ) := by
            have h1 : T'.1.card ≤ k := T'.2.2
            have h2 : ((k - T'.1.card : ℕ) : ℚ) = (k : ℚ) - (T'.1.card : ℚ) := Nat.cast_sub h1
            rw [← h2]
            exact Nat.cast_nonneg _
          positivity
        · exact le_rfl
      · simp only [fAss, netRatFlow, Pi.zero_apply]
        split_ifs <;> positivity
      · simp [fAss, netRatFlow]
    · intro x y e
      rcases x with (i | T) | (_ | _) <;> rcases y with (i' | T') | (_ | _)
      all_goals try exact Empty.elim e
      · simp only [fAss, cap, TauCeti.Assignment.map_apply, Int.coe_castAddHom, netRatFlow,
          netCap]
        split_ifs with hle
        · have hdiv_le : ((k : ℚ) - (T'.1.card : ℚ)) / ((N : ℚ) - (ℓ : ℚ)) ≤ 1 := by
            rw [div_le_one hNℓ_pos]
            have hkT : T'.1.card ≤ k := T'.2.2
            have hℓN : ℓ ≤ N := hℓ.le
            have hnat := (Nat.cast_le (α := ℚ)).mpr hle
            rwa [Nat.cast_sub hkT, Nat.cast_sub hℓN] at hnat
          calc ((S i).count T'.1 : ℚ) * (((k : ℚ) - (T'.1.card : ℚ)) / ((N : ℚ) - (ℓ : ℚ)))
              ≤ ((S i).count T'.1 : ℚ) * 1 :=
                mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
            _ = ((S i).count T'.1 : ℚ) := mul_one _
        · exact Nat.cast_nonneg _
      · simp [fAss, cap, netRatFlow, netCap]
      · simp [fAss, cap, netRatFlow, netCap]
        norm_cast
  have hconserve : ∀ v : NetV M N k ℓ, v ≠ netS → v ≠ netT →
      TauCeti.excessAt fAss v = 0 := by
    intro v hvs hvt
    rcases v with (i | T) | (_ | _)
    · rw [TauCeti.excessAt_def, sum_in_netA, sum_out_netA]
      have hin : fAss (show NetHom M N k ℓ netS (netA i) from ()) = ((L / N : ℕ) : ℚ) := rfl
      have hterm : ∀ T : BNode N k ℓ,
          fAss (show NetHom M N k ℓ (netA i) (netB T) from ()) =
            ((S i).count T.1 : ℚ) * (((k - T.1.card : ℕ) : ℚ) / (N - ℓ : ℚ)) := by
        intro T
        simp only [netA, netB, fAss, netRatFlow]
        split_ifs with hle
        · rw [Nat.cast_sub T.2.2]
        · have h0 : (S i).count T.1 = 0 := by
            have hsum0 := hd T.1 T.2.1
            simp only [T.2.2, ↓reduceIte, Nat.choose_eq_zero_of_lt (not_le.mp hle)] at hsum0
            have hle_sum : (S i).count T.1 ≤ ∑ i' : Fin M, (S i').count T.1 :=
              Finset.single_le_sum (f := fun i' : Fin M ↦ (S i').count T.1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          simp only [h0, Nat.cast_zero, zero_mul]
      have hsum_out : (∑ T : BNode N k ℓ,
          fAss (show NetHom M N k ℓ (netA i) (netB T) from ())) =
          (∑ T : BNode N k ℓ, ((S i).count T.1 : ℚ) * ((k - T.1.card : ℕ) : ℚ)) / (N - ℓ : ℚ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [hterm T, mul_div_assoc', div_eq_mul_inv]
      rw [hsum_out]
      have hsum_count :
          (∑ T : BNode N k ℓ, ((S i).count T.1 : ℚ) * ((k - T.1.card : ℕ) : ℚ)) =
            ((S i).map (fun T ↦ k - T.card)).sum := by
        have hsub_all : ∀ T ∈ S i, T ∈ Finset.univ.filter
            (fun T : Finset (Fin N) ↦ T ⊆ prefixSet N ℓ ∧ T.card ≤ k) := by
          intro T hT
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ha i T hT, ?_⟩
          by_contra hgt
          have hsum0 := hd T (ha i T hT)
          simp only [hgt, ↓reduceIte] at hsum0
          have hpos : 0 < (S i).count T := Multiset.count_pos.mpr hT
          have hle_sum : (S i).count T ≤ ∑ i' : Fin M, (S i').count T :=
            Finset.single_le_sum (f := fun i' : Fin M ↦ (S i').count T)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hnat : (∑ T : BNode N k ℓ, (S i).count T.1 * (k - T.1.card)) =
            ((S i).map (fun T ↦ k - T.card)).sum := by
          clear hmem hNℓ_pos hin hterm hsum_out
          have h1 : ∀ (m : Multiset (Finset (Fin N))),
              (∀ T ∈ m, T ⊆ prefixSet N ℓ ∧ T.card ≤ k) →
              (m.map (fun T ↦ k - T.card)).sum =
                ∑ T : BNode N k ℓ, m.count T.1 * (k - T.1.card) := by
            intro m hm
            induction m using Multiset.induction_on with
            | empty => simp
            | cons T₀ m' ih =>
              have hT₀ : T₀ ⊆ prefixSet N ℓ ∧ T₀.card ≤ k := hm T₀ (Multiset.mem_cons_self _ _)
              have ihm := ih (fun T' hT' ↦ hm T' (Multiset.mem_cons_of_mem hT'))
              rw [Multiset.map_cons, Multiset.sum_cons, ihm]
              have hsplit : (∑ T : BNode N k ℓ, (T₀ ::ₘ m').count T.1 * (k - T.1.card)) =
                  (∑ T : BNode N k ℓ, (if T.1 = T₀ then 1 else 0) * (k - T.1.card)) +
                    (∑ T : BNode N k ℓ, m'.count T.1 * (k - T.1.card)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun T _ ↦ ?_
                rw [Multiset.count_cons, Nat.add_mul, Nat.add_comm]
              let b₀ : BNode N k ℓ := ⟨T₀, hT₀⟩
              have hpt : (∑ T : BNode N k ℓ, (if T.1 = T₀ then 1 else 0) * (k - T.1.card)) =
                  k - T₀.card := by
                rw [Finset.sum_eq_single b₀]
                · simp [b₀]
                · intro b _ hne
                  have : b.1 ≠ T₀ := fun h ↦ hne (Subtype.ext h)
                  simp [this]
                · simp
              rw [hsplit, hpt]
          exact (h1 (S i) fun T hT ↦
            (Finset.mem_filter.mp (hsub_all T hT)).2).symm
        exact_mod_cast hnat
      rw [hin, hsum_count, sum_k_sub_card S ha hb hc hd hL hℓ.le i, Nat.cast_mul,
        Nat.cast_sub hℓ.le, mul_div_cancel_left₀ _ hNℓ_pos.ne', sub_self]
    · rw [TauCeti.excessAt_def, sum_in_netB, sum_out_netB]
      have hout : fAss (show NetHom M N k ℓ (netB T) netT from ()) =
          if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℚ) else 0 := rfl
      have hin : ∑ i : Fin M, fAss (show NetHom M N k ℓ (netA i) (netB T) from ()) =
          if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℚ) else 0 := by
        have hterm : ∀ i : Fin M,
            fAss (show NetHom M N k ℓ (netA i) (netB T) from ()) =
              if k - T.1.card ≤ N - ℓ then
                ((S i).count T.1 : ℚ) * ((k - T.1.card : ℚ) / (N - ℓ : ℚ))
              else 0 := fun _ ↦ rfl
        simp_rw [hterm]
        by_cases hTk : T.1.card < k
        · simp only [hTk, ↓reduceIte]
          by_cases hle : k - T.1.card ≤ N - ℓ
          · simp only [hle, ↓reduceIte, ← Finset.sum_mul]
            have hsum_T : (∑ i : Fin M, ((S i).count T.1 : ℚ)) =
                ((N - ℓ).choose (k - T.1.card) : ℚ) := by
              have hnat := hd T.1 T.2.1
              simp only [T.2.2, ↓reduceIte] at hnat
              exact_mod_cast hnat
            rw [hsum_T]
            have hbin : (N - ℓ) * (N - 1 - ℓ).choose (k - T.1.card - 1) =
                (N - ℓ).choose (k - T.1.card) * (k - T.1.card) := by
              have h1 : N - 1 - ℓ + 1 = N - ℓ := by omega
              have h2 : k - T.1.card - 1 + 1 = k - T.1.card := by omega
              simpa [h1, h2] using Nat.add_one_mul_choose_eq (N - 1 - ℓ) (k - T.1.card - 1)
            have hbin_q : ((N : ℚ) - (ℓ : ℚ)) *
                (((N - 1 - ℓ).choose (k - T.1.card - 1) : ℕ) : ℚ) =
                (((N - ℓ).choose (k - T.1.card) : ℕ) : ℚ) * ((k : ℚ) - (T.1.card : ℚ)) := by
              have h1 : ((N - ℓ : ℕ) : ℚ) = (N : ℚ) - (ℓ : ℚ) := Nat.cast_sub hℓ.le
              have h2 : ((k - T.1.card : ℕ) : ℚ) = (k : ℚ) - (T.1.card : ℚ) :=
                Nat.cast_sub T.2.2
              rw [← h1, ← h2]
              exact_mod_cast hbin
            rw [mul_div_assoc', ← hbin_q, mul_comm ((N : ℚ) - (ℓ : ℚ)) _,
              mul_div_cancel_right₀ _ hNℓ_pos.ne']
          · simp only [hle, ↓reduceIte, Finset.sum_const_zero]
            have hgt : N - 1 - ℓ < k - T.1.card - 1 := by omega
            rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
        · have hTeq : T.1.card = k := le_antisymm T.2.2 (not_lt.mp hTk)
          simp only [hTeq, lt_self_iff_false, ↓reduceIte, Nat.sub_self, sub_self, zero_div,
            mul_zero, ite_self, Finset.sum_const_zero]
      rw [hin, hout, sub_self]
    · exact absurd rfl hvs
    · exact absurd rfl hvt
  have hsink_nonneg : 0 ≤ TauCeti.excessAt fAss netT := by
    rw [TauCeti.excessAt_def, sum_out_netT, sub_zero]
    exact Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun e _ ↦ hmem.1 w netT e
  let f : TauCeti.Flow (cap.map (Int.castAddHom ℚ)) netS netT :=
    { toFun := fAss
      mem_Icc := hmem
      conserve := hconserve
      excessAt_sink_nonneg := hsink_nonneg }
  have hval : f.val = ((N - 1).choose (k - 1) : ℚ) := by
    rw [TauCeti.BoundedFlow.val_def, TauCeti.excessAt_def, sum_in_netT, sum_out_netT, sub_zero]
    have hcast : ∀ T : BNode N k ℓ,
        f.toFun (show NetHom M N k ℓ (netB T) netT from ()) =
          ((if T.1.card < k then (N - 1 - ℓ).choose (k - T.1.card - 1) else 0 : ℕ) : ℚ) := by
      intro T
      change (if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℚ) else 0) = _
      split_ifs
      · rfl
      · rfl
    simp_rw [hcast]
    exact_mod_cast vandermonde_prefix_sink_sum N k ℓ hk hℓ
  obtain ⟨g, hgval⟩ := TauCeti.Flow.exists_integerRounding f ((N - 1).choose (k - 1)) hval
  have hsat_s : ∀ i : Fin M,
      g.toFun (show NetHom M N k ℓ netS (netA i) from ()) = ((L / N : ℕ) : ℤ) := by
    have hsum_g : ∑ i : Fin M, g.toFun (show NetHom M N k ℓ netS (netA i) from ()) =
        ((N - 1).choose (k - 1) : ℤ) := by
      have h1 := g.excessAt_source
      rw [hgval, TauCeti.excessAt_def, sum_in_netS, sum_out_netS, zero_sub, neg_inj] at h1
      exact h1
    have hsum_cap : ∑ _i : Fin M, ((L / N : ℕ) : ℤ) = ((N - 1).choose (k - 1) : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast hMN
    have hle_i : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        g.toFun (show NetHom M N k ℓ netS (netA i) from ()) ≤ ((L / N : ℕ) : ℤ) := by
      intro i _
      exact g.le_upper (show NetHom M N k ℓ netS (netA i) from ())
    intro i
    exact (Finset.sum_eq_sum_iff_of_le hle_i).mp (hsum_g.trans hsum_cap.symm) i (Finset.mem_univ i)
  have hsat_t : ∀ T : BNode N k ℓ,
      g.toFun (show NetHom M N k ℓ (netB T) netT from ()) =
        if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℤ) else 0 := by
    have hsum_g : ∑ T : BNode N k ℓ, g.toFun (show NetHom M N k ℓ (netB T) netT from ()) =
        ((N - 1).choose (k - 1) : ℤ) := by
      have h1 := hgval
      rw [TauCeti.BoundedFlow.val_def, TauCeti.excessAt_def, sum_in_netT, sum_out_netT,
        sub_zero] at h1
      exact h1
    have hsum_cap : ∑ T : BNode N k ℓ,
        (if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℤ) else 0) =
        ((N - 1).choose (k - 1) : ℤ) := by
      have hcast : ∀ T : BNode N k ℓ,
          (if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℤ) else 0) =
            ((if T.1.card < k then (N - 1 - ℓ).choose (k - T.1.card - 1) else 0 : ℕ) : ℤ) := by
        intro T
        split_ifs <;> simp
      simp_rw [hcast]
      exact_mod_cast vandermonde_prefix_sink_sum N k ℓ hk hℓ
    have hle_T : ∀ T ∈ (Finset.univ : Finset (BNode N k ℓ)),
        g.toFun (show NetHom M N k ℓ (netB T) netT from ()) ≤
          if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℤ) else 0 := by
      intro T _
      exact g.le_upper (show NetHom M N k ℓ (netB T) netT from ())
    intro T
    exact (Finset.sum_eq_sum_iff_of_le hle_T).mp (hsum_g.trans hsum_cap.symm) T
      (Finset.mem_univ T)
  let flowAB : Fin M → BNode N k ℓ → ℕ :=
    fun i T ↦ (g.toFun (show NetHom M N k ℓ (netA i) (netB T) from ())).toNat
  have hflowAB_cast : ∀ i T, (flowAB i T : ℤ) =
      g.toFun (show NetHom M N k ℓ (netA i) (netB T) from ()) := by
    intro i T
    exact Int.toNat_of_nonneg (g.nonneg (show NetHom M N k ℓ (netA i) (netB T) from ()))
  have hflowAB_le : ∀ i T, flowAB i T ≤ (S i).count T.1 := by
    intro i T
    have hle : g.toFun (show NetHom M N k ℓ (netA i) (netB T) from ()) ≤ ((S i).count T.1 : ℤ) :=
      g.le_upper (show NetHom M N k ℓ (netA i) (netB T) from ())
    rw [← hflowAB_cast i T] at hle
    exact_mod_cast hle
  have hflowAB_sum_i : ∀ i : Fin M, ∑ T : BNode N k ℓ, flowAB i T = L / N := by
    intro i
    have hcon := g.conserve (netA i) (by simp [netA, netS]) (by simp [netA, netT])
    rw [TauCeti.excessAt_def, sum_in_netA, sum_out_netA, hsat_s i, sub_eq_zero] at hcon
    have hsum : (∑ T : BNode N k ℓ, (flowAB i T : ℤ)) = ((L / N : ℕ) : ℤ) := by
      simp_rw [hflowAB_cast]
      exact hcon.symm
    exact_mod_cast hsum
  have hflowAB_sum_T : ∀ T : BNode N k ℓ,
      ∑ i : Fin M, flowAB i T =
        if T.1.card < k then (N - 1 - ℓ).choose (k - T.1.card - 1) else 0 := by
    intro T
    have hcon := g.conserve (netB T) (by simp [netB, netS]) (by simp [netB, netT])
    rw [TauCeti.excessAt_def, sum_in_netB, sum_out_netB, hsat_t T, sub_eq_zero] at hcon
    have hcast_lhs : (∑ i : Fin M, g.toFun (show NetHom M N k ℓ (netA i) (netB T) from ())) =
        ((∑ i : Fin M, flowAB i T : ℕ) : ℤ) := by
      simp_rw [← hflowAB_cast]
      norm_cast
    have hcast_rhs :
        (if T.1.card < k then ((N - 1 - ℓ).choose (k - T.1.card - 1) : ℤ) else 0) =
          ((if T.1.card < k then (N - 1 - ℓ).choose (k - T.1.card - 1) else 0 : ℕ) : ℤ) := by
      split_ifs <;> simp
    rw [hcast_lhs, hcast_rhs] at hcon
    exact_mod_cast hcon
  let vℓ : Fin N := ⟨ℓ, hℓ⟩
  let S' : Fin M → Multiset (Finset (Fin N)) := fun i ↦
    ∑ T : BNode N k ℓ,
      (Multiset.replicate ((S i).count T.1 - flowAB i T) T.1 +
        Multiset.replicate (flowAB i T) (insert vℓ T.1))
  have hS_decomp : ∀ i : Fin M,
      S i = ∑ T : BNode N k ℓ, Multiset.replicate ((S i).count T.1) T.1 := by
    intro i
    ext U
    rw [Multiset.count_sum']
    by_cases hU : U ⊆ prefixSet N ℓ ∧ U.card ≤ k
    · let bU : BNode N k ℓ := ⟨U, hU⟩
      rw [Finset.sum_eq_single bU]
      · rw [Multiset.count_replicate_self]
      · intro T _ hTU
        rw [Multiset.count_replicate, ite_eq_right]
        intro hEq
        exact hTU (Subtype.ext hEq)
      · intro hmemU
        exact absurd (Finset.mem_univ bU) hmemU
    · have hzero : (S i).count U = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmemU
        apply hU
        refine ⟨ha i U hmemU, ?_⟩
        by_contra hgt
        have hsum0 := hd U (ha i U hmemU)
        rw [ite_eq_right (fun hle ↦ (hgt hle).elim)] at hsum0
        have hpos : 0 < (S i).count U := Multiset.count_pos.mpr hmemU
        have hle_sum : (S i).count U ≤ ∑ i' : Fin M, (S i').count U :=
          Finset.single_le_sum (f := fun i' : Fin M ↦ (S i').count U)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      rw [Multiset.count_replicate, ite_eq_right]
      rintro rfl
      exact hU T.2
  have hS'_count : ∀ i U, (S' i).count U =
      if hv : vℓ ∈ U then
        if hU : U.erase vℓ ⊆ prefixSet N ℓ ∧ (U.erase vℓ).card ≤ k then
          flowAB i ⟨U.erase vℓ, hU⟩
        else 0
      else
        if hU : U ⊆ prefixSet N ℓ ∧ U.card ≤ k then
          (S i).count U - flowAB i ⟨U, hU⟩
        else 0 := by
    intro i U
    simp only [S', Multiset.count_sum', Multiset.count_add, Multiset.count_replicate]
    by_cases hvU : vℓ ∈ U
    · simp only [hvU, ↓reduceDIte]
      have h1 : ∀ T : BNode N k ℓ, (if T.1 = U then (S i).count T.1 - flowAB i T else 0) = 0 := by
        intro T
        rw [ite_eq_right]
        rintro rfl
        exact mem_prefixSet_not_self hℓ (T.2.1 hvU)
      simp_rw [h1, zero_add]
      by_cases hU : U.erase vℓ ⊆ prefixSet N ℓ ∧ (U.erase vℓ).card ≤ k
      · rw [dite_eq_left hU]
        let bU : BNode N k ℓ := ⟨U.erase vℓ, hU⟩
        rw [Finset.sum_eq_single bU]
        · have hins : insert vℓ (U.erase vℓ) = U := Finset.insert_erase hvU
          simp [bU, hins]
        · intro T _ hne
          rw [ite_eq_right]
          intro hins
          apply hne
          apply Subtype.ext
          have hvT : vℓ ∉ T.1 := fun hmem ↦ mem_prefixSet_not_self hℓ (T.2.1 hmem)
          have := congrArg (fun X : Finset (Fin N) ↦ X.erase vℓ) hins
          simpa [Finset.erase_insert hvT] using this
        · intro hmem
          exact absurd (Finset.mem_univ bU) hmem
      · rw [dite_eq_right hU]
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        rw [ite_eq_right]
        intro hins
        apply hU
        have hvT : vℓ ∉ T.1 := fun hmem ↦ mem_prefixSet_not_self hℓ (T.2.1 hmem)
        have hTU : U.erase vℓ = T.1 := by
          rw [← hins, Finset.erase_insert hvT]
        rw [hTU]
        exact T.2
    · simp only [hvU, ↓reduceDIte]
      have h2 : ∀ T : BNode N k ℓ, (if insert vℓ T.1 = U then flowAB i T else 0) = 0 := by
        intro T
        rw [ite_eq_right]
        intro hins
        apply hvU
        rw [← hins]
        exact Finset.mem_insert_self _ _
      simp_rw [h2, add_zero]
      by_cases hU : U ⊆ prefixSet N ℓ ∧ U.card ≤ k
      · rw [dite_eq_left hU]
        let bU : BNode N k ℓ := ⟨U, hU⟩
        rw [Finset.sum_eq_single bU]
        · simp [bU]
        · intro T _ hne
          rw [ite_eq_right]
          intro hEq
          exact hne (Subtype.ext hEq)
        · intro hmem
          exact absurd (Finset.mem_univ bU) hmem
      · rw [dite_eq_right hU]
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        rw [ite_eq_right]
        rintro rfl
        exact hU T.2
  refine ⟨S', ?_, ?_, ?_, ?_⟩
  · intro i T hT
    have hpos : 0 < (S' i).count T := Multiset.count_pos.mpr hT
    rw [hS'_count] at hpos
    by_cases hvT : vℓ ∈ T
    · simp only [hvT, ↓reduceDIte] at hpos
      split_ifs at hpos with hU
      · rw [prefixSet_succ hℓ, ← Finset.insert_erase hvT]
        exact Finset.insert_subset_insert vℓ hU.1
      · omega
    · simp only [hvT, ↓reduceDIte] at hpos
      split_ifs at hpos with hU
      · rw [prefixSet_succ hℓ]
        exact hU.1.trans (Finset.subset_insert _ _)
      · omega
  · intro i
    have hcard_eq : (S' i).card = (S i).card := by
      calc (S' i).card
          = ∑ T : BNode N k ℓ,
              ((Multiset.replicate ((S i).count T.1 - flowAB i T) T.1).card +
               (Multiset.replicate (flowAB i T) (insert vℓ T.1)).card) := by
            simp only [S', Multiset.card_sum, Multiset.card_add]
        _ = ∑ T : BNode N k ℓ, (((S i).count T.1 - flowAB i T) + flowAB i T) := by
            simp [Multiset.card_replicate]
        _ = ∑ T : BNode N k ℓ, (S i).count T.1 := by
            refine Finset.sum_congr rfl fun T _ ↦ Nat.sub_add_cancel (hflowAB_le i T)
        _ = (∑ T : BNode N k ℓ, Multiset.replicate ((S i).count T.1) T.1).card := by
            simp [Multiset.card_sum, Multiset.card_replicate]
        _ = (S i).card := by rw [← hS_decomp i]
    rw [hcard_eq, hb i]
  · intro i j hj
    have hj_cases : (j : ℕ) < ℓ ∨ j = vℓ := by
      have : (j : ℕ) < ℓ + 1 := hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq)
    rcases hj_cases with hjℓ | rfl
    · have hj_mem : ∀ T : BNode N k ℓ, (j ∈ insert vℓ T.1 ↔ j ∈ T.1) := by
        intro T
        rw [Finset.mem_insert]
        have hne : j ≠ vℓ := by
          intro heq
          have : (j : ℕ) = ℓ := congrArg Fin.val heq
          omega
        simp [hne]
      have hcountP_eq : (S' i).countP (fun T ↦ j ∈ T) = (S i).countP (fun T ↦ j ∈ T) := by
        simp only [S', countP_sum_finset, Multiset.countP_add]
        have hterm : ∀ T : BNode N k ℓ,
            (Multiset.replicate ((S i).count T.1 - flowAB i T) T.1).countP (fun T ↦ j ∈ T) +
            (Multiset.replicate (flowAB i T) (insert vℓ T.1)).countP (fun T ↦ j ∈ T) =
              (Multiset.replicate ((S i).count T.1) T.1).countP (fun T ↦ j ∈ T) := by
          intro T
          by_cases hjT : j ∈ T.1
          · have hjins : j ∈ insert vℓ T.1 := (hj_mem T).mpr hjT
            rw [countP_replicate_of_mem (fun U ↦ j ∈ U) _ hjT,
              countP_replicate_of_mem (fun U ↦ j ∈ U) _ hjins,
              countP_replicate_of_mem (fun U ↦ j ∈ U) _ hjT]
            exact Nat.sub_add_cancel (hflowAB_le i T)
          · have hjins : j ∉ insert vℓ T.1 := fun h ↦ hjT ((hj_mem T).mp h)
            rw [countP_replicate_of_notMem (fun U ↦ j ∈ U) _ hjT,
              countP_replicate_of_notMem (fun U ↦ j ∈ U) _ hjins,
              countP_replicate_of_notMem (fun U ↦ j ∈ U) _ hjT]
        simp_rw [hterm, ← countP_sum_finset, ← hS_decomp i]
      rw [hcountP_eq, hc i j hjℓ]
    · simp only [S', countP_sum_finset, Multiset.countP_add]
      have hterm : ∀ T : BNode N k ℓ,
          (Multiset.replicate ((S i).count T.1 - flowAB i T) T.1).countP (fun U ↦ vℓ ∈ U) +
          (Multiset.replicate (flowAB i T) (insert vℓ T.1)).countP (fun U ↦ vℓ ∈ U) =
            flowAB i T := by
        intro T
        have hvT : vℓ ∉ T.1 := fun hmem ↦ mem_prefixSet_not_self hℓ (T.2.1 hmem)
        rw [countP_replicate_of_notMem (fun U ↦ vℓ ∈ U) _ hvT,
          countP_replicate_of_mem (fun U ↦ vℓ ∈ U) _ (Finset.mem_insert_self _ _), zero_add]
      simp_rw [hterm, hflowAB_sum_i i]
  · intro U hU
    rw [prefixSet_succ hℓ] at hU
    by_cases hvU : vℓ ∈ U
    · have hU_erase_sub : U.erase vℓ ⊆ prefixSet N ℓ := by
        intro x hx
        have hxm := Finset.mem_erase.mp hx
        have hxU := hU hxm.2
        rw [Finset.mem_insert] at hxU
        exact hxU.resolve_left hxm.1
      have hU_card : (U.erase vℓ).card + 1 = U.card := Finset.card_erase_add_one hvU
      by_cases hUk : U.card ≤ k
      · have hUe_le : (U.erase vℓ).card ≤ k := by omega
        have hcond : U.erase vℓ ⊆ prefixSet N ℓ ∧ (U.erase vℓ).card ≤ k := ⟨hU_erase_sub, hUe_le⟩
        have hsum_eq : ∑ i : Fin M, (S' i).count U =
            ∑ i : Fin M, flowAB i ⟨U.erase vℓ, hcond⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hS'_count, dite_eq_left hvU, dite_eq_left hcond]
        rw [hsum_eq, hflowAB_sum_T ⟨U.erase vℓ, hcond⟩]
        have hlt : (U.erase vℓ).card < k := by omega
        simp only [hlt, hUk, ↓reduceIte]
        have h1 : N - 1 - ℓ = N - (ℓ + 1) := by omega
        have h2 : k - (U.erase vℓ).card - 1 = k - U.card := by omega
        rw [h1, h2]
      · have hgt : k < U.card := not_le.mp hUk
        simp only [hUk, ↓reduceIte]
        by_cases hUe_le : (U.erase vℓ).card ≤ k
        · have hcond : U.erase vℓ ⊆ prefixSet N ℓ ∧ (U.erase vℓ).card ≤ k := ⟨hU_erase_sub, hUe_le⟩
          have hsum_eq : ∑ i : Fin M, (S' i).count U =
              ∑ i : Fin M, flowAB i ⟨U.erase vℓ, hcond⟩ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hS'_count, dite_eq_left hvU, dite_eq_left hcond]
          rw [hsum_eq, hflowAB_sum_T ⟨U.erase vℓ, hcond⟩]
          have hnotlt : ¬ (U.erase vℓ).card < k := by omega
          simp [hnotlt]
        · have hcond_n : ¬ (U.erase vℓ ⊆ prefixSet N ℓ ∧ (U.erase vℓ).card ≤ k) :=
            fun h ↦ hUe_le h.2
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hS'_count, dite_eq_left hvU, dite_eq_right hcond_n]
    · have hU_sub : U ⊆ prefixSet N ℓ := by
        intro x hx
        have hxU := hU hx
        rw [Finset.mem_insert] at hxU
        exact hxU.resolve_left (fun h ↦ by subst h; exact hvU hx)
      by_cases hUk : U.card ≤ k
      · have hcond : U ⊆ prefixSet N ℓ ∧ U.card ≤ k := ⟨hU_sub, hUk⟩
        have hsum_eq : ∑ i : Fin M, (S' i).count U =
            ∑ i : Fin M, ((S i).count U - flowAB i ⟨U, hcond⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hS'_count, dite_eq_right hvU, dite_eq_left hcond]
        rw [hsum_eq, sum_tsub_eq_sub_sum Finset.univ (fun i ↦ (S i).count U)
          (fun i ↦ flowAB i ⟨U, hcond⟩) (fun i _ ↦ hflowAB_le i ⟨U, hcond⟩)]
        have hhd := hd U hU_sub
        simp only [hUk, ↓reduceIte] at hhd
        rw [hhd, hflowAB_sum_T ⟨U, hcond⟩]
        simp only [hUk, ↓reduceIte]
        by_cases hlt : U.card < k
        · simp only [hlt, ↓reduceIte]
          have h1 : N - ℓ = (N - (ℓ + 1)) + 1 := by omega
          have h2 : k - U.card = (k - U.card - 1) + 1 := by omega
          have h3 : N - 1 - ℓ = N - (ℓ + 1) := by omega
          rw [h3]
          have hpascal : (N - (ℓ + 1)).choose (k - U.card - 1) +
              (N - (ℓ + 1)).choose ((k - U.card - 1) + 1) =
              ((N - (ℓ + 1)) + 1).choose ((k - U.card - 1) + 1) :=
            Nat.choose_succ_succ' (N - (ℓ + 1)) (k - U.card - 1)
          rw [← h2, ← h1] at hpascal
          omega
        · have hUeq : U.card = k := le_antisymm hUk (not_lt.mp hlt)
          rw [ite_eq_right (fun h ↦ (hlt h).elim), Nat.sub_zero, hUeq, Nat.sub_self,
            Nat.choose_zero_right, Nat.choose_zero_right]
      · have hcond_n : ¬ (U ⊆ prefixSet N ℓ ∧ U.card ≤ k) := fun h ↦ hUk h.2
        simp only [hUk, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hS'_count, dite_eq_right hvU, dite_eq_right hcond_n]

end PrefixPartition

/-! ### Main Baranyai-type generalized partition theorems -/

/-- **Generalized Baranyai prefix partition** (for `0 ≤ ℓ ≤ N`): for `1 ≤ k ≤ N`, with
`L = Nat.lcm N k` and `M = k * N.choose k / L`, there exist `M` multisets `S i` of subsets of
`{j : Fin N | (j : ℕ) < ℓ}` such that each `S i` has size `L / k`, covers each vertex `j < ℓ`
exactly `L / N` times, and every `T ⊆ {j | (j : ℕ) < ℓ}` has total multiplicity
`if T.card ≤ k then (N - ℓ).choose (k - T.card) else 0`. -/
theorem baranyai_generalized_partition_prefix {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∀ ℓ : ℕ, ℓ ≤ N →
      let L := Nat.lcm N k
      let M := k * N.choose k / L
      ∃ S : Fin M → Multiset (Finset (Fin N)),
        (∀ i T, T ∈ S i → T ⊆ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < ℓ)) ∧
        (∀ i, (S i).card = L / k) ∧
        (∀ i (j : Fin N), (j : ℕ) < ℓ → Multiset.countP (fun T ↦ j ∈ T) (S i) = L / N) ∧
        (∀ T : Finset (Fin N),
          T ⊆ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < ℓ) →
          ∑ i : Fin M, (S i).count T =
            if T.card ≤ k then (N - ℓ).choose (k - T.card) else 0) := by
  intro ℓ hℓ
  induction ℓ with
  | zero =>
    let L := Nat.lcm N k
    let M := k * N.choose k / L
    refine ⟨fun _ ↦ Multiset.replicate (L / k) ∅, ?_, ?_, ?_, ?_⟩
    · intro i T hT
      have hTeq : T = ∅ := Multiset.eq_of_mem_replicate hT
      simp [hTeq]
    · intro i
      rw [Multiset.card_replicate]
    · intro i j hj
      omega
    · intro T hT
      have hTeq : T = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        have := Finset.mem_filter.mp (hT hj)
        omega
      subst hTeq
      simp only [Finset.card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        Multiset.count_replicate_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      exact mul_lcm_div_right_eq_choose hk hkN
  | succ ℓ ih =>
    have hℓlt : ℓ < N := hℓ
    obtain ⟨S, ha, hb, hc, hd⟩ := ih (Nat.le_of_lt hℓlt)
    exact baranyai_generalized_partition_step hk hkN rfl rfl hℓlt S ha hb hc hd

/-- **Generalized Baranyai partition**: for `1 ≤ k ≤ N`, with `L = Nat.lcm N k` and
`M = k * N.choose k / L`, the collection `Finset.univ.powersetCard k` of all `k`-element subsets of
`Fin N` partitions into `M` pairwise disjoint collections `P i` of size `L / k` such that each
vertex `j : Fin N` belongs to exactly `L / N` sets of each `P i`. -/
theorem baranyai_generalized_partition {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    let L := Nat.lcm N k
    let M := k * N.choose k / L
    ∃ P : Fin M → Finset (Finset (Fin N)),
      (∀ i, P i ⊆ Finset.univ.powersetCard k) ∧
      (∀ i, (P i).card = L / k) ∧
      (∀ i (j : Fin N), ((P i).filter (fun T ↦ j ∈ T)).card = L / N) ∧
      (Set.univ : Set (Fin M)).PairwiseDisjoint P ∧
      Finset.biUnion Finset.univ P = Finset.univ.powersetCard k := by
  let L := Nat.lcm N k
  let M := k * N.choose k / L
  obtain ⟨S, _, hb, hc, hd⟩ := baranyai_generalized_partition_prefix hk hkN N le_rfl
  have hd' : ∀ T : Finset (Fin N),
      ∑ i : Fin M, (S i).count T = if T.card = k then 1 else 0 := by
    intro T
    have hsub : T ⊆ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < N) := by
      intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, j.isLt⟩
    have hsum := hd T hsub
    rw [Nat.sub_self] at hsum
    by_cases hTk : T.card = k
    · simp only [hTk, le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right] at hsum ⊢
      exact hsum
    · simp only [hTk, ↓reduceIte]
      by_cases hle : T.card ≤ k
      · simp only [hle, ↓reduceIte] at hsum
        have hpos : 0 < k - T.card := by omega
        rw [Nat.choose_eq_zero_of_lt hpos] at hsum
        exact hsum
      · simp only [hle, ↓reduceIte] at hsum
        exact hsum
  have hnodup : ∀ i : Fin M, (S i).Nodup := by
    intro i
    rw [Multiset.nodup_iff_count_le_one]
    intro T
    have hle : (S i).count T ≤ ∑ i' : Fin M, (S i').count T :=
      Finset.single_le_sum (f := fun i' : Fin M ↦ (S i').count T)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [hd' T] at hle
    split_ifs at hle <;> omega
  let P : Fin M → Finset (Finset (Fin N)) := fun i ↦ ⟨S i, hnodup i⟩
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i T hT
    have hmem : T ∈ S i := hT
    have hpos : 0 < (S i).count T := Multiset.count_pos.mpr hmem
    have hle : (S i).count T ≤ ∑ i' : Fin M, (S i').count T :=
      Finset.single_le_sum (f := fun i' : Fin M ↦ (S i').count T)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [hd' T] at hle
    have hTk : T.card = k := by
      by_contra hne
      rw [ite_eq_right hne] at hle
      omega
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTk⟩
  · intro i
    exact hb i
  · intro i j
    have hcard : ((P i).filter (fun T ↦ j ∈ T)).card =
        Multiset.countP (fun T ↦ j ∈ T) (S i) := by
      rw [Finset.card_def]
      change (Multiset.filter (fun T ↦ j ∈ T) (S i)).card = _
      rw [Multiset.countP_eq_card_filter]
    rw [hcard]
    exact hc i j j.isLt
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    have h1 : 1 ≤ (S i₁).count T := Multiset.count_pos.mpr hT₁
    have h2 : 1 ≤ (S i₂).count T := Multiset.count_pos.mpr hT₂
    have hsum : (S i₁).count T + (S i₂).count T ≤ ∑ i : Fin M, (S i).count T := by
      have hsub : ({i₁, i₂} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun i : Fin M ↦ (S i).count T) (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hne] at hle
      exact hle
    rw [hd' T] at hsum
    split_ifs at hsum <;> omega
  · ext T
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨i, hTi⟩
      have hpos : 0 < (S i).count T := Multiset.count_pos.mpr hTi
      have hle : (S i).count T ≤ ∑ i' : Fin M, (S i').count T :=
        Finset.single_le_sum (f := fun i' : Fin M ↦ (S i').count T)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hd' T] at hle
      by_contra hne
      rw [ite_eq_right hne] at hle
      omega
    · intro hTk
      have hsum : ∑ i : Fin M, (S i).count T = 1 := by
        rw [hd' T]
        simp [hTk]
      have hne0 : ∃ i : Fin M, (S i).count T ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin M, (S i).count T = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨i, hi⟩ := hne0
      exact ⟨i, Multiset.count_pos.mp (Nat.pos_of_ne_zero hi)⟩

/-! ### Characterization of constant degree sequences of uniform hypergraphs -/

section DegreeSequence

private lemma dvd_lcm_div_of_dvd_mul {N k d : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (hdvd : k ∣ d * N) : (Nat.lcm N k / N) ∣ d := by
  have hNpos : 0 < N := hk.trans hkN
  have hNL : N ∣ Nat.lcm N k := Nat.dvd_lcm_left N k
  have h1 : N * (Nat.lcm N k / N) = Nat.lcm N k := Nat.mul_div_cancel' hNL
  have hlcm_dvd : Nat.lcm N k ∣ d * N := Nat.lcm_dvd (dvd_mul_left N d) hdvd
  obtain ⟨t, ht⟩ := hlcm_dvd
  have ht' : N * d = N * (Nat.lcm N k / N * t) := by
    calc N * d = d * N := Nat.mul_comm N d
      _ = Nat.lcm N k * t := ht
      _ = N * (Nat.lcm N k / N) * t := by rw [h1]
      _ = N * (Nat.lcm N k / N * t) := by ring
  exact ⟨t, Nat.eq_of_mul_eq_mul_left hNpos ht'⟩

/-- **Regular $k$-uniform multi-hypergraph degree sequence characterization**: for `2 ≤ k ≤ N`,
there exists a `d`-regular `k`-uniform multi-hypergraph on `Fin N` if and only if `k ∣ d * N`. -/
theorem exists_regular_uniform_multiHypergraph_iff {N k d : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    (∃ (m : ℕ) (H : MultiHypergraph (Fin N) (Fin m)),
        H.verts = Finset.univ ∧ H.IsUniform k ∧ H.IsRegular d) ↔ k ∣ d * N := by
  constructor
  · rintro ⟨m, H, hverts, hunif, hreg⟩
    have hshake := H.sum_degree_eq_sum_card_inc
    have hlhs : ∑ v ∈ H.verts, H.degree v = d * N := by
      rw [hverts]
      have hconst : ∑ v ∈ (Finset.univ : Finset (Fin N)), H.degree v =
          ∑ _v ∈ (Finset.univ : Finset (Fin N)), d :=
        Finset.sum_congr rfl fun v hv ↦ hreg v (hverts ▸ hv)
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hrhs : ∑ e ∈ H.edges, #(H.inc e) = k * #H.edges := by
      have hconst : ∑ e ∈ H.edges, #(H.inc e) = ∑ _e ∈ H.edges, k :=
        Finset.sum_congr rfl fun e he ↦ hunif e he
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hlhs, hrhs] at hshake
    exact ⟨#H.edges, hshake⟩
  · intro hdvd
    have hk1 : 1 ≤ k := le_trans (by decide) hk
    let L := Nat.lcm N k
    let M := k * N.choose k / L
    have hMpos : 0 < M := mul_choose_div_lcm_pos hk1 hkN
    have hd_dvd : (L / N) ∣ d := dvd_lcm_div_of_dvd_mul hk1 hkN hdvd
    let q := d / (L / N)
    have hq_mul : q * (L / N) = d := Nat.div_mul_cancel hd_dvd
    obtain ⟨P, hP_sub, hP_card, hP_deg, _, _⟩ := baranyai_generalized_partition hk1 hkN
    let equivPart : ∀ i : Fin M, Fin (L / k) ≃ P i := fun i ↦
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hP_card i)).symm
    let idxEquiv : Fin (q * (L / k)) ≃ Fin q × Fin (L / k) := finProdFinEquiv.symm
    let incMap : Fin (q * (L / k)) → Finset (Fin N) := fun e ↦
      let p := idxEquiv e
      let i : Fin M := ⟨p.1.1 % M, Nat.mod_lt _ hMpos⟩
      (equivPart i p.2).1
    let H : MultiHypergraph (Fin N) (Fin (q * (L / k))) :=
      { verts := Finset.univ
        edges := Finset.univ
        inc := incMap
        inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
        inc_eq_empty_of_notMem := fun _ hne ↦ absurd (Finset.mem_univ _) hne }
    refine ⟨q * (L / k), H, rfl, ?_, ?_⟩
    · intro e _
      let p := idxEquiv e
      let i : Fin M := ⟨p.1.1 % M, Nat.mod_lt _ hMpos⟩
      have hmem : (equivPart i p.2).1 ∈ P i := (equivPart i p.2).2
      exact (Finset.mem_powersetCard.mp (hP_sub i hmem)).2
    · intro v _
      rw [MultiHypergraph.degree_def]
      have hincEdges : H.incEdges v =
          Finset.univ.filter (fun e : Fin (q * (L / k)) ↦ v ∈ incMap e) := by
        ext e
        simp [MultiHypergraph.mem_incEdges_iff, H]
      rw [hincEdges, Finset.card_eq_sum_ones, Finset.sum_filter, ← Equiv.sum_comp idxEquiv.symm]
      have hsum_prod :
          (∑ p : Fin q × Fin (L / k), if v ∈ incMap (idxEquiv.symm p) then 1 else 0) =
          ∑ r : Fin q, ∑ c : Fin (L / k),
            if v ∈ (equivPart ⟨r.1 % M, Nat.mod_lt _ hMpos⟩ c).1 then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have hinv := idxEquiv.apply_symm_apply (r, c)
        have hfst : (idxEquiv (idxEquiv.symm (r, c))).1.1 = r.1 :=
          congrArg (fun p : Fin q × Fin (L / k) ↦ p.1.1) hinv
        have hsnd : (idxEquiv (idxEquiv.symm (r, c))).2 = c :=
          congrArg Prod.snd hinv
        have hinc_eq : incMap (idxEquiv.symm (r, c)) =
            (equivPart ⟨r.1 % M, Nat.mod_lt _ hMpos⟩ c).1 := by
          have hi : (⟨(idxEquiv (idxEquiv.symm (r, c))).1.1 % M,
              Nat.mod_lt _ hMpos⟩ : Fin M) = ⟨r.1 % M, Nat.mod_lt _ hMpos⟩ := by
            ext; rw [hfst]
          dsimp only [incMap]
          rw [hi, hsnd]
        rw [hinc_eq]
      rw [hsum_prod]
      have hinner : ∀ r : Fin q,
          (∑ c : Fin (L / k),
            if v ∈ (equivPart ⟨r.1 % M, Nat.mod_lt _ hMpos⟩ c).1 then 1 else 0) = L / N := by
        intro r
        let i : Fin M := ⟨r.1 % M, Nat.mod_lt _ hMpos⟩
        rw [Equiv.sum_comp (equivPart i) (fun T : P i ↦ if v ∈ T.1 then 1 else 0)]
        rw [Finset.univ_eq_attach, Finset.sum_attach (P i) (fun T ↦ if v ∈ T then 1 else 0)]
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        exact hP_deg i v
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hq_mul]

/-- **Regular simple $k$-uniform hypergraph degree sequence characterization**: for `2 ≤ k ≤ N`,
there exists a simple `d`-regular `k`-uniform hypergraph on `Fin N` if and only if
`k ∣ d * N` and `d ≤ (N - 1).choose (k - 1)`. -/
theorem exists_regular_uniform_hypergraph_iff {N k d : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    (∃ H : TauCeti.UniformHypergraph k (Fin N), ∀ v : Fin N, H.degree v = d) ↔
      k ∣ d * N ∧ d ≤ (N - 1).choose (k - 1) := by
  constructor
  · rintro ⟨H, hdeg⟩
    have hk1 : 1 ≤ k := le_trans (by decide) hk
    refine ⟨?_, ?_⟩
    · have hshake := H.sum_degree_eq_mul_card_edges
      have hlhs : ∑ v : Fin N, H.degree v = d * N := by
        have hconst : ∑ v : Fin N, H.degree v = ∑ _v : Fin N, d :=
          Finset.sum_congr rfl fun v _ ↦ hdeg v
        rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      rw [hlhs, mul_comm k _] at hshake
      exact ⟨#H.edges, hshake.trans (mul_comm _ _)⟩
    · let v₀ : Fin N := ⟨0, hk1.trans hkN⟩
      rw [← hdeg v₀, TauCeti.UniformHypergraph.degree_def]
      let f : Finset (Fin N) → Finset (Fin N) := fun e ↦ e.erase v₀
      have hinj : Set.InjOn f (H.incEdges v₀) := by
        intro e₁ he₁ e₂ he₂ heq
        have hv₁ : v₀ ∈ e₁ := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₁).2
        have hv₂ : v₀ ∈ e₂ := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₂).2
        dsimp only [f] at heq
        rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
      have himg : (H.incEdges v₀).image f ⊆ (Finset.univ.erase v₀).powersetCard (k - 1) := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hv₀e⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · exact Finset.erase_subset_erase v₀ (Finset.subset_univ e)
        · rw [Finset.card_erase_of_mem hv₀e, H.edge_card e heH]
      have hle := Finset.card_le_card himg
      rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hle
      exact hle
  · rintro ⟨hdvd, hd_le⟩
    have hk1 : 1 ≤ k := le_trans (by decide) hk
    let L := Nat.lcm N k
    let M := k * N.choose k / L
    have hd_dvd : (L / N) ∣ d := dvd_lcm_div_of_dvd_mul hk1 hkN hdvd
    let q := d / (L / N)
    have hq_mul : q * (L / N) = d := Nat.div_mul_cancel hd_dvd
    have hLN_pos : 0 < L / N := by
      exact Nat.div_pos (Nat.le_of_dvd (lcm_pos hk1 hkN) (dvd_lcm_left N k)) (hk1.trans hkN)
    have hq_le_M : q ≤ M := by
      have hMN : M * (L / N) = (N - 1).choose (k - 1) :=
        mul_lcm_div_left_eq_choose_pred hk1 hkN
      rw [← hMN, ← hq_mul] at hd_le
      exact Nat.le_of_mul_le_mul_right hd_le hLN_pos
    obtain ⟨P, hP_sub, _, hP_deg, hP_disj, _⟩ := baranyai_generalized_partition hk1 hkN
    let idxSet : Finset (Fin M) :=
      Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < q)
    let edges : Finset (Finset (Fin N)) := idxSet.biUnion P
    have he_card : ∀ e ∈ edges, e.card = k := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
      exact (Finset.mem_powersetCard.mp (hP_sub i hei)).2
    let H : TauCeti.UniformHypergraph k (Fin N) :=
      { edges := edges
        edge_card := he_card }
    refine ⟨H, fun v ↦ ?_⟩
    rw [TauCeti.UniformHypergraph.degree_def]
    have hinc : H.incEdges v = idxSet.biUnion (fun i ↦ (P i).filter (fun e ↦ v ∈ e)) := by
      ext e
      simp only [H, TauCeti.UniformHypergraph.mem_incEdges_iff, edges, Finset.mem_biUnion,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, hi, hei⟩, hve⟩
        exact ⟨i, hi, hei, hve⟩
      · rintro ⟨i, hi, hei, hve⟩
        exact ⟨⟨i, hi, hei⟩, hve⟩
    rw [hinc, Finset.card_biUnion]
    · have hterm : ∀ i ∈ idxSet, ((P i).filter (fun e ↦ v ∈ e)).card = L / N :=
        fun i _ ↦ hP_deg i v
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hidx_card : idxSet.card = q := by
        have hbij : idxSet = (Finset.range q).attach.image
            (fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hq_le_M⟩) := by
          ext i
          simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro hi
            exact ⟨i.1, Finset.mem_range.mpr hi, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact Finset.mem_range.mp ha
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      rw [hidx_card, hq_mul]
    · intro i₁ _ i₂ _ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hP_disj (Set.mem_univ i₁) (Set.mem_univ i₂) hne)

/-- Concrete separation between multi-hypergraphs and simple hypergraphs (`N = 4`, `k = 2`,
`d = 4`): a `4`-regular `2`-uniform multi-hypergraph on `Fin 4` exists, whereas no simple
`4`-regular `2`-uniform hypergraph on `Fin 4` exists because `4 > (4 - 1).choose (2 - 1) = 3`. -/
theorem regular_uniform_multi_vs_simple_sharpness :
    (∃ (m : ℕ) (H : MultiHypergraph (Fin 4) (Fin m)),
        H.verts = Finset.univ ∧ H.IsUniform 2 ∧ H.IsRegular 4) ∧
      ¬ (∃ H : TauCeti.UniformHypergraph 2 (Fin 4), ∀ v : Fin 4, H.degree v = 4) := by
  constructor
  · exact (exists_regular_uniform_multiHypergraph_iff (N := 4) (k := 2) (d := 4)
      (by decide) (by decide)).mpr (by decide)
  · rw [exists_regular_uniform_hypergraph_iff (N := 4) (k := 2) (d := 4)
      (by decide) (by decide)]
    decide

end DegreeSequence

end Papers.arxiv_2104_14863

