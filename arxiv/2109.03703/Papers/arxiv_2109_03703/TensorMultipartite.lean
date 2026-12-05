module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03703.CodegreeAndTensor
public import Papers.arxiv_2109_03703.LowerBound
public import Papers.arxiv_2109_03703.TensorBipartite

/-!
# Asymptotic Weak Saturation of Complete Multipartite Hypergraphs in the Clique

This module completes the proof of Theorem `t:tensor` (Equation `e:hypreduction`, Sections 1 and 5
of Bulavka, Tancer, and Tyomkyn, *Weak Saturation of Multipartite Hypergraphs*, `arXiv:2109.03703`):
for every `d ≥ 2` and `1 ≤ r_1 ≤ ... ≤ r_d`,

`wsat(K_n^d, K^d_{r_1, ..., r_d}) = ((r_1 - 1) / (d - 1)!) * n^{d - 1} + O(n^{d - 2})`.

## Proof architecture

- **Upper bound**: By Lemma `l:co-degree` (`wsatNumber_complete_le_minPosCodegree`) and
  `minPosCodegree_partiteComplete_of_min_zero` (`δ*(K^d_{r_1, ..., r_d}) = r_1`),
  `wsat(K_n^d, H) ≤ (r_1 - 1) * C(n, d - 1) + O(n^{d - 2})`, which is at most
  `((r_1 - 1) / (d - 1)!) * n^{d - 1} + O(n^{d - 2})`.
- **Lower bound (under standard Lean axioms)**: Since `K^d(r_1; d)` covers every edge of
  `K^d_{r_1, ..., r_d}` (`partiteComplete_pattern_covered`), `wsatNumber_le_of_pattern_covered`
  and Corollary `c:unordered` (`wsatNumber_partiteComplete_const_eq`) yield
  `wsat(K^d(n; d), H) ≥ wsat(K^d(n; d), K^d(r_1; d)) = n^d - (n - r_1 + 1)^d`, which equals
  `d * (r_1 - 1) * n^{d - 1} + O(n^{d - 2})`. Combining this lower bound with Equation
  `eq:multitensor` (`wsatNumber_equipartiteComplete_le_factorial_mul`) yields both Equation
  `e:hypreduction` and the matching Moshkovitz–Shapira asymptotic
  `wsat(K^d(n; d), H) = d * (r_1 - 1) * n^{d - 1} + O(n^{d - 2})`.

## Main declarations

- `Papers.arxiv_2109_03703.elemSymSum_const_eq_pow`,
  `Papers.arxiv_2109_03703.powersetCardLeSum_const_eq_add_one_pow`
- `Papers.arxiv_2109_03703.wsatNumber_equipartiteComplete_const_eq`,
  `Papers.arxiv_2109_03703.wsatNumber_equipartiteComplete_const_le`
- `Papers.arxiv_2109_03703.wsatNumber_complete_partiteComplete_isBigO`,
  `Papers.arxiv_2109_03703.wsatNumber_complete_partiteComplete_isBigO_of_monotone`,
  `Papers.arxiv_2109_03703.wsatNumber_equipartiteComplete_partiteComplete_isBigO`
- `Papers.arxiv_2109_03703.theorem_tensor`
- `Papers.arxiv_2109_03703.exists_tensorMultipartite_witness`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`, Sections 1 and 5):
  - Corollary `c:unordered` specialization to `K^d(n; d)` (lines 298–305):
    `wsatNumber_equipartiteComplete_const_eq`.
  - Moshkovitz–Shapira asymptotic for `K^d(n; d)` (line 1135):
    `wsatNumber_equipartiteComplete_partiteComplete_isBigO`.
  - Theorem `t:tensor` part 2 / Equation `e:hypreduction` (lines 326–330, 1126–1136):
    `wsatNumber_complete_partiteComplete_isBigO`,
    `wsatNumber_complete_partiteComplete_isBigO_of_monotone`.
  - Combined Theorem `t:tensor` (lines 320–330): `theorem_tensor`.
-/

public section

namespace Papers.arxiv_2109_03703

open Finset TauCeti.UniformHypergraph

attribute [local instance] instDecidableRelCompleteBipartiteGraph

/-! ### 1. Balanced Complete `d`-Partite Formula and Binomial Expansion -/

section BinomialAsymptotics

/-- For constant part sizes `n`, the `d`-th elementary symmetric sum equals `n ^ d`. -/
lemma elemSymSum_const_eq_pow (d n : ℕ) :
    elemSymSum d (fun _ : Fin d ↦ n) = n ^ d := by
  rw [elemSymSum_def]
  have hpc : (univ : Finset (Fin d)).powersetCard d = {univ} := by
    ext I
    simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ eq_univ_of_card I (by rwa [Fintype.card_fin]),
      fun h ↦ by rw [h, card_univ, Fintype.card_fin]⟩
  rw [hpc, sum_singleton, prod_const, card_univ, Fintype.card_fin]

/-- For constant part sizes `m`, `powersetCardLeSum d (fun _ ↦ m)` equals `(m + 1) ^ d`. -/
lemma powersetCardLeSum_const_eq_add_one_pow (d m : ℕ) :
    powersetCardLeSum d (fun _ : Fin d ↦ m) = (m + 1) ^ d := by
  rw [powersetCardLeSum_def]
  have hfilt : (univ : Finset (Fin d)).powerset.filter (fun I ↦ #I ≤ d) = univ.powerset :=
    filter_true_of_mem fun I _ ↦ (card_le_univ I).trans_eq (Fintype.card_fin d)
  rw [hfilt]
  have hprod : ∏ _i ∈ (univ : Finset (Fin d)), (m + 1) =
      ∑ I ∈ (univ : Finset (Fin d)).powerset, (∏ _i ∈ I, m) * (∏ _i ∈ univ \ I, 1) :=
    Finset.prod_add (fun _ ↦ m) (fun _ ↦ 1) univ
  simpa [prod_const, card_univ, Fintype.card_fin] using hprod.symm

/-- Exact weak saturation number of the balanced complete `d`-partite `d`-graph `K^d(r; d)` inside
`K^d(n; d)`: for `2 ≤ d` and `1 ≤ r ≤ n`, `wsat(K^d(n; d), K^d(r; d)) = n^d - (n - r + 1)^d`. -/
theorem wsatNumber_equipartiteComplete_const_eq {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hrn : r ≤ n) :
    (equipartiteComplete d d n).wsatNumber (partiteComplete d (fun _ : Fin d ↦ r)) =
      n ^ d - (n - r + 1) ^ d := by
  rw [wsatNumber_eq_of_iso (equipartiteCompleteIsoPartiteComplete d d n) (Iso.refl _),
    wsatNumber_partiteComplete_const_eq hd (le_refl d) hr (fun _ ↦ n) (fun _ ↦ hrn),
    elemSymSum_const_eq_pow, powersetCardLeSum_const_eq_add_one_pow]

/-- Lower-order binomial remainder bound for `n^d - (n - b)^d - d * b * n^(d - 1)`. -/
private lemma exists_abs_pow_sub_sub_pow_sub_linear_le {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ) ^ d - ((n : ℝ) - (b : ℝ)) ^ d - (d : ℝ) * (b : ℝ) * (n : ℝ) ^ (d - 1)| ≤
        C * (n : ℝ) ^ (d - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  let g : ℕ → ℕ → ℝ := fun n k ↦
    (-(b : ℝ)) ^ k * (n : ℝ) ^ (m + 2 - k) * ((m + 2).choose k : ℝ)
  let C : ℝ := ∑ k ∈ range (m + 1), (b : ℝ) ^ (k + 2) * ((m + 2).choose (k + 2) : ℝ)
  refine ⟨C, sum_nonneg fun k _ ↦ by positivity, fun n hn ↦ ?_⟩
  have hpow : ((n : ℝ) - (b : ℝ)) ^ (m + 2) = ∑ k ∈ range (m + 3), g n k := by
    rw [sub_eq_neg_add, add_pow]
  have hsplit : ∑ k ∈ range (m + 3), g n k =
      (∑ k ∈ range (m + 1), g n (k + 2)) + g n 1 + g n 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hg0 : g n 0 = (n : ℝ) ^ (m + 2) := by
    simp [g]
  have hg1 : g n 1 = -(((m + 2 : ℕ) : ℝ) * (b : ℝ) * (n : ℝ) ^ (m + 1)) := by
    simp [g, Nat.choose_one_right]
    ring
  have hdiff : (n : ℝ) ^ (m + 2) - ((n : ℝ) - (b : ℝ)) ^ (m + 2) -
      ((m + 2 : ℕ) : ℝ) * (b : ℝ) * (n : ℝ) ^ (m + 2 - 1) =
      - ∑ k ∈ range (m + 1), g n (k + 2) := by
    rw [show m + 2 - 1 = m + 1 by omega, hpow, hsplit, hg0, hg1]
    ring
  rw [hdiff, abs_neg, show m + 2 - 2 = m by omega]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  calc |∑ k ∈ range (m + 1), g n (k + 2)|
      ≤ ∑ k ∈ range (m + 1), |g n (k + 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (m + 1),
          ((b : ℝ) ^ (k + 2) * ((m + 2).choose (k + 2) : ℝ)) * (n : ℝ) ^ m := by
        refine sum_le_sum fun k _ ↦ ?_
        have hsub : m + 2 - (k + 2) = m - k := by omega
        have hnpow : (n : ℝ) ^ (m - k) ≤ (n : ℝ) ^ m :=
          pow_le_pow_right₀ hn1 (Nat.sub_le m k)
        have habs : |g n (k + 2)| =
            ((b : ℝ) ^ (k + 2) * ((m + 2).choose (k + 2) : ℝ)) * (n : ℝ) ^ (m - k) := by
          dsimp only [g]
          rw [hsub, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg b),
            abs_pow, abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_nonneg (Nat.cast_nonneg ((m + 2).choose (k + 2)))]
          ring
        rw [habs]
        exact mul_le_mul_of_nonneg_left hnpow (by positivity)
    _ = C * (n : ℝ) ^ m := (sum_mul _ _ _).symm

/-- Upper bound `C(n, k) ≤ n^k / k!` in `ℝ`. -/
private lemma choose_cast_le_pow_div_factorial (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hfac]
  have hnat : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact_mod_cast hnat

end BinomialAsymptotics

/-! ### 2. Unconditional Moshkovitz–Shapira Asymptotic and Equation `e:hypreduction` -/

section HypergraphReduction

/-- Pattern-covering lower bound: when `1 ≤ r 0 ≤ r i` for all `i`,
`wsat(K^d(n; d), K^d(r_0; d)) ≤ wsat(K^d(n; d), K^d_r)`. -/
theorem wsatNumber_equipartiteComplete_const_le {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℕ)
    (hr : 1 ≤ r ⟨0, by omega⟩) (hmin : ∀ i : Fin d, r ⟨0, by omega⟩ ≤ r i) (n : ℕ) :
    (equipartiteComplete d d n).wsatNumber (partiteComplete d (fun _ : Fin d ↦ r ⟨0, by omega⟩)) ≤
      (equipartiteComplete d d n).wsatNumber (partiteComplete d r) := by
  refine wsatNumber_le_of_pattern_covered (equipartiteComplete d d n) fun _ he' ↦ ?_
  exact partiteComplete_pattern_covered (fun _ ↦ hr) hmin he'

/-- **Equation `e:hypreduction` (Theorem `t:tensor`, second statement)** (`arXiv:2109.03703`,
Sections 1 and 5): for any `d ≥ 2` and part sizes `r : Fin d → ℕ` with minimum part size
`r₀ = r ⟨0, _⟩ ≥ 1`,
`wsat(K_n^d, K^d_r) = ((r₀ - 1) / (d - 1)!) * n^(d - 1) + O(n^(d - 2))`. -/
theorem wsatNumber_complete_partiteComplete_isBigO {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℕ) (hr : 1 ≤ r ⟨0, by omega⟩)
    (hmin : ∀ i : Fin d, r ⟨0, by omega⟩ ≤ r i) :
    (fun n : ℕ ↦ ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) -
      (((r ⟨0, by omega⟩ - 1 : ℕ) : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2)) := by
  have : NeZero d := ⟨by omega⟩
  let r₀ : ℕ := r ⟨0, by omega⟩
  let b : ℕ := r₀ - 1
  have hr_all : ∀ i : Fin d, 1 ≤ r i := fun i ↦ hr.trans (hmin i)
  have hH_ne : (partiteComplete d r).edges.Nonempty := by
    let e₀ : Finset (PartiteVertex r) := univ.image fun i ↦ ⟨i, ⟨0, hr_all i⟩⟩
    refine ⟨e₀, mem_edges_partiteComplete_iff_injOn.mpr ⟨?_, ?_⟩⟩
    · rw [card_image_of_injective _ fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1,
        card_univ, Fintype.card_fin]
    · intro u hu v hv hEq
      rcases mem_image.mp hu with ⟨i, -, rfl⟩
      rcases mem_image.mp hv with ⟨j, -, rfl⟩
      dsimp only at hEq
      subst hEq
      rfl
  have hcod : (partiteComplete d r).minPosCodegree = r₀ :=
    minPosCodegree_partiteComplete_of_min_zero r hr_all hmin
  obtain ⟨C₁, hC₁⟩ := wsatNumber_complete_le_minPosCodegree hd (partiteComplete d r) hH_ne
  obtain ⟨C₂, hC₂⟩ := wsatNumber_equipartiteComplete_le_factorial_mul hd r hr_all
  obtain ⟨C₃, hC₃_nonneg, hC₃⟩ := exists_abs_pow_sub_sub_pow_sub_linear_le hd b
  have hfac_eq : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    have hnat : d.factorial = d * (d - 1).factorial :=
      (Nat.mul_factorial_pred (n := d) (by omega)).symm
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  let C : ℝ := max (C₁ : ℝ) ((C₃ + (C₂ : ℝ)) / (d.factorial : ℝ))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, (Filter.eventually_ge_atTop (max r₀ 1)).mono fun n hn ↦ ?_⟩
  have hnr : r₀ ≤ n := (le_max_left r₀ 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right r₀ 1).trans hn
  have hupper : ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) -
      ((b : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) ≤
      (C₁ : ℝ) * (n : ℝ) ^ (d - 2) := by
    have h1 : ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) ≤
        (b : ℝ) * (n.choose (d - 1) : ℝ) + (C₁ : ℝ) * (n : ℝ) ^ (d - 2) := by
      have hnat := hC₁ n
      rw [hcod] at hnat
      exact_mod_cast hnat
    have hch := choose_cast_le_pow_div_factorial n (d - 1)
    have hmul : (b : ℝ) * (n.choose (d - 1) : ℝ) ≤
        ((b : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by
      have := mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg b)
      linarith [mul_div_assoc' (b : ℝ) ((n : ℝ) ^ (d - 1)) ((d - 1).factorial : ℝ),
        div_mul_eq_mul_div (b : ℝ) ((d - 1).factorial : ℝ) ((n : ℝ) ^ (d - 1))]
    linarith
  have hlower : -(((C₃ + (C₂ : ℝ)) / (d.factorial : ℝ)) * (n : ℝ) ^ (d - 2)) ≤
      ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) -
        ((b : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by
    have hpat := wsatNumber_equipartiteComplete_const_le (by omega) r hr hmin n
    have hbal := wsatNumber_equipartiteComplete_const_eq hd hr hnr
    have hmt := hC₂ n
    have hnat_chain : n ^ d - (n - b) ^ d ≤
        d.factorial * (complete d (Fin n)).wsatNumber (partiteComplete d r) + C₂ * n ^ (d - 2) := by
      have hsub_eq : n - r₀ + 1 = n - b := by omega
      rw [← hsub_eq, ← hbal]
      exact hpat.trans hmt
    have hpow_le : (n - b) ^ d ≤ n ^ d := Nat.pow_le_pow_left (Nat.sub_le n b) d
    have hcast_lhs : ((n ^ d - (n - b) ^ d : ℕ) : ℝ) = (n : ℝ) ^ d - ((n : ℝ) - (b : ℝ)) ^ d := by
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub (by omega : b ≤ n)]
    have hreal_chain : (n : ℝ) ^ d - ((n : ℝ) - (b : ℝ)) ^ d ≤
        (d.factorial : ℝ) * ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) +
          (C₂ : ℝ) * (n : ℝ) ^ (d - 2) := by
      rw [← hcast_lhs]
      exact_mod_cast hnat_chain
    have hbin := (abs_le.mp (hC₃ n hn1)).1
    have hcomb : (d : ℝ) * (b : ℝ) * (n : ℝ) ^ (d - 1) - (C₃ + (C₂ : ℝ)) * (n : ℝ) ^ (d - 2) ≤
        (d.factorial : ℝ) * ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hfac_pos.le
    rw [mul_div_cancel_left₀ _ hfac_pos.ne', sub_div] at hdiv
    have hlead : (d : ℝ) * (b : ℝ) * (n : ℝ) ^ (d - 1) / (d.factorial : ℝ) =
        ((b : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) := by
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hpred_ne : ((d - 1).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac_eq]
      field_simp [hd_ne, hpred_ne]
    rw [hlead, mul_div_right_comm] at hdiv
    linarith
  have hC1 : (C₁ : ℝ) ≤ C := le_max_left _ _
  have hC2 : (C₃ + (C₂ : ℝ)) / (d.factorial : ℝ) ≤ C := le_max_right _ _
  have hnpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (d - 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnpow_nn, abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Equation `e:hypreduction` (monotone part-size form)**: for `d ≥ 2` and monotone part sizes
`1 ≤ r_1 ≤ ... ≤ r_d`,
`wsat(K_n^d, K^d_{r_1, ..., r_d}) = ((r_1 - 1) / (d - 1)!) * n^(d - 1) + O(n^(d - 2))`. -/
theorem wsatNumber_complete_partiteComplete_isBigO_of_monotone {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℕ) (hr : 1 ≤ r ⟨0, by omega⟩) (hmono : Monotone r) :
    (fun n : ℕ ↦ ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) -
      (((r ⟨0, by omega⟩ - 1 : ℕ) : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2)) :=
  wsatNumber_complete_partiteComplete_isBigO hd r hr fun i ↦
    hmono (Fin.le_def.mpr (Nat.zero_le i.1))

/-- **Unconditional Moshkovitz–Shapira asymptotic for `K^d(n; d)`**: for `d ≥ 2` and
`1 ≤ r₀ = r ⟨0, _⟩ ≤ r i`,
`wsat(K^d(n; d), K^d_r) = d * (r₀ - 1) * n^(d - 1) + O(n^(d - 2))`. -/
theorem wsatNumber_equipartiteComplete_partiteComplete_isBigO {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℕ) (hr : 1 ≤ r ⟨0, by omega⟩)
    (hmin : ∀ i : Fin d, r ⟨0, by omega⟩ ≤ r i) :
    (fun n : ℕ ↦ ((equipartiteComplete d d n).wsatNumber (partiteComplete d r) : ℝ) -
      (d : ℝ) * ((r ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * (n : ℝ) ^ (d - 1))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2)) := by
  have : NeZero d := ⟨by omega⟩
  let r₀ : ℕ := r ⟨0, by omega⟩
  let b : ℕ := r₀ - 1
  have hr_all : ∀ i : Fin d, 1 ≤ r i := fun i ↦ hr.trans (hmin i)
  obtain ⟨C₂, hC₂⟩ := wsatNumber_equipartiteComplete_le_factorial_mul hd r hr_all
  obtain ⟨C₃, -, hC₃⟩ := exists_abs_pow_sub_sub_pow_sub_linear_le hd b
  obtain ⟨C₄, hC₄⟩ := (Asymptotics.isBigO_iff.mp
    (wsatNumber_complete_partiteComplete_isBigO hd r hr hmin))
  have hfac_eq : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    have hnat : d.factorial = d * (d - 1).factorial :=
      (Nat.mul_factorial_pred (n := d) (by omega)).symm
    exact_mod_cast hnat
  let C : ℝ := max C₃ ((d.factorial : ℝ) * max C₄ 0 + (C₂ : ℝ))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ((Filter.eventually_ge_atTop (max r₀ 1)).and hC₄).mono fun n ⟨hn, h4⟩ ↦ ?_⟩
  have hnr : r₀ ≤ n := (le_max_left r₀ 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right r₀ 1).trans hn
  have hnpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (d - 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnpow_nn] at h4 ⊢
  have hlow : -(C₃ * (n : ℝ) ^ (d - 2)) ≤
      ((equipartiteComplete d d n).wsatNumber (partiteComplete d r) : ℝ) -
        (d : ℝ) * (b : ℝ) * (n : ℝ) ^ (d - 1) := by
    have hpat := wsatNumber_equipartiteComplete_const_le (by omega) r hr hmin n
    have hbal := wsatNumber_equipartiteComplete_const_eq hd hr hnr
    have hsub_eq : n - r₀ + 1 = n - b := by omega
    have hpow_le : (n - b) ^ d ≤ n ^ d := Nat.pow_le_pow_left (Nat.sub_le n b) d
    have hcast_lhs : ((n ^ d - (n - b) ^ d : ℕ) : ℝ) = (n : ℝ) ^ d - ((n : ℝ) - (b : ℝ)) ^ d := by
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : b ≤ n)]
    have hreal_pat : (n : ℝ) ^ d - ((n : ℝ) - (b : ℝ)) ^ d ≤
        ((equipartiteComplete d d n).wsatNumber (partiteComplete d r) : ℝ) := by
      rw [← hcast_lhs, ← hsub_eq, ← hbal]
      exact_mod_cast hpat
    have hbin := (abs_le.mp (hC₃ n hn1)).1
    linarith
  have hupp : ((equipartiteComplete d d n).wsatNumber (partiteComplete d r) : ℝ) -
      (d : ℝ) * (b : ℝ) * (n : ℝ) ^ (d - 1) ≤
      ((d.factorial : ℝ) * max C₄ 0 + (C₂ : ℝ)) * (n : ℝ) ^ (d - 2) := by
    have hmt : ((equipartiteComplete d d n).wsatNumber (partiteComplete d r) : ℝ) ≤
        (d.factorial : ℝ) * ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) +
          (C₂ : ℝ) * (n : ℝ) ^ (d - 2) := by
      exact_mod_cast hC₂ n
    have h4u : ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) ≤
        ((b : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1) +
          max C₄ 0 * (n : ℝ) ^ (d - 2) := by
      have h4le : C₄ * (n : ℝ) ^ (d - 2) ≤ max C₄ 0 * (n : ℝ) ^ (d - 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnpow_nn
      linarith [(abs_le.mp h4).2]
    have hfac_nn : (0 : ℝ) ≤ (d.factorial : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h4u hfac_nn
    have hlead : (d.factorial : ℝ) * (((b : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1)) =
        (d : ℝ) * (b : ℝ) * (n : ℝ) ^ (d - 1) := by
      have hpred_ne : ((d - 1).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac_eq]
      field_simp [hpred_ne]
    nlinarith
  have hC3_le : C₃ ≤ C := le_max_left _ _
  have hCu_le : (d.factorial : ℝ) * max C₄ 0 + (C₂ : ℝ) ≤ C := le_max_right _ _
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Theorem `t:tensor` (combined)** (`arXiv:2109.03703`, Section 1, lines 320–330):
1. For every bipartite simple graph `H` with at least one edge, `wsat(K_n, H) / n` and
   `wsat(K_{n,n}, H) / (2n)` converge to the same finite limit.
2. For every `d ≥ 2` and monotone `1 ≤ r_1 ≤ ... ≤ r_d`,
   `wsat(K_n^d, K^d_{r_1, ..., r_d}) = ((r_1 - 1) / (d - 1)!) * n^(d - 1) + O(n^(d - 2))`. -/
theorem theorem_tensor :
    (∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsBipartite → H.edgeSet.Nonempty →
      ∃ c : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ ((complete 2 (Fin n)).wsatNumber H.toUniformHypergraph : ℝ) / n)
          Filter.atTop (nhds c) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ((completeBipartiteGraph (Fin n) (Fin n)).toUniformHypergraph.wsatNumber
            H.toUniformHypergraph : ℝ) / (2 * n))
          Filter.atTop (nhds c)) ∧
    (∀ {d : ℕ} (hd : 2 ≤ d) (r : Fin d → ℕ), 1 ≤ r ⟨0, by omega⟩ → Monotone r →
      (fun n : ℕ ↦ ((complete d (Fin n)).wsatNumber (partiteComplete d r) : ℝ) -
        (((r ⟨0, by omega⟩ - 1 : ℕ) : ℝ) / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 1))
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 2))) :=
  ⟨fun H _ hBip hH ↦ tendsto_wsatNumber_complete_two_eq_bipartite H hBip hH,
   fun hd r hr hmono ↦ wsatNumber_complete_partiteComplete_isBigO_of_monotone hd r hr hmono⟩

end HypergraphReduction

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `d = 3`, `r = ![2, 2, 3]` and `K^3(4; 3)` vs `K^3(2; 3)`:
`wsat(K^3(4; 3), K^3(2; 3)) = 37`, `wsat(K_n^3, K^3_{2,2,3}) = (1/2) n^2 + O(n)`, and
`wsat(K^3(n; 3), K^3_{2,2,3}) = 3 n^2 + O(n)`. -/
theorem exists_tensorMultipartite_witness :
    let r : Fin 3 → ℕ := ![2, 2, 3]
    (equipartiteComplete 3 3 4).wsatNumber (partiteComplete 3 (fun _ : Fin 3 ↦ 2)) = 37 ∧
      ((fun n : ℕ ↦ ((complete 3 (Fin n)).wsatNumber (partiteComplete 3 r) : ℝ) -
        (1 / 2 : ℝ) * (n : ℝ) ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
      ((fun n : ℕ ↦ ((equipartiteComplete 3 3 n).wsatNumber (partiteComplete 3 r) : ℝ) -
        (3 : ℝ) * (n : ℝ) ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  intro r
  have hmono : Monotone r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [r]
  have hmin : ∀ i : Fin 3, r ⟨0, by omega⟩ ≤ r i := fun i ↦
    hmono (Fin.le_def.mpr (Nat.zero_le i.1))
  have h1 :
      (equipartiteComplete 3 3 4).wsatNumber (partiteComplete 3 (fun _ : Fin 3 ↦ 2)) = 37 := by
    rw [wsatNumber_equipartiteComplete_const_eq (by decide) (by decide) (by decide)]
    decide
  have h2 := wsatNumber_complete_partiteComplete_isBigO_of_monotone
    (by decide : 2 ≤ 3) r (by decide) hmono
  have h3 := wsatNumber_equipartiteComplete_partiteComplete_isBigO
    (by decide : 2 ≤ 3) r (by decide) hmin
  refine ⟨h1, ?_, ?_⟩
  · simpa [r, Nat.factorial] using h2
  · simpa [r] using h3

end Witness

end Papers.arxiv_2109_03703
