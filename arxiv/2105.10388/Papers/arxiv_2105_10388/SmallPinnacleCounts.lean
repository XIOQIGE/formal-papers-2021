module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.FixedPinnacleCount

/-!
# Closed-Form Fixed-Pinnacle Counts for Small Pinnacle Sets and Placement Benchmarks

Closed-form evaluations of `pinnaclePermCount S n` for `|S| ≤ 2` and concrete placement and boundary
witnesses under standard Lean axioms (re-exporting `FixedPinnacleCount`):

- Closed-form evaluations of `p_S(n)` for `S = ∅`, `S = {l}`, and `S = {l, m}`
  (`Papers.arxiv_2105_10388.pinnaclePermCount_empty`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_singleton`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_pair`).
- Concrete placement benchmark (`Papers.arxiv_2105_10388.cyclicPlacement_benchmark_14325`)
  illustrating distinct placements on `[14325]` vs non-realizing placements on `[41235]`, and
  boundary witness (`Papers.arxiv_2105_10388.pinnaclePermCount_three_one_ne_dale_sum`) showing
  necessity of `S ∈ admissiblePinnacleSets n` in `pinnaclePermCount_eq_dale_sum`.

## Main declarations

- `Papers.arxiv_2105_10388.pinnaclePermCount_empty`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_singleton`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_pair`.
- `Papers.arxiv_2105_10388.cyclicPlacement_benchmark_14325`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_three_one_ne_dale_sum`.

## Source correspondence

`main.tex` (``):
- ``, ``, `` (Section 4, lines 1291–1339):
  `pinnaclePermCount_empty`, `pinnaclePermCount_singleton`, and `pinnaclePermCount_pair`.
- Placement benchmark on `[14325]` and `[41235]` (Section 4, lines 1090–1092):
  `cyclicPlacement_benchmark_14325`.

## Formalization Notes

At `n = 1` and `S = {3}`, `1 ≤ n` and `IsAdmissiblePinnacleSet {3}` hold while `{3} ∉
admissiblePinnacleSets 1`, and `pinnaclePermCount {3} 1 = 0` whereas the dale-subset summation in
`pinnaclePermCount_eq_dale_sum` evaluates to `1 / 2 ≠ 0`
(`pinnaclePermCount_three_one_ne_dale_sum`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Closed-form evaluations for `|S| ≤ 2` -/

section SmallCardClosedForms

private lemma daleSum_congr_card {d₁ d₂ : ℕ} (hd : d₁ = d₂) (g : ℕ → ℕ) :
    (∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem d₁) ↦ B.card ≤ d₁),
      (-1 : ℤ) ^ B.card * ((d₁ - B.card).factorial : ℤ) *
        (∏ i ∈ Finset.range B.card,
          ((d₁ : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) *
        (∏ i ∈ Finset.range (d₁ + 1),
          ((d₁ : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^ g i)) =
    (∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem d₂) ↦ B.card ≤ d₂),
      (-1 : ℤ) ^ B.card * ((d₂ - B.card).factorial : ℤ) *
        (∏ i ∈ Finset.range B.card,
          ((d₂ : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) *
        (∏ i ∈ Finset.range (d₂ + 1),
          ((d₂ : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^ g i)) := by
  subst hd; rfl

/-- Closed-form count for the empty pinnacle set: for `1 ≤ n`,
`pinnaclePermCount ∅ n = 2 ^ (n - 1)`. -/
theorem pinnaclePermCount_empty {n : ℕ} (hn : 1 ≤ n) :
    pinnaclePermCount ∅ n = 2 ^ (n - 1) := by
  have hS : (∅ : Finset ℕ) ∈ admissiblePinnacleSets n :=
    (mem_admissiblePinnacleSets_iff_admissible hn).mpr
      ⟨isAdmissiblePinnacleSet_empty, Finset.empty_subset _⟩
  have h := pinnaclePermCount_eq_dale_sum_int hn hS
  rw [Finset.card_empty] at h
  have hflt : Finset.univ.filter (fun B : Finset (DaleElem 0) ↦ B.card ≤ 0) = {∅} := by decide
  rw [hflt, Finset.sum_singleton] at h
  simp only [Finset.card_empty, pow_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    Finset.range_zero, Finset.prod_empty, Nat.zero_add, Finset.range_one, Finset.prod_singleton,
    Nat.cast_zero, daleCountGe_one, sub_zero] at h
  have h1 : (2 : ℤ) ^ (n - 2 * 0 - 1) * (1 * (0 + 1 : ℤ) ^ pinnacleGap ∅ n 0) =
      ((2 ^ (n - 1) : ℕ) : ℤ) := by norm_num
  rw [h1] at h
  exact Nat.cast_inj.mp h

/-- Closed-form count for singleton pinnacle sets: for `3 ≤ l` and `l ≤ n`,
`pinnaclePermCount {l} n = 2 ^ (n - 2) * (2 ^ (l - 2) - 1)`. -/
theorem pinnaclePermCount_singleton {n l : ℕ} (hl3 : 3 ≤ l) (hln : l ≤ n) :
    pinnaclePermCount {l} n = 2 ^ (n - 2) * (2 ^ (l - 2) - 1) := by
  have hn : 1 ≤ n := by omega
  have hadm : IsAdmissiblePinnacleSet {l} := by
    rw [isAdmissiblePinnacleSet_iff_forall_mem]
    intro s hs; rw [Finset.mem_singleton.mp hs]
    have hflt : ({l} : Finset ℕ).filter (· ≤ l) = {l} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; omega
    rw [hflt, Finset.card_singleton]; omega
  have hS : ({l} : Finset ℕ) ∈ admissiblePinnacleSets n :=
    (mem_admissiblePinnacleSets_iff_admissible hn).mpr
      ⟨hadm, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, hln⟩)⟩
  have h := pinnaclePermCount_eq_dale_sum_int hn hS
  rw [daleSum_congr_card (Finset.card_singleton l) (pinnacleGap {l} n), Finset.card_singleton] at h
  have hs1 : pinnacleBoundary {l} n 1 = l := by
    rw [pinnacleBoundary_of_lt {l} n Nat.one_pos (by simp)]
    exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {l} rfl _)
  have hg0 : pinnacleGap {l} n 0 = l - 1 := by
    rw [pinnacleGap_def, hs1, pinnacleBoundary_zero]; omega
  have hg1 : pinnacleGap {l} n 1 = n - l := by
    rw [pinnacleGap_def, show (1 + 1 : ℕ) = ({l} : Finset ℕ).card + 1 from rfl,
      pinnacleBoundary_card_add_one, hs1]; omega
  let e1l : DaleElem 1 := ⟨0, .left⟩
  let e1r : DaleElem 1 := ⟨0, .right⟩
  let L₁ : List (Finset (DaleElem 1)) := [∅, {e1l}, {e1r}]
  have hL_nd : L₁.Nodup := by decide
  have hL_set : L₁.toFinset = Finset.univ.filter (fun B : Finset (DaleElem 1) ↦ B.card ≤ 1) := by
    decide
  rw [← hL_set, List.sum_toFinset _ hL_nd] at h
  simp only [L₁, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have hr_l : daleSubRank {e1l} 1 = 1 := by
    rw [daleSubRank_def, dite_eq_left_of_eq_true (eq_true ⟨le_rfl, by simp⟩)]
    rw [Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {e1l} rfl _)]; rfl
  have hr_r : daleSubRank {e1r} 1 = 1 := by
    rw [daleSubRank_def, dite_eq_left_of_eq_true (eq_true ⟨le_rfl, by simp⟩)]
    rw [Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {e1r} rfl _)]; rfl
  have hc_01 : daleCountGe (∅ : Finset (DaleElem 1)) 1 = 0 := by decide
  have hc_02 : daleCountGe (∅ : Finset (DaleElem 1)) 2 = 0 := by decide
  have hc_l1 : daleCountGe {e1l} 1 = 1 := by decide
  have hc_l2 : daleCountGe {e1l} 2 = 0 := by decide
  have hc_r1 : daleCountGe {e1r} 1 = 1 := by decide
  have hc_r2 : daleCountGe {e1r} 2 = 0 := by decide
  have hrange2 : Finset.range (1 + 1) = {0, 1} := by decide
  simp only [Finset.card_empty, Finset.card_singleton, Finset.range_zero, Finset.range_one,
    Finset.prod_empty, Finset.prod_singleton, hrange2,
    Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    Nat.sub_zero, Nat.sub_self, hr_l, hr_r, hc_01, hc_02, hc_l1, hc_l2, hc_r1, hc_r2,
    hg0, hg1] at h
  have hl_split : l - 1 = (l - 2) + 1 := by omega
  have hn_split : n - 2 = (n - 2 * 1 - 1) + 1 := by omega
  have h1_le : 1 ≤ 2 ^ (l - 2) := Nat.one_le_two_pow
  apply Nat.cast_inj (R := ℤ) |>.mp
  rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1_le, Nat.cast_pow, hl_split, hn_split,
    pow_succ, pow_succ]
  norm_num; ring

private lemma two_pow_le_three_pow_pred {l : ℕ} (hl : 3 ≤ l) : 2 ^ l ≤ 3 ^ (l - 1) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [pow_succ, hsub, pow_succ]; omega

private lemma daleSubRank_singleton {d : ℕ} (e : DaleElem d) :
    daleSubRank ({e} : Finset (DaleElem d)) 1 = e.rank.val + 1 := by
  rw [daleSubRank_def, dite_eq_left_of_eq_true (eq_true ⟨le_rfl, by simp⟩)]
  rw [Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {e} rfl _)]

private lemma daleSubRank_pair {d : ℕ} {e₁ e₂ : DaleElem d} (hlt : e₁ < e₂) :
    daleSubRank ({e₁, e₂} : Finset (DaleElem d)) 1 = e₁.rank.val + 1 ∧
      daleSubRank ({e₁, e₂} : Finset (DaleElem d)) 2 = e₂.rank.val + 1 := by
  have hcard : ({e₁, e₂} : Finset (DaleElem d)).card = 2 := Finset.card_pair hlt.ne
  have hord := Finset.orderEmbOfFin_unique hcard (f := ![e₁, e₂])
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact hlt
      · exact absurd hij (by decide)
      · exact absurd hij (by decide))
  refine ⟨?_, ?_⟩
  · rw [daleSubRank_def, dite_eq_left_of_eq_true (eq_true ⟨le_rfl, by omega⟩)]
    have h0 := congrFun hord ⟨0, by decide⟩
    have heq : ({e₁, e₂} : Finset (DaleElem d)).orderEmbOfFin rfl ⟨1 - 1, by omega⟩ =
        ({e₁, e₂} : Finset (DaleElem d)).orderEmbOfFin hcard ⟨0, by decide⟩ :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [heq, ← h0]; rfl
  · rw [daleSubRank_def, dite_eq_left_of_eq_true (eq_true ⟨by decide, by omega⟩)]
    have h1 := congrFun hord ⟨1, by decide⟩
    have heq : ({e₁, e₂} : Finset (DaleElem d)).orderEmbOfFin rfl ⟨2 - 1, by omega⟩ =
        ({e₁, e₂} : Finset (DaleElem d)).orderEmbOfFin hcard ⟨1, by decide⟩ :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [heq, ← h1]; rfl

private lemma daleSum_card_two (g : ℕ → ℕ) :
    (∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem 2) ↦ B.card ≤ 2),
      (-1 : ℤ) ^ B.card * ((2 - B.card).factorial : ℤ) *
        (∏ i ∈ Finset.range B.card,
          (((2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) *
        (∏ i ∈ Finset.range (2 + 1),
          (((2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^ g i)) =
      2 * (3 : ℤ) ^ g 0 * (2 : ℤ) ^ g 1 - 4 * (2 : ℤ) ^ g 0 * (2 : ℤ) ^ g 1 -
        2 * (2 : ℤ) ^ g 0 + 2 * (2 : ℤ) ^ g 1 + 4 := by
  let coeffNat (B : Finset (DaleElem 2)) : ℤ :=
    if B.card = 0 then 2
    else if B.card = 1 then -(3 - (daleSubRank B 1 : ℤ))
    else (3 - (daleSubRank B 2 : ℤ)) * (2 - (daleSubRank B 1 : ℤ))
  have hcoeff_eq : ∀ B ∈ Finset.univ.filter (fun B : Finset (DaleElem 2) ↦ B.card ≤ 2),
      (-1 : ℤ) ^ B.card * ((2 - B.card).factorial : ℤ) *
        (∏ i ∈ Finset.range B.card,
          (((2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) = coeffNat B := by
    intro B hB
    have hle : B.card ≤ 2 := (Finset.mem_filter.mp hB).2
    have hcard_cases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
    rcases hcard_cases with hc0 | hc1 | hc2
    · dsimp only [coeffNat]; split_ifs
      rw [hc0]; simp
    · dsimp only [coeffNat]; split_ifs <;> try omega
      rw [hc1, Finset.prod_range_one]; norm_num
    · dsimp only [coeffNat]; split_ifs <;> try omega
      rw [hc2, Finset.prod_range_succ, Finset.prod_range_one]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]; ring
  have hprod3 : ∀ B : Finset (DaleElem 2),
      (∏ i ∈ Finset.range (2 + 1),
        (((2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^ g i) =
      (3 - (daleCountGe B 1 : ℤ)) ^ g 0 * (2 - (daleCountGe B 2 : ℤ)) ^ g 1 *
        (1 - (daleCountGe B 3 : ℤ)) ^ g 2 := fun B ↦ by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  have hcongr :
      (∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem 2) ↦ B.card ≤ 2),
        (-1 : ℤ) ^ B.card * ((2 - B.card).factorial : ℤ) *
          (∏ i ∈ Finset.range B.card,
            (((2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) *
          (∏ i ∈ Finset.range (2 + 1),
            (((2 : ℕ) : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^ g i)) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem 2) ↦ B.card ≤ 2),
        coeffNat B * ((3 - (daleCountGe B 1 : ℤ)) ^ g 0 *
          (2 - (daleCountGe B 2 : ℤ)) ^ g 1 * (1 - (daleCountGe B 3 : ℤ)) ^ g 2) :=
    Finset.sum_congr rfl fun B hB ↦ by rw [hcoeff_eq B hB, hprod3 B]
  rw [hcongr]
  let e1l : DaleElem 2 := ⟨0, .left⟩; let e1r : DaleElem 2 := ⟨0, .right⟩
  let e2l : DaleElem 2 := ⟨1, .left⟩; let e2r : DaleElem 2 := ⟨1, .right⟩
  let L₂ : List (Finset (DaleElem 2)) :=
    [∅, {e1l}, {e1r}, {e2l}, {e2r},
     {e1l, e1r}, {e1l, e2l}, {e1l, e2r}, {e1r, e2l}, {e1r, e2r}, {e2l, e2r}]
  have hL_nd : L₂.Nodup := by decide
  have hL_set : L₂.toFinset = Finset.univ.filter (fun B : Finset (DaleElem 2) ↦ B.card ≤ 2) := by
    decide
  rw [← hL_set, List.sum_toFinset _ hL_nd]
  have hc_empty : coeffNat ∅ = 2 := rfl
  have hc_1l : coeffNat {e1l} = -2 := by simp [coeffNat, daleSubRank_singleton, e1l]
  have hc_1r : coeffNat {e1r} = -2 := by simp [coeffNat, daleSubRank_singleton, e1r]
  have hc_2l : coeffNat {e2l} = -1 := by simp [coeffNat, daleSubRank_singleton, e2l]
  have hc_2r : coeffNat {e2r} = -1 := by simp [coeffNat, daleSubRank_singleton, e2r]
  have hc_11 : coeffNat {e1l, e1r} = 2 := by
    obtain ⟨h1, h2⟩ := daleSubRank_pair (by decide : e1l < e1r)
    have hc : ({e1l, e1r} : Finset (DaleElem 2)).card = 2 := by decide
    simp [coeffNat, hc, h1, h2, e1l, e1r]
  have hc_1l2l : coeffNat {e1l, e2l} = 1 := by
    obtain ⟨h1, h2⟩ := daleSubRank_pair (by decide : e1l < e2l)
    have hc : ({e1l, e2l} : Finset (DaleElem 2)).card = 2 := by decide
    simp [coeffNat, hc, h1, h2, e1l, e2l]
  have hc_1l2r : coeffNat {e1l, e2r} = 1 := by
    obtain ⟨h1, h2⟩ := daleSubRank_pair (by decide : e1l < e2r)
    have hc : ({e1l, e2r} : Finset (DaleElem 2)).card = 2 := by decide
    simp [coeffNat, hc, h1, h2, e1l, e2r]
  have hc_1r2l : coeffNat {e1r, e2l} = 1 := by
    obtain ⟨h1, h2⟩ := daleSubRank_pair (by decide : e1r < e2l)
    have hc : ({e1r, e2l} : Finset (DaleElem 2)).card = 2 := by decide
    simp [coeffNat, hc, h1, h2, e1r, e2l]
  have hc_1r2r : coeffNat {e1r, e2r} = 1 := by
    obtain ⟨h1, h2⟩ := daleSubRank_pair (by decide : e1r < e2r)
    have hc : ({e1r, e2r} : Finset (DaleElem 2)).card = 2 := by decide
    simp [coeffNat, hc, h1, h2, e1r, e2r]
  have hc_22 : coeffNat {e2l, e2r} = 0 := by
    obtain ⟨h1, h2⟩ := daleSubRank_pair (by decide : e2l < e2r)
    have hc : ({e2l, e2r} : Finset (DaleElem 2)).card = 2 := by decide
    simp [coeffNat, hc, h1, h2, e2l, e2r]
  have hcnt :
      L₂.map (fun B ↦ (daleCountGe B 1, daleCountGe B 2, daleCountGe B 3)) =
        [(0, 0, 0), (1, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 0),
         (2, 0, 0), (2, 1, 0), (2, 1, 0), (2, 1, 0), (2, 1, 0), (2, 2, 0)] := by decide
  let eval4 (t : ℤ × ℕ × ℕ × ℕ) : ℤ :=
    t.1 * ((3 - (t.2.1 : ℤ)) ^ g 0 * (2 - (t.2.2.1 : ℤ)) ^ g 1 * (1 - (t.2.2.2 : ℤ)) ^ g 2)
  have hlist_eq :
      L₂.map (fun B ↦ (coeffNat B, daleCountGe B 1, daleCountGe B 2, daleCountGe B 3)) =
        [(2, 0, 0, 0), (-2, 1, 0, 0), (-2, 1, 0, 0), (-1, 1, 1, 0), (-1, 1, 1, 0),
         (2, 2, 0, 0), (1, 2, 1, 0), (1, 2, 1, 0), (1, 2, 1, 0), (1, 2, 1, 0),
         (0, 2, 2, 0)] := by
    have hc_list : L₂.map coeffNat = [2, -2, -2, -1, -1, 2, 1, 1, 1, 1, 0] := by
      simp [L₂, hc_empty, hc_1l, hc_1r, hc_2l, hc_2r, hc_11, hc_1l2l, hc_1l2r, hc_1r2l,
        hc_1r2r, hc_22]
    have hzip : L₂.map (fun B ↦ (coeffNat B, daleCountGe B 1, daleCountGe B 2, daleCountGe B 3)) =
        (L₂.map coeffNat).zip
          (L₂.map fun B ↦ (daleCountGe B 1, daleCountGe B 2, daleCountGe B 3)) := by simp [L₂]
    rw [hzip, hc_list, hcnt]; rfl
  have hmap_eq :
      (L₂.map fun B ↦ coeffNat B * ((3 - (daleCountGe B 1 : ℤ)) ^ g 0 *
        (2 - (daleCountGe B 2 : ℤ)) ^ g 1 * (1 - (daleCountGe B 3 : ℤ)) ^ g 2)) =
      (L₂.map fun B ↦ (coeffNat B, daleCountGe B 1, daleCountGe B 2, daleCountGe B 3)).map eval4 :=
    by rw [List.map_map]; rfl
  rw [hmap_eq, hlist_eq]
  simp only [eval4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num; ring

/-- Closed-form count for pair pinnacle sets: for `3 ≤ l`, `5 ≤ m`, `l < m`, and `m ≤ n`,
`pinnaclePermCount {l, m} n = 2 ^ (n + m - l - 5) * (3 ^ (l - 1) - 2 ^ l + 1)`
`- 2 ^ (n - 3) * (2 ^ (l - 2) - 1)`. -/
theorem pinnaclePermCount_pair {n l m : ℕ} (hl3 : 3 ≤ l) (hm5 : 5 ≤ m) (hlm : l < m)
    (hmn : m ≤ n) :
    pinnaclePermCount {l, m} n =
      2 ^ (n + m - l - 5) * (3 ^ (l - 1) - 2 ^ l + 1) - 2 ^ (n - 3) * (2 ^ (l - 2) - 1) := by
  have hn : 1 ≤ n := by omega
  have hcard : ({l, m} : Finset ℕ).card = 2 := Finset.card_pair hlm.ne
  have hadm : IsAdmissiblePinnacleSet {l, m} := by
    rw [isAdmissiblePinnacleSet_iff_forall_mem]
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsm
    · have hflt : ({s, m} : Finset ℕ).filter (· ≤ s) = {s} := by
        ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hxl⟩
          rcases Finset.mem_insert.mp hx with rfl | hxm
          · exact Finset.mem_singleton_self x
          · have := Finset.mem_singleton.mp hxm; omega
        · intro hx
          rw [Finset.mem_singleton.mp hx]
          exact ⟨Finset.mem_insert_self _ _, le_rfl⟩
      rw [hflt, Finset.card_singleton]; omega
    · rw [Finset.mem_singleton.mp hsm]
      have hle : (({l, m} : Finset ℕ).filter (· ≤ m)).card ≤ 2 :=
        (Finset.card_filter_le _ _).trans_eq hcard
      omega
  have hsub : ({l, m} : Finset ℕ) ⊆ Finset.Icc 1 n := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_singleton.mp hxm]; exact Finset.mem_Icc.mpr ⟨by omega, hmn⟩
  have hS : ({l, m} : Finset ℕ) ∈ admissiblePinnacleSets n :=
    (mem_admissiblePinnacleSets_iff_admissible hn).mpr ⟨hadm, hsub⟩
  have hord := Finset.orderEmbOfFin_unique hcard (f := ![l, m])
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hij (by decide)
      · exact hlm
      · exact absurd hij (by decide)
      · exact absurd hij (by decide))
  have hs1 : pinnacleBoundary {l, m} n 1 = l := by
    rw [pinnacleBoundary_of_lt {l, m} n Nat.one_pos (by omega)]
    have h0 := congrFun hord ⟨0, by decide⟩
    have heq : ({l, m} : Finset ℕ).orderEmbOfFin rfl ⟨0, by omega⟩ =
        ({l, m} : Finset ℕ).orderEmbOfFin hcard ⟨0, by decide⟩ :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [heq, ← h0]; rfl
  have hs2 : pinnacleBoundary {l, m} n 2 = m := by
    rw [pinnacleBoundary_of_lt {l, m} n (by decide) (by omega)]
    have h1 := congrFun hord ⟨1, by decide⟩
    have heq : ({l, m} : Finset ℕ).orderEmbOfFin rfl ⟨1, by omega⟩ =
        ({l, m} : Finset ℕ).orderEmbOfFin hcard ⟨1, by decide⟩ :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [heq, ← h1]; rfl
  have hg0 : pinnacleGap {l, m} n 0 = l - 1 := by
    rw [pinnacleGap_def, hs1, pinnacleBoundary_zero]; omega
  have hg1 : pinnacleGap {l, m} n 1 = m - l - 1 := by
    rw [pinnacleGap_def, hs2, hs1]
  have h := pinnaclePermCount_eq_dale_sum_int hn hS
  rw [daleSum_congr_card hcard (pinnacleGap {l, m} n), hcard, daleSum_card_two, hg0, hg1] at h
  set A : ℕ := 2 ^ (n + m - l - 5) * (3 ^ (l - 1) - 2 ^ l + 1)
  set B_sub : ℕ := 2 ^ (n - 3) * (2 ^ (l - 2) - 1)
  have h3_ge : 2 ^ l ≤ 3 ^ (l - 1) := two_pow_le_three_pow_pred hl3
  have h2_ge : 1 ≤ 2 ^ (l - 2) := Nat.one_le_two_pow
  have hZ : (pinnaclePermCount {l, m} n : ℤ) = (A : ℤ) - (B_sub : ℤ) := by
    have hA_cast : (A : ℤ) =
        (2 : ℤ) ^ (n + m - l - 5) * ((3 : ℤ) ^ (l - 1) - (2 : ℤ) ^ l + 1) := by
      simp only [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub h3_ge]
    have hB_cast : (B_sub : ℤ) = (2 : ℤ) ^ (n - 3) * ((2 : ℤ) ^ (l - 2) - 1) := by
      simp only [B_sub, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h2_ge,
        Nat.cast_one]
    have hp1 : (2 : ℤ) ^ (n + m - l - 5) =
        (2 : ℤ) ^ (n - 2 * 2 - 1) * (2 : ℤ) ^ (m - l - 1) * 2 := by
      have hexp : n + m - l - 5 = (n - 2 * 2 - 1) + (m - l - 1) + 1 := by omega
      rw [hexp, pow_succ, pow_add]
    have hp2 : (2 : ℤ) ^ l = (2 : ℤ) ^ (l - 2) * 4 := by
      have : l = (l - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hp3 : (2 : ℤ) ^ (l - 1) = (2 : ℤ) ^ (l - 2) * 2 := by
      have : l - 1 = (l - 2) + 1 := by omega
      rw [this, pow_succ]
    have hp4 : (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ (n - 2 * 2 - 1) * 4 := by
      have : n - 3 = (n - 2 * 2 - 1) + 2 := by omega
      rw [this, pow_add]; norm_num
    rw [h, hA_cast, hB_cast, hp1, hp2, hp3, hp4]; ring
  have hle_AB : B_sub ≤ A := by
    have hnonneg : (0 : ℤ) ≤ (pinnaclePermCount {l, m} n : ℤ) := Nat.cast_nonneg _
    rw [hZ] at hnonneg; exact Int.ofNat_le.mp (by omega)
  exact Nat.cast_inj (R := ℤ) |>.mp (by rw [hZ, Nat.cast_sub hle_AB])

end SmallCardClosedForms

/-! ### Placement benchmark and boundary witness -/

section Benchmark

/-- Concrete placement benchmark for `S = {4}` and `n = 4` (`S' = {4, 5}`): there exist two
distinct placements `p₁ ≠ p₂` both realizing `[14325]` (with cyclic pinnacle set `{4, 5}`), whereas
placing `{1, 2, 3}` in `(1, .left)` realizes `[41235]` with cyclic pinnacle set `{5}`. -/
theorem cyclicPlacement_benchmark_14325 :
    ∃ p₁ p₂ p_bad : CyclicPlacement {4} 4,
      p₁ ≠ p₂ ∧
        p₁.toCyclicPerm = p₂.toCyclicPerm ∧
        cyclicPinnacleSet p₁.toCyclicPerm = {4, 5} ∧
        cyclicPinnacleSet p_bad.toCyclicPerm = {5} := by
  have hb1 : pinnacleBoundary {4} 4 2 = 5 := pinnacleBoundary_card_add_one {4} 4
  have hsub : ({4} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
  have hadm : ({4} : Finset ℕ) ∈ admissiblePinnacleSets 4 :=
    (mem_admissiblePinnacleSets_iff_admissible (by decide)).mpr ⟨by decide, hsub⟩
  have hlt4 : ∀ x : ↑(Finset.Icc 1 (4 + 1) \ insert (4 + 1) ({4} : Finset ℕ)), x.1 < 4 := by
    rintro ⟨x, hx⟩
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨⟨_, hx5⟩, hne⟩
    have hx4 : x ≠ 4 := fun h ↦ hne (Or.inr h)
    have hx5' : x ≠ 5 := fun h ↦ hne (Or.inl h)
    dsimp only; omega
  let c14325 : CyclicPerm 5 :=
    CyclicPerm.mk (Equiv.Perm.ofWord ([0, 3, 2, 1, 4] : List (Fin 5)) (by decide))
  have hc_pin : cyclicPinnacleSet c14325 = {4, 5} := by decide
  have hfib := card_placements_toCyclicPerm_eq (by decide : 1 ≤ 4) hadm
    (show cyclicPinnacleSet c14325 = insert 5 {4} from by rw [hc_pin]; ext x; simp [or_comm])
  have hgt1 : 1 < #{P : CyclicPlacement {4} 4 | P.toCyclicPerm = c14325} := by
    rw [hfib]; decide
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hgt1
  rw [Finset.mem_filter] at hp₁ hp₂
  have hc1 : ({4} : Finset ℕ).card = 1 := rfl
  let p_bad : CyclicPlacement {4} 4 :=
    { order := CyclicPerm.mk 1
      assign := fun _ ↦ (1, .left)
      valid := fun x ↦ by
        have hx4 := hlt4 x
        have h1v : ((1 : Fin (({4} : Finset ℕ).card + 1)).val + 1) = 2 := rfl
        dsimp only; rw [h1v, hb1]; omega }
  refine ⟨p₁, p₂, p_bad, hne, hp₁.2.trans hp₂.2.symm, hp₁.2.symm ▸ hc_pin, ?_⟩
  have hsub_pin := p_bad.cyclicPinnacleSet_toCyclicPerm_subset hsub
  have h5 := max_mem_cyclicPinnacleSet (by decide) p_bad.toCyclicPerm
  have hnot4 : (4 : ℕ) ∉ cyclicPinnacleSet p_bad.toCyclicPerm := by
    intro h4
    have heq : cyclicPinnacleSet p_bad.toCyclicPerm = insert (4 + 1) ({4} : Finset ℕ) :=
      Finset.Subset.antisymm hsub_pin (fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy4
        · exact h5
        · rwa [Finset.mem_singleton.mp hy4])
    rw [p_bad.cyclicPinnacleSet_toCyclicPerm_eq_iff (by decide) hadm] at heq
    have hmk_one : CyclicPerm.equivPermInit ({4} : Finset ℕ).card (CyclicPerm.mk 1) = 1 := by
      rw [← (CyclicPerm.equivPermInit ({4} : Finset ℕ).card).apply_symm_apply
        (1 : Equiv.Perm (Fin ({4} : Finset ℕ).card))]
      congr 1
      change CyclicPerm.mk 1 = CyclicPerm.mk (extendPermLast 1)
      congr 1; ext i
      induction i using Fin.lastCases with
      | last => rw [extendPermLast_last]; rfl
      | cast j => rw [extendPermLast_castSucc]; rfl
    have hext : p_bad.extOrder = 1 := by
      change extendPermLast (CyclicPerm.equivPermInit ({4} : Finset ℕ).card (CyclicPerm.mk 1)) = 1
      rw [hmk_one]
      ext i
      induction i using Fin.lastCases with
      | last => rw [extendPermLast_last]; rfl
      | cast j => rw [extendPermLast_castSucc]; rfl
    have hd1 : 1 ≤ ({4} : Finset ℕ).card := le_rfl
    let g1 : Fin (({4} : Finset ℕ).card + 1) := ⟨1, by decide⟩
    have hnxt1 : cyclicNext g1 = ⟨0, by decide⟩ := by
      ext; simp [g1, val_cyclicNext, hc1]
    have hg1 : permDaleGap hd1 p_bad.extOrder g1 = ⟨⟨0, by decide⟩, .left⟩ := by
      rw [hext, permDaleGap_of_gt hd1 1 g1 (by decide)]
      ext <;> simp [hnxt1]
    obtain ⟨v, hv⟩ := heq ⟨⟨0, by decide⟩, .left⟩ (one_left_mem_daleRankSet le_rfl _)
    rw [← hg1, p_bad.daleSet_permDaleGap hd1 g1, Finset.mem_filter,
      CyclicPlacement.gapElemSet_def, Finset.mem_union] at hv
    rcases hv.1 with hf | hf
    · obtain ⟨_, ha⟩ := (p_bad.mem_factorSet_iff _).mp hf
      dsimp [p_bad] at ha
      have hsnd : DaleSide.left = DaleSide.right := congrArg Prod.snd ha
      cases hsnd
    · obtain ⟨_, ha⟩ := (p_bad.mem_factorSet_iff _).mp hf
      dsimp [p_bad] at ha
      have h1 : (1 : Fin (({4} : Finset ℕ).card + 1)) = p_bad.extOrder (cyclicNext g1) :=
        congrArg Prod.fst ha
      rw [hext, hnxt1] at h1
      have hval := congrArg Fin.val h1
      simp [hc1] at hval
  exact Finset.Subset.antisymm (fun x hx ↦ by
    rcases Finset.mem_insert.mp (hsub_pin hx) with rfl | hx4
    · simp
    · exact absurd (Finset.mem_singleton.mp hx4 ▸ hx) hnot4) (Finset.singleton_subset_iff.mpr h5)

/-- Boundary witness showing `S ∈ admissiblePinnacleSets n` cannot be weakened to
`IsAdmissiblePinnacleSet S` in `pinnaclePermCount_eq_dale_sum`: at `n = 1` and `S = {3}`,
`pinnaclePermCount {3} 1 = 0` whereas the rational dale-subset summation evaluates to `1 / 2 ≠ 0`.
-/
theorem pinnaclePermCount_three_one_ne_dale_sum :
    1 ≤ (1 : ℕ) ∧ IsAdmissiblePinnacleSet {3} ∧ ({3} : Finset ℕ) ∉ admissiblePinnacleSets 1 ∧
      (pinnaclePermCount {3} 1 : ℚ) ≠
        (2 : ℚ) ^ ((1 : ℤ) - 2 * (({3} : Finset ℕ).card : ℤ) - 1) *
          ∑ B ∈ Finset.univ.filter
              (fun B : Finset (DaleElem ({3} : Finset ℕ).card) ↦
                B.card ≤ ({3} : Finset ℕ).card),
            (-1 : ℚ) ^ B.card * ((({3} : Finset ℕ).card - B.card).factorial : ℚ) *
              (∏ i ∈ Finset.range B.card,
                ((({3} : Finset ℕ).card : ℚ) + 1 - (i : ℚ) -
                  (daleSubRank B (B.card - i) : ℚ))) *
              (∏ i ∈ Finset.range (({3} : Finset ℕ).card + 1),
                ((({3} : Finset ℕ).card : ℚ) + 1 - (i : ℚ) -
                  (daleCountGe B (i + 1) : ℚ)) ^ pinnacleGap {3} 1 i) := by
  have hp0 : pinnaclePermCount {3} 1 = 0 := by decide
  have hcard : ({3} : Finset ℕ).card = 1 := rfl
  have hs1 : pinnacleBoundary {3} 1 1 = 3 := by
    rw [pinnacleBoundary_of_lt {3} 1 Nat.one_pos (by simp)]
    exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {3} rfl _)
  have hg0 : pinnacleGap {3} 1 0 = 2 := by
    rw [pinnacleGap_def, pinnacleBoundary_zero, hs1]
  have hg1 : pinnacleGap {3} 1 1 = 0 := by
    rw [pinnacleGap_def, show (1 + 1 : ℕ) = ({3} : Finset ℕ).card + 1 from rfl,
      pinnacleBoundary_card_add_one, hs1]
  refine ⟨le_rfl, by decide, by decide, ?_⟩
  rw [hp0]
  change ((0 : ℕ) : ℚ) ≠
    (2 : ℚ) ^ ((1 : ℤ) - 2 * (1 : ℤ) - 1) *
      ∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem 1) ↦ B.card ≤ 1),
        (-1 : ℚ) ^ B.card * ((1 - B.card).factorial : ℚ) *
          (∏ i ∈ Finset.range B.card,
            ((1 : ℚ) + 1 - (i : ℚ) - (daleSubRank B (B.card - i) : ℚ))) *
          (∏ i ∈ Finset.range (1 + 1),
            ((1 : ℚ) + 1 - (i : ℚ) - (daleCountGe B (i + 1) : ℚ)) ^ pinnacleGap {3} 1 i)
  let e1l : DaleElem 1 := ⟨0, .left⟩
  let e1r : DaleElem 1 := ⟨0, .right⟩
  let L₁ : List (Finset (DaleElem 1)) := [∅, {e1l}, {e1r}]
  have hL_nd : L₁.Nodup := by decide
  have hL_set : L₁.toFinset = Finset.univ.filter (fun B : Finset (DaleElem 1) ↦ B.card ≤ 1) := by
    decide
  rw [← hL_set, List.sum_toFinset _ hL_nd]
  have hr_l : daleSubRank {e1l} 1 = 1 := daleSubRank_singleton e1l
  have hr_r : daleSubRank {e1r} 1 = 1 := daleSubRank_singleton e1r
  have hc_01 : daleCountGe (∅ : Finset (DaleElem 1)) 1 = 0 := by decide
  have hc_02 : daleCountGe (∅ : Finset (DaleElem 1)) 2 = 0 := by decide
  have hc_l1 : daleCountGe {e1l} 1 = 1 := by decide
  have hc_l2 : daleCountGe {e1l} 2 = 0 := by decide
  have hc_r1 : daleCountGe {e1r} 1 = 1 := by decide
  have hc_r2 : daleCountGe {e1r} 2 = 0 := by decide
  simp only [L₁, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_empty,
    Finset.card_singleton, Finset.range_zero, Finset.prod_empty, Finset.range_one,
    Finset.prod_singleton, Finset.prod_range_succ, Nat.sub_zero, Nat.sub_self, hr_l, hr_r, hc_01,
    hc_02, hc_l1, hc_l2, hc_r1, hc_r2, hg0, hg1]
  norm_num

end Benchmark

end Papers.arxiv_2105_10388
