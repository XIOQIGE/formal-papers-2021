module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12900.Defs

/-!
# Monotone Girth Threshold, Backtracking Noisy Binary Search, and Causal Markov Bounds

This module provides the combinatorics and probability engine for Theorem 6
(`main.tex`, Section 3.3, ``) of `arXiv:2111.12900`:

- **Section 1 (Monotone girth threshold)**: `girthThreshold`, `decodeGirthThreshold`, and
  `exists_dep_card_succ_iff_girthThreshold_le` reducing `matroidGirth M` to locating a single
  threshold `t* ∈ {0, …, n}` under the monotone predicate
  `k ↦ ∃ S : Finset (Fin n), S.card = k + 1 ∧ ¬ M.Indep S`.
- **Section 2 (Backtracking noisy binary search)**: `SearchPos`, `searchStep`, `searchPotential`,
  `walkPos`, and `walkPos_idx_eq_of_wrong_le` proving that a Feige–Raghavan–Peleg–Upfal random walk
  on a depth-`d` tree with tails recovers `t*` whenever the number of wrong individual tests `W`
  satisfies `2 * W + d ≤ K`.
- **Section 3 (Causal product probability)**: `sum_prod_causal_eq_one` and `sum_filter_bad_le`
  bounding marginal error probabilities along adaptive transcript distributions.
-/

public section

namespace Papers.arxiv_2111_12900

open Finset

/-! ### Section 1: Monotone Girth Threshold Characterization -/

section GirthThreshold

/-- Monotone threshold `t* ∈ {0, …, n}` encoding `matroidGirth M`: equals `n` when `M` is free
(`matroidGirth M = ⊤`), and `g - 1` when `matroidGirth M = (g : ℕ∞)` with `1 ≤ g ≤ n`. -/
noncomputable def girthThreshold {n : ℕ} (M : Matroid (Fin n)) : ℕ :=
  if matroidGirth M = ⊤ then n else (matroidGirth M).toNat - 1

/-- Decode a threshold `t ∈ {0, …, n}` back to `ℕ∞`: `t < n` maps to `((t + 1 : ℕ) : ℕ∞)`, and
`t ≥ n` maps to `⊤`. -/
def decodeGirthThreshold (n t : ℕ) : ℕ∞ :=
  if t < n then ((t + 1 : ℕ) : ℕ∞) else ⊤

/-- If `M : Matroid (Fin n)` with `M.E = Set.univ` is not free, its girth is finite and lies in
`{1, …, n}`. -/
theorem matroidGirth_eq_nat_of_ne_top {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (hne : matroidGirth M ≠ ⊤) :
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ n ∧ matroidGirth M = (g : ℕ∞) := by
  obtain ⟨C, hC, _, hCeq⟩ := exists_isCircuit_encard_eq_matroidGirth (lt_top_iff_ne_top.mpr hne)
  set Cf := Set.Finite.toFinset (Set.toFinite C)
  have hCf_eq : (Cf : Set (Fin n)) = C := Set.Finite.coe_toFinset _
  have hg : matroidGirth M = (Cf.card : ℕ∞) := by
    rw [← hCeq, ← hCf_eq, Set.encard_coe_eq_coe_finsetCard]
  have hpos : 1 ≤ Cf.card := by
    by_contra h0
    have hemp : Cf = ∅ := Finset.card_eq_zero.mp (by omega)
    have hCe : C = ∅ := by rw [← hCf_eq, hemp, Finset.coe_empty]
    rw [hCe] at hC
    exact hC.nonempty.ne_empty rfl
  have hle : Cf.card ≤ n := by
    have := Finset.card_le_univ Cf
    simpa [Fintype.card_fin] using this
  have _ := hE
  exact ⟨Cf.card, hpos, hle, hg⟩

/-- `girthThreshold M ≤ n` for every `M : Matroid (Fin n)` with `M.E = Set.univ`. -/
theorem girthThreshold_le {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    girthThreshold M ≤ n := by
  by_cases htop : matroidGirth M = ⊤
  · simp [girthThreshold, htop]
  · obtain ⟨g, _, hgn, hg⟩ := matroidGirth_eq_nat_of_ne_top M hE htop
    have hval : girthThreshold M = g - 1 := by
      simp only [girthThreshold, hg, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
    omega

/-- `decodeGirthThreshold n (girthThreshold M)` recovers `matroidGirth M` exactly. -/
theorem decodeGirthThreshold_girthThreshold {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) :
    decodeGirthThreshold n (girthThreshold M) = matroidGirth M := by
  by_cases htop : matroidGirth M = ⊤
  · simp [girthThreshold, decodeGirthThreshold, htop]
  · obtain ⟨g, hg1, hgn, hg⟩ := matroidGirth_eq_nat_of_ne_top M hE htop
    have hval : girthThreshold M = g - 1 := by
      simp only [girthThreshold, hg, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
    have hlt : g - 1 < n := by omega
    rw [hval, decodeGirthThreshold, ite_eq_left hlt, hg]
    have hadd : g - 1 + 1 = g := by omega
    rw [hadd]

/-- Monotone threshold equivalence: for `k < n`, there exists a dependent `(k + 1)`-subset of
`Fin n` in `M` if and only if `girthThreshold M ≤ k`. -/
theorem exists_dep_card_succ_iff_girthThreshold_le {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) {k : ℕ} (hk : k < n) :
    (∃ S : Finset (Fin n), S.card = k + 1 ∧ ¬ M.Indep (S : Set (Fin n))) ↔
      girthThreshold M ≤ k := by
  by_cases htop : matroidGirth M = ⊤
  · have hfree : ∀ S : Finset (Fin n), M.Indep (S : Set (Fin n)) := by
      intro S
      by_contra hdep
      have hdep' : M.Dep (S : Set (Fin n)) := Matroid.dep_iff.mpr ⟨hdep, by simp [hE]⟩
      obtain ⟨C, hCS, hC⟩ := hdep'.exists_isCircuit_subset
      have hle : matroidGirth M ≤ C.encard := matroidGirth_le_of_isCircuit hC
      have hfin : C.encard < ⊤ := (Set.toFinite C).encard_lt_top
      rw [htop] at hle
      exact not_lt_of_ge hle hfin
    simp only [girthThreshold, htop, ↓reduceIte]
    constructor
    · rintro ⟨S, _, hnot⟩; exact (hnot (hfree S)).elim
    · intro hle; omega
  · obtain ⟨g, hg1, hgn, hg⟩ := matroidGirth_eq_nat_of_ne_top M hE htop
    have hth : girthThreshold M = g - 1 := by
      simp only [girthThreshold, hg, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
    rw [hth]
    constructor
    · rintro ⟨S, hScard, hnot⟩
      have hdep' : M.Dep (S : Set (Fin n)) := Matroid.dep_iff.mpr ⟨hnot, by simp [hE]⟩
      obtain ⟨C, hCS, hC⟩ := hdep'.exists_isCircuit_subset
      have hle : (g : ℕ∞) ≤ (S.card : ℕ∞) := by
        calc
          (g : ℕ∞) = matroidGirth M := hg.symm
          _ ≤ C.encard := matroidGirth_le_of_isCircuit hC
          _ ≤ (S : Set (Fin n)).encard := Set.encard_le_encard hCS
          _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
      have hgle : g ≤ k + 1 := by
        rw [hScard] at hle
        exact_mod_cast hle
      omega
    · intro hle
      obtain ⟨C, hC, _, hCeq⟩ :=
        exists_isCircuit_encard_eq_matroidGirth (lt_top_iff_ne_top.mpr htop)
      set Cf := Set.Finite.toFinset (Set.toFinite C)
      have hCf_eq : (Cf : Set (Fin n)) = C := Set.Finite.coe_toFinset _
      have hCf_card : Cf.card = g := by
        have h1 : (Cf.card : ℕ∞) = (g : ℕ∞) := by
          rw [← Set.encard_coe_eq_coe_finsetCard, hCf_eq, hCeq, hg]
        exact_mod_cast h1
      have hrem : k + 1 - g ≤ (Finset.univ \ Cf).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hCf_card]
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint Cf T := by
        rw [Finset.disjoint_left]
        intro x hxC hxT
        exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxC
      refine ⟨Cf ∪ T, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hCf_card, hTcard]
        omega
      · intro hind
        have hCind : M.Indep C := by
          rw [← hCf_eq]
          exact hind.subset (Finset.coe_subset.mpr Finset.subset_union_left)
        exact hC.dep.not_indep hCind

end GirthThreshold

/-! ### Section 2: Noisy Binary Search with Backtracking -/

section NoisyBinarySearch

/-- A node in the depth-`d` binary search tree extended by infinite tails beneath each leaf.
For `depth ≤ d`, `idx < 2 ^ depth` indexes the node at level `depth`; for `depth > d`,
`idx < 2 ^ d` indexes the leaf whose tail we are descending. -/
structure SearchPos where
  /-- Current depth (tree level if `≤ d`, or `d +` tail depth if `> d`). -/
  depth : ℕ
  /-- Horizontal index at `min depth d`. -/
  idx : ℕ
  deriving DecidableEq

/-- Validity invariant for a search position in a depth-`d` tree with tails. -/
def validPos (d : ℕ) (s : SearchPos) : Prop :=
  s.idx < 2 ^ (min s.depth d)

/-- Unique ancestor of leaf `t*` at tree level `u ≤ d`. -/
def anc (d t u : ℕ) : ℕ :=
  t / 2 ^ (d - u)

/-- Left endpoint of the leaf interval represented by `s`. -/
def posLeft (d : ℕ) (s : SearchPos) : ℕ :=
  s.idx * 2 ^ (d - min s.depth d)

/-- Right endpoint (exclusive) of the leaf interval represented by `s`. -/
def posRight (d : ℕ) (s : SearchPos) : ℕ :=
  (s.idx + 1) * 2 ^ (d - min s.depth d)

/-- Midpoint of the leaf interval represented by an internal node `s` (`s.depth < d`). -/
def posMid (d : ℕ) (s : SearchPos) : ℕ :=
  posLeft d s + 2 ^ (d - s.depth - 1)

/-- Whether `s` lies on the target ray from the root `(0, 0)` through leaf `(d, t*)` and down its
tail. -/
def onRay (d t : ℕ) (s : SearchPos) : Prop :=
  s.idx = anc d t (min s.depth d)

/-- Parent of `s` in the tree-with-tails (fixing `(0, 0)`). -/
def parentPos (d : ℕ) (s : SearchPos) : SearchPos :=
  if s.depth = 0 then ⟨0, 0⟩
  else if s.depth ≤ d then ⟨s.depth - 1, s.idx / 2⟩
  else ⟨s.depth - 1, s.idx⟩

/-- One step of the backtracking binary search walk given the 3 noisy boolean test outcomes
`(bL, bR, bM)` corresponding to `(t* < L, t* < R, t* < mid)`. -/
def searchStep (d : ℕ) (s : SearchPos) (bL bR bM : Bool) : SearchPos :=
  if bL = true ∨ bR = false then parentPos d s
  else if s.depth < d then
    if bM = true then ⟨s.depth + 1, 2 * s.idx⟩
    else ⟨s.depth + 1, 2 * s.idx + 1⟩
  else ⟨s.depth + 1, s.idx⟩

/-- Recursive signed potential `H(s) : ℤ` measuring progress along the target ray minus off-ray
distance. -/
def searchPotential (d t : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k + 1, idx =>
    if idx = anc d t (min (k + 1) d) then (k + 1 : ℤ)
    else searchPotential d t k (if k + 1 ≤ d then idx / 2 else idx) - 1

/-- `anc` halves when stepping up one tree level. -/
private theorem anc_div_two {d t u : ℕ} (hu : u < d) :
    anc d t (u + 1) / 2 = anc d t u := by
  unfold anc
  rw [Nat.div_div_eq_div_mul, ← pow_succ, show d - (u + 1) + 1 = d - u by omega]

/-- `idx = anc d t u` iff `t` lies in `[idx * 2^(d - u), (idx + 1) * 2^(d - u))`. -/
private theorem eq_anc_iff {d t u idx : ℕ} :
    idx = anc d t u ↔ idx * 2 ^ (d - u) ≤ t ∧ t < (idx + 1) * 2 ^ (d - u) := by
  have hm : 0 < 2 ^ (d - u) := Nat.two_pow_pos _
  unfold anc
  constructor
  · intro h
    rw [h]
    refine ⟨Nat.div_mul_le_self t _, ?_⟩
    rw [Nat.add_one_mul]
    exact Nat.lt_div_mul_add hm
  · rintro ⟨h1, h2⟩
    symm
    exact Nat.div_eq_of_lt_le h1 (by simpa [Nat.add_one_mul] using h2)

/-- `onRay d t s` iff `t` lies in `[posLeft d s, posRight d s)`. -/
private theorem onRay_iff_interval {d t : ℕ} (s : SearchPos) :
    onRay d t s ↔ posLeft d s ≤ t ∧ t < posRight d s :=
  eq_anc_iff

/-- `validPos d` is preserved by `parentPos d`. -/
private theorem validPos_parentPos {d : ℕ} {s : SearchPos} (hs : validPos d s) :
    validPos d (parentPos d s) := by
  unfold validPos at hs ⊢
  unfold parentPos
  by_cases h0 : s.depth = 0
  · simp [h0]
  · by_cases hle : s.depth ≤ d
    · simp only [h0, hle, ↓reduceIte]
      have h1 : min (s.depth - 1) d = s.depth - 1 := by omega
      have h2 : min s.depth d = s.depth := by omega
      rw [h1]
      rw [h2] at hs
      have hpow : 2 ^ s.depth = 2 ^ (s.depth - 1) * 2 := by
        rw [← pow_succ, show s.depth - 1 + 1 = s.depth by omega]
      rw [hpow] at hs
      omega
    · simp only [h0, hle, ↓reduceIte]
      have h1 : min (s.depth - 1) d = d := by omega
      have h2 : min s.depth d = d := by omega
      rw [h1]
      rwa [h2] at hs

/-- `validPos d` is preserved by `searchStep d`. -/
theorem validPos_searchStep {d : ℕ} {s : SearchPos} (hs : validPos d s) (bL bR bM : Bool) :
    validPos d (searchStep d s bL bR bM) := by
  unfold searchStep
  split_ifs with h1 h2 h3
  · exact validPos_parentPos hs
  · unfold validPos at hs ⊢
    dsimp only
    rw [min_eq_left (by omega : s.depth + 1 ≤ d), pow_succ]
    rw [min_eq_left (by omega : s.depth ≤ d)] at hs
    omega
  · unfold validPos at hs ⊢
    dsimp only
    rw [min_eq_left (by omega : s.depth + 1 ≤ d), pow_succ]
    rw [min_eq_left (by omega : s.depth ≤ d)] at hs
    omega
  · unfold validPos at hs ⊢
    dsimp only
    rw [min_eq_right (by omega : d ≤ s.depth + 1)]
    rwa [min_eq_right (by omega : d ≤ s.depth)] at hs

/-- If `s` is on the target ray, then its parent is also on the target ray. -/
private theorem onRay_parentPos {d t : ℕ} {s : SearchPos} (ht : t < 2 ^ d)
    (hs : onRay d t s) : onRay d t (parentPos d s) := by
  unfold onRay at hs ⊢
  unfold parentPos
  by_cases h0 : s.depth = 0
  · simp [h0, anc, Nat.div_eq_of_lt ht]
  · by_cases hle : s.depth ≤ d
    · simp only [h0, hle, ↓reduceIte]
      have hm1 : min (s.depth - 1) d = s.depth - 1 := by omega
      have hm2 : min s.depth d = s.depth := by omega
      rw [hm1]
      rw [hm2] at hs
      rw [hs, show s.depth = (s.depth - 1) + 1 by omega]
      exact anc_div_two (by omega)
    · simp only [h0, hle, ↓reduceIte]
      have hm1 : min (s.depth - 1) d = d := by omega
      have hm2 : min s.depth d = d := by omega
      rw [hm1]
      rwa [hm2] at hs

/-- On the target ray, `searchPotential` equals `s.depth`. -/
private theorem searchPotential_of_onRay {d t : ℕ} {s : SearchPos} (hs : onRay d t s) :
    searchPotential d t s.depth s.idx = (s.depth : ℤ) := by
  rcases s with ⟨depth, idx⟩
  cases depth with
  | zero => rfl
  | succ k =>
    unfold onRay at hs
    dsimp only at hs
    simp [searchPotential, hs]

/-- Off the target ray, `searchPotential` satisfies `H(s) = H(parentPos d s) - 1`. -/
private theorem searchPotential_of_not_onRay {d t : ℕ} {s : SearchPos} (ht : t < 2 ^ d)
    (hval : validPos d s) (hnot : ¬ onRay d t s) :
    searchPotential d t s.depth s.idx =
      searchPotential d t (parentPos d s).depth (parentPos d s).idx - 1 := by
  rcases s with ⟨depth, idx⟩
  cases depth with
  | zero =>
    exfalso
    apply hnot
    unfold onRay anc
    unfold validPos at hval
    have hidx0 : idx = 0 := by simp at hval; omega
    simp [hidx0, Nat.div_eq_of_lt ht]
  | succ k =>
    unfold onRay at hnot
    dsimp only at hnot
    simp only [searchPotential, hnot, ↓reduceIte, parentPos, Nat.succ_ne_zero,
      Nat.add_sub_cancel]
    split_ifs <;> rfl

/-- Any valid position off the target ray has `searchPotential < d` (when `1 ≤ d`). -/
private theorem searchPotential_lt_of_not_onRay {d t : ℕ} (hd : 1 ≤ d) (ht : t < 2 ^ d) :
    ∀ (depth idx : ℕ), validPos d ⟨depth, idx⟩ → ¬ onRay d t ⟨depth, idx⟩ →
      searchPotential d t depth idx < (d : ℤ) := by
  intro depth
  induction depth with
  | zero =>
    intro idx _ _
    simp only [searchPotential]
    omega
  | succ k ih =>
    intro idx hval hnot
    have heq := searchPotential_of_not_onRay ht hval hnot
    rw [heq]
    set p := parentPos d ⟨k + 1, idx⟩
    have hp_val : validPos d p := validPos_parentPos hval
    have hp_dep : p.depth = k := by
      simp only [p, parentPos, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs <;> rfl
    by_cases hpon : onRay d t p
    · rw [searchPotential_of_onRay hpon, hp_dep]
      have hklt : k < d := by
        by_contra hge
        apply hnot
        have hgt : ¬ k + 1 ≤ d := by omega
        have hp_idx : p.idx = idx := by simp [p, parentPos, hgt]
        unfold onRay at hpon ⊢
        rw [hp_dep, hp_idx] at hpon
        have hm1 : min k d = d := by omega
        have hm2 : min (k + 1) d = d := by omega
        rw [hm1] at hpon
        rwa [hm2]
      omega
    · have hlt := ih p.idx (by rw [← hp_dep]; exact hp_val) (by rw [← hp_dep]; exact hpon)
      rw [← hp_dep] at hlt
      omega

/-- If `searchPotential d t s.depth s.idx ≥ d`, then `s` lies on the tail of leaf `t`
(`s.depth ≥ d` and `s.idx = t`). -/
theorem depth_ge_and_idx_eq_of_potential_ge {d t : ℕ} (hd : 1 ≤ d) (ht : t < 2 ^ d)
    {s : SearchPos} (hval : validPos d s)
    (hge : (d : ℤ) ≤ searchPotential d t s.depth s.idx) :
    d ≤ s.depth ∧ s.idx = t := by
  have hon : onRay d t s := by
    by_contra hnot
    exact not_lt_of_ge hge (searchPotential_lt_of_not_onRay hd ht s.depth s.idx hval hnot)
  rw [searchPotential_of_onRay hon] at hge
  have hdle : d ≤ s.depth := by omega
  unfold onRay anc at hon
  have hm : min s.depth d = d := min_eq_right hdle
  rw [hm, Nat.sub_self, pow_zero, Nat.div_one] at hon
  exact ⟨hdle, hon⟩

/-- Every transition `searchStep d s bL bR bM` decreases `searchPotential` by at most `1`. -/
theorem searchPotential_step_ge {d t : ℕ} (ht : t < 2 ^ d) {s : SearchPos} (hval : validPos d s)
    (bL bR bM : Bool) :
    searchPotential d t s.depth s.idx - 1 ≤
      searchPotential d t (searchStep d s bL bR bM).depth (searchStep d s bL bR bM).idx := by
  unfold searchStep
  split_ifs with h1 h2 h3
  · by_cases hon : onRay d t s
    · rw [searchPotential_of_onRay hon, searchPotential_of_onRay (onRay_parentPos ht hon)]
      unfold parentPos
      split_ifs <;> dsimp only <;> omega
    · rw [searchPotential_of_not_onRay ht hval hon]
      omega
  · set c : SearchPos := ⟨s.depth + 1, 2 * s.idx⟩
    have hc_par : parentPos d c = s := by
      simp [c, parentPos, show s.depth + 1 ≤ d by omega]
    by_cases hcon : onRay d t c
    · have hson : onRay d t s := hc_par ▸ onRay_parentPos ht hcon
      rw [searchPotential_of_onRay hcon, searchPotential_of_onRay hson]
      dsimp [c]; omega
    · have hc_val : validPos d c := by
        unfold validPos at hval ⊢
        dsimp [c]
        rw [min_eq_left (by omega : s.depth + 1 ≤ d), pow_succ]
        rw [min_eq_left (by omega : s.depth ≤ d)] at hval
        omega
      rw [searchPotential_of_not_onRay ht hc_val hcon, hc_par]
  · set c : SearchPos := ⟨s.depth + 1, 2 * s.idx + 1⟩
    have hc_par : parentPos d c = s := by
      simp only [c, parentPos, Nat.succ_ne_zero, ↓reduceIte, show s.depth + 1 ≤ d by omega,
        Nat.add_sub_cancel]
      rcases s with ⟨depth, idx⟩
      congr 1
      dsimp only
      omega
    by_cases hcon : onRay d t c
    · have hson : onRay d t s := hc_par ▸ onRay_parentPos ht hcon
      rw [searchPotential_of_onRay hcon, searchPotential_of_onRay hson]
      dsimp [c]; omega
    · have hc_val : validPos d c := by
        unfold validPos at hval ⊢
        dsimp [c]
        rw [min_eq_left (by omega : s.depth + 1 ≤ d), pow_succ]
        rw [min_eq_left (by omega : s.depth ≤ d)] at hval
        omega
      rw [searchPotential_of_not_onRay ht hc_val hcon, hc_par]
  · set c : SearchPos := ⟨s.depth + 1, s.idx⟩
    have hc_par : parentPos d c = s := by
      simp [c, parentPos, show ¬ s.depth + 1 ≤ d by omega]
    by_cases hcon : onRay d t c
    · have hson : onRay d t s := hc_par ▸ onRay_parentPos ht hcon
      rw [searchPotential_of_onRay hcon, searchPotential_of_onRay hson]
      dsimp [c]; omega
    · have hc_val : validPos d c := by
        unfold validPos at hval ⊢
        dsimp [c]
        rw [min_eq_right (by omega : d ≤ s.depth + 1)]
        rw [min_eq_right (by omega : d ≤ s.depth)] at hval
        exact hval
      rw [searchPotential_of_not_onRay ht hc_val hcon, hc_par]

/-- An error-free step (`bL = decide (t < L)`, `bR = decide (t < R)`, `bM = decide (t < mid)`)
increases `searchPotential` by exactly `+1`. -/
theorem searchPotential_good_step {d t : ℕ} (ht : t < 2 ^ d) {s : SearchPos}
    (hval : validPos d s) :
    searchPotential d t
        (searchStep d s (decide (t < posLeft d s)) (decide (t < posRight d s))
          (decide (t < posMid d s))).depth
        (searchStep d s (decide (t < posLeft d s)) (decide (t < posRight d s))
          (decide (t < posMid d s))).idx =
      searchPotential d t s.depth s.idx + 1 := by
  by_cases hon : onRay d t s
  · have ⟨hL, hR⟩ := (onRay_iff_interval s).mp hon
    have hbL : decide (t < posLeft d s) = false := decide_eq_false (not_lt_of_ge hL)
    have hbR : decide (t < posRight d s) = true := decide_eq_true hR
    simp only [searchStep, hbL, hbR, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte]
    by_cases hlt : s.depth < d
    · simp only [hlt, ↓reduceIte]
      have hpow : 2 ^ (d - s.depth) = 2 * 2 ^ (d - s.depth - 1) := by
        rw [mul_comm, ← pow_succ, show d - s.depth - 1 + 1 = d - s.depth by omega]
      have hL_eq : posLeft d s = (2 * s.idx) * 2 ^ (d - (s.depth + 1)) := by
        unfold posLeft
        rw [min_eq_left hlt.le, hpow]
        have : d - s.depth - 1 = d - (s.depth + 1) := by omega
        rw [this]; ring
      have hM_eq : posMid d s = (2 * s.idx + 1) * 2 ^ (d - (s.depth + 1)) := by
        unfold posMid
        rw [hL_eq, show d - s.depth - 1 = d - (s.depth + 1) by omega]
        ring
      have hR_eq : posRight d s = (2 * s.idx + 2) * 2 ^ (d - (s.depth + 1)) := by
        unfold posRight
        rw [min_eq_left hlt.le, hpow]
        have : d - s.depth - 1 = d - (s.depth + 1) := by omega
        rw [this]; ring
      by_cases hM : t < posMid d s
      · simp only [decide_eq_true hM, ↓reduceIte]
        have hon' : onRay d t ⟨s.depth + 1, 2 * s.idx⟩ := by
          rw [onRay_iff_interval]
          unfold posLeft posRight
          dsimp only
          rw [min_eq_left (by omega : s.depth + 1 ≤ d)]
          exact ⟨hL_eq ▸ hL, hM_eq ▸ hM⟩
        rw [searchPotential_of_onRay hon', searchPotential_of_onRay hon]
        push_cast; ring
      · simp only [decide_eq_false hM, Bool.false_eq_true, ↓reduceIte]
        have hon' : onRay d t ⟨s.depth + 1, 2 * s.idx + 1⟩ := by
          rw [onRay_iff_interval]
          unfold posLeft posRight
          dsimp only
          rw [min_eq_left (by omega : s.depth + 1 ≤ d)]
          exact ⟨hM_eq ▸ Nat.le_of_not_lt hM, hR_eq ▸ hR⟩
        rw [searchPotential_of_onRay hon', searchPotential_of_onRay hon]
        push_cast; ring
    · simp only [hlt, ↓reduceIte]
      have hon' : onRay d t ⟨s.depth + 1, s.idx⟩ := by
        unfold onRay at hon ⊢
        dsimp only
        rw [min_eq_right (by omega : d ≤ s.depth + 1)]
        rwa [min_eq_right (by omega : d ≤ s.depth)] at hon
      rw [searchPotential_of_onRay hon', searchPotential_of_onRay hon]
      push_cast; ring
  · have hnotint : ¬ (posLeft d s ≤ t ∧ t < posRight d s) := fun h =>
      hon ((onRay_iff_interval s).mpr h)
    have hcond : decide (t < posLeft d s) = true ∨ decide (t < posRight d s) = false := by
      by_cases hL : t < posLeft d s
      · exact Or.inl (decide_eq_true hL)
      · right
        apply decide_eq_false
        intro hR
        exact hnotint ⟨Nat.le_of_not_lt hL, hR⟩
    simp only [searchStep, hcond, ↓reduceIte]
    rw [searchPotential_of_not_onRay ht hval hon]
    ring

/-- Position after running `s` steps of `searchStep` driven by a boolean transcript
`bits : Fin (3 * K) → Bool`. -/
def walkPos (d K : ℕ) (bits : Fin (3 * K) → Bool) : (s : ℕ) → s ≤ K → SearchPos
  | 0, _ => ⟨0, 0⟩
  | s + 1, hs =>
    searchStep d (walkPos d K bits s (by omega))
      (bits ⟨3 * s, by omega⟩) (bits ⟨3 * s + 1, by omega⟩) (bits ⟨3 * s + 2, by omega⟩)

/-- `walkPos` depends only on transcript bits with index `< 3 * s`. -/
theorem walkPos_congr {d K : ℕ} {bits₁ bits₂ : Fin (3 * K) → Bool} (s : ℕ) (hs : s ≤ K)
    (heq : ∀ i : Fin (3 * K), i.val < 3 * s → bits₁ i = bits₂ i) :
    walkPos d K bits₁ s hs = walkPos d K bits₂ s hs := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [walkPos]
    rw [ih (by omega) (fun i hi => heq i (by omega)),
      heq ⟨3 * s, by omega⟩ (by dsimp only; omega),
      heq ⟨3 * s + 1, by omega⟩ (by dsimp only; omega),
      heq ⟨3 * s + 2, by omega⟩ (by dsimp only; omega)]

/-- `walkPos` preserves `validPos d`. -/
theorem validPos_walkPos {d K : ℕ} (bits : Fin (3 * K) → Bool) (s : ℕ) (hs : s ≤ K) :
    validPos d (walkPos d K bits s hs) := by
  induction s with
  | zero => simp [walkPos, validPos]
  | succ s ih => exact validPos_searchStep (ih (by omega)) _ _ _

/-- Test specification for stage `j : Fin (3 * K)` of the girth search: either `Sum.inl k`
(test `hasDepOfCard M (k.val + 1)` via `repeatOrStage`) or `Sum.inr b` (deterministic constant
answer `b`). -/
def girthQuerySpec (n d : ℕ) (pos : SearchPos) (c : ℕ) : Fin n ⊕ Bool :=
  if c = 0 then
    if posLeft d pos = 0 then Sum.inr false
    else if h : posLeft d pos - 1 < n then Sum.inl ⟨posLeft d pos - 1, h⟩
    else Sum.inr true
  else if c = 1 then
    if h : posRight d pos - 1 < n then Sum.inl ⟨posRight d pos - 1, h⟩
    else Sum.inr true
  else
    if pos.depth < d then
      if h : posMid d pos - 1 < n then Sum.inl ⟨posMid d pos - 1, h⟩
      else Sum.inr true
    else Sum.inr false

/-- True boolean value of a test specification `spec` when the threshold is `t*`. -/
def specTrueVal {n : ℕ} (t : ℕ) : Fin n ⊕ Bool → Bool
  | Sum.inl k => decide (t ≤ k.val)
  | Sum.inr b => b

/-- Value of `specTrueVal` on a subset-size query `Sum.inl k`. -/
@[simp] theorem specTrueVal_inl {n : ℕ} (t : ℕ) (k : Fin n) :
    specTrueVal t (Sum.inl k) = decide (t ≤ k.val) := by
  rfl

/-- Value of `specTrueVal` on a deterministic boolean query `Sum.inr b`. -/
@[simp] theorem specTrueVal_inr {n : ℕ} (t : ℕ) (b : Bool) :
    specTrueVal (n := n) t (Sum.inr b) = b := by
  rfl

/-- Exact agreement between `specTrueVal t (girthQuerySpec n d pos c)` and the interval comparisons
`(t < L, t < R, t < mid)` for any `t ≤ n`. -/
theorem specTrueVal_girthQuerySpec {n d t : ℕ} (htn : t ≤ n) (pos : SearchPos) :
    specTrueVal t (girthQuerySpec n d pos 0) = decide (t < posLeft d pos) ∧
    specTrueVal t (girthQuerySpec n d pos 1) = decide (t < posRight d pos) ∧
    (pos.depth < d → specTrueVal t (girthQuerySpec n d pos 2) = decide (t < posMid d pos)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold girthQuerySpec
    simp only [↓reduceIte]
    split_ifs with h0 hlt
    · simp [specTrueVal, h0]
    · simp only [specTrueVal, decide_eq_decide]; omega
    · simp only [specTrueVal, true_eq_decide_iff]; omega
  · unfold girthQuerySpec
    simp only [one_ne_zero, ↓reduceIte]
    have hRpos : 0 < posRight d pos := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    split_ifs with hlt
    · simp only [specTrueVal, decide_eq_decide]; omega
    · simp only [specTrueVal, true_eq_decide_iff]; omega
  · intro hlt_d
    unfold girthQuerySpec
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hlt_d]
    have hMpos : 0 < posMid d pos := by
      unfold posMid
      exact Nat.add_pos_right _ (Nat.two_pow_pos _)
    split_ifs with hlt
    · simp only [specTrueVal, decide_eq_decide]; omega
    · simp only [specTrueVal, true_eq_decide_iff]; omega

/-- Computable boolean indicator of whether stage `j : Fin (3 * K)` of transcript `bits` gave the
wrong boolean relative to `specTrueVal t`. -/
def stageWrong (n d K t : ℕ) (bits : Fin (3 * K) → Bool) (j : Fin (3 * K)) : Bool :=
  decide (bits j ≠ specTrueVal t (girthQuerySpec n d
    (walkPos d K bits (j.val / 3) (by omega)) (j.val % 3)))

/-- Unfolding characterization of `stageWrong n d K t bits j = true`. -/
theorem stageWrong_eq_true_iff {n d K t : ℕ} (bits : Fin (3 * K) → Bool) (j : Fin (3 * K)) :
    stageWrong n d K t bits j = true ↔
      bits j ≠ specTrueVal t (girthQuerySpec n d
        (walkPos d K bits (j.val / 3) (by omega)) (j.val % 3)) := by
  simp [stageWrong]

/-- Potential lower bound: after `s ≤ K` steps, `searchPotential` is at least `s - 2 * wrong`,
where `wrong` counts individual wrong tests among the first `3 * s` stages. -/
theorem searchPotential_walkPos_ge {n d K t : ℕ} (htn : t ≤ n) (htd : t < 2 ^ d)
    (bits : Fin (3 * K) → Bool) (s : ℕ) (hs : s ≤ K) :
    (s : ℤ) - 2 * ((Finset.univ.filter fun j : Fin (3 * K) =>
        j.val < 3 * s ∧ stageWrong n d K t bits j = true).card : ℤ) ≤
      searchPotential d t (walkPos d K bits s hs).depth (walkPos d K bits s hs).idx := by
  induction s with
  | zero =>
    simp [walkPos, searchPotential]
  | succ s ih =>
    set prev := walkPos d K bits s (by omega)
    have hprev_val : validPos d prev := validPos_walkPos bits s (by omega)
    set b0 := bits ⟨3 * s, by omega⟩
    set b1 := bits ⟨3 * s + 1, by omega⟩
    set b2 := bits ⟨3 * s + 2, by omega⟩
    set j0 : Fin (3 * K) := ⟨3 * s, by omega⟩
    set j1 : Fin (3 * K) := ⟨3 * s + 1, by omega⟩
    set j2 : Fin (3 * K) := ⟨3 * s + 2, by omega⟩
    set S_old := Finset.univ.filter fun j : Fin (3 * K) =>
      j.val < 3 * s ∧ stageWrong n d K t bits j = true
    set S_new := Finset.univ.filter fun j : Fin (3 * K) =>
      j.val < 3 * (s + 1) ∧ stageWrong n d K t bits j = true
    have hsub : S_old ⊆ S_new := by
      intro j hj
      simp only [S_old, S_new, mem_filter, mem_univ, true_and] at hj ⊢
      exact ⟨by omega, hj.2⟩
    have hspec := specTrueVal_girthQuerySpec (d := d) htn prev
    have hdiv0 : j0.val / 3 = s := by dsimp [j0]; omega
    have hmod0 : j0.val % 3 = 0 := by dsimp [j0]; omega
    have hdiv1 : j1.val / 3 = s := by dsimp [j1]; omega
    have hmod1 : j1.val % 3 = 1 := by dsimp [j1]; omega
    have hdiv2 : j2.val / 3 = s := by dsimp [j2]; omega
    have hmod2 : j2.val % 3 = 2 := by dsimp [j2]; omega
    have hstep_ge := searchPotential_step_ge htd hprev_val b0 b1 b2
    have hih : (s : ℤ) - 2 * (S_old.card : ℤ) ≤ searchPotential d t prev.depth prev.idx :=
      ih (by omega)
    by_cases hgood : b0 = decide (t < posLeft d prev) ∧ b1 = decide (t < posRight d prev) ∧
        (prev.depth < d → b2 = decide (t < posMid d prev))
    · have hcard_le : S_old.card ≤ S_new.card := Finset.card_le_card hsub
      have hwalk_eq : walkPos d K bits (s + 1) hs =
          searchStep d prev (decide (t < posLeft d prev)) (decide (t < posRight d prev))
            (decide (t < posMid d prev)) := by
        simp only [walkPos]
        change searchStep d prev b0 b1 b2 = _
        rw [hgood.1, hgood.2.1]
        by_cases h2 : prev.depth < d
        · simp [searchStep, h2, hgood.2.2 h2]
        · simp [searchStep, h2]
      rw [hwalk_eq, searchPotential_good_step htd hprev_val]
      omega
    · have hex_wrong : ∃ j ∈ S_new \ S_old, True := by
        by_cases h0 : b0 ≠ decide (t < posLeft d prev)
        · refine ⟨j0, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, trivial⟩
          · simp only [S_new, mem_filter, mem_univ, true_and, stageWrong, decide_eq_true_eq]
            refine ⟨by dsimp [j0]; omega, ?_⟩
            rw [show walkPos d K bits (j0.val / 3) (by omega) = prev from by simp [prev, hdiv0],
              hmod0, hspec.1]
            exact h0
          · simp [S_old, j0]
        · push Not at h0
          by_cases h1 : b1 ≠ decide (t < posRight d prev)
          · refine ⟨j1, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, trivial⟩
            · simp only [S_new, mem_filter, mem_univ, true_and, stageWrong, decide_eq_true_eq]
              refine ⟨by dsimp [j1]; omega, ?_⟩
              rw [show walkPos d K bits (j1.val / 3) (by omega) = prev from by simp [prev, hdiv1],
                hmod1, hspec.2.1]
              exact h1
            · simp [S_old, j1]
          · push Not at h1
            have h2 : prev.depth < d ∧ b2 ≠ decide (t < posMid d prev) := by
              by_contra hnot
              push Not at hnot
              exact hgood ⟨h0, h1, hnot⟩
            refine ⟨j2, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, trivial⟩
            · simp only [S_new, mem_filter, mem_univ, true_and, stageWrong, decide_eq_true_eq]
              refine ⟨by dsimp [j2]; omega, ?_⟩
              rw [show walkPos d K bits (j2.val / 3) (by omega) = prev from by simp [prev, hdiv2],
                hmod2, hspec.2.2 h2.1]
              exact h2.2
            · simp [S_old, j2]
      obtain ⟨j, hj, _⟩ := hex_wrong
      have hlt_card : S_old.card < S_new.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by
          rw [he, Finset.sdiff_self] at hj; exact Finset.notMem_empty j hj⟩)
      simp only [walkPos]
      change _ ≤ searchPotential d t (searchStep d prev b0 b1 b2).depth
        (searchStep d prev b0 b1 b2).idx
      omega

/-- Deterministic correctness criterion: if the total number of wrong individual tests `W` satisfies
`2 * W + d ≤ K`, then `walkPos d K bits K (le_refl K)` ends on the true leaf `t`. -/
theorem walkPos_idx_eq_of_wrong_le {n d K t : ℕ} (hd : 1 ≤ d) (htn : t ≤ n) (htd : t < 2 ^ d)
    (bits : Fin (3 * K) → Bool)
    (hwrong : 2 * (Finset.univ.filter fun j : Fin (3 * K) =>
        stageWrong n d K t bits j = true).card + d ≤ K) :
    (walkPos d K bits K (le_refl K)).idx = t := by
  have hfilt : (Finset.univ.filter fun j : Fin (3 * K) =>
      j.val < 3 * K ∧ stageWrong n d K t bits j = true) =
      Finset.univ.filter fun j : Fin (3 * K) => stageWrong n d K t bits j = true := by
    ext j; simp
  have hge := searchPotential_walkPos_ge htn htd bits K (le_refl K)
  rw [hfilt] at hge
  have hge_d : (d : ℤ) ≤ searchPotential d t (walkPos d K bits K (le_refl K)).depth
      (walkPos d K bits K (le_refl K)).idx := by
    omega
  exact (depth_ge_and_idx_eq_of_potential_ge hd htd (validPos_walkPos bits K (le_refl K)) hge_d).2

end NoisyBinarySearch

/-! ### Section 3: Causal Product Probability and Markov's Inequality -/

section CausalMarkov

/-- Non-dependent `Fin.snoc` appending `a : α` to `h : Fin m → α`. -/
private def snocFn {α : Type*} {m : ℕ} (h : Fin m → α) (a : α) : Fin (m + 1) → α :=
  Fin.snoc (α := fun _ => α) h a

/-- Equivalence splitting `Fin (m + 1) → α` into `(Fin m → α) × α` via `snocFn`. -/
private def snocEquiv (α : Type*) (m : ℕ) : (Fin m → α) × α ≃ (Fin (m + 1) → α) where
  toFun := fun ⟨h, a⟩ => snocFn h a
  invFun := fun f => (Fin.init f, f (Fin.last m))
  left_inv := fun ⟨h, a⟩ => by
    ext i
    · simp [snocFn, Fin.init]
    · simp [snocFn]
  right_inv := fun f => by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snocFn]
    · simp [snocFn, Fin.init]

/-- Any causal transition probability family `p` on `Fin L → α` summing to `1` at every step
defines a normalized product probability distribution summing to `1`. -/
theorem sum_prod_causal_eq_one {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (L : ℕ) (p : Fin L → (Fin L → α) → α → ℝ),
      (∀ (j : Fin L) (h₁ h₂ : Fin L → α), (∀ i < j, h₁ i = h₂ i) → p j h₁ = p j h₂) →
      (∀ (j : Fin L) (h : Fin L → α), ∑ a : α, p j h a = 1) →
      ∑ h : Fin L → α, ∏ j : Fin L, p j h (h j) = 1 := by
  intro L
  induction L with
  | zero =>
    intro p _ _
    simp
  | succ m ih =>
    intro p hcausal hsum
    obtain ⟨a₀⟩ := ‹Nonempty α›
    rw [← Equiv.sum_comp (snocEquiv α m), Fintype.sum_prod_type]
    have hinner : ∀ h : Fin m → α,
        (∑ a : α, ∏ j : Fin (m + 1), p j (snocFn h a) (snocFn h a j)) =
          ∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j) := by
      intro h
      have hterm : ∀ a : α,
          (∏ j : Fin (m + 1), p j (snocFn h a) (snocFn h a j)) =
            (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) *
              p (Fin.last m) (snocFn h a₀) a := by
        intro a
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hp := hcausal j.castSucc (snocFn h a) (snocFn h a₀) (fun i hi => by
            have hlt : i.val < m := lt_trans hi j.isLt
            simp [snocFn, Fin.snoc, hlt])
          rw [hp]
          simp [snocFn]
        · have hp := hcausal (Fin.last m) (snocFn h a) (snocFn h a₀) (fun i hi => by
            have hlt : i.val < m := hi
            simp [snocFn, Fin.snoc, hlt])
          rw [hp]
          simp [snocFn]
      simp_rw [hterm, ← Finset.mul_sum, hsum (Fin.last m) (snocFn h a₀), mul_one]
    dsimp only [snocEquiv, Equiv.coe_fn_mk]
    simp_rw [hinner]
    refine ih (fun j h => p j.castSucc (snocFn h a₀)) ?_ ?_
    · intro j h₁ h₂ heq
      exact hcausal j.castSucc (snocFn h₁ a₀) (snocFn h₂ a₀) (fun i hi => by
        have hlt : i.val < m := lt_trans hi j.isLt
        simp only [snocFn, Fin.snoc, hlt, ↓reduceDIte, cast_eq]
        exact heq ⟨i.val, hlt⟩ hi)
    · intro j h
      exact hsum j.castSucc (snocFn h a₀)

/-- Marginal bound for a causal bad event at step `j₀`: if conditioned on every prefix the event
occurs with probability at most `η`, its total probability is at most `η`. -/
theorem sum_filter_bad_le {α : Type*} [Fintype α] [Nonempty α] :
    ∀ (L : ℕ) (p : Fin L → (Fin L → α) → α → ℝ) (Bad : Fin L → (Fin L → α) → Prop)
      [∀ j, DecidablePred (Bad j)] (η : ℝ),
      (∀ (j : Fin L) (h₁ h₂ : Fin L → α), (∀ i < j, h₁ i = h₂ i) → p j h₁ = p j h₂) →
      (∀ (j : Fin L) (h₁ h₂ : Fin L → α), (∀ i ≤ j, h₁ i = h₂ i) → (Bad j h₁ ↔ Bad j h₂)) →
      (∀ (j : Fin L) (h : Fin L → α) (a : α), 0 ≤ p j h a) →
      (∀ (j : Fin L) (h : Fin L → α), ∑ a : α, p j h a = 1) →
      (∀ (j : Fin L) (h : Fin L → α),
        ∑ a ∈ Finset.univ.filter (fun a : α => Bad j (Function.update h j a)), p j h a ≤ η) →
      ∀ j₀ : Fin L,
        ∑ h ∈ Finset.univ.filter (Bad j₀), ∏ j : Fin L, p j h (h j) ≤ η := by
  intro L
  induction L with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ j₀
    exact Fin.elim0 j₀
  | succ m ih =>
    intro p Bad _ η hcausal hbad_causal hnonneg hsum hη j₀
    classical
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hsplit : (∑ h ∈ Finset.univ.filter (Bad j₀), ∏ j : Fin (m + 1), p j h (h j)) =
        ∑ h : Fin m → α, ∑ a : α,
          if Bad j₀ (snocFn h a) then
            (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) * p (Fin.last m) (snocFn h a₀) a
          else 0 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp (snocEquiv α m), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases hb : Bad j₀ (snocFn h a)
      · have hsnoc : snocEquiv α m (h, a) = snocFn h a := rfl
        simp only [hsnoc, hb, ↓reduceIte, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hp := hcausal j.castSucc (snocFn h a) (snocFn h a₀) (fun i hi => by
            have hlt : i.val < m := lt_trans hi j.isLt
            simp [snocFn, Fin.snoc, hlt])
          rw [hp]
          simp [snocFn]
        · have hp := hcausal (Fin.last m) (snocFn h a) (snocFn h a₀) (fun i hi => by
            have hlt : i.val < m := hi
            simp [snocFn, Fin.snoc, hlt])
          rw [hp]
          simp [snocFn]
      · have hsnoc : snocEquiv α m (h, a) = snocFn h a := rfl
        simp only [hsnoc, hb, ↓reduceIte]
    rw [hsplit]
    refine Fin.lastCases ?_ (fun j' => ?_) j₀
    · have hbound : ∀ h : Fin m → α,
          (∑ a : α, if Bad (Fin.last m) (snocFn h a) then
            (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) * p (Fin.last m) (snocFn h a₀) a
            else 0) ≤
          (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) * η := by
        intro h
        have hfac : (∑ a : α, if Bad (Fin.last m) (snocFn h a) then
            (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) * p (Fin.last m) (snocFn h a₀) a
            else 0) =
            (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) *
              ∑ a ∈ Finset.univ.filter (fun a : α =>
                Bad (Fin.last m) (Function.update (snocFn h a₀) (Fin.last m) a)),
                p (Fin.last m) (snocFn h a₀) a := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hupd : Function.update (snocFn h a₀) (Fin.last m) a = snocFn h a := by
            ext i
            refine Fin.lastCases ?_ (fun k => ?_) i
            · simp [snocFn]
            · simp [snocFn]
          rw [hupd]
          by_cases hb : Bad (Fin.last m) (snocFn h a)
          · rw [ite_eq_left hb, ite_eq_left hb]
          · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (hη (Fin.last m) (snocFn h a₀))
          (Finset.prod_nonneg fun j _ => hnonneg j.castSucc _ _)
      have htot : (∑ h : Fin m → α, ∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) = 1 :=
        sum_prod_causal_eq_one m (fun j h => p j.castSucc (snocFn h a₀))
          (fun j h₁ h₂ heq => hcausal j.castSucc (snocFn h₁ a₀) (snocFn h₂ a₀) (fun i hi => by
            have hlt : i.val < m := lt_trans hi j.isLt
            simp only [snocFn, Fin.snoc, hlt, ↓reduceDIte, cast_eq]
            exact heq ⟨i.val, hlt⟩ hi))
          (fun j h => hsum j.castSucc (snocFn h a₀))
      calc
        ∑ h : Fin m → α, ∑ a : α, _ ≤
            ∑ h : Fin m → α, (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) * η :=
          Finset.sum_le_sum fun h _ => hbound h
        _ = (∑ h : Fin m → α, ∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) * η := by
          rw [Finset.sum_mul]
        _ = η := by rw [htot, one_mul]
    · have hinner : ∀ h : Fin m → α,
          (∑ a : α, if Bad j'.castSucc (snocFn h a) then
            (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) * p (Fin.last m) (snocFn h a₀) a
            else 0) =
          if Bad j'.castSucc (snocFn h a₀) then
            ∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)
          else 0 := by
        intro h
        have hbad_eq : ∀ a : α, Bad j'.castSucc (snocFn h a) ↔ Bad j'.castSucc (snocFn h a₀) :=
          fun a => hbad_causal j'.castSucc (snocFn h a) (snocFn h a₀) (fun i hi => by
            have hlt : i.val < m := lt_of_le_of_lt hi j'.isLt
            simp [snocFn, Fin.snoc, hlt])
        by_cases hb : Bad j'.castSucc (snocFn h a₀)
        · simp only [ite_eq_left hb]
          have h1 : ∀ a : α, (if Bad j'.castSucc (snocFn h a) then
              (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) *
                p (Fin.last m) (snocFn h a₀) a
              else 0) =
              (∏ j : Fin m, p j.castSucc (snocFn h a₀) (h j)) *
                p (Fin.last m) (snocFn h a₀) a := fun a => ite_eq_left ((hbad_eq a).mpr hb)
          simp_rw [h1, ← Finset.mul_sum, hsum (Fin.last m) (snocFn h a₀), mul_one]
        · simp only [ite_eq_right hb]
          refine Finset.sum_eq_zero fun a _ => ?_
          exact ite_eq_right (fun h' => hb ((hbad_eq a).mp h'))
      simp_rw [hinner, ← Finset.sum_filter]
      refine ih (fun j h => p j.castSucc (snocFn h a₀))
        (fun j h => Bad j.castSucc (snocFn h a₀)) η ?_ ?_ ?_ ?_ ?_ j'
      · intro j h₁ h₂ heq
        exact hcausal j.castSucc (snocFn h₁ a₀) (snocFn h₂ a₀) (fun i hi => by
          have hlt : i.val < m := lt_trans hi j.isLt
          simp only [snocFn, Fin.snoc, hlt, ↓reduceDIte, cast_eq]
          exact heq ⟨i.val, hlt⟩ hi)
      · intro j h₁ h₂ heq
        exact hbad_causal j.castSucc (snocFn h₁ a₀) (snocFn h₂ a₀) (fun i hi => by
          have hlt : i.val < m := lt_of_le_of_lt hi j.isLt
          simp only [snocFn, Fin.snoc, hlt, ↓reduceDIte, cast_eq]
          exact heq ⟨i.val, hlt⟩ hi)
      · intro j h a; exact hnonneg j.castSucc (snocFn h a₀) a
      · intro j h; exact hsum j.castSucc (snocFn h a₀)
      · intro j h
        have hupd : ∀ a : α, snocFn (Function.update h j a) a₀ =
            Function.update (snocFn h a₀) j.castSucc a := by
          intro a
          ext i
          refine Fin.lastCases ?_ (fun k => ?_) i
          · simp [snocFn, Function.update_of_ne (Fin.castSucc_lt_last j).ne']
          · by_cases hkj : k = j
            · subst hkj; simp [snocFn]
            · have hne : k.castSucc ≠ j.castSucc := fun he => hkj (Fin.castSucc_injective m he)
              simp [snocFn, Function.update_of_ne hkj, Function.update_of_ne hne]
        simpa only [hupd] using hη j.castSucc (snocFn h a₀)

end CausalMarkov

end Papers.arxiv_2111_12900
