module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08316.CoNPContainment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size

/-!
# Transducer Enumeration and Lasso/Path Extraction (Theorem 3, Part 1)

This module supplies the two polynomial-time algorithmic primitives underlying Theorem 3
(`thm:rep_pspace`, `main.tex:619-641`) of Dhananjay Raju, Rüdiger Ehlers, and Ufuk Topcu,
*Adapting to the Behavior of Environments with Bounded Memory* (`arXiv:2109.08316`):

1. **Mixed-radix lexicographic enumeration of `k`-transducers**: every valid `TransducerCode` for
   a game instance `g` is encoded bijectively as a little-endian mixed-radix digit vector of length
   `1 + k + k · |Γ|` with product of radices `transducerCount g = k · |Σ|^k · k^(k · |Γ|)`.
   Incrementing a digit vector (`incMixedRadix`) and decoding it to a `TransducerCode`
   (`codeOfDigits`) are both polynomial-time computable (`ComputableInPolyTime`).
2. **Shortest-path, winning-lasso, and reachability-path extraction**: building on the product-graph
   bit-vector reachability machinery of `CoNPContainment`, `extractPathGen`, `findWinningLasso`, and
   `findReachPath` extract polynomial-length (`≤ |V₁| · k + 1`) winning lassos for parity games and
   target-reaching paths for reachability games in polynomial time.

## Main definitions

* `Papers.arxiv_2109_08316.radicesOf`, `Papers.arxiv_2109_08316.transducerCount`,
  `Papers.arxiv_2109_08316.mixedRadixRank`, `Papers.arxiv_2109_08316.incMixedRadix`,
  `Papers.arxiv_2109_08316.codeOfDigits`, `Papers.arxiv_2109_08316.digitsOfCode`:
  mixed-radix enumeration of all valid `k`-transducers for `g`.
* `Papers.arxiv_2109_08316.extractPathGen`, `Papers.arxiv_2109_08316.findWinningLasso`,
  `Papers.arxiv_2109_08316.prodCanReachTwo`, `Papers.arxiv_2109_08316.findReachPath`:
  polynomial-time product-graph path and lasso extractors.

## Main results

* `Papers.arxiv_2109_08316.incMixedRadix_spec`: incrementing advances `mixedRadixRank` by `1`
  and preserves digit validity.
* `Papers.arxiv_2109_08316.codeOfDigits_digitsOfCode`,
  `Papers.arxiv_2109_08316.digits_eq_of_mixedRadixRank_eq`: exact bijection between valid
  `k`-transducers and ranks `0, …, transducerCount g - 1`.
* `Papers.arxiv_2109_08316.findWinningLasso_spec`,
  `Papers.arxiv_2109_08316.findReachPath_spec`: exact soundness and length bounds of extracted
  lassos and reachability paths.
* `Papers.arxiv_2109_08316.computableInPolyTime_incMixedRadix`,
  `Papers.arxiv_2109_08316.computableInPolyTime_codeOfDigits`,
  `Papers.arxiv_2109_08316.computableInPolyTime_findWinningLasso`,
  `Papers.arxiv_2109_08316.computableInPolyTime_findReachPath`: polynomial-time certificates.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib Turing Turing.MultiTapeTM

/-! ### Bounded Binary-to-Unary Clamping -/

/-- Return `x` if `x < bound`, else `0`, computable in polynomial time into `encUnary` when
`bound` is unary and `x` is binary. -/
@[expose]
def clampUnary (bound x : ℕ) : ℕ :=
  ((List.range bound).find? fun z => decide (z = x)).getD 0

/-- `clampUnary bound x = x` whenever `x < bound`. -/
theorem clampUnary_eq {bound x : ℕ} (hx : x < bound) : clampUnary bound x = x := by
  dsimp only [clampUnary]
  have hex : ∃ z ∈ List.range bound, decide (z = x) = true :=
    ⟨x, List.mem_range.mpr hx, decide_eq_true rfl⟩
  cases hfind : (List.range bound).find? (fun z => decide (z = x)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hfind
    exact hfind x (List.mem_range.mpr hx) (decide_eq_true rfl)
  | some z =>
    have hz := List.find?_some hfind
    simp only [decide_eq_true_eq] at hz
    simpa using hz

/-- `clampUnary bound x < bound` whenever `0 < bound`. -/
theorem clampUnary_lt {bound x : ℕ} (hb : 0 < bound) : clampUnary bound x < bound := by
  dsimp only [clampUnary]
  cases hfind : (List.range bound).find? (fun z => decide (z = x)) with
  | none => simpa using hb
  | some z =>
    have hmem := List.mem_of_find?_eq_some hfind
    simpa [List.mem_range] using hmem

/-- `clampUnary bound x ≤ bound` unconditionally. -/
theorem clampUnary_le (bound x : ℕ) : clampUnary bound x ≤ bound := by
  by_cases hb : 0 < bound
  · exact (clampUnary_lt hb).le
  · obtain rfl : bound = 0 := by omega
    simp [clampUnary]

/-- `clampUnary` is polynomial-time into `encUnary` for unary `bound` and binary `x`. -/
theorem computableInPolyTime_clampUnary {γ : Type} {encIn : γ ↪ List Bool}
    {bound x : γ → ℕ}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => clampUnary (bound a) (x a)) encIn encUnary := by
  open ComputableInPolyTime in
  refine optionGetDWithInput (findWithInput (unary_range' hb) ?_) (const (encOut := encUnary) 0)
  exact decide_eq' (unary_to_binary.comp' (snd _ _)) (hx.comp' (fst _ _))

/-! ### Mixed-Radix Transducer Enumeration -/

/-- Mixed-radix base vector `[k] ++ replicate k |Σ| ++ replicate (k · |Γ|) k` for enumerating all
valid `k`-transducers of `g`. -/
@[expose]
def radicesOf (g : FinGameInstance) : List ℕ :=
  g.k :: (List.replicate g.k g.numSigma ++ List.replicate (g.k * g.numGamma) g.k)

/-- Total number of `k`-transducers for `g`: `k · |Σ|^k · k^(k · |Γ|)`. -/
@[expose]
def transducerCount (g : FinGameInstance) : ℕ :=
  g.k * g.numSigma ^ g.k * g.k ^ (g.k * g.numGamma)

theorem radicesOf_length (g : FinGameInstance) :
    (radicesOf g).length = 1 + g.k + g.k * g.numGamma := by
  simp [radicesOf]
  omega

theorem radicesOf_prod (g : FinGameInstance) : (radicesOf g).prod = transducerCount g := by
  simp [radicesOf, transducerCount, List.prod_append, List.prod_replicate, Nat.mul_assoc]

/-- The total number of `k`-transducers is positive on any well-formed game with `k > 0`. -/
theorem transducerCount_pos (g : FinGameInstance) (hwf : g.WellFormed) (hk : 0 < g.k) :
    0 < transducerCount g :=
  Nat.mul_pos (Nat.mul_pos hk (Nat.pow_pos hwf.numSigma_pos)) (Nat.pow_pos hk)

theorem radicesOf_getD_pos (g : FinGameInstance) (hwf : g.WellFormed) (hk : 0 < g.k)
    {i : ℕ} (hi : i < (radicesOf g).length) :
    0 < (radicesOf g).getD i 0 := by
  rcases i with _ | i
  · simpa [radicesOf] using hk
  · simp only [radicesOf, List.length_cons, List.length_append, List.length_replicate] at hi
    rw [radicesOf, List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_cons_succ]
    by_cases h1 : i < g.k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact hwf.numSigma_pos
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      exact hk

theorem radicesOf_getD_le (g : FinGameInstance) (i : ℕ) :
    (radicesOf g).getD i 0 ≤ max g.k g.numSigma := by
  by_cases hi : i < (radicesOf g).length
  · rcases i with _ | i
    · simp [radicesOf]
    · rw [List.getD_eq_getElem _ _ hi]
      simp only [radicesOf, List.getElem_cons_succ]
      by_cases h1 : i < g.k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        exact le_max_right _ _
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact le_max_left _ _
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact Nat.zero_le _

/-- Validity of a mixed-radix digit vector against a base vector `radices`. -/
def DigitsValid (digits radices : List ℕ) : Prop :=
  digits.length = radices.length ∧ ∀ i < radices.length, digits.getD i 0 < radices.getD i 0

/-- Characterization of `DigitsValid`. -/
theorem digitsValid_iff (digits radices : List ℕ) :
    DigitsValid digits radices ↔
      digits.length = radices.length ∧ ∀ i < radices.length, digits.getD i 0 < radices.getD i 0 :=
  Iff.rfl

/-- Little-endian mixed-radix rank of `digits` in base `radices`. -/
@[expose]
def mixedRadixRank : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | d :: ds, r :: rs => d + r * mixedRadixRank ds rs

/-- Zero-initialized mixed-radix digit vector for `g`. -/
@[expose]
def zeroDigits (g : FinGameInstance) : List ℕ :=
  List.replicate (radicesOf g).length 0

/-- Add `1` to a little-endian mixed-radix digit vector `digits` with base vector `radices`,
wrapping to all zeros on overflow. -/
@[expose]
def incMixedRadix (digits radices : List ℕ) : List ℕ :=
  (List.range radices.length).map fun i =>
    let carry := (List.range i).all fun j => decide (radices.getD j 1 ≤ digits.getD j 0 + 1)
    let d := digits.getD i 0
    let r := radices.getD i 1
    if carry then (if d + 1 < r then d + 1 else 0) else d

theorem incMixedRadix_length (digits radices : List ℕ) :
    (incMixedRadix digits radices).length = radices.length := by
  simp [incMixedRadix]

theorem zeroDigits_valid (g : FinGameInstance) (hwf : g.WellFormed) (hk : 0 < g.k) :
    DigitsValid (zeroDigits g) (radicesOf g) := by
  refine ⟨by simp [zeroDigits], fun i hi => ?_⟩
  rw [zeroDigits, List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact hi),
    List.getElem_replicate]
  exact radicesOf_getD_pos g hwf hk hi

theorem mixedRadixRank_replicate_zero (radices : List ℕ) :
    mixedRadixRank (List.replicate radices.length 0) radices = 0 := by
  induction radices with
  | nil => rfl
  | cons r rs ih =>
    simp [List.replicate_succ, mixedRadixRank, ih]

theorem mixedRadixRank_zeroDigits (g : FinGameInstance) :
    mixedRadixRank (zeroDigits g) (radicesOf g) = 0 :=
  mixedRadixRank_replicate_zero (radicesOf g)

theorem digitsValid_cons_iff {d r : ℕ} {ds rs : List ℕ} :
    DigitsValid (d :: ds) (r :: rs) ↔ d < r ∧ DigitsValid ds rs := by
  constructor
  · rintro ⟨hlen, hlt⟩
    refine ⟨by simpa using hlt 0 (Nat.succ_pos _), by simpa using hlen, fun i hi => ?_⟩
    simpa using hlt (i + 1) (Nat.succ_lt_succ hi)
  · rintro ⟨hd, hlen, hlt⟩
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    rcases i with _ | i
    · simpa using hd
    · simpa using hlt i (Nat.lt_of_succ_lt_succ hi)

theorem mixedRadixRank_lt_prod {digits radices : List ℕ} (hv : DigitsValid digits radices) :
    mixedRadixRank digits radices < radices.prod := by
  induction radices generalizing digits with
  | nil =>
    obtain ⟨hlen, _⟩ := hv
    have hnil : digits = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    simp [mixedRadixRank]
  | cons r rs ih =>
    cases digits with
    | nil => exact absurd hv.1 (by simp)
    | cons d ds =>
      obtain ⟨hd, hds⟩ := digitsValid_cons_iff.mp hv
      have ihr := ih hds
      simp only [mixedRadixRank, List.prod_cons]
      have hmul : r * (mixedRadixRank ds rs + 1) ≤ r * rs.prod := Nat.mul_le_mul_left r ihr
      nlinarith

theorem digits_eq_of_mixedRadixRank_eq {d₁ d₂ radices : List ℕ}
    (hv₁ : DigitsValid d₁ radices) (hv₂ : DigitsValid d₂ radices)
    (heq : mixedRadixRank d₁ radices = mixedRadixRank d₂ radices) : d₁ = d₂ := by
  induction radices generalizing d₁ d₂ with
  | nil =>
    rw [List.length_eq_zero_iff.mp hv₁.1, List.length_eq_zero_iff.mp hv₂.1]
  | cons r rs ih =>
    cases d₁ with
    | nil => exact absurd hv₁.1 (by simp)
    | cons a₁ t₁ =>
      cases d₂ with
      | nil => exact absurd hv₂.1 (by simp)
      | cons a₂ t₂ =>
        obtain ⟨ha₁, ht₁⟩ := digitsValid_cons_iff.mp hv₁
        obtain ⟨ha₂, ht₂⟩ := digitsValid_cons_iff.mp hv₂
        simp only [mixedRadixRank] at heq
        have hmod : (a₁ + r * mixedRadixRank t₁ rs) % r =
            (a₂ + r * mixedRadixRank t₂ rs) % r := congrArg (· % r) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
        subst hmod
        have hr_pos : 0 < r := Nat.pos_of_ne_zero (by omega)
        have htail_rank : mixedRadixRank t₁ rs = mixedRadixRank t₂ rs :=
          Nat.eq_of_mul_eq_mul_left hr_pos (by omega)
        rw [ih ht₁ ht₂ htail_rank]

theorem incMixedRadix_cons (d r : ℕ) (ds rs : List ℕ) (hlen : ds.length = rs.length) :
    incMixedRadix (d :: ds) (r :: rs) =
      if d + 1 < r then (d + 1) :: ds else 0 :: incMixedRadix ds rs := by
  apply List.ext_getElem
  · split_ifs <;> simp [incMixedRadix, hlen]
  · intro i hi₁ hi₂
    simp only [incMixedRadix, List.length_map, List.length_range, List.length_cons] at hi₁
    simp only [incMixedRadix, List.getElem_map, List.getElem_range]
    rcases i with _ | i
    · simp only [List.range_zero, List.all_nil, ↓reduceIte, List.getD_cons_zero]
      split_ifs <;> rfl
    · have hi_rs : i < rs.length := Nat.lt_of_succ_lt_succ hi₁
      have hcarry :
          ((List.range (i + 1)).all fun j =>
              decide ((r :: rs).getD j 1 ≤ (d :: ds).getD j 0 + 1)) =
            (decide (r ≤ d + 1) &&
              (List.range i).all fun j => decide (rs.getD j 1 ≤ ds.getD j 0 + 1)) := by
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro hall
          refine ⟨by simpa using hall 0 (Nat.succ_pos i), fun j hj => ?_⟩
          simpa using hall (j + 1) (Nat.succ_lt_succ hj)
        · rintro ⟨h0, hrest⟩ j hj
          rcases j with _ | j
          · simpa using h0
          · simpa using hrest j (Nat.lt_of_succ_lt_succ hj)
      rw [hcarry]
      by_cases hlt : d + 1 < r
      · have hnot : decide (r ≤ d + 1) = false := decide_eq_false (by omega)
        simp only [hlt, hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.getElem_cons_succ, List.getD_cons_succ]
        exact List.getD_eq_getElem ds 0 (hlen.symm ▸ hi_rs)
      · have hle : decide (r ≤ d + 1) = true := decide_eq_true (by omega)
        simp [hlt, hle]

/-- Incrementing any valid mixed-radix digit vector preserves digit validity unconditionally
(wrapping to all zeros on overflow). -/
theorem incMixedRadix_valid_uncond {digits radices : List ℕ} (hv : DigitsValid digits radices) :
    DigitsValid (incMixedRadix digits radices) radices := by
  refine ⟨incMixedRadix_length digits radices, fun i hi => ?_⟩
  rw [incMixedRadix,
    List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hi),
    List.getElem_map, List.getElem_range]
  have hlt := hv.2 i hi
  have hr_eq : radices.getD i 1 = radices.getD i 0 := by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
  rw [hr_eq]
  dsimp only
  split_ifs with hc hinc
  · exact hinc
  · omega
  · exact hlt

/-- Incrementing a valid mixed-radix digit vector below `radices.prod - 1` preserves validity and
increases `mixedRadixRank` by `1`. -/
theorem incMixedRadix_spec {digits radices : List ℕ} (hv : DigitsValid digits radices)
    (hlt : mixedRadixRank digits radices + 1 < radices.prod) :
    DigitsValid (incMixedRadix digits radices) radices ∧
      mixedRadixRank (incMixedRadix digits radices) radices =
        mixedRadixRank digits radices + 1 := by
  induction radices generalizing digits with
  | nil =>
    simp only [List.prod_nil] at hlt
    omega
  | cons r rs ih =>
    cases digits with
    | nil => exact absurd hv.1 (by simp)
    | cons d ds =>
      obtain ⟨hd, hds⟩ := digitsValid_cons_iff.mp hv
      rw [incMixedRadix_cons d r ds rs hds.1]
      by_cases hd1 : d + 1 < r
      · simp only [hd1, ↓reduceIte, digitsValid_cons_iff, mixedRadixRank]
        exact ⟨⟨trivial, hds⟩, by omega⟩
      · have hdr : d + 1 = r := by omega
        have hr_pos : 0 < r := by omega
        have hlt_tail : mixedRadixRank ds rs + 1 < rs.prod := by
          simp only [mixedRadixRank, List.prod_cons] at hlt
          nlinarith
        obtain ⟨hv_tail, hrank_tail⟩ := ih hds hlt_tail
        simp only [hd1, ↓reduceIte, digitsValid_cons_iff, mixedRadixRank]
        refine ⟨⟨hr_pos, hv_tail⟩, ?_⟩
        rw [hrank_tail]
        nlinarith

/-- Decode a mixed-radix digit vector into a `TransducerCode` for `g`. -/
@[expose]
def codeOfDigits (g : FinGameInstance) (digits : List ℕ) : TransducerCode where
  start := digits.getD 0 0
  labels := (List.range g.k).map fun m => digits.getD (1 + m) 0
  trans := (List.range g.k).map fun m =>
    (List.range g.numGamma).map fun b => digits.getD (1 + g.k + m * g.numGamma + b) 0

/-- Encode a `TransducerCode` for `g` into its mixed-radix digit vector. -/
@[expose]
def digitsOfCode (g : FinGameInstance) (tw : TransducerCode) : List ℕ :=
  tw.start ::
    ((List.range g.k).map (fun m => tw.labels.getD m 0) ++
      ((List.range g.k).map fun m =>
        (List.range g.numGamma).map fun b => (tw.trans.getD m []).getD b 0).flatten)

theorem codeOfDigits_validFor (g : FinGameInstance) (hk : 0 < g.k) {digits : List ℕ}
    (hv : DigitsValid digits (radicesOf g)) :
    (codeOfDigits g digits).ValidFor g.numSigma g.numGamma g.k where
  k_pos := hk
  start_lt := by
    have h0 := hv.2 0 (by simp [radicesOf])
    simpa [codeOfDigits, radicesOf] using h0
  labels_length := by simp [codeOfDigits]
  labels_lt a ha := by
    simp only [codeOfDigits, List.mem_map, List.mem_range] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    have hlt := hv.2 (1 + m) (by simp [radicesOf]; omega)
    have hrad : (radicesOf g).getD (1 + m) 0 = g.numSigma := by
      rw [radicesOf, List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [show 1 + m = m + 1 by omega, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    rwa [hrad] at hlt
  trans_length := by simp [codeOfDigits]
  trans_rows r hr := by
    simp only [codeOfDigits, List.mem_map, List.mem_range] at hr
    obtain ⟨m, hm, rfl⟩ := hr
    refine ⟨by simp, fun q hq => ?_⟩
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨b, hb, rfl⟩ := hq
    have hidx_lt : m * g.numGamma + b < g.k * g.numGamma := by
      have hmul : (m + 1) * g.numGamma ≤ g.k * g.numGamma := Nat.mul_le_mul_right g.numGamma hm
      nlinarith
    have hlt := hv.2 (1 + g.k + m * g.numGamma + b) (by simp [radicesOf]; omega)
    have hrad : (radicesOf g).getD (1 + g.k + m * g.numGamma + b) 0 = g.k := by
      rw [radicesOf, List.getD_eq_getElem _ _ (by simp; omega)]
      have heq : 1 + g.k + m * g.numGamma + b = (g.k + m * g.numGamma + b) + 1 := by omega
      simp only [heq, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    rwa [hrad] at hlt

private theorem flatten_map_range_length (k m : ℕ) (f : ℕ → ℕ → ℕ) :
    (((List.range k).map fun i => (List.range m).map fun j => f i j).flatten).length = k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append, ih, List.length_map, List.length_range]
    ring

private theorem flatten_map_range_getD (k m : ℕ) (f : ℕ → ℕ → ℕ)
    {i j : ℕ} (hi : i < k) (hj : j < m) :
    (((List.range k).map fun p => (List.range m).map fun q => f p q).flatten).getD
        (i * m + j) 0 = f i j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    have hlen := flatten_map_range_length k m f
    by_cases hik : i < k
    · have hpos : i * m + j < k * m := by
        have hmul : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m hik
        nlinarith
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
        List.getElem_append_left (by rw [hlen]; exact hpos),
        ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hpos)]
      exact ih hik
    · obtain rfl : i = k := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

theorem digitsOfCode_valid (g : FinGameInstance) {tw : TransducerCode}
    (htw : tw.ValidFor g.numSigma g.numGamma g.k) :
    DigitsValid (digitsOfCode g tw) (radicesOf g) := by
  have hflen :
      (((List.range g.k).map fun m =>
          (List.range g.numGamma).map fun b => (tw.trans.getD m []).getD b 0).flatten).length =
        g.k * g.numGamma :=
    flatten_map_range_length g.k g.numGamma _
  have hlen : (digitsOfCode g tw).length = (radicesOf g).length := by
    simp only [digitsOfCode, radicesOf, List.length_cons, List.length_append, List.length_map,
      List.length_range, List.length_replicate, hflen]
  refine ⟨hlen, fun i hi => ?_⟩
  rcases i with _ | i
  · simpa [digitsOfCode, radicesOf] using htw.start_lt
  · rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hi), List.getD_eq_getElem _ _ hi]
    simp only [radicesOf, List.length_cons, List.length_append, List.length_replicate] at hi
    simp only [digitsOfCode, radicesOf, List.getElem_cons_succ]
    by_cases h1 : i < g.k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hi_l : i < tw.labels.length := htw.labels_length.symm ▸ h1
      rw [List.getD_eq_getElem _ _ hi_l]
      exact htw.labels_lt _ (List.getElem_mem hi_l)
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate]
      have hrem : i - g.k < g.k * g.numGamma := by omega
      have hG_pos : 0 < g.numGamma := by
        by_contra h0
        have : g.numGamma = 0 := by omega
        rw [this, Nat.mul_zero] at hrem
        omega
      set m := (i - g.k) / g.numGamma
      set b := (i - g.k) % g.numGamma
      have hm : m < g.k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hb : b < g.numGamma := Nat.mod_lt _ hG_pos
      have hidx : m * g.numGamma + b = i - g.k := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (i - g.k) g.numGamma
      have hget := flatten_map_range_getD g.k g.numGamma
        (fun p q => (tw.trans.getD p []).getD q 0) hm hb
      simp only [List.length_map, List.length_range]
      rw [← List.getD_eq_getElem _ _ (by rw [hflen]; exact hrem), ← hidx, hget]
      have hm_t : m < tw.trans.length := htw.trans_length.symm ▸ hm
      have hrow : tw.trans[m]'hm_t ∈ tw.trans := List.getElem_mem hm_t
      have hb_t : b < (tw.trans[m]'hm_t).length := (htw.trans_rows _ hrow).1.symm ▸ hb
      rw [List.getD_eq_getElem _ _ hm_t, List.getD_eq_getElem _ _ hb_t]
      exact (htw.trans_rows _ hrow).2 _ (List.getElem_mem hb_t)

theorem codeOfDigits_digitsOfCode (g : FinGameInstance) {tw : TransducerCode}
    (htw : tw.ValidFor g.numSigma g.numGamma g.k) :
    codeOfDigits g (digitsOfCode g tw) = tw := by
  have hflen :
      (((List.range g.k).map fun m =>
          (List.range g.numGamma).map fun b => (tw.trans.getD m []).getD b 0).flatten).length =
        g.k * g.numGamma :=
    flatten_map_range_length g.k g.numGamma _
  cases tw with | mk st ls tr =>
  have hdigits_len : (digitsOfCode g ⟨st, ls, tr⟩).length = 1 + g.k + g.k * g.numGamma := by
    simp only [digitsOfCode, List.length_cons, List.length_append, List.length_map,
      List.length_range, hflen]
    omega
  rw [codeOfDigits]
  congr 1
  · apply List.ext_getElem (by simp [htw.labels_length])
    intro m hm₁ hm₂
    simp only [List.length_map, List.length_range] at hm₁
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by rw [hdigits_len]; omega)]
    simp only [digitsOfCode, show 1 + m = m + 1 by omega, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ hm₂]
  · apply List.ext_getElem (by simp [htw.trans_length])
    intro m hm₁ hm₂
    simp only [List.length_map, List.length_range] at hm₁
    have hrow_len : tr[m].length = g.numGamma := (htw.trans_rows _ (List.getElem_mem hm₂)).1
    apply List.ext_getElem (by simp [hrow_len])
    intro b hb₁ hb₂
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hb₁ ⊢
    have hpos : m * g.numGamma + b < g.k * g.numGamma := by
      have hmul : (m + 1) * g.numGamma ≤ g.k * g.numGamma := Nat.mul_le_mul_right g.numGamma hm₁
      nlinarith
    rw [List.getD_eq_getElem _ _ (by rw [hdigits_len]; omega)]
    have heq : 1 + g.k + m * g.numGamma + b = (g.k + (m * g.numGamma + b)) + 1 := by omega
    simp only [digitsOfCode, heq, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [← List.getD_eq_getElem _ _ (by rw [hflen]; exact hpos)]
    rw [flatten_map_range_getD g.k g.numGamma _ hm₁ hb₁,
      List.getD_eq_getElem _ _ hm₂, List.getD_eq_getElem _ _ hb₂]

/-- Encoding size bound for any valid mixed-radix digit vector of `g`. -/
theorem length_encList_digits_le {g : FinGameInstance} {digits : List ℕ}
    (hv : DigitsValid digits (radicesOf g)) :
    (encList encNat digits).length ≤
      (1 + g.k + g.k * g.numGamma) * (2 * max g.k g.numSigma + 1) := by
  have hmem : ∀ d ∈ digits, (encNat d).length ≤ max g.k g.numSigma := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hi_r : i < (radicesOf g).length := hv.1 ▸ hi
    have hlt := hv.2 i hi_r
    rw [List.getD_eq_getElem _ _ hi] at hlt
    have hrad := radicesOf_getD_le g i
    have hsz : (encNat digits[i]).length ≤ digits[i] := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have h1 := length_encList_le encNat digits hmem
  rwa [hv.1, radicesOf_length] at h1

/-! ### Shortest-Path, Winning-Lasso, and Reachability-Path Extractors -/

/-- Exact `steps`-step guarded reachability bitmask on the product graph. -/
@[expose]
def prodReachInSteps (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (steps startIdx : ℕ) : List Bool :=
  (prodStepMaskGen g tw guard)^[steps] (prodInitMask (g.numV₁ * g.k) startIdx)

/-- Shortest guarded distance `≤ |V₁| · k` from `startIdx` to `targetIdx` (returns `0` if
unreachable). -/
@[expose]
def prodDistGen (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (startIdx targetIdx : ℕ) : ℕ :=
  ((List.range (g.numV₁ * g.k + 1)).find? fun d =>
    (prodReachInSteps g tw guard d startIdx).getD targetIdx false).getD 0

theorem prodDistGen_le (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (startIdx targetIdx : ℕ) :
    prodDistGen g tw guard startIdx targetIdx ≤ g.numV₁ * g.k := by
  dsimp only [prodDistGen]
  cases h : (List.range (g.numV₁ * g.k + 1)).find?
      (fun d => (prodReachInSteps g tw guard d startIdx).getD targetIdx false) with
  | none => simp
  | some d =>
    have hmem := List.mem_of_find?_eq_some h
    simp only [List.mem_range] at hmem
    simp only [Option.getD_some]
    omega

/-- One greedy shortest-path extraction step used by `extractPathGen`. -/
@[expose]
def extractPathStep (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (targetIdx d : ℕ) (state : ℕ × List ℕ) (i : ℕ) : ℕ × List ℕ :=
  let cur := state.1
  let revPath := state.2
  let rem := d - 1 - i
  let b := ((List.range g.numGamma).find? fun b =>
    (prodReachInSteps g tw guard rem (prodStepRaw g tw cur b)).getD targetIdx false).getD 0
  let nxt := clampUnary (g.numV₁ * g.k) (prodStepRaw g tw cur b)
  (nxt, b :: revPath)

/-- Extract a shortest guarded `P₂`-action sequence from `startIdx` to `targetIdx`. -/
@[expose]
def extractPathGen (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (startIdx targetIdx : ℕ) : List ℕ :=
  let d := prodDistGen g tw guard startIdx targetIdx
  let sSafe := clampUnary (g.numV₁ * g.k) startIdx
  (((List.range d).foldl (extractPathStep g tw guard targetIdx d) (sSafe, [])).2).reverse

private theorem foldl_extractPathStep_bounds (g : FinGameInstance) (tw : TransducerCode)
    (guard : ℕ → Bool) (targetIdx d : ℕ) (s₀ : ℕ) (hs₀ : s₀ ≤ g.numV₁ * g.k) :
    ∀ k ≤ d,
      let st := ((List.range d).take k).foldl (extractPathStep g tw guard targetIdx d) (s₀, [])
      st.1 ≤ g.numV₁ * g.k ∧ st.2.length = k ∧ ∀ b ∈ st.2, b ≤ g.numGamma := by
  intro k hk
  induction k with
  | zero => exact ⟨hs₀, rfl, fun _ h => by simp at h⟩
  | succ k ih =>
    have hk_lt : k < d := by omega
    obtain ⟨h1, hlen, hmem⟩ := ih (by omega)
    have htake : (List.range d).take (k + 1) = (List.range d).take k ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp only [List.length_range]; exact hk_lt),
        List.getElem_range]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [extractPathStep]
    refine ⟨clampUnary_le _ _, by simp only [List.length_cons, hlen], fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · cases hf : (List.range g.numGamma).find? _ with
      | none => simp
      | some x =>
        have hx := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        simp only [Option.getD_some]
        omega
    · exact hmem b hb'

theorem extractPathGen_bounds (g : FinGameInstance) (tw : TransducerCode) (guard : ℕ → Bool)
    (startIdx targetIdx : ℕ) :
    (extractPathGen g tw guard startIdx targetIdx).length ≤ g.numV₁ * g.k ∧
      ∀ b ∈ extractPathGen g tw guard startIdx targetIdx, b ≤ g.numGamma := by
  dsimp only [extractPathGen]
  set d := prodDistGen g tw guard startIdx targetIdx
  have hd : d ≤ g.numV₁ * g.k := prodDistGen_le g tw guard startIdx targetIdx
  have hb := foldl_extractPathStep_bounds g tw guard targetIdx d
    (clampUnary (g.numV₁ * g.k) startIdx) (clampUnary_le _ _) d le_rfl
  rw [List.take_of_length_le (by simp)] at hb
  refine ⟨by rw [List.length_reverse, hb.2.1]; exact hd,
    fun b hm => hb.2.2 b (List.mem_reverse.mp hm)⟩

/-- Exact soundness and length bound for `extractPathGen` whenever `target` is guarded-reachable
from `start`. -/
theorem extractPathGen_spec (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (guard : ℕ → Bool) (s t : Fin g.numV₁ × Fin g.k)
    (hreach : (prodReachMaskGen g tw guard (prodIdx g s)).getD (prodIdx g t) false = true) :
    ∃ bs : List (Fin g.numGamma),
      bs.map Fin.val = extractPathGen g tw guard (prodIdx g s) (prodIdx g t) ∧
      bs.length ≤ g.numV₁ * g.k ∧
      productRun (g.toParityGame hwf) (tw.toKTransducer htw) s bs = t ∧
      ∀ j < bs.length,
        guard (prodIdx g
          (productRun (g.toParityGame hwf) (tw.toKTransducer htw) s (bs.take j))) = true := by
  set G := g.toParityGame hwf
  set T := tw.toKTransducer htw
  set d := prodDistGen g tw guard (prodIdx g s) (prodIdx g t)
  have hd_le : d ≤ g.numV₁ * g.k := prodDistGen_le g tw guard (prodIdx g s) (prodIdx g t)
  have hfind_ex : ∃ x ∈ List.range (g.numV₁ * g.k + 1),
      (prodReachInSteps g tw guard x (prodIdx g s)).getD (prodIdx g t) false = true :=
    ⟨g.numV₁ * g.k, List.mem_range.mpr (Nat.lt_succ_self _), hreach⟩
  have hdist_prop :
      (prodReachInSteps g tw guard d (prodIdx g s)).getD (prodIdx g t) false = true ∧
      ∀ d' < d,
        (prodReachInSteps g tw guard d' (prodIdx g s)).getD (prodIdx g t) false = false := by
    dsimp only [d, prodDistGen]
    cases hf : (List.range (g.numV₁ * g.k + 1)).find?
        (fun x => (prodReachInSteps g tw guard x (prodIdx g s)).getD (prodIdx g t) false) with
    | none =>
      exfalso
      obtain ⟨x, hx, hxt⟩ := hfind_ex
      rw [List.find?_eq_none] at hf
      exact hf x hx hxt
    | some x =>
      simp only [Option.getD_some]
      have hx_ok : (prodReachInSteps g tw guard x (prodIdx g s)).getD (prodIdx g t) false = true :=
        List.find?_some (p := fun y =>
          (prodReachInSteps g tw guard y (prodIdx g s)).getD (prodIdx g t) false) hf
      refine ⟨hx_ok, fun d' hd' => ?_⟩
      have hx_lt : x < g.numV₁ * g.k + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hmin := List.find?_eq_some_iff_getElem.mp hf
      obtain ⟨_, i, hi, rfl, hprev⟩ := hmin
      simp only [List.length_range] at hi
      simp only [List.getElem_range] at hprev hd' ⊢
      simpa using hprev d' hd'
  have hs_safe : clampUnary (g.numV₁ * g.k) (prodIdx g s) = prodIdx g s :=
    clampUnary_eq (prodIdx_lt g s)
  have hinv : ∀ k ≤ d,
      let st := ((List.range d).take k).foldl
        (extractPathStep g tw guard (prodIdx g t) d) (prodIdx g s, [])
      ∃ bs : List (Fin g.numGamma),
        bs.map Fin.val = st.2.reverse ∧
        bs.length = k ∧
        st.1 = prodIdx g (productRun G T s bs) ∧
        (prodReachInSteps g tw guard (d - k) st.1).getD (prodIdx g t) false = true ∧
        ∀ j < bs.length, guard (prodIdx g (productRun G T s (bs.take j))) = true := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], rfl, rfl, rfl, by simpa using hdist_prop.1, fun j hj => by simp at hj⟩
    | succ k ih =>
      have hk_lt : k < d := by omega
      obtain ⟨bs, hmap, hlen, hcur, hreach_k, hguard_k⟩ := ih (by omega)
      have htake : (List.range d).take (k + 1) = (List.range d).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp only [List.length_range]; exact hk_lt),
          List.getElem_range]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := ((List.range d).take k).foldl
        (extractPathStep g tw guard (prodIdx g t) d) (prodIdx g s, [])
      set curUM := productRun G T s bs
      rw [hcur] at hreach_k
      have hws_ex := (prodStepMaskGen_iterate_getD_iff g hwf tw htw guard curUM (d - k) t).mp
        hreach_k
      obtain ⟨ws, hws_len, hws_run, hws_guard⟩ := hws_ex
      have hws_ne : ws ≠ [] := by
        intro hnil
        subst hnil
        simp only [productRun_nil] at hws_run
        have hshort : (prodReachInSteps g tw guard k (prodIdx g s)).getD (prodIdx g t) false =
            true :=
          (prodStepMaskGen_iterate_getD_iff g hwf tw htw guard s k t).mpr
            ⟨bs, hlen.le, hws_run, hguard_k⟩
        rw [hdist_prop.2 k hk_lt] at hshort
        exact Bool.noConfusion hshort
      cases ws with
      | nil => exact absurd rfl hws_ne
      | cons b₀ ws' =>
        have hguard_cur : guard (prodIdx g curUM) = true := by
          have hg0 := hws_guard 0 (Nat.succ_pos _)
          simpa [List.take_zero, productRun_nil] using hg0
        have hb₀_ok :
            (prodReachInSteps g tw guard (d - 1 - k)
              (prodStepRaw g tw (prodIdx g curUM) b₀.val)).getD (prodIdx g t) false = true := by
          rw [prodStepRaw_eq g hwf tw htw curUM b₀]
          refine (prodStepMaskGen_iterate_getD_iff g hwf tw htw guard
            (productStep G T curUM b₀) (d - 1 - k) t).mpr ⟨ws', by simp at hws_len; omega, ?_, ?_⟩
          · simpa [productRun_cons] using hws_run
          · intro j hj
            have hgj := hws_guard (j + 1) (by simp; omega)
            simpa [List.take_succ_cons, productRun_cons] using hgj
        dsimp only [extractPathStep]
        rw [hcur]
        cases hf : (List.range g.numGamma).find?
            (fun b => (prodReachInSteps g tw guard (d - 1 - k)
              (prodStepRaw g tw (prodIdx g curUM) b)).getD (prodIdx g t) false) with
        | none =>
          exfalso
          rw [List.find?_eq_none] at hf
          exact hf b₀.val (List.mem_range.mpr b₀.isLt) hb₀_ok
        | some b =>
          have hb_lt : b < g.numGamma := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hb_ok : (prodReachInSteps g tw guard (d - 1 - k)
              (prodStepRaw g tw (prodIdx g curUM) b)).getD (prodIdx g t) false = true :=
            List.find?_some (p := fun b' => (prodReachInSteps g tw guard (d - 1 - k)
              (prodStepRaw g tw (prodIdx g curUM) b')).getD (prodIdx g t) false) hf
          let bFin : Fin g.numGamma := ⟨b, hb_lt⟩
          have hstep_eq : prodStepRaw g tw (prodIdx g curUM) b =
              prodIdx g (productStep G T curUM bFin) := prodStepRaw_eq g hwf tw htw curUM bFin
          have hclamp : clampUnary (g.numV₁ * g.k) (prodStepRaw g tw (prodIdx g curUM) b) =
              prodIdx g (productStep G T curUM bFin) := by
            rw [hstep_eq]
            exact clampUnary_eq (prodIdx_lt g _)
          simp only [Option.getD_some, hclamp]
          refine ⟨bs ++ [bFin], ?_, by simp [hlen], ?_, ?_, ?_⟩
          · simp [List.map_append, hmap, bFin]
          · simp [productRun_append, productRun_cons, productRun_nil, curUM]
          · rw [show d - (k + 1) = d - 1 - k by omega, ← hstep_eq]
            exact hb_ok
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hlt : j < bs.length
            · rw [List.take_append_of_le_length hlt.le]
              exact hguard_k j hlt
            · obtain rfl : j = bs.length := by omega
              rw [List.take_append_of_le_length le_rfl, List.take_length]
              exact hguard_cur
  have hfin := hinv d le_rfl
  rw [List.take_of_length_le (by simp)] at hfin
  obtain ⟨bs, hmap, hlen, hcur, hreach0, hguard⟩ := hfin
  rw [Nat.sub_self, prodReachInSteps, hcur] at hreach0
  obtain ⟨ws, hws_len, hws_run, _⟩ :=
    (prodStepMaskGen_iterate_getD_iff g hwf tw htw guard (productRun G T s bs) 0 t).mp hreach0
  have hnil : ws = [] := List.length_eq_zero_iff.mp (by omega)
  subst hnil
  simp only [productRun_nil] at hws_run
  refine ⟨bs, ?_, by omega, hws_run, hguard⟩
  simpa [extractPathGen, d, hs_safe] using hmap

/-- First winning-lasso cycle anchor vertex `z < |V₁| · k` reachable from `startIdx`. -/
@[expose]
def findLassoCenter (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) : ℕ :=
  let reach := prodReachMask g tw startIdx
  ((List.range (g.numV₁ * g.k)).find? fun z =>
    let c := prodStepColorRaw g tw z
    reach.getD z false && decide (c % 2 = 0) &&
      (List.range g.numGamma).any fun b =>
        (prodReachMaskLe g tw c (prodStepRaw g tw z b)).getD z false).getD 0

/-- First outgoing `P₂` action `b < |Γ|` from `z` that returns to `z` with step colors
`≤ prodStepColorRaw g tw z`. -/
@[expose]
def findLassoFirstAct (g : FinGameInstance) (tw : TransducerCode) (z : ℕ) : ℕ :=
  let c := prodStepColorRaw g tw z
  ((List.range g.numGamma).find? fun b =>
    (prodReachMaskLe g tw c (prodStepRaw g tw z b)).getD z false).getD 0

/-- Polynomial-time winning-lasso extractor `(stem, cycle)` from flat product vertex `startIdx`. -/
@[expose]
def findWinningLasso (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) :
    List ℕ × List ℕ :=
  let z := findLassoCenter g tw startIdx
  let c := prodStepColorRaw g tw z
  let b₀ := findLassoFirstAct g tw z
  let stem := extractPathGen g tw (fun _ => true) startIdx z
  let tail := extractPathGen g tw (fun idx => decide (prodStepColorRaw g tw idx ≤ c))
    (prodStepRaw g tw z b₀) z
  (stem, b₀ :: tail)

theorem findWinningLasso_bounds (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) :
    let res := findWinningLasso g tw startIdx
    res.1.length ≤ g.numV₁ * g.k ∧
      (∀ b ∈ res.1, b ≤ g.numGamma) ∧
      1 ≤ res.2.length ∧ res.2.length ≤ g.numV₁ * g.k + 1 ∧
      (∀ b ∈ res.2, b ≤ g.numGamma) := by
  dsimp only [findWinningLasso]
  have hs := extractPathGen_bounds g tw (fun _ => true) startIdx
    (findLassoCenter g tw startIdx)
  have ht := extractPathGen_bounds g tw
    (fun idx => decide (prodStepColorRaw g tw idx ≤
      prodStepColorRaw g tw (findLassoCenter g tw startIdx)))
    (prodStepRaw g tw (findLassoCenter g tw startIdx)
      (findLassoFirstAct g tw (findLassoCenter g tw startIdx)))
    (findLassoCenter g tw startIdx)
  have hb₀ : findLassoFirstAct g tw (findLassoCenter g tw startIdx) ≤ g.numGamma := by
    dsimp only [findLassoFirstAct]
    cases hf : (List.range g.numGamma).find? _ with
    | none => simp
    | some b =>
      have hb := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]
      omega
  refine ⟨hs.1, hs.2, Nat.succ_pos _,
    by simp only [List.length_cons, add_le_add_iff_right]; exact ht.1, fun b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hb₀
  · exact ht.2 b hb'

/-- Exact soundness and length bounds of `findWinningLasso` at any parity-winning product vertex. -/
theorem findWinningLasso_spec (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (s : Fin g.numV₁ × Fin g.k) (hwin : prodIsWinningParity g tw (prodIdx g s) = true) :
    let res := findWinningLasso g tw (prodIdx g s)
    ∃ (stem cycle : List (Fin g.numGamma)),
      stem.map Fin.val = res.1 ∧
      cycle.map Fin.val = res.2 ∧
      stem.length ≤ g.numV₁ * g.k ∧
      1 ≤ cycle.length ∧ cycle.length ≤ g.numV₁ * g.k + 1 ∧
      let z := productRun (g.toParityGame hwf) (tw.toKTransducer htw) s stem
      productRun (g.toParityGame hwf) (tw.toKTransducer htw) z cycle = z ∧
      Even (productStepColor (g.toParityGame hwf) (tw.toKTransducer htw) z) ∧
      ∀ j < cycle.length,
        productStepColor (g.toParityGame hwf) (tw.toKTransducer htw)
          (productRun (g.toParityGame hwf) (tw.toKTransducer htw) z (cycle.take j)) ≤
            productStepColor (g.toParityGame hwf) (tw.toKTransducer htw) z := by
  set G := g.toParityGame hwf
  set T := tw.toKTransducer htw
  rw [prodIsWinningParity_eq_true_iff_exists_center] at hwin
  obtain ⟨z₀, hz₀_lt, hz₀_ok⟩ := hwin
  have hz_prop :
      let z := findLassoCenter g tw (prodIdx g s)
      z < g.numV₁ * g.k ∧
      (prodReachMask g tw (prodIdx g s)).getD z false = true ∧
      prodStepColorRaw g tw z % 2 = 0 ∧
      ∃ b < g.numGamma,
        (prodReachMaskLe g tw (prodStepColorRaw g tw z) (prodStepRaw g tw z b)).getD z false =
          true := by
    dsimp only [findLassoCenter]
    cases hf : (List.range (g.numV₁ * g.k)).find? _ with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      exact hf z₀ (List.mem_range.mpr hz₀_lt) hz₀_ok
    | some z =>
      have hz_lt : z < g.numV₁ * g.k := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hz_ok := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hz_ok
      simp only [Option.getD_some]
      exact ⟨hz_lt, hz_ok.1.1, hz_ok.1.2, hz_ok.2⟩
  obtain ⟨hz_lt, hz_reach, hz_even, b₁, hb₁_lt, hb₁_ok⟩ := hz_prop
  set zIdx := findLassoCenter g tw (prodIdx g s)
  let zUM := prodOfIdx g htw.k_pos hz_lt
  have hz_eq : prodIdx g zUM = zIdx := prodIdx_prodOfIdx g htw.k_pos hz_lt
  have hb_prop :
      findLassoFirstAct g tw zIdx < g.numGamma ∧
      (prodReachMaskLe g tw (prodStepColorRaw g tw zIdx)
        (prodStepRaw g tw zIdx (findLassoFirstAct g tw zIdx))).getD zIdx false = true := by
    dsimp only [findLassoFirstAct]
    cases hf : (List.range g.numGamma).find? _ with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      exact hf b₁ (List.mem_range.mpr hb₁_lt) hb₁_ok
    | some b =>
      simp only [Option.getD_some]
      have hbok : (prodReachMaskLe g tw (prodStepColorRaw g tw zIdx)
          (prodStepRaw g tw zIdx b)).getD zIdx false = true :=
        List.find?_some (p := fun b' => (prodReachMaskLe g tw (prodStepColorRaw g tw zIdx)
          (prodStepRaw g tw zIdx b')).getD zIdx false) hf
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), hbok⟩
  obtain ⟨hb₀_lt, hb₀_ret⟩ := hb_prop
  let b₀Fin : Fin g.numGamma := ⟨findLassoFirstAct g tw zIdx, hb₀_lt⟩
  rw [← hz_eq] at hz_reach
  obtain ⟨stem, hstem_map, hstem_len, hstem_run, _⟩ :=
    extractPathGen_spec g hwf tw htw (fun _ => true) s zUM hz_reach
  have hstep_eq : prodStepRaw g tw zIdx b₀Fin.val = prodIdx g (productStep G T zUM b₀Fin) := by
    rw [← hz_eq]
    exact prodStepRaw_eq g hwf tw htw zUM b₀Fin
  have hb₀_ret' :
      (prodReachMaskGen g tw (fun idx => decide (prodStepColorRaw g tw idx ≤
        prodStepColorRaw g tw zIdx)) (prodIdx g (productStep G T zUM b₀Fin))).getD
          (prodIdx g zUM) false = true := by
    rwa [hz_eq, ← hstep_eq]
  obtain ⟨tail, htail_map, htail_len, htail_run, htail_guard⟩ :=
    extractPathGen_spec g hwf tw htw
      (fun idx => decide (prodStepColorRaw g tw idx ≤ prodStepColorRaw g tw zIdx))
      (productStep G T zUM b₀Fin) zUM hb₀_ret'
  refine ⟨stem, b₀Fin :: tail, ?_, ?_, hstem_len, Nat.succ_pos _,
    by simp only [List.length_cons, add_le_add_iff_right]; exact htail_len, ?_, ?_, ?_⟩
  · simpa [findWinningLasso, zIdx, hz_eq] using hstem_map
  · simp only [findWinningLasso, List.map_cons]
    congr 1
    simpa [zIdx, b₀Fin, hstep_eq, hz_eq] using htail_map
  · rw [hstem_run, productRun_cons, htail_run]
  · rw [hstem_run, ← prodStepColorRaw_eq g hwf tw htw zUM, hz_eq]
    exact Nat.even_iff.mpr hz_even
  · intro j hj
    rw [hstem_run]
    rcases j with _ | j
    · simp [List.take_zero, productRun_nil]
    · simp only [List.length_cons] at hj
      have hj' : j < tail.length := Nat.lt_of_succ_lt_succ hj
      have hgj := htail_guard j hj'
      simp only [decide_eq_true_eq] at hgj
      rw [prodStepColorRaw_eq g hwf tw htw] at hgj
      rw [← hz_eq, prodStepColorRaw_eq g hwf tw htw] at hgj
      simpa [List.take_succ_cons, productRun_cons] using hgj

/-- Polynomial-time checker for `ProductCanReachTwo` from flat product vertex `startIdx`. -/
@[expose]
def prodCanReachTwo (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) : Bool :=
  let reach := prodReachMask g tw startIdx
  (List.range (g.numV₁ * g.k)).any fun z =>
    reach.getD z false && decide (prodStepColorRaw g tw z = 2)

/-- Exact equivalence between `prodCanReachTwo` and `ProductCanReachTwo`. -/
theorem prodCanReachTwo_eq_true_iff (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (um : Fin g.numV₁ × Fin g.k) :
    prodCanReachTwo g tw (prodIdx g um) = true ↔
      ProductCanReachTwo (g.toParityGame hwf) (tw.toKTransducer htw) um := by
  rw [productCanReachTwo_iff]
  simp only [prodCanReachTwo, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨zIdx, hz_lt, hreach, hcol⟩
    let z := prodOfIdx g htw.k_pos hz_lt
    have hz_eq : prodIdx g z = zIdx := prodIdx_prodOfIdx g htw.k_pos hz_lt
    rw [← hz_eq, prodReachMask_getD_iff g hwf tw htw um z] at hreach
    rw [← hz_eq, prodStepColorRaw_eq g hwf tw htw z] at hcol
    obtain ⟨bs, hbs⟩ := hreach
    exact ⟨bs, hbs.symm ▸ hcol⟩
  · rintro ⟨bs, hbs⟩
    let z := productRun (g.toParityGame hwf) (tw.toKTransducer htw) um bs
    refine ⟨prodIdx g z, prodIdx_lt g z, ?_, ?_⟩
    · exact (prodReachMask_getD_iff g hwf tw htw um z).mpr ⟨bs, rfl⟩
    · rw [prodStepColorRaw_eq g hwf tw htw z]
      exact hbs

/-- First reachable color-`2` flat product vertex from `startIdx`. -/
@[expose]
def findReachTarget (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) : ℕ :=
  let reach := prodReachMask g tw startIdx
  ((List.range (g.numV₁ * g.k)).find? fun z =>
    reach.getD z false && decide (prodStepColorRaw g tw z = 2)).getD 0

/-- Polynomial-time reachability-path extractor from `startIdx` to a color-`2` product vertex. -/
@[expose]
def findReachPath (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) : List ℕ :=
  extractPathGen g tw (fun _ => true) startIdx (findReachTarget g tw startIdx)

theorem findReachPath_bounds (g : FinGameInstance) (tw : TransducerCode) (startIdx : ℕ) :
    (findReachPath g tw startIdx).length ≤ g.numV₁ * g.k ∧
      ∀ b ∈ findReachPath g tw startIdx, b ≤ g.numGamma :=
  extractPathGen_bounds g tw (fun _ => true) startIdx (findReachTarget g tw startIdx)

/-- Exact soundness and length bound of `findReachPath`. -/
theorem findReachPath_spec (g : FinGameInstance) (hwf : g.WellFormed)
    (tw : TransducerCode) (htw : tw.ValidFor g.numSigma g.numGamma g.k)
    (s : Fin g.numV₁ × Fin g.k) (hcan : prodCanReachTwo g tw (prodIdx g s) = true) :
    ∃ path : List (Fin g.numGamma),
      path.map Fin.val = findReachPath g tw (prodIdx g s) ∧
      path.length ≤ g.numV₁ * g.k ∧
      productStepColor (g.toParityGame hwf) (tw.toKTransducer htw)
        (productRun (g.toParityGame hwf) (tw.toKTransducer htw) s path) = 2 := by
  simp only [prodCanReachTwo, List.any_eq_true, List.mem_range] at hcan
  obtain ⟨z₀, hz₀_lt, hz₀_ok⟩ := hcan
  have hz_prop :
      let z := findReachTarget g tw (prodIdx g s)
      z < g.numV₁ * g.k ∧
      (prodReachMask g tw (prodIdx g s)).getD z false = true ∧
      prodStepColorRaw g tw z = 2 := by
    dsimp only [findReachTarget]
    cases hf : (List.range (g.numV₁ * g.k)).find? _ with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      exact hf z₀ (List.mem_range.mpr hz₀_lt) hz₀_ok
    | some z =>
      have hz_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hz_ok := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz_ok
      simp only [Option.getD_some]
      exact ⟨hz_lt, hz_ok.1, hz_ok.2⟩
  obtain ⟨hz_lt, hz_reach, hz_col⟩ := hz_prop
  set zIdx := findReachTarget g tw (prodIdx g s)
  let zUM := prodOfIdx g htw.k_pos hz_lt
  have hz_eq : prodIdx g zUM = zIdx := prodIdx_prodOfIdx g htw.k_pos hz_lt
  rw [← hz_eq] at hz_reach
  obtain ⟨path, hmap, hlen, hrun, _⟩ :=
    extractPathGen_spec g hwf tw htw (fun _ => true) s zUM hz_reach
  refine ⟨path, ?_, hlen, ?_⟩
  · simpa [findReachPath, zIdx, hz_eq] using hmap
  · rw [hrun, ← prodStepColorRaw_eq g hwf tw htw zUM, hz_eq]
    exact hz_col

/-! ### Polynomial-Time Computability Certificates -/

section PolyTime

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `radicesOf` is polynomial-time. -/
theorem computableInPolyTime_radicesOf {g : γ → FinGameInstance}
    (hg : ComputableInPolyTime g encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => radicesOf (g x)) encIn (encList encNat) := by
  have hk_u := computableInPolyTime_k hg
  have hS_u := computableInPolyTime_numSigma hg
  have hG_u := computableInPolyTime_numGamma hg
  have hk_b := unary_to_binary.comp' hk_u
  have hS_b := unary_to_binary.comp' hS_u
  have hrep1 := replicate (encA := encNat) hk_u hS_b
  have hrep2 := replicate (encA := encNat) (unary_mul.comp' (hk_u.prod hG_u)) hk_b
  have happ := (listAppend encNat).comp' (hrep1.prod hrep2)
  exact (cons encNat).comp' (hk_b.prod happ)

/-- `zeroDigits` is polynomial-time. -/
theorem computableInPolyTime_zeroDigits {g : γ → FinGameInstance}
    (hg : ComputableInPolyTime g encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => zeroDigits (g x)) encIn (encList encNat) :=
  replicate (encA := encNat) ((length_list encNat).comp' (computableInPolyTime_radicesOf hg))
    (const (encOut := encNat) 0)

/-- `incMixedRadix` is polynomial-time. -/
theorem computableInPolyTime_incMixedRadix {digits radices : γ → List ℕ}
    (hd : ComputableInPolyTime digits encIn (encList encNat))
    (hr : ComputableInPolyTime radices encIn (encList encNat)) :
    ComputableInPolyTime (fun x => incMixedRadix (digits x) (radices x))
      encIn (encList encNat) := by
  refine mapWithInput (unary_range' ((length_list encNat).comp' hr)) ?_
  let encP := encPair encIn encUnary
  have hd1 := hd.comp' (fst encIn encUnary)
  have hr1 := hr.comp' (fst encIn encUnary)
  have hi := snd encIn encUnary
  have hcarry : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range p.2).all fun j =>
          decide ((radices p.1).getD j 1 ≤ (digits p.1).getD j 0 + 1))
      encP encBool := by
    refine allWithInput (unary_range' hi) ?_
    have hr2 := hr1.comp' (fst encP encUnary)
    have hd2 := hd1.comp' (fst encP encUnary)
    have hj := snd encP encUnary
    exact binary_le' (listGetDWithInput hr2 hj 1)
      (binary_add' (listGetDWithInput hd2 hj 0) (const (encOut := encNat) 1))
  have hd_i := listGetDWithInput hd1 hi 0
  have hr_i := listGetDWithInput hr1 hi 1
  have hd_inc := binary_add' hd_i (const (encOut := encNat) 1)
  exact ite' hcarry (ite_decide (binary_lt' hd_inc hr_i) hd_inc (const (encOut := encNat) 0)) hd_i

/-- `codeOfDigits` is polynomial-time. -/
theorem computableInPolyTime_codeOfDigits {g : γ → FinGameInstance} {digits : γ → List ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (hd : ComputableInPolyTime digits encIn (encList encNat)) :
    ComputableInPolyTime (fun x => codeOfDigits (g x) (digits x)) encIn encTransducerCode := by
  have hk := computableInPolyTime_k hg
  have hG := computableInPolyTime_numGamma hg
  have hstart : ComputableInPolyTime (fun x => (digits x).getD 0 0) encIn encNat :=
    listGetDWithInput hd (const (encOut := encUnary) 0) 0
  have hlabels : ComputableInPolyTime
      (fun x => (List.range (g x).k).map fun m => (digits x).getD (1 + m) 0)
      encIn (encList encNat) := by
    refine mapWithInput (unary_range' hk) ?_
    exact listGetDWithInput (hd.comp' (fst _ _))
      (unary_add' (const (encOut := encUnary) 1) (snd _ _)) 0
  have htrans : ComputableInPolyTime
      (fun x => (List.range (g x).k).map fun m =>
        (List.range (g x).numGamma).map fun b =>
          (digits x).getD (1 + (g x).k + m * (g x).numGamma + b) 0)
      encIn (encList (encList encNat)) := by
    refine mapWithInput (unary_range' hk) ?_
    have hG1 := hG.comp' (fst encIn encUnary)
    refine mapWithInput (unary_range' hG1) ?_
    have hfst := (fst encIn encUnary).comp' (fst (encPair encIn encUnary) encUnary)
    have hm := (snd encIn encUnary).comp' (fst (encPair encIn encUnary) encUnary)
    have hb := snd (encPair encIn encUnary) encUnary
    have hidx := unary_add'
      (unary_add' (unary_add' (const (encOut := encUnary) 1) (hk.comp' hfst))
        (unary_mul.comp' (hm.prod (hG.comp' hfst))))
      hb
    exact listGetDWithInput (hd.comp' hfst) hidx 0
  exact computableInPolyTime_mkTransducerCode hstart hlabels htrans

/-- `prodReachInSteps` is polynomial-time for unary `steps` and binary `startIdx`. -/
theorem computableInPolyTime_prodReachInSteps
    {g : γ → FinGameInstance} {tw : γ → TransducerCode}
    {guard : γ → ℕ → Bool} {steps startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hguard : ComputableInPolyTime (fun q : γ × ℕ => guard q.1 q.2)
      (encPair encIn encUnary) encBool)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime
      (fun x => prodReachInSteps (g x) (tw x) (guard x) (steps x) (startIdx x))
      encIn encBits := by
  have hN : ComputableInPolyTime (fun x => (g x).numV₁ * (g x).k) encIn encUnary :=
    unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hinit := computableInPolyTime_prodInitMask hN hstart
  have hstep : ComputableInPolyTime
      (fun q : γ × List Bool => prodStepMaskGen (g q.1) (tw q.1) (guard q.1) q.2)
      (encPair encIn encBits) encBits := by
    let encQ := encPair encIn encBits
    have hNP := hN.comp' (fst encIn encBits)
    have hlist : ComputableInPolyTime
        (fun q : γ × List Bool => prodStepMaskGen (g q.1) (tw q.1) (guard q.1) q.2)
        encQ (encList encBool) := by
      refine mapWithInput (unary_range' hNP) ?_
      let encQ1 := encPair encQ encUnary
      have hbit1 :=
        bitsGetDWithInput ((snd encIn encBits).comp' (fst encQ encUnary)) (snd encQ encUnary) false
      have hbit2 : ComputableInPolyTime
          (fun r : (γ × List Bool) × ℕ =>
            (List.range ((g r.1.1).numV₁ * (g r.1.1).k)).any fun idx =>
              r.1.2.getD idx false && guard r.1.1 idx &&
                (List.range (g r.1.1).numGamma).any fun b =>
                  decide (prodStepRaw (g r.1.1) (tw r.1.1) idx b = r.2))
          encQ1 encBool := by
        refine anyWithInput (unary_range' (hNP.comp' (fst encQ encUnary))) ?_
        let encQ2 := encPair encQ1 encUnary
        have hgetMask :=
          ((snd encIn encBits).comp' (fst encQ encUnary)).comp' (fst encQ1 encUnary)
        have hgetIn :=
          ((fst encIn encBits).comp' (fst encQ encUnary)).comp' (fst encQ1 encUnary)
        have hm := bitsGetDWithInput hgetMask (snd encQ1 encUnary) false
        have hgd := hguard.comp' (hgetIn.prod (snd encQ1 encUnary))
        have hG := computableInPolyTime_numGamma (hg.comp' hgetIn)
        have hanyB : ComputableInPolyTime
            (fun s : ((γ × List Bool) × ℕ) × ℕ =>
              (List.range (g s.1.1.1).numGamma).any fun b =>
                decide (prodStepRaw (g s.1.1.1) (tw s.1.1.1) s.2 b = s.1.2))
            encQ2 encBool := by
          refine anyWithInput (unary_range' hG) ?_
          have hst := computableInPolyTime_prodStepRaw
            (hg.comp' (hgetIn.comp' (fst encQ2 encUnary)))
            (htw.comp' (hgetIn.comp' (fst encQ2 encUnary)))
            ((snd encQ1 encUnary).comp' (fst encQ2 encUnary)) (snd encQ2 encUnary)
          have hidx' := unary_to_binary.comp'
            ((snd encQ encUnary).comp' ((fst encQ1 encUnary).comp' (fst encQ2 encUnary)))
          exact decide_eq' hst hidx'
        exact bool_and' (bool_and' hm hgd) hanyB
      exact bool_or' hbit1 hbit2
    exact (bits_encList_polyTime encBool).2.comp' hlist
  exact iterateWith (encState := encBits) (par := id)
    (step := fun x mask => prodStepMaskGen (g x) (tw x) (guard x) mask)
    id' hsteps hinit hstep hN.polyBounded
    (fun x i _ => by
      rw [encBits_apply]
      exact (prodStepMaskGen_iterate_length (g x) (tw x) (guard x) (startIdx x) i).le)

/-- `prodDistGen` is polynomial-time into `encUnary`. -/
theorem computableInPolyTime_prodDistGen
    {g : γ → FinGameInstance} {tw : γ → TransducerCode}
    {guard : γ → ℕ → Bool} {startIdx targetIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hguard : ComputableInPolyTime (fun q : γ × ℕ => guard q.1 q.2)
      (encPair encIn encUnary) encBool)
    (hstart : ComputableInPolyTime startIdx encIn encNat)
    (htarget : ComputableInPolyTime targetIdx encIn encUnary) :
    ComputableInPolyTime
      (fun x => prodDistGen (g x) (tw x) (guard x) (startIdx x) (targetIdx x))
      encIn encUnary := by
  have hN1 : ComputableInPolyTime (fun x => (g x).numV₁ * (g x).k + 1) encIn encUnary :=
    unary_add'
      (unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg)))
      (const (encOut := encUnary) 1)
  refine optionGetDWithInput (findWithInput (unary_range' hN1) ?_) (const (encOut := encUnary) 0)
  have hreach := computableInPolyTime_prodReachInSteps
    (guard := fun p idx => guard p.1 idx)
    (hg.comp' (fst encIn encUnary)) (htw.comp' (fst encIn encUnary))
    (hguard.comp' (((fst encIn encUnary).comp' (fst _ _)).prod (snd _ _)))
    (snd encIn encUnary) (hstart.comp' (fst encIn encUnary))
  exact bitsGetDWithInput hreach (htarget.comp' (fst encIn encUnary)) false

/-- `extractPathGen` is polynomial-time into `encList encNat`. -/
theorem computableInPolyTime_extractPathGen
    {g : γ → FinGameInstance} {tw : γ → TransducerCode}
    {guard : γ → ℕ → Bool} {startIdx targetIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hguard : ComputableInPolyTime (fun q : γ × ℕ => guard q.1 q.2)
      (encPair encIn encUnary) encBool)
    (hstart : ComputableInPolyTime startIdx encIn encNat)
    (htarget : ComputableInPolyTime targetIdx encIn encUnary) :
    ComputableInPolyTime
      (fun x => extractPathGen (g x) (tw x) (guard x) (startIdx x) (targetIdx x))
      encIn (encList encNat) := by
  have hN : ComputableInPolyTime (fun x => (g x).numV₁ * (g x).k) encIn encUnary :=
    unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hd := computableInPolyTime_prodDistGen hg htw hguard hstart htarget
  have hsSafe := computableInPolyTime_clampUnary hN hstart
  let encPar := encPair encIn encUnary
  let encState := encPair encUnary (encList encNat)
  have hpar : ComputableInPolyTime (fun x => (x, prodDistGen (g x) (tw x) (guard x)
      (startIdx x) (targetIdx x))) encIn encPar := id'.prod hd
  have hinit : ComputableInPolyTime (fun x => (clampUnary ((g x).numV₁ * (g x).k) (startIdx x),
      ([] : List ℕ))) encIn encState := hsSafe.prod (const (encOut := encList encNat) [])
  have hstep : ComputableInPolyTime
      (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ =>
        extractPathStep (g q.1.1.1) (tw q.1.1.1) (guard q.1.1.1) (targetIdx q.1.1.1)
          q.1.1.2 q.1.2 q.2)
      (encPair (encPair encPar encState) encUnary) encState := by
    let encQ := encPair (encPair encPar encState) encUnary
    have hx : ComputableInPolyTime (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ => q.1.1.1)
        encQ encIn := (fst encIn encUnary).comp' ((fst encPar encState).comp' (fst _ _))
    have hdQ : ComputableInPolyTime (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ => q.1.1.2)
        encQ encUnary := (snd encIn encUnary).comp' ((fst encPar encState).comp' (fst _ _))
    have hcurQ : ComputableInPolyTime (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ => q.1.2.1)
        encQ encUnary :=
      (fst encUnary (encList encNat)).comp' ((snd encPar encState).comp' (fst _ _))
    have hrevQ : ComputableInPolyTime (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ => q.1.2.2)
        encQ (encList encNat) :=
      (snd encUnary (encList encNat)).comp' ((snd encPar encState).comp' (fst _ _))
    have hiQ : ComputableInPolyTime (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ => q.2)
        encQ encUnary := snd (encPair encPar encState) encUnary
    have hrem : ComputableInPolyTime (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ => q.1.1.2 - 1 - q.2)
        encQ encUnary :=
      unary_sub.comp' ((unary_sub.comp' (hdQ.prod (const (encOut := encUnary) 1))).prod hiQ)
    have hG := computableInPolyTime_numGamma (hg.comp' hx)
    have hb : ComputableInPolyTime
        (fun q : ((γ × ℕ) × (ℕ × List ℕ)) × ℕ =>
          ((List.range (g q.1.1.1).numGamma).find? fun b =>
            (prodReachInSteps (g q.1.1.1) (tw q.1.1.1) (guard q.1.1.1)
              (q.1.1.2 - 1 - q.2) (prodStepRaw (g q.1.1.1) (tw q.1.1.1) q.1.2.1 b)).getD
                (targetIdx q.1.1.1) false).getD 0)
        encQ encUnary := by
      refine optionGetDWithInput (findWithInput (unary_range' hG) ?_)
        (const (encOut := encUnary) 0)
      have hx1 := hx.comp' (fst encQ encUnary)
      have hst1 := computableInPolyTime_prodStepRaw (hg.comp' hx1) (htw.comp' hx1)
        (hcurQ.comp' (fst encQ encUnary)) (snd encQ encUnary)
      have hreach := computableInPolyTime_prodReachInSteps
        (guard := fun r idx => guard r.1.1.1.1 idx)
        (hg.comp' hx1) (htw.comp' hx1)
        (hguard.comp' ((hx1.comp' (fst _ _)).prod (snd _ _)))
        (hrem.comp' (fst encQ encUnary)) hst1
      exact bitsGetDWithInput hreach (htarget.comp' hx1) false
    have hnxtRaw := computableInPolyTime_prodStepRaw (hg.comp' hx) (htw.comp' hx) hcurQ hb
    have hnxt := computableInPolyTime_clampUnary (hN.comp' hx) hnxtRaw
    have hcons := (cons encNat).comp' ((unary_to_binary.comp' hb).prod hrevQ)
    exact hnxt.prod hcons
  have hbound : ComputableInPolyTime
      (fun x => 2 * ((g x).numV₁ * (g x).k) + 1 +
        ((g x).numV₁ * (g x).k) * (2 * (g x).numGamma + 1)) encIn encUnary := by
    have h2N := unary_mul.comp' ((const (encOut := encUnary) 2).prod hN)
    have h2G1 := unary_add'
      (unary_mul.comp' ((const (encOut := encUnary) 2).prod (computableInPolyTime_numGamma hg)))
      (const (encOut := encUnary) 1)
    exact unary_add' (unary_add' h2N (const (encOut := encUnary) 1))
      (unary_mul.comp' (hN.prod h2G1))
  have hfold := foldlWith (encA := encUnary) (encL := encList encUnary)
    (encB := encState) (encP := encPar)
    (step := fun p => extractPathStep (g p.1) (tw p.1) (guard p.1) (targetIdx p.1) p.2)
    hpar (unary_range' hd) hinit hstep hbound.polyBounded (fun x k hk => by
      simp only [List.length_range] at hk
      have hb := foldl_extractPathStep_bounds (g x) (tw x) (guard x) (targetIdx x)
        (prodDistGen (g x) (tw x) (guard x) (startIdx x) (targetIdx x))
        (clampUnary ((g x).numV₁ * (g x).k) (startIdx x)) (clampUnary_le _ _) k hk
      have hd_le := prodDistGen_le (g x) (tw x) (guard x) (startIdx x) (targetIdx x)
      simp only [encState, length_encPair, encUnary_apply, List.length_replicate]
      have hlist_le :
          (encList encNat (((List.range (prodDistGen (g x) (tw x) (guard x) (startIdx x)
              (targetIdx x))).take k).foldl
            (extractPathStep (g x) (tw x) (guard x) (targetIdx x)
              (prodDistGen (g x) (tw x) (guard x) (startIdx x) (targetIdx x)))
            (clampUnary ((g x).numV₁ * (g x).k) (startIdx x), [])).2).length ≤
            ((g x).numV₁ * (g x).k) * (2 * (g x).numGamma + 1) := by
        have h1 := length_encList_le encNat _ (fun b hm => by
          have hsz : (encNat b).length ≤ b := by
            rw [encNat_apply, Nat.size_eq_bits_len]
            exact Nat.size_le.mpr Nat.lt_two_pow_self
          exact hsz.trans (hb.2.2 b hm))
        rw [hb.2.1] at h1
        exact h1.trans (Nat.mul_le_mul_right _ (hk.trans hd_le))
      have h1 := hb.1
      omega)
  exact (listReverse encNat).comp' ((snd encUnary (encList encNat)).comp' hfold)

/-- `findLassoCenter` is polynomial-time into `encUnary`. -/
theorem computableInPolyTime_findLassoCenter {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => findLassoCenter (g x) (tw x) (startIdx x)) encIn encUnary := by
  have hN := unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hreach := computableInPolyTime_prodReachMask hg htw hstart
  refine optionGetDWithInput (findWithInput (unary_range' hN) ?_) (const (encOut := encUnary) 0)
  let encP := encPair encIn encUnary
  have hg1 := hg.comp' (fst encIn encUnary)
  have htw1 := htw.comp' (fst encIn encUnary)
  have hz := snd encIn encUnary
  have hbit := bitsGetDWithInput (hreach.comp' (fst encIn encUnary)) hz false
  have hcol := computableInPolyTime_prodStepColorRaw hg1 htw1 hz
  have heven := decide_eq' (binary_mod' hcol (const (encOut := encNat) 2))
    (const (encOut := encNat) 0)
  have hret : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range (g p.1).numGamma).any fun b =>
          (prodReachMaskLe (g p.1) (tw p.1) (prodStepColorRaw (g p.1) (tw p.1) p.2)
            (prodStepRaw (g p.1) (tw p.1) p.2 b)).getD p.2 false)
      encP encBool := by
    refine anyWithInput (unary_range' (computableInPolyTime_numGamma hg1)) ?_
    have hle := computableInPolyTime_prodReachMaskLe (hg1.comp' (fst _ _))
      (htw1.comp' (fst _ _)) (hcol.comp' (fst _ _))
      (computableInPolyTime_prodStepRaw (hg1.comp' (fst _ _)) (htw1.comp' (fst _ _))
        (hz.comp' (fst _ _)) (snd _ _))
    exact bitsGetDWithInput hle (hz.comp' (fst _ _)) false
  exact bool_and' (bool_and' hbit heven) hret

/-- `findLassoFirstAct` is polynomial-time into `encUnary`. -/
theorem computableInPolyTime_findLassoFirstAct {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {z : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hz : ComputableInPolyTime z encIn encUnary) :
    ComputableInPolyTime (fun x => findLassoFirstAct (g x) (tw x) (z x)) encIn encUnary := by
  have hcol := computableInPolyTime_prodStepColorRaw hg htw hz
  refine optionGetDWithInput (findWithInput (unary_range' (computableInPolyTime_numGamma hg)) ?_)
    (const (encOut := encUnary) 0)
  have hle := computableInPolyTime_prodReachMaskLe (hg.comp' (fst _ _))
    (htw.comp' (fst _ _)) (hcol.comp' (fst _ _))
    (computableInPolyTime_prodStepRaw (hg.comp' (fst _ _)) (htw.comp' (fst _ _))
      (hz.comp' (fst _ _)) (snd _ _))
  exact bitsGetDWithInput hle (hz.comp' (fst _ _)) false

/-- `findWinningLasso` is polynomial-time into `encPair (encList encNat) (encList encNat)`. -/
theorem computableInPolyTime_findWinningLasso {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => findWinningLasso (g x) (tw x) (startIdx x))
      encIn (encPair (encList encNat) (encList encNat)) := by
  have hz := computableInPolyTime_findLassoCenter hg htw hstart
  have hc := computableInPolyTime_prodStepColorRaw hg htw hz
  have hb₀ := computableInPolyTime_findLassoFirstAct hg htw hz
  have hstem := computableInPolyTime_extractPathGen (guard := fun _ _ => true)
    hg htw (const (encOut := encBool) true) hstart hz
  have htail := computableInPolyTime_extractPathGen
    (guard := fun x idx => decide (prodStepColorRaw (g x) (tw x) idx ≤
      prodStepColorRaw (g x) (tw x) (findLassoCenter (g x) (tw x) (startIdx x))))
    hg htw
    (binary_le'
      (computableInPolyTime_prodStepColorRaw (hg.comp' (fst encIn encUnary))
        (htw.comp' (fst encIn encUnary)) (snd encIn encUnary))
      (hc.comp' (fst encIn encUnary)))
    (computableInPolyTime_prodStepRaw hg htw hz hb₀) hz
  exact hstem.prod ((cons encNat).comp' ((unary_to_binary.comp' hb₀).prod htail))

/-- `prodCanReachTwo` is polynomial-time. -/
theorem computableInPolyTime_prodCanReachTwo {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => prodCanReachTwo (g x) (tw x) (startIdx x)) encIn encBool := by
  have hN := unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hreach := computableInPolyTime_prodReachMask hg htw hstart
  refine anyWithInput (unary_range' hN) ?_
  exact bool_and'
    (bitsGetDWithInput (hreach.comp' (fst encIn encUnary)) (snd encIn encUnary) false)
    (decide_eq'
      (computableInPolyTime_prodStepColorRaw (hg.comp' (fst encIn encUnary))
        (htw.comp' (fst encIn encUnary)) (snd encIn encUnary))
      (const (encOut := encNat) 2))

/-- `findReachTarget` is polynomial-time into `encUnary`. -/
theorem computableInPolyTime_findReachTarget {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => findReachTarget (g x) (tw x) (startIdx x)) encIn encUnary := by
  have hN := unary_mul.comp' ((computableInPolyTime_numV₁ hg).prod (computableInPolyTime_k hg))
  have hreach := computableInPolyTime_prodReachMask hg htw hstart
  refine optionGetDWithInput (findWithInput (unary_range' hN) ?_) (const (encOut := encUnary) 0)
  exact bool_and'
    (bitsGetDWithInput (hreach.comp' (fst encIn encUnary)) (snd encIn encUnary) false)
    (decide_eq'
      (computableInPolyTime_prodStepColorRaw (hg.comp' (fst encIn encUnary))
        (htw.comp' (fst encIn encUnary)) (snd encIn encUnary))
      (const (encOut := encNat) 2))

/-- `findReachPath` is polynomial-time into `encList encNat`. -/
theorem computableInPolyTime_findReachPath {g : γ → FinGameInstance}
    {tw : γ → TransducerCode} {startIdx : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encFinGameInstance)
    (htw : ComputableInPolyTime tw encIn encTransducerCode)
    (hstart : ComputableInPolyTime startIdx encIn encNat) :
    ComputableInPolyTime (fun x => findReachPath (g x) (tw x) (startIdx x))
      encIn (encList encNat) :=
  computableInPolyTime_extractPathGen (guard := fun _ _ => true)
    hg htw (const (encOut := encBool) true)
    hstart (computableInPolyTime_findReachTarget hg htw hstart)

end PolyTime

end Papers.arxiv_2109_08316
