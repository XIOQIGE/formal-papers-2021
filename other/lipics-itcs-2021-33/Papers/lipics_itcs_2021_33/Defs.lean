module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Ron-Zewi, Ronen Shaltiel, and Nithin
   Varma, "Query Complexity Lower Bounds for Local List-Decoding and Hard-Core Predicates (Even
   for Small Rate and Huge Lists)", lipics-itcs-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Local List-Decoding and Hard-Core Black-Box Reductions

This module formalizes the core definitions from Noga Ron-Zewi, Ronen Shaltiel, and
Nithin Varma, *Query Complexity Lower Bounds for Local List-Decoding and Hard-Core
Predicates (Even for Small Rate and Huge Lists)* (ITCS 2021):

* Definition 1 (`listOf`, `IsListDecodableCode`): Hamming balls of codewords and
  combinatorial `(α, L)`-list-decodability (bridged to `Cslib.Code.IsListDecodable`).
* Definition 2 (`LocallyComputes`): randomized local computation of a message `m ∈ {0,1}^k`
  with coordinatewise error at most `δ`.
* Definition 3 (`LocalListDecoder`, `IsLocalListDecoder`): adaptive `q`-query
  `(α, L, q, δ)`-local list-decoders using shared random coins `r^shared` and local coins `r`.
* Definitions 15 & 16 (`bscNoisePMF`, `rnsyPMF`): the binary symmetric channel `BSC_p^n`
  and the random noisy codeword experiment `RNSY_p^Enc`.
* Definition 18 (`NonuniformBBProof`, `IsNonuniformBBProof`): nonuniform black-box proofs
  for hard-core predicates for hard-to-compute functions.
-/

public section

namespace Papers.lipics_itcs_2021_33

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped unitInterval

/-! ### Definition 1: List-decodable codes -/

/-- Relative Hamming distance between two binary strings of length `n`. -/
noncomputable def relHammingDist {n : ℕ} (x y : BitString n) : ℝ :=
  (hammingDist x y : ℝ) / n

/-- Symmetry of relative Hamming distance. -/
theorem relHammingDist_comm {n : ℕ} (x y : BitString n) :
    relHammingDist x y = relHammingDist y x := by
  simp only [relHammingDist, hammingDist_comm]

/-- Nonnegativity of relative Hamming distance. -/
theorem relHammingDist_nonneg {n : ℕ} (x y : BitString n) :
    0 ≤ relHammingDist x y := by
  unfold relHammingDist
  positivity

/-- Self-distance is zero. -/
@[simp] theorem relHammingDist_self {n : ℕ} (x : BitString n) :
    relHammingDist x x = 0 := by
  simp [relHammingDist]

/-- Relative Hamming distance is at most `1`. -/
theorem relHammingDist_le_one {n : ℕ} (x y : BitString n) :
    relHammingDist x y ≤ 1 := by
  unfold relHammingDist
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h : (hammingDist x y : ℝ) ≤ n := by
      exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin n)
    exact (div_le_one (by exact_mod_cast hn)).2 h

/-- Relative Hamming distance of `enc + z` from `enc` is the relative Hamming weight of `z`. -/
theorem relHammingDist_add_left {n : ℕ} (c z : BitString n) :
    relHammingDist c (c + z) = (BitString.weight z : ℝ) / n := by
  rw [relHammingDist, hammingDist_eq_weight_add, BitString.add_cancel_left]

/-- **Definition 1 (List of nearby messages)**: `List_α^Enc(w)` is the finset of messages `m`
whose codeword `Enc m` has relative Hamming distance at most `α` from `w`. -/
noncomputable def listOf {k n : ℕ} (enc : BitString k → BitString n) (α : ℝ)
    (w : BitString n) : Finset (BitString k) := by
  classical
  exact univ.filter fun m => relHammingDist (enc m) w ≤ α

@[simp] theorem mem_listOf {k n : ℕ} {enc : BitString k → BitString n} {α : ℝ}
    {w : BitString n} {m : BitString k} :
    m ∈ listOf enc α w ↔ relHammingDist (enc m) w ≤ α := by
  classical
  simp [listOf]

/-- Every message belongs to the list around its own codeword when `0 ≤ α`. -/
theorem self_mem_listOf {k n : ℕ} (enc : BitString k → BitString n) {α : ℝ}
    (hα : 0 ≤ α) (m : BitString k) :
    m ∈ listOf enc α (enc m) := by
  simp [hα]

/-- **Definition 1 (`(α, L)`-list-decodable code)**: `Enc` is `(α, L)`-list-decodable if
`|List_α^Enc(w)| ≤ L` for every received word `w`. -/
def IsListDecodableCode {k n : ℕ} (enc : BitString k → BitString n) (α : ℝ) (L : ℕ) : Prop :=
  ∀ w : BitString n, (listOf enc α w).card ≤ L

/-- When `enc` is injective and `0 < n`, `IsListDecodableCode enc α L` agrees with
`Cslib.Code.IsListDecodable (Set.range enc) α L`. -/
theorem isListDecodableCode_iff_cslib {k n : ℕ} (hn : 0 < n)
    {enc : BitString k → BitString n} (henc : Function.Injective enc) (α : ℝ) (L : ℕ) :
    IsListDecodableCode enc α L ↔ Code.IsListDecodable (Set.range enc) α L := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiff (w : BitString n) :
      {c ∈ Set.range enc | (hammingDist c w : ℝ) ≤ α * Fintype.card (Fin n)} =
        (((listOf enc α w).image enc : Finset (BitString n)) : Set (BitString n)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_range, Finset.mem_coe, Finset.mem_image, mem_listOf,
      relHammingDist, Fintype.card_fin, div_le_iff₀ hnR]
    constructor
    · rintro ⟨⟨m, rfl⟩, hm⟩
      exact ⟨m, hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, rfl⟩, hm⟩
  constructor
  · intro h w
    rw [hiff w, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ henc,
      Nat.cast_le]
    exact h w
  · intro h w
    have hw := h w
    rw [hiff w, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ henc,
      Nat.cast_le] at hw
    exact hw

/-! ### Definition 2: Randomized local computation -/

/-- **Definition 2 (Randomized local computation)**: a procedure `P i r` locally computes
`m : BitString k` with error at most `δ` if for every coordinate `i : Fin k`, the uniform
probability over `r : R` that `P i r = m i` is at least `1 - δ`. -/
def LocallyComputes {k : ℕ} {R : Type*} [Fintype R]
    (P : Fin k → R → Bool) (m : BitString k) (δ : ℝ) : Prop :=
  ∀ i : Fin k, 1 - δ ≤
    ((univ.filter fun r : R => P i r = m i).card : ℝ) / Fintype.card R

theorem locallyComputes_iff {k : ℕ} {R : Type*} [Fintype R]
    (P : Fin k → R → Bool) (m : BitString k) (δ : ℝ) :
    LocallyComputes P m δ ↔
      ∀ i : Fin k, 1 - δ ≤
        ((univ.filter fun r : R => P i r = m i).card : ℝ) / Fintype.card R := by
  rw [LocallyComputes]

/-- Equivalent error-probability form of `LocallyComputes`. -/
theorem locallyComputes_iff_error_le {k : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (P : Fin k → R → Bool) (m : BitString k) (δ : ℝ) :
    LocallyComputes P m δ ↔
      ∀ i : Fin k,
        ((univ.filter fun r : R => P i r ≠ m i).card : ℝ) / Fintype.card R ≤ δ := by
  have hcard : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  refine forall_congr' fun i => ?_
  have hsplit : ((univ.filter fun r : R => P i r = m i).card : ℝ) +
      ((univ.filter fun r : R => P i r ≠ m i).card : ℝ) = Fintype.card R := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ)
      fun r : R => P i r = m i).trans (card_univ)
  rw [le_div_iff₀ hcard, div_le_iff₀ hcard]
  constructor <;> intro h <;> linarith

/-- Monotonicity of `LocallyComputes` in the error bound `δ`. -/
theorem LocallyComputes.mono {k : ℕ} {R : Type*} [Fintype R]
    {P : Fin k → R → Bool} {m : BitString k} {δ₁ δ₂ : ℝ}
    (h : LocallyComputes P m δ₁) (hδ : δ₁ ≤ δ₂) :
    LocallyComputes P m δ₂ :=
  fun i => le_trans (by linarith) (h i)

/-- A procedure cannot locally compute two distinct messages with error `δ < 1 / 2`. -/
theorem LocallyComputes.unique {k : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    {P : Fin k → R → Bool} {m₁ m₂ : BitString k} {δ : ℝ} (hδ : δ < 1 / 2)
    (h₁ : LocallyComputes P m₁ δ) (h₂ : LocallyComputes P m₂ δ) :
    m₁ = m₂ := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hc1 := h₁ i
  have hc2 := h₂ i
  have hdisj : Disjoint (univ.filter fun r : R => P i r = m₁ i)
      (univ.filter fun r : R => P i r = m₂ i) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [mem_filter] at hr1 hr2
    exact hi (hr1.2.symm.trans hr2.2)
  have hsum_card : (univ.filter fun r : R => P i r = m₁ i).card +
      (univ.filter fun r : R => P i r = m₂ i).card ≤ Fintype.card R := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans_eq (card_univ)
  have hcard : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hsumR : ((univ.filter fun r : R => P i r = m₁ i).card : ℝ) / Fintype.card R +
      ((univ.filter fun r : R => P i r = m₂ i).card : ℝ) / Fintype.card R ≤ 1 := by
    rw [← add_div, div_le_one hcard]
    exact_mod_cast hsum_card
  linarith

/-! ### Definition 3: Local list-decoders -/

/-- **Definition 3 (Local list-decoder structure)**: an oracle procedure making at most `q`
adaptive queries to `w : BitString n`, taking message index `i : Fin k`, list index `j : Fin L`,
shared coins `rShared : RShared`, and local coins `rLocal : RLocal`. Each fixed choice of
`(i, j, rShared, rLocal)` is an adaptive `DecisionTree (Fin n) Bool` of depth at most `q`. -/
structure LocalListDecoder (k n L q : ℕ) where
  /-- Finite nonempty space of shared random coins. -/
  RShared : Type
  /-- Finite nonempty space of local random coins. -/
  RLocal : Type
  /-- Fintype instance for shared random coins. -/
  [fintypeRShared : Fintype RShared]
  /-- Nonempty instance for shared random coins. -/
  [nonemptyRShared : Nonempty RShared]
  /-- Fintype instance for local random coins. -/
  [fintypeRLocal : Fintype RLocal]
  /-- Nonempty instance for local random coins. -/
  [nonemptyRLocal : Nonempty RLocal]
  /-- Adaptive oracle decision tree for each `(i, j, rShared, rLocal)`. -/
  dec : Fin k → Fin L → RShared → RLocal → DecisionTree (Fin n) Bool
  /-- Worst-case query bound `≤ q`. -/
  depth_le : ∀ i j rS rL, (dec i j rS rL).depth ≤ q

instance {k n L q : ℕ} (D : LocalListDecoder k n L q) : Fintype D.RShared :=
  D.fintypeRShared

instance {k n L q : ℕ} (D : LocalListDecoder k n L q) : Nonempty D.RShared :=
  D.nonemptyRShared

instance {k n L q : ℕ} (D : LocalListDecoder k n L q) : Fintype D.RLocal :=
  D.fintypeRLocal

instance {k n L q : ℕ} (D : LocalListDecoder k n L q) : Nonempty D.RLocal :=
  D.nonemptyRLocal

/-- **Definition 3 (`(α, L, q, δ)`-local list-decoder)**: for every word `w : BitString n` and
every message `m ∈ listOf enc α w`, with probability at least `2 / 3` over `rShared`, there
exists `j : Fin L` such that `dec · j rShared ·` evaluated on `w` locally computes `m` with
error `δ`. -/
def IsLocalListDecoder {k n L q : ℕ} (enc : BitString k → BitString n)
    (α : ℝ) (δ : ℝ) (D : LocalListDecoder k n L q) : Prop :=
  ∀ (w : BitString n) (m : BitString k), m ∈ listOf enc α w →
    (2 : ℝ) / 3 ≤
      ((@Finset.filter D.RShared
        (fun rS => ∃ j : Fin L, LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m δ)
        (Classical.decPred _) univ).card : ℝ) / Fintype.card D.RShared

theorem isLocalListDecoder_iff {k n L q : ℕ} (enc : BitString k → BitString n)
    (α : ℝ) (δ : ℝ) (D : LocalListDecoder k n L q) :
    IsLocalListDecoder enc α δ D ↔
      ∀ (w : BitString n) (m : BitString k), m ∈ listOf enc α w →
        (2 : ℝ) / 3 ≤
          ((@Finset.filter D.RShared
            (fun rS => ∃ j : Fin L,
              LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m δ)
            (Classical.decPred _) univ).card : ℝ) / Fintype.card D.RShared := by
  rw [IsLocalListDecoder]

/-- For any `(α, L, q, δ)`-local list-decoder with `0 ≤ α` and `δ < 1 / 2`, every list
`|listOf enc α w|` has size at most `(3 / 2) * L`. -/
theorem card_listOf_le_of_isLocalListDecoder {k n L q : ℕ}
    {enc : BitString k → BitString n} {α δ : ℝ} {D : LocalListDecoder k n L q}
    (hD : IsLocalListDecoder enc α δ D) (hδ : δ < 1 / 2) (w : BitString n) :
    ((listOf enc α w).card : ℝ) ≤ (3 / 2 : ℝ) * L := by
  classical
  have hS_pos : (0 : ℝ) < Fintype.card D.RShared := by
    exact_mod_cast Fintype.card_pos (α := D.RShared)
  let good (m : BitString k) (rS : D.RShared) : Prop :=
    ∃ j : Fin L, LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m δ
  have hlower : (2 : ℝ) / 3 * (listOf enc α w).card * Fintype.card D.RShared ≤
      ((∑ m ∈ listOf enc α w, (univ.filter fun rS => good m rS).card : ℕ) : ℝ) := by
    have hsum : ∑ m ∈ listOf enc α w,
        ((2 : ℝ) / 3 * Fintype.card D.RShared) ≤
        ∑ m ∈ listOf enc α w, ((univ.filter fun rS => good m rS).card : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hDm := (le_div_iff₀ hS_pos).1 (hD w m hm)
      convert hDm using 3
      ext rS
      simp [good]
    simp only [sum_const, nsmul_eq_mul] at hsum
    have hlhs : (2 : ℝ) / 3 * (listOf enc α w).card * Fintype.card D.RShared =
        (listOf enc α w).card * ((2 : ℝ) / 3 * Fintype.card D.RShared) := by ring
    have hrhs : ((∑ m ∈ listOf enc α w, (univ.filter fun rS => good m rS).card : ℕ) : ℝ) =
        ∑ m ∈ listOf enc α w, ((univ.filter fun rS => good m rS).card : ℝ) := by
      push_cast; rfl
    rw [hlhs, hrhs]
    exact hsum
  have hswap : (∑ m ∈ listOf enc α w, (univ.filter fun rS => good m rS).card) =
      ∑ rS : D.RShared, (listOf enc α w |>.filter fun m => good m rS).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hupper_each (rS : D.RShared) :
      ((listOf enc α w).filter fun m => good m rS).card ≤ L := by
    let hit : Finset (BitString k) :=
      univ.filter fun m => ∃ j : Fin L, LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m δ
    have hsub : (listOf enc α w).filter (fun m => good m rS) ⊆ hit := fun m hm => by
      simp only [mem_filter, mem_univ, true_and, hit] at hm ⊢
      exact hm.2
    refine (card_le_card hsub).trans ?_
    have hbij : hit.card ≤
        (univ.image fun j : Fin L =>
          if h : ∃ m, LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m δ
          then some h.choose else none).card := by
      refine card_le_card_of_injOn
        (fun m => some m) ?_ (fun _ _ _ _ h => Option.some.inj h)
      intro m hm
      rw [Finset.mem_coe, Finset.mem_filter] at hm
      obtain ⟨j, hj⟩ := hm.2
      simp only [Finset.mem_coe, mem_image, mem_univ, true_and]
      refine ⟨j, ?_⟩
      have hex : ∃ m', LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m' δ := ⟨m, hj⟩
      simp only [hex, ↓reduceDIte]
      congr 1
      exact hex.choose_spec.unique hδ hj
    exact hbij.trans (card_image_le.trans (by simp))
  have hupper : (∑ rS : D.RShared, ((listOf enc α w).filter fun m => good m rS).card : ℝ) ≤
      (Fintype.card D.RShared : ℝ) * L := by
    have : ∑ rS : D.RShared, ((listOf enc α w).filter fun m => good m rS).card ≤
        ∑ _rS : D.RShared, L := Finset.sum_le_sum fun rS _ => hupper_each rS
    simpa [sum_const, nsmul_eq_mul] using (Nat.cast_le (α := ℝ)).2 this
  have hlower' : (2 : ℝ) / 3 * (listOf enc α w).card * Fintype.card D.RShared ≤
      ∑ rS : D.RShared, (((listOf enc α w).filter fun m => good m rS).card : ℝ) := by
    rw [← Nat.cast_sum, ← hswap]
    exact hlower
  have hcomb : (2 : ℝ) / 3 * (listOf enc α w).card * Fintype.card D.RShared ≤
      (Fintype.card D.RShared : ℝ) * L := hlower'.trans hupper
  have hdiv : (2 : ℝ) / 3 * (listOf enc α w).card ≤ L :=
    le_of_mul_le_mul_right (by linarith) hS_pos
  linarith

/-- If a code `BitString k → BitString n` admits a `(1/2 - ε, L, q, δ)`-LLD with `ε ≤ 1/2`
and `δ < 1/2`, then `L ≥ 1` and `2^k ≤ (3/2) * 2^n * L`. -/
theorem two_pow_le_of_isLocalListDecoder {k n L q : ℕ}
    {enc : BitString k → BitString n} {α δ : ℝ} {D : LocalListDecoder k n L q}
    (hD : IsLocalListDecoder enc α δ D) (hα : 0 ≤ α) (hδ : δ < 1 / 2) :
    1 ≤ L ∧ (2 : ℝ) ^ k ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ n * L := by
  have hL1 : 1 ≤ L := by
    have hmem := self_mem_listOf enc hα (fun _ => false)
    have hcard : 1 ≤ (listOf enc α (enc (fun _ => false))).card :=
      Finset.card_pos.2 ⟨_, hmem⟩
    have hle := card_listOf_le_of_isLocalListDecoder hD hδ (enc (fun _ => false))
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) * L := le_trans (by exact_mod_cast hcard) hle
    by_contra! h0
    have hL0 : L = 0 := by omega
    rw [hL0] at h1
    norm_num at h1
  have hsum : (2 : ℝ) ^ k = ∑ w : BitString n,
      ((univ.filter fun m : BitString k => enc m = w).card : ℝ) := by
    norm_cast
    rw [← Finset.card_sigma]
    have hbij : (univ.sigma fun w : BitString n =>
        univ.filter fun m : BitString k => enc m = w).card =
        (univ : Finset (BitString k)).card := by
      refine card_bij (fun p _ => p.2) (fun _ _ => mem_univ _)
        (fun a ha b hb hab => ?_) (fun m _ => ?_)
      · simp only [mem_sigma, mem_univ, mem_filter, true_and] at ha hb
        exact Sigma.ext (ha.symm.trans (congrArg enc hab.symm ▸ hb)) (heq_of_eq hab)
      · exact ⟨⟨enc m, m⟩, by simp, rfl⟩
    simpa [Fintype.card_fun, Fintype.card_bool] using hbij.symm
  have hle_sum : ∑ w : BitString n,
      ((univ.filter fun m : BitString k => enc m = w).card : ℝ) ≤
      ∑ _w : BitString n, (3 / 2 : ℝ) * L := by
    refine Finset.sum_le_sum fun w _ => ?_
    have hsub : (univ.filter fun m : BitString k => enc m = w) ⊆ listOf enc α w := by
      intro m hm
      simp only [mem_filter, mem_univ, true_and] at hm
      simp [hm, hα]
    have hcard_le : ((univ.filter fun m : BitString k => enc m = w).card : ℝ) ≤
        (listOf enc α w).card := by exact_mod_cast card_le_card hsub
    exact hcard_le.trans (card_listOf_le_of_isLocalListDecoder hD hδ w)
  rw [sum_const, nsmul_eq_mul] at hle_sum
  have hcard_n : ((univ : Finset (BitString n)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  rw [hcard_n] at hle_sum
  refine ⟨hL1, ?_⟩
  linarith

/-! ### Definitions 15 & 16: Binary symmetric channel and random noisy codewords -/

/-- **Definition 15 (Binary symmetric channel)**: `bscNoisePMF n p` is the `PMF` of `n`
i.i.d. `Bernoulli(p)` bits on `BitString n`. -/
noncomputable def bscNoisePMF (n : ℕ) (p : I) : PMF (BitString n) :=
  Cslib.BitString.bscNoise (ι := Fin n) p

@[simp] theorem bscNoisePMF_eq (n : ℕ) (p : I) :
    bscNoisePMF n p = Cslib.BitString.bscNoise (ι := Fin n) p := by
  rw [bscNoisePMF]

/-- **Definition 16 (Random noisy codewords)**: `rnsyPMF enc p` samples `m` uniformly from
`BitString k`, noise `z` from `bscNoisePMF n p`, and returns `(m, z, enc m + z)`. -/
noncomputable def rnsyPMF {k n : ℕ} (enc : BitString k → BitString n) (p : I) :
    PMF (BitString k × BitString n × BitString n) := do
  let m ← PMF.uniformOfFintype (BitString k)
  let z ← bscNoisePMF n p
  pure (m, z, enc m + z)

/-- At `p = 1/2`, `bscNoisePMF n (1/2)` is the uniform distribution on `BitString n`. -/
theorem bscNoisePMF_half_eq_uniform (n : ℕ) :
    bscNoisePMF n ⟨1 / 2, by norm_num⟩ = PMF.uniformOfFintype (BitString n) := by
  ext z
  rw [bscNoisePMF, ← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [Cslib.BitString.bscNoise_apply_toReal, Cslib.BitString.bernoulliWeight_one_half]
  simp [PMF.uniformOfFintype_apply]

/-! ### Hadamard code (Section 1.2) -/

/-- The Hadamard code `Enc^Had : BitString k → BitString (2^k)` indexed by `r : BitString k`. -/
def hadamardEnc {k : ℕ} (x : BitString k) (r : BitString k) : Bool :=
  Cslib.BitString.hadamardCode x r

@[simp] theorem hadamardEnc_eq {k : ℕ} (x r : BitString k) :
    hadamardEnc x r = Cslib.BitString.hadamardCode x r := by
  rw [hadamardEnc]

/-! ### Definition 18: Nonuniform black-box proofs for hard-core predicates -/

/-- **Definition 18 (Nonuniform black-box proof for hard-core predicates for hard-to-compute
functions)**: a pair `(con, red)` where `con` maps `g : BitString ℓ → BitString ℓ` to a
predicate `BitString ℓ' → Bool`, and `red x α` is a `q`-query adaptive oracle decision tree
querying an adversary `h : BitString ℓ' → Bool` and outputting a guess in `BitString ℓ`. -/
structure NonuniformBBProof (ℓ ℓ' q t : ℕ) where
  /-- Construction map taking `g` to `g^pred`. -/
  con : (BitString ℓ → BitString ℓ) → (BitString ℓ' → Bool)
  /-- Adaptive `q`-query reduction taking input `x` and nonuniform advice `α`. -/
  red : BitString ℓ → BitString t → DecisionTree (BitString ℓ') (BitString ℓ)
  /-- Worst-case query bound `≤ q`. -/
  depth_le : ∀ x α, (red x α).depth ≤ q

/-- Correctness of a nonuniform black-box proof with parameters `(ρ, ε)`: whenever an
adversary `h` agrees with `con g` on at least a `1/2 + ε` fraction of `BitString ℓ'`, there
exists `α : BitString t` such that `red · α` evaluated with oracle `h` computes `g` on at
least a `ρ` fraction of `BitString ℓ`. -/
def IsNonuniformBBProof {ℓ ℓ' q t : ℕ} (ρ ε : ℝ) (P : NonuniformBBProof ℓ ℓ' q t) : Prop :=
  ∀ (g : BitString ℓ → BitString ℓ) (h : BitString ℓ' → Bool),
    (1 / 2 + ε : ℝ) ≤
      ((univ.filter fun y : BitString ℓ' => h y = P.con g y).card : ℝ) / (2 : ℝ) ^ ℓ' →
    ∃ α : BitString t,
      ρ ≤ ((univ.filter fun x : BitString ℓ => (P.red x α).eval h = g x).card : ℝ) /
        (2 : ℝ) ^ ℓ

theorem isNonuniformBBProof_iff {ℓ ℓ' q t : ℕ} (ρ ε : ℝ) (P : NonuniformBBProof ℓ ℓ' q t) :
    IsNonuniformBBProof ρ ε P ↔
      ∀ (g : BitString ℓ → BitString ℓ) (h : BitString ℓ' → Bool),
        (1 / 2 + ε : ℝ) ≤
          ((univ.filter fun y : BitString ℓ' => h y = P.con g y).card : ℝ) / (2 : ℝ) ^ ℓ' →
        ∃ α : BitString t,
          ρ ≤ ((univ.filter fun x : BitString ℓ => (P.red x α).eval h = g x).card : ℝ) /
            (2 : ℝ) ^ ℓ := by
  rw [IsNonuniformBBProof]

/-! ### Non-vacuity witnesses for the core definitions -/

/-- Concrete non-vacuity witness for `IsLocalListDecoder`: the 3-bit repetition code admits a
`(1/3, 1, 3, 0)`-local list-decoder on `BitString 1 → BitString 3`. -/
theorem exists_nondegenerate_localListDecoder :
    ∃ (enc : BitString 1 → BitString 3) (D : LocalListDecoder 1 3 1 3),
      IsLocalListDecoder enc (1 / 3) 0 D := by
  let enc : BitString 1 → BitString 3 := fun m _ => m 0
  let tree : DecisionTree (Fin 3) Bool :=
    .node 0
      (.node 1
        (.leaf false)
        (.node 2 (.leaf false) (.leaf true)))
      (.node 1
        (.node 2 (.leaf false) (.leaf true))
        (.leaf true))
  have htree_depth : tree.depth ≤ 3 := by decide
  let D : LocalListDecoder 1 3 1 3 :=
    { RShared := PUnit
      RLocal := PUnit
      dec := fun _ _ _ _ => tree
      depth_le := fun _ _ _ _ => htree_depth }
  refine ⟨enc, D, fun w m hm => ?_⟩
  classical
  rw [mem_listOf, relHammingDist] at hm
  have hwt : hammingDist (enc m) w ≤ 1 := by
    have hle : (hammingDist (enc m) w : ℝ) ≤ 1 := by linarith
    exact_mod_cast hle
  have hsum_le : (if w 0 ≠ m 0 then 1 else 0) + (if w 1 ≠ m 0 then 1 else 0) +
      (if w 2 ≠ m 0 then 1 else 0) ≤ 1 := by
    have hsum_eq : hammingDist (enc m) w = (if enc m 0 ≠ w 0 then 1 else 0) +
        (if enc m 1 ≠ w 1 then 1 else 0) + (if enc m 2 ≠ w 2 then 1 else 0) := by
      simp [hammingDist, Finset.card_filter, Fin.sum_univ_three]
    rw [hsum_eq] at hwt
    simpa [enc, ne_comm] using hwt
  have heval : tree.eval w = m 0 := by
    simp only [tree, DecisionTree.eval_node, DecisionTree.eval_leaf]
    cases hm0 : m 0 <;> cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases hw2 : w 2 <;>
      simp [hm0, hw0, hw1, hw2] at hsum_le ⊢
  have hloc : LocallyComputes (fun (_ : Fin 1) (_ : PUnit) => tree.eval w) m 0 := by
    intro i
    rw [Fin.eq_zero i]
    simp [heval]
  have hfilt : (univ.filter fun rS : D.RShared =>
      ∃ j : Fin 1, LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨PUnit.unit, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, mem_singleton, true_and]
    constructor
    · intro _; rfl
    · intro _; exact ⟨0, hloc⟩
  have hgoal : (2 : ℝ) / 3 ≤
      ((@Finset.filter D.RShared
        (fun rS => ∃ j : Fin 1, LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m 0)
        (Classical.decPred _) univ).card : ℝ) / Fintype.card D.RShared := by
    convert (by norm_num : (2 : ℝ) / 3 ≤ (1 : ℝ) / 1) using 1
    rw [show (@Finset.filter D.RShared
        (fun rS => ∃ j : Fin 1, LocallyComputes (fun i rL => (D.dec i j rS rL).eval w) m 0)
        (Classical.decPred _) univ).card = 1 by convert hfilt, Nat.cast_one]
    simp [D]
  exact hgoal

/-- Concrete non-vacuity witness for `IsNonuniformBBProof`: for `ℓ = 2, ℓ' = 2, q = 2, t = 2`,
`con g y` encodes the bits of `g 0`, and `red x α` queries two coordinates of `h` and XORs
them with the advice `α` (which flips any lied-on query), achieving `ρ = 1/4, ε = 1/4`. -/
theorem exists_nondegenerate_nonuniformBBProof :
    ∃ P : NonuniformBBProof 2 2 2 2, IsNonuniformBBProof (1 / 4) (1 / 4) P := by
  let y0 : BitString 2 := fun _ => false
  let y1 : BitString 2 := fun _ => true
  let con : (BitString 2 → BitString 2) → (BitString 2 → Bool) :=
    fun g y => if y 0 = false then g (fun _ => false) 0 else g (fun _ => false) 1
  let red : BitString 2 → BitString 2 → DecisionTree (BitString 2) (BitString 2) :=
    fun _ α =>
      .node y0
        (.node y1
          (.leaf (fun i => if i = 0 then α 0 ^^ false else α 1 ^^ false))
          (.leaf (fun i => if i = 0 then α 0 ^^ false else α 1 ^^ true)))
        (.node y1
          (.leaf (fun i => if i = 0 then α 0 ^^ true else α 1 ^^ false))
          (.leaf (fun i => if i = 0 then α 0 ^^ true else α 1 ^^ true)))
  let P : NonuniformBBProof 2 2 2 2 :=
    { con := con
      red := red
      depth_le := fun _ _ => by simp [red, DecisionTree.depth] }
  refine ⟨P, fun g h _ => ?_⟩
  let α : BitString 2 := fun i =>
    if i = 0 then xor (h y0) (g (fun _ => false) 0)
    else xor (h y1) (g (fun _ => false) 1)
  refine ⟨α, ?_⟩
  have heval (x : BitString 2) : (P.red x α).eval h = g (fun _ => false) := by
    funext i
    simp only [P, red, DecisionTree.eval_node, DecisionTree.eval_leaf]
    fin_cases i <;> cases hy0 : h y0 <;> cases hy1 : h y1 <;>
      cases hg0 : g (fun _ => false) 0 <;> cases hg1 : g (fun _ => false) 1 <;>
      simp [α, hy0, hy1, hg0, hg1]
  have hmem : (fun _ : Fin 2 => false) ∈
      univ.filter fun x : BitString 2 => (P.red x α).eval h = g x := by
    simp [heval]
  have hcard : (1 : ℝ) ≤ (univ.filter fun x : BitString 2 => (P.red x α).eval h = g x).card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  linarith

end Papers.lipics_itcs_2021_33
