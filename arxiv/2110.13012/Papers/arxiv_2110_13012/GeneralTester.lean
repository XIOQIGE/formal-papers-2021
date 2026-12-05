module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiruk Lahiri, Ilan Newman, Nithin Varma,
   "Parameterized Convexity Testing", arXiv:2110.13012, https://arxiv.org/abs/2110.13012.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2110_13012.SubdomainTester
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity Tester for Functions with at Most `s` Discrete Derivatives (Section 4)

This module formalizes Section 4 (Algorithm 3, Lemma 4.2, and Theorem 1.3) of Abhiruk Lahiri,
Ilan Newman, and Nithin Varma, *Parameterized Convexity Testing* (`arXiv:2110.13012`).

## Main definitions

* `isTuple5Convex`: convexity check on a queried 5-tuple of `(index, value)` pairs.
* `boundaryIdx`, `boundaryFinset`, `intervalSet`, `intervalTuple5`: the equally spaced boundary
  pairs `B` and intervals `I_k` of Algorithm 3 (`main.tex:493-501`).
* `generalBasicQueries`, `generalBasicTester`: Algorithm 3 (`alg:convexity-r-derivative-tester`,
  `main.tex:489-505`), implemented as a single nonadaptive test combining the subdomain basic test
  on `B` at parameter `ε / 32` with the uniform 5-point interval check.
* `generalConvexityTester`: nonadaptive 1-sided error `ε`-tester obtained by repeating
  `generalBasicTester` (or `subdomainBasicTester Finset.univ` in the small-`n` regime) via
  `repeatNonadaptive`.

## Main results

* `lemma_conv_general_analysis`: Lemma 4.2 (`lem:conv-general-analysis`, `main.tex:529-606`),
  proving that Algorithm 3 accepts all convex functions with probability `1` and rejects every
  `ε`-far function with `≤ s` distinct discrete derivatives with probability at least `ε / 32`.
* `thm_convexity_r_deriv_test`: Theorem 1.3 (`thm:convexity-r-deriv-test`, `main.tex:100-102`),
  establishing a nonadaptive 1-sided error `ε`-tester for convexity of functions on `Fin n` with
  at most `s` distinct discrete derivatives using `O((log s) / ε)` queries.
* `thm_convexity_one_deriv_zero_queries`: trivial `0`-query tester for `s ≤ 1`.
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### 5-Tuple Convexity and Boundary/Interval Construction for Algorithm 3 -/

/-- Convexity check on a queried 5-tuple of `(index, value)` pairs. -/
def isTuple5Convex {n : ℕ} (p : Fin 5 → Fin n) (v : Fin 5 → ℝ) : Prop :=
  ∀ i j k : Fin 5, p i < p j → p j < p k →
    (v j - v i) * ((p k).val - (p j).val : ℝ) ≤ (v k - v j) * ((p j).val - (p i).val : ℝ)

/-- `isTuple5Convex p (f ∘ p)` holds iff `f` is convex on the image of `p`. -/
theorem isTuple5Convex_comp_iff {n : ℕ} (p : Fin 5 → Fin n) (f : Fin n → ℝ) :
    isTuple5Convex p (f ∘ p) ↔ IsConvexOn (Finset.univ.image p) f := by
  rw [isConvexOn_iff_mul]
  constructor
  · intro h x hx y hy z hz hxy hyz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact h i j k hxy hyz
  · intro h i j k hij hjk
    exact h (p i) (mem_image_of_mem p (mem_univ i)) (p j) (mem_image_of_mem p (mem_univ j))
      (p k) (mem_image_of_mem p (mem_univ k)) hij hjk

/-- Left endpoint `b_k` (`0`-indexed) of the `k`-th boundary pair: `b_0 = 0`, `b_k = k * L - 1`
for `k ≥ 1` (`main.tex:540`). -/
def boundaryIdx (L k : ℕ) : ℕ :=
  if k = 0 then 0 else k * L - 1

/-- Map enumerating the `2 * (M + 1)` boundary points `{b_k, b_k + 1}` (`0 ≤ k ≤ M`). -/
def boundaryPoint (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (p : Fin (M + 1) × Bool) : Fin n :=
  ⟨boundaryIdx L p.1.val + (if p.2 then 1 else 0), by
    unfold boundaryIdx
    have hk : p.1.val ≤ M := Nat.lt_succ_iff.mp p.1.isLt
    have hmul : p.1.val * L ≤ M * L := Nat.mul_le_mul_right L hk
    have h4ML : 4 ≤ M * L := by
      calc 4 = 1 * 4 := by ring
        _ ≤ M * L := Nat.mul_le_mul hM hL
    by_cases h0 : p.1.val = 0
    · simp only [h0, ↓reduceIte]
      cases p.2 <;> simp <;> omega
    · simp only [h0, ↓reduceIte]
      have hp1 : 1 ≤ p.1.val := by omega
      have hpos : 4 ≤ p.1.val * L := by
        calc 4 = 1 * 4 := by ring
          _ ≤ p.1.val * L := Nat.mul_le_mul hp1 hL
      cases p.2 <;> simp <;> omega⟩

/-- The boundary subdomain `B = {0, 1} ∪ ⋃_{k=1}^M {k L - 1, k L}` of Algorithm 3 (`main.tex:493`).
-/
def boundaryFinset (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M) : Finset (Fin n) :=
  Finset.univ.image (boundaryPoint n L M hL hML hM)

/-- `boundaryPoint` is injective for `L ≥ 4`. -/
theorem boundaryPoint_injective (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M) :
    Function.Injective (boundaryPoint n L M hL hML hM) := by
  rintro ⟨k1, b1⟩ ⟨k2, b2⟩ heq
  have hval : boundaryIdx L k1.val + (if b1 then 1 else 0) =
      boundaryIdx L k2.val + (if b2 then 1 else 0) := congrArg Fin.val heq
  have hk_eq : k1.val = k2.val := by
    by_contra hne
    suffices ∀ (a c : ℕ) (ba bc : Bool), a < c →
        boundaryIdx L a + (if ba then 1 else 0) ≠ boundaryIdx L c + (if bc then 1 else 0) by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact this k1.val k2.val b1 b2 hlt hval
      · exact this k2.val k1.val b2 b1 hgt hval.symm
    intro a c ba bc hlt hEq
    unfold boundaryIdx at hEq
    have hc0 : c ≠ 0 := by omega
    have hcL : 4 ≤ c * L := by
      calc 4 = 1 * 4 := by ring
        _ ≤ c * L := Nat.mul_le_mul (by omega) hL
    simp only [hc0, ↓reduceIte] at hEq
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte] at hEq
      cases ba <;> cases bc <;> simp at hEq <;> omega
    · simp only [ha0, ↓reduceIte] at hEq
      have haL : 4 ≤ a * L := by
        calc 4 = 1 * 4 := by ring
          _ ≤ a * L := Nat.mul_le_mul (by omega) hL
      have hstep : a * L + 4 ≤ c * L := by
        calc a * L + 4 ≤ a * L + L := Nat.add_le_add_left hL _
          _ = (a + 1) * L := by ring
          _ ≤ c * L := Nat.mul_le_mul_right L hlt
      cases ba <;> cases bc <;> simp at hEq <;> omega
  have hk : k1 = k2 := Fin.ext hk_eq
  subst hk
  have hb : b1 = b2 := by
    cases b1 <;> cases b2 <;> simp at hval ⊢
  rw [hb]

/-- Exact cardinality `|B| = 2 * (M + 1)` of the boundary subdomain. -/
theorem boundaryFinset_card (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M) :
    (boundaryFinset n L M hL hML hM).card = 2 * (M + 1) := by
  unfold boundaryFinset
  rw [card_image_of_injective _ (boundaryPoint_injective n L M hL hML hM), card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- `boundaryFinset` is always nonempty. -/
theorem boundaryFinset_nonempty (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M) :
    (boundaryFinset n L M hL hML hM).Nonempty :=
  ⟨boundaryPoint n L M hL hML hM (⟨0, Nat.zero_lt_succ _⟩, false),
    mem_image_of_mem _ (mem_univ _)⟩

/-- The `k`-th interval `I_k = {x : Fin n | k L ≤ x < (k + 1) L}` (`0 ≤ k < M`). -/
def intervalSet (n L M : ℕ) (k : Fin M) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => k.val * L ≤ x.val ∧ x.val < (k.val + 1) * L)

/-- Every interval `I_k` has cardinality `L`. -/
theorem intervalSet_card (n L M : ℕ) (hML : M * L < n) (k : Fin M) :
    (intervalSet n L M k).card = L := by
  unfold intervalSet
  have hle : (k.val + 1) * L ≤ n := by
    have hk : k.val + 1 ≤ M := k.isLt
    have h1 := Nat.mul_le_mul_right L hk
    omega
  rw [card_filter_Ico_fin hle]
  have hmul : (k.val + 1) * L = k.val * L + L := by ring
  omega

/-- The 5-tuple `(b_k, b_k + 1, x, b_{k+1}, b_{k+1} + 1)` queried in Step 5 of Algorithm 3 for
`x : Fin n`, where `k = min (x / L) (M - 1)` (`main.tex:499-500`). -/
def intervalTuple5 (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (x : Fin n) : Fin 5 → Fin n :=
  let k : ℕ := min (x.val / L) (M - 1)
  have hk_lt : k < M := by dsimp only [k]; omega
  fun idx =>
    match idx.val with
    | 0 => boundaryPoint n L M hL hML hM (⟨k, by omega⟩, false)
    | 1 => boundaryPoint n L M hL hML hM (⟨k, by omega⟩, true)
    | 2 => x
    | 3 => boundaryPoint n L M hL hML hM (⟨k + 1, by omega⟩, false)
    | _ => boundaryPoint n L M hL hML hM (⟨k + 1, by omega⟩, true)

/-! ### Algorithm 3 (`alg:convexity-r-derivative-tester`) and Lemma 4.2 -/

/-- Query count of one execution of Algorithm 3 for given `(L, M)` parameters. -/
noncomputable def generalBasicQueries (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (ε : ℝ) : ℕ :=
  subdomainBasicQueries (boundaryFinset n L M hL hML hM) (ε / 32) + 5

/-- Query map of Algorithm 3 on uniform random seed `(a, x) ∈ B × Fin n`. -/
noncomputable def generalBasicQueryMap (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (ε : ℝ) (r : {a : Fin n // a ∈ boundaryFinset n L M hL hML hM} × Fin n) :
    Fin (generalBasicQueries n L M hL hML hM ε) → Fin n := fun idx =>
  let B := boundaryFinset n L M hL hML hM
  let qB := subdomainBasicQueries B (ε / 32)
  if h : idx.val < qB then
    subdomainBasicQueryMap B (ε / 32) r.1 ⟨idx.val, h⟩
  else
    intervalTuple5 n L M hL hML hM r.2 ⟨idx.val - qB, by
      have := idx.isLt; dsimp only [generalBasicQueries, B, qB] at *; omega⟩

/-- Output predicate of Algorithm 3 on seed `(a, x)` and query responses `ans`. -/
noncomputable def generalBasicOutput (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (ε : ℝ) (r : {a : Fin n // a ∈ boundaryFinset n L M hL hML hM} × Fin n)
    (ans : Fin (generalBasicQueries n L M hL hML hM ε) → ℝ) : Bool := by
  classical
  let B := boundaryFinset n L M hL hML hM
  let qB := subdomainBasicQueries B (ε / 32)
  exact subdomainBasicOutput B (ε / 32) r.1
      (fun i => ans ⟨i.val, Nat.lt_add_right 5 i.isLt⟩) &&
    decide (isTuple5Convex (intervalTuple5 n L M hL hML hM r.2)
      (fun j => ans ⟨qB + j.val, Nat.add_lt_add_left j.isLt qB⟩))

/-- **Algorithm 3** (`alg:convexity-r-derivative-tester`, `main.tex:489-505`): nonadaptive basic
tester combining the subdomain basic convexity test on `B` (at parameter `ε / 32`) with the
5-point interval convexity test at a uniformly random `x : Fin n`. -/
noncomputable def generalBasicTester (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (ε : ℝ) : RandAlgo n := by
  classical
  let B := boundaryFinset n L M hL hML hM
  have hB := boundaryFinset_nonempty n L M hL hML hM
  have hn : 0 < n := by omega
  have : Nonempty ({a : Fin n // a ∈ B} × Fin n) :=
    ⟨⟨⟨hB.choose, hB.choose_spec⟩, ⟨0, hn⟩⟩⟩
  exact nonadaptiveAlgo (Cslib.ProbComp.uniform ({a : Fin n // a ∈ B} × Fin n))
    (generalBasicQueryMap n L M hL hML hM ε)
    (generalBasicOutput n L M hL hML hM ε)

/-- `generalBasicTester` is nonadaptive with `generalBasicQueries` queries. -/
theorem isNonadaptive_generalBasicTester (n L M : ℕ) (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (ε : ℝ) :
    IsNonadaptive (generalBasicTester n L M hL hML hM ε)
      (generalBasicQueries n L M hL hML hM ε) := by
  classical
  unfold generalBasicTester
  exact isNonadaptive_nonadaptiveAlgo _ _ _

private theorem generalBasicOutput_iff {n L M : ℕ} (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (ε : ℝ) (f : Fin n → ℝ)
    (r : {a : Fin n // a ∈ boundaryFinset n L M hL hML hM} × Fin n) :
    generalBasicOutput n L M hL hML hM ε r
        (f ∘ generalBasicQueryMap n L M hL hML hM ε r) = true ↔
      (∀ k ≤ subdomainBasicMaxScale (boundaryFinset n L M hL hML hM) (ε / 32), ∀ up : Bool,
        IsConvexOn (testSet (boundaryFinset n L M hL hML hM) r.1.val k up) f) ∧
      IsConvexOn (Finset.univ.image (intervalTuple5 n L M hL hML hM r.2)) f := by
  classical
  let B := boundaryFinset n L M hL hML hM
  let qB := subdomainBasicQueries B (ε / 32)
  unfold generalBasicOutput
  rw [Bool.and_eq_true, decide_eq_true_eq]
  have hfn1 : (fun i : Fin qB => (f ∘ generalBasicQueryMap n L M hL hML hM ε r)
      ⟨i.val, Nat.lt_add_right 5 i.isLt⟩) =
      f ∘ subdomainBasicQueryMap B (ε / 32) r.1 := by
    funext i
    simp only [Function.comp_apply]
    unfold generalBasicQueryMap
    rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
  have hfn2 : (fun j : Fin 5 => (f ∘ generalBasicQueryMap n L M hL hML hM ε r)
      ⟨qB + j.val, Nat.add_lt_add_left j.isLt qB⟩) =
      f ∘ intervalTuple5 n L M hL hML hM r.2 := by
    funext j
    simp only [Function.comp_apply]
    unfold generalBasicQueryMap
    have hnot : ¬ (qB + j.val < qB) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    exact congrArg (fun idx => f (intervalTuple5 n L M hL hML hM r.2 idx))
      (Fin.ext (Nat.add_sub_cancel_left qB j.val))
  rw [hfn1, hfn2, subdomainBasicOutput_comp_eq_true_iff, isTuple5Convex_comp_iff]

/-- Completeness of Algorithm 3: every convex function `f : Fin n → ℝ` is accepted with
probability `1`. -/
theorem generalBasicTester_accept_convex {n L M : ℕ} (hL : 4 ≤ L) (hML : M * L < n)
    (hM : 1 ≤ M) (ε : ℝ) {f : Fin n → ℝ} (hcv : IsConvex f) :
    acceptProb (generalBasicTester n L M hL hML hM ε) f = 1 := by
  classical
  let B := boundaryFinset n L M hL hML hM
  have hB := boundaryFinset_nonempty n L M hL hML hM
  have hn : 0 < n := by omega
  have : Nonempty ({a : Fin n // a ∈ B} × Fin n) :=
    ⟨⟨⟨hB.choose, hB.choose_spec⟩, ⟨0, hn⟩⟩⟩
  unfold generalBasicTester
  rw [acceptProb_nonadaptiveAlgo_uniform]
  have hall : Finset.univ.filter (fun r : {a : Fin n // a ∈ B} × Fin n =>
      generalBasicOutput n L M hL hML hM ε r
        (f ∘ generalBasicQueryMap n L M hL hML hM ε r) = true) = Finset.univ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, generalBasicOutput_iff, iff_true]
    exact ⟨fun k _ up => (isConvex_iff.mp hcv).mono (subset_univ _),
      (isConvex_iff.mp hcv).mono (subset_univ _)⟩
  rw [hall, card_univ]
  have hpos : (0 : ℝ) < (Fintype.card ({a : Fin n // a ∈ B} × Fin n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact div_self hpos.ne'

private theorem step5_rejects_of_ne_linear {n : ℕ} {S : Finset (Fin n)} {f : Fin n → ℝ}
    {p0k p1k x p0k1 : Fin n}
    (hp0k : p0k ∈ S) (hp1k : p1k ∈ S) (hx : x ∈ S) (hp0k1 : p0k1 ∈ S)
    (hstep : p1k.val = p0k.val + 1)
    (hlo : p0k.val ≤ x.val) (hhi : x.val ≤ p0k1.val)
    (hmid : f p0k1 - f p1k = (f p1k - f p0k) * ((p0k1.val : ℝ) - (p1k.val : ℝ)))
    (hne : f x ≠ f p1k + ((x.val : ℝ) - (p1k.val : ℝ)) * (f p1k - f p0k)) :
    ¬ IsConvexOn S f := by
  have hx_ne_p0k : x.val ≠ p0k.val := by
    intro h0
    apply hne
    have hx_eq : x = p0k := Fin.ext h0
    rw [hx_eq, hstep]; push_cast; ring
  have hx_ne_p1k : x.val ≠ p1k.val := by
    intro h1
    apply hne
    have hx_eq : x = p1k := Fin.ext h1
    rw [hx_eq]; ring
  have hx_ne_p0k1 : x.val ≠ p0k1.val := by
    intro h3
    apply hne
    have hx_eq : x = p0k1 := Fin.ext h3
    rw [hx_eq]; linarith
  have hp0_lt_p1 : p0k < p1k := by change p0k.val < p1k.val; omega
  have hp1_lt_x : p1k < x := by change p1k.val < x.val; omega
  have hx_lt_p0k1 : x < p0k1 := by change x.val < p0k1.val; omega
  intro hcv
  have hmul1 := (isConvexOn_iff_mul.mp hcv) p0k hp0k p1k hp1k x hx hp0_lt_p1 hp1_lt_x
  have hmul2 := (isConvexOn_iff_mul.mp hcv) p1k hp1k x hx p0k1 hp0k1 hp1_lt_x hx_lt_p0k1
  have hd1 : (p1k.val : ℝ) - (p0k.val : ℝ) = 1 := by rw [hstep]; push_cast; ring
  rw [hd1] at hmul1
  have hge : f p1k + ((x.val : ℝ) - (p1k.val : ℝ)) * (f p1k - f p0k) ≤ f x := by linarith
  have hspan_pos : (0 : ℝ) < (p0k1.val : ℝ) - (p1k.val : ℝ) := by
    have : p1k.val < p0k1.val := by omega
    have : (p1k.val : ℝ) < (p0k1.val : ℝ) := by exact_mod_cast this
    linarith
  have hprod_le : (f x - f p1k) * ((p0k1.val : ℝ) - (p1k.val : ℝ)) ≤
      (((x.val : ℝ) - (p1k.val : ℝ)) * (f p1k - f p0k)) * ((p0k1.val : ℝ) - (p1k.val : ℝ)) := by
    have hcombine : (f x - f p1k) * ((p0k1.val : ℝ) - (p1k.val : ℝ)) ≤
        (f p0k1 - f p1k) * ((x.val : ℝ) - (p1k.val : ℝ)) := by linarith
    rw [hmid] at hcombine
    linarith
  have hle : f x ≤ f p1k + ((x.val : ℝ) - (p1k.val : ℝ)) * (f p1k - f p0k) := by
    have := le_of_mul_le_mul_right hprod_le hspan_pos
    linarith
  exact hne (le_antisymm hle hge)

/-- **Lemma 4.2** (`lem:conv-general-analysis`, `main.tex:529-606`): Under the block parameters
`4 ≤ L`, `1 ≤ M`, `M * L < n`, `n - M * L ≤ L`, `(L : ℝ) * s ≤ ε * n / 4`, and
`(B.card : ℝ) ≤ 12 * s / ε` (all satisfied by `L = ⌊ε n / (4 s)⌋` and `M = (n - 1) / L` whenever
`16 s < ε n`), Algorithm 3 rejects every `ε`-far function `f : Fin n → ℝ` having at most `s`
distinct discrete derivatives with probability at least `ε / 32`. -/
theorem lemma_conv_general_analysis {n s L M : ℕ} (hL : 4 ≤ L) (hML : M * L < n) (hM : 1 ≤ M)
    (htail : n - M * L ≤ L) {ε : ℝ} (hε0 : 0 < ε)
    (hLs : (L : ℝ) * (s : ℝ) ≤ ε * (n : ℝ) / 4)
    (hBcard : ((boundaryFinset n L M hL hML hM).card : ℝ) ≤ 12 * (s : ℝ) / ε)
    {f : Fin n → ℝ} (hfs : HasAtMostDerivs f s) (hfar : IsFarFromConvex f ε) :
    acceptProb (generalBasicTester n L M hL hML hM ε) f ≤ 1 - ε / 32 := by
  classical
  let B := boundaryFinset n L M hL hML hM
  have hB := boundaryFinset_nonempty n L M hL hML hM
  have hn : 0 < n := by omega
  have : Nonempty ({a : Fin n // a ∈ B} × Fin n) :=
    ⟨⟨⟨hB.choose, hB.choose_spec⟩, ⟨0, hn⟩⟩⟩
  unfold generalBasicTester
  rw [acceptProb_nonadaptiveAlgo_uniform]
  let R := {a : Fin n // a ∈ B} × Fin n
  let Acc := Finset.univ.filter (fun r : R =>
    generalBasicOutput n L M hL hML hM ε r
      (f ∘ generalBasicQueryMap n L M hL hML hM ε r) = true)
  have hcardR : Fintype.card R = B.card * n := by
    dsimp only [R]; rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hcardR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Case 1: `f|_B` is `(ε / 32)`-far from convex.
  by_cases hfarB : IsFarFromConvexOn B f (ε / 32)
  · obtain ⟨C, hCsub, hCcard, hCviol⟩ := exists_violating_roots hB (by positivity) hfarB
    have hAcc_sub : Acc ⊆
        (Finset.univ.filter (fun a : {a : Fin n // a ∈ B} => a.val ∉ C)) ×ˢ Finset.univ := by
      intro r hr
      have hout := (generalBasicOutput_iff hL hML hM ε f r).mp (mem_filter.mp hr).2
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_univ _, fun haC => ?_⟩, mem_univ _⟩
      obtain ⟨k, hk, up, hviol⟩ := hCviol r.1.val haC
      exact hviol (hout.1 k hk up)
    have hgoodA_card : (Finset.univ.filter (fun a : {a : Fin n // a ∈ B} => a.val ∉ C)).card =
        B.card - C.card := by
      have himg : (Finset.univ.filter (fun a : {a : Fin n // a ∈ B} => a.val ∉ C)).image
          Subtype.val = B \ C := by
        ext x
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff, Subtype.exists]
        exact ⟨fun ⟨a, haB, haC, heq⟩ => heq ▸ ⟨haB, haC⟩, fun ⟨hxB, hxC⟩ => ⟨x, hxB, hxC, rfl⟩⟩
      rw [← card_image_of_injective _ Subtype.val_injective, himg, card_sdiff_of_subset hCsub]
    have hAcc_le : Acc.card ≤ (B.card - C.card) * n := by
      calc Acc.card ≤ ((Finset.univ.filter (fun a : {a : Fin n // a ∈ B} => a.val ∉ C)) ×ˢ
              (Finset.univ : Finset (Fin n))).card := card_le_card hAcc_sub
        _ = (B.card - C.card) * n := by rw [card_product, hgoodA_card, card_univ, Fintype.card_fin]
    have hC_le_B : C.card ≤ B.card := card_le_card hCsub
    have hAcc_r : (Acc.card : ℝ) ≤ ((B.card : ℝ) - (C.card : ℝ)) * (n : ℝ) := by
      have h1 : (Acc.card : ℝ) ≤ (((B.card - C.card) * n : ℕ) : ℝ) := by exact_mod_cast hAcc_le
      rw [Nat.cast_mul, Nat.cast_sub hC_le_B] at h1
      exact h1
    have hcardR_r : (Fintype.card R : ℝ) = (B.card : ℝ) * (n : ℝ) := by
      have : (Fintype.card R : ℝ) = ((B.card * n : ℕ) : ℝ) := by exact_mod_cast hcardR
      rwa [Nat.cast_mul] at this
    rw [div_le_iff₀ hcardR_pos, hcardR_r]
    nlinarith only [hAcc_r, hCcard, hn_pos]
  · -- Case 2: `f|_B` is `(ε / 32)`-close to convex.
    rw [isFarFromConvexOn_iff] at hfarB
    push Not at hfarB
    obtain ⟨h, hh_cv, hbad_lt⟩ := hfarB
    let Bad : Finset (Fin n) := B.filter (fun x => f x ≠ h x)
    -- Shorthand boundary points `p0 k = b_k` and `p1 k = b_k + 1` for `k : Fin (M + 1)`.
    let p0 : Fin (M + 1) → Fin n := fun k => boundaryPoint n L M hL hML hM (k, false)
    let p1 : Fin (M + 1) → Fin n := fun k => boundaryPoint n L M hL hML hM (k, true)
    have hp0_mem : ∀ k, p0 k ∈ B := fun k => mem_image_of_mem _ (mem_univ _)
    have hp1_mem : ∀ k, p1 k ∈ B := fun k => mem_image_of_mem _ (mem_univ _)
    have hp_ord : ∀ k : Fin M,
        p0 ⟨k.val, by omega⟩ < p1 ⟨k.val, by omega⟩ ∧
        p1 ⟨k.val, by omega⟩ < p0 ⟨k.val + 1, by omega⟩ ∧
        p0 ⟨k.val + 1, by omega⟩ < p1 ⟨k.val + 1, by omega⟩ := by
      intro k
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [Fin.lt_def, p0, p1, boundaryPoint, boundaryIdx, Bool.false_eq_true, ↓reduceIte]
      · omega
      · have hk1 : k.val + 1 ≠ 0 := by omega
        simp only [hk1, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte]; omega
        · simp only [hk0, ↓reduceIte]
          have h1 : 4 ≤ k.val * L := by
            calc 4 = 1 * 4 := by ring
              _ ≤ k.val * L := Nat.mul_le_mul (by omega) hL
          have h2 : k.val * L + 4 ≤ (k.val + 1) * L := by
            calc k.val * L + 4 ≤ k.val * L + L := Nat.add_le_add_left hL _
              _ = (k.val + 1) * L := by ring
          omega
      · omega
    have hp_step : ∀ k : Fin (M + 1), (p1 k).val = (p0 k).val + 1 := by
      intro k; dsimp only [p0, p1, boundaryPoint]; simp
    have hp_mono : ∀ {a b : Fin (M + 1)}, a < b → p1 a < p0 b := by
      intro a b hab
      change (p1 a).val < (p0 b).val
      dsimp only [p0, p1, boundaryPoint, boundaryIdx]
      have hab' : a.val < b.val := hab
      have hb0 : b.val ≠ 0 := by omega
      simp only [hb0, ↓reduceIte]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte]
        have hbL : 4 ≤ b.val * L := by
          calc 4 = 1 * 4 := by ring
            _ ≤ b.val * L := Nat.mul_le_mul (by omega) hL
        omega
      · simp only [ha0, ↓reduceIte]
        have haL : 4 ≤ a.val * L := by
          calc 4 = 1 * 4 := by ring
            _ ≤ a.val * L := Nat.mul_le_mul (by omega) hL
        have hstep : a.val * L + 4 ≤ b.val * L := by
          calc a.val * L + 4 ≤ a.val * L + L := Nat.add_le_add_left hL _
            _ = (a.val + 1) * L := by ring
            _ ≤ b.val * L := Nat.mul_le_mul_right L hab'
        omega
    -- Define good intervals, bad intervals, and good nearly-linear intervals.
    let isGood : Fin M → Prop := fun k =>
      p0 ⟨k.val, by omega⟩ ∉ Bad ∧ p1 ⟨k.val, by omega⟩ ∉ Bad ∧
      p0 ⟨k.val + 1, by omega⟩ ∉ Bad ∧ p1 ⟨k.val + 1, by omega⟩ ∉ Bad
    let leftSlope : Fin M → ℝ := fun k =>
      f (p1 ⟨k.val, by omega⟩) - f (p0 ⟨k.val, by omega⟩)
    let rightSlope : Fin M → ℝ := fun k =>
      f (p1 ⟨k.val + 1, by omega⟩) - f (p0 ⟨k.val + 1, by omega⟩)
    let BadInt : Finset (Fin M) := Finset.univ.filter (fun k => ¬ isGood k)
    let GoodStrict : Finset (Fin M) := Finset.univ.filter (fun k => isGood k ∧
      leftSlope k ≠ rightSlope k)
    let GoodNL : Finset (Fin M) := Finset.univ.filter (fun k => isGood k ∧
      leftSlope k = rightSlope k)
    -- For every good interval `k`, `f` agrees with `h` on its 4 boundary points.
    have hgood_eq : ∀ {k : Fin M}, isGood k →
        f (p0 ⟨k.val, by omega⟩) = h (p0 ⟨k.val, by omega⟩) ∧
        f (p1 ⟨k.val, by omega⟩) = h (p1 ⟨k.val, by omega⟩) ∧
        f (p0 ⟨k.val + 1, by omega⟩) = h (p0 ⟨k.val + 1, by omega⟩) ∧
        f (p1 ⟨k.val + 1, by omega⟩) = h (p1 ⟨k.val + 1, by omega⟩) := by
      intro k hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_contra hne; exact hk.1 (mem_filter.mpr ⟨hp0_mem _, hne⟩)
      · by_contra hne; exact hk.2.1 (mem_filter.mpr ⟨hp1_mem _, hne⟩)
      · by_contra hne; exact hk.2.2.1 (mem_filter.mpr ⟨hp0_mem _, hne⟩)
      · by_contra hne; exact hk.2.2.2 (mem_filter.mpr ⟨hp1_mem _, hne⟩)
    -- Bound 1: `BadInt.card ≤ 2 * Bad.card`, hence `(BadInt.card : ℝ) < 3 * s / 4`.
    have hBadInt_le : BadInt.card ≤ 2 * Bad.card := by
      let fiber : Fin n → Finset (Fin M) := fun x =>
        Finset.univ.filter (fun k : Fin M =>
          x = p0 ⟨k.val, by omega⟩ ∨ x = p1 ⟨k.val, by omega⟩ ∨
          x = p0 ⟨k.val + 1, by omega⟩ ∨ x = p1 ⟨k.val + 1, by omega⟩)
      have hsub : BadInt ⊆ Bad.biUnion fiber := by
        intro k hk
        have hng := (mem_filter.mp hk).2
        dsimp only [isGood] at hng
        rw [mem_biUnion]
        by_cases h1 : p0 ⟨k.val, by omega⟩ ∈ Bad
        · exact ⟨_, h1, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
        · by_cases h2 : p1 ⟨k.val, by omega⟩ ∈ Bad
          · exact ⟨_, h2, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl rfl)⟩⟩
          · by_cases h3 : p0 ⟨k.val + 1, by omega⟩ ∈ Bad
            · exact ⟨_, h3, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr (Or.inl rfl))⟩⟩
            · have h4 : p1 ⟨k.val + 1, by omega⟩ ∈ Bad := by
                by_contra h4; exact hng ⟨h1, h2, h3, h4⟩
              exact ⟨_, h4, mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr (Or.inr rfl))⟩⟩
      have hfiber : ∀ x ∈ Bad, (fiber x).card ≤ 2 := by
        intro x hx
        have hxB : x ∈ B := (mem_filter.mp hx).1
        obtain ⟨⟨j, b⟩, _, rfl⟩ := mem_image.mp hxB
        have hinj := boundaryPoint_injective n L M hL hML hM
        have hsub2 : fiber (boundaryPoint n L M hL hML hM (j, b)) ⊆
            (Finset.univ.filter (fun k : Fin M => k.val = j.val)) ∪
            (Finset.univ.filter (fun k : Fin M => k.val + 1 = j.val)) := by
          intro k hk
          rw [mem_union, mem_filter, mem_filter]
          rcases (mem_filter.mp hk).2 with h1 | h2 | h3 | h4
          · left; exact ⟨mem_univ _, (congrArg (fun p : Fin (M + 1) × Bool => p.1.val)
              (hinj h1)).symm⟩
          · left; exact ⟨mem_univ _, (congrArg (fun p : Fin (M + 1) × Bool => p.1.val)
              (hinj h2)).symm⟩
          · right; exact ⟨mem_univ _, (congrArg (fun p : Fin (M + 1) × Bool => p.1.val)
              (hinj h3)).symm⟩
          · right; exact ⟨mem_univ _, (congrArg (fun p : Fin (M + 1) × Bool => p.1.val)
              (hinj h4)).symm⟩
        have hc1 : (Finset.univ.filter (fun k : Fin M => k.val = j.val)).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb =>
            Fin.ext (by rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2])
        have hc2 : (Finset.univ.filter (fun k : Fin M => k.val + 1 = j.val)).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb => by
            have h1 := (mem_filter.mp ha).2; have h2 := (mem_filter.mp hb).2
            exact Fin.ext (by omega)
        exact (card_le_card hsub2).trans ((card_union_le _ _).trans (by omega))
      calc BadInt.card ≤ (Bad.biUnion fiber).card := card_le_card hsub
        _ ≤ ∑ x ∈ Bad, (fiber x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ Bad, 2 := sum_le_sum hfiber
        _ = 2 * Bad.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hBadInt_r : (BadInt.card : ℝ) < (3 : ℝ) * (s : ℝ) / 4 := by
      have h1 : (BadInt.card : ℝ) ≤ 2 * (Bad.card : ℝ) := by exact_mod_cast hBadInt_le
      have h2 : ε / 32 * (B.card : ℝ) ≤ 3 * (s : ℝ) / 8 := by
        have := mul_le_mul_of_nonneg_left hBcard (by positivity : (0 : ℝ) ≤ ε / 32)
        have hsimp : ε / 32 * (12 * (s : ℝ) / ε) = 3 * (s : ℝ) / 8 := by field_simp [hε0.ne']; ring
        linarith
      linarith
    -- Convexity inequalities on good intervals.
    have hslope_le : ∀ {k : Fin M}, isGood k → leftSlope k ≤ rightSlope k := by
      intro k hk
      obtain ⟨e1, e2, e3, e4⟩ := hgood_eq hk
      obtain ⟨o1, o2, o3⟩ := hp_ord k
      have h1 := (isConvexOn_iff_mul.mp hh_cv) _ (hp0_mem _) _ (hp1_mem _) _ (hp0_mem _) o1 o2
      have h2 := (isConvexOn_iff_mul.mp hh_cv) _ (hp1_mem _) _ (hp0_mem _) _ (hp1_mem _) o2 o3
      have hd1 : ((p1 ⟨k.val, by omega⟩).val : ℝ) - (p0 ⟨k.val, by omega⟩).val = 1 := by
        rw [hp_step]; push_cast; ring
      have hd2 : ((p1 ⟨k.val + 1, by omega⟩).val : ℝ) - (p0 ⟨k.val + 1, by omega⟩).val = 1 := by
        rw [hp_step]; push_cast; ring
      have hmid_pos : (0 : ℝ) <
          ((p0 ⟨k.val + 1, by omega⟩).val : ℝ) - (p1 ⟨k.val, by omega⟩).val := by
        have : (p1 ⟨k.val, by omega⟩).val < (p0 ⟨k.val + 1, by omega⟩).val := o2
        have : ((p1 ⟨k.val, by omega⟩).val : ℝ) < (p0 ⟨k.val + 1, by omega⟩).val := by
          exact_mod_cast this
        linarith
      dsimp only [leftSlope, rightSlope]
      rw [e1, e2, e3, e4]
      rw [hd1] at h1; rw [hd2] at h2
      nlinarith
    have hslope_order : ∀ {k1 k2 : Fin M}, isGood k1 → isGood k2 → k1 < k2 →
        rightSlope k1 ≤ leftSlope k2 := by
      intro k1 k2 hg1 hg2 hlt
      obtain ⟨_, _, e13, e14⟩ := hgood_eq hg1
      obtain ⟨e21, e22, _, _⟩ := hgood_eq hg2
      dsimp only [rightSlope, leftSlope]
      rw [e13, e14, e21, e22]
      by_cases hadj : k1.val + 1 = k2.val
      · have hfin : (⟨k1.val + 1, by omega⟩ : Fin (M + 1)) = ⟨k2.val, by omega⟩ := Fin.ext hadj
        rw [hfin]
      · have hlt' : (⟨k1.val + 1, by omega⟩ : Fin (M + 1)) < ⟨k2.val, by omega⟩ := by
          change k1.val + 1 < k2.val; have : k1.val < k2.val := hlt; omega
        have o1 : p0 ⟨k1.val + 1, by omega⟩ < p1 ⟨k1.val + 1, by omega⟩ := (hp_ord k1).2.2
        have o2 : p1 ⟨k1.val + 1, by omega⟩ < p0 ⟨k2.val, by omega⟩ := hp_mono hlt'
        have o3 : p0 ⟨k2.val, by omega⟩ < p1 ⟨k2.val, by omega⟩ := (hp_ord k2).1
        have h1 := (isConvexOn_iff_mul.mp hh_cv) _ (hp0_mem _) _ (hp1_mem _) _ (hp0_mem _) o1 o2
        have h2 := (isConvexOn_iff_mul.mp hh_cv) _ (hp1_mem _) _ (hp0_mem _) _ (hp1_mem _) o2 o3
        have hd1 : ((p1 ⟨k1.val + 1, by omega⟩).val : ℝ) - (p0 ⟨k1.val + 1, by omega⟩).val = 1 := by
          rw [hp_step]; push_cast; ring
        have hd2 : ((p1 ⟨k2.val, by omega⟩).val : ℝ) - (p0 ⟨k2.val, by omega⟩).val = 1 := by
          rw [hp_step]; push_cast; ring
        have hmid_pos : (0 : ℝ) <
            ((p0 ⟨k2.val, by omega⟩).val : ℝ) - (p1 ⟨k1.val + 1, by omega⟩).val := by
          have : (p1 ⟨k1.val + 1, by omega⟩).val < (p0 ⟨k2.val, by omega⟩).val := o2
          have : ((p1 ⟨k1.val + 1, by omega⟩).val : ℝ) < (p0 ⟨k2.val, by omega⟩).val := by
            exact_mod_cast this
          linarith
        rw [hd1] at h1; rw [hd2] at h2
        nlinarith
    -- Bound 2: `GoodStrict.card ≤ s - 1` (in fact `GoodStrict.card + 1 ≤ s` if nonempty).
    have hGoodStrict_le : GoodStrict.card ≤ s := by
      by_cases hne : GoodStrict.Nonempty
      · let kmax := GoodStrict.max' hne
        have hkmax_mem : kmax ∈ GoodStrict := Finset.max'_mem GoodStrict hne
        have hleft_mem : ∀ k : Fin M, leftSlope k ∈ Finset.univ.image (discreteDeriv f) := by
          intro k
          have hlt_n1 : (p0 ⟨k.val, by omega⟩).val < n - 1 := by
            have := hp_step ⟨k.val, by omega⟩
            have := (p1 ⟨k.val, by omega⟩).isLt
            omega
          refine mem_image.mpr ⟨⟨(p0 ⟨k.val, by omega⟩).val, hlt_n1⟩, mem_univ _, ?_⟩
          rw [discreteDeriv_apply]
          dsimp only [leftSlope]
          have h1 : (⟨(p0 ⟨k.val, by omega⟩).val + 1, by omega⟩ : Fin n) =
              p1 ⟨k.val, by omega⟩ := Fin.ext (hp_step _).symm
          rw [h1]
        have hright_mem : rightSlope kmax ∈ Finset.univ.image (discreteDeriv f) := by
          have hlt_n1 : (p0 ⟨kmax.val + 1, by omega⟩).val < n - 1 := by
            have := hp_step ⟨kmax.val + 1, by omega⟩
            have := (p1 ⟨kmax.val + 1, by omega⟩).isLt
            omega
          refine mem_image.mpr ⟨⟨(p0 ⟨kmax.val + 1, by omega⟩).val, hlt_n1⟩, mem_univ _, ?_⟩
          rw [discreteDeriv_apply]
          dsimp only [rightSlope]
          have h1 : (⟨(p0 ⟨kmax.val + 1, by omega⟩).val + 1, by omega⟩ : Fin n) =
              p1 ⟨kmax.val + 1, by omega⟩ := Fin.ext (hp_step _).symm
          rw [h1]
        have hinj : Set.InjOn leftSlope (GoodStrict : Set (Fin M)) := by
          have hstrict : ∀ {a b : Fin M}, a ∈ GoodStrict → b ∈ GoodStrict → a < b →
              leftSlope a < leftSlope b := by
            intro a b ha hb hlt
            have ha' := (mem_filter.mp ha).2
            have hb' := (mem_filter.mp hb).2
            have h1 : leftSlope a < rightSlope a :=
              lt_of_le_of_ne (hslope_le ha'.1) ha'.2
            have h2 : rightSlope a ≤ leftSlope b := hslope_order ha'.1 hb'.1 hlt
            linarith
          intro a ha b hb hab
          by_contra hne_ab
          rcases lt_or_gt_of_ne hne_ab with hlt | hgt
          · exact ne_of_lt (hstrict ha hb hlt) hab
          · exact ne_of_gt (hstrict hb ha hgt) hab
        have hnot_in : rightSlope kmax ∉ GoodStrict.image leftSlope := by
          intro hmem
          obtain ⟨k, hk, heq⟩ := mem_image.mp hmem
          have hk' := (mem_filter.mp hk).2
          have hkm' := (mem_filter.mp hkmax_mem).2
          have hle_max : k ≤ kmax := Finset.le_max' GoodStrict k hk
          rcases eq_or_lt_of_le hle_max with rfl | hlt
          · exact hk'.2 heq
          · have h1 := hslope_le hk'.1
            have h2 := hslope_order hk'.1 hkm'.1 hlt
            have h3 := lt_of_le_of_ne (hslope_le hkm'.1) hkm'.2
            linarith
        have hsub : insert (rightSlope kmax) (GoodStrict.image leftSlope) ⊆
            Finset.univ.image (discreteDeriv f) := by
          intro v hv
          rcases mem_insert.mp hv with rfl | hv'
          · exact hright_mem
          · obtain ⟨k, _, rfl⟩ := mem_image.mp hv'; exact hleft_mem k
        have hcard_le : GoodStrict.card + 1 ≤ numDiscreteDerivs f := by
          rw [numDiscreteDerivs_eq_card_image]
          calc GoodStrict.card + 1 = (GoodStrict.image leftSlope).card + 1 := by
                rw [card_image_of_injOn hinj]
            _ = (insert (rightSlope kmax) (GoodStrict.image leftSlope)).card :=
                (card_insert_of_notMem hnot_in).symm
            _ ≤ (Finset.univ.image (discreteDeriv f)).card := card_le_card hsub
        have hs_le : numDiscreteDerivs f ≤ s := hasAtMostDerivs_iff.mp hfs
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le s
    -- For every good nearly-linear interval `k ∈ GoodNL`, define its affine function `g_k`.
    have hnl_mid : ∀ {k : Fin M}, k ∈ GoodNL →
        f (p0 ⟨k.val + 1, by omega⟩) - f (p1 ⟨k.val, by omega⟩) =
          leftSlope k * (((p0 ⟨k.val + 1, by omega⟩).val : ℝ) -
            (p1 ⟨k.val, by omega⟩).val) := by
      intro k hk
      obtain ⟨hg, heq⟩ := (mem_filter.mp hk).2
      obtain ⟨e1, e2, e3, e4⟩ := hgood_eq hg
      obtain ⟨o1, o2, o3⟩ := hp_ord k
      have h1 := (isConvexOn_iff_mul.mp hh_cv) _ (hp0_mem _) _ (hp1_mem _) _ (hp0_mem _) o1 o2
      have h2 := (isConvexOn_iff_mul.mp hh_cv) _ (hp1_mem _) _ (hp0_mem _) _ (hp1_mem _) o2 o3
      have hd1 : ((p1 ⟨k.val, by omega⟩).val : ℝ) - (p0 ⟨k.val, by omega⟩).val = 1 := by
        rw [hp_step]; push_cast; ring
      have hd2 : ((p1 ⟨k.val + 1, by omega⟩).val : ℝ) - (p0 ⟨k.val + 1, by omega⟩).val = 1 := by
        rw [hp_step]; push_cast; ring
      rw [hd1] at h1; rw [hd2] at h2
      dsimp only [leftSlope, rightSlope] at heq ⊢
      rw [e1, e2, e3, e4] at heq
      rw [e1, e2, e3]
      have h1' : (h (p1 ⟨k.val, by omega⟩) - h (p0 ⟨k.val, by omega⟩)) *
          (((p0 ⟨k.val + 1, by omega⟩).val : ℝ) - (p1 ⟨k.val, by omega⟩).val) ≤
          h (p0 ⟨k.val + 1, by omega⟩) - h (p1 ⟨k.val, by omega⟩) := by linarith only [h1]
      have h2' : h (p0 ⟨k.val + 1, by omega⟩) - h (p1 ⟨k.val, by omega⟩) ≤
          (h (p1 ⟨k.val + 1, by omega⟩) - h (p0 ⟨k.val + 1, by omega⟩)) *
            (((p0 ⟨k.val + 1, by omega⟩).val : ℝ) - (p1 ⟨k.val, by omega⟩).val) := by
        linarith only [h2]
      rw [← heq] at h2'
      exact le_antisymm h2' h1'
    -- Define `U = ⋃_{k ∈ GoodNL} I_k` and the repaired function `gU` on `U`.
    let U : Finset (Fin n) := GoodNL.biUnion (intervalSet n L M)
    let gU_at_k : Fin M → Fin n → ℝ := fun k x =>
      f (p1 ⟨k.val, by omega⟩) + ((x.val : ℝ) - (p1 ⟨k.val, by omega⟩).val) * leftSlope k
    let gU : Fin n → ℝ := fun x =>
      if hx : x.val < M * L then
        gU_at_k ⟨x.val / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)⟩ x
      else 0
    -- Helper: any `x ∈ intervalSet n L M k` has `x.val < M * L` and `x.val / L = k.val`.
    have hmem_I : ∀ {k : Fin M} {x : Fin n}, x ∈ intervalSet n L M k →
        x.val < M * L ∧ x.val / L = k.val := by
      intro k x hx
      obtain ⟨hlo, hhi⟩ := (mem_filter.mp hx).2
      have hkM : k.val + 1 ≤ M := k.isLt
      have hmul : (k.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L hkM
      refine ⟨by omega, ?_⟩
      have hdiv_ge : k.val ≤ x.val / L := (Nat.le_div_iff_mul_le (by omega)).mpr hlo
      have hdiv_lt : x.val / L < k.val + 1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hhi)
      omega
    have hgU_at : ∀ {k : Fin M} {x : Fin n}, x ∈ intervalSet n L M k →
        gU x = f (p1 ⟨k.val, by omega⟩) +
          ((x.val : ℝ) - (p1 ⟨k.val, by omega⟩).val) * leftSlope k := by
      intro k x hx
      obtain ⟨hlt, hdiv⟩ := hmem_I hx
      dsimp only [gU]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hfin : (⟨x.val / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ : Fin M) = k :=
        Fin.ext hdiv
      rw [hfin]
    -- Show `gU` is convex on `U` by proving every pair `x < y` in `U` (`x ∈ I_{k1}`, `y ∈ I_{k2}`)
    -- satisfies `leftSlope k1 * (y - x) ≤ gU y - gU x ≤ leftSlope k2 * (y - x)`.
    have hgU_slope_bounds : ∀ {k1 k2 : Fin M} {x y : Fin n},
        k1 ∈ GoodNL → k2 ∈ GoodNL → x ∈ intervalSet n L M k1 → y ∈ intervalSet n L M k2 →
        x < y →
        leftSlope k1 * ((y.val : ℝ) - x.val) ≤ gU y - gU x ∧
        gU y - gU x ≤ leftSlope k2 * ((y.val : ℝ) - x.val) := by
      intro k1 k2 x y hk1 hk2 hx hy hxy
      rw [hgU_at hx, hgU_at hy]
      have hxI := (mem_filter.mp hx).2
      have hyI := (mem_filter.mp hy).2
      have hk1_le_k2 : k1 ≤ k2 := by
        change k1.val ≤ k2.val
        by_contra hgt
        push Not at hgt
        have hstep : (k2.val + 1) * L ≤ k1.val * L := Nat.mul_le_mul_right L hgt
        have hxy' : x.val < y.val := hxy
        omega
      rcases eq_or_lt_of_le hk1_le_k2 with rfl | hk1_lt
      · constructor <;> linarith
      · -- `k1 < k2`: split `gU y - gU x` across `p0 (k1 + 1)` and `p1 k2`.
        have hmid1 := hnl_mid hk1
        obtain ⟨hg1, hlr1⟩ := (mem_filter.mp hk1).2
        obtain ⟨hg2, hlr2⟩ := (mem_filter.mp hk2).2
        obtain ⟨e11, e12, e13, e14⟩ := hgood_eq hg1
        obtain ⟨e21, e22, e23, e24⟩ := hgood_eq hg2
        have hsl_le : leftSlope k1 ≤ leftSlope k2 := by
          rw [hlr1]; exact hslope_order hg1 hg2 hk1_lt
        have hx_le_b : (x.val : ℝ) ≤ (p0 ⟨k1.val + 1, by omega⟩).val := by
          have : x.val ≤ (p0 ⟨k1.val + 1, by omega⟩).val := by
            dsimp only [p0, boundaryPoint, boundaryIdx]
            have : k1.val + 1 ≠ 0 := by omega
            simp only [this, ↓reduceIte]
            omega
          exact_mod_cast this
        have hb_le_y : ((p1 ⟨k2.val, by omega⟩).val : ℝ) ≤ (y.val : ℝ) := by
          have : (p1 ⟨k2.val, by omega⟩).val ≤ y.val := by
            dsimp only [p1, boundaryPoint, boundaryIdx]
            have hk2_pos : k2.val ≠ 0 := by have : k1.val < k2.val := hk1_lt; omega
            simp only [hk2_pos, ↓reduceIte]
            have : 1 ≤ k2.val * L := by
              calc 1 = 1 * 1 := by ring
                _ ≤ k2.val * L := Nat.mul_le_mul (by omega) (by omega)
            omega
          exact_mod_cast this
        -- Middle segment `h (p1 k2) - h (p0 (k1 + 1))` has slope in
        -- `[rightSlope k1, leftSlope k2]`.
        have hmid_seg :
            rightSlope k1 * (((p1 ⟨k2.val, by omega⟩).val : ℝ) -
                (p0 ⟨k1.val + 1, by omega⟩).val) ≤
              f (p1 ⟨k2.val, by omega⟩) - f (p0 ⟨k1.val + 1, by omega⟩) ∧
            f (p1 ⟨k2.val, by omega⟩) - f (p0 ⟨k1.val + 1, by omega⟩) ≤
              leftSlope k2 * (((p1 ⟨k2.val, by omega⟩).val : ℝ) -
                (p0 ⟨k1.val + 1, by omega⟩).val) := by
          dsimp only [rightSlope, leftSlope]
          rw [e13, e14, e21, e22]
          by_cases hadj : k1.val + 1 = k2.val
          · have hfin : (⟨k1.val + 1, by omega⟩ : Fin (M + 1)) = ⟨k2.val, by omega⟩ :=
              Fin.ext hadj
            rw [hfin]
            have hd : ((p1 ⟨k2.val, by omega⟩).val : ℝ) - (p0 ⟨k2.val, by omega⟩).val = 1 := by
              rw [hp_step]; push_cast; ring
            rw [hd]; constructor <;> linarith
          · have hlt' : (⟨k1.val + 1, by omega⟩ : Fin (M + 1)) < ⟨k2.val, by omega⟩ := by
              change k1.val + 1 < k2.val; have : k1.val < k2.val := hk1_lt; omega
            have o1 : p0 ⟨k1.val + 1, by omega⟩ < p1 ⟨k1.val + 1, by omega⟩ := (hp_ord k1).2.2
            have o2 : p1 ⟨k1.val + 1, by omega⟩ < p0 ⟨k2.val, by omega⟩ := hp_mono hlt'
            have o3 : p0 ⟨k2.val, by omega⟩ < p1 ⟨k2.val, by omega⟩ := (hp_ord k2).1
            have hA := (isConvexOn_iff_mul.mp hh_cv) _ (hp0_mem _) _ (hp1_mem _) _ (hp1_mem _)
              o1 (lt_trans o2 o3)
            have hB := (isConvexOn_iff_mul.mp hh_cv) _ (hp0_mem _) _ (hp0_mem _) _ (hp1_mem _)
              (lt_trans o1 o2) o3
            have hd1 : ((p1 ⟨k1.val + 1, by omega⟩).val : ℝ) -
                (p0 ⟨k1.val + 1, by omega⟩).val = 1 := by rw [hp_step]; push_cast; ring
            have hd2 : ((p1 ⟨k2.val, by omega⟩).val : ℝ) - (p0 ⟨k2.val, by omega⟩).val = 1 := by
              rw [hp_step]; push_cast; ring
            rw [hd1] at hA; rw [hd2] at hB
            have hsplit1 : (((p1 ⟨k2.val, by omega⟩).val : ℝ) -
                (p0 ⟨k1.val + 1, by omega⟩).val) =
                (((p1 ⟨k2.val, by omega⟩).val : ℝ) - (p1 ⟨k1.val + 1, by omega⟩).val) + 1 := by
              linarith only [hd1]
            have hsplit2 : (((p1 ⟨k2.val, by omega⟩).val : ℝ) -
                (p0 ⟨k1.val + 1, by omega⟩).val) =
                (((p0 ⟨k2.val, by omega⟩).val : ℝ) - (p0 ⟨k1.val + 1, by omega⟩).val) + 1 := by
              linarith only [hd2]
            constructor
            · rw [hsplit1]; linarith only [hA]
            · rw [hsplit2]; linarith only [hB]
        rw [← hlr1] at hmid_seg
        have hstepR : leftSlope k1 * ((y.val : ℝ) - (p1 ⟨k2.val, by omega⟩).val) ≤
            leftSlope k2 * ((y.val : ℝ) - (p1 ⟨k2.val, by omega⟩).val) :=
          mul_le_mul_of_nonneg_right hsl_le (sub_nonneg.mpr hb_le_y)
        have hstepL : leftSlope k1 * (((p0 ⟨k1.val + 1, by omega⟩).val : ℝ) - (x.val : ℝ)) ≤
            leftSlope k2 * (((p0 ⟨k1.val + 1, by omega⟩).val : ℝ) - (x.val : ℝ)) :=
          mul_le_mul_of_nonneg_right hsl_le (sub_nonneg.mpr hx_le_b)
        constructor
        · linarith only [hmid1, hmid_seg.1, hstepR]
        · linarith only [hmid1, hmid_seg.2, hstepL]
    have hgU_cv : IsConvexOn U gU := by
      rw [isConvexOn_iff_mul]
      intro x hx y hy z hz hxy hyz
      obtain ⟨k1, hk1, hx1⟩ := mem_biUnion.mp hx
      obtain ⟨k2, hk2, hy2⟩ := mem_biUnion.mp hy
      obtain ⟨k3, hk3, hz3⟩ := mem_biUnion.mp hz
      have h1 := (hgU_slope_bounds hk1 hk2 hx1 hy2 hxy).2
      have h2 := (hgU_slope_bounds hk2 hk3 hy2 hz3 hyz).1
      have hpos1 : (0 : ℝ) ≤ (y.val : ℝ) - x.val := by
        have : x.val ≤ y.val := le_of_lt hxy
        have : (x.val : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast this
        linarith
      have hpos2 : (0 : ℝ) ≤ (z.val : ℝ) - y.val := by
        have : y.val ≤ z.val := le_of_lt hyz
        have : (y.val : ℝ) ≤ (z.val : ℝ) := by exact_mod_cast this
        linarith
      nlinarith only [h1, h2, hpos1, hpos2]
    -- Extend `gU` from `U` to a global convex function `gExt : Fin n → ℝ`.
    obtain ⟨gExt, hgExt_cv, hgExt_eq⟩ := exists_convex_extension_of_isConvexOn hgU_cv
    -- Lower bound the number of points `x ∈ U` where `f x ≠ gU x`.
    let DiffU : Finset (Fin n) := U.filter (fun x => f x ≠ gU x)
    have hDiff_far : ε * (n : ℝ) ≤ ((Finset.univ \ U).card : ℝ) + (DiffU.card : ℝ) := by
      have hdist := isFarFromConvex_iff_hammingDist.mp hfar gExt hgExt_cv
      rw [hammingDist] at hdist
      have hsub : Finset.univ.filter (fun x : Fin n => f x ≠ gExt x) ⊆
          (Finset.univ \ U) ∪ DiffU := by
        intro x hx
        rw [mem_union, mem_sdiff]
        by_cases hxU : x ∈ U
        · right
          refine mem_filter.mpr ⟨hxU, ?_⟩
          rw [← hgExt_eq x hxU]
          exact (mem_filter.mp hx).2
        · left; exact ⟨mem_univ x, hxU⟩
      have hcard_le : (Finset.univ.filter (fun x : Fin n => f x ≠ gExt x)).card ≤
          (Finset.univ \ U).card + DiffU.card :=
        (card_le_card hsub).trans (card_union_le _ _)
      have hcast : ((Finset.univ.filter (fun x : Fin n => f x ≠ gExt x)).card : ℝ) ≤
          ((Finset.univ \ U).card : ℝ) + (DiffU.card : ℝ) := by exact_mod_cast hcard_le
      linarith
    -- Upper bound `(Finset.univ \ U).card ≤ (BadInt.card + GoodStrict.card + 1) * L`.
    have hCompl_le : (Finset.univ \ U).card ≤ (BadInt.card + GoodStrict.card) * L + L := by
      let Tail : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => M * L ≤ x.val)
      have hsub : Finset.univ \ U ⊆
          (BadInt ∪ GoodStrict).biUnion (intervalSet n L M) ∪ Tail := by
        intro x hx
        have hxU : x ∉ U := (mem_sdiff.mp hx).2
        rw [mem_union]
        by_cases hlt : x.val < M * L
        · left
          let k : Fin M := ⟨x.val / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩
          have hxIk : x ∈ intervalSet n L M k := by
            rw [intervalSet, mem_filter]
            refine ⟨mem_univ _, Nat.div_mul_le_self x.val L, ?_⟩
            have hmod := Nat.mod_lt x.val (by omega : 0 < L)
            have hdm := Nat.div_add_mod x.val L
            dsimp only [k]
            have : (x.val / L + 1) * L = L * (x.val / L) + L := by ring
            omega
          refine mem_biUnion.mpr ⟨k, ?_, hxIk⟩
          rw [mem_union, mem_filter, mem_filter]
          by_cases hg : isGood k
          · right
            refine ⟨mem_univ _, hg, fun heq => hxU (mem_biUnion.mpr ⟨k, ?_, hxIk⟩)⟩
            exact mem_filter.mpr ⟨mem_univ _, hg, heq⟩
          · left; exact ⟨mem_univ _, hg⟩
        · right; exact mem_filter.mpr ⟨mem_univ _, not_lt.mp hlt⟩
      have hTail_card : Tail.card ≤ L := by
        have hTail_eq : Tail = Finset.univ.filter (fun x : Fin n => M * L ≤ x.val ∧ x.val < n) :=
          by ext x; simp [Tail]
        rw [hTail_eq, card_filter_Ico_fin le_rfl]
        exact htail
      have hbi : ((BadInt ∪ GoodStrict).biUnion (intervalSet n L M)).card ≤
          (BadInt.card + GoodStrict.card) * L := by
        calc ((BadInt ∪ GoodStrict).biUnion (intervalSet n L M)).card
            ≤ ∑ k ∈ BadInt ∪ GoodStrict, (intervalSet n L M k).card := card_biUnion_le
          _ = ∑ _k ∈ BadInt ∪ GoodStrict, L := sum_congr rfl fun k _ => intervalSet_card n L M hML k
          _ = (BadInt ∪ GoodStrict).card * L := by rw [sum_const, smul_eq_mul]
          _ ≤ (BadInt.card + GoodStrict.card) * L := Nat.mul_le_mul_right L (card_union_le _ _)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hbi hTail_card))
    have hDiff_ge : ε / 32 * (n : ℝ) ≤ (DiffU.card : ℝ) := by
      have hCompl_r : ((Finset.univ \ U).card : ℝ) ≤
          ((BadInt.card : ℝ) + (GoodStrict.card : ℝ) + 1) * (L : ℝ) := by
        have h1 : ((Finset.univ \ U).card : ℝ) ≤
            (((BadInt.card + GoodStrict.card) * L + L : ℕ) : ℝ) := by exact_mod_cast hCompl_le
        push_cast at h1; linarith
      have hGS_r : (GoodStrict.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hGoodStrict_le
      have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by
        have hs_pos : 1 ≤ s := by
          by_contra h0
          have hs0 : s = 0 := by omega
          have hzero : (12 : ℝ) * (s : ℝ) / ε = 0 := by rw [hs0]; simp
          have hBle : (B.card : ℝ) ≤ 0 := hBcard.trans_eq hzero
          linarith only [hBle, hB_pos]
        exact_mod_cast hs_pos
      have hsum_le : ((BadInt.card : ℝ) + (GoodStrict.card : ℝ) + 1) * (L : ℝ) ≤
          (11 / 4 : ℝ) * ((L : ℝ) * (s : ℝ)) := by
        have h1 : (BadInt.card : ℝ) + (GoodStrict.card : ℝ) + 1 ≤ (11 / 4 : ℝ) * (s : ℝ) := by
          linarith only [hBadInt_r, hGS_r, hs_ge1]
        have h2 := mul_le_mul_of_nonneg_right h1 hL_nonneg
        linarith only [h2]
      linarith only [hDiff_far, hCompl_r, hsum_le, hLs]
    -- Every `x ∈ DiffU` causes Step 5's 5-tuple to violate convexity!
    have hDiff_rej : ∀ x ∈ DiffU,
        ¬ IsConvexOn (Finset.univ.image (intervalTuple5 n L M hL hML hM x)) f := by
      intro x hx
      obtain ⟨hxU, hne⟩ := mem_filter.mp hx
      obtain ⟨k, hk, hxIk⟩ := mem_biUnion.mp hxU
      obtain ⟨hlt_ML, hdiv⟩ := hmem_I hxIk
      have hk_min : min (x.val / L) (M - 1) = k.val := by
        rw [hdiv]; exact Nat.min_eq_left (by omega)
      have htu : ∀ j : Fin 5, intervalTuple5 n L M hL hML hM x j ∈
          Finset.univ.image (intervalTuple5 n L M hL hML hM x) :=
        fun j => mem_image_of_mem _ (mem_univ j)
      have hp0k_in : p0 ⟨k.val, by omega⟩ ∈
          Finset.univ.image (intervalTuple5 n L M hL hML hM x) := by
        have h0 : intervalTuple5 n L M hL hML hM x 0 = p0 ⟨k.val, by omega⟩ := by
          unfold intervalTuple5
          exact congrArg (boundaryPoint n L M hL hML hM) (Prod.ext (Fin.ext hk_min) rfl)
        rw [← h0]; exact htu 0
      have hp1k_in : p1 ⟨k.val, by omega⟩ ∈
          Finset.univ.image (intervalTuple5 n L M hL hML hM x) := by
        have h1 : intervalTuple5 n L M hL hML hM x 1 = p1 ⟨k.val, by omega⟩ := by
          unfold intervalTuple5
          exact congrArg (boundaryPoint n L M hL hML hM) (Prod.ext (Fin.ext hk_min) rfl)
        rw [← h1]; exact htu 1
      have hx_in : x ∈ Finset.univ.image (intervalTuple5 n L M hL hML hM x) := by
        have h2 : intervalTuple5 n L M hL hML hM x 2 = x := rfl
        rw [← h2]; exact htu 2
      have hp0k1_in : p0 ⟨k.val + 1, by omega⟩ ∈
          Finset.univ.image (intervalTuple5 n L M hL hML hM x) := by
        have h3 : intervalTuple5 n L M hL hML hM x 3 = p0 ⟨k.val + 1, by omega⟩ := by
          unfold intervalTuple5
          exact congrArg (boundaryPoint n L M hL hML hM) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
        rw [← h3]; exact htu 3
      -- Rewrite `gU x` and apply `step5_rejects_of_ne_linear`.
      rw [hgU_at hxIk] at hne
      have hxI := (mem_filter.mp hxIk).2
      have hlo : (p0 ⟨k.val, by omega⟩).val ≤ x.val := by
        dsimp only [p0, boundaryPoint, boundaryIdx]
        by_cases hk0 : k.val = 0
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte, add_zero]; exact Nat.zero_le _
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      have hhi : x.val ≤ (p0 ⟨k.val + 1, by omega⟩).val := by
        dsimp only [p0, boundaryPoint, boundaryIdx]
        have hk1 : k.val + 1 ≠ 0 := by omega
        simp only [hk1, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      exact step5_rejects_of_ne_linear hp0k_in hp1k_in hx_in hp0k1_in (hp_step ⟨k.val, by omega⟩)
        hlo hhi (hnl_mid hk) hne
    -- Every `(a, x)` with `x ∈ DiffU` is rejected by Algorithm 3!
    have hAcc_sub : Acc ⊆
        Finset.univ ×ˢ (Finset.univ.filter (fun x : Fin n => x ∉ DiffU)) := by
      intro r hr
      have hout := (generalBasicOutput_iff hL hML hM ε f r).mp (mem_filter.mp hr).2
      rw [mem_product]
      exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, fun hxD => hDiff_rej r.2 hxD hout.2⟩⟩
    have hgoodX_card : (Finset.univ.filter (fun x : Fin n => x ∉ DiffU)).card =
        n - DiffU.card := by
      have hsub : DiffU ⊆ Finset.univ := subset_univ _
      have heq : Finset.univ.filter (fun x : Fin n => x ∉ DiffU) = Finset.univ \ DiffU := by
        ext x; simp
      rw [heq, card_sdiff_of_subset hsub, card_univ, Fintype.card_fin]
    have hAcc_le : Acc.card ≤ B.card * (n - DiffU.card) := by
      calc Acc.card ≤ ((Finset.univ : Finset {a : Fin n // a ∈ B}) ×ˢ
              (Finset.univ.filter (fun x : Fin n => x ∉ DiffU))).card := card_le_card hAcc_sub
        _ = B.card * (n - DiffU.card) := by
            rw [card_product, card_univ, Fintype.card_coe, hgoodX_card]
    have hDiff_le_n : DiffU.card ≤ n := by
      calc DiffU.card ≤ (Finset.univ : Finset (Fin n)).card := card_le_card (subset_univ _)
        _ = n := by simp
    have hAcc_r : (Acc.card : ℝ) ≤ (B.card : ℝ) * ((n : ℝ) - (DiffU.card : ℝ)) := by
      have h1 : (Acc.card : ℝ) ≤ ((B.card * (n - DiffU.card) : ℕ) : ℝ) := by exact_mod_cast hAcc_le
      rw [Nat.cast_mul, Nat.cast_sub hDiff_le_n] at h1
      exact h1
    have hcardR_r : (Fintype.card R : ℝ) = (B.card : ℝ) * (n : ℝ) := by
      have : (Fintype.card R : ℝ) = ((B.card * n : ℕ) : ℝ) := by exact_mod_cast hcardR
      rwa [Nat.cast_mul] at this
    rw [div_le_iff₀ hcardR_pos, hcardR_r]
    nlinarith only [hAcc_r, hDiff_ge, hB_pos]

/-! ### Theorem 1.3 (`thm:convexity-r-deriv-test`) -/

/-- For `s ≤ 1`, every function `f : Fin n → ℝ` with at most `s` distinct discrete derivatives is
convex, so the `0`-query constant algorithm `pure true` is a nonadaptive 1-sided error `ε`-tester.
-/
theorem thm_convexity_one_deriv_zero_queries {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) :
    IsNonadaptive (pure true : RandAlgo n) 0 ∧
      IsOneSidedConvexityTester (pure true : RandAlgo n) s ε 0 := by
  have hna : IsNonadaptive (pure true : RandAlgo n) 0 := isNonadaptive_pure true
  refine ⟨hna, hna.isQueryBounded, fun _ _ _ => by simp, fun f hfs hfar => ?_⟩
  have h1 : HasAtMostDerivs f 1 := by
    rw [hasAtMostDerivs_iff] at hfs ⊢; omega
  have hcv : IsConvex f := isConvex_of_hasAtMostDerivs_one h1
  have hdist := isFarFromConvex_iff_hammingDist.mp hfar f hcv
  rw [hammingDist_self, Nat.cast_zero] at hdist
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have : (0 : ℝ) < ε * (n : ℝ) := by positivity
  linarith

/-- **Theorem 1.3** (`thm:convexity-r-deriv-test`, `main.tex:100-102`): There exists a universal
constant `C > 0` such that for every `s ≥ 2`, `ε ∈ (0, 1)`, and `n ≥ 1`, there exists a
nonadaptive 1-sided error `ε`-tester for convexity of functions `f : Fin n → ℝ` having at most `s`
distinct discrete derivatives with query complexity at most `C * (Real.log s) / ε`. -/
theorem thm_convexity_r_deriv_test :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℕ), 2 ≤ s →
      ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∀ (n : ℕ), 1 ≤ n →
        ∃ (T : RandAlgo n) (q : ℕ),
          IsNonadaptive T q ∧
          (q : ℝ) ≤ C * Real.log (s : ℝ) / ε ∧
          IsOneSidedConvexityTester T s ε q := by
  classical
  refine ⟨5000, by norm_num, fun s hs ε hε0 hε1 n hn => ?_⟩
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_le_logs : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_r
  have hlogs_half : (1 / 2 : ℝ) < Real.log (s : ℝ) := by linarith
  have hlogs_pos : (0 : ℝ) < Real.log (s : ℝ) := by linarith
  have h1_le_2logs : (1 : ℝ) ≤ 2 * Real.log (s : ℝ) := by linarith
  have h1e_gt : (1 : ℝ) < 1 / ε := (one_lt_div hε0).mpr hε1
  by_cases hsmall : ε * (n : ℝ) ≤ 16 * (s : ℝ)
  · -- Small-`n` regime: repeat `subdomainBasicTester Finset.univ ε` `⌈2 / ε⌉₊` times.
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, mem_univ _⟩
    let k : ℕ := ⌈2 / ε⌉₊
    let B : Finset (Fin n) := Finset.univ
    let q0 : ℕ := subdomainBasicQueries B ε
    have : Nonempty {x : Fin n // x ∈ B} := ⟨⟨huniv_ne.choose, huniv_ne.choose_spec⟩⟩
    have hbasic := isBasicTesterOn_subdomainBasicTester B huniv_ne hε0
    have hbase_eq : nonadaptiveAlgo (Cslib.ProbComp.uniform {x : Fin n // x ∈ B})
        (subdomainBasicQueryMap B ε) (subdomainBasicOutput B ε) =
        subdomainBasicTester B huniv_ne ε :=
      (subdomainBasicTester_eq B huniv_ne ε).symm
    have hk_cond : (2 : ℝ) ≤ ε * (k : ℝ) := by
      have h1 : (2 : ℝ) / ε ≤ (k : ℝ) := Nat.le_ceil _
      have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at h2
    have htest : IsOneSidedConvexityTester
        (repeatNonadaptive k (Cslib.ProbComp.uniform {x : Fin n // x ∈ B})
          (subdomainBasicQueryMap B ε) (subdomainBasicOutput B ε)) s ε (k * q0) :=
      isOneSidedConvexityTester_repeatNonadaptive
        (fun f _ hcv => by rw [hbase_eq]; exact hbasic.accept f (isConvex_iff.mp hcv))
        (fun f _ hfar => by
          rw [hbase_eq]
          exact hbasic.reject f (isFarFromConvexOn_iff.mpr fun g hg => by
            have hdist := isFarFromConvex_iff_hammingDist.mp hfar g (isConvex_iff.mpr hg)
            rw [hammingDist] at hdist
            simpa only [B, card_univ, Fintype.card_fin] using hdist))
        hk_cond
    have hq0_le : (q0 : ℝ) ≤ 128 * Real.log (s : ℝ) := by
      have h1 := subdomainBasicQueries_le B hε0
      have hcardB : (B.card : ℝ) = (n : ℝ) := by simp [B]
      rw [hcardB] at h1
      have harg : 2 + ε * (n : ℝ) ≤ (2 : ℝ) ^ 5 * (s : ℝ) := by linarith
      have hlog_le : Real.log (2 + ε * (n : ℝ)) ≤ 6 * Real.log (s : ℝ) := by
        calc Real.log (2 + ε * (n : ℝ))
            ≤ Real.log ((2 : ℝ) ^ 5 * (s : ℝ)) := Real.log_le_log (by positivity) harg
          _ = 5 * Real.log 2 + Real.log (s : ℝ) := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
          _ ≤ 6 * Real.log (s : ℝ) := by linarith
      linarith
    have hk_le : (k : ℝ) ≤ 3 / ε := by
      have hc : (k : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2e : (2 : ℝ) / ε = 2 * (1 / ε) := by ring
      have h3e : (3 : ℝ) / ε = 3 * (1 / ε) := by ring
      linarith
    have hq_bound : ((k * q0 : ℕ) : ℝ) ≤ 5000 * Real.log (s : ℝ) / ε := by
      rw [Nat.cast_mul]
      have h1 : (k : ℝ) * (q0 : ℝ) ≤ (3 / ε) * (128 * Real.log (s : ℝ)) :=
        mul_le_mul hk_le hq0_le (Nat.cast_nonneg _) (by positivity)
      have h2 : (3 / ε) * (128 * Real.log (s : ℝ)) = 384 * (Real.log (s : ℝ) / ε) := by ring
      have h5000 : 5000 * Real.log (s : ℝ) / ε = 5000 * (Real.log (s : ℝ) / ε) := by ring
      have hpos : (0 : ℝ) < Real.log (s : ℝ) / ε := by positivity
      linarith
    exact ⟨repeatNonadaptive k (Cslib.ProbComp.uniform {x : Fin n // x ∈ B})
        (subdomainBasicQueryMap B ε) (subdomainBasicOutput B ε),
      k * q0, isNonadaptive_repeatNonadaptive _ _ _ _, hq_bound, htest⟩
  · -- Large-`n` regime: `16 * s < ε * n`, repeat Algorithm 3 `⌈64 / ε⌉₊` times.
    push Not at hsmall
    set L : ℕ := ⌊ε * (n : ℝ) / (4 * (s : ℝ))⌋₊
    have hL_ge4 : 4 ≤ L := by
      refine Nat.le_floor ?_
      have h4s_pos : (0 : ℝ) < 4 * (s : ℝ) := by positivity
      rw [le_div_iff₀ h4s_pos]
      push_cast
      linarith
    have hL_le : (L : ℝ) ≤ ε * (n : ℝ) / (4 * (s : ℝ)) := Nat.floor_le (by positivity)
    have hLs : (L : ℝ) * (s : ℝ) ≤ ε * (n : ℝ) / 4 := by
      have h4s_pos : (0 : ℝ) < 4 * (s : ℝ) := by positivity
      have := (le_div_iff₀ h4s_pos).mp hL_le
      linarith
    have hL_gt : ε * (n : ℝ) / (5 * (s : ℝ)) < (L : ℝ) := by
      have hsub : ε * (n : ℝ) / (4 * (s : ℝ)) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
      have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge4
      have h4s : (4 : ℝ) * (s : ℝ) > 0 := by positivity
      have h5s : (5 : ℝ) * (s : ℝ) > 0 := by positivity
      have hrel : ε * (n : ℝ) / (5 * (s : ℝ)) = (4 / 5 : ℝ) * (ε * (n : ℝ) / (4 * (s : ℝ))) := by
        field_simp [h4s.ne', h5s.ne']
      linarith
    have hL_lt_n : L < n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have h1 : (L : ℝ) < (n : ℝ) := by
        have h4s : (0 : ℝ) < 4 * (s : ℝ) := by positivity
        have h2 : ε * (n : ℝ) < (n : ℝ) * (4 * (s : ℝ)) := by nlinarith
        have h3 : ε * (n : ℝ) / (4 * (s : ℝ)) < (n : ℝ) := (div_lt_iff₀ h4s).mpr h2
        linarith
      exact_mod_cast h1
    set M : ℕ := (n - 1) / L
    have hM_ge1 : 1 ≤ M := by
      have hL_le_n1 : L ≤ n - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hML : M * L < n := by
      have hdiv : ((n - 1) / L) * L ≤ n - 1 := Nat.div_mul_le_self (n - 1) L
      have hM_eq : M * L ≤ n - 1 := hdiv
      omega
    have htail : n - M * L ≤ L := by
      have hdm := Nat.div_add_mod (n - 1) L
      have hmod := Nat.mod_lt (n - 1) (by omega : 0 < L)
      have hM_eq : M * L = L * ((n - 1) / L) := Nat.mul_comm _ _
      omega
    have hM_lt : (M : ℝ) < 5 * (s : ℝ) / ε := by
      have h1 : (M : ℝ) * (L : ℝ) < (n : ℝ) := by exact_mod_cast hML
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have h2 : (M : ℝ) * (ε * (n : ℝ) / (5 * (s : ℝ))) < (n : ℝ) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
        nlinarith
      have h5s_pos : (0 : ℝ) < 5 * (s : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < ε * (n : ℝ) / (5 * (s : ℝ)) := by positivity
      have h3 : (M : ℝ) < (n : ℝ) / (ε * (n : ℝ) / (5 * (s : ℝ))) :=
        (lt_div_iff₀ hfac_pos).mpr h2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsimp : (n : ℝ) / (ε * (n : ℝ) / (5 * (s : ℝ))) = 5 * (s : ℝ) / ε := by
        field_simp [hn_pos.ne', hε0.ne', h5s_pos.ne']
      linarith
    let B := boundaryFinset n L M hL_ge4 hML hM_ge1
    have hBcard : (B.card : ℝ) ≤ 12 * (s : ℝ) / ε := by
      rw [boundaryFinset_card]
      have h1 : (1 : ℝ) < (s : ℝ) / ε := by
        rw [lt_div_iff₀ hε0]; linarith
      push_cast
      have h5 : (5 * (s : ℝ) / ε) = 5 * ((s : ℝ) / ε) := by ring
      have h12 : (12 * (s : ℝ) / ε) = 12 * ((s : ℝ) / ε) := by ring
      linarith
    let k : ℕ := ⌈64 / ε⌉₊
    let q0 : ℕ := generalBasicQueries n L M hL_ge4 hML hM_ge1 ε
    have hBne := boundaryFinset_nonempty n L M hL_ge4 hML hM_ge1
    have : Nonempty ({a : Fin n // a ∈ B} × Fin n) :=
      ⟨⟨⟨hBne.choose, hBne.choose_spec⟩, ⟨0, by omega⟩⟩⟩
    have hbase_eq : nonadaptiveAlgo (Cslib.ProbComp.uniform ({a : Fin n // a ∈ B} × Fin n))
        (generalBasicQueryMap n L M hL_ge4 hML hM_ge1 ε)
        (generalBasicOutput n L M hL_ge4 hML hM_ge1 ε) =
        generalBasicTester n L M hL_ge4 hML hM_ge1 ε := rfl
    have hk_cond : (2 : ℝ) ≤ (ε / 32) * (k : ℝ) := by
      have h1 : (64 : ℝ) / ε ≤ (k : ℝ) := Nat.le_ceil _
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 32)
      have h3 : (ε / 32) * (64 / ε) = 2 := by field_simp [hε0.ne']; norm_num
      linarith
    have htest : IsOneSidedConvexityTester
        (repeatNonadaptive k (Cslib.ProbComp.uniform ({a : Fin n // a ∈ B} × Fin n))
          (generalBasicQueryMap n L M hL_ge4 hML hM_ge1 ε)
          (generalBasicOutput n L M hL_ge4 hML hM_ge1 ε)) s ε (k * q0) :=
      isOneSidedConvexityTester_repeatNonadaptive
        (fun f _ hcv => by rw [hbase_eq]; exact generalBasicTester_accept_convex _ _ _ _ hcv)
        (fun f hfs hfar => by
          rw [hbase_eq]
          exact lemma_conv_general_analysis hL_ge4 hML hM_ge1 htail hε0 hLs hBcard hfs hfar)
        hk_cond
    have hq0_le : (q0 : ℝ) ≤ 74 * Real.log (s : ℝ) := by
      dsimp only [q0, generalBasicQueries]
      push_cast
      have h1 := subdomainBasicQueries_le B (by positivity : (0 : ℝ) < ε / 32)
      have hprod : (ε / 32) * (B.card : ℝ) ≤ (s : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hBcard (by positivity : (0 : ℝ) ≤ ε / 32)
        have h3 : (ε / 32) * (12 * (s : ℝ) / ε) = 3 * (s : ℝ) / 8 := by
          field_simp [hε0.ne']; ring
        linarith
      have hlog_le : Real.log (2 + (ε / 32) * (B.card : ℝ)) ≤ 2 * Real.log (s : ℝ) := by
        calc Real.log (2 + (ε / 32) * (B.card : ℝ))
            ≤ Real.log (2 * (s : ℝ)) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + Real.log (s : ℝ) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ 2 * Real.log (s : ℝ) := by linarith
      linarith
    have hk_le : (k : ℝ) ≤ 65 / ε := by
      have hc : (k : ℝ) < 64 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h64 : (64 : ℝ) / ε = 64 * (1 / ε) := by ring
      have h65 : (65 : ℝ) / ε = 65 * (1 / ε) := by ring
      linarith
    have hq_bound : ((k * q0 : ℕ) : ℝ) ≤ 5000 * Real.log (s : ℝ) / ε := by
      rw [Nat.cast_mul]
      have h1 : (k : ℝ) * (q0 : ℝ) ≤ (65 / ε) * (74 * Real.log (s : ℝ)) :=
        mul_le_mul hk_le hq0_le (Nat.cast_nonneg _) (by positivity)
      have h2 : (65 / ε) * (74 * Real.log (s : ℝ)) = 4810 * (Real.log (s : ℝ) / ε) := by ring
      have h5000 : 5000 * Real.log (s : ℝ) / ε = 5000 * (Real.log (s : ℝ) / ε) := by ring
      have hpos : (0 : ℝ) < Real.log (s : ℝ) / ε := by positivity
      linarith
    exact ⟨repeatNonadaptive k (Cslib.ProbComp.uniform ({a : Fin n // a ∈ B} × Fin n))
        (generalBasicQueryMap n L M hL_ge4 hML hM_ge1 ε)
        (generalBasicOutput n L M hL_ge4 hML hM_ge1 ε),
      k * q0, isNonadaptive_repeatNonadaptive _ _ _ _, hq_bound, htest⟩

end Papers.arxiv_2110_13012
