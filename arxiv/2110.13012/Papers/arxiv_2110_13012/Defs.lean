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

public import CslibFrontier.Computability.LocallyDecodable.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for Parameterized Convexity Testing

This module formalizes Section 2 (Preliminaries) of Abhiruk Lahiri, Ilan Newman, and Nithin Varma,
*Parameterized Convexity Testing* (`arXiv:2110.13012`), together with the oracle query and property
testing interfaces built on `Cslib.OracleComp`, `Cslib.ProbOracleComp`, and `Cslib.Code.decodeLaw`.

## Main definitions

* `IsConvexOn`, `IsConvex`: convexity of `f : Fin n → ℝ` on a subdomain `B ⊆ Fin n` (`eq:convex`).
* `discreteDeriv`, `numDiscreteDerivs`, `HasAtMostDerivs`: discrete derivative `Δ_f` and upper
  bound `s` on the number of distinct discrete derivatives.
* `pointOrder`, `AreConsecutive`: rank `order(x)` and consecutiveness within `B ⊆ Fin n`.
* `IsFarFromConvexOn`, `IsFarFromConvex`: `ε`-farness from convexity in Hamming distance.
* `DetAlgo`, `RandAlgo`, `detEval`, `acceptProb`, `IsDetNonadaptive`, `IsNonadaptive`:
  deterministic and randomized (adaptive and nonadaptive) query algorithms over `Fin n → ℝ`.
* `repeatNonadaptive`: nonadaptive independent repetition of a nonadaptive test.
* `IsBasicTesterOn`, `IsConvexityTester`, `IsOneSidedConvexityTester`,
  `IsDetOneSidedConvexityTester`, `IsDetConvexityDecider`: property-testing interfaces.

## Main results

* `isConvex_iff_monotone_discreteDeriv`: `f` is convex iff `Δ_f` is monotone (`main.tex:135`).
* `exists_consecutive_violation_of_not_isConvexOn`: Fact 2.1 (`main.tex:138-140`).
* `exists_convex_extension_of_isConvexOn`: piecewise-linear convex extension from any subset.
* `stepFunc_far_from_convex_small_deriv_dist`: the Preliminaries remark (`main.tex:146-149`).
* `isOneSidedConvexityTester_repeatNonadaptive`: nonadaptive probability amplification.
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### Convexity and Discrete Derivatives -/

/-- A function `f : Fin n → ℝ` is convex on a subdomain `B ⊆ Fin n` if for all `x < y < z` in `B`,
`(f y - f x) / (y - x) ≤ (f z - f y) / (z - y)` (`eq:convex`, `main.tex:125-129`). -/
def IsConvexOn {n : ℕ} (B : Finset (Fin n)) (f : Fin n → ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x < y → y < z →
    (f y - f x) / ((y.val : ℝ) - x.val) ≤ (f z - f y) / ((z.val : ℝ) - y.val)

/-- A function `f : Fin n → ℝ` is convex if it is convex on all of `Fin n`. -/
def IsConvex {n : ℕ} (f : Fin n → ℝ) : Prop :=
  IsConvexOn Finset.univ f

/-- Cross-multiplied characterization of `IsConvexOn` avoiding division. -/
theorem isConvexOn_iff_mul {n : ℕ} {B : Finset (Fin n)} {f : Fin n → ℝ} :
    IsConvexOn B f ↔
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x < y → y < z →
        (f y - f x) * ((z.val : ℝ) - y.val) ≤ (f z - f y) * ((y.val : ℝ) - x.val) := by
  refine ⟨fun h x hx y hy z hz hxy hyz => ?_, fun h x hx y hy z hz hxy hyz => ?_⟩
  · have h1 : (0 : ℝ) < (y.val : ℝ) - x.val := sub_pos.mpr (Nat.cast_lt.mpr hxy)
    have h2 : (0 : ℝ) < (z.val : ℝ) - y.val := sub_pos.mpr (Nat.cast_lt.mpr hyz)
    exact (div_le_div_iff₀ h1 h2).mp (h x hx y hy z hz hxy hyz)
  · have h1 : (0 : ℝ) < (y.val : ℝ) - x.val := sub_pos.mpr (Nat.cast_lt.mpr hxy)
    have h2 : (0 : ℝ) < (z.val : ℝ) - y.val := sub_pos.mpr (Nat.cast_lt.mpr hyz)
    exact (div_le_div_iff₀ h1 h2).mpr (h x hx y hy z hz hxy hyz)

/-- Restriction of a convex function to a smaller subdomain remains convex. -/
theorem IsConvexOn.mono {n : ℕ} {A B : Finset (Fin n)} {f : Fin n → ℝ}
    (hf : IsConvexOn B f) (hAB : A ⊆ B) : IsConvexOn A f :=
  fun x hx y hy z hz hxy hyz => hf x (hAB hx) y (hAB hy) z (hAB hz) hxy hyz

/-- Convexity on `B` depends only on the values of `f` on `B`. -/
theorem isConvexOn_congr {n : ℕ} {B : Finset (Fin n)} {f g : Fin n → ℝ}
    (hfg : ∀ x ∈ B, f x = g x) : IsConvexOn B f ↔ IsConvexOn B g := by
  refine ⟨fun hf x hx y hy z hz hxy hyz => ?_, fun hg x hx y hy z hz hxy hyz => ?_⟩
  · rw [← hfg x hx, ← hfg y hy, ← hfg z hz]
    exact hf x hx y hy z hz hxy hyz
  · rw [hfg x hx, hfg y hy, hfg z hz]
    exact hg x hx y hy z hz hxy hyz

/-- Adding an affine function `x ↦ a + b * x` preserves convexity on any subdomain. -/
theorem isConvexOn_add_affine {n : ℕ} {B : Finset (Fin n)} {f : Fin n → ℝ} (a b : ℝ) :
    IsConvexOn B (fun x => f x + a + b * (x.val : ℝ)) ↔ IsConvexOn B f := by
  simp only [isConvexOn_iff_mul]
  constructor <;> intro h x hx y hy z hz hxy hyz
  · have h' := h x hx y hy z hz hxy hyz
    linarith
  · have h' := h x hx y hy z hz hxy hyz
    linarith

/-- Any affine function is convex on every subdomain. -/
theorem isConvexOn_affine {n : ℕ} (B : Finset (Fin n)) (a b : ℝ) :
    IsConvexOn B (fun x => a + b * (x.val : ℝ)) := by
  rw [isConvexOn_iff_mul]
  intro x _ y _ z _ _ _
  ring_nf
  exact le_rfl

/-- Discrete derivative `Δ_f(i) = f(i + 1) - f(i)` for `i : Fin (n - 1)`. -/
def discreteDeriv {n : ℕ} (f : Fin n → ℝ) (i : Fin (n - 1)) : ℝ :=
  f ⟨i.val + 1, by omega⟩ - f ⟨i.val, by omega⟩

/-- Number of distinct discrete derivatives `|range(Δ_f)|`. -/
noncomputable def numDiscreteDerivs {n : ℕ} (f : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.image (discreteDeriv f)).card

/-- Promise that `f : Fin n → ℝ` has at most `s` distinct discrete derivatives. -/
def HasAtMostDerivs {n : ℕ} (f : Fin n → ℝ) (s : ℕ) : Prop :=
  numDiscreteDerivs f ≤ s

/-- Monotonicity of `HasAtMostDerivs` in the bound `s`. -/
theorem HasAtMostDerivs.mono {n s t : ℕ} {f : Fin n → ℝ}
    (hf : HasAtMostDerivs f s) (hst : s ≤ t) : HasAtMostDerivs f t :=
  hf.trans hst

/-- `HasAtMostDerivs f s` holds iff all discrete derivatives of `f` lie in some `Finset` of size
at most `s`. -/
theorem hasAtMostDerivs_iff_exists_finset {n s : ℕ} {f : Fin n → ℝ} :
    HasAtMostDerivs f s ↔
      ∃ S : Finset ℝ, S.card ≤ s ∧ ∀ i : Fin (n - 1), discreteDeriv f i ∈ S := by
  classical
  constructor
  · intro hf
    exact ⟨Finset.univ.image (discreteDeriv f), hf, fun i => mem_image_of_mem _ (mem_univ i)⟩
  · rintro ⟨S, hScard, hSmem⟩
    have hsub : Finset.univ.image (discreteDeriv f) ⊆ S := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact hSmem i
    exact (card_le_card hsub).trans hScard

/-- Telescoping sum of discrete derivatives between two points `i ≤ j` in `Fin n`. -/
theorem sub_eq_sum_discreteDeriv {n : ℕ} (f : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    f j - f i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => i.val ≤ k.val ∧ k.val < j.val),
        discreteDeriv f k := by
  have hrec : ∀ m : ℕ, ∀ (hm : i.val + m < n),
      f ⟨i.val + m, hm⟩ - f i =
        ∑ k ∈ Finset.univ.filter
          (fun k : Fin (n - 1) => i.val ≤ k.val ∧ k.val < i.val + m),
          discreteDeriv f k := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hfilt : Finset.univ.filter
          (fun k : Fin (n - 1) => i.val ≤ k.val ∧ k.val < i.val + 0) = ∅ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        omega
      rw [hfilt, sum_empty]
      have hi : (⟨i.val + 0, hm⟩ : Fin n) = i := Fin.ext (Nat.add_zero _)
      rw [hi, sub_self]
    | succ m ih =>
      intro hm
      have hm' : i.val + m < n := by omega
      let k0 : Fin (n - 1) := ⟨i.val + m, by omega⟩
      have hsplit : Finset.univ.filter
          (fun k : Fin (n - 1) => i.val ≤ k.val ∧ k.val < i.val + (m + 1)) =
          insert k0 (Finset.univ.filter
            (fun k : Fin (n - 1) => i.val ≤ k.val ∧ k.val < i.val + m)) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k0]
        omega
      have hk0 : k0 ∉ Finset.univ.filter
          (fun k : Fin (n - 1) => i.val ≤ k.val ∧ k.val < i.val + m) := by
        simp only [mem_filter, mem_univ, true_and, k0]
        omega
      rw [hsplit, sum_insert hk0, ← ih hm', discreteDeriv]
      have heq1 : (⟨k0.val + 1, by omega⟩ : Fin n) = ⟨i.val + (m + 1), hm⟩ :=
        Fin.ext (by dsimp [k0]; omega)
      have heq2 : (⟨k0.val, by omega⟩ : Fin n) = ⟨i.val + m, hm'⟩ :=
        Fin.ext rfl
      rw [heq1, heq2]
      ring
  have hjm : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  have hres := hrec (j.val - i.val) (by omega)
  have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := Fin.ext hjm
  rw [hj_eq] at hres
  convert hres using 2
  ext k
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- A function `f : Fin n → ℝ` is convex if and only if its discrete derivative `Δ_f` is monotone
non-decreasing (`main.tex:135`). -/
theorem isConvex_iff_monotone_discreteDeriv {n : ℕ} {f : Fin n → ℝ} :
    IsConvex f ↔ Monotone (discreteDeriv f) := by
  constructor
  · intro hf i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 : (⟨i.val, by omega⟩ : Fin n) < ⟨i.val + 1, by omega⟩ := by
        change i.val < i.val + 1; omega
      have h2 : (⟨i.val + 1, by omega⟩ : Fin n) ≤ ⟨j.val, by omega⟩ := by
        change i.val + 1 ≤ j.val; exact hlt
      have h3 : (⟨j.val, by omega⟩ : Fin n) < ⟨j.val + 1, by omega⟩ := by
        change j.val < j.val + 1; omega
      rcases eq_or_lt_of_le h2 with heq | hlt2
      · have hcv := isConvexOn_iff_mul.mp hf ⟨i.val, by omega⟩ (mem_univ _)
          ⟨i.val + 1, by omega⟩ (mem_univ _) ⟨j.val + 1, by omega⟩ (mem_univ _) h1
          (lt_of_eq_of_lt heq h3)
        have hval : j.val = i.val + 1 := congrArg Fin.val heq.symm
        simp only [discreteDeriv]
        have hcast1 : ((i.val + 1 : ℕ) : ℝ) - (i.val : ℝ) = 1 := by push_cast; ring
        have hcast2 : ((j.val + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) = 1 := by
          rw [hval]; push_cast; ring
        rw [hcast1, hcast2, mul_one, mul_one] at hcv
        have hfi : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := heq.symm
        rw [hfi]
        exact hcv
      · have hcv1 := hf ⟨i.val, by omega⟩ (mem_univ _) ⟨i.val + 1, by omega⟩ (mem_univ _)
          ⟨j.val, by omega⟩ (mem_univ _) h1 hlt2
        have hcv2 := hf ⟨i.val + 1, by omega⟩ (mem_univ _) ⟨j.val, by omega⟩ (mem_univ _)
          ⟨j.val + 1, by omega⟩ (mem_univ _) hlt2 h3
        have htrans := hcv1.trans hcv2
        simp only [discreteDeriv]
        have hcast1 : ((i.val + 1 : ℕ) : ℝ) - (i.val : ℝ) = 1 := by push_cast; ring
        have hcast2 : ((j.val + 1 : ℕ) : ℝ) - (j.val : ℝ) = 1 := by push_cast; ring
        rw [hcast1, hcast2, div_one, div_one] at htrans
        exact htrans
  · intro hmono
    rw [IsConvex, isConvexOn_iff_mul]
    intro x _ y _ z _ hxy hyz
    have hxy_le : x ≤ y := le_of_lt hxy
    have hyz_le : y ≤ z := le_of_lt hyz
    rw [sub_eq_sum_discreteDeriv f hxy_le, sub_eq_sum_discreteDeriv f hyz_le]
    let kmid : Fin (n - 1) := ⟨y.val, by omega⟩
    have hS1 : (Finset.univ.filter (fun k : Fin (n - 1) => x.val ≤ k.val ∧ k.val < y.val)).card =
        y.val - x.val := by
      have himg : Finset.univ.filter (fun k : Fin (n - 1) => x.val ≤ k.val ∧ k.val < y.val) =
          (Finset.Ico x.val y.val).attach.image (fun m => ⟨m.val, by
            have := (Finset.mem_Ico.mp m.property).2; omega⟩) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
          Finset.mem_Ico, Fin.ext_iff]
        exact ⟨fun h => ⟨k.val, h, rfl⟩, fun ⟨m, hm, heq⟩ => heq ▸ hm⟩
      rw [himg, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        card_attach, Nat.card_Ico]
    have hS2 : (Finset.univ.filter (fun k : Fin (n - 1) => y.val ≤ k.val ∧ k.val < z.val)).card =
        z.val - y.val := by
      have himg : Finset.univ.filter (fun k : Fin (n - 1) => y.val ≤ k.val ∧ k.val < z.val) =
          (Finset.Ico y.val z.val).attach.image (fun m => ⟨m.val, by
            have := (Finset.mem_Ico.mp m.property).2; omega⟩) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
          Finset.mem_Ico, Fin.ext_iff]
        exact ⟨fun h => ⟨k.val, h, rfl⟩, fun ⟨m, hm, heq⟩ => heq ▸ hm⟩
      rw [himg, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        card_attach, Nat.card_Ico]
    have hle1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => x.val ≤ k.val ∧ k.val < y.val),
        discreteDeriv f k ≤ ((y.val : ℝ) - x.val) * discreteDeriv f kmid := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => x.val ≤ k.val ∧ k.val < y.val),
              discreteDeriv f k
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (n - 1) => x.val ≤ k.val ∧ k.val < y.val),
              discreteDeriv f kmid := by
            refine sum_le_sum fun k hk => hmono ?_
            have hk' := (mem_filter.mp hk).2
            change k.val ≤ y.val; omega
        _ = ((y.val - x.val : ℕ) : ℝ) * discreteDeriv f kmid := by
            rw [sum_const, hS1, nsmul_eq_mul]
        _ = ((y.val : ℝ) - x.val) * discreteDeriv f kmid := by
            rw [Nat.cast_sub (le_of_lt hxy)]
    have hge2 : ((z.val : ℝ) - y.val) * discreteDeriv f kmid ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => y.val ≤ k.val ∧ k.val < z.val),
          discreteDeriv f k := by
      calc ((z.val : ℝ) - y.val) * discreteDeriv f kmid
          = ((z.val - y.val : ℕ) : ℝ) * discreteDeriv f kmid := by
            rw [Nat.cast_sub (le_of_lt hyz)]
        _ = ∑ _k ∈ Finset.univ.filter (fun k : Fin (n - 1) => y.val ≤ k.val ∧ k.val < z.val),
              discreteDeriv f kmid := by
            rw [sum_const, hS2, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => y.val ≤ k.val ∧ k.val < z.val),
              discreteDeriv f k := by
            refine sum_le_sum fun k hk => hmono ?_
            have hk' := (mem_filter.mp hk).2
            change y.val ≤ k.val; exact hk'.1
    have hpos1 : (0 : ℝ) ≤ (y.val : ℝ) - x.val := sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hxy))
    have hpos2 : (0 : ℝ) ≤ (z.val : ℝ) - y.val := sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hyz))
    nlinarith

/-- Any function with at most `1` distinct discrete derivative is convex. -/
theorem isConvex_of_hasAtMostDerivs_one {n : ℕ} {f : Fin n → ℝ}
    (hf : HasAtMostDerivs f 1) : IsConvex f := by
  classical
  rw [isConvex_iff_monotone_discreteDeriv]
  intro i j _
  have hle : (Finset.univ.image (discreteDeriv f)).card ≤ 1 := hf
  have hi : discreteDeriv f i ∈ Finset.univ.image (discreteDeriv f) :=
    mem_image_of_mem _ (mem_univ i)
  have hj : discreteDeriv f j ∈ Finset.univ.image (discreteDeriv f) :=
    mem_image_of_mem _ (mem_univ j)
  exact le_of_eq (Finset.card_le_one.mp hle _ hi _ hj)

/-! ### Order, Consecutive Points, Fact 2.1, and Convex Extension -/

/-- The 1-indexed rank `order(x) = |{y ∈ B | y ≤ x}|` of `x` in `B ⊆ Fin n` (`main.tex:122`). -/
def pointOrder {n : ℕ} (B : Finset (Fin n)) (x : Fin n) : ℕ :=
  (B.filter (· ≤ x)).card

/-- Two points `x, y ∈ B` are consecutive if `|order(x) - order(y)| = 1` (`main.tex:123`). -/
def AreConsecutive {n : ℕ} (B : Finset (Fin n)) (x y : Fin n) : Prop :=
  x ∈ B ∧ y ∈ B ∧ (pointOrder B x + 1 = pointOrder B y ∨ pointOrder B y + 1 = pointOrder B x)

/-- Membership in `B` is equivalent to membership in the range of `B.orderEmbOfFin rfl`. -/
private theorem exists_orderEmbOfFin_eq {n : ℕ} {B : Finset (Fin n)} {x : Fin n} (hx : x ∈ B) :
    ∃ i : Fin B.card, B.orderEmbOfFin rfl i = x := by
  have hx' : x ∈ Set.range (B.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  exact hx'

/-- For `x ∈ B`, `pointOrder B x` equals `1 + index of x` in `B.orderEmbOfFin rfl`. -/
theorem pointOrder_orderEmbOfFin {n : ℕ} (B : Finset (Fin n)) (i : Fin B.card) :
    pointOrder B (B.orderEmbOfFin rfl i) = i.val + 1 := by
  let e := B.orderEmbOfFin rfl
  have hfilt : B.filter (· ≤ e i) = (Finset.univ.filter (fun j : Fin B.card => j ≤ i)).image e := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hxB, hle⟩
      obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq hxB
      exact ⟨j, e.le_iff_le.mp hle, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem B rfl j, e.monotone hji⟩
  rw [pointOrder, hfilt, card_image_of_injective _ e.injective]
  have himg : Finset.univ.filter (fun j : Fin B.card => j ≤ i) =
      (Finset.range (i.val + 1)).attach.image
        (fun m => ⟨m.val, by have := Finset.mem_range.mp m.property; omega⟩) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
      Finset.mem_range, Fin.ext_iff]
    exact ⟨fun h => ⟨j.val, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨m, hm, heq⟩ => by change j.val ≤ i.val; omega⟩
  rw [himg, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    card_attach, Finset.card_range]

/-- Strict monotonicity of `pointOrder` on `B`. -/
theorem pointOrder_lt_pointOrder {n : ℕ} {B : Finset (Fin n)} {x y : Fin n}
    (hy : y ∈ B) (hxy : x < y) : pointOrder B x < pointOrder B y := by
  have hsub : B.filter (· ≤ x) ⊂ B.filter (· ≤ y) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun z hz => ?_, fun heq => ?_⟩
    · simp only [mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans (le_of_lt hxy)⟩
    · have hyin : y ∈ B.filter (· ≤ y) := mem_filter.mpr ⟨hy, le_rfl⟩
      rw [← heq, mem_filter] at hyin
      exact not_lt_of_ge hyin.2 hxy
  exact card_lt_card hsub

/-- Positive lower bound `1 ≤ pointOrder B x` for `x ∈ B`. -/
theorem one_le_pointOrder {n : ℕ} {B : Finset (Fin n)} {x : Fin n} (hx : x ∈ B) :
    1 ≤ pointOrder B x :=
  Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩

/-- Upper bound `pointOrder B x ≤ B.card`. -/
theorem pointOrder_le_card {n : ℕ} (B : Finset (Fin n)) (x : Fin n) :
    pointOrder B x ≤ B.card :=
  card_filter_le B _

/-- **Fact 2.1** (`main.tex:138-140`): If `f : B → ℝ` is not convex, then there exist three
consecutive points `x < y < z` in `B` that violate convexity (`eq:convex`). -/
theorem exists_consecutive_violation_of_not_isConvexOn {n : ℕ} {B : Finset (Fin n)}
    {f : Fin n → ℝ} (hnc : ¬ IsConvexOn B f) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B,
      pointOrder B x + 1 = pointOrder B y ∧
      pointOrder B y + 1 = pointOrder B z ∧
      (f z - f y) / ((z.val : ℝ) - y.val) < (f y - f x) / ((y.val : ℝ) - x.val) := by
  let e := B.orderEmbOfFin rfl
  by_contra hno
  push Not at hno
  apply hnc
  -- Consecutive slopes along the sorted enumeration `e` of `B` are non-decreasing.
  have hconsec : ∀ (i : ℕ) (hi : i + 2 < B.card),
      (f (e ⟨i + 1, by omega⟩) - f (e ⟨i, by omega⟩)) /
        (((e ⟨i + 1, by omega⟩).val : ℝ) - (e ⟨i, by omega⟩).val) ≤
      (f (e ⟨i + 2, hi⟩) - f (e ⟨i + 1, by omega⟩)) /
        (((e ⟨i + 2, hi⟩).val : ℝ) - (e ⟨i + 1, by omega⟩).val) := by
    intro i hi
    exact hno (e ⟨i, by omega⟩) (orderEmbOfFin_mem B rfl _)
      (e ⟨i + 1, by omega⟩) (orderEmbOfFin_mem B rfl _)
      (e ⟨i + 2, hi⟩) (orderEmbOfFin_mem B rfl _)
      (by rw [pointOrder_orderEmbOfFin, pointOrder_orderEmbOfFin])
      (by rw [pointOrder_orderEmbOfFin, pointOrder_orderEmbOfFin])
  -- Hence consecutive slopes are monotone in the index.
  have hslope_mono : ∀ (i j : ℕ) (hi : i + 1 < B.card) (hj : j + 1 < B.card), i ≤ j →
      (f (e ⟨i + 1, hi⟩) - f (e ⟨i, by omega⟩)) /
        (((e ⟨i + 1, hi⟩).val : ℝ) - (e ⟨i, by omega⟩).val) ≤
      (f (e ⟨j + 1, hj⟩) - f (e ⟨j, by omega⟩)) /
        (((e ⟨j + 1, hj⟩).val : ℝ) - (e ⟨j, by omega⟩).val) := by
    intro i j hi hj hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hconsec j hj)
  -- Telescoping weighted average bound for any interval `i < j`.
  have havg_le : ∀ (i j : ℕ) (hj : j < B.card) (hij : i < j),
      (f (e ⟨j, hj⟩) - f (e ⟨i, by omega⟩)) ≤
        (((e ⟨j, hj⟩).val : ℝ) - (e ⟨i, by omega⟩).val) *
          ((f (e ⟨j, hj⟩) - f (e ⟨j - 1, by omega⟩)) /
            (((e ⟨j, hj⟩).val : ℝ) - (e ⟨j - 1, by omega⟩).val)) := by
    intro i j
    induction j with
    | zero => intro _ hij; omega
    | succ j ih =>
      intro hj hij
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · have hpos : (0 : ℝ) < ((e ⟨i + 1, hj⟩).val : ℝ) - (e ⟨i, by omega⟩).val :=
          sub_pos.mpr (Nat.cast_lt.mpr (e.strictMono (show (⟨i, by omega⟩ : Fin B.card) <
            ⟨i + 1, hj⟩ by change i < i + 1; omega)))
        simp only [Nat.add_sub_cancel]
        rw [mul_div_cancel₀ _ hpos.ne']
      · have hih := ih (by omega) hlt
        have hs : (f (e ⟨j, by omega⟩) - f (e ⟨j - 1, by omega⟩)) /
              (((e ⟨j, by omega⟩).val : ℝ) - (e ⟨j - 1, by omega⟩).val) ≤
            (f (e ⟨j + 1, hj⟩) - f (e ⟨j, by omega⟩)) /
              (((e ⟨j + 1, hj⟩).val : ℝ) - (e ⟨j, by omega⟩).val) := by
          have hstep := hconsec (j - 1) (by omega)
          have hfeq1 : (⟨j - 1 + 1, by omega⟩ : Fin B.card) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hfeq2 : (⟨j - 1 + 2, by omega⟩ : Fin B.card) = ⟨j + 1, hj⟩ :=
            Fin.ext (by dsimp; omega)
          simpa only [hfeq1, hfeq2] using hstep
        have hpos_ij : (0 : ℝ) ≤ ((e ⟨j, by omega⟩).val : ℝ) - (e ⟨i, by omega⟩).val :=
          sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (e.strictMono
            (show (⟨i, by omega⟩ : Fin B.card) < ⟨j, by omega⟩ from hlt))))
        have hpos_step : (0 : ℝ) < ((e ⟨j + 1, hj⟩).val : ℝ) - (e ⟨j, by omega⟩).val :=
          sub_pos.mpr (Nat.cast_lt.mpr (e.strictMono (show (⟨j, by omega⟩ : Fin B.card) <
            ⟨j + 1, hj⟩ by change j < j + 1; omega)))
        simp only [Nat.add_sub_cancel]
        have h1 : f (e ⟨j, by omega⟩) - f (e ⟨i, by omega⟩) ≤
            (((e ⟨j, by omega⟩).val : ℝ) - (e ⟨i, by omega⟩).val) *
              ((f (e ⟨j + 1, hj⟩) - f (e ⟨j, by omega⟩)) /
                (((e ⟨j + 1, hj⟩).val : ℝ) - (e ⟨j, by omega⟩).val)) :=
          hih.trans (mul_le_mul_of_nonneg_left hs hpos_ij)
        have h2 : f (e ⟨j + 1, hj⟩) - f (e ⟨j, by omega⟩) =
            (((e ⟨j + 1, hj⟩).val : ℝ) - (e ⟨j, by omega⟩).val) *
              ((f (e ⟨j + 1, hj⟩) - f (e ⟨j, by omega⟩)) /
                (((e ⟨j + 1, hj⟩).val : ℝ) - (e ⟨j, by omega⟩).val)) :=
          (mul_div_cancel₀ _ hpos_step.ne').symm
        linarith
  have havg_ge : ∀ (j k : ℕ) (hk : k < B.card) (hjk : j < k),
      (((e ⟨k, hk⟩).val : ℝ) - (e ⟨j, by omega⟩).val) *
        ((f (e ⟨j + 1, by omega⟩) - f (e ⟨j, by omega⟩)) /
          (((e ⟨j + 1, by omega⟩).val : ℝ) - (e ⟨j, by omega⟩).val)) ≤
      (f (e ⟨k, hk⟩) - f (e ⟨j, by omega⟩)) := by
    intro j k
    induction k with
    | zero => intro _ hjk; omega
    | succ k ih =>
      intro hk hjk
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
      · have hpos : (0 : ℝ) < ((e ⟨j + 1, hk⟩).val : ℝ) - (e ⟨j, by omega⟩).val :=
          sub_pos.mpr (Nat.cast_lt.mpr (e.strictMono (show (⟨j, by omega⟩ : Fin B.card) <
            ⟨j + 1, hk⟩ by change j < j + 1; omega)))
        rw [mul_div_cancel₀ _ hpos.ne']
      · have hih := ih (by omega) hlt
        have hs := hslope_mono j k (by omega) hk (le_of_lt hlt)
        have hpos_step : (0 : ℝ) < ((e ⟨k + 1, hk⟩).val : ℝ) - (e ⟨k, by omega⟩).val :=
          sub_pos.mpr (Nat.cast_lt.mpr (e.strictMono (show (⟨k, by omega⟩ : Fin B.card) <
            ⟨k + 1, hk⟩ by change k < k + 1; omega)))
        have h2 : (((e ⟨k + 1, hk⟩).val : ℝ) - (e ⟨k, by omega⟩).val) *
            ((f (e ⟨j + 1, by omega⟩) - f (e ⟨j, by omega⟩)) /
              (((e ⟨j + 1, by omega⟩).val : ℝ) - (e ⟨j, by omega⟩).val)) ≤
            f (e ⟨k + 1, hk⟩) - f (e ⟨k, by omega⟩) := by
          calc (((e ⟨k + 1, hk⟩).val : ℝ) - (e ⟨k, by omega⟩).val) *
                ((f (e ⟨j + 1, by omega⟩) - f (e ⟨j, by omega⟩)) /
                  (((e ⟨j + 1, by omega⟩).val : ℝ) - (e ⟨j, by omega⟩).val))
              ≤ (((e ⟨k + 1, hk⟩).val : ℝ) - (e ⟨k, by omega⟩).val) *
                ((f (e ⟨k + 1, hk⟩) - f (e ⟨k, by omega⟩)) /
                  (((e ⟨k + 1, hk⟩).val : ℝ) - (e ⟨k, by omega⟩).val)) :=
                mul_le_mul_of_nonneg_left hs hpos_step.le
            _ = f (e ⟨k + 1, hk⟩) - f (e ⟨k, by omega⟩) := mul_div_cancel₀ _ hpos_step.ne'
        linarith
  intro x hx y hy z hz hxy hyz
  obtain ⟨ix, rfl⟩ := exists_orderEmbOfFin_eq hx
  obtain ⟨iy, rfl⟩ := exists_orderEmbOfFin_eq hy
  obtain ⟨iz, rfl⟩ := exists_orderEmbOfFin_eq hz
  have hixy : ix.val < iy.val := e.lt_iff_lt.mp hxy
  have hiyz : iy.val < iz.val := e.lt_iff_lt.mp hyz
  have h1 := havg_le ix.val iy.val iy.isLt hixy
  have h2 := havg_ge iy.val iz.val iz.isLt hiyz
  have h3 : (f (e iy) - f (e ⟨iy.val - 1, by omega⟩)) /
      (((e iy).val : ℝ) - (e ⟨iy.val - 1, by omega⟩).val) ≤
      (f (e ⟨iy.val + 1, by omega⟩) - f (e iy)) /
      (((e ⟨iy.val + 1, by omega⟩).val : ℝ) - (e iy).val) := by
    have hstep := hconsec (iy.val - 1) (by omega)
    have hfeq1 : (⟨iy.val - 1 + 1, by omega⟩ : Fin B.card) = iy := Fin.ext (by dsimp; omega)
    have hfeq2 : (⟨iy.val - 1 + 2, by omega⟩ : Fin B.card) = ⟨iy.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa only [hfeq1, hfeq2] using hstep
  have hpos1 : (0 : ℝ) < ((e iy).val : ℝ) - (e ix).val := sub_pos.mpr (Nat.cast_lt.mpr hxy)
  have hpos2 : (0 : ℝ) < ((e iz).val : ℝ) - (e iy).val := sub_pos.mpr (Nat.cast_lt.mpr hyz)
  have h1' : (f (e iy) - f (e ix)) / (((e iy).val : ℝ) - (e ix).val) ≤
      (f (e iy) - f (e ⟨iy.val - 1, by omega⟩)) /
        (((e iy).val : ℝ) - (e ⟨iy.val - 1, by omega⟩).val) :=
    (div_le_iff₀ hpos1).mpr (by simpa only [mul_comm] using h1)
  have h2' : (f (e ⟨iy.val + 1, by omega⟩) - f (e iy)) /
      (((e ⟨iy.val + 1, by omega⟩).val : ℝ) - (e iy).val) ≤
      (f (e iz) - f (e iy)) / (((e iz).val : ℝ) - (e iy).val) :=
    (le_div_iff₀ hpos2).mpr (by simpa only [mul_comm] using h2)
  exact (h1'.trans h3).trans h2'

/-- Piecewise-linear extension of a convex function on `A ⊆ Fin n` to a globally convex function
on all of `Fin n` that agrees with `f` on `A`. -/
theorem exists_convex_extension_of_isConvexOn {n : ℕ} {A : Finset (Fin n)} {f : Fin n → ℝ}
    (hf : IsConvexOn A f) :
    ∃ g : Fin n → ℝ, IsConvex g ∧ ∀ x ∈ A, g x = f x := by
  by_cases hcard : A.card ≤ 1
  · rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · refine ⟨fun _ => 0, ?_, fun _ h => absurd h (notMem_empty _)⟩
      rw [IsConvex]
      simpa using isConvexOn_affine (Finset.univ : Finset (Fin n)) 0 0
    · refine ⟨fun _ => f a, ?_, fun x hx => ?_⟩
      · rw [IsConvex]
        simpa using isConvexOn_affine (Finset.univ : Finset (Fin n)) (f a) 0
      · rw [Finset.card_le_one.mp hcard _ hx _ ha]
  · push Not at hcard
    -- `A` has at least two elements; construct `g` as the pointwise supremum of the supporting
    -- secant lines between consecutive elements of `A`.
    let e := A.orderEmbOfFin rfl
    let m := A.card - 1
    have hm : 0 < m := by omega
    let slope : Fin m → ℝ := fun i =>
      (f (e ⟨i.val + 1, by omega⟩) - f (e ⟨i.val, by omega⟩)) /
        (((e ⟨i.val + 1, by omega⟩).val : ℝ) - (e ⟨i.val, by omega⟩).val)
    let line : Fin m → Fin n → ℝ := fun i x =>
      f (e ⟨i.val, by omega⟩) + slope i * ((x.val : ℝ) - (e ⟨i.val, by omega⟩).val)
    have hline_right : ∀ i : Fin m,
        line i (e ⟨i.val + 1, by omega⟩) = f (e ⟨i.val + 1, by omega⟩) := by
      intro i
      dsimp only [line, slope]
      have hpos : (0 : ℝ) < ((e ⟨i.val + 1, by omega⟩).val : ℝ) - (e ⟨i.val, by omega⟩).val :=
        sub_pos.mpr (Nat.cast_lt.mpr (e.strictMono (show (⟨i.val, by omega⟩ : Fin A.card) <
          ⟨i.val + 1, by omega⟩ by change i.val < i.val + 1; omega)))
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
    have hline_le : ∀ (i : Fin m) (j : Fin A.card), line i (e j) ≤ f (e j) := by
      intro i j
      dsimp only [line, slope]
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · have h1 : e j < e ⟨i.val, by omega⟩ := e.strictMono hlt
        have h2 : e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ :=
          e.strictMono (show (⟨i.val, by omega⟩ : Fin A.card) < ⟨i.val + 1, by omega⟩ by
            change i.val < i.val + 1; omega)
        have hcv := hf (e j) (orderEmbOfFin_mem A rfl _)
          (e ⟨i.val, by omega⟩) (orderEmbOfFin_mem A rfl _)
          (e ⟨i.val + 1, by omega⟩) (orderEmbOfFin_mem A rfl _) h1 h2
        have hpos : (0 : ℝ) < ((e ⟨i.val, by omega⟩).val : ℝ) - (e j).val :=
          sub_pos.mpr (Nat.cast_lt.mpr h1)
        have hmul := (div_le_iff₀ hpos).mp hcv
        linarith
      · have hj : j = ⟨i.val, by omega⟩ := Fin.ext heq
        rw [hj, sub_self, mul_zero, add_zero]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
        · have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext heq1.symm
          rw [hj]
          exact le_of_eq (hline_right i)
        · have h1 : e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ :=
            e.strictMono (show (⟨i.val, by omega⟩ : Fin A.card) < ⟨i.val + 1, by omega⟩ by
              change i.val < i.val + 1; omega)
          have h2 : e ⟨i.val + 1, by omega⟩ < e j := e.strictMono hgt1
          have hcv := hf (e ⟨i.val, by omega⟩) (orderEmbOfFin_mem A rfl _)
            (e ⟨i.val + 1, by omega⟩) (orderEmbOfFin_mem A rfl _)
            (e j) (orderEmbOfFin_mem A rfl _) h1 h2
          have hpos1 : (0 : ℝ) < ((e ⟨i.val + 1, by omega⟩).val : ℝ) -
              (e ⟨i.val, by omega⟩).val :=
            sub_pos.mpr (Nat.cast_lt.mpr h1)
          have hpos2 : (0 : ℝ) < ((e j).val : ℝ) - (e ⟨i.val + 1, by omega⟩).val :=
            sub_pos.mpr (Nat.cast_lt.mpr h2)
          have hmul := (le_div_iff₀ hpos2).mp hcv
          have hdecomp : ((e j).val : ℝ) - (e ⟨i.val, by omega⟩).val =
              (((e ⟨i.val + 1, by omega⟩).val : ℝ) - (e ⟨i.val, by omega⟩).val) +
                (((e j).val : ℝ) - (e ⟨i.val + 1, by omega⟩).val) := by ring
          rw [hdecomp, mul_add, div_mul_cancel₀ _ hpos1.ne']
          linarith
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, mem_univ _⟩
    let g : Fin n → ℝ := fun x => (Finset.univ : Finset (Fin m)).sup' hne (fun i => line i x)
    refine ⟨g, ?_, ?_⟩
    · rw [IsConvex, isConvexOn_iff_mul]
      intro x _ y _ z _ hxy hyz
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => line i y)
      have hgx : line i x ≤ g x := Finset.le_sup' (fun k => line k x) (mem_univ i)
      have hgz : line i z ≤ g z := Finset.le_sup' (fun k => line k z) (mem_univ i)
      have hgy : g y = line i y := hi
      have hpos1 : (0 : ℝ) < (y.val : ℝ) - x.val := sub_pos.mpr (Nat.cast_lt.mpr hxy)
      have hpos2 : (0 : ℝ) < (z.val : ℝ) - y.val := sub_pos.mpr (Nat.cast_lt.mpr hyz)
      have hlin : (line i y - line i x) * ((z.val : ℝ) - y.val) =
          (line i z - line i y) * ((y.val : ℝ) - x.val) := by
        dsimp only [line]; ring
      nlinarith
    · intro x hx
      obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq hx
      apply le_antisymm
      · exact Finset.sup'_le hne _ (fun i _ => hline_le i j)
      · by_cases hjm : j.val < m
        · calc f (e j) = line ⟨j.val, hjm⟩ (e j) := by simp [line]
            _ ≤ g (e j) := Finset.le_sup' (fun k => line k (e j)) (mem_univ _)
        · have hj_val : j.val = m := by have := j.isLt; omega
          have hm1 : m - 1 < m := by omega
          calc f (e j) = line ⟨m - 1, hm1⟩ (e j) := by
                have hstep := hline_right ⟨m - 1, hm1⟩
                have hfin : (⟨m - 1 + 1, by omega⟩ : Fin A.card) = j :=
                  Fin.ext (by dsimp; omega)
                rw [hfin] at hstep
                exact hstep.symm
            _ ≤ g (e j) := Finset.le_sup' (fun k => line k (e j)) (mem_univ _)

/-! ### Distance to Convexity -/

/-- `f : Fin n → ℝ` is `ε`-far from convex on `B ⊆ Fin n` if every convex function on `B` differs
from `f` on at least `ε |B|` points of `B` (`main.tex:154`). -/
def IsFarFromConvexOn {n : ℕ} (B : Finset (Fin n)) (f : Fin n → ℝ) (ε : ℝ) : Prop :=
  ∀ g : Fin n → ℝ, IsConvexOn B g →
    ε * (B.card : ℝ) ≤ ((B.filter fun x => f x ≠ g x).card : ℝ)

/-- `f : Fin n → ℝ` is `ε`-far from convex if it is `ε`-far from convex on all of `Fin n`. -/
def IsFarFromConvex {n : ℕ} (f : Fin n → ℝ) (ε : ℝ) : Prop :=
  IsFarFromConvexOn Finset.univ f ε

/-- Characterization of `IsFarFromConvex` in terms of `hammingDist`. -/
theorem isFarFromConvex_iff_hammingDist {n : ℕ} {f : Fin n → ℝ} {ε : ℝ} :
    IsFarFromConvex f ε ↔ ∀ g : Fin n → ℝ, IsConvex g → ε * (n : ℝ) ≤ (hammingDist f g : ℝ) := by
  classical
  simp only [IsFarFromConvex, IsFarFromConvexOn, IsConvex, Finset.card_univ, Fintype.card_fin,
    hammingDist]

/-- Adding an affine function preserves `ε`-farness from convexity on any subdomain. -/
theorem isFarFromConvexOn_add_affine {n : ℕ} {B : Finset (Fin n)} {f : Fin n → ℝ} {ε : ℝ}
    (a b : ℝ) :
    IsFarFromConvexOn B (fun x => f x + a + b * (x.val : ℝ)) ε ↔ IsFarFromConvexOn B f ε := by
  classical
  constructor <;> intro h g hg
  · let g' : Fin n → ℝ := fun x => g x + a + b * (x.val : ℝ)
    have hg' : IsConvexOn B g' := (isConvexOn_add_affine a b).mpr hg
    have hcard := h g' hg'
    have hfeq : B.filter (fun x => f x + a + b * (x.val : ℝ) ≠ g' x) =
        B.filter (fun x => f x ≠ g x) := by
      ext x
      simp only [mem_filter, g', ne_eq]
      constructor <;> rintro ⟨hx, hne⟩ <;> refine ⟨hx, fun heq => hne ?_⟩ <;> linarith
    rwa [hfeq] at hcard
  · let g' : Fin n → ℝ := fun x => g x + (-a) + (-b) * (x.val : ℝ)
    have hg' : IsConvexOn B g' := (isConvexOn_add_affine (-a) (-b)).mpr hg
    have hcard := h g' hg'
    have hfeq : B.filter (fun x => f x ≠ g' x) =
        B.filter (fun x => f x + a + b * (x.val : ℝ) ≠ g x) := by
      ext x
      simp only [mem_filter, g', ne_eq]
      constructor <;> rintro ⟨hx, hne⟩ <;> refine ⟨hx, fun heq => hne ?_⟩ <;> linarith
    rwa [hfeq] at hcard

/-- If `f` is `ε`-far from convex on `B` and `C ⊆ B` has `|C| < ε |B|`, then `f` restricted to
`B \ C` is not convex (`main.tex:703`). -/
theorem not_isConvexOn_sdiff_of_isFarFromConvexOn {n : ℕ} {B C : Finset (Fin n)}
    {f : Fin n → ℝ} {ε : ℝ} (hfar : IsFarFromConvexOn B f ε) (hC : (C.card : ℝ) < ε * B.card) :
    ¬ IsConvexOn (B \ C) f := by
  classical
  intro hcv
  obtain ⟨g, hg, hagree⟩ := exists_convex_extension_of_isConvexOn hcv
  have hdist := hfar g (hg.mono (subset_univ B))
  have hsub : B.filter (fun x => f x ≠ g x) ⊆ C := by
    intro x hx
    obtain ⟨hxB, hne⟩ := mem_filter.mp hx
    by_contra hxC
    exact hne (hagree x (mem_sdiff.mpr ⟨hxB, hxC⟩)).symm
  have hle : ((B.filter (fun x => f x ≠ g x)).card : ℝ) ≤ C.card := by
    exact_mod_cast card_le_card hsub
  linarith

/-- Preliminaries remark (`main.tex:146-149`): the function `f(i) = i` for `i < k` and
`f(i) = i - 1` for `i ≥ k` has only `2` distinct discrete derivatives (differing from the
constant `1` derivative at just one position), yet every convex function disagrees with `f` on at
least `min (k - 1) (n - k)` points. -/
theorem stepFunc_far_from_convex_small_deriv_dist {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let f : Fin n → ℝ := fun x => if x.val < k then (x.val : ℝ) else (x.val : ℝ) - 1
    HasAtMostDerivs f 2 ∧
      ∀ g : Fin n → ℝ, IsConvex g →
        min (k - 1) (n - k) ≤ hammingDist f g := by
  classical
  intro f
  constructor
  · have himg : Finset.univ.image (discreteDeriv f) ⊆ ({0, 1} : Finset ℝ) := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      simp only [discreteDeriv, f, mem_insert, mem_singleton]
      by_cases h1 : i.val + 1 < k
      · right
        have h2 : i.val < k := by omega
        simp only [h1, h2, ↓reduceIte]; push_cast; ring
      · by_cases h2 : i.val < k
        · left
          simp only [h1, h2, ↓reduceIte]; push_cast; ring
        · right
          simp only [h1, h2, ↓reduceIte]; push_cast; ring
    have hcard := card_le_card himg
    have h2 : ({0, 1} : Finset ℝ).card ≤ 2 := card_le_two
    exact hcard.trans h2
  · intro g hg
    let L : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < k ∧ f x = g x)
    let R : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => k ≤ x.val ∧ f x = g x)
    have hno : ¬ (2 ≤ L.card ∧ 1 ≤ R.card) := by
      rintro ⟨hL, hR⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      obtain ⟨ha1, ha2⟩ := (mem_filter.mp ha).2
      obtain ⟨hb1, hb2⟩ := (mem_filter.mp hb).2
      obtain ⟨hc1, hc2⟩ := (mem_filter.mp hc).2
      have hfa : g a = (a.val : ℝ) := by rw [← ha2]; simp [f, ha1]
      have hfb : g b = (b.val : ℝ) := by rw [← hb2]; simp [f, hb1]
      have hfc : g c = (c.val : ℝ) - 1 := by
        rw [← hc2]; simp [f, not_lt.mpr hc1]
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hbc : b < c := by change b.val < c.val; omega
        have hcv := isConvexOn_iff_mul.mp hg a (mem_univ _) b (mem_univ _) c (mem_univ _) hlt hbc
        rw [hfa, hfb, hfc] at hcv
        have hpos : (0 : ℝ) < (b.val : ℝ) - a.val := sub_pos.mpr (Nat.cast_lt.mpr hlt)
        nlinarith
      · have hac : a < c := by change a.val < c.val; omega
        have hcv := isConvexOn_iff_mul.mp hg b (mem_univ _) a (mem_univ _) c (mem_univ _) hlt hac
        rw [hfa, hfb, hfc] at hcv
        have hpos : (0 : ℝ) < (a.val : ℝ) - b.val := sub_pos.mpr (Nat.cast_lt.mpr hlt)
        nlinarith
    by_cases hL : L.card ≤ 1
    · have hleft_card : (Finset.univ.filter (fun x : Fin n => x.val < k)).card = k := by
        have himg : Finset.univ.filter (fun x : Fin n => x.val < k) =
            (Finset.range k).attach.image
              (fun m => ⟨m.val, by have := Finset.mem_range.mp m.property; omega⟩) := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
            Finset.mem_range, Fin.ext_iff]
          exact ⟨fun h => ⟨x.val, h, rfl⟩, fun ⟨m, hm, heq⟩ => heq ▸ hm⟩
        rw [himg, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          card_attach, Finset.card_range]
      have hsub : (Finset.univ.filter (fun x : Fin n => x.val < k)) \ L ⊆
          Finset.univ.filter (fun x : Fin n => f x ≠ g x) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
        have hxk := (mem_filter.mp hx1).2
        refine mem_filter.mpr ⟨mem_univ _, fun heq => hx2 ?_⟩
        exact mem_filter.mpr ⟨mem_univ _, hxk, heq⟩
      have hcard_le := card_le_card hsub
      have hLsub : L ⊆ Finset.univ.filter (fun x : Fin n => x.val < k) :=
        fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
      rw [card_sdiff_of_subset hLsub, hleft_card] at hcard_le
      rw [hammingDist]
      omega
    · have hR0 : R.card = 0 := by omega
      have hright_card : (Finset.univ.filter (fun x : Fin n => k ≤ x.val)).card = n - k := by
        have himg : Finset.univ.filter (fun x : Fin n => k ≤ x.val) =
            (Finset.Ico k n).attach.image
              (fun m => ⟨m.val, (Finset.mem_Ico.mp m.property).2⟩) := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
            Finset.mem_Ico, Fin.ext_iff]
          exact ⟨fun h => ⟨x.val, ⟨h, x.isLt⟩, rfl⟩, fun ⟨m, hm, heq⟩ => heq ▸ hm.1⟩
        rw [himg, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          card_attach, Nat.card_Ico]
      have hsub : Finset.univ.filter (fun x : Fin n => k ≤ x.val) ⊆
          Finset.univ.filter (fun x : Fin n => f x ≠ g x) := by
        intro x hx
        have hxk := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _, fun heq => ?_⟩
        have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, hxk, heq⟩
        have hpos := Finset.card_pos.mpr ⟨x, hxR⟩
        omega
      have hcard_le := card_le_card hsub
      rw [hright_card] at hcard_le
      rw [hammingDist]
      omega

/-! ### Oracle Query Algorithms and Property Testers -/

/-- Oracle specification for querying a real-valued function on `Fin n`. -/
abbrev funcSpec (n : ℕ) : Fin n → Type := fun _ => ℝ

/-- A deterministic (possibly adaptive) oracle query algorithm on `Fin n → ℝ` returning `Bool`. -/
abbrev DetAlgo (n : ℕ) : Type := Cslib.OracleComp (funcSpec n) Bool

/-- A randomized (possibly adaptive) oracle query algorithm on `Fin n → ℝ` returning `Bool`. -/
abbrev RandAlgo (n : ℕ) : Type := Cslib.ProbOracleComp (funcSpec n) Bool

/-- Evaluate a deterministic oracle algorithm `A` against a function `f : Fin n → ℝ`. -/
def detEval {n : ℕ} (A : DetAlgo n) (f : Fin n → ℝ) : Bool :=
  Cslib.OracleComp.interpret (m := Id) (fun q => f q) A

@[simp]
theorem detEval_pure {n : ℕ} (b : Bool) (f : Fin n → ℝ) :
    detEval (pure b : DetAlgo n) f = b := by
  rw [detEval, Cslib.OracleComp.interpret_pure]
  rfl

/-- Acceptance probability of a randomized oracle algorithm `T` on `f : Fin n → ℝ`. -/
noncomputable def acceptProb {n : ℕ} (T : RandAlgo n) (f : Fin n → ℝ) : ℝ :=
  (Cslib.Code.decodeLaw T f true).toReal

/-- Unfolding lemma for `acceptProb`. -/
theorem acceptProb_eq {n : ℕ} (T : RandAlgo n) (f : Fin n → ℝ) :
    acceptProb T f = (Cslib.Code.decodeLaw T f true).toReal := by
  rw [acceptProb]

theorem acceptProb_nonneg {n : ℕ} (T : RandAlgo n) (f : Fin n → ℝ) :
    0 ≤ acceptProb T f :=
  ENNReal.toReal_nonneg

theorem acceptProb_le_one {n : ℕ} (T : RandAlgo n) (f : Fin n → ℝ) :
    acceptProb T f ≤ 1 := by
  rw [acceptProb]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)

@[simp]
theorem acceptProb_pure {n : ℕ} (b : Bool) (f : Fin n → ℝ) :
    acceptProb (pure b : RandAlgo n) f = if b then 1 else 0 := by
  cases b <;> simp [acceptProb, Cslib.Code.decodeLaw_pure]

/-- Read a fixed list of `q` positions deterministically in `OracleComp`. -/
def detReadAll {n : ℕ} : {q : ℕ} → (Fin q → Fin n) →
    Cslib.OracleComp (funcSpec n) (Fin q → ℝ)
  | 0, _ => pure Fin.elim0
  | _ + 1, Q => do
    let a ← Cslib.OracleComp.query (spec := funcSpec n) (Q 0)
    let rest ← detReadAll (Fin.tail Q)
    pure (Fin.cons a rest)

/-- A deterministic nonadaptive algorithm making `q` fixed queries `Q` and applying `output`. -/
def detNonadaptive {n q : ℕ} (Q : Fin q → Fin n) (output : (Fin q → ℝ) → Bool) : DetAlgo n := do
  let ans ← detReadAll Q
  pure (output ans)

/-- A deterministic algorithm is nonadaptive with `q` queries if it has the form
`detNonadaptive Q output`. -/
def IsDetNonadaptive {n : ℕ} (A : DetAlgo n) (q : ℕ) : Prop :=
  ∃ (Q : Fin q → Fin n) (output : (Fin q → ℝ) → Bool), A = detNonadaptive Q output

/-- `detReadAll Q` makes at most `q` queries. -/
theorem isQueryBounded_detReadAll {n q : ℕ} (Q : Fin q → Fin n) :
    (detReadAll Q).IsQueryBounded q := by
  induction q with
  | zero => exact .pure _ 0
  | succ q ih =>
    exact ((Cslib.OracleComp.IsCostBounded.query (Q 0)).bind fun _ =>
      (ih (Fin.tail Q)).bind fun _ => .pure _ 0).mono (by omega)

/-- `detNonadaptive Q output` makes at most `q` queries. -/
theorem isQueryBounded_detNonadaptive {n q : ℕ} (Q : Fin q → Fin n)
    (output : (Fin q → ℝ) → Bool) : (detNonadaptive Q output).IsQueryBounded q := by
  simpa only [detNonadaptive, Nat.add_zero] using
    (isQueryBounded_detReadAll Q).bind fun _ => .pure _ 0

/-- Evaluating `detReadAll Q` against `f` yields `f ∘ Q`. -/
theorem interpret_detReadAll {n q : ℕ} (Q : Fin q → Fin n) (f : Fin n → ℝ) :
    Cslib.OracleComp.interpret (m := Id) (fun x => f x) (detReadAll Q) = f ∘ Q := by
  induction q with
  | zero =>
    funext i; exact i.elim0
  | succ q ih =>
    simp only [detReadAll, Cslib.OracleComp.interpret_bind, Cslib.OracleComp.interpret_query,
      Cslib.OracleComp.interpret_pure, ih]
    exact Fin.cons_self_tail (f ∘ Q)

/-- Evaluating `detNonadaptive Q output` against `f` equals `output (f ∘ Q)`. -/
theorem detEval_detNonadaptive {n q : ℕ} (Q : Fin q → Fin n) (output : (Fin q → ℝ) → Bool)
    (f : Fin n → ℝ) : detEval (detNonadaptive Q output) f = output (f ∘ Q) := by
  simp only [detEval, detNonadaptive, Cslib.OracleComp.interpret_bind, interpret_detReadAll,
    Cslib.OracleComp.interpret_pure]
  rfl

/-- Embed a deterministic oracle algorithm into `RandAlgo n` (making no random draws). -/
def DetAlgo.toRandAlgo {n : ℕ} (A : DetAlgo n) : RandAlgo n :=
  Cslib.OracleComp.interpret (fun q => Cslib.ProbOracleComp.query q) A

/-- Embedding a deterministic algorithm preserves query bounds. -/
theorem DetAlgo.isQueryBounded_toRandAlgo {n q : ℕ} {A : DetAlgo n}
    (hA : A.IsQueryBounded q) : A.toRandAlgo.IsQueryBounded q :=
  Cslib.OracleComp.IsQueryBounded.probOracleComp hA

/-- Acceptance probability of a lifted deterministic algorithm is `1` on acceptance and `0` on
rejection. -/
theorem DetAlgo.acceptProb_toRandAlgo {n : ℕ} (A : DetAlgo n) (f : Fin n → ℝ) :
    acceptProb A.toRandAlgo f = if detEval A f then 1 else 0 := by
  have hlaw : Cslib.Code.decodeLaw A.toRandAlgo f = PMF.pure (detEval A f) := by
    induction A using Cslib.OracleComp.induction with
    | pure b =>
      rw [DetAlgo.toRandAlgo, Cslib.OracleComp.interpret_pure, Cslib.Code.decodeLaw_pure,
        detEval_pure]
    | query_bind q cont ih =>
      have hstep : DetAlgo.toRandAlgo (PFunctor.FreeM.bind (Cslib.OracleComp.query q) cont) =
          Cslib.ProbOracleComp.query q >>= fun a => DetAlgo.toRandAlgo (cont a) := by
        rw [PFunctor.FreeM.bind_eq_bind, DetAlgo.toRandAlgo, Cslib.OracleComp.interpret_bind,
          Cslib.OracleComp.interpret_query]
        rfl
      have hdet : detEval (PFunctor.FreeM.bind (Cslib.OracleComp.query q) cont) f =
          detEval (cont (f q)) f := by
        rw [PFunctor.FreeM.bind_eq_bind, detEval, Cslib.OracleComp.interpret_bind,
          Cslib.OracleComp.interpret_query]
        rfl
      rw [hstep, hdet, Cslib.Code.decodeLaw_bind, Cslib.Code.decodeLaw_query, PMF.pure_bind]
      exact ih (f q)
  rw [acceptProb, hlaw]
  cases detEval A f <;> simp

/-- Read a fixed tuple of `q` positions inside `ProbOracleComp`. -/
def probReadAll {n : ℕ} : {q : ℕ} → (Fin q → Fin n) →
    Cslib.ProbOracleComp (funcSpec n) (Fin q → ℝ)
  | 0, _ => pure Fin.elim0
  | _ + 1, Q => do
    let a ← Cslib.ProbOracleComp.query (spec := funcSpec n) (Q 0)
    let rest ← probReadAll (Fin.tail Q)
    pure (Fin.cons a rest)

/-- Nonadaptive randomized algorithm: draws `r ← coins`, queries all `q` positions `Q r`, and
outputs `output r` of the answers. -/
def nonadaptiveAlgo {n q : ℕ} {R : Type} (coins : Cslib.ProbComp R) (Q : R → Fin q → Fin n)
    (output : R → (Fin q → ℝ) → Bool) : RandAlgo n := do
  let r ← Cslib.ProbOracleComp.sample coins
  let ans ← probReadAll (Q r)
  pure (output r ans)

/-- `probReadAll Q` makes at most `q` queries. -/
theorem isQueryBounded_probReadAll {n q : ℕ} (Q : Fin q → Fin n) :
    (probReadAll Q).IsQueryBounded q := by
  induction q with
  | zero => exact .pure _ 0
  | succ q ih =>
    exact ((Cslib.ProbOracleComp.IsQueryBounded.query (Q 0)).bind fun _ =>
      (ih (Fin.tail Q)).bind fun _ => .pure _ 0).mono (by omega)

/-- `nonadaptiveAlgo coins Q output` makes at most `q` queries. -/
theorem isQueryBounded_nonadaptiveAlgo {n q : ℕ} {R : Type} (coins : Cslib.ProbComp R)
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) :
    (nonadaptiveAlgo coins Q output).IsQueryBounded q := by
  simpa only [nonadaptiveAlgo, Nat.zero_add, Nat.add_zero] using
    (Cslib.ProbOracleComp.IsQueryBounded.sample (spec := funcSpec n) coins).bind fun r =>
      (isQueryBounded_probReadAll (Q r)).bind fun _ => .pure _ 0

/-- Output law of `probReadAll Q` against `f` is the point mass at `f ∘ Q`. -/
theorem decodeLaw_probReadAll {n q : ℕ} (Q : Fin q → Fin n) (f : Fin n → ℝ) :
    Cslib.Code.decodeLaw (probReadAll Q) f = PMF.pure (f ∘ Q) := by
  induction q with
  | zero =>
    rw [probReadAll, Cslib.Code.decodeLaw_pure]
    congr 1 with k : 1
    exact k.elim0
  | succ q ih =>
    simp only [probReadAll, Cslib.Code.decodeLaw_bind, Cslib.Code.decodeLaw_query, PMF.pure_bind,
      ih, Cslib.Code.decodeLaw_pure]
    congr 1
    exact Fin.cons_self_tail (f ∘ Q)

/-- Output law of `nonadaptiveAlgo coins Q output` against `f`. -/
theorem decodeLaw_nonadaptiveAlgo {n q : ℕ} {R : Type} (coins : Cslib.ProbComp R)
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) (f : Fin n → ℝ) :
    Cslib.Code.decodeLaw (nonadaptiveAlgo coins Q output) f =
      (Cslib.ProbComp.eval coins).map (fun r => output r (f ∘ Q r)) := by
  simp only [nonadaptiveAlgo, Cslib.Code.decodeLaw_bind, Cslib.Code.decodeLaw_sample,
    decodeLaw_probReadAll, PMF.pure_bind, Cslib.Code.decodeLaw_pure]
  rfl

/-- Queries of `probReadAll Q` satisfy `p` whenever every `Q i` satisfies `p`. -/
theorem queriesSatisfy_probReadAll {n q : ℕ} {p : Fin n → Prop} {Q : Fin q → Fin n}
    (hQ : ∀ i, p (Q i)) : (probReadAll Q).QueriesSatisfy p := by
  induction q with
  | zero => exact .pure _
  | succ q ih =>
    refine (Cslib.ProbOracleComp.QueriesSatisfy.query (hQ 0)).bind fun _ => ?_
    refine (ih fun i => hQ i.succ).bind fun _ => .pure _

/-- Queries of `nonadaptiveAlgo coins Q output` satisfy `p` whenever every `Q r i` does. -/
theorem queriesSatisfy_nonadaptiveAlgo {n q : ℕ} {R : Type} {p : Fin n → Prop}
    (coins : Cslib.ProbComp R) (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool)
    (hQ : ∀ r i, p (Q r i)) :
    (nonadaptiveAlgo coins Q output).QueriesSatisfy p := by
  refine (Cslib.ProbOracleComp.QueriesSatisfy.sample coins).bind fun r => ?_
  refine (queriesSatisfy_probReadAll (hQ r)).bind fun _ => .pure _

/-- A randomized algorithm is nonadaptive with `q` queries if it draws private coins `r`, chooses
all `q` queries `Q r` before reading any answer, and computes `output r` from the answers. -/
def IsNonadaptive {n : ℕ} (T : RandAlgo n) (q : ℕ) : Prop :=
  ∃ (R : Type) (coins : Cslib.ProbComp R) (Q : R → Fin q → Fin n)
    (output : R → (Fin q → ℝ) → Bool),
    T = nonadaptiveAlgo coins Q output

/-- Every nonadaptive randomized algorithm with `q` queries is `q`-query bounded. -/
theorem IsNonadaptive.isQueryBounded {n q : ℕ} {T : RandAlgo n} (hT : IsNonadaptive T q) :
    T.IsQueryBounded q := by
  obtain ⟨_, coins, Q, output, rfl⟩ := hT
  exact isQueryBounded_nonadaptiveAlgo coins Q output

/-- Every deterministic nonadaptive algorithm embeds as a nonadaptive randomized algorithm. -/
theorem isNonadaptive_detNonadaptive {n q : ℕ} (Q : Fin q → Fin n)
    (output : (Fin q → ℝ) → Bool) :
    IsNonadaptive (detNonadaptive Q output).toRandAlgo q := by
  refine ⟨Unit, pure (), fun _ => Q, fun _ => output, ?_⟩
  have hread : ∀ {m : ℕ} (Q' : Fin m → Fin n),
      Cslib.OracleComp.interpret (fun x => Cslib.ProbOracleComp.query x) (detReadAll Q') =
        probReadAll Q' := by
    intro m Q'
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [detReadAll, probReadAll, Cslib.OracleComp.interpret_bind,
        Cslib.OracleComp.interpret_query, Cslib.OracleComp.interpret_pure, ih]
  simp only [DetAlgo.toRandAlgo, detNonadaptive, nonadaptiveAlgo,
    Cslib.OracleComp.interpret_bind, Cslib.OracleComp.interpret_pure, hread,
    Cslib.ProbOracleComp.sample_pure, pure_bind]

/-- Draw `k` independent samples from `coins : ProbComp R` as a tuple `Fin k → R`. -/
def sampleTuple {R : Type} (coins : Cslib.ProbComp R) : (k : ℕ) → Cslib.ProbComp (Fin k → R)
  | 0 => pure Fin.elim0
  | k + 1 => do
    let r ← coins
    let rest ← sampleTuple coins k
    pure (Fin.cons r rest)

/-- Nonadaptive `k`-fold independent repetition of a `q`-query nonadaptive test: draws `k`
independent random seeds, queries all `k * q` positions at once, and accepts iff all `k` trials
accept. -/
def repeatNonadaptive {n q : ℕ} {R : Type} (k : ℕ) (coins : Cslib.ProbComp R)
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) : RandAlgo n :=
  nonadaptiveAlgo (sampleTuple coins k)
    (fun rs idx =>
      let ij := finProdFinEquiv.symm idx
      Q (rs ij.1) ij.2)
    (fun rs ans =>
      decide (∀ i : Fin k, output (rs i) (fun j => ans (finProdFinEquiv (i, j)))))

/-- `repeatNonadaptive` is nonadaptive with `k * q` queries. -/
theorem isNonadaptive_repeatNonadaptive {n q : ℕ} {R : Type} (k : ℕ) (coins : Cslib.ProbComp R)
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) :
    IsNonadaptive (repeatNonadaptive k coins Q output) (k * q) :=
  ⟨Fin k → R, sampleTuple coins k, _, _, rfl⟩

/-- Nonadaptive `k`-fold independent repetition raises the acceptance probability to the `k`-th
power. -/
theorem acceptProb_repeatNonadaptive {n q : ℕ} {R : Type} (k : ℕ) (coins : Cslib.ProbComp R)
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) (f : Fin n → ℝ) :
    acceptProb (repeatNonadaptive k coins Q output) f =
      acceptProb (nonadaptiveAlgo coins Q output) f ^ k := by
  let p : R → Bool := fun r => output r (f ∘ Q r)
  let P : (m : ℕ) → (Fin m → R) → Bool := fun m rs => decide (∀ i : Fin m, p (rs i) = true)
  have hlaw_rep : ∀ m : ℕ,
      Cslib.Code.decodeLaw (repeatNonadaptive m coins Q output) f =
        (Cslib.ProbComp.eval (sampleTuple coins m)).map (P m) := by
    intro m
    rw [repeatNonadaptive, decodeLaw_nonadaptiveAlgo]
    congr 1 with rs
    simp only [P, p, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  have hlaw_one :
      Cslib.Code.decodeLaw (nonadaptiveAlgo coins Q output) f =
        (Cslib.ProbComp.eval coins).map p :=
    decodeLaw_nonadaptiveAlgo coins Q output f
  have htsum : ∀ m : ℕ,
      ((Cslib.ProbComp.eval (sampleTuple coins m)).map (P m)) true =
        ((Cslib.ProbComp.eval coins).map p true) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [sampleTuple, Cslib.ProbComp.eval_pure, pow_zero, PMF.map_apply]
      rw [tsum_eq_single Fin.elim0 (fun y hy => absurd (Subsingleton.elim y _) hy)]
      simp [P, PMF.pure_apply]
    | succ m ih =>
      rw [pow_succ', ← ih]
      simp only [sampleTuple, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure, PMF.map_bind,
        PMF.bind_apply]
      have hmap_apply : ∀ {α : Type} (μ : PMF α) (g : α → Bool),
          (PMF.map g μ) true = ∑' a : α, μ a * if true = g a then 1 else 0 := by
        intro α μ g
        rw [PMF.map_apply]
        refine tsum_congr fun a => ?_
        by_cases h : true = g a <;> simp [h]
      rw [hmap_apply (Cslib.ProbComp.eval coins) p,
        hmap_apply (Cslib.ProbComp.eval (sampleTuple coins m)) (P m), ← ENNReal.tsum_mul_right]
      refine tsum_congr fun r => ?_
      rw [mul_assoc]
      congr 1
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun rs => ?_
      have hpure_map : (PMF.map (P (m + 1)) (PMF.pure (Fin.cons r rs))) true =
          if true = P (m + 1) (Fin.cons r rs) then 1 else 0 := by
        rw [PMF.map_apply,
          tsum_eq_single (Fin.cons r rs) (fun y hy => by simp [PMF.pure_apply, hy])]
        simp [PMF.pure_apply]
      rw [hpure_map]
      have hdec : (true = P (m + 1) (Fin.cons r rs)) ↔ (true = p r ∧ true = P m rs) := by
        simp only [P, eq_comm (a := true), decide_eq_true_eq, Fin.forall_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
      by_cases hr : true = p r <;> by_cases hrs : true = P m rs
      · rw [ite_eq_left (hdec.mpr ⟨hr, hrs⟩), ite_eq_left hr, ite_eq_left hrs, one_mul]
      · rw [ite_eq_right (fun h => hrs (hdec.mp h).2), ite_eq_left hr, ite_eq_right hrs,
          mul_zero, one_mul]
      · rw [ite_eq_right (fun h => hr (hdec.mp h).1), ite_eq_right hr, ite_eq_left hrs,
          mul_zero, zero_mul]
      · rw [ite_eq_right (fun h => hr (hdec.mp h).1), ite_eq_right hr, ite_eq_right hrs,
          mul_zero, zero_mul]
  rw [acceptProb, acceptProb, hlaw_rep k, hlaw_one, htsum k, ENNReal.toReal_pow]

/-- A basic `ε`-tester for convexity on a subdomain `B ⊆ Fin n` (`main.tex:155-157, 483-486`):
queries only points in `B`, makes at most `q` queries, accepts every convex function on `B` with
probability `1`, and rejects every `ε`-far function on `B` with probability at least `ε`. -/
structure IsBasicTesterOn {n : ℕ} (B : Finset (Fin n)) (T : RandAlgo n)
    (ε : ℝ) (q : ℕ) : Prop where
  /-- Every execution asks at most `q` queries. -/
  queryBounded : T.IsQueryBounded q
  /-- Every query lies in the subdomain `B`. -/
  queriesInB : T.QueriesSatisfy (· ∈ B)
  /-- Perfect completeness on functions convex on `B`. -/
  accept : ∀ f : Fin n → ℝ, IsConvexOn B f → acceptProb T f = 1
  /-- Basic soundness: functions `ε`-far from convex on `B` are rejected with prob `≥ ε`. -/
  reject : ∀ f : Fin n → ℝ, IsFarFromConvexOn B f ε → acceptProb T f ≤ 1 - ε

/-- A randomized (possibly 2-sided, adaptive) `ε`-tester for convexity of functions on `Fin n`
having at most `s` distinct discrete derivatives (`main.tex:61-62, 106-108`). -/
structure IsConvexityTester {n : ℕ} (T : RandAlgo n) (s : ℕ) (ε : ℝ) (q : ℕ) : Prop where
  /-- Every execution asks at most `q` queries. -/
  queryBounded : T.IsQueryBounded q
  /-- Completeness: convex functions with `≤ s` derivatives are accepted with prob `≥ 2/3`. -/
  accept : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsConvex f → (2 : ℝ) / 3 ≤ acceptProb T f
  /-- Soundness: `ε`-far functions with `≤ s` derivatives are accepted with prob `≤ 1/3`. -/
  reject : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsFarFromConvex f ε → acceptProb T f ≤ 1 / 3

/-- A 1-sided error `ε`-tester for convexity of functions on `Fin n` having at most `s` distinct
discrete derivatives (`main.tex:100-102`). -/
structure IsOneSidedConvexityTester {n : ℕ} (T : RandAlgo n) (s : ℕ) (ε : ℝ) (q : ℕ) : Prop where
  /-- Every execution asks at most `q` queries. -/
  queryBounded : T.IsQueryBounded q
  /-- Perfect completeness: convex functions with `≤ s` derivatives are accepted with prob `1`. -/
  accept : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsConvex f → acceptProb T f = 1
  /-- Soundness: `ε`-far functions with `≤ s` derivatives are accepted with prob `≤ 1/3`. -/
  reject : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsFarFromConvex f ε → acceptProb T f ≤ 1 / 3

/-- Every 1-sided convexity tester is in particular a convexity tester. -/
theorem IsOneSidedConvexityTester.toConvexityTester {n s q : ℕ} {T : RandAlgo n} {ε : ℝ}
    (hT : IsOneSidedConvexityTester T s ε q) : IsConvexityTester T s ε q where
  queryBounded := hT.queryBounded
  accept f hs hcv := by rw [hT.accept f hs hcv]; norm_num
  reject := hT.reject

/-- A deterministic 1-sided error `ε`-tester for convexity of functions on `Fin n` having at most
`s` distinct discrete derivatives (`main.tex:94-96`). -/
structure IsDetOneSidedConvexityTester {n : ℕ} (A : DetAlgo n) (s : ℕ) (ε : ℝ) (q : ℕ) : Prop where
  /-- Every execution asks at most `q` queries. -/
  queryBounded : A.IsQueryBounded q
  /-- Accepts every convex function with `≤ s` discrete derivatives. -/
  accept : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsConvex f → detEval A f = true
  /-- Rejects every `ε`-far function with `≤ s` discrete derivatives. -/
  reject : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsFarFromConvex f ε → detEval A f = false

/-- Every deterministic 1-sided convexity tester embeds as a randomized 1-sided convexity tester. -/
theorem IsDetOneSidedConvexityTester.toOneSidedConvexityTester {n s q : ℕ} {A : DetAlgo n} {ε : ℝ}
    (hA : IsDetOneSidedConvexityTester A s ε q) :
    IsOneSidedConvexityTester A.toRandAlgo s ε q where
  queryBounded := A.isQueryBounded_toRandAlgo hA.queryBounded
  accept f hs hcv := by rw [A.acceptProb_toRandAlgo, hA.accept f hs hcv]; simp
  reject f hs hfar := by rw [A.acceptProb_toRandAlgo, hA.reject f hs hfar]; norm_num

/-- A deterministic algorithm that exactly decides convexity of functions on `Fin n` having at
most `s` distinct discrete derivatives (`main.tex:86-88`). -/
structure IsDetConvexityDecider {n : ℕ} (A : DetAlgo n) (s : ℕ) (q : ℕ) : Prop where
  /-- Every execution asks at most `q` queries. -/
  queryBounded : A.IsQueryBounded q
  /-- Accepts `f` if and only if `f` is convex, for all `f` with `≤ s` discrete derivatives. -/
  decides : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → (detEval A f = true ↔ IsConvex f)

/-- Nonadaptive amplification: repeating a perfectly complete `q`-query nonadaptive test with
rejection probability at least `δ` for `k` independent rounds with `2 ≤ δ * k` yields a
nonadaptive 1-sided error convexity tester with `k * q` queries. -/
theorem isOneSidedConvexityTester_repeatNonadaptive {n s q k : ℕ} {R : Type}
    {coins : Cslib.ProbComp R} {Q : R → Fin q → Fin n} {output : R → (Fin q → ℝ) → Bool}
    {ε δ : ℝ}
    (hacc : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsConvex f →
      acceptProb (nonadaptiveAlgo coins Q output) f = 1)
    (hrej : ∀ f : Fin n → ℝ, HasAtMostDerivs f s → IsFarFromConvex f ε →
      acceptProb (nonadaptiveAlgo coins Q output) f ≤ 1 - δ)
    (hk : 2 ≤ δ * k) :
    IsOneSidedConvexityTester (repeatNonadaptive k coins Q output) s ε (k * q) where
  queryBounded := (isNonadaptive_repeatNonadaptive k coins Q output).isQueryBounded
  accept f hs hcv := by
    rw [acceptProb_repeatNonadaptive, hacc f hs hcv, one_pow]
  reject f hs hfar := by
    rw [acceptProb_repeatNonadaptive]
    exact Real.pow_le_one_third (acceptProb_nonneg _ f) (hrej f hs hfar) hk

/-- Cardinality of `{k : Fin m | a ≤ k.val ∧ k.val < b}` for `b ≤ m`. -/
theorem card_filter_Ico_fin {m a b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter (fun k : Fin m => a ≤ k.val ∧ k.val < b)).card = b - a := by
  have himg : Finset.univ.filter (fun k : Fin m => a ≤ k.val ∧ k.val < b) =
      (Finset.Ico a b).attach.image
        (fun u => ⟨u.val, by have := (Finset.mem_Ico.mp u.property).2; omega⟩) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
      Finset.mem_Ico, Fin.ext_iff]
    exact ⟨fun h => ⟨k.val, h, rfl⟩, fun ⟨u, hu, heq⟩ => heq ▸ hu⟩
  rw [himg, card_image_of_injective _ (fun u v h => Subtype.ext (congrArg Fin.val h)),
    card_attach, Nat.card_Ico]

/-- Cardinality of `{k : Fin m | k.val < b}` for `b ≤ m`. -/
theorem card_filter_lt_fin {m b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter (fun k : Fin m => k.val < b)).card = b := by
  have h := card_filter_Ico_fin (m := m) (a := 0) hb
  simpa only [Nat.zero_le, true_and, Nat.sub_zero] using h

/-! ### Public Semantic API Lemmas -/

/-- Evaluation of the discrete derivative `discreteDeriv f i`. -/
theorem discreteDeriv_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin (n - 1)) :
    discreteDeriv f i = f ⟨i.val + 1, by omega⟩ - f ⟨i.val, by omega⟩ := by
  rw [discreteDeriv]

/-- Characterization of `numDiscreteDerivs` as the cardinality of the image of `discreteDeriv`. -/
theorem numDiscreteDerivs_eq_card_image {n : ℕ} [DecidableEq ℝ] (f : Fin n → ℝ) :
    numDiscreteDerivs f = (Finset.univ.image (discreteDeriv f)).card := by
  unfold numDiscreteDerivs
  convert rfl

/-- Characterization of `HasAtMostDerivs`. -/
theorem hasAtMostDerivs_iff {n : ℕ} {f : Fin n → ℝ} {s : ℕ} :
    HasAtMostDerivs f s ↔ numDiscreteDerivs f ≤ s := Iff.rfl

/-- If every discrete derivative of `f` lies in a finite set `S` of size `≤ s`, then `f` has at
most `s` distinct discrete derivatives. -/
theorem hasAtMostDerivs_of_forall_mem {n s : ℕ} {f : Fin n → ℝ} {S : Finset ℝ}
    (hmem : ∀ i : Fin (n - 1), discreteDeriv f i ∈ S) (hcard : S.card ≤ s) :
    HasAtMostDerivs f s := by
  classical
  rw [hasAtMostDerivs_iff, numDiscreteDerivs_eq_card_image]
  have hsub : Finset.univ.image (discreteDeriv f) ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hmem i
  exact (card_le_card hsub).trans hcard

/-- Characterization of `IsConvex` as `IsConvexOn Finset.univ`. -/
theorem isConvex_iff {n : ℕ} {f : Fin n → ℝ} :
    IsConvex f ↔ IsConvexOn Finset.univ f := Iff.rfl

/-- Cross-multiplied characterization of `IsConvex`. -/
theorem isConvex_iff_mul {n : ℕ} {f : Fin n → ℝ} :
    IsConvex f ↔
      ∀ x y z : Fin n, x < y → y < z →
        (f y - f x) * ((z.val : ℝ) - y.val) ≤ (f z - f y) * ((y.val : ℝ) - x.val) := by
  rw [isConvex_iff, isConvexOn_iff_mul]
  simp only [mem_univ, forall_true_left]

/-- Every affine function on `Fin n` is convex. -/
theorem isConvex_affine {n : ℕ} (a b : ℝ) : IsConvex (fun x : Fin n => a + b * (x.val : ℝ)) :=
  isConvexOn_affine Finset.univ a b

/-- Every constant function on `Fin n` is convex. -/
theorem isConvex_const {n : ℕ} (c : ℝ) : IsConvex (fun _ : Fin n => c) := by
  simpa only [zero_mul, add_zero] using isConvex_affine (n := n) c 0

/-- Stepping `detEval` through a single oracle query. -/
theorem detEval_query_bind {n : ℕ} (q : Fin n) (cont : ℝ → DetAlgo n) (f : Fin n → ℝ) :
    detEval (Cslib.OracleComp.query (spec := funcSpec n) q >>= cont) f =
      detEval (cont (f q)) f := by
  rw [detEval, Cslib.OracleComp.interpret_bind, Cslib.OracleComp.interpret_query]
  rfl

/-- Characterization of `pointOrder B x`. -/
theorem pointOrder_eq {n : ℕ} (B : Finset (Fin n)) (x : Fin n) :
    pointOrder B x = (B.filter (· ≤ x)).card := by
  rw [pointOrder]

/-- Characterization of `IsFarFromConvexOn`. -/
theorem isFarFromConvexOn_iff {n : ℕ} {B : Finset (Fin n)} {f : Fin n → ℝ} {ε : ℝ} :
    IsFarFromConvexOn B f ε ↔
      ∀ g : Fin n → ℝ, IsConvexOn B g →
        ε * (B.card : ℝ) ≤ ((B.filter fun x => f x ≠ g x).card : ℝ) := Iff.rfl

/-- Characterization of `IsDetNonadaptive`. -/
theorem isDetNonadaptive_iff {n q : ℕ} {A : DetAlgo n} :
    IsDetNonadaptive A q ↔
      ∃ (Q : Fin q → Fin n) (output : (Fin q → ℝ) → Bool), A = detNonadaptive Q output :=
  Iff.rfl

/-- Every `detNonadaptive Q output` satisfies `IsDetNonadaptive _ q`. -/
theorem isDetNonadaptive_detNonadaptive {n q : ℕ} (Q : Fin q → Fin n)
    (output : (Fin q → ℝ) → Bool) : IsDetNonadaptive (detNonadaptive Q output) q :=
  ⟨Q, output, rfl⟩

/-- Characterization of `IsNonadaptive`. -/
theorem isNonadaptive_iff {n q : ℕ} {T : RandAlgo n} :
    IsNonadaptive T q ↔
      ∃ (R : Type) (coins : Cslib.ProbComp R) (Q : R → Fin q → Fin n)
        (output : R → (Fin q → ℝ) → Bool), T = nonadaptiveAlgo coins Q output :=
  Iff.rfl

/-- Every `nonadaptiveAlgo coins Q output` satisfies `IsNonadaptive _ q`. -/
theorem isNonadaptive_nonadaptiveAlgo {n q : ℕ} {R : Type} (coins : Cslib.ProbComp R)
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) :
    IsNonadaptive (nonadaptiveAlgo coins Q output) q :=
  ⟨R, coins, Q, output, rfl⟩

/-- A constant `pure b` algorithm is nonadaptive with `0` queries. -/
theorem isNonadaptive_pure {n : ℕ} (b : Bool) : IsNonadaptive (pure b : RandAlgo n) 0 := by
  refine ⟨Unit, pure (), fun _ => Fin.elim0, fun _ _ => b, ?_⟩
  simp [nonadaptiveAlgo, probReadAll, Cslib.ProbOracleComp.sample_pure]

/-- Acceptance probability of a `nonadaptiveAlgo` program. -/
theorem acceptProb_nonadaptiveAlgo {n q : ℕ} {R : Type} (coins : Cslib.ProbComp R)
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) (f : Fin n → ℝ) :
    acceptProb (nonadaptiveAlgo coins Q output) f =
      ((Cslib.ProbComp.eval coins).map (fun r => output r (f ∘ Q r)) true).toReal := by
  rw [acceptProb, decodeLaw_nonadaptiveAlgo]

/-- Acceptance probability of a `nonadaptiveAlgo` program with uniform random seed `r : R` equals
the fraction of seeds on which `output r (f ∘ Q r) = true`. -/
theorem acceptProb_nonadaptiveAlgo_uniform {n q : ℕ} {R : Type} [Fintype R] [Nonempty R]
    (Q : R → Fin q → Fin n) (output : R → (Fin q → ℝ) → Bool) (f : Fin n → ℝ) :
    acceptProb (nonadaptiveAlgo (Cslib.ProbComp.uniform R) Q output) f =
      ((Finset.univ.filter (fun r : R => output r (f ∘ Q r) = true)).card : ℝ) /
        (Fintype.card R : ℝ) := by
  rw [acceptProb_nonadaptiveAlgo, Cslib.ProbComp.eval_uniform,
    Cslib.Probability.PMF.uniformOfFintype_map_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end Papers.arxiv_2110_13012
