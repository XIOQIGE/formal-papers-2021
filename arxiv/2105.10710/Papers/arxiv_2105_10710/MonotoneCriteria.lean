module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import «Papers».arxiv_2105_10710.Majorization
import «Papers».arxiv_2105_10710.MajorizationDecomposition

/-!
# Multiplicative and Additive Monotonicity Criteria on the Majorization Poset

This file formalizes Theorem A / Theorem 2.3 and Theorem B / Theorem 2.4
of Addea Gupta, *Diophantus Equations and Partially Ordered Sets*
(`arXiv:2105.10710`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_10710.PosSeq.evalProd`: product `f(a₁) ⋯ f(aₙ)` along a sequence `a`.
* `Papers.arxiv_2105_10710.PosSeq.evalSum`: sum `f(a₁) + ⋯ + f(aₙ)` along a sequence `a`.
* `Papers.arxiv_2105_10710.prod_ge_of_majorizes_of_strictMono_ratio` and
  `Papers.arxiv_2105_10710.prod_eq_iff_of_majorizes_of_strictMono_ratio`:
  Theorem A / Theorem 2.3 (strictly increasing ratio case).
* `Papers.arxiv_2105_10710.prod_le_of_majorizes_of_strictAnti_ratio` and
  `Papers.arxiv_2105_10710.prod_eq_iff_of_majorizes_of_strictAnti_ratio`:
  Theorem A / Theorem 2.3 (strictly decreasing ratio case).
* `Papers.arxiv_2105_10710.sum_ge_of_majorizes_of_strictMono_diff` and
  `Papers.arxiv_2105_10710.sum_eq_iff_of_majorizes_of_strictMono_diff`:
  Theorem B / Theorem 2.4 (strictly increasing difference case).
* `Papers.arxiv_2105_10710.sum_le_of_majorizes_of_strictAnti_diff` and
  `Papers.arxiv_2105_10710.sum_eq_iff_of_majorizes_of_strictAnti_diff`:
  Theorem B / Theorem 2.4 (strictly decreasing difference case).
* `Papers.arxiv_2105_10710.monotoneCriteria_nonvacuous` and
  `Papers.arxiv_2105_10710.monotoneCriteria_weakSum_nonvacuous`: joint-hypothesis non-vacuity
  witnesses (equal-sum and weak-sum cases).

## Source correspondence

* Section 1 (`Project.tex`, lines 80–85) and Section 2, Theorem 2.3
  (`Project.tex`, lines 178–201): `prod_ge_of_majorizes_of_strictMono_ratio` and companions.
* Section 1 (`Project.tex`, lines 93–98) and Section 2, Theorem 2.4
  (`Project.tex`, lines 203–216): `sum_ge_of_majorizes_of_strictMono_diff` and companions.

## Source notes

In `Project.tex` (lines 178–212), the statements of Theorems 2.3 and 2.4 rely on two ambient
hypotheses that we record explicitly here (with concrete examples in
`Papers/arxiv_2105_10710/Errata.lean` and `Papers/arxiv_2105_10710/README.md` under
`## Formalization Notes`):
1. Both sequences `(a₁, …, aₙ)` and `(b₁, …, bₖ)` are non-increasing (`IsNonIncreasing`).
2. Because Section 1 defines `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` with weak sum inequality
   `a₁ + ⋯ + aₙ ≥ b₁ + ⋯ + bₖ` rather than equality, the case `n = k` with `a.sum > b.sum` and
   `bₖ = 1` (e.g. `[2, 2] ≻ [2, 1]`) requires either equal total sum (`a.sum = b.sum`) or
   monotonicity between `1` and `2`: `f 1 ≤ f 2` for the inequality and `f 1 < f 2` for strict
   equality characterization in the increasing-ratio / increasing-difference cases, and
   `f 2 ≤ f 1` / `f 2 < f 1` in the decreasing-ratio / decreasing-difference cases. Each theorem
   below is stated in a unified form covering both equal-sum and weak-majorization cases.
-/

public section

namespace Papers.arxiv_2105_10710

namespace PosSeq

/-- Evaluate the product `f(a₁) ⋯ f(aₙ)` along a sequence `a` of positive integers. -/
@[expose, nolint defsWithUnderscore]
def evalProd (f : ℕ → ℝ) (a : PosSeq) : ℝ :=
  (a.toList.map fun x : ℕ+ ↦ f (x : ℕ)).prod

theorem evalProd_def (f : ℕ → ℝ) (a : PosSeq) :
    a.evalProd f = (a.toList.map fun x : ℕ+ ↦ f (x : ℕ)).prod := rfl

@[simp]
theorem evalProd_nil (f : ℕ → ℝ) : (ofList []).evalProd f = 1 := rfl

@[simp]
theorem evalProd_cons (f : ℕ → ℝ) (x : ℕ+) (l : List ℕ+) :
    (ofList (x :: l)).evalProd f = f (x : ℕ) * (ofList l).evalProd f := by
  simp [evalProd]

theorem evalProd_append (f : ℕ → ℝ) (l₁ l₂ : List ℕ+) :
    (ofList (l₁ ++ l₂)).evalProd f = (ofList l₁).evalProd f * (ofList l₂).evalProd f := by
  simp [evalProd, List.map_append, List.prod_append]

theorem evalProd_pos {f : ℕ → ℝ} (hf : ∀ x : ℕ, 0 < f x) (a : PosSeq) :
    0 < a.evalProd f := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [evalProd_cons]
    exact mul_pos (hf (x : ℕ)) ih

theorem evalProd_inv {f : ℕ → ℝ} (a : PosSeq) :
    a.evalProd (fun x ↦ (f x)⁻¹) = (a.evalProd f)⁻¹ := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [evalProd_cons, ih, mul_inv]

/-- Evaluate the sum `f(a₁) + ⋯ + f(aₙ)` along a sequence `a` of positive integers. -/
@[expose, nolint defsWithUnderscore]
def evalSum (f : ℕ → ℝ) (a : PosSeq) : ℝ :=
  (a.toList.map fun x : ℕ+ ↦ f (x : ℕ)).sum

theorem evalSum_def (f : ℕ → ℝ) (a : PosSeq) :
    a.evalSum f = (a.toList.map fun x : ℕ+ ↦ f (x : ℕ)).sum := rfl

@[simp]
theorem evalSum_nil (f : ℕ → ℝ) : (ofList []).evalSum f = 0 := rfl

@[simp]
theorem evalSum_cons (f : ℕ → ℝ) (x : ℕ+) (l : List ℕ+) :
    (ofList (x :: l)).evalSum f = f (x : ℕ) + (ofList l).evalSum f := by
  simp [evalSum]

theorem evalSum_append (f : ℕ → ℝ) (l₁ l₂ : List ℕ+) :
    (ofList (l₁ ++ l₂)).evalSum f = (ofList l₁).evalSum f + (ofList l₂).evalSum f := by
  simp [evalSum, List.map_append, List.sum_append]

theorem evalProd_exp (f : ℕ → ℝ) (a : PosSeq) :
    a.evalProd (fun x ↦ Real.exp (f x)) = Real.exp (a.evalSum f) := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [evalProd_cons, evalSum_cons, Real.exp_add, ih]

theorem evalSum_neg (f : ℕ → ℝ) (a : PosSeq) :
    a.evalSum (fun x ↦ -f x) = -a.evalSum f := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [evalSum_cons, ih]
    ring

end PosSeq

/-! ### Theorem A / Theorem 2.3 -/

private theorem sum_replace_lastMax_aux (p₁ p₂ : List ℕ+) (x : ℕ+) (hx : 2 ≤ (x : ℕ)) :
    (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂)).sum + 1 =
      (PosSeq.ofList (p₁ ++ x :: p₂)).sum := by
  let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
  change (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = (PosSeq.ofList (p₁ ++ x :: p₂)).sum
  simp only [PosSeq.sum_append, PosSeq.sum_cons]
  have hx' : (x' : ℕ) = (x : ℕ) - 1 := rfl
  omega

private theorem sum_replace_last_aux (l : List ℕ+) (y : ℕ+) (hy : 2 ≤ (y : ℕ)) :
    (PosSeq.ofList (l ++ [⟨(y : ℕ) - 1, by omega⟩])).sum + 1 =
      (PosSeq.ofList (l ++ [y])).sum := by
  simpa using sum_replace_lastMax_aux l [] y hy

private theorem prod_ge_of_majorizes_of_strictMono_ratio_aux
    {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ x : ℕ, 0 < f x)
    (hmono : StrictMono fun x : ℕ ↦ f (x + 1) / f x) :
    ∀ (m : ℕ) {a b : PosSeq}, a.sum + b.sum = m →
      a.IsNonIncreasing → b.IsNonIncreasing → Majorizes a b →
      (a.sum = b.sum ∨ f 1 ≤ f 2) →
      b.evalProd f ≤ a.evalProd f := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hm ha hb hab hside
    by_cases hne : a = b
    · rw [hne]
    rcases majorizationStep_of_ne ha hb hab hne with
      ⟨a₁, a₂, b₁, b₂, ha_eq, hb_eq, ha₁, ha₂, hb₁, hb₂, hab₁, hab₂, hs₁, hs₂, _⟩
      | ⟨p₁, p₂, b', x, y, hx, hy, hyx, ha_eq, hb_eq, ha', hb', hab'⟩
      | ⟨p₁, p₂, b', x, hx, ha_eq, hb_eq, ha', hb', hab'⟩
      | ⟨p₁, p₂, x, hx, ha_eq, ha', hab'⟩
    · have hsum_split : a.sum = b.sum → a₁.sum = b₁.sum ∧ a₂.sum = b₂.sum := fun hsum ↦ by
        have ha_sp : a.sum = a₁.sum + a₂.sum := by rw [ha_eq, PosSeq.sum_append]
        have hb_sp : b.sum = b₁.sum + b₂.sum := by rw [hb_eq, PosSeq.sum_append]
        have h1 := ((majorizes_def _ _).mp hab₁).2.2
        have h2 := ((majorizes_def _ _).mp hab₂).2.2
        omega
      have hside₁ : a₁.sum = b₁.sum ∨ f 1 ≤ f 2 := hside.imp (fun h ↦ (hsum_split h).1) id
      have hside₂ : a₂.sum = b₂.sum ∨ f 1 ≤ f 2 := hside.imp (fun h ↦ (hsum_split h).2) id
      have hle₁ : b₁.evalProd f ≤ a₁.evalProd f := ih _ (hm ▸ hs₁) rfl ha₁ hb₁ hab₁ hside₁
      have hle₂ : b₂.evalProd f ≤ a₂.evalProd f := ih _ (hm ▸ hs₂) rfl ha₂ hb₂ hab₂ hside₂
      rw [ha_eq, hb_eq, PosSeq.evalProd_append, PosSeq.evalProd_append]
      exact mul_le_mul hle₁ hle₂ (PosSeq.evalProd_pos hfpos b₂).le
        (PosSeq.evalProd_pos hfpos a₁).le
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      let y' : ℕ+ := ⟨(y : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax_aux p₁ p₂ x hx
      have hb_dec : (PosSeq.ofList (b' ++ [y'])).sum + 1 = b.sum := by
        rw [hb_eq]; exact sum_replace_last_aux b' y hy
      have hsum' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum +
          (PosSeq.ofList (b' ++ [y'])).sum < m := by omega
      have hside' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum =
          (PosSeq.ofList (b' ++ [y'])).sum ∨ f 1 ≤ f 2 :=
        hside.imp (fun hsum ↦ by omega) id
      have hsub : (PosSeq.ofList (b' ++ [y'])).evalProd f ≤
          (PosSeq.ofList (p₁ ++ x' :: p₂)).evalProd f :=
        ih _ hsum' rfl ha' hb' hab' hside'
      have hratio : f (y : ℕ) / f (y' : ℕ) ≤ f (x : ℕ) / f (x' : ℕ) := by
        have hlt_idx : (y' : ℕ) < (x' : ℕ) := by simp [x', y']; omega
        have hx_succ : (x' : ℕ) + 1 = (x : ℕ) := by simp [x']; omega
        have hy_succ : (y' : ℕ) + 1 = (y : ℕ) := by simp [y']; omega
        exact le_of_lt (by simpa only [hx_succ, hy_succ] using hmono hlt_idx)
      have hx_eq : f (x : ℕ) = f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      have hy_eq : f (y : ℕ) = f (y' : ℕ) * (f (y : ℕ) / f (y' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      rw [ha_eq, hb_eq]
      simp only [PosSeq.evalProd_append, PosSeq.evalProd_cons, PosSeq.evalProd_nil,
        mul_one] at hsub ⊢
      rw [hx_eq, hy_eq]
      have hp1 : 0 < (PosSeq.ofList p₁).evalProd f := PosSeq.evalProd_pos hfpos _
      have hp2 : 0 < (PosSeq.ofList p₂).evalProd f := PosSeq.evalProd_pos hfpos _
      have hx'p : 0 < f (x' : ℕ) := hfpos _
      have hy'p : 0 < f (y' : ℕ) := hfpos _
      have hrp : 0 < f (y : ℕ) / f (y' : ℕ) := div_pos (hfpos _) hy'p
      calc
        (PosSeq.ofList b').evalProd f * (f (y' : ℕ) * (f (y : ℕ) / f (y' : ℕ)))
            = ((PosSeq.ofList b').evalProd f * f (y' : ℕ)) * (f (y : ℕ) / f (y' : ℕ)) := by ring
        _ ≤ ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              (f (x : ℕ) / f (x' : ℕ)) :=
            mul_le_mul hsub hratio hrp.le (by positivity)
        _ = (PosSeq.ofList p₁).evalProd f *
              (f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) * (PosSeq.ofList p₂).evalProd f) := by ring
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax_aux p₁ p₂ x hx
      have hb_dec : (PosSeq.ofList b').sum + 1 = b.sum := by
        rw [hb_eq, PosSeq.sum_append]; simp
      have hsum' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + (PosSeq.ofList b').sum < m := by omega
      have hside' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum = (PosSeq.ofList b').sum ∨ f 1 ≤ f 2 :=
        hside.imp (fun hsum ↦ by omega) id
      have hsub : (PosSeq.ofList b').evalProd f ≤
          (PosSeq.ofList (p₁ ++ x' :: p₂)).evalProd f :=
        ih _ hsum' rfl ha' hb' hab' hside'
      have hratio : f 1 ≤ f (x : ℕ) / f (x' : ℕ) := by
        have hlt_idx : 0 < (x' : ℕ) := by simp [x']; omega
        have hx_succ : (x' : ℕ) + 1 = (x : ℕ) := by simp [x']; omega
        have h1 : f 1 / f 0 < f (x : ℕ) / f (x' : ℕ) := by
          simpa only [hx_succ] using hmono hlt_idx
        exact le_of_lt (by simpa [hf0] using h1)
      have hx_eq : f (x : ℕ) = f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      rw [ha_eq, hb_eq]
      simp only [PosSeq.evalProd_append, PosSeq.evalProd_cons, PosSeq.evalProd_nil,
        mul_one, PNat.val_ofNat] at hsub ⊢
      rw [hx_eq]
      have hp1 : 0 < (PosSeq.ofList p₁).evalProd f := PosSeq.evalProd_pos hfpos _
      have hp2 : 0 < (PosSeq.ofList p₂).evalProd f := PosSeq.evalProd_pos hfpos _
      have hx'p : 0 < f (x' : ℕ) := hfpos _
      calc
        (PosSeq.ofList b').evalProd f * f 1
            ≤ ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              (f (x : ℕ) / f (x' : ℕ)) :=
            mul_le_mul hsub hratio (hfpos 1).le (by positivity)
        _ = (PosSeq.ofList p₁).evalProd f *
              (f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) * (PosSeq.ofList p₂).evalProd f) := by ring
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax_aux p₁ p₂ x hx
      have hsum' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + b.sum < m := by omega
      have hf12 : f 1 ≤ f 2 := by
        rcases hside with hsum_eq | hf12
        · exfalso
          have hge : b.sum ≤ (PosSeq.ofList (p₁ ++ x' :: p₂)).sum :=
            ((majorizes_def _ _).mp hab').2.2
          omega
        · exact hf12
      have hsub : b.evalProd f ≤ (PosSeq.ofList (p₁ ++ x' :: p₂)).evalProd f :=
        ih _ hsum' rfl ha' hb hab' (Or.inr hf12)
      have hratio : 1 ≤ f (x : ℕ) / f (x' : ℕ) := by
        have hle_idx : 1 ≤ (x' : ℕ) := by simp [x']; omega
        have hx_succ : (x' : ℕ) + 1 = (x : ℕ) := by simp [x']; omega
        have h1 : f 2 / f 1 ≤ f (x : ℕ) / f (x' : ℕ) := by
          simpa only [hx_succ] using hmono.monotone hle_idx
        exact le_trans ((one_le_div (hfpos 1)).mpr hf12) h1
      have hx_eq : f (x : ℕ) = f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      rw [ha_eq]
      simp only [PosSeq.evalProd_append, PosSeq.evalProd_cons] at hsub ⊢
      rw [hx_eq]
      have hp1 : 0 < (PosSeq.ofList p₁).evalProd f := PosSeq.evalProd_pos hfpos _
      have hp2 : 0 < (PosSeq.ofList p₂).evalProd f := PosSeq.evalProd_pos hfpos _
      have hx'p : 0 < f (x' : ℕ) := hfpos _
      calc
        b.evalProd f
            ≤ (PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f) := hsub
        _ = ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              1 := by ring
        _ ≤ ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              (f (x : ℕ) / f (x' : ℕ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (PosSeq.ofList p₁).evalProd f *
              (f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) * (PosSeq.ofList p₂).evalProd f) := by ring

/-- **Theorem A / Theorem 2.3 (strictly increasing ratio, inequality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 1`, `0 < f x` for all `x`, and `x ↦ f (x + 1) / f x` is
strictly increasing. If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive
integers satisfying either `a.sum = b.sum` or `f 1 ≤ f 2`, then `f(a₁) ⋯ f(aₙ) ≥ f(b₁) ⋯ f(bₖ)`. -/
theorem prod_ge_of_majorizes_of_strictMono_ratio
    {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ x : ℕ, 0 < f x)
    (hmono : StrictMono fun x : ℕ ↦ f (x + 1) / f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 1 ≤ f 2) :
    b.evalProd f ≤ a.evalProd f :=
  prod_ge_of_majorizes_of_strictMono_ratio_aux hf0 hfpos hmono (a.sum + b.sum) rfl
    ha hb hab hside

private theorem prod_gt_of_majorizes_of_strictMono_ratio_of_ne
    {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ x : ℕ, 0 < f x)
    (hmono : StrictMono fun x : ℕ ↦ f (x + 1) / f x) :
    ∀ (m : ℕ) {a b : PosSeq}, a.sum + b.sum = m →
      a.IsNonIncreasing → b.IsNonIncreasing → Majorizes a b →
      (a.sum = b.sum ∨ f 1 < f 2) → a ≠ b →
      b.evalProd f < a.evalProd f := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hm ha hb hab hside hne
    rcases majorizationStep_of_ne ha hb hab hne with
      ⟨a₁, a₂, b₁, b₂, ha_eq, hb_eq, ha₁, ha₂, hb₁, hb₂, hab₁, hab₂, hs₁, hs₂, hne₁₂⟩
      | ⟨p₁, p₂, b', x, y, hx, hy, hyx, ha_eq, hb_eq, ha', hb', hab'⟩
      | ⟨p₁, p₂, b', x, hx, ha_eq, hb_eq, ha', hb', hab'⟩
      | ⟨p₁, p₂, x, hx, ha_eq, ha', hab'⟩
    · have hsum_split : a.sum = b.sum → a₁.sum = b₁.sum ∧ a₂.sum = b₂.sum := fun hsum ↦ by
        have ha_sp : a.sum = a₁.sum + a₂.sum := by rw [ha_eq, PosSeq.sum_append]
        have hb_sp : b.sum = b₁.sum + b₂.sum := by rw [hb_eq, PosSeq.sum_append]
        have h1 := ((majorizes_def _ _).mp hab₁).2.2
        have h2 := ((majorizes_def _ _).mp hab₂).2.2
        omega
      have hside₁ : a₁.sum = b₁.sum ∨ f 1 < f 2 := hside.imp (fun h ↦ (hsum_split h).1) id
      have hside₂ : a₂.sum = b₂.sum ∨ f 1 < f 2 := hside.imp (fun h ↦ (hsum_split h).2) id
      have hle₁ : b₁.evalProd f ≤ a₁.evalProd f :=
        prod_ge_of_majorizes_of_strictMono_ratio hf0 hfpos hmono ha₁ hb₁ hab₁
          (hside₁.imp id le_of_lt)
      have hle₂ : b₂.evalProd f ≤ a₂.evalProd f :=
        prod_ge_of_majorizes_of_strictMono_ratio hf0 hfpos hmono ha₂ hb₂ hab₂
          (hside₂.imp id le_of_lt)
      rw [ha_eq, hb_eq, PosSeq.evalProd_append, PosSeq.evalProd_append]
      rcases hne₁₂ with h1 | h2
      · exact (mul_lt_mul_of_pos_right (ih _ (hm ▸ hs₁) rfl ha₁ hb₁ hab₁ hside₁ h1)
          (PosSeq.evalProd_pos hfpos b₂)).trans_le
          (mul_le_mul_of_nonneg_left hle₂ (PosSeq.evalProd_pos hfpos a₁).le)
      · exact (mul_le_mul_of_nonneg_right hle₁
          (PosSeq.evalProd_pos hfpos b₂).le).trans_lt
          (mul_lt_mul_of_pos_left (ih _ (hm ▸ hs₂) rfl ha₂ hb₂ hab₂ hside₂ h2)
            (PosSeq.evalProd_pos hfpos a₁))
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      let y' : ℕ+ := ⟨(y : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax_aux p₁ p₂ x hx
      have hb_dec : (PosSeq.ofList (b' ++ [y'])).sum + 1 = b.sum := by
        rw [hb_eq]; exact sum_replace_last_aux b' y hy
      have hside' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum =
          (PosSeq.ofList (b' ++ [y'])).sum ∨ f 1 ≤ f 2 :=
        hside.imp (fun hsum ↦ by omega) le_of_lt
      have hsub : (PosSeq.ofList (b' ++ [y'])).evalProd f ≤
          (PosSeq.ofList (p₁ ++ x' :: p₂)).evalProd f :=
        prod_ge_of_majorizes_of_strictMono_ratio hf0 hfpos hmono ha' hb' hab' hside'
      have hratio : f (y : ℕ) / f (y' : ℕ) < f (x : ℕ) / f (x' : ℕ) := by
        have hlt_idx : (y' : ℕ) < (x' : ℕ) := by simp [x', y']; omega
        have hx_succ : (x' : ℕ) + 1 = (x : ℕ) := by simp [x']; omega
        have hy_succ : (y' : ℕ) + 1 = (y : ℕ) := by simp [y']; omega
        simpa only [hx_succ, hy_succ] using hmono hlt_idx
      have hx_eq : f (x : ℕ) = f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      have hy_eq : f (y : ℕ) = f (y' : ℕ) * (f (y : ℕ) / f (y' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      rw [ha_eq, hb_eq]
      simp only [PosSeq.evalProd_append, PosSeq.evalProd_cons, PosSeq.evalProd_nil,
        mul_one] at hsub ⊢
      rw [hx_eq, hy_eq]
      have hp1 : 0 < (PosSeq.ofList p₁).evalProd f := PosSeq.evalProd_pos hfpos _
      have hp2 : 0 < (PosSeq.ofList p₂).evalProd f := PosSeq.evalProd_pos hfpos _
      have hx'p : 0 < f (x' : ℕ) := hfpos _
      have hy'p : 0 < f (y' : ℕ) := hfpos _
      have hrp : 0 < f (y : ℕ) / f (y' : ℕ) := div_pos (hfpos _) hy'p
      calc
        (PosSeq.ofList b').evalProd f * (f (y' : ℕ) * (f (y : ℕ) / f (y' : ℕ)))
            = ((PosSeq.ofList b').evalProd f * f (y' : ℕ)) * (f (y : ℕ) / f (y' : ℕ)) := by ring
        _ ≤ ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              (f (y : ℕ) / f (y' : ℕ)) :=
            mul_le_mul_of_nonneg_right hsub hrp.le
        _ < ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              (f (x : ℕ) / f (x' : ℕ)) :=
            mul_lt_mul_of_pos_left hratio (by positivity)
        _ = (PosSeq.ofList p₁).evalProd f *
              (f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) * (PosSeq.ofList p₂).evalProd f) := by ring
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax_aux p₁ p₂ x hx
      have hb_dec : (PosSeq.ofList b').sum + 1 = b.sum := by
        rw [hb_eq, PosSeq.sum_append]; simp
      have hside' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum = (PosSeq.ofList b').sum ∨ f 1 ≤ f 2 :=
        hside.imp (fun hsum ↦ by omega) le_of_lt
      have hsub : (PosSeq.ofList b').evalProd f ≤
          (PosSeq.ofList (p₁ ++ x' :: p₂)).evalProd f :=
        prod_ge_of_majorizes_of_strictMono_ratio hf0 hfpos hmono ha' hb' hab' hside'
      have hratio : f 1 < f (x : ℕ) / f (x' : ℕ) := by
        have hlt_idx : 0 < (x' : ℕ) := by simp [x']; omega
        have hx_succ : (x' : ℕ) + 1 = (x : ℕ) := by simp [x']; omega
        have h1 : f 1 / f 0 < f (x : ℕ) / f (x' : ℕ) := by
          simpa only [hx_succ] using hmono hlt_idx
        simpa [hf0] using h1
      have hx_eq : f (x : ℕ) = f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      rw [ha_eq, hb_eq]
      simp only [PosSeq.evalProd_append, PosSeq.evalProd_cons, PosSeq.evalProd_nil,
        mul_one, PNat.val_ofNat] at hsub ⊢
      rw [hx_eq]
      have hp1 : 0 < (PosSeq.ofList p₁).evalProd f := PosSeq.evalProd_pos hfpos _
      have hp2 : 0 < (PosSeq.ofList p₂).evalProd f := PosSeq.evalProd_pos hfpos _
      have hx'p : 0 < f (x' : ℕ) := hfpos _
      calc
        (PosSeq.ofList b').evalProd f * f 1
            ≤ ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              f 1 :=
            mul_le_mul_of_nonneg_right hsub (hfpos 1).le
        _ < ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              (f (x : ℕ) / f (x' : ℕ)) :=
            mul_lt_mul_of_pos_left hratio (by positivity)
        _ = (PosSeq.ofList p₁).evalProd f *
              (f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) * (PosSeq.ofList p₂).evalProd f) := by ring
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax_aux p₁ p₂ x hx
      have hf12 : f 1 < f 2 := by
        rcases hside with hsum_eq | hf12
        · exfalso
          have hge : b.sum ≤ (PosSeq.ofList (p₁ ++ x' :: p₂)).sum :=
            ((majorizes_def _ _).mp hab').2.2
          omega
        · exact hf12
      have hsub : b.evalProd f ≤ (PosSeq.ofList (p₁ ++ x' :: p₂)).evalProd f :=
        prod_ge_of_majorizes_of_strictMono_ratio hf0 hfpos hmono ha' hb hab' (Or.inr hf12.le)
      have hratio : 1 < f (x : ℕ) / f (x' : ℕ) := by
        have hle_idx : 1 ≤ (x' : ℕ) := by simp [x']; omega
        have hx_succ : (x' : ℕ) + 1 = (x : ℕ) := by simp [x']; omega
        have h1 : f 2 / f 1 ≤ f (x : ℕ) / f (x' : ℕ) := by
          simpa only [hx_succ] using hmono.monotone hle_idx
        exact lt_of_lt_of_le ((one_lt_div (hfpos 1)).mpr hf12) h1
      have hx_eq : f (x : ℕ) = f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) :=
        (mul_div_cancel₀ _ (hfpos _).ne').symm
      rw [ha_eq]
      simp only [PosSeq.evalProd_append, PosSeq.evalProd_cons] at hsub ⊢
      rw [hx_eq]
      have hp1 : 0 < (PosSeq.ofList p₁).evalProd f := PosSeq.evalProd_pos hfpos _
      have hp2 : 0 < (PosSeq.ofList p₂).evalProd f := PosSeq.evalProd_pos hfpos _
      have hx'p : 0 < f (x' : ℕ) := hfpos _
      calc
        b.evalProd f
            ≤ (PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f) := hsub
        _ = ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              1 := by ring
        _ < ((PosSeq.ofList p₁).evalProd f * (f (x' : ℕ) * (PosSeq.ofList p₂).evalProd f)) *
              (f (x : ℕ) / f (x' : ℕ)) :=
            mul_lt_mul_of_pos_left hratio (by positivity)
        _ = (PosSeq.ofList p₁).evalProd f *
              (f (x' : ℕ) * (f (x : ℕ) / f (x' : ℕ)) * (PosSeq.ofList p₂).evalProd f) := by ring

/-- **Theorem A / Theorem 2.3 (strictly increasing ratio, equality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 1`, `0 < f x` for all `x`, and `x ↦ f (x + 1) / f x` is
strictly increasing. If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive
integers satisfying either `a.sum = b.sum` or `f 1 < f 2`, then equality
`f(a₁) ⋯ f(aₙ) = f(b₁) ⋯ f(bₖ)` holds if and only if `a = b`. -/
theorem prod_eq_iff_of_majorizes_of_strictMono_ratio
    {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ x : ℕ, 0 < f x)
    (hmono : StrictMono fun x : ℕ ↦ f (x + 1) / f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 1 < f 2) :
    a.evalProd f = b.evalProd f ↔ a = b := by
  constructor
  · intro heq
    by_contra hne
    have hlt :=
      prod_gt_of_majorizes_of_strictMono_ratio_of_ne hf0 hfpos hmono (a.sum + b.sum) rfl
        ha hb hab hside hne
    linarith
  · rintro rfl
    rfl

private theorem strictMono_inv_ratio_of_strictAnti {f : ℕ → ℝ} (hfpos : ∀ x : ℕ, 0 < f x)
    (hanti : StrictAnti fun x : ℕ ↦ f (x + 1) / f x) :
    StrictMono fun x : ℕ ↦ (f (x + 1))⁻¹ / (f x)⁻¹ := by
  intro m n hmn
  have h1 : f (n + 1) / f n < f (m + 1) / f m := hanti hmn
  have h2 : (f (m + 1) / f m)⁻¹ < (f (n + 1) / f n)⁻¹ :=
    inv_strictAnti₀ (div_pos (hfpos _) (hfpos _)) h1
  rw [inv_div, inv_div, div_eq_mul_inv, div_eq_mul_inv] at h2
  dsimp only
  rw [div_eq_mul_inv, inv_inv, div_eq_mul_inv, inv_inv]
  linarith

/-- **Theorem A / Theorem 2.3 (strictly decreasing ratio, inequality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 1`, `0 < f x` for all `x`, and `x ↦ f (x + 1) / f x` is
strictly decreasing. If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive
integers satisfying either `a.sum = b.sum` or `f 2 ≤ f 1`, then `f(a₁) ⋯ f(aₙ) ≤ f(b₁) ⋯ f(bₖ)`. -/
theorem prod_le_of_majorizes_of_strictAnti_ratio
    {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ x : ℕ, 0 < f x)
    (hanti : StrictAnti fun x : ℕ ↦ f (x + 1) / f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 2 ≤ f 1) :
    a.evalProd f ≤ b.evalProd f := by
  have hside' : a.sum = b.sum ∨ (f 1)⁻¹ ≤ (f 2)⁻¹ :=
    hside.imp id fun h ↦ (inv_le_inv₀ (hfpos 1) (hfpos 2)).mpr h
  have hinv := prod_ge_of_majorizes_of_strictMono_ratio
    (f := fun x ↦ (f x)⁻¹) (by simp [hf0]) (fun x ↦ inv_pos.mpr (hfpos x))
    (strictMono_inv_ratio_of_strictAnti hfpos hanti) ha hb hab hside'
  rw [PosSeq.evalProd_inv, PosSeq.evalProd_inv] at hinv
  exact (inv_le_inv₀ (PosSeq.evalProd_pos hfpos b) (PosSeq.evalProd_pos hfpos a)).mp hinv

/-- **Theorem A / Theorem 2.3 (strictly decreasing ratio, equality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 1`, `0 < f x` for all `x`, and `x ↦ f (x + 1) / f x` is
strictly decreasing. If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive
integers satisfying either `a.sum = b.sum` or `f 2 < f 1`, then equality
`f(a₁) ⋯ f(aₙ) = f(b₁) ⋯ f(bₖ)` holds if and only if `a = b`. -/
theorem prod_eq_iff_of_majorizes_of_strictAnti_ratio
    {f : ℕ → ℝ} (hf0 : f 0 = 1) (hfpos : ∀ x : ℕ, 0 < f x)
    (hanti : StrictAnti fun x : ℕ ↦ f (x + 1) / f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 2 < f 1) :
    a.evalProd f = b.evalProd f ↔ a = b := by
  have hside' : a.sum = b.sum ∨ (f 1)⁻¹ < (f 2)⁻¹ :=
    hside.imp id fun h ↦ (inv_lt_inv₀ (hfpos 1) (hfpos 2)).mpr h
  have hiff := prod_eq_iff_of_majorizes_of_strictMono_ratio
    (f := fun x ↦ (f x)⁻¹) (by simp [hf0]) (fun x ↦ inv_pos.mpr (hfpos x))
    (strictMono_inv_ratio_of_strictAnti hfpos hanti) ha hb hab hside'
  rw [PosSeq.evalProd_inv, PosSeq.evalProd_inv, inv_inj] at hiff
  exact hiff

/-! ### Theorem B / Theorem 2.4 -/

private theorem strictMono_exp_ratio_of_strictMono_diff {f : ℕ → ℝ}
    (hmono : StrictMono fun x : ℕ ↦ f (x + 1) - f x) :
    StrictMono fun x : ℕ ↦ Real.exp (f (x + 1)) / Real.exp (f x) := by
  intro m n hmn
  dsimp only
  rw [← Real.exp_sub, ← Real.exp_sub, Real.exp_lt_exp]
  exact hmono hmn

/-- **Theorem B / Theorem 2.4 (strictly increasing difference, inequality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 0` and `x ↦ f (x + 1) - f x` is strictly increasing.
If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive integers satisfying either
`a.sum = b.sum` or `f 1 ≤ f 2`, then `f(a₁) + ⋯ + f(aₙ) ≥ f(b₁) + ⋯ + f(bₖ)`. -/
theorem sum_ge_of_majorizes_of_strictMono_diff
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hmono : StrictMono fun x : ℕ ↦ f (x + 1) - f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 1 ≤ f 2) :
    b.evalSum f ≤ a.evalSum f := by
  have hside' : a.sum = b.sum ∨ Real.exp (f 1) ≤ Real.exp (f 2) :=
    hside.imp id fun h ↦ Real.exp_le_exp.mpr h
  have hexp := prod_ge_of_majorizes_of_strictMono_ratio
    (f := fun x ↦ Real.exp (f x)) (by simp [hf0]) (fun x ↦ Real.exp_pos _)
    (strictMono_exp_ratio_of_strictMono_diff hmono) ha hb hab hside'
  rw [PosSeq.evalProd_exp, PosSeq.evalProd_exp, Real.exp_le_exp] at hexp
  exact hexp

/-- **Theorem B / Theorem 2.4 (strictly increasing difference, equality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 0` and `x ↦ f (x + 1) - f x` is strictly increasing.
If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive integers satisfying either
`a.sum = b.sum` or `f 1 < f 2`, then equality `f(a₁) + ⋯ + f(aₙ) = f(b₁) + ⋯ + f(bₖ)` holds if
and only if `a = b`. -/
theorem sum_eq_iff_of_majorizes_of_strictMono_diff
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hmono : StrictMono fun x : ℕ ↦ f (x + 1) - f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 1 < f 2) :
    a.evalSum f = b.evalSum f ↔ a = b := by
  have hside' : a.sum = b.sum ∨ Real.exp (f 1) < Real.exp (f 2) :=
    hside.imp id fun h ↦ Real.exp_lt_exp.mpr h
  have hiff := prod_eq_iff_of_majorizes_of_strictMono_ratio
    (f := fun x ↦ Real.exp (f x)) (by simp [hf0]) (fun x ↦ Real.exp_pos _)
    (strictMono_exp_ratio_of_strictMono_diff hmono) ha hb hab hside'
  rw [PosSeq.evalProd_exp, PosSeq.evalProd_exp, Real.exp_eq_exp] at hiff
  exact hiff

/-- **Theorem B / Theorem 2.4 (strictly decreasing difference, inequality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 0` and `x ↦ f (x + 1) - f x` is strictly decreasing.
If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive integers satisfying either
`a.sum = b.sum` or `f 2 ≤ f 1`, then `f(a₁) + ⋯ + f(aₙ) ≤ f(b₁) + ⋯ + f(bₖ)`. -/
theorem sum_le_of_majorizes_of_strictAnti_diff
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hanti : StrictAnti fun x : ℕ ↦ f (x + 1) - f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 2 ≤ f 1) :
    a.evalSum f ≤ b.evalSum f := by
  have hmono_neg : StrictMono fun x : ℕ ↦ (-f (x + 1)) - (-f x) := by
    intro m n hmn
    have hlt := hanti hmn
    dsimp only at hlt ⊢
    linarith
  have hside' : a.sum = b.sum ∨ -f 1 ≤ -f 2 :=
    hside.imp id fun h ↦ neg_le_neg h
  have hneg := sum_ge_of_majorizes_of_strictMono_diff
    (f := fun x ↦ -f x) (by simp [hf0]) hmono_neg ha hb hab hside'
  rw [PosSeq.evalSum_neg, PosSeq.evalSum_neg, neg_le_neg_iff] at hneg
  exact hneg

/-- **Theorem B / Theorem 2.4 (strictly decreasing difference, equality)**:
Suppose `f : ℕ → ℝ` satisfies `f 0 = 0` and `x ↦ f (x + 1) - f x` is strictly decreasing.
If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are non-increasing sequences of positive integers satisfying either
`a.sum = b.sum` or `f 2 < f 1`, then equality `f(a₁) + ⋯ + f(aₙ) = f(b₁) + ⋯ + f(bₖ)` holds if
and only if `a = b`. -/
theorem sum_eq_iff_of_majorizes_of_strictAnti_diff
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hanti : StrictAnti fun x : ℕ ↦ f (x + 1) - f x)
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hside : a.sum = b.sum ∨ f 2 < f 1) :
    a.evalSum f = b.evalSum f ↔ a = b := by
  have hmono_neg : StrictMono fun x : ℕ ↦ (-f (x + 1)) - (-f x) := by
    intro m n hmn
    have hlt := hanti hmn
    dsimp only at hlt ⊢
    linarith
  have hside' : a.sum = b.sum ∨ -f 1 < -f 2 :=
    hside.imp id fun h ↦ neg_lt_neg h
  have hiff := sum_eq_iff_of_majorizes_of_strictMono_diff
    (f := fun x ↦ -f x) (by simp [hf0]) hmono_neg ha hb hab hside'
  rw [PosSeq.evalSum_neg, PosSeq.evalSum_neg, neg_inj] at hiff
  exact hiff

/-! ### Joint-Hypothesis Non-Vacuity Witness -/

private theorem tri_succ_eq (x : ℕ) : (x + 1) * x / 2 = x * (x - 1) / 2 + x := by
  induction x with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hk : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [hk]; omega

/-- Joint-hypothesis non-vacuity witness for Theorem A / Theorem 2.3 and Theorem B / Theorem 2.4:
`a = [4, 2]` and `b = [3, 3]` are non-increasing sequences with `Majorizes a b`, `a.sum = b.sum`,
and `a ≠ b`, together with functions `f`, `g`, `h`, `k` realizing the strict inequalities. -/
theorem monotoneCriteria_nonvacuous :
    let a := PosSeq.ofList [4, 2]
    let b := PosSeq.ofList [3, 3]
    let f : ℕ → ℝ := fun x ↦ (2 : ℝ) ^ (x * (x - 1) / 2)
    let g : ℕ → ℝ := fun x ↦ (1 / 2 : ℝ) ^ (x * (x - 1) / 2)
    let h : ℕ → ℝ := fun x ↦ (x : ℝ) ^ 2
    let k : ℕ → ℝ := fun x ↦ -((x : ℝ) ^ 2)
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧ a.sum = b.sum ∧ a ≠ b ∧
      f 0 = 1 ∧ (∀ x : ℕ, 0 < f x) ∧ (StrictMono fun x : ℕ ↦ f (x + 1) / f x) ∧
      b.evalProd f < a.evalProd f ∧
      g 0 = 1 ∧ (∀ x : ℕ, 0 < g x) ∧ (StrictAnti fun x : ℕ ↦ g (x + 1) / g x) ∧
      a.evalProd g < b.evalProd g ∧
      h 0 = 0 ∧ (StrictMono fun x : ℕ ↦ h (x + 1) - h x) ∧ b.evalSum h < a.evalSum h ∧
      k 0 = 0 ∧ (StrictAnti fun x : ℕ ↦ k (x + 1) - k x) ∧ a.evalSum k < b.evalSum k := by
  dsimp only
  have ha : (PosSeq.ofList [4, 2]).IsNonIncreasing := by simp [PosSeq.isNonIncreasing_ofList]
  have hb : (PosSeq.ofList [3, 3]).IsNonIncreasing := by simp [PosSeq.isNonIncreasing_ofList]
  have hab : Majorizes (PosSeq.ofList [4, 2]) (PosSeq.ofList [3, 3]) := by
    rw [majorizes_def]
    refine ⟨by simp, fun i hi ↦ ?_, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide⟩
    simp only [PosSeq.length_ofList, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;>
      first | (simp only [PosSeq.take_ofList, PosSeq.sum_ofList]; decide) | omega
  have hf_mono : StrictMono fun x : ℕ ↦
      (2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (2 : ℝ) ^ (x * (x - 1) / 2) := by
    have hr : (fun x : ℕ ↦
        (2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (2 : ℝ) ^ (x * (x - 1) / 2)) =
        fun x : ℕ ↦ (2 : ℝ) ^ x := by
      ext x; rw [Nat.add_sub_cancel, tri_succ_eq, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    rw [hr]; exact pow_right_strictMono₀ one_lt_two
  have hg_anti : StrictAnti fun x : ℕ ↦
      (1 / 2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (1 / 2 : ℝ) ^ (x * (x - 1) / 2) := by
    have hr : (fun x : ℕ ↦
        (1 / 2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (1 / 2 : ℝ) ^ (x * (x - 1) / 2)) =
        fun x : ℕ ↦ (1 / 2 : ℝ) ^ x := by
      ext x; rw [Nat.add_sub_cancel, tri_succ_eq, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    rw [hr]; exact pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have hh_mono : StrictMono fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ 2 - (x : ℝ) ^ 2 := by
    intro m n hmn; have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only; push_cast; nlinarith
  have hk_anti : StrictAnti fun x : ℕ ↦ -(((x + 1 : ℕ) : ℝ) ^ 2) - -((x : ℝ) ^ 2) := by
    intro m n hmn; have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only; push_cast; nlinarith
  refine ⟨ha, hb, hab, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide,
    by rw [ne_eq, PosSeq.ext_iff]; decide,
    by norm_num, fun _ ↦ by positivity, hf_mono, ?_,
    by norm_num, fun _ ↦ by positivity, hg_anti, ?_,
    by norm_num, hh_mono, ?_, by norm_num, hk_anti, ?_⟩
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]; norm_num
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]; norm_num
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]; norm_num
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]; norm_num

/-- Weak-majorization (`a.sum > b.sum`) non-vacuity witness for Theorem A / Theorem 2.3 and
Theorem B / Theorem 2.4: `a = [4, 2]` and `b = [3, 2]` are non-increasing sequences with
`Majorizes a b`, `b.sum < a.sum`, and `a ≠ b`, together with functions realizing the `f 1 < f 2`
/ `g 2 < g 1` / `h 1 < h 2` / `k 2 < k 1` side conditions and strict inequalities. -/
theorem monotoneCriteria_weakSum_nonvacuous :
    let a := PosSeq.ofList [4, 2]
    let b := PosSeq.ofList [3, 2]
    let f : ℕ → ℝ := fun x ↦ (2 : ℝ) ^ (x * (x - 1) / 2)
    let g : ℕ → ℝ := fun x ↦ (1 / 2 : ℝ) ^ (x * (x - 1) / 2)
    let h : ℕ → ℝ := fun x ↦ (x : ℝ) ^ 2
    let k : ℕ → ℝ := fun x ↦ -((x : ℝ) ^ 2)
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧ b.sum < a.sum ∧ a ≠ b ∧
      f 0 = 1 ∧ (∀ x : ℕ, 0 < f x) ∧ (StrictMono fun x : ℕ ↦ f (x + 1) / f x) ∧
      f 1 < f 2 ∧ b.evalProd f < a.evalProd f ∧
      g 0 = 1 ∧ (∀ x : ℕ, 0 < g x) ∧ (StrictAnti fun x : ℕ ↦ g (x + 1) / g x) ∧
      g 2 < g 1 ∧ a.evalProd g < b.evalProd g ∧
      h 0 = 0 ∧ (StrictMono fun x : ℕ ↦ h (x + 1) - h x) ∧
      h 1 < h 2 ∧ b.evalSum h < a.evalSum h ∧
      k 0 = 0 ∧ (StrictAnti fun x : ℕ ↦ k (x + 1) - k x) ∧
      k 2 < k 1 ∧ a.evalSum k < b.evalSum k := by
  dsimp only
  have ha : (PosSeq.ofList [4, 2]).IsNonIncreasing := by simp [PosSeq.isNonIncreasing_ofList]
  have hb : (PosSeq.ofList [3, 2]).IsNonIncreasing := by simp [PosSeq.isNonIncreasing_ofList]
  have hab : Majorizes (PosSeq.ofList [4, 2]) (PosSeq.ofList [3, 2]) := by
    rw [majorizes_def]
    refine ⟨by simp, fun i hi ↦ ?_, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide⟩
    simp only [PosSeq.length_ofList, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;>
      first | (simp only [PosSeq.take_ofList, PosSeq.sum_ofList]; decide) | omega
  have hf_mono : StrictMono fun x : ℕ ↦
      (2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (2 : ℝ) ^ (x * (x - 1) / 2) := by
    have hr : (fun x : ℕ ↦
        (2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (2 : ℝ) ^ (x * (x - 1) / 2)) =
        fun x : ℕ ↦ (2 : ℝ) ^ x := by
      ext x; rw [Nat.add_sub_cancel, tri_succ_eq, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    rw [hr]; exact pow_right_strictMono₀ one_lt_two
  have hg_anti : StrictAnti fun x : ℕ ↦
      (1 / 2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (1 / 2 : ℝ) ^ (x * (x - 1) / 2) := by
    have hr : (fun x : ℕ ↦
        (1 / 2 : ℝ) ^ ((x + 1) * (x + 1 - 1) / 2) / (1 / 2 : ℝ) ^ (x * (x - 1) / 2)) =
        fun x : ℕ ↦ (1 / 2 : ℝ) ^ x := by
      ext x; rw [Nat.add_sub_cancel, tri_succ_eq, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    rw [hr]; exact pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have hh_mono : StrictMono fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ 2 - (x : ℝ) ^ 2 := by
    intro m n hmn; have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only; push_cast; nlinarith
  have hk_anti : StrictAnti fun x : ℕ ↦ -(((x + 1 : ℕ) : ℝ) ^ 2) - -((x : ℝ) ^ 2) := by
    intro m n hmn; have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    dsimp only; push_cast; nlinarith
  refine ⟨ha, hb, hab, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide,
    by rw [ne_eq, PosSeq.ext_iff]; decide,
    by norm_num, fun _ ↦ by positivity, hf_mono, by norm_num, ?_,
    by norm_num, fun _ ↦ by positivity, hg_anti, by norm_num, ?_,
    by norm_num, hh_mono, by norm_num, ?_, by norm_num, hk_anti, by norm_num, ?_⟩
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]; norm_num
  · simp only [PosSeq.evalProd_cons, PosSeq.evalProd_nil, PNat.val_ofNat]; norm_num
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]; norm_num
  · simp only [PosSeq.evalSum_cons, PosSeq.evalSum_nil, PNat.val_ofNat]; norm_num

end Papers.arxiv_2105_10710
