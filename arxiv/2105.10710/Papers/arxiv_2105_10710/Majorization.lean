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

public import «Papers».arxiv_2105_10710.Defs
import «Papers».arxiv_2105_10710.MajorizationDecomposition
import Mathlib.Data.Nat.GCD.Basic

/-!
# Factorial Inequalities and Equations on the Majorization Poset

This file formalizes Section 2 (Theorems 2.1 and 2.2) of Addea Gupta,
*Diophantus Equations and Partially Ordered Sets* (`arXiv:2105.10710`), building on
`Papers.arxiv_2105_10710.Defs` and `Papers.arxiv_2105_10710.MajorizationDecomposition`.

## Main declarations

* `Papers.arxiv_2105_10710.PosSeq.shiftedFactorialProd`: shifted factorial product
  `(a₁ - 1)! ⋯ (aₙ - 1)!`.
* `Papers.arxiv_2105_10710.factorial_prod_ge_of_majorizes` and
  `Papers.arxiv_2105_10710.factorial_prod_eq_iff_of_majorizes`: Theorem 2.1
  (``).
* `Papers.arxiv_2105_10710.factorial_prod_add_prod_eq_iff` and
  `Papers.arxiv_2105_10710.factorial_prod_sub_prod_eq_iff`: Theorem 2.2 (``).

## Source correspondence

* Section 2, Theorem 2.1 (``, `Project.tex`, lines 122–148):
  `factorial_prod_ge_of_majorizes`, `factorial_prod_eq_iff_of_majorizes`.
* Section 2, Theorem 2.2 (``, `Project.tex`, lines 150–176):
  `factorial_prod_add_prod_eq_iff`, `factorial_prod_sub_prod_eq_iff`.

## Source notes

In `Project.tex`, Section 1 defines `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` without requiring `a` and `b` to
be non-increasing (`a₁ ≥ ⋯ ≥ aₙ` and `b₁ ≥ ⋯ ≥ bₖ`), and omits that hypothesis from the
statement of Theorem 2.1 (``), even though Case 2 of the proof explicitly uses
`a₁ = ⋯ = aⱼ > aⱼ₊₁ ≥ ⋯ ≥ aₙ` and `b₁ ≥ bₖ`. Without non-increasingness of both sequences,
`[3, 2] ≻ [1, 4]` gives `3! * 2! = 12 < 24 = 1! * 4!` and `[2, 1] ≻ [1, 2]` gives equality for
distinct sequences (see `Papers/arxiv_2105_10710/Errata.lean` and
`Papers/arxiv_2105_10710/README.md` under `## Formalization Notes`). We state Theorem 2.1 with
explicit `IsNonIncreasing` hypotheses on both sequences, matching Theorem 2.2 and the proof of
Theorem 2.1.
-/

public section

open scoped Nat

namespace Papers.arxiv_2105_10710

namespace PosSeq

/-- The product `(a₁ - 1)! ⋯ (aₙ - 1)!` of shifted factorials. -/
def shiftedFactorialProd (a : PosSeq) : ℕ :=
  (a.toList.map fun x : ℕ+ ↦ ((x : ℕ) - 1)!).prod

theorem shiftedFactorialProd_def (a : PosSeq) :
    a.shiftedFactorialProd = (a.toList.map fun x : ℕ+ ↦ ((x : ℕ) - 1)!).prod := by rfl

@[simp]
theorem shiftedFactorialProd_nil : (ofList []).shiftedFactorialProd = 1 := by rfl

@[simp]
theorem shiftedFactorialProd_cons (x : ℕ+) (l : List ℕ+) :
    (ofList (x :: l)).shiftedFactorialProd =
      ((x : ℕ) - 1)! * (ofList l).shiftedFactorialProd := by
  simp [shiftedFactorialProd]

theorem shiftedFactorialProd_append (l₁ l₂ : List ℕ+) :
    (ofList (l₁ ++ l₂)).shiftedFactorialProd =
      (ofList l₁).shiftedFactorialProd * (ofList l₂).shiftedFactorialProd := by
  simp [shiftedFactorialProd, List.map_append, List.prod_append]

theorem factorialProd_eq_prod_mul_shiftedFactorialProd (a : PosSeq) :
    a.factorialProd = a.prod * a.shiftedFactorialProd := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [factorialProd_cons, prod_cons, shiftedFactorialProd_cons, ih]
    have hx : (x : ℕ)! = (x : ℕ) * ((x : ℕ) - 1)! := (Nat.mul_factorial_pred x.pos.ne').symm
    rw [hx]
    ring

theorem prod_le_factorialProd (a : PosSeq) : a.prod ≤ a.factorialProd := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [prod_cons, factorialProd_cons]
    exact Nat.mul_le_mul (Nat.self_le_factorial _) ih

theorem factorialProd_eq_prod_iff (a : PosSeq) :
    a.factorialProd = a.prod ↔ ∀ x ∈ a.toList, x = 1 ∨ x = 2 := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [factorialProd_cons, prod_cons, List.mem_cons, forall_eq_or_imp]
    have h1 : (x : ℕ) ≤ (x : ℕ)! := Nat.self_le_factorial _
    have h2 : (ofList xs).prod ≤ (ofList xs).factorialProd := (ofList xs).prod_le_factorialProd
    have hpos1 : 0 < (x : ℕ) := x.pos
    have hpos2 : 0 < (ofList xs).prod := (ofList xs).prod_pos
    constructor
    · intro h
      have hfac : (x : ℕ)! = (x : ℕ) := by nlinarith
      have hxs : (ofList xs).factorialProd = (ofList xs).prod := by nlinarith
      have hx12 : x = 1 ∨ x = 2 := by
        rcases x with ⟨_ | _ | _ | m, hn⟩
        · simp at hn
        · left; rfl
        · right; rfl
        · exfalso
          have h2 : (2 : ℕ)! ≤ (m + 2)! := Nat.factorial_le (by omega)
          simp only [Nat.factorial_two] at h2
          have hfac_eq : (m + 3)! = (m + 3) * (m + 2)! := Nat.factorial_succ (m + 2)
          have hfac' : (m + 3)! = m + 3 := hfac
          nlinarith
      exact ⟨hx12, ih.mp hxs⟩
    · rintro ⟨rfl | rfl, hxs⟩ <;> simp [ih.mpr hxs]

end PosSeq

private theorem sum_take_add_sum_drop (l : List ℕ+) (i : ℕ) :
    (PosSeq.ofList (l.take i)).sum + (PosSeq.ofList (l.drop i)).sum = (PosSeq.ofList l).sum := by
  rw [← PosSeq.sum_append, List.take_append_drop]

private theorem sum_replace_lastMax (p₁ p₂ : List ℕ+) (x : ℕ+) (hx : 2 ≤ (x : ℕ)) :
    (PosSeq.ofList (p₁ ++ ⟨(x : ℕ) - 1, by omega⟩ :: p₂)).sum + 1 =
      (PosSeq.ofList (p₁ ++ x :: p₂)).sum := by
  let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
  change (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = (PosSeq.ofList (p₁ ++ x :: p₂)).sum
  simp only [PosSeq.sum_append, PosSeq.sum_cons]
  have hx' : (x' : ℕ) = (x : ℕ) - 1 := rfl
  omega

private theorem sum_replace_last (l : List ℕ+) (y : ℕ+) (hy : 2 ≤ (y : ℕ)) :
    (PosSeq.ofList (l ++ [⟨(y : ℕ) - 1, by omega⟩])).sum + 1 =
      (PosSeq.ofList (l ++ [y])).sum := by
  simpa using sum_replace_lastMax l [] y hy

/-! ### Theorem 2.1 (``): Factorial Product Inequality -/

private theorem factorial_prod_gt_of_majorizes_of_ne :
    ∀ (m : ℕ) {a b : PosSeq}, a.sum + b.sum = m →
      a.IsNonIncreasing → b.IsNonIncreasing → Majorizes a b → a ≠ b →
      b.factorialProd < a.factorialProd := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hm ha hb hab hne
    rcases majorizationStep_of_ne ha hb hab hne with
      ⟨a₁, a₂, b₁, b₂, ha_eq, hb_eq, ha₁, ha₂, hb₁, hb₂, hab₁, hab₂, hs₁, hs₂, hne₁₂⟩
      | ⟨p₁, p₂, b', x, y, hx, hy, hyx, ha_eq, hb_eq, ha', hb', hab'⟩
      | ⟨p₁, p₂, b', x, hx, ha_eq, hb_eq, ha', hb', hab'⟩
      | ⟨p₁, p₂, x, hx, ha_eq, ha', hab'⟩
    · have hle₁ : b₁.factorialProd ≤ a₁.factorialProd := by
        by_cases h1 : a₁ = b₁
        · rw [h1]
        · exact le_of_lt (ih _ (hm ▸ hs₁) rfl ha₁ hb₁ hab₁ h1)
      have hle₂ : b₂.factorialProd ≤ a₂.factorialProd := by
        by_cases h2 : a₂ = b₂
        · rw [h2]
        · exact le_of_lt (ih _ (hm ▸ hs₂) rfl ha₂ hb₂ hab₂ h2)
      rw [ha_eq, hb_eq, PosSeq.factorialProd_append, PosSeq.factorialProd_append]
      rcases hne₁₂ with h1 | h2
      · exact Nat.mul_lt_mul_of_lt_of_le' (ih _ (hm ▸ hs₁) rfl ha₁ hb₁ hab₁ h1)
          hle₂ b₂.factorialProd_pos
      · exact Nat.mul_lt_mul_of_le_of_lt hle₁
          (ih _ (hm ▸ hs₂) rfl ha₂ hb₂ hab₂ h2) a₁.factorialProd_pos
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      let y' : ℕ+ := ⟨(y : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax p₁ p₂ x hx
      have hb_dec : (PosSeq.ofList (b' ++ [y'])).sum + 1 = b.sum := by
        rw [hb_eq]; exact sum_replace_last b' y hy
      have hsum' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum +
          (PosSeq.ofList (b' ++ [y'])).sum < m := by omega
      have hsub : (PosSeq.ofList (b' ++ [y'])).factorialProd ≤
          (PosSeq.ofList (p₁ ++ x' :: p₂)).factorialProd := by
        by_cases heq' : PosSeq.ofList (p₁ ++ x' :: p₂) = PosSeq.ofList (b' ++ [y'])
        · rw [heq']
        · exact le_of_lt (ih _ hsum' rfl ha' hb' hab' heq')
      have hx_fac : (x : ℕ)! = (x : ℕ) * (x' : ℕ)! := by
        simpa [x'] using (Nat.mul_factorial_pred x.pos.ne').symm
      have hy_fac : (y : ℕ)! = (y : ℕ) * (y' : ℕ)! := by
        simpa [y'] using (Nat.mul_factorial_pred y.pos.ne').symm
      rw [ha_eq, hb_eq]
      simp only [PosSeq.factorialProd_append, PosSeq.factorialProd_cons,
        PosSeq.factorialProd_nil, mul_one, hx_fac, hy_fac] at hsub ⊢
      have hpos_prod : 0 < (PosSeq.ofList p₁).factorialProd *
          ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd) :=
        Nat.mul_pos (PosSeq.ofList p₁).factorialProd_pos
          (Nat.mul_pos (Nat.factorial_pos _) (PosSeq.ofList p₂).factorialProd_pos)
      calc
        (PosSeq.ofList b').factorialProd * ((y : ℕ) * (y' : ℕ)!)
            = ((PosSeq.ofList b').factorialProd * (y' : ℕ)!) * (y : ℕ) := by ring
        _ ≤ ((PosSeq.ofList p₁).factorialProd *
              ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd)) * (y : ℕ) :=
            Nat.mul_le_mul_right _ hsub
        _ < ((PosSeq.ofList p₁).factorialProd *
              ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd)) * (x : ℕ) :=
            Nat.mul_lt_mul_of_pos_left hyx hpos_prod
        _ = (PosSeq.ofList p₁).factorialProd *
              ((x : ℕ) * (x' : ℕ)! * (PosSeq.ofList p₂).factorialProd) := by ring
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax p₁ p₂ x hx
      have hb_dec : (PosSeq.ofList b').sum + 1 = b.sum := by
        rw [hb_eq, PosSeq.sum_append]; simp
      have hsum' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + (PosSeq.ofList b').sum < m := by omega
      have hsub : (PosSeq.ofList b').factorialProd ≤
          (PosSeq.ofList (p₁ ++ x' :: p₂)).factorialProd := by
        by_cases heq' : PosSeq.ofList (p₁ ++ x' :: p₂) = PosSeq.ofList b'
        · rw [heq']
        · exact le_of_lt (ih _ hsum' rfl ha' hb' hab' heq')
      have hx_fac : (x : ℕ)! = (x : ℕ) * (x' : ℕ)! := by
        simpa [x'] using (Nat.mul_factorial_pred x.pos.ne').symm
      rw [ha_eq, hb_eq]
      simp only [PosSeq.factorialProd_append, PosSeq.factorialProd_cons,
        PosSeq.factorialProd_nil, mul_one, PNat.val_ofNat, Nat.factorial_one,
        hx_fac] at hsub ⊢
      have hpos_prod : 0 < (PosSeq.ofList p₁).factorialProd *
          ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd) :=
        Nat.mul_pos (PosSeq.ofList p₁).factorialProd_pos
          (Nat.mul_pos (Nat.factorial_pos _) (PosSeq.ofList p₂).factorialProd_pos)
      calc
        (PosSeq.ofList b').factorialProd
            ≤ ((PosSeq.ofList p₁).factorialProd *
                ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd)) * 1 := by simpa using hsub
        _ < ((PosSeq.ofList p₁).factorialProd *
              ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd)) * (x : ℕ) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hpos_prod
        _ = (PosSeq.ofList p₁).factorialProd *
              ((x : ℕ) * (x' : ℕ)! * (PosSeq.ofList p₂).factorialProd) := by ring
    · let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      have ha_dec : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + 1 = a.sum := by
        rw [ha_eq]; exact sum_replace_lastMax p₁ p₂ x hx
      have hsum' : (PosSeq.ofList (p₁ ++ x' :: p₂)).sum + b.sum < m := by omega
      have hsub : b.factorialProd ≤ (PosSeq.ofList (p₁ ++ x' :: p₂)).factorialProd := by
        by_cases heq' : PosSeq.ofList (p₁ ++ x' :: p₂) = b
        · rw [heq']
        · exact le_of_lt (ih _ hsum' rfl ha' hb hab' heq')
      have hx_fac : (x : ℕ)! = (x : ℕ) * (x' : ℕ)! := by
        simpa [x'] using (Nat.mul_factorial_pred x.pos.ne').symm
      rw [ha_eq]
      simp only [PosSeq.factorialProd_append, PosSeq.factorialProd_cons, hx_fac] at hsub ⊢
      have hpos_prod : 0 < (PosSeq.ofList p₁).factorialProd *
          ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd) :=
        Nat.mul_pos (PosSeq.ofList p₁).factorialProd_pos
          (Nat.mul_pos (Nat.factorial_pos _) (PosSeq.ofList p₂).factorialProd_pos)
      calc
        b.factorialProd
            ≤ ((PosSeq.ofList p₁).factorialProd *
                ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd)) * 1 := by simpa using hsub
        _ < ((PosSeq.ofList p₁).factorialProd *
              ((x' : ℕ)! * (PosSeq.ofList p₂).factorialProd)) * (x : ℕ) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hpos_prod
        _ = (PosSeq.ofList p₁).factorialProd *
              ((x : ℕ) * (x' : ℕ)! * (PosSeq.ofList p₂).factorialProd) := by ring

/-- **Theorem 2.1 (``, inequality)**: If `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` are
non-increasing sequences of positive integers, then `a₁! ⋯ aₙ! ≥ b₁! ⋯ bₖ!`. -/
theorem factorial_prod_ge_of_majorizes {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    b.factorialProd ≤ a.factorialProd := by
  by_cases hne : a = b
  · rw [hne]
  · exact le_of_lt (factorial_prod_gt_of_majorizes_of_ne (a.sum + b.sum) rfl ha hb hab hne)

/-- **Theorem 2.1 (``, equality characterization)**: For non-increasing
sequences of positive integers `(a₁, …, aₙ) ≻ (b₁, …, bₖ)`, equality `a₁! ⋯ aₙ! = b₁! ⋯ bₖ!`
holds if and only if `a = b` (in particular `n = k` and `aⱼ = bⱼ` for all `j`). -/
theorem factorial_prod_eq_iff_of_majorizes {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    a.factorialProd = b.factorialProd ↔ a = b := by
  constructor
  · intro heq
    by_contra hne
    have hlt := factorial_prod_gt_of_majorizes_of_ne (a.sum + b.sum) rfl ha hb hab hne
    omega
  · rintro rfl
    rfl

/-! ### Theorem 2.2 (``): Equations `a₁! ⋯ aₙ! ± a₁ ⋯ aₙ = b₁! ⋯ bₖ! ± b₁ ⋯ bₖ` -/

section SumDiffFactorial

private theorem stripCommonPrefix :
    ∀ l₁ l₂ : List ℕ+, ∃ (pref p₁ p₂ : List ℕ+),
      l₁ = pref ++ p₁ ∧ l₂ = pref ++ p₂ ∧
      (∀ x xs y ys, p₁ = x :: xs → p₂ = y :: ys → x ≠ y)
  | [], l₂ => ⟨[], [], l₂, rfl, rfl, fun _ _ _ _ h _ ↦ by simp at h⟩
  | l₁, [] => ⟨[], l₁, [], rfl, rfl, fun _ _ _ _ _ h ↦ by simp at h⟩
  | x :: xs, y :: ys => by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨pref, p₁, p₂, h1, h2, hne⟩ := stripCommonPrefix xs ys
      exact ⟨x :: pref, p₁, p₂, by simpa using h1, by simpa using h2, hne⟩
    · exact ⟨[], x :: xs, y :: ys, rfl, rfl, fun x' _ y' _ hx hy ↦ by
        simp only [List.cons.injEq] at hx hy
        exact hx.1 ▸ hy.1 ▸ hxy⟩

private theorem coprime_add_one_of_dvd {d s : ℕ} (hdvd : d ∣ s) : Nat.Coprime d (s + 1) := by
  rcases hdvd with ⟨k, rfl⟩
  exact (Nat.coprime_mul_left_add_right d 1 k).mpr (Nat.coprime_one_right d)

private theorem coprime_sub_one_of_dvd {d s : ℕ} (hd : 0 < d) (hs : 1 ≤ s) (hdvd : d ∣ s) :
    Nat.Coprime d (s - 1) := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by
    by_contra hk0; simp [show k = 0 by omega] at hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : d * (1 + m) - 1 = d * m + (d - 1) := by
    calc
      d * (1 + m) - 1 = d * m + d - 1 := by ring_nf
      _ = d * m + (d - 1) := by omega
  rw [hsub]
  exact (Nat.coprime_mul_left_add_right d (d - 1) m).mpr
    ((Nat.coprime_self_sub_right hd).mpr (Nat.coprime_one_right d))

private theorem prod_dvd_prod_of_majorizes_of_ne {a b : PosSeq}
    (hb : b.IsNonIncreasing) (hab : Majorizes a b) (hne : a ≠ b)
    (heq_shift : a.prod * (a.shiftedFactorialProd + 1) = b.prod * (b.shiftedFactorialProd + 1) ∨
      a.prod * (a.shiftedFactorialProd - 1) = b.prod * (b.shiftedFactorialProd - 1)) :
    b.prod ∣ a.prod := by
  obtain ⟨pref, p₁, p₂, ha_l, hb_l, hne_head⟩ := stripCommonPrefix a.toList b.toList
  have ha_eq : a = PosSeq.ofList (pref ++ p₁) := by ext1; exact ha_l
  have hb_eq : b = PosSeq.ofList (pref ++ p₂) := by ext1; exact hb_l
  cases hp₁ : p₁ with
  | nil =>
    cases hp₂ : p₂ with
    | nil =>
      exfalso; apply hne; rw [ha_eq, hb_eq, hp₁, hp₂]
    | cons y ys =>
      exfalso
      have htot := ((majorizes_def _ _).mp hab).2.2
      rw [ha_eq, hb_eq, hp₁, hp₂, PosSeq.sum_append, PosSeq.sum_append, PosSeq.sum_nil,
        PosSeq.sum_cons] at htot
      have hy : 1 ≤ (y : ℕ) := y.pos
      omega
  | cons x xs =>
    cases hp₂ : p₂ with
    | nil =>
      rw [ha_eq, hb_eq, hp₁, hp₂, PosSeq.prod_append, PosSeq.prod_append, PosSeq.prod_nil, mul_one]
      exact dvd_mul_right _ _
    | cons y ys =>
      have hxy_ne : x ≠ y := hne_head x xs y ys hp₁ hp₂
      have hm_le : pref.length + 1 ≤ a.length := by
        rw [PosSeq.length_def, ha_l, hp₁]; simp
      have hpre := ((majorizes_def _ _).mp hab).2.1 (pref.length + 1) hm_le
      rw [ha_eq, hb_eq, hp₁, hp₂] at hpre
      simp only [PosSeq.take_ofList, List.take_append, Nat.add_sub_cancel_left,
        List.take_succ_cons, List.take_zero, PosSeq.sum_append, PosSeq.sum_cons,
        PosSeq.sum_nil, add_zero] at hpre
      have hy_lt_x : (y : ℕ) < (x : ℕ) := by
        have : (x : ℕ) ≠ (y : ℕ) := fun h ↦ hxy_ne (PNat.eq h)
        omega
      have hz_dvd : ∀ z ∈ y :: ys, (z : ℕ) ∣ a.shiftedFactorialProd := by
        intro z hz
        have hzy : (z : ℕ) ≤ (y : ℕ) := by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact le_rfl
          · have hb_tail : (y :: ys).Pairwise (· ≥ ·) := by
              have hpair : (pref ++ y :: ys).Pairwise (· ≥ ·) :=
                hp₂ ▸ hb_l ▸ (PosSeq.isNonIncreasing_def _).mp hb
              exact (List.pairwise_append.mp hpair).2.1
            exact (List.pairwise_cons.mp hb_tail).1 z hz'
        have hz_dvd_x : (z : ℕ) ∣ ((x : ℕ) - 1)! :=
          Nat.dvd_factorial z.pos (by omega)
        rw [ha_eq, hp₁, PosSeq.shiftedFactorialProd_append, PosSeq.shiftedFactorialProd_cons]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hz_dvd_x _) _
      have hcop_prod : ∀ (c : ℕ) (y₀ : ℕ+) (ys₀ : List ℕ+),
          (∀ z ∈ y₀ :: ys₀, Nat.Coprime (z : ℕ) c) →
          Nat.Coprime (PosSeq.ofList (y₀ :: ys₀)).prod c := by
        intro c y₀ ys₀
        induction ys₀ generalizing y₀ with
        | nil =>
          intro hc
          simpa using hc y₀ (List.mem_cons_self ..)
        | cons w ws ih =>
          intro hc
          rw [PosSeq.prod_cons]
          refine Nat.Coprime.mul_left (hc y₀ (List.mem_cons_self ..)) ?_
          exact ih w fun z hz ↦ hc z (List.mem_cons_of_mem y₀ hz)
      have hpref_pos : 0 < (PosSeq.ofList pref).prod := (PosSeq.ofList pref).prod_pos
      have ha_prod_eq : a.prod = (PosSeq.ofList pref).prod * (PosSeq.ofList (x :: xs)).prod := by
        rw [ha_eq, hp₁, PosSeq.prod_append]
      have hb_prod_eq : b.prod = (PosSeq.ofList pref).prod * (PosSeq.ofList (y :: ys)).prod := by
        rw [hb_eq, hp₂, PosSeq.prod_append]
      rw [ha_prod_eq, hb_prod_eq] at heq_shift ⊢
      refine mul_dvd_mul_left _ ?_
      rcases heq_shift with hplus | hminus
      · have hcancel : (PosSeq.ofList (x :: xs)).prod * (a.shiftedFactorialProd + 1) =
            (PosSeq.ofList (y :: ys)).prod * (b.shiftedFactorialProd + 1) := by
          apply Nat.eq_of_mul_eq_mul_left hpref_pos
          linarith
        have hcop : Nat.Coprime (PosSeq.ofList (y :: ys)).prod (a.shiftedFactorialProd + 1) :=
          hcop_prod _ y ys fun z hz ↦ coprime_add_one_of_dvd (hz_dvd z hz)
        exact hcop.dvd_of_dvd_mul_right ⟨b.shiftedFactorialProd + 1, hcancel⟩
      · have hcancel : (PosSeq.ofList (x :: xs)).prod * (a.shiftedFactorialProd - 1) =
            (PosSeq.ofList (y :: ys)).prod * (b.shiftedFactorialProd - 1) := by
          apply Nat.eq_of_mul_eq_mul_left hpref_pos
          linarith
        have hpos_sf : 1 ≤ a.shiftedFactorialProd := by
          have hfac_eq := a.factorialProd_eq_prod_mul_shiftedFactorialProd
          have hfac_pos := a.factorialProd_pos
          by_contra h0; push Not at h0
          have hsf0 : a.shiftedFactorialProd = 0 := by omega
          simp [hsf0] at hfac_eq; omega
        have hcop : Nat.Coprime (PosSeq.ofList (y :: ys)).prod (a.shiftedFactorialProd - 1) :=
          hcop_prod _ y ys fun z hz ↦ coprime_sub_one_of_dvd z.pos hpos_sf (hz_dvd z hz)
        exact hcop.dvd_of_dvd_mul_right ⟨b.shiftedFactorialProd - 1, hcancel⟩

private def decPosList : List ℕ+ → List ℕ+
  | [] => []
  | x :: xs =>
    if h : 1 < (x : ℕ) then ⟨(x : ℕ) - 1, by omega⟩ :: decPosList xs
    else decPosList xs

private theorem sum_replicate_one (k : ℕ) :
    (PosSeq.ofList (List.replicate k (1 : ℕ+))).sum = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, PosSeq.sum_cons, ih]; simp; omega

private theorem decPosList_mem_lt :
    ∀ {l : List ℕ+} {y : ℕ+}, y ∈ decPosList l → ∃ x ∈ l, (y : ℕ) + 1 = (x : ℕ)
  | [], _, hy => by simp [decPosList] at hy
  | x :: xs, y, hy => by
    by_cases hx : 1 < (x : ℕ)
    · simp only [decPosList, hx, ↓reduceDIte] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨x, List.mem_cons_self .., by change (x : ℕ) - 1 + 1 = (x : ℕ); omega⟩
      · obtain ⟨z, hz, hzy⟩ := decPosList_mem_lt hy'
        exact ⟨z, List.mem_cons_of_mem x hz, hzy⟩
    · simp only [decPosList, hx, ↓reduceDIte] at hy
      obtain ⟨z, hz, hzy⟩ := decPosList_mem_lt hy
      exact ⟨z, List.mem_cons_of_mem x hz, hzy⟩

private theorem decPosList_pairwise :
    ∀ {l : List ℕ+}, l.Pairwise (· ≥ ·) → (decPosList l).Pairwise (· ≥ ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    by_cases hx : 1 < (x : ℕ)
    · simp only [decPosList, hx, ↓reduceDIte]
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, decPosList_pairwise hp.2⟩
      obtain ⟨z, hz, hzy⟩ := decPosList_mem_lt hy
      have hzx : (z : ℕ) ≤ (x : ℕ) := hp.1 z hz
      change (y : ℕ) ≤ (x : ℕ) - 1; omega
    · simp only [decPosList, hx, ↓reduceDIte]; exact decPosList_pairwise hp.2

private theorem decPosList_factorialProd :
    ∀ l : List ℕ+, (PosSeq.ofList (decPosList l)).factorialProd =
      (PosSeq.ofList l).shiftedFactorialProd
  | [] => by simp [decPosList]
  | x :: xs => by
    by_cases hx : 1 < (x : ℕ)
    · simp only [decPosList, hx, ↓reduceDIte]
      let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      change (PosSeq.ofList (x' :: decPosList xs)).factorialProd =
        (PosSeq.ofList (x :: xs)).shiftedFactorialProd
      rw [PosSeq.factorialProd_cons, PosSeq.shiftedFactorialProd_cons, decPosList_factorialProd xs]
      rfl
    · have hx1 : (x : ℕ) = 1 := by have := x.pos; omega
      simp only [decPosList, hx, ↓reduceDIte]
      rw [PosSeq.shiftedFactorialProd_cons, hx1, Nat.sub_self, Nat.factorial_zero, one_mul,
        decPosList_factorialProd xs]

private theorem decPosList_sum_add_length :
    ∀ l : List ℕ+, (PosSeq.ofList (decPosList l)).sum + l.length = (PosSeq.ofList l).sum
  | [] => by simp [decPosList]
  | x :: xs => by
    have hxpos : 1 ≤ (x : ℕ) := x.pos
    have ih := decPosList_sum_add_length xs
    by_cases hx : 1 < (x : ℕ)
    · simp only [decPosList, hx, ↓reduceDIte]
      let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      change (PosSeq.ofList (x' :: decPosList xs)).sum + (x :: xs).length =
        (PosSeq.ofList (x :: xs)).sum
      rw [PosSeq.sum_cons, PosSeq.sum_cons, List.length_cons]
      have hx' : (x' : ℕ) = (x : ℕ) - 1 := rfl
      omega
    · simp only [decPosList, hx, ↓reduceDIte, PosSeq.sum_cons, List.length_cons]; omega

private theorem decPosList_length_le : ∀ l : List ℕ+, (decPosList l).length ≤ l.length
  | [] => le_rfl
  | x :: xs => by
    by_cases hx : 1 < (x : ℕ)
    · simp only [decPosList, hx, ↓reduceDIte, List.length_cons]
      exact Nat.succ_le_succ (decPosList_length_le xs)
    · simp only [decPosList, hx, ↓reduceDIte, List.length_cons]
      exact (decPosList_length_le xs).trans (Nat.le_succ _)

private theorem decPosList_eq_nil_of_not_one_lt_head {x : ℕ+} {xs : List ℕ+}
    (hp : (x :: xs).Pairwise (· ≥ ·)) (hx : ¬1 < (x : ℕ)) :
    decPosList (x :: xs) = [] := by
  have hx1 : (x : ℕ) = 1 := by have := x.pos; omega
  have hall1 : ∀ z ∈ x :: xs, (z : ℕ) = 1 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hx1
    · have hle : (z : ℕ) ≤ (x : ℕ) := (List.pairwise_cons.mp hp).1 z hz'
      have hpos : 1 ≤ (z : ℕ) := z.pos; omega
  suffices ∀ l : List ℕ+, (∀ z ∈ l, (z : ℕ) = 1) → decPosList l = [] from this (x :: xs) hall1
  intro l hl
  induction l with
  | nil => rfl
  | cons u us ih =>
    have hu : ¬1 < (u : ℕ) := by have := hl u (List.mem_cons_self ..); omega
    simp only [decPosList, hu, ↓reduceDIte]; exact ih fun z hz ↦ hl z (List.mem_cons_of_mem u hz)

private theorem decPosList_take_sum :
    ∀ {l : List ℕ+} {i : ℕ}, l.Pairwise (· ≥ ·) → i ≤ (decPosList l).length →
      (PosSeq.ofList ((decPosList l).take i)).sum + i = (PosSeq.ofList (l.take i)).sum
  | _, 0, _, _ => by simp
  | [], i + 1, _, hi => by simp [decPosList] at hi
  | x :: xs, i + 1, hp, hi => by
    by_cases hx : 1 < (x : ℕ)
    · simp only [decPosList, hx, ↓reduceDIte] at hi ⊢
      let x' : ℕ+ := ⟨(x : ℕ) - 1, by omega⟩
      change (PosSeq.ofList ((x' :: decPosList xs).take (i + 1))).sum + (i + 1) =
        (PosSeq.ofList ((x :: xs).take (i + 1))).sum
      rw [List.take_succ_cons, List.take_succ_cons, PosSeq.sum_cons, PosSeq.sum_cons]
      have hi' : i ≤ (decPosList xs).length := by
        change i + 1 ≤ (decPosList xs).length + 1 at hi; omega
      have ih := decPosList_take_sum (List.Pairwise.of_cons hp) hi'
      have hx' : (x' : ℕ) = (x : ℕ) - 1 := rfl
      omega
    · simp [decPosList_eq_nil_of_not_one_lt_head hp hx] at hi

private theorem take_sum_add_le_take_sum (l : List ℕ+) {j i : ℕ}
    (hji : j ≤ i) (hil : i ≤ l.length) :
    (PosSeq.ofList (l.take j)).sum + (i - j) ≤ (PosSeq.ofList (l.take i)).sum := by
  have hsp := sum_take_add_sum_drop (l.take i) j
  rw [List.take_take, Nat.min_eq_left hji] at hsp
  have hlen : (PosSeq.ofList ((l.take i).drop j)).length ≤
      (PosSeq.ofList ((l.take i).drop j)).sum :=
    (PosSeq.ofList ((l.take i).drop j)).sum_ge_length
  simp only [PosSeq.length_ofList, List.length_drop, List.length_take,
    Nat.min_eq_left hil] at hlen
  omega

private theorem shiftedFactorialProd_le_of_majorizes {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    b.shiftedFactorialProd ≤ a.shiftedFactorialProd := by
  have ha_pw : a.toList.Pairwise (· ≥ ·) := (PosSeq.isNonIncreasing_def _).mp ha
  have hb_pw : b.toList.Pairwise (· ≥ ·) := (PosSeq.isNonIncreasing_def _).mp hb
  have hab_def := (majorizes_def a b).mp hab
  let la := decPosList a.toList
  let lb := decPosList b.toList
  have hla_le : la.length ≤ a.length := by
    rw [PosSeq.length_def]; exact decPosList_length_le a.toList
  let a' := PosSeq.ofList la
  let b' := PosSeq.ofList (lb ++ List.replicate (la.length - lb.length) 1)
  have ha'_ni : a'.IsNonIncreasing :=
    (PosSeq.isNonIncreasing_ofList _).mpr (decPosList_pairwise ha_pw)
  have hb'_ni : b'.IsNonIncreasing := by
    rw [PosSeq.isNonIncreasing_ofList, List.pairwise_append]
    refine ⟨decPosList_pairwise hb_pw, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro u _ v hv; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv; exact u.pos
  have hab' : Majorizes a' b' := by
    rw [majorizes_def]
    refine ⟨?_, fun i hi ↦ ?_, ?_⟩
    · simp only [a', b', PosSeq.length_ofList, List.length_append, List.length_replicate]; omega
    · simp only [a', PosSeq.length_ofList] at hi
      by_cases hib : i ≤ lb.length
      · have h1 : (a'.take i).sum + i = (a.take i).sum := by
          rw [PosSeq.take_ofList, PosSeq.take_def]; exact decPosList_take_sum ha_pw hi
        have h2 : (PosSeq.ofList (lb.take i)).sum + i = (b.take i).sum := by
          rw [PosSeq.take_def]; exact decPosList_take_sum hb_pw hib
        have hpre := hab_def.2.1 i (hi.trans hla_le)
        have htake_b' : b'.take i = PosSeq.ofList (lb.take i) := by
          ext1; simp only [b', PosSeq.take_ofList, List.take_append_of_le_length hib]
        rw [htake_b']; omega
      · have hlb_a : lb.length ≤ a.length := (by omega : lb.length ≤ la.length).trans hla_le
        have h1 : (a'.take lb.length).sum + lb.length = (a.take lb.length).sum := by
          rw [PosSeq.take_ofList, PosSeq.take_def]
          exact decPosList_take_sum ha_pw ((Nat.le_of_not_ge hib).trans hi)
        have h2 : (PosSeq.ofList lb).sum + lb.length = (b.take lb.length).sum := by
          rw [PosSeq.take_def]
          have h := decPosList_take_sum hb_pw le_rfl; rwa [List.take_length] at h
        have hpre := hab_def.2.1 lb.length hlb_a
        have hgrow : (a'.take lb.length).sum + (i - lb.length) ≤ (a'.take i).sum := by
          rw [PosSeq.take_ofList, PosSeq.take_ofList]
          exact take_sum_add_le_take_sum la (by omega) hi
        have htake_b' : (b'.take i).sum = (PosSeq.ofList lb).sum + (i - lb.length) := by
          have htake_eq : b'.take i = PosSeq.ofList (lb ++ List.replicate (i - lb.length) 1) := by
            ext1
            simp only [b', PosSeq.take_ofList, List.take_append,
              List.take_of_length_le (by omega : lb.length ≤ i), List.take_replicate]
            congr 2; omega
          rw [htake_eq, PosSeq.sum_append, sum_replicate_one]
        omega
    · by_cases hlab : la.length ≤ lb.length
      · have hrep0 : la.length - lb.length = 0 := Nat.sub_eq_zero_of_le hlab
        have hb'_eq : b' = PosSeq.ofList lb := by ext1; simp [b', hrep0]
        rw [hb'_eq]
        have hsa := decPosList_sum_add_length a.toList
        have hsb := decPosList_sum_add_length b.toList
        have hlen := hab_def.1; have hsum := hab_def.2.2
        rw [← PosSeq.length_def] at hsa hsb
        change a'.sum + a.length = a.sum at hsa
        change (PosSeq.ofList lb).sum + b.length = b.sum at hsb
        omega
      · have hlb_a : lb.length ≤ a.length := (by omega : lb.length ≤ la.length).trans hla_le
        have h1 : (a'.take lb.length).sum + lb.length = (a.take lb.length).sum := by
          rw [PosSeq.take_ofList, PosSeq.take_def]
          exact decPosList_take_sum ha_pw (Nat.le_of_not_ge hlab)
        have h2 : (PosSeq.ofList lb).sum + lb.length = (b.take lb.length).sum := by
          rw [PosSeq.take_def]
          have h := decPosList_take_sum hb_pw le_rfl; rwa [List.take_length] at h
        have hpre := hab_def.2.1 lb.length hlb_a
        have hgrow : (a'.take lb.length).sum + (la.length - lb.length) ≤ a'.sum := by
          rw [PosSeq.take_ofList]
          have h := take_sum_add_le_take_sum la (by omega : lb.length ≤ la.length) le_rfl
          rwa [List.take_length] at h
        have hb'_sum : b'.sum = (PosSeq.ofList lb).sum + (la.length - lb.length) := by
          simp only [b', PosSeq.sum_append, sum_replicate_one]
        omega
  have hfac_ge := factorial_prod_ge_of_majorizes ha'_ni hb'_ni hab'
  have ha'_fac : a'.factorialProd = a.shiftedFactorialProd := decPosList_factorialProd a.toList
  have hlb_fac : (PosSeq.ofList lb).factorialProd = b.shiftedFactorialProd :=
    decPosList_factorialProd b.toList
  have hb'_fac : b'.factorialProd = b.shiftedFactorialProd := by
    simp only [b', PosSeq.factorialProd_append]
    have hrep_fac : ∀ k, (PosSeq.ofList (List.replicate k (1 : ℕ+))).factorialProd = 1 :=
      fun k ↦ by induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
    rw [hlb_fac, hrep_fac, mul_one]
  omega

end SumDiffFactorial

/-- **Theorem 2.2(i) (``)**: For non-increasing sequences of positive integers
`(a₁, …, aₙ) ≻ (b₁, …, bₖ)`, `a₁! ⋯ aₙ! + a₁ ⋯ aₙ = b₁! ⋯ bₖ! + b₁ ⋯ bₖ` holds if and only if
`a = b` (`n = k` and `aᵢ = bᵢ` for all `i`). -/
theorem factorial_prod_add_prod_eq_iff {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    a.factorialProd + a.prod = b.factorialProd + b.prod ↔ a = b := by
  constructor
  · intro heq
    by_contra hne
    have hshift : a.prod * (a.shiftedFactorialProd + 1) =
        b.prod * (b.shiftedFactorialProd + 1) := by
      rw [Nat.mul_add, mul_one, ← a.factorialProd_eq_prod_mul_shiftedFactorialProd,
        Nat.mul_add, mul_one, ← b.factorialProd_eq_prod_mul_shiftedFactorialProd, heq]
    have hdvd := prod_dvd_prod_of_majorizes_of_ne hb hab hne (Or.inl hshift)
    have hprod_le : b.prod ≤ a.prod := Nat.le_of_dvd a.prod_pos hdvd
    have hfac_gt := factorial_prod_gt_of_majorizes_of_ne (a.sum + b.sum) rfl ha hb hab hne
    omega
  · rintro rfl; rfl

/-- **Theorem 2.2(ii) (``)**: For non-increasing sequences of positive integers
`(a₁, …, aₙ) ≻ (b₁, …, bₖ)`, `a₁! ⋯ aₙ! - a₁ ⋯ aₙ = b₁! ⋯ bₖ! - b₁ ⋯ bₖ` holds if and only if
either `a = b` or every entry of `a` and `b` belongs to `{1, 2}`. -/
theorem factorial_prod_sub_prod_eq_iff {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    a.factorialProd - a.prod = b.factorialProd - b.prod ↔
      a = b ∨ (∀ x ∈ a.toList, x = 1 ∨ x = 2) ∧ (∀ y ∈ b.toList, y = 1 ∨ y = 2) := by
  have ha_le : a.prod ≤ a.factorialProd := a.prod_le_factorialProd
  have hb_le : b.prod ≤ b.factorialProd := b.prod_le_factorialProd
  constructor
  · intro heq
    by_cases hzero : a.factorialProd - a.prod = 0
    · exact Or.inr ⟨a.factorialProd_eq_prod_iff.mp (by omega),
        b.factorialProd_eq_prod_iff.mp (by omega)⟩
    · left
      by_contra hne
      have hshift : a.prod * (a.shiftedFactorialProd - 1) =
          b.prod * (b.shiftedFactorialProd - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← a.factorialProd_eq_prod_mul_shiftedFactorialProd,
          Nat.mul_sub_left_distrib, mul_one, ← b.factorialProd_eq_prod_mul_shiftedFactorialProd,
          heq]
      have hdvd := prod_dvd_prod_of_majorizes_of_ne hb hab hne (Or.inr hshift)
      have hprod_le : b.prod ≤ a.prod := Nat.le_of_dvd a.prod_pos hdvd
      have hsf_le : b.shiftedFactorialProd ≤ a.shiftedFactorialProd :=
        shiftedFactorialProd_le_of_majorizes ha hb hab
      have hfac_gt := factorial_prod_gt_of_majorizes_of_ne (a.sum + b.sum) rfl ha hb hab hne
      have hfac_a := a.factorialProd_eq_prod_mul_shiftedFactorialProd
      have hfac_b := b.factorialProd_eq_prod_mul_shiftedFactorialProd
      have hsf_a_ge : 2 ≤ a.shiftedFactorialProd := by
        by_contra hlt2
        have hle1 : a.prod * a.shiftedFactorialProd ≤ a.prod * 1 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      rcases eq_or_lt_of_le hprod_le with hprod_eq | hprod_lt
      · have hsf_eq : a.shiftedFactorialProd - 1 = b.shiftedFactorialProd - 1 :=
          Nat.eq_of_mul_eq_mul_left b.prod_pos (by rwa [← hprod_eq] at hshift)
        have hfac_eq : a.factorialProd = b.factorialProd := by
          rw [hfac_a, hfac_b, hprod_eq]; congr 1; omega
        omega
      · have h1 : b.prod * (b.shiftedFactorialProd - 1) ≤ b.prod * (a.shiftedFactorialProd - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : b.prod * (a.shiftedFactorialProd - 1) < a.prod * (a.shiftedFactorialProd - 1) :=
          Nat.mul_lt_mul_of_pos_right hprod_lt (by omega)
        omega
  · rintro (rfl | ⟨ha12, hb12⟩)
    · rfl
    · rw [a.factorialProd_eq_prod_iff.mpr ha12, b.factorialProd_eq_prod_iff.mpr hb12,
        Nat.sub_self, Nat.sub_self]

/-- Non-vacuity witness for the majorization hypotheses: the non-increasing sequences
`(4, 2)` and `(3, 2, 1)` satisfy `(4, 2) ≻ (3, 2, 1)` with equal sum `6`, `(4, 2) ≠ (3, 2, 1)`,
and `3! · 2! · 1! = 12 < 48 = 4! · 2!`. -/
theorem majorization_nonvacuous :
    let a := PosSeq.ofList [4, 2]
    let b := PosSeq.ofList [3, 2, 1]
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧ a.sum = b.sum ∧ a ≠ b ∧
      b.factorialProd < a.factorialProd := by
  dsimp only
  have hab : Majorizes (PosSeq.ofList [4, 2]) (PosSeq.ofList [3, 2, 1]) := by
    rw [majorizes_def]
    refine ⟨by simp, fun i hi ↦ ?_, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide⟩
    simp only [PosSeq.length_ofList, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i
    · simp only [PosSeq.take_ofList, PosSeq.sum_ofList]; decide
    · simp only [PosSeq.take_ofList, PosSeq.sum_ofList]; decide
    · simp only [PosSeq.take_ofList, PosSeq.sum_ofList]; decide
    · omega
  exact ⟨by simp [PosSeq.isNonIncreasing_ofList], by simp [PosSeq.isNonIncreasing_ofList], hab,
    by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide,
    by rw [ne_eq, PosSeq.ext_iff]; decide,
    by rw [PosSeq.factorialProd_def, PosSeq.factorialProd_def]; decide⟩

end Papers.arxiv_2105_10710
