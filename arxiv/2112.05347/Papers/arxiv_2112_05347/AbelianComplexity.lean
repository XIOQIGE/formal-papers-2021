module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tao Lü, Jin Chen, Zhi-Xiong Wen,
   and Wen Wu, "On the 2-binomial complexity of the generalized Thue-Morse words",
   arXiv:2112.05347, https://arxiv.org/abs/2112.05347
   (DOI: https://doi.org/10.1016/j.tcs.2023.114342).
   Original paper copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2112_05347.ParikhDifference

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abelian Complexity of the Generalized Thue–Morse Word

This module proves Theorem `\label{lem:abel}` (Theorem 1 in `main.tex`, Chen–Wen 2019),
giving the closed-form five-case abelian complexity formula `abelianComplexityFormula m n` for
$b_{\mathbf{t}_m, 1}(n)$ across all $m \ge 2$ and $n \ge m$, building on the cyclic
finite-difference characterization in `Papers.arxiv_2112_05347.ParikhDifference`.

## Main declarations

- `Papers.arxiv_2112_05347.abelianComplexityFormula`: the five-case formula of Chen–Wen (2019).
- `Papers.arxiv_2112_05347.binomialComplexity_one_eq`: Theorem `\label{lem:abel}` (Theorem 1 in
  `main.tex`, proved unconditionally under standard Lean axioms).

## Source correspondence

Corresponds to §1 Theorem `\label{lem:abel}` (lines 130–140, Chen–Wen 2019) of
`main.tex` (`arXiv:2112.05347`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05347

section ChenWenTheorem

variable {m : ℕ}

/-- The five-case abelian complexity formula of Chen and Wen (2019) for the generalized Thue–Morse
word $\mathbf{t}_m$ at length $n$. -/
def abelianComplexityFormula (m n : ℕ) : ℕ :=
  let r := n % m
  if m % 2 = 1 then
    if r = 0 then m * (m ^ 2 - 1) / 4 + 1
    else m * (m - 1) ^ 2 / 4 + m
  else
    if r = 0 then m ^ 3 / 4 + 1
    else if r % 2 = 0 then (m * (m - 1) ^ 2 + 5 * m) / 4
    else m ^ 2 * (m - 2) / 4 + m

/-- Definitional unfolding of `abelianComplexityFormula`. -/
theorem abelianComplexityFormula_def (m n : ℕ) :
    abelianComplexityFormula m n =
      let r := n % m
      if m % 2 = 1 then
        if r = 0 then m * (m ^ 2 - 1) / 4 + 1
        else m * (m - 1) ^ 2 / 4 + m
      else
        if r = 0 then m ^ 3 / 4 + 1
        else if r % 2 = 0 then (m * (m - 1) ^ 2 + 5 * m) / 4
        else m ^ 2 * (m - 2) / 4 + m := rfl

/-- Periodicity of `abelianComplexityFormula m` with period $m$. -/
theorem abelianComplexityFormula_add (m n : ℕ) :
    abelianComplexityFormula m (n + m) = abelianComplexityFormula m n := by
  simp only [abelianComplexityFormula_def, Nat.add_mod_right]

/-- Sum of an unordered pair in `ZMod m`. -/
private def sym2Sum : Sym2 (ZMod m) → ZMod m :=
  Sym2.lift ⟨fun x y ↦ x + y, fun x y ↦ add_comm x y⟩

/-- Number of unordered pairs $s \in \mathrm{Sym}^2(\mathbb{Z}/m\mathbb{Z})$ with sum $c$:
- $(m + 1) / 2$ if $m$ is odd;
- $(m + 2) / 2$ if $m$ is even and $c.\mathrm{val}$ is even;
- $m / 2$ if $m$ is even and $c.\mathrm{val}$ is odd. -/
private theorem card_sym2Sum_fiber [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun s : Sym2 (ZMod m) ↦ sym2Sum s = c).card =
      if m % 2 = 1 then (m + 1) / 2
      else if c.val % 2 = 0 then (m + 2) / 2
      else m / 2 := by
  let F := Finset.univ.filter fun s : Sym2 (ZMod m) ↦ sym2Sum s = c
  let Fix := Finset.univ.filter fun x : ZMod m ↦ x + x = c
  have h2card : 2 * F.card = m + Fix.card := by
    have hsum : ∑ s ∈ F, (Finset.univ.filter fun x : ZMod m ↦ s(x, c - x) = s).card = m := by
      have hpart : (Finset.univ : Finset (ZMod m)) =
          F.biUnion fun s ↦ Finset.univ.filter fun x : ZMod m ↦ s(x, c - x) = s := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        refine ⟨s(x, c - x), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_sub_cancel x c⟩
      have hdisj : Set.PairwiseDisjoint (F : Set (Sym2 (ZMod m)))
          (fun s ↦ Finset.univ.filter fun x : ZMod m ↦ s(x, c - x) = s) := by
        intro s₁ _ s₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_filter] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
      have hcard := congrArg Finset.card hpart
      rw [Finset.card_univ, ZMod.card, Finset.card_biUnion hdisj] at hcard
      exact hcard.symm
    have hfib_size : ∀ s ∈ F,
        (Finset.univ.filter fun x : ZMod m ↦ s(x, c - x) = s).card +
        (if s.IsDiag then 1 else 0) = 2 := by
      intro s hs
      rw [Finset.mem_filter] at hs
      induction s using Sym2.ind with
      | _ a b =>
        have hab : a + b = c := hs.2
        have hb : b = c - a := eq_sub_of_add_eq' hab
        subst hb
        have hfilt :
            (Finset.univ.filter fun x : ZMod m ↦ s(x, c - x) = s(a, c - a)) = {a, c - a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, sub_sub_cancel c a⟩
        rw [hfilt]
        by_cases heq : a = c - a
        · rw [← heq]
          simp
        · rw [Finset.card_pair heq]
          simp [Sym2.mk_isDiag_iff, heq]
    have hdiag_card : (F.filter Sym2.IsDiag).card = Fix.card := by
      symm
      refine Finset.card_bij (fun x _ ↦ s(x, x)) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hx.2⟩, Sym2.mk_isDiag_iff.mpr rfl⟩
      · intro x₁ _ x₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_filter] at hs
        induction s using Sym2.ind with
        | _ a b =>
          have hab : a = b := Sym2.mk_isDiag_iff.mp hs.2
          subst hab
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1.2⟩, rfl⟩
    have htot := Finset.sum_congr rfl hfib_size
    rw [Finset.sum_add_distrib, hsum, Finset.sum_boole, Nat.cast_id, hdiag_card,
      Finset.sum_const, smul_eq_mul, mul_comm] at htot
    exact htot.symm
  have hFix : Fix.card =
      if m % 2 = 1 then 1 else if c.val % 2 = 0 then 2 else 0 := by
    have hiff : ∀ x : ZMod m, x + x = c ↔ 2 * x.val = c.val ∨ 2 * x.val = c.val + m := by
      intro x
      have hxlt := ZMod.val_lt x
      have hclt := ZMod.val_lt c
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_add] at hv
        by_cases hlt : x.val + x.val < m
        · rw [Nat.mod_eq_of_lt hlt] at hv; left; omega
        · have hlt2 : x.val + x.val - m < m := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hv; right; omega
      · intro h
        apply ZMod.val_injective
        rw [ZMod.val_add]
        rcases h with h1 | h2
        · rw [show x.val + x.val = c.val by omega, Nat.mod_eq_of_lt hclt]
        · rw [show x.val + x.val = c.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hclt]
    by_cases hodd : m % 2 = 1
    · rw [ite_eq_left hodd]
      by_cases hce : c.val % 2 = 0
      · let x₀ : ZMod m := ((c.val / 2 : ℕ) : ZMod m)
        have hval0 : x₀.val = c.val / 2 :=
          ZMod.val_natCast_of_lt (by have := ZMod.val_lt c; omega)
        have hfilt : Fix = {x₀} := by
          ext x
          simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff]
          constructor
          · rintro (h1 | h2)
            · apply ZMod.val_injective; rw [hval0]; omega
            · omega
          · rintro rfl; left; rw [hval0]; omega
        rw [hfilt, Finset.card_singleton]
      · let x₀ : ZMod m := (((c.val + m) / 2 : ℕ) : ZMod m)
        have hval0 : x₀.val = (c.val + m) / 2 :=
          ZMod.val_natCast_of_lt (by have := ZMod.val_lt c; omega)
        have hfilt : Fix = {x₀} := by
          ext x
          simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff]
          constructor
          · rintro (h1 | h2)
            · omega
            · apply ZMod.val_injective; rw [hval0]; omega
          · rintro rfl; right; rw [hval0]; omega
        rw [hfilt, Finset.card_singleton]
    · rw [ite_eq_right hodd]
      have heven : m % 2 = 0 := by omega
      by_cases hce : c.val % 2 = 0
      · rw [ite_eq_left hce]
        let x₁ : ZMod m := ((c.val / 2 : ℕ) : ZMod m)
        let x₂ : ZMod m := (((c.val + m) / 2 : ℕ) : ZMod m)
        have hval1 : x₁.val = c.val / 2 :=
          ZMod.val_natCast_of_lt (by have := ZMod.val_lt c; omega)
        have hval2 : x₂.val = (c.val + m) / 2 :=
          ZMod.val_natCast_of_lt (by have := ZMod.val_lt c; omega)
        have hne12 : x₁ ≠ x₂ := fun h ↦ by
          have := congrArg ZMod.val h
          rw [hval1, hval2] at this
          have := NeZero.pos m; omega
        have hfilt : Fix = {x₁, x₂} := by
          ext x
          simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hiff]
          constructor
          · rintro (h1 | h2)
            · left; apply ZMod.val_injective; rw [hval1]; omega
            · right; apply ZMod.val_injective; rw [hval2]; omega
          · rintro (rfl | rfl)
            · left; rw [hval1]; omega
            · right; rw [hval2]; omega
        rw [hfilt, Finset.card_pair hne12]
      · rw [ite_eq_right hce]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ h
        rcases (hiff x).mp h with h1 | h2 <;> omega
  have hm_pos : 0 < m := NeZero.pos m
  change F.card = _
  by_cases hodd : m % 2 = 1
  · simp only [hodd, ite_true] at hFix ⊢; omega
  · by_cases hce : c.val % 2 = 0 <;>
      (simp only [hodd, hce, ite_true, ite_false] at hFix ⊢; omega)

/-- Exact count of all four-point delta vectors
$\{\delta_p + \delta_w - \delta_u - \delta_q \mid (u + q) - (p + w) = r\}$ on
$\mathbb{Z}/m\mathbb{Z}$ equals `abelianComplexityFormula m n` (with $r = n \bmod m$). -/
private theorem ncard_range_fourPointDelta_all [NeZero m] (hm : 2 ≤ m) (n : ℕ) :
    (Set.range fun t : ZMod m × ZMod m × ZMod m ↦
      fourPointDelta t.1 (t.2.1 + t.2.2 - t.1 - (n : ZMod m)) t.2.1 t.2.2).ncard =
      abelianComplexityFormula m n := by
  let r : ZMod m := (n : ZMod m)
  let f : ZMod m × ZMod m × ZMod m → (ZMod m → ℤ) :=
    fun t ↦ fourPointDelta t.1 (t.2.1 + t.2.2 - t.1 - r) t.2.1 t.2.2
  let v1 : ZMod m → (ZMod m → ℤ) := fun x y ↦ diracZ x y - diracZ (x + r) y
  let D : Finset (Sym2 (ZMod m) × Sym2 (ZMod m)) :=
    Finset.univ.filter fun AB ↦
      sym2Sum AB.2 = sym2Sum AB.1 + r ∧ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2
  let g : Sym2 (ZMod m) × Sym2 (ZMod m) → (ZMod m → ℤ) := fun AB ↦
    Sym2.lift ⟨fun p w ↦ Sym2.lift ⟨fun u q ↦ fourPointDelta p w u q, fun u q ↦ by
        ext y; simp only [fourPointDelta_apply]; ring⟩ AB.2,
      fun p w ↦ by
        induction AB.2 using Sym2.ind with
        | _ u q => ext y; simp only [Sym2.lift_mk, fourPointDelta_apply]; ring⟩ AB.1
  have hg_mk : ∀ p w u q : ZMod m,
      g (s(p, w), s(u, q)) = fourPointDelta p w u q := fun _ _ _ _ ↦ rfl
  -- Step 1: `g` is injective on `D` (`A` is positive support, `B` is negative support).
  have hg_inj : Set.InjOn g (D : Set (Sym2 (ZMod m) × Sym2 (ZMod m))) := by
    intro ab₁ hab₁ ab₂ hab₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hab₁ hab₂
    rcases ab₁ with ⟨A₁, B₁⟩; rcases ab₂ with ⟨A₂, B₂⟩
    induction A₁ using Sym2.ind with
    | _ p₁ w₁ =>
      induction B₁ using Sym2.ind with
      | _ u₁ q₁ =>
        induction A₂ using Sym2.ind with
        | _ p₂ w₂ =>
          induction B₂ using Sym2.ind with
          | _ u₂ q₂ =>
            obtain ⟨_, _, hdisj₁⟩ := hab₁
            obtain ⟨_, _, hdisj₂⟩ := hab₂
            have hpos_iff : ∀ {a b c d : ZMod m},
                (∀ x, x ∈ s(a, b) → x ∉ s(c, d)) →
                ∀ x : ZMod m, (0 < fourPointDelta a b c d x ↔ x = a ∨ x = b) ∧
                  (fourPointDelta a b c d x < 0 ↔ x = c ∨ x = d) := by
              intro a b c d hd x
              have hac : a ≠ c := fun h ↦ hd a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left c d)
              have had : a ≠ d := fun h ↦ hd a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_right c d)
              have hbc : b ≠ c := fun h ↦ hd b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_left c d)
              have hbd : b ≠ d := fun h ↦ hd b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_right c d)
              simp only [fourPointDelta_apply, diracZ_apply]
              constructor <;> (by_cases hxa : x = a <;> by_cases hxb : x = b <;>
                by_cases hxc : x = c <;> by_cases hxd : x = d <;> simp_all)
            have hpair_eq : ∀ {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod m},
                (∀ x, x ∈ s(a₁, b₁) → x ∉ s(c₁, d₁)) →
                (∀ x, x ∈ s(a₂, b₂) → x ∉ s(c₂, d₂)) →
                fourPointDelta a₁ b₁ c₁ d₁ = fourPointDelta a₂ b₂ c₂ d₂ →
                s(a₁, b₁) = s(a₂, b₂) := by
              intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hd₁ hd₂ heq'
              have h1 : a₁ = a₂ ∨ a₁ = b₂ :=
                ((hpos_iff hd₂ a₁).1).mp
                  (congrFun heq' a₁ ▸ ((hpos_iff hd₁ a₁).1).mpr (Or.inl rfl))
              have h2 : b₁ = a₂ ∨ b₁ = b₂ :=
                ((hpos_iff hd₂ b₁).1).mp
                  (congrFun heq' b₁ ▸ ((hpos_iff hd₁ b₁).1).mpr (Or.inr rfl))
              have h3 : a₂ = a₁ ∨ a₂ = b₁ :=
                ((hpos_iff hd₁ a₂).1).mp
                  ((congrFun heq' a₂).symm ▸ ((hpos_iff hd₂ a₂).1).mpr (Or.inl rfl))
              have h4 : b₂ = a₁ ∨ b₂ = b₁ :=
                ((hpos_iff hd₁ b₂).1).mp
                  ((congrFun heq' b₂).symm ▸ ((hpos_iff hd₂ b₂).1).mpr (Or.inr rfl))
              by_cases hab1 : a₁ = b₁
              · subst hab1
                have hab2 : a₂ = b₂ := by
                  rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> rfl
                subst hab2
                rcases h1 with rfl | rfl <;> rfl
              · by_cases hab2 : a₂ = b₂
                · subst hab2
                  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> exact absurd rfl hab1
                · rcases h1 with rfl | rfl <;> rcases h2 with hb | hb
                  · exact absurd hb (Ne.symm hab1)
                  · subst hb; rfl
                  · subst hb; exact Sym2.eq_swap
                  · exact absurd hb (Ne.symm hab1)
            have hA : s(p₁, w₁) = s(p₂, w₂) := hpair_eq hdisj₁ hdisj₂ heq
            have hneg_eq : fourPointDelta u₁ q₁ p₁ w₁ = fourPointDelta u₂ q₂ p₂ w₂ := by
              ext x
              have hx := congrFun heq x
              rw [hg_mk, hg_mk] at hx
              simp only [fourPointDelta_apply] at hx ⊢; linarith
            have hdisj₁' : ∀ x, x ∈ s(u₁, q₁) → x ∉ s(p₁, w₁) := fun x h1 h2 ↦ hdisj₁ x h2 h1
            have hdisj₂' : ∀ x, x ∈ s(u₂, q₂) → x ∉ s(p₂, w₂) := fun x h1 h2 ↦ hdisj₂ x h2 h1
            have hB : s(u₁, q₁) = s(u₂, q₂) := hpair_eq hdisj₁' hdisj₂' hneg_eq
            exact Prod.ext hA hB
  -- Step 2: `Set.range v1` and `g '' D` are disjoint (total positive weight is ≤ 1 vs = 2).
  have hdisj_img : Disjoint (Set.range v1) (g '' (D : Set (Sym2 (ZMod m) × Sym2 (ZMod m)))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x₀, rfl⟩ ⟨⟨A, B⟩, hAB, heq⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hAB
    induction A using Sym2.ind with
    | _ p w =>
      induction B using Sym2.ind with
      | _ u q =>
        obtain ⟨_, _, hdisj⟩ := hAB
        have hpu : p ≠ u := fun h ↦ hdisj p (Sym2.mem_mk_left p w) (h ▸ Sym2.mem_mk_left u q)
        have hpq : p ≠ q := fun h ↦ hdisj p (Sym2.mem_mk_left p w) (h ▸ Sym2.mem_mk_right u q)
        have hwu : w ≠ u := fun h ↦ hdisj w (Sym2.mem_mk_right p w) (h ▸ Sym2.mem_mk_left u q)
        have hwq : w ≠ q := fun h ↦ hdisj w (Sym2.mem_mk_right p w) (h ▸ Sym2.mem_mk_right u q)
        have hsum2 : ∑ x : ZMod m, max (v1 x₀ x) 0 = 2 := by
          have hval : ∀ x : ZMod m, max (v1 x₀ x) 0 =
              (if x = p then 1 else 0) + (if x = w then 1 else 0) := by
            intro x
            rw [← congrFun heq x, hg_mk]
            simp only [fourPointDelta_apply, diracZ_apply]
            by_cases hxp : x = p <;> by_cases hxw : x = w <;>
              by_cases hxu : x = u <;> by_cases hxq : x = q <;> simp_all
          simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          norm_num
        have hle1 : ∑ x : ZMod m, max (v1 x₀ x) 0 ≤ 1 := by
          have hpt : ∀ x : ZMod m, max (v1 x₀ x) 0 ≤ if x = x₀ then 1 else 0 := by
            intro x; simp only [v1, diracZ_apply]; split_ifs <;> omega
          calc ∑ x : ZMod m, max (v1 x₀ x) 0
              ≤ ∑ x : ZMod m, (if x = x₀ then (1 : ℤ) else 0) := Finset.sum_le_sum fun x _ ↦ hpt x
            _ = 1 := by simp
        omega
  -- Step 3: `Set.range f = Set.range v1 ∪ g '' D`.
  have hunion : Set.range f = Set.range v1 ∪ g '' (D : Set (Sym2 (ZMod m) × Sym2 (ZMod m))) := by
    ext hfn
    constructor
    · rintro ⟨⟨p, u, q⟩, rfl⟩
      let w := u + q - p - r
      by_cases hmem : (s(p, w), s(u, q)) ∈ D
      · exact Or.inr ⟨(s(p, w), s(u, q)), Finset.mem_coe.mpr hmem, rfl⟩
      · left
        have hsum : sym2Sum s(u, q) = sym2Sum s(p, w) + r := by
          simp only [sym2Sum, Sym2.lift_mk, w]; ring
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, hsum, true_and,
          not_forall, not_not, Sym2.mem_iff] at hmem
        obtain ⟨x, hx1, hx2⟩ := hmem
        rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2
        · have hpu : p = u := hx1.symm.trans hx2
          refine ⟨w, ?_⟩
          ext y
          simp only [v1, f, fourPointDelta_apply, w, hpu,
            show u + q - u - r = q - r by ring, show q - r + r = q by ring]
          ring
        · have hpq : p = q := hx1.symm.trans hx2
          refine ⟨w, ?_⟩
          ext y
          simp only [v1, f, fourPointDelta_apply, w, hpq,
            show u + q - q - r = u - r by ring, show u - r + r = u by ring]
          ring
        · have hwu : w = u := hx1.symm.trans hx2
          have hq : q = p + r := by dsimp only [w] at hwu; linear_combination hwu
          refine ⟨p, ?_⟩
          ext y
          simp only [v1, f, fourPointDelta_apply, hq, show u + (p + r) - p - r = u by ring]
          ring
        · have hwq : w = q := hx1.symm.trans hx2
          have hu : u = p + r := by dsimp only [w] at hwq; linear_combination hwq
          refine ⟨p, ?_⟩
          ext y
          simp only [v1, f, fourPointDelta_apply, hu, show p + r + q - p - r = q by ring]
          ring
    · rintro (⟨x₀, rfl⟩ | ⟨⟨A, B⟩, hAB, rfl⟩)
      · refine ⟨(x₀, x₀, x₀ + r), ?_⟩
        ext y
        simp only [f, v1, fourPointDelta_apply, show x₀ + (x₀ + r) - x₀ - r = x₀ by ring]; ring
      · rw [Finset.mem_coe, Finset.mem_filter] at hAB
        induction A using Sym2.ind with
        | _ p w =>
          induction B using Sym2.ind with
          | _ u q =>
            have hw : u + q - p - r = w := by
              have hsum : u + q = p + w + r := hAB.2.1
              linear_combination hsum
            exact ⟨(p, u, q), by simp only [f, hw]; rfl⟩
  rw [hunion, Set.ncard_union_eq hdisj_img (Set.finite_range v1) (D.finite_toSet.image g),
    Set.InjOn.ncard_image hg_inj, Set.ncard_coe_finset]
  -- Step 4: compute `D.card` by fibering over `s = sym2Sum A : ZMod m`.
  let Fib : ZMod m → Finset (Sym2 (ZMod m)) :=
    fun s ↦ Finset.univ.filter fun A : Sym2 (ZMod m) ↦ sym2Sum A = s
  have hFib_card : ∀ s : ZMod m, (Fib s).card =
      if m % 2 = 1 then (m + 1) / 2
      else if s.val % 2 = 0 then (m + 2) / 2
      else m / 2 := fun s ↦ card_sym2Sum_fiber s
  have hD_fiber : D.card = ∑ s : ZMod m,
      ((Fib s ×ˢ Fib (s + r)).filter fun AB ↦ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2).card := by
    have hpart : D = Finset.univ.biUnion fun s : ZMod m ↦
        (Fib s ×ˢ Fib (s + r)).filter fun AB ↦ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2 := by
      ext ⟨A, B⟩
      simp only [D, Fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · rintro ⟨hsum, hdisj⟩
        exact ⟨sym2Sum A, ⟨rfl, hsum⟩, hdisj⟩
      · rintro ⟨s, ⟨rfl, hsum⟩, hdisj⟩
        exact ⟨hsum, hdisj⟩
    have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod m)) fun s ↦
        (Fib s ×ˢ Fib (s + r)).filter fun AB ↦ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2 := by
      intro s₁ _ s₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨A, B⟩ h1 h2
      simp only [Fib, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.1.symm.trans h2.1.1)
    rw [hpart, Finset.card_biUnion hpw]
  rw [hD_fiber]
  have hr0_iff : r = 0 ↔ n % m = 0 := by
    simp only [r, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases hr0 : r = 0
  · have hmod0 : n % m = 0 := hr0_iff.mp hr0
    have hv1_card : (Set.range v1).ncard = 1 := by
      have hconst : Set.range v1 = {0} := by
        ext hfn; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨x₀, h⟩ ↦ by rw [← h]; ext y; simp [v1, hr0],
          fun h ↦ ⟨0, by rw [h]; ext y; simp [v1, hr0]⟩⟩
      rw [hconst, Set.ncard_singleton]
    have hfib_eq : ∀ s : ZMod m,
        ((Fib s ×ˢ Fib (s + r)).filter fun AB ↦ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2).card =
          (Fib s).card * ((Fib s).card - 1) := by
      intro s
      rw [hr0, add_zero]
      have hiff : ∀ AB ∈ Fib s ×ˢ Fib s, (∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2) ↔ AB.1 ≠ AB.2 := by
        rintro ⟨A, B⟩ hAB
        simp only [Fib, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
        induction A using Sym2.ind with
        | _ a₁ b₁ =>
          induction B using Sym2.ind with
          | _ a₂ b₂ =>
            have hs1 : a₁ + b₁ = s := hAB.1
            have hs2 : a₂ + b₂ = s := hAB.2
            constructor
            · intro h heq
              exact h a₁ (Sym2.mem_mk_left a₁ b₁) (heq ▸ Sym2.mem_mk_left a₁ b₁)
            · intro hne x hx1 hx2
              apply hne
              rw [Sym2.mem_iff] at hx1 hx2
              rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
              · have : b₁ = b₂ := by linear_combination hs1 - hs2
                rw [this]
              · have : b₁ = a₂ := by linear_combination hs1 - hs2
                rw [this]; exact Sym2.eq_swap
              · have : a₁ = b₂ := by linear_combination hs1 - hs2
                rw [this]; exact Sym2.eq_swap
              · have : a₁ = a₂ := by linear_combination hs1 - hs2
                rw [this]
      have hcard_all : ((Fib s ×ˢ Fib s).filter fun AB ↦ AB.1 ≠ AB.2).card + (Fib s).card =
          (Fib s).card * (Fib s).card := by
        have hdiag : ((Fib s ×ˢ Fib s).filter fun AB ↦ AB.1 = AB.2).card = (Fib s).card := by
          refine Finset.card_bij (fun AB _ ↦ AB.1) ?_ ?_ ?_
          · intro AB hAB; exact (Finset.mem_product.mp (Finset.mem_filter.mp hAB).1).1
          · intro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
            have e1 : A₁ = B₁ := (Finset.mem_filter.mp h1).2
            have e2 : A₂ = B₂ := (Finset.mem_filter.mp h2).2
            exact Prod.ext heq (e1.symm.trans (heq.trans e2))
          · intro A hA
            exact ⟨(A, A), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hA⟩, rfl⟩, rfl⟩
        have hsum := Finset.card_filter_add_card_filter_not
          (s := Fib s ×ˢ Fib s) (fun AB ↦ AB.1 = AB.2)
        rw [hdiag, Finset.card_product] at hsum
        linarith
      rw [Finset.filter_congr hiff]
      have hge1 : 1 ≤ (Fib s).card := by
        have hc := hFib_card s
        by_cases h1 : m % 2 = 1
        · simp only [h1, ite_true] at hc; omega
        · by_cases h2 : s.val % 2 = 0 <;> (simp only [h1, h2, ite_true, ite_false] at hc; omega)
      zify [hge1] at hcard_all ⊢
      linarith
    rw [hv1_card]
    simp_rw [hfib_eq, hFib_card]
    simp only [abelianComplexityFormula_def, hmod0, ite_true]
    by_cases hodd : m % 2 = 1
    · simp only [hodd, ite_true, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · have h1 : (m + 1) / 2 = k + 1 := by omega
        have h3 : m * (m ^ 2 - 1) / 4 = m * (k * (k + 1)) := by
          have : m ^ 2 - 1 = 4 * (k * (k + 1)) := by
            rw [hk, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, Nat.add_sub_cancel]
          rw [this, show m * (4 * (k * (k + 1))) = 4 * (m * (k * (k + 1))) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        rw [h1, Nat.add_sub_cancel, h3]; ring
    · simp only [hodd, ite_false]
      have heven : m % 2 = 0 := by omega
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hcnt_even : (Finset.univ.filter fun s : ZMod m ↦ s.val % 2 = 0).card = k := by
        rw [← Finset.card_range k]
        refine Finset.card_bij (fun s _ ↦ s.val / 2) ?_ ?_ ?_
        · intro s _; rw [Finset.mem_range]; have := ZMod.val_lt s; omega
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_filter] at hs₁ hs₂
          apply ZMod.val_injective; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨((2 * j : ℕ) : ZMod m), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast_of_lt (by omega)]; omega
          · rw [ZMod.val_natCast_of_lt (by omega)]; omega
      have hcnt_odd : (Finset.univ.filter fun s : ZMod m ↦ ¬ (s.val % 2 = 0)).card = k := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod m))) (fun s : ZMod m ↦ s.val % 2 = 0)
        rw [hcnt_even, Finset.card_univ, ZMod.card] at htot; omega
      have h1 : (m + 2) / 2 = k + 1 := by omega
      have h2 : m / 2 = k := by omega
      rw [h1, h2]
      have hcongr0 : ∑ x : ZMod m,
            (if x.val % 2 = 0 then k + 1 else k) * ((if x.val % 2 = 0 then k + 1 else k) - 1) =
          ∑ x : ZMod m, if x.val % 2 = 0 then (k + 1) * k else k * (k - 1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      rw [hcongr0, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcnt_even, hcnt_odd,
        smul_eq_mul, smul_eq_mul]
      have h3 : m ^ 3 / 4 = 2 * k ^ 3 := by
        rw [hk, show (2 * k) ^ 3 = 4 * (2 * k ^ 3) by ring, Nat.mul_div_cancel_left _ (by omega)]
      rw [h3]
      have hk1 : 1 ≤ k := by omega
      zify [hk1]; ring
  · have hmod_ne : n % m ≠ 0 := mt hr0_iff.mpr hr0
    have hv1_inj : Function.Injective v1 := by
      intro x₁ x₂ heq
      have h := congrFun heq x₁
      simp only [v1, diracZ_apply] at h
      have hne1 : x₁ ≠ x₁ + r := fun h0 ↦ hr0 (by linear_combination -h0)
      rw [ite_eq_right hne1, sub_zero] at h
      by_contra h12
      rw [ite_eq_right h12, zero_sub] at h
      split_ifs at h <;> omega
    have hv1_card : (Set.range v1).ncard = m := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hv1_inj, Set.ncard_univ,
        Nat.card_eq_fintype_card, ZMod.card]
    have hfib_ne : ∀ s : ZMod m,
        ((Fib s ×ˢ Fib (s + r)).filter fun AB ↦ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2).card + m =
          (Fib s).card * (Fib (s + r)).card := by
      intro s
      have hnon : ((Fib s ×ˢ Fib (s + r)).filter fun AB ↦
          ¬ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2).card = m := by
        suffices hbij : ((Fib s ×ˢ Fib (s + r)).filter fun AB ↦
            ¬ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2).card =
            (Finset.univ : Finset (ZMod m)).card by
          rw [hbij, Finset.card_univ, ZMod.card]
        symm
        refine Finset.card_bij (fun x _ ↦ (s(x, s - x), s(x, s + r - x))) ?_ ?_ ?_
        · intro x _
          rw [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_sub_cancel x s⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_sub_cancel x (s + r)⟩⟩, ?_⟩
          intro hall
          exact hall x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        · intro x₁ _ x₂ _ heq
          have h1 : x₁ ∈ s(x₂, s - x₂) := by
            rw [← (Prod.mk.inj heq).1]; exact Sym2.mem_mk_left _ _
          have h2 : x₁ ∈ s(x₂, s + r - x₂) := by
            rw [← (Prod.mk.inj heq).2]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp h1 with h1 | h1
          · exact h1
          · rcases Sym2.mem_iff.mp h2 with h2 | h2
            · exact h2
            · exfalso; exact hr0 (by linear_combination h1 - h2)
        · intro ⟨A, B⟩ hAB
          obtain ⟨hprod, hnot⟩ := Finset.mem_filter.mp hAB
          push Not at hnot
          obtain ⟨x, hxA, hxB⟩ := hnot
          have hA : sym2Sum A = s := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
          have hB : sym2Sum B = s + r := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
          have eq_of_mem_sum : ∀ {S : Sym2 (ZMod m)} {t : ZMod m},
              x ∈ S → sym2Sum S = t → S = s(x, t - x) := by
            intro S t hxm hst
            induction S using Sym2.ind with
            | _ a b =>
              rcases Sym2.mem_iff.mp hxm with rfl | rfl
              · have : b = t - x := eq_sub_of_add_eq' hst; rw [this]
              · have : a = t - x := eq_sub_of_add_eq hst; rw [this]; exact Sym2.eq_swap
          exact ⟨x, Finset.mem_univ x,
            Prod.ext (eq_of_mem_sum hxA hA).symm (eq_of_mem_sum hxB hB).symm⟩
      have htot := Finset.card_filter_add_card_filter_not
        (s := Fib s ×ˢ Fib (s + r)) (fun AB ↦ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2)
      rw [hnon, Finset.card_product] at htot
      exact htot
    have hsum_eq : (∑ s : ZMod m,
          ((Fib s ×ˢ Fib (s + r)).filter fun AB ↦ ∀ x : ZMod m, x ∈ AB.1 → x ∉ AB.2).card) +
        m * m = ∑ s : ZMod m, (Fib s).card * (Fib (s + r)).card := by
      have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod m))) rfl fun s _ ↦ hfib_ne s
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h
      exact h
    rw [hv1_card]
    simp_rw [hFib_card] at hsum_eq
    simp only [abelianComplexityFormula_def, hmod_ne, ite_false]
    by_cases hodd : m % 2 = 1
    · simp only [hodd, ite_true, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul] at hsum_eq ⊢
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · have h1 : (m + 1) / 2 = k + 1 := by omega
        have h2 : m * (m - 1) ^ 2 / 4 = m * k ^ 2 := by
          have : (m - 1) ^ 2 = 4 * k ^ 2 := by rw [hk, Nat.add_sub_cancel]; ring
          rw [this, show m * (4 * k ^ 2) = 4 * (m * k ^ 2) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        rw [h1] at hsum_eq
        rw [h2]
        have hstep : m * ((k + 1) * (k + 1)) = m * k ^ 2 + m * m := by
          rw [hk]; ring
        omega
    · simp only [hodd, ite_false] at hsum_eq ⊢
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have h1 : (m + 2) / 2 = k + 1 := by omega
      have h2 : m / 2 = k := by omega
      rw [h1, h2] at hsum_eq
      have hcnt_even : (Finset.univ.filter fun s : ZMod m ↦ s.val % 2 = 0).card = k := by
        rw [← Finset.card_range k]
        refine Finset.card_bij (fun s _ ↦ s.val / 2) ?_ ?_ ?_
        · intro s _; rw [Finset.mem_range]; have := ZMod.val_lt s; omega
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_filter] at hs₁ hs₂; apply ZMod.val_injective; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨((2 * j : ℕ) : ZMod m),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩,
            by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
      have hcnt_odd : (Finset.univ.filter fun s : ZMod m ↦ ¬ (s.val % 2 = 0)).card = k := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod m))) (fun s : ZMod m ↦ s.val % 2 = 0)
        rw [hcnt_even, Finset.card_univ, ZMod.card] at htot; omega
      have hr_val : r.val = n % m := ZMod.val_natCast m n
      have hpar_add : ∀ s : ZMod m, (s + r).val % 2 = (s.val + r.val) % 2 := by
        intro s
        rw [ZMod.val_add]
        have hs_lt : s.val < 2 * k := hk ▸ ZMod.val_lt s
        have hr_lt : r.val < 2 * k := hk ▸ ZMod.val_lt r
        by_cases hlt : s.val + r.val < m
        · rw [Nat.mod_eq_of_lt hlt]
        · have hmod : (s.val + r.val) % m = s.val + r.val - 2 * k := by
            rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]
            exact congrArg (s.val + r.val - ·) hk
          rw [hmod]; omega
      by_cases hre : n % m % 2 = 0
      · rw [ite_eq_left hre]
        have hsame : ∀ s : ZMod m, (s + r).val % 2 = 0 ↔ s.val % 2 = 0 := fun s ↦ by
          rw [hpar_add s, hr_val]; omega
        have hrhs : ∑ s : ZMod m, (if s.val % 2 = 0 then k + 1 else k) *
              (if (s + r).val % 2 = 0 then k + 1 else k) =
            k * ((k + 1) * (k + 1)) + k * (k * k) := by
          have hcongr : ∑ s : ZMod m, (if s.val % 2 = 0 then k + 1 else k) *
                (if (s + r).val % 2 = 0 then k + 1 else k) =
              ∑ s : ZMod m, if s.val % 2 = 0 then (k + 1) * (k + 1) else k * k := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hs : s.val % 2 = 0
            · simp [hs, (hsame s).mpr hs]
            · simp [hs, mt (hsame s).mp hs]
          rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcnt_even, hcnt_odd,
            smul_eq_mul, smul_eq_mul]
        rw [hrhs] at hsum_eq
        have hdiv : (m * (m - 1) ^ 2 + 5 * m) / 4 = 2 * k ^ 3 - 2 * k ^ 2 + 3 * k := by
          have hk1 : 1 ≤ k := by omega
          have hle : 2 * k ^ 2 ≤ 2 * k ^ 3 := by nlinarith
          have hnum : m * (m - 1) ^ 2 + 5 * m = 4 * (2 * k ^ 3 - 2 * k ^ 2 + 3 * k) := by
            rw [hk]; zify [hle, (by omega : 1 ≤ 2 * k)]; ring
          rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv]
        have hk1 : 1 ≤ k := by omega
        have halg : m + (k * ((k + 1) * (k + 1)) + k * (k * k) - m * m) =
            2 * k ^ 3 - 2 * k ^ 2 + 3 * k := by
          rw [hk]
          have hle1 : 2 * k * (2 * k) ≤ k * ((k + 1) * (k + 1)) + k * (k * k) := by nlinarith
          have hle2 : 2 * k ^ 2 ≤ 2 * k ^ 3 := by nlinarith
          zify [hle1, hle2]; ring
        omega
      · rw [ite_eq_right hre]
        have hopp : ∀ s : ZMod m, (s + r).val % 2 = 0 ↔ ¬ (s.val % 2 = 0) := fun s ↦ by
          rw [hpar_add s, hr_val]; omega
        have hrhs : ∑ s : ZMod m, (if s.val % 2 = 0 then k + 1 else k) *
              (if (s + r).val % 2 = 0 then k + 1 else k) =
            m * (k * (k + 1)) := by
          have hcongr : ∑ s : ZMod m, (if s.val % 2 = 0 then k + 1 else k) *
                (if (s + r).val % 2 = 0 then k + 1 else k) =
              ∑ _ : ZMod m, k * (k + 1) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hs : s.val % 2 = 0
            · rw [ite_eq_left hs, ite_eq_right (by rw [hopp s]; exact not_not.mpr hs), mul_comm]
            · rw [ite_eq_right hs, ite_eq_left ((hopp s).mpr hs)]
          rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
        rw [hrhs] at hsum_eq
        have hk1 : 1 ≤ k := by omega
        have hdiv : m ^ 2 * (m - 2) / 4 = 2 * k ^ 2 * (k - 1) := by
          have hnum : m ^ 2 * (m - 2) = 4 * (2 * k ^ 2 * (k - 1)) := by
            rw [hk]; zify [hk1, (by omega : 2 ≤ 2 * k)]; ring
          rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv]
        have halg : m * (k * (k + 1)) = 2 * k ^ 2 * (k - 1) + m * m := by
          rw [hk]; zify [hk1]; ring
        omega

/-- For every $m \ge 2$ and every $n \ge m$, the abelian ($1$-binomial) complexity of the
generalized Thue–Morse word $\mathbf{t}_m$ equals `abelianComplexityFormula m n`. -/
theorem binomialComplexity_one_eq [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : m ≤ n) :
    InfiniteWord.binomialComplexity (word m) 1 n = abelianComplexityFormula m n := by
  rw [InfiniteWord.binomialComplexity_one_eq_ncard_image_parikhVector]
  have hinj : Set.InjOn parikhDiff
      (List.parikhVector '' InfiniteWord.oneSidedLanguageOfLength (word m) n) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hdiff
    have hl1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₁
    have hl2 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₂
    exact (parikhVector_eq_iff_parikhDiff_eq (hl1.trans hl2.symm)).mpr hdiff
  have hdiff_img : parikhDiff ''
        (List.parikhVector '' InfiniteWord.oneSidedLanguageOfLength (word m) n) =
      Set.range fun t : ZMod m × ZMod m × ZMod m ↦
        fourPointDelta t.1 (t.2.1 + t.2.2 - t.1 - (n : ZMod m)) t.2.1 t.2.2 := by
    ext f
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(word m i, word m (i / m), word m (i + n - 1) + 1), ?_⟩
      exact (parikhDiff_infSlice_word hm i (by omega : 1 ≤ n)).symm
    · rintro ⟨⟨p, u, q⟩, rfl⟩
      obtain ⟨i, _, hdiff⟩ := (exists_infSlice_word_with_parikhDiff hm hn p u q).1
      exact ⟨List.parikhVector (InfiniteWord.infSlice (word m) i n),
        ⟨InfiniteWord.infSlice (word m) i n, ⟨i, rfl⟩, rfl⟩, hdiff⟩
  rw [← Set.InjOn.ncard_image hinj, hdiff_img]
  exact ncard_range_fourPointDelta_all hm n

end ChenWenTheorem

end Papers.arxiv_2112_05347
