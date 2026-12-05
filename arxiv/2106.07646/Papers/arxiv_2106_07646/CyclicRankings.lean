module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Comments on Sen's restricted
   preferences and rational choice", arXiv:2106.07646 (v1), https://arxiv.org/abs/2106.07646.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07646.GuilbaudVoting
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# $\mathbb{Z}/6\mathbb{Z}$ Labeling of Three-Candidate Rankings and Tournament Dichotomy

This module formalizes the cyclic $\mathbb{Z}/6\mathbb{Z}$ indexing of the six linear orders on
three candidates $\{a, b, c\}$ from Labib Haddad, *"Comments on Sen's restricted preferences and
rational choice"* (`arXiv:2106.07646v1`), Section "The problem" (lines 154–188), together with the
classification of three-element tournaments into linear orders and directed $3$-cycles.

## Main declarations

- `Papers.arxiv_2106_07646.candA`, `candB`, `candC`: canonical indices `0, 1, 2 : Fin 3` for the
  candidates $a, b, c$.
- `Papers.arxiv_2106_07646.ranking`, `Papers.arxiv_2106_07646.zmodSixEquivLinearOrder`,
  `Papers.arxiv_2106_07646.rankingVia`: the bijection `ZMod 6 ≃ LinearOrder (Fin 3)` (and via
  `Fin 3 ≃ C` on any three-element type `C`) labeling `1..6` (`6 = 0` in `ZMod 6`).
- `Papers.arxiv_2106_07646.topCand`, `secondCand`, `bottomCand`: first-, second-, and third-ranked
  candidates of ranking `p : ZMod 6`, neighbor swap identities (`p` vs `p + 1`), opposite-order
  duality (`p` vs `p + 3`), and the second-rank characterization `secondCand_eq_iff_sub_eq_three`.
- `Papers.arxiv_2106_07646.errata_secondCand_one_eq_four_and_add_ne_three`,
  `Papers.arxiv_2106_07646.errata_add_eq_three_secondCand_one_ne_two`: counterexamples to both
  directions of the compiled paper's `p + q = 3` statement at line 184.
- `Papers.arxiv_2106_07646.IsCyclicThree`, `isTrans_iff_not_isCyclicThree`,
  `isTrans_iff_exists_ranking`: trichotomy/dichotomy for tournaments on three candidates.

## Source correspondence

- `main.tex`, Section "The problem" (lines 154–188): `ranking`,
  `zmodSixEquivLinearOrder`, `ranking_succ_same_top_or_bottom`, `ranking_add_three_lt_iff`,
  `secondCand_eq_iff_sub_eq_three`, `isTrans_iff_exists_ranking`, `isTrans_iff_not_isCyclicThree`.

## Formalization Notes

- At `main.tex:184`, the text asserts that two distinct rankings
  $p$ and $q$ share the same second-rank candidate iff $p + q = 3$ ("i.e., when the two rankings
  $p$ and $q$ are opposite"). In $\mathbb{Z}/6\mathbb{Z}$, opposition is $p - q = 3$
  (equivalently $q = p + 3$); both directions of $p + q = 3$ fail (`1` and `4` share $b$ with
  $1 + 4 \neq 3$, while `1 + 2 = 3` have distinct middle candidates $b \neq c$). See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2106_07646

public section

/-! ### 1. Six Linear Orders on Three Candidates Labeled by `ZMod 6` -/

section ZModSixOrders

/-- Canonical index for candidate `a` in `Fin 3`. -/
abbrev candA : Fin 3 := 0

/-- Canonical index for candidate `b` in `Fin 3`. -/
abbrev candB : Fin 3 := 1

/-- Canonical index for candidate `c` in `Fin 3`. -/
abbrev candC : Fin 3 := 2

/-- Score function `Fin 3 → Fin 3` for profile `p : ZMod 6`, assigning `2` to the first-ranked
candidate, `1` to the second-ranked, and `0` to the last-ranked:
- `1`: `a > b > c`
- `2`: `a > c > b`
- `3`: `c > a > b`
- `4`: `c > b > a`
- `5`: `b > c > a`
- `6 (= 0)`: `b > a > c` -/
def rankScore (p : ZMod 6) (x : Fin 3) : Fin 3 :=
  match p.val, x with
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 2
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2
  | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 1
  | _, 0 => 1 | _, 1 => 2 | _, 2 => 0

/-- Definitional unfolding of `rankScore`. -/
lemma rankScore_def (p : ZMod 6) (x : Fin 3) :
    rankScore p x =
      match p.val, x with
      | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1
      | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 2
      | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2
      | 5, 0 => 0 | 5, 1 => 2 | 5, 2 => 1
      | _, 0 => 1 | _, 1 => 2 | _, 2 => 0 := by
  rfl

private lemma finSixCases {P : ZMod 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (p : ZMod 6) : P p := by
  rcases p with ⟨i, hi⟩
  interval_cases i
  exacts [h0, h1, h2, h3, h4, h5]

private lemma finThreeCases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  rcases x with ⟨i, hi⟩
  interval_cases i
  exacts [h0, h1, h2]

/-- Score of `x` under ranking `0 (= 6)`. -/
@[simp] theorem rankScore_zero (x : Fin 3) :
    rankScore 0 x = match x with | 0 => 1 | 1 => 2 | 2 => 0 := by
  induction x using finThreeCases <;> rfl

/-- Score of `x` under ranking `1`. -/
@[simp] theorem rankScore_one (x : Fin 3) :
    rankScore 1 x = match x with | 0 => 2 | 1 => 1 | 2 => 0 := by
  induction x using finThreeCases <;> rfl

/-- Score of `x` under ranking `2`. -/
@[simp] theorem rankScore_two (x : Fin 3) :
    rankScore 2 x = match x with | 0 => 2 | 1 => 0 | 2 => 1 := by
  induction x using finThreeCases <;> rfl

/-- Score of `x` under ranking `3`. -/
@[simp] theorem rankScore_three (x : Fin 3) :
    rankScore 3 x = match x with | 0 => 1 | 1 => 0 | 2 => 2 := by
  induction x using finThreeCases <;> rfl

/-- Score of `x` under ranking `4`. -/
@[simp] theorem rankScore_four (x : Fin 3) :
    rankScore 4 x = match x with | 0 => 0 | 1 => 1 | 2 => 2 := by
  induction x using finThreeCases <;> rfl

/-- Score of `x` under ranking `5`. -/
@[simp] theorem rankScore_five (x : Fin 3) :
    rankScore 5 x = match x with | 0 => 0 | 1 => 2 | 2 => 1 := by
  induction x using finThreeCases <;> rfl

/-- Every score map `rankScore p` is injective. -/
theorem rankScore_injective (p : ZMod 6) : Function.Injective (rankScore p) := by
  intro x y h
  induction p using finSixCases <;>
    induction x using finThreeCases <;>
    induction y using finThreeCases <;>
    simp_all

/-- The linear order on `Fin 3` corresponding to profile label `p : ZMod 6`. -/
@[instance_reducible]
def ranking (p : ZMod 6) : LinearOrder (Fin 3) :=
  LinearOrder.lift' (rankScore p) (rankScore_injective p)

/-- Definitional unfolding of `ranking`. -/
lemma ranking_def (p : ZMod 6) :
    ranking p = LinearOrder.lift' (rankScore p) (rankScore_injective p) := by
  rfl

/-- Strict order characterization for `ranking p`: `x < y` in `ranking p` iff
`rankScore p x < rankScore p y`. -/
theorem ranking_lt_iff (p : ZMod 6) (x y : Fin 3) :
    @LT.lt (Fin 3) (ranking p).toLT x y ↔ rankScore p x < rankScore p y := by
  rw [ranking_def]
  exact Iff.rfl

/-- Distinct labels in `ZMod 6` define distinct linear orders on `Fin 3`. -/
theorem ranking_injective : Function.Injective ranking := by
  intro p q hpq
  have hlt : ∀ x y : Fin 3, rankScore p x < rankScore p y ↔ rankScore q x < rankScore q y := by
    intro x y
    rw [← ranking_lt_iff, ← ranking_lt_iff, hpq]
  have h01 := hlt 0 1
  have h12 := hlt 1 2
  have h02 := hlt 0 2
  induction p using finSixCases <;>
    induction q using finSixCases <;>
    simp_all

private lemma lt_trichotomy_fin3 (l : LinearOrder (Fin 3)) (x y : Fin 3) (hne : x ≠ y) :
    @LT.lt (Fin 3) l.toLT x y ∨ @LT.lt (Fin 3) l.toLT y x :=
  @lt_or_gt_of_ne (Fin 3) l x y hne

private def decodeLinearOrder (l : LinearOrder (Fin 3)) : ZMod 6 :=
  if @LT.lt (Fin 3) l.toLT 1 0 ∧ @LT.lt (Fin 3) l.toLT 2 1 then 1
  else if @LT.lt (Fin 3) l.toLT 2 0 ∧ @LT.lt (Fin 3) l.toLT 1 2 then 2
  else if @LT.lt (Fin 3) l.toLT 0 2 ∧ @LT.lt (Fin 3) l.toLT 1 0 then 3
  else if @LT.lt (Fin 3) l.toLT 1 2 ∧ @LT.lt (Fin 3) l.toLT 0 1 then 4
  else if @LT.lt (Fin 3) l.toLT 2 1 ∧ @LT.lt (Fin 3) l.toLT 0 2 then 5
  else 0

private lemma decodeLinearOrder_ranking (p : ZMod 6) : decodeLinearOrder (ranking p) = p := by
  induction p using finSixCases <;> simp [decodeLinearOrder, ranking_lt_iff]

private lemma mem_three_distinct {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (u : Fin 3) : u = a ∨ u = b ∨ u = c := by
  induction u using finThreeCases <;>
    induction a using finThreeCases <;>
    induction b using finThreeCases <;>
    induction c using finThreeCases <;>
    simp_all

private lemma ranking_eq_of_chain (l : LinearOrder (Fin 3)) (p : ZMod 6)
    (a b c : Fin 3)
    (h1 : @LT.lt (Fin 3) l.toLT b a) (h2 : @LT.lt (Fin 3) l.toLT c b)
    (hp1 : rankScore p b < rankScore p a) (hp2 : rankScore p c < rankScore p b) :
    ranking p = l := by
  refine LinearOrder.ext_lt fun x y ↦ ?_
  have h3 : @LT.lt (Fin 3) l.toLT c a := @lt_trans (Fin 3) l.toPreorder c b a h2 h1
  have hp3 : rankScore p c < rankScore p a := lt_trans hp2 hp1
  have hasym : ∀ u v : Fin 3, @LT.lt (Fin 3) l.toLT u v → ¬ @LT.lt (Fin 3) l.toLT v u :=
    fun u v h ↦ @lt_asymm (Fin 3) l.toPreorder u v h
  have hpasym : ∀ u v : Fin 3, rankScore p u < rankScore p v → ¬ rankScore p v < rankScore p u :=
    fun u v h ↦ lt_asymm h
  have hab : a ≠ b := fun h ↦ absurd h1 (h ▸ @lt_irrefl (Fin 3) l.toPreorder a)
  have hbc : b ≠ c := fun h ↦ absurd h2 (h ▸ @lt_irrefl (Fin 3) l.toPreorder b)
  have hac : a ≠ c := fun h ↦ absurd h3 (h ▸ @lt_irrefl (Fin 3) l.toPreorder a)
  rw [ranking_lt_iff]
  rcases mem_three_distinct hab hbc hac x with rfl | rfl | rfl <;>
    rcases mem_three_distinct hab hbc hac y with rfl | rfl | rfl
  all_goals first
    | exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (@lt_irrefl (Fin 3) l.toPreorder _)⟩
    | exact ⟨fun _ ↦ h1, fun _ ↦ hp1⟩
    | exact ⟨fun _ ↦ h2, fun _ ↦ hp2⟩
    | exact ⟨fun _ ↦ h3, fun _ ↦ hp3⟩
    | exact ⟨fun h ↦ absurd h (hpasym _ _ hp1), fun h ↦ absurd h (hasym _ _ h1)⟩
    | exact ⟨fun h ↦ absurd h (hpasym _ _ hp2), fun h ↦ absurd h (hasym _ _ h2)⟩
    | exact ⟨fun h ↦ absurd h (hpasym _ _ hp3), fun h ↦ absurd h (hasym _ _ h3)⟩

private lemma ranking_decodeLinearOrder (l : LinearOrder (Fin 3)) :
    ranking (decodeLinearOrder l) = l := by
  have hasym : ∀ u v : Fin 3, @LT.lt (Fin 3) l.toLT u v → ¬ @LT.lt (Fin 3) l.toLT v u :=
    fun u v h ↦ @lt_asymm (Fin 3) l.toPreorder u v h
  have htr : ∀ u v w : Fin 3,
      @LT.lt (Fin 3) l.toLT u v → @LT.lt (Fin 3) l.toLT v w → @LT.lt (Fin 3) l.toLT u w :=
    fun u v w ↦ @lt_trans (Fin 3) l.toPreorder u v w
  rcases lt_trichotomy_fin3 l 0 1 (by decide) with h01 | h10 <;>
    rcases lt_trichotomy_fin3 l 1 2 (by decide) with h12 | h21 <;>
    rcases lt_trichotomy_fin3 l 0 2 (by decide) with h02 | h20
  · have h10 := hasym _ _ h01
    have h21 := hasym _ _ h12
    have h20 := hasym _ _ h02
    have hd : decodeLinearOrder l = 4 := by
      simp only [decodeLinearOrder, h10, h21, h20, h12, h01,
        and_self, and_false, false_and, ↓reduceIte]
    rw [hd]
    exact ranking_eq_of_chain l 4 2 1 0 h12 h01 (by decide) (by decide)
  · exact absurd (htr 0 1 2 h01 h12) (hasym 2 0 h20)
  · have h10 := hasym _ _ h01
    have h12 := hasym _ _ h21
    have hd : decodeLinearOrder l = 5 := by
      simp only [decodeLinearOrder, h10, h12, h21, h02, and_self, and_false, false_and, ↓reduceIte]
    rw [hd]
    exact ranking_eq_of_chain l 5 1 2 0 h21 h02 (by decide) (by decide)
  · have h10 := hasym _ _ h01
    have h12 := hasym _ _ h21
    have h02 := hasym _ _ h20
    have hd : decodeLinearOrder l = 0 := by
      simp only [decodeLinearOrder, h10, h12, h02, and_false, false_and, ↓reduceIte]
    rw [hd]
    exact ranking_eq_of_chain l 0 1 0 2 h01 h20 (by decide) (by decide)
  · have h21 := hasym _ _ h12
    have h20 := hasym _ _ h02
    have hd : decodeLinearOrder l = 3 := by
      simp only [decodeLinearOrder, h21, h20, h02, h10, and_self, and_false, false_and, ↓reduceIte]
    rw [hd]
    exact ranking_eq_of_chain l 3 2 0 1 h02 h10 (by decide) (by decide)
  · have h21 := hasym _ _ h12
    have hd : decodeLinearOrder l = 2 := by
      simp only [decodeLinearOrder, h21, h20, h12, and_self, and_false, ↓reduceIte]
    rw [hd]
    exact ranking_eq_of_chain l 2 0 2 1 h20 h12 (by decide) (by decide)
  · exact absurd (htr 2 1 0 h21 h10) (hasym 0 2 h02)
  · have hd : decodeLinearOrder l = 1 := by
      simp only [decodeLinearOrder, h10, h21, and_self, ↓reduceIte]
    rw [hd]
    exact ranking_eq_of_chain l 1 0 1 2 h10 h21 (by decide) (by decide)

/-- Canonical bijection `ZMod 6 ≃ LinearOrder (Fin 3)` sending `p` to `ranking p`. -/
def zmodSixEquivLinearOrder : ZMod 6 ≃ LinearOrder (Fin 3) where
  toFun := ranking
  invFun := decodeLinearOrder
  left_inv := decodeLinearOrder_ranking
  right_inv := ranking_decodeLinearOrder

/-- Forward application of `zmodSixEquivLinearOrder`. -/
@[simp]
theorem zmodSixEquivLinearOrder_apply (p : ZMod 6) :
    zmodSixEquivLinearOrder p = ranking p := by
  exact rfl

/-- Every linear order on `Fin 3` equals `ranking p` for a unique `p : ZMod 6`. -/
theorem existsUnique_ranking (l : LinearOrder (Fin 3)) : ∃! p : ZMod 6, ranking p = l := by
  refine ⟨zmodSixEquivLinearOrder.symm l, ?_, fun _ hp ↦ ?_⟩
  · have h := zmodSixEquivLinearOrder.apply_symm_apply l
    simpa only [zmodSixEquivLinearOrder_apply] using h
  · have h := zmodSixEquivLinearOrder.apply_symm_apply l
    rw [zmodSixEquivLinearOrder_apply] at h
    exact ranking_injective (hp.trans h.symm)

/-- Lift `ranking p` along any bijection `e : Fin 3 ≃ C` onto an arbitrary three-element type. -/
@[instance_reducible]
def rankingVia {C : Type*} (e : Fin 3 ≃ C) (p : ZMod 6) : LinearOrder C :=
  @LinearOrder.lift' C (Fin 3) (ranking p) e.symm e.symm.injective

private lemma lift'_lt {α β : Type*} (l : LinearOrder β) (f : α → β) (inj : Function.Injective f)
    (x y : α) :
    @LT.lt α (@LinearOrder.lift' α β l f inj).toLT x y ↔ @LT.lt β l.toLT (f x) (f y) :=
  Iff.rfl

/-- Strict order characterization for `rankingVia e p`. -/
theorem rankingVia_lt_iff {C : Type*} (e : Fin 3 ≃ C) (p : ZMod 6) (x y : C) :
    @LT.lt C (rankingVia e p).toLT x y ↔
      @LT.lt (Fin 3) (ranking p).toLT (e.symm x) (e.symm y) :=
  lift'_lt (ranking p) e.symm e.symm.injective x y

/-- Canonical bijection `ZMod 6 ≃ LinearOrder C` induced by `e : Fin 3 ≃ C`. -/
def zmodSixEquivLinearOrderVia {C : Type*} (e : Fin 3 ≃ C) : ZMod 6 ≃ LinearOrder C where
  toFun := rankingVia e
  invFun l := zmodSixEquivLinearOrder.symm (@LinearOrder.lift' (Fin 3) C l e e.injective)
  left_inv p := by
    apply zmodSixEquivLinearOrder.injective
    rw [zmodSixEquivLinearOrder.apply_symm_apply]
    refine LinearOrder.ext_lt fun x y ↦ ?_
    rw [lift'_lt, rankingVia_lt_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Iff.rfl
  right_inv l := by
    refine LinearOrder.ext_lt fun x y ↦ ?_
    rw [rankingVia_lt_iff]
    have h := zmodSixEquivLinearOrder.apply_symm_apply
      (@LinearOrder.lift' (Fin 3) C l e e.injective)
    rw [zmodSixEquivLinearOrder_apply] at h
    rw [h, lift'_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Forward application of `zmodSixEquivLinearOrderVia`. -/
@[simp]
theorem zmodSixEquivLinearOrderVia_apply {C : Type*} (e : Fin 3 ≃ C) (p : ZMod 6) :
    zmodSixEquivLinearOrderVia e p = rankingVia e p := by
  exact rfl

end ZModSixOrders

/-! ### 2. Positional Candidates, Neighbor Swaps, Opposite Rankings, and Second-Rank Erratum -/

section LabelingProperties

/-- The first-ranked (most preferred) candidate in profile `p : ZMod 6`. -/
def topCand (p : ZMod 6) : Fin 3 :=
  match p.val with
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | _ => 1

/-- The second-ranked (middle) candidate in profile `p : ZMod 6`. -/
def secondCand (p : ZMod 6) : Fin 3 :=
  match p.val with
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | _ => 0

/-- The third-ranked (least preferred) candidate in profile `p : ZMod 6`. -/
def bottomCand (p : ZMod 6) : Fin 3 :=
  match p.val with
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | _ => 2

@[simp] theorem topCand_zero : topCand 0 = 1 := by rfl
@[simp] theorem topCand_one : topCand 1 = 0 := by rfl
@[simp] theorem topCand_two : topCand 2 = 0 := by rfl
@[simp] theorem topCand_three : topCand 3 = 2 := by rfl
@[simp] theorem topCand_four : topCand 4 = 2 := by rfl
@[simp] theorem topCand_five : topCand 5 = 1 := by rfl

@[simp] theorem secondCand_zero : secondCand 0 = 0 := by rfl
@[simp] theorem secondCand_one : secondCand 1 = 1 := by rfl
@[simp] theorem secondCand_two : secondCand 2 = 2 := by rfl
@[simp] theorem secondCand_three : secondCand 3 = 0 := by rfl
@[simp] theorem secondCand_four : secondCand 4 = 1 := by rfl
@[simp] theorem secondCand_five : secondCand 5 = 2 := by rfl

@[simp] theorem bottomCand_zero : bottomCand 0 = 2 := by rfl
@[simp] theorem bottomCand_one : bottomCand 1 = 2 := by rfl
@[simp] theorem bottomCand_two : bottomCand 2 = 1 := by rfl
@[simp] theorem bottomCand_three : bottomCand 3 = 1 := by rfl
@[simp] theorem bottomCand_four : bottomCand 4 = 0 := by rfl
@[simp] theorem bottomCand_five : bottomCand 5 = 0 := by rfl

/-- Score of `topCand p` is `2`. -/
@[simp]
theorem rankScore_topCand (p : ZMod 6) : rankScore p (topCand p) = 2 := by
  induction p using finSixCases <;> simp

/-- Score of `secondCand p` is `1`. -/
@[simp]
theorem rankScore_secondCand (p : ZMod 6) : rankScore p (secondCand p) = 1 := by
  induction p using finSixCases <;> simp

/-- Score of `bottomCand p` is `0`. -/
@[simp]
theorem rankScore_bottomCand (p : ZMod 6) : rankScore p (bottomCand p) = 0 := by
  induction p using finSixCases <;> simp

/-- `topCand p ≠ secondCand p`. -/
theorem topCand_ne_secondCand (p : ZMod 6) : topCand p ≠ secondCand p := by
  induction p using finSixCases <;> simp

/-- `topCand p ≠ bottomCand p`. -/
theorem topCand_ne_bottomCand (p : ZMod 6) : topCand p ≠ bottomCand p := by
  induction p using finSixCases <;> simp

/-- `secondCand p ≠ bottomCand p`. -/
theorem secondCand_ne_bottomCand (p : ZMod 6) : secondCand p ≠ bottomCand p := by
  induction p using finSixCases <;> simp

/-- Every candidate equals `topCand p`, `secondCand p`, or `bottomCand p`. -/
theorem eq_topCand_or_secondCand_or_bottomCand (p : ZMod 6) (x : Fin 3) :
    x = topCand p ∨ x = secondCand p ∨ x = bottomCand p := by
  induction p using finSixCases <;> induction x using finThreeCases <;> simp

/-- In `ranking p`, `secondCand p < topCand p`. -/
@[simp]
theorem ranking_secondCand_lt_topCand (p : ZMod 6) :
    @LT.lt (Fin 3) (ranking p).toLT (secondCand p) (topCand p) := by
  rw [ranking_lt_iff, rankScore_secondCand, rankScore_topCand]
  decide

/-- In `ranking p`, `bottomCand p < secondCand p`. -/
@[simp]
theorem ranking_bottomCand_lt_secondCand (p : ZMod 6) :
    @LT.lt (Fin 3) (ranking p).toLT (bottomCand p) (secondCand p) := by
  rw [ranking_lt_iff, rankScore_bottomCand, rankScore_secondCand]
  decide

/-- In `ranking p`, `bottomCand p < topCand p`. -/
@[simp]
theorem ranking_bottomCand_lt_topCand (p : ZMod 6) :
    @LT.lt (Fin 3) (ranking p).toLT (bottomCand p) (topCand p) := by
  rw [ranking_lt_iff, rankScore_bottomCand, rankScore_topCand]
  decide

/-- Neighboring profiles `p` and `p + 1` always share either the top candidate or the bottom
candidate. -/
theorem ranking_succ_same_top_or_bottom (p : ZMod 6) :
    topCand (p + 1) = topCand p ∨ bottomCand (p + 1) = bottomCand p := by
  induction p using finSixCases <;> decide

/-- For odd `p` (`1, 3, 5`), advancing `p ↦ p + 1 ↦ p + 2 ↦ p + 3` matches Case 1
(`x > y > z`, `x > z > y`, `z > x > y`, `z > y > x` with `x = topCand p`, `y = secondCand p`,
`z = bottomCand p`). -/
theorem ranking_caseOne_positions {p : ZMod 6} (hp : p = 1 ∨ p = 3 ∨ p = 5) :
    (topCand (p + 1) = topCand p ∧ secondCand (p + 1) = bottomCand p ∧
        bottomCand (p + 1) = secondCand p) ∧
      (topCand (p + 2) = bottomCand p ∧ secondCand (p + 2) = topCand p ∧
        bottomCand (p + 2) = secondCand p) ∧
      (topCand (p + 3) = bottomCand p ∧ secondCand (p + 3) = secondCand p ∧
        bottomCand (p + 3) = topCand p) := by
  rcases hp with rfl | rfl | rfl <;> decide

/-- For even `p` (`0, 2, 4`), advancing `p ↦ p + 1 ↦ p + 2 ↦ p + 3` matches Case 2
(`x > y > z`, `y > x > z`, `y > z > x`, `z > y > x` with `x = topCand p`, `y = secondCand p`,
`z = bottomCand p`). -/
theorem ranking_caseTwo_positions {p : ZMod 6} (hp : p = 0 ∨ p = 2 ∨ p = 4) :
    (topCand (p + 1) = secondCand p ∧ secondCand (p + 1) = topCand p ∧
        bottomCand (p + 1) = bottomCand p) ∧
      (topCand (p + 2) = secondCand p ∧ secondCand (p + 2) = bottomCand p ∧
        bottomCand (p + 2) = topCand p) ∧
      (topCand (p + 3) = bottomCand p ∧ secondCand (p + 3) = secondCand p ∧
        bottomCand (p + 3) = topCand p) := by
  rcases hp with rfl | rfl | rfl <;> decide

/-- Every `p : ZMod 6` is either odd (`1, 3, 5`) or even (`0, 2, 4`). -/
theorem zmodSix_odd_or_even (p : ZMod 6) :
    (p = 1 ∨ p = 3 ∨ p = 5) ∨ (p = 0 ∨ p = 2 ∨ p = 4) := by
  induction p using finSixCases <;> decide

/-- Opposite rankings `p` and `p + 3` are strict reverses of one another. -/
theorem ranking_add_three_lt_iff (p : ZMod 6) (x y : Fin 3) :
    @LT.lt (Fin 3) (ranking (p + 3)).toLT x y ↔ @LT.lt (Fin 3) (ranking p).toLT y x := by
  simp_rw [ranking_lt_iff]
  induction p using finSixCases <;>
    induction x using finThreeCases <;>
    induction y using finThreeCases <;>
    decide

/-- Opposite rankings `p` and `p + 3` have reversed preference digraphs. -/
theorem prefDigraph_ranking_add_three (p : ZMod 6) :
    prefDigraph (ranking (p + 3)) = (prefDigraph (ranking p)).reverse := by
  ext x y
  simp only [prefDigraph_adj, Digraph.reverse_adj]
  exact ranking_add_three_lt_iff p y x

/-- Sharp second-rank characterization: two distinct rankings `p ≠ q` share the same second-rank
candidate if and only if `p - q = 3` (equivalently `q = p + 3`, i.e., `p` and `q` are opposite).
-/
theorem secondCand_eq_iff_sub_eq_three {p q : ZMod 6} (hpq : p ≠ q) :
    secondCand p = secondCand q ↔ p - q = 3 := by
  induction p using finSixCases <;> induction q using finSixCases
  all_goals first | exact absurd rfl hpq | decide

/-- Equivalent form `q = p + 3` of `secondCand_eq_iff_sub_eq_three`. -/
theorem secondCand_eq_iff_eq_add_three {p q : ZMod 6} (hpq : p ≠ q) :
    secondCand p = secondCand q ↔ q = p + 3 := by
  rw [secondCand_eq_iff_sub_eq_three hpq]
  induction p using finSixCases <;> induction q using finSixCases
  all_goals first | exact absurd rfl hpq | decide

/-- Erratum counterexample (forward direction of `main.tex:184`): profiles `1` (`a > b > c`) and
`4` (`c > b > a`) are distinct and share the second-rank candidate `b`, yet `1 + 4 ≠ 3` in
`ZMod 6`. -/
theorem errata_secondCand_one_eq_four_and_add_ne_three :
    (1 : ZMod 6) ≠ 4 ∧ secondCand 1 = secondCand 4 ∧ (1 : ZMod 6) + 4 ≠ 3 := by
  refine ⟨by decide, by simp, by decide⟩

/-- Erratum counterexample (converse direction of `main.tex:184`): profiles `1` (`a > b > c`) and
`2` (`a > c > b`) are distinct with `1 + 2 = 3` in `ZMod 6`, yet have distinct second-rank
candidates (`b ≠ c`). -/
theorem errata_add_eq_three_secondCand_one_ne_two :
    (1 : ZMod 6) ≠ 2 ∧ (1 : ZMod 6) + 2 = 3 ∧ secondCand 1 ≠ secondCand 2 := by
  refine ⟨by decide, by decide, by simp⟩

end LabelingProperties

/-! ### 3. Three-Element Tournament Classification -/

section TournamentClassification

/-- A digraph `D` on `C` has a directed $3$-cycle (`x → y → z → x` on three distinct vertices). -/
def IsCyclicThree {C : Type*} (D : Digraph C) : Prop :=
  ∃ x y z : C, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ D.Adj x y ∧ D.Adj y z ∧ D.Adj z x

/-- Definitional unfolding of `IsCyclicThree`. -/
lemma isCyclicThree_def {C : Type*} (D : Digraph C) :
    IsCyclicThree D =
      (∃ x y z : C, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ D.Adj x y ∧ D.Adj y z ∧ D.Adj z x) := by
  rfl

/-- Characterization of `IsCyclicThree`. -/
@[simp, grind =]
theorem isCyclicThree_iff {C : Type*} {D : Digraph C} :
    IsCyclicThree D ↔
      ∃ x y z : C, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ D.Adj x y ∧ D.Adj y z ∧ D.Adj z x := by
  exact Iff.rfl

private lemma eq_cycTournamentFinThree_of_adj {D : Digraph (Fin 3)} (hD : D.IsTournament)
    (h01 : D.Adj 0 1) (h12 : D.Adj 1 2) (h20 : D.Adj 2 0) :
    D = Digraph.cycTournamentFinThree := by
  ext u v
  have hloop := hD.isLoopless.not_adj_self
  have hasym := fun {a b : Fin 3} (h : D.Adj a b) ↦ hD.isOriented.not_adj_symm h
  fin_cases u <;> fin_cases v <;>
    simp [Digraph.cycTournamentFinThree_adj, hloop, h01, h12, h20, hasym h01, hasym h12, hasym h20]

private lemma eq_cycTournamentFinThree_reverse_of_adj {D : Digraph (Fin 3)} (hD : D.IsTournament)
    (h02 : D.Adj 0 2) (h21 : D.Adj 2 1) (h10 : D.Adj 1 0) :
    D = Digraph.cycTournamentFinThree.reverse := by
  ext u v
  have hloop := hD.isLoopless.not_adj_self
  have hasym := fun {a b : Fin 3} (h : D.Adj a b) ↦ hD.isOriented.not_adj_symm h
  fin_cases u <;> fin_cases v <;>
    simp [Digraph.reverse_adj, Digraph.cycTournamentFinThree_adj, hloop, h02, h21, h10,
      hasym h02, hasym h21, hasym h10]

/-- A tournament on `Fin 3` contains a directed $3$-cycle if and only if it is either
`Digraph.cycTournamentFinThree` (`0 → 1 → 2 → 0`) or its reversal (`0 → 2 → 1 → 0`). -/
theorem isCyclicThree_iff_eq_cycTournamentFinThree {D : Digraph (Fin 3)} (hD : D.IsTournament) :
    IsCyclicThree D ↔
      D = Digraph.cycTournamentFinThree ∨ D = Digraph.cycTournamentFinThree.reverse := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, axy, ayz, azx⟩
    fin_cases x <;> fin_cases y <;> fin_cases z
    all_goals first
      | exact absurd rfl hxy
      | exact absurd rfl hyz
      | exact absurd rfl hxz
      | exact .inl (eq_cycTournamentFinThree_of_adj hD axy ayz azx)
      | exact .inl (eq_cycTournamentFinThree_of_adj hD azx axy ayz)
      | exact .inl (eq_cycTournamentFinThree_of_adj hD ayz azx axy)
      | exact .inr (eq_cycTournamentFinThree_reverse_of_adj hD axy ayz azx)
      | exact .inr (eq_cycTournamentFinThree_reverse_of_adj hD azx axy ayz)
      | exact .inr (eq_cycTournamentFinThree_reverse_of_adj hD ayz azx axy)
  · rintro (rfl | rfl)
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨0, 2, 1, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
        simp [Digraph.reverse_adj, Digraph.cycTournamentFinThree_adj]

/-- A tournament on `Fin 3` is transitive if and only if it is not cyclic (`¬ IsCyclicThree D`).
-/
theorem isTrans_iff_not_isCyclicThree {D : Digraph (Fin 3)} (hD : D.IsTournament) :
    IsTrans (Fin 3) D.Adj ↔ ¬ IsCyclicThree D := by
  constructor
  · rintro htr ⟨x, y, z, _, _, _, hxy, hyz, hzx⟩
    exact hD.isLoopless.not_adj_self x (htr.trans x z x (htr.trans x y z hxy hyz) hzx)
  · intro hncyc
    rw [hD.isTrans_iff_irrefl_transGen]
    intro v hvv
    have hadj : ∀ x y : Fin 3, Relation.TransGen D.Adj x y →
        IsCyclicThree D ∨ D.Adj x y := by
      intro x y hxy
      induction hxy with
      | single h => exact .inr h
      | @tail b c _ hbc ih =>
        rcases ih with hc | hxb
        · exact .inl hc
        · by_cases hxc : x = c
          · exact absurd (hxc ▸ hxb) (fun h ↦ hD.isOriented.not_adj_symm h hbc)
          · by_cases hcx : D.Adj c x
            · exact .inl ⟨x, b, c, hD.isLoopless.ne_of_adj hxb,
                hD.isLoopless.ne_of_adj hbc, hxc, hxb, hbc, hcx⟩
            · exact .inr ((hD.adj_iff_not_adj hxc).mpr hcx)
    rcases hadj v v hvv with hc | hv
    · exact hncyc hc
    · exact hD.isLoopless.not_adj_self v hv

/-- A tournament on `Fin 3` is transitive if and only if it equals `prefDigraph (ranking p)` for
some `p : ZMod 6`. -/
theorem isTrans_iff_exists_ranking {D : Digraph (Fin 3)} (hD : D.IsTournament) :
    IsTrans (Fin 3) D.Adj ↔ ∃ p : ZMod 6, D = prefDigraph (ranking p) := by
  constructor
  · intro htrans
    have hrevT : D.reverse.IsTournament := Digraph.isTournament_reverse_iff.mpr hD
    have hrevTr : IsTrans (Fin 3) D.reverse.Adj := ⟨fun _ _ _ h1 h2 ↦ htrans.trans _ _ _ h2 h1⟩
    let l : LinearOrder (Fin 3) := hrevT.toLinearOrder hrevTr
    obtain ⟨p, hp, -⟩ := existsUnique_ranking l
    refine ⟨p, ?_⟩
    ext x y
    rw [hp, prefDigraph_adj, Digraph.IsTournament.toLinearOrder_lt, Digraph.reverse_adj]
  · rintro ⟨p, rfl⟩
    exact isTrans_prefDigraph (ranking p)

/-- Trichotomy/dichotomy for tournaments on `Fin 3`: every tournament is either one of the six
linear rankings or contains a directed $3$-cycle (mutually exclusively). -/
theorem exists_ranking_or_isCyclicThree {D : Digraph (Fin 3)} (hD : D.IsTournament) :
    (∃ p : ZMod 6, D = prefDigraph (ranking p)) ∨ IsCyclicThree D := by
  by_cases hcyc : IsCyclicThree D
  · exact .inr hcyc
  · exact .inl ((isTrans_iff_exists_ranking hD).mp ((isTrans_iff_not_isCyclicThree hD).mpr hcyc))

/-- On an arbitrary three-element type `C` (with `e : Fin 3 ≃ C`), a tournament is transitive iff
it has no directed $3$-cycle. -/
theorem isTrans_iff_not_isCyclicThree_of_equiv {C : Type*} (e : Fin 3 ≃ C) {D : Digraph C}
    (hD : D.IsTournament) : IsTrans C D.Adj ↔ ¬ IsCyclicThree D := by
  let D₀ : Digraph (Fin 3) := ⟨fun i j ↦ D.Adj (e i) (e j)⟩
  let φ : D₀.Iso D := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hD₀ : D₀.IsTournament := φ.isTournament_iff.mpr hD
  have htrans_iff : IsTrans C D.Adj ↔ IsTrans (Fin 3) D₀.Adj := by
    refine ⟨fun ht ↦ ⟨fun i j k h1 h2 ↦ ht.trans _ _ _ h1 h2⟩, fun ht ↦ ⟨fun x y z h1 h2 ↦ ?_⟩⟩
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    obtain ⟨k, rfl⟩ := e.surjective z
    exact ht.trans i j k h1 h2
  have hcyc_iff : IsCyclicThree D ↔ IsCyclicThree D₀ := by
    constructor
    · rintro ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3⟩
      obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      obtain ⟨k, rfl⟩ := e.surjective z
      exact ⟨i, j, k, fun h ↦ hxy (congrArg e h), fun h ↦ hyz (congrArg e h),
        fun h ↦ hxz (congrArg e h), h1, h2, h3⟩
    · rintro ⟨i, j, k, hij, hjk, hik, h1, h2, h3⟩
      exact ⟨e i, e j, e k, e.injective.ne hij, e.injective.ne hjk, e.injective.ne hik,
        h1, h2, h3⟩
  rw [htrans_iff, hcyc_iff]
  exact isTrans_iff_not_isCyclicThree hD₀

/-- On an arbitrary three-element type `C` (with `e : Fin 3 ≃ C`), a tournament is transitive iff
it equals `prefDigraph (rankingVia e p)` for some `p : ZMod 6`. -/
theorem isTrans_iff_exists_rankingVia {C : Type*} (e : Fin 3 ≃ C) {D : Digraph C}
    (hD : D.IsTournament) : IsTrans C D.Adj ↔ ∃ p : ZMod 6, D = prefDigraph (rankingVia e p) := by
  let D₀ : Digraph (Fin 3) := ⟨fun i j ↦ D.Adj (e i) (e j)⟩
  let φ : D₀.Iso D := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hD₀ : D₀.IsTournament := φ.isTournament_iff.mpr hD
  have htrans_iff : IsTrans C D.Adj ↔ IsTrans (Fin 3) D₀.Adj := by
    refine ⟨fun ht ↦ ⟨fun i j k h1 h2 ↦ ht.trans _ _ _ h1 h2⟩, fun ht ↦ ⟨fun x y z h1 h2 ↦ ?_⟩⟩
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    obtain ⟨k, rfl⟩ := e.surjective z
    exact ht.trans i j k h1 h2
  rw [htrans_iff, isTrans_iff_exists_ranking hD₀]
  refine exists_congr fun p ↦ ?_
  constructor
  · intro h; ext x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    have hij : D₀.Adj i j ↔ (prefDigraph (ranking p)).Adj i j := by rw [h]
    change D.Adj (e i) (e j) ↔ (prefDigraph (rankingVia e p)).Adj (e i) (e j)
    rw [prefDigraph_adj, rankingVia_lt_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simpa [D₀, prefDigraph_adj] using hij
  · intro h; ext i j
    have hij : D.Adj (e i) (e j) ↔ (prefDigraph (rankingVia e p)).Adj (e i) (e j) := by rw [h]
    rw [prefDigraph_adj, rankingVia_lt_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hij
    simpa [D₀, prefDigraph_adj] using hij

end TournamentClassification

end

end Papers.arxiv_2106_07646
