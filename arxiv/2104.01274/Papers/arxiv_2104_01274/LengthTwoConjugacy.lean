module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_01274.Continuants
public import Papers.arxiv_2104_01274.Presentation
public import Papers.arxiv_2104_01274.WordNormalForm
public import Papers.arxiv_2104_01274.MinimalityPowers
public import Papers.arxiv_2104_01274.LengthTwoSyllables

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Conjugacy Classes of Length-Two Continuant Presentations in `PSL(2, ℤ)`

Formalizes Section 5.5 (`01_ordner/07_Conjugacy.tex`, lines 319–374) of Christian H. A. Streib,
*Minimal Presentation of $PSL(2,\mathbb{Z})$ Using Continuant Matrices with Integer Coefficients*
(`arXiv:2104.01274v1`). All declarations reside in
`namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup`.

## Source correspondence

* `isMinimalForConjClass_pair_iff`, `isConj_pair_unique_of_ne_two`,
  `isConj_pair_unique_of_ne_neg_two`, `exists_isConj_pair_ne_neg_two`: sharp repaired
  Corollary 5.13.
* `conj_pair_swap`: Lemma 5.12(i).
* `conj_pair_add_two_two`, `isConj_continuant_pair_add_two_two`,
  `isConj_continuant_pair_two_family`: Lemma 5.12(ii).
* `conj_one_pair`, `conj_pair_one`, `conj_neg_one_pair`, `conj_pair_neg_one`: Lemma 5.12(iii).
* `counterexample_dimtwo_two_three`, `counterexample_dimtwo_neg_two_neg_three`,
  `counterexample_dimtwo_three_three`: counterexamples to the unamended clauses of Lemma 5.12(iv)
  and Corollary 5.13 (`[2, 3] ~ [-4]`, `[-2, -3] ~ [4]`, `[3, 3] ~ [-3, -3]`).
* `PairTwoStep`, `PairTwoFlip`, `isConj_continuant_pair_iff`,
  `isConj_continuant_pair_zero_zero_iff`, `isConj_continuant_pair_zero_gt_two_iff`,
  `isConj_continuant_pair_gt_two_iff`, `isConj_continuant_pair_three_three_iff`,
  `isConj_continuant_pair_abs_eq_two_iff`: sharp repaired Lemma 5.12(iv).
* `example_dimtwo_a`–`example_dimtwo_d`: Example 5.14(a)–(d) (``).
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup

open _root_.Matrix _root_.Matrix.ProjectiveSpecialLinearGroup

/-! ### 1. Conjugacy-Class Minimal Presentations and Length-Two Minimality -/

/-- A presentation `c` of `g ∈ PSL(2, ℤ)` is minimal for the conjugacy class of `g` if no element
conjugate to `g` admits a strictly shorter continuant presentation. -/
def IsMinimalForConjClass (g : PSL(2, ℤ)) (c : List ℤ) : Prop :=
  IsPresentation g c ∧ ∀ h c', IsConj g h → IsPresentation h c' → c.length ≤ c'.length
theorem isMinimalForConjClass_def (g : PSL(2, ℤ)) (c : List ℤ) : IsMinimalForConjClass g c ↔
    IsPresentation g c ∧ ∀ h c', IsConj g h → IsPresentation h c' → c.length ≤ c'.length := Iff.rfl
@[simp, grind =] theorem isMinimalForConjClass_iff (g : PSL(2, ℤ)) (c : List ℤ) :
    IsMinimalForConjClass g c ↔
      IsPresentation g c ∧ ∀ h c', IsConj g h → IsPresentation h c' → c.length ≤ c'.length :=
  Iff.rfl
theorem IsMinimalForConjClass.isPresentation {g : PSL(2, ℤ)} {c : List ℤ}
    (h : IsMinimalForConjClass g c) : IsPresentation g c := h.1
theorem IsMinimalForConjClass.isMinimalPresentation {g : PSL(2, ℤ)} {c : List ℤ}
    (h : IsMinimalForConjClass g c) : IsMinimalPresentation g c :=
  (isMinimalPresentation_iff g c).mpr ⟨h.1, fun c' hc' ↦ h.2 g c' (IsConj.refl g) hc'⟩
theorem IsMinimalForConjClass.of_isConj {g h : PSL(2, ℤ)} {c c' : List ℤ}
    (hm : IsMinimalForConjClass g c) (hconj : IsConj g h) (hp : IsPresentation h c')
    (hlen : c'.length ≤ c.length) : IsMinimalForConjClass h c' :=
  ⟨hp, fun k d hhk hkd ↦ hlen.trans (hm.2 k d (hconj.trans hhk) hkd)⟩
/-- Every length-`2` continuant `[a₁, a₂]` is a minimal presentation of `continuant [a₁, a₂]`. -/
theorem isMinimalPresentation_pair (a₁ a₂ : ℤ) :
    IsMinimalPresentation (continuant [a₁, a₂]) [a₁, a₂] :=
  (isMinimalPresentation_iff _ _).mpr ⟨isPresentation_continuant_of_ne_nil (by simp),
    fun c' hc' ↦ by
      rcases c' with _ | ⟨x, _ | ⟨y, _⟩⟩
      exacts [absurd rfl hc'.ne_nil,
        absurd hc'.continuant_eq (continuant_singleton_ne_pair x a₁ a₂), by simp]⟩
/-- `[a₁, a₂]` is minimal for its conjugacy class iff it is not conjugate to any `[x]`. -/
theorem isMinimalForConjClass_pair_iff_not_exists_length_one (a₁ a₂ : ℤ) :
    IsMinimalForConjClass (continuant [a₁, a₂]) [a₁, a₂] ↔
      ¬ ∃ x : ℤ, IsConj (continuant [a₁, a₂]) (continuant [x]) := by
  refine ⟨fun hm ⟨x, hc⟩ ↦ by
      simpa using hm.2 (continuant [x]) [x] hc (isPresentation_continuant_of_ne_nil (by simp)),
    fun hno ↦ ⟨isPresentation_continuant_of_ne_nil (by simp), fun _ c' hc hp ↦ by
      rcases c' with _ | ⟨x, _ | ⟨y, _⟩⟩
      exacts [absurd rfl hp.ne_nil, absurd ⟨x, hp.continuant_eq ▸ hc⟩ hno, by simp]⟩⟩
/-- Length-`2` conjugacy-class minimality criterion: `[a₁, a₂]` is minimal for its conjugacy class
iff `|a₁| ≠ 1`, `|a₂| ≠ 1`, and `(a₁, a₂) ∉ {(2,3), (3,2), (-2,-3), (-3,-2)}`. -/
theorem isMinimalForConjClass_pair_iff (a₁ a₂ : ℤ) :
    IsMinimalForConjClass (continuant [a₁, a₂]) [a₁, a₂] ↔
      |a₁| ≠ 1 ∧ |a₂| ≠ 1 ∧ ¬ (a₁ = 2 ∧ a₂ = 3) ∧ ¬ (a₁ = 3 ∧ a₂ = 2) ∧
        ¬ (a₁ = -2 ∧ a₂ = -3) ∧ ¬ (a₁ = -3 ∧ a₂ = -2) := by
  rw [isMinimalForConjClass_pair_iff_not_exists_length_one, continuant_pair_isConj_length_one_iff]
  tauto

/-! ### 2. Lemma 5.12(i)–(iii) Conjugation Formulas and Counterexamples -/

/-- Conjugating `continuant [a₁, a₂]` by `singleContinuant a₂` swaps the entries. -/
theorem conj_pair_swap (a₁ a₂ : ℤ) :
    singleContinuant a₂ * continuant [a₁, a₂] * (singleContinuant a₂)⁻¹ = continuant [a₂, a₁] := by
  simp [mul_assoc]
/-- Explicit conjugation sending `continuant [a + 2, 2]` to `continuant [-2, a]`. -/
theorem conj_pair_add_two_two (a : ℤ) :
    (singleContinuant (-1) * singleContinuant 1) * continuant [a + 2, 2] *
        (singleContinuant (-1) * singleContinuant 1)⁻¹ = continuant [-2, a] := by
  have h1 : singleContinuant 1 * continuant [a + 2, 2] * (singleContinuant 1)⁻¹ =
      continuant [1, a + 1, -1] := by
    calc _ = continuant [1, a + 2] * (continuant [2, 0, -1] * singleContinuant 0) := by
              rw [singleContinuant_inv_eq_continuant]; simp [mul_assoc]
      _ = continuant [1, a + 2, 1, 0] := by rw [continuant_triple_zero]; norm_num; simp [mul_assoc]
      _ = singleContinuant 1 * continuant [a + 1 + 1, 1, -1 + 1] := by simp [add_assoc]
      _ = continuant [1, a + 1, -1] := by rw [← continuant_pair_eq_add_one (a + 1) (-1)]; simp
  calc _ = singleContinuant (-1) * (singleContinuant 1 * continuant [a + 2, 2] *
            (singleContinuant 1)⁻¹) * (singleContinuant (-1))⁻¹ := by group
    _ = continuant [-2 + 1, 1, a + 1] := by rw [h1]; norm_num; simp [mul_assoc]
    _ = continuant [-2, a] := (continuant_pair_eq_add_one (-2) a).symm
/-- Conjugacy `IsConj (continuant [a + 2, 2]) (continuant [-2, a])` in `PSL(2, ℤ)`. -/
theorem isConj_continuant_pair_add_two_two (a : ℤ) :
    IsConj (continuant [a + 2, 2]) (continuant [-2, a]) :=
  isConj_iff.mpr ⟨singleContinuant (-1) * singleContinuant 1, conj_pair_add_two_two a⟩
/-- The four length-`2` continuants `[a + 2, 2]`, `[2, a + 2]`, `[-2, a]`, and `[a, -2]` are
mutually conjugate in `PSL(2, ℤ)`. -/
theorem isConj_continuant_pair_two_family (a : ℤ) :
    IsConj (continuant [a + 2, 2]) (continuant [2, a + 2]) ∧
    IsConj (continuant [a + 2, 2]) (continuant [-2, a]) ∧
    IsConj (continuant [a + 2, 2]) (continuant [a, -2]) ∧
    IsConj (continuant [2, a + 2]) (continuant [-2, a]) ∧
    IsConj (continuant [2, a + 2]) (continuant [a, -2]) ∧
    IsConj (continuant [-2, a]) (continuant [a, -2]) :=
  let h12 := isConj_continuant_pair_swap (a + 2) 2
  let h13 := isConj_continuant_pair_add_two_two a
  let h34 := isConj_continuant_pair_swap (-2) a
  ⟨h12, h13, h13.trans h34, h12.symm.trans h13, h12.symm.trans (h13.trans h34), h34⟩
private lemma conj_unit_pair {u v a b : ℤ} (hpair : continuant [0, u, a] = continuant [v, b]) :
    ((singleContinuant v)⁻¹ * singleContinuant 0) * continuant [u, a] *
        ((singleContinuant v)⁻¹ * singleContinuant 0)⁻¹ = continuant [b + v] := by
  have h0inv : (singleContinuant (0 : ℤ))⁻¹ = singleContinuant 0 :=
    inv_eq_of_mul_eq_one_right (by simpa [continuant_cons, continuant_singleton] using
      (continuant_zero_zero (R := ℤ)))
  calc _ = (singleContinuant v)⁻¹ * (continuant [0, u, a] * singleContinuant 0) *
            singleContinuant v := by simp [continuant_cons, h0inv, mul_assoc]
    _ = continuant [b, 0, v] := by rw [hpair]; simp [continuant_cons, mul_assoc]
    _ = continuant [b + v] := continuant_triple_zero b v
private lemma conj_pair_unit_right {g : PSL(2, ℤ)} {a u y : ℤ}
    (h : g * continuant [u, a] * g⁻¹ = continuant [y]) :
    (g * singleContinuant u) * continuant [a, u] * (g * singleContinuant u)⁻¹ = continuant [y] := by
  calc _ = g * (singleContinuant u * continuant [a, u] * (singleContinuant u)⁻¹) * g⁻¹ := by group
    _ = continuant [y] := by rw [conj_pair_swap, h]
/-- Explicit conjugation reducing `continuant [1, a]` to `continuant [a - 2]`. -/
theorem conj_one_pair (a : ℤ) :
    ((singleContinuant (-1))⁻¹ * singleContinuant 0) * continuant [1, a] *
        ((singleContinuant (-1))⁻¹ * singleContinuant 0)⁻¹ = continuant [a - 2] := by
  simpa [show a - 1 + -1 = a - 2 by omega] using conj_unit_pair (u := 1) (v := -1) (a := a)
    (b := a - 1) (by simpa using (continuant_pair_eq_add_one (-1 : ℤ) (a - 1)).symm)
/-- Explicit conjugation reducing `continuant [a, 1]` to `continuant [a - 2]`. -/
theorem conj_pair_one (a : ℤ) :
    ((singleContinuant (-1))⁻¹ * singleContinuant 0 * singleContinuant 1) * continuant [a, 1] *
        ((singleContinuant (-1))⁻¹ * singleContinuant 0 * singleContinuant 1)⁻¹ =
      continuant [a - 2] := conj_pair_unit_right (conj_one_pair a)
/-- Explicit conjugation reducing `continuant [-1, a]` to `continuant [a + 2]`. -/
theorem conj_neg_one_pair (a : ℤ) :
    ((singleContinuant 1)⁻¹ * singleContinuant 0) * continuant [-1, a] *
        ((singleContinuant 1)⁻¹ * singleContinuant 0)⁻¹ = continuant [a + 2] := by
  simpa [show a + 1 + 1 = a + 2 by omega] using conj_unit_pair (u := -1) (v := 1) (a := a)
    (b := a + 1) (by simpa using (continuant_pair_eq_sub_one (1 : ℤ) (a + 1)).symm)
/-- Explicit conjugation reducing `continuant [a, -1]` to `continuant [a + 2]`. -/
theorem conj_pair_neg_one (a : ℤ) :
    ((singleContinuant 1)⁻¹ * singleContinuant 0 * singleContinuant (-1)) * continuant [a, -1] *
        ((singleContinuant 1)⁻¹ * singleContinuant 0 * singleContinuant (-1))⁻¹ =
      continuant [a + 2] := conj_pair_unit_right (conj_neg_one_pair a)
/-- `[2, 3]` has no entry `±1` yet is conjugate to the length-`1` continuant `[-4]`, so `[2, 3]` is
not minimal for its conjugacy class. -/
theorem counterexample_dimtwo_two_three :
    |(2 : ℤ)| ≠ 1 ∧ |(3 : ℤ)| ≠ 1 ∧ IsConj (continuant [2, 3]) (continuant [-4]) ∧
      ¬ IsMinimalForConjClass (continuant [2, 3]) [2, 3] :=
  let hc : IsConj (continuant [2, 3]) (continuant [-4]) :=
    (isConj_continuant_pair_swap 2 3).trans ((isConj_continuant_pair_add_two_two 1).trans
      (by simpa using isConj_continuant_pair_one (-2)))
  ⟨by decide, by decide, hc, fun hm ↦
    ((isMinimalForConjClass_pair_iff_not_exists_length_one 2 3).mp hm) ⟨-4, hc⟩⟩
/-- `[-2, -3]` has no entry `±1` yet is conjugate to the length-`1` continuant `[4]`, so `[-2, -3]`
is not minimal for its conjugacy class. -/
theorem counterexample_dimtwo_neg_two_neg_three :
    |(-2 : ℤ)| ≠ 1 ∧ |(-3 : ℤ)| ≠ 1 ∧ IsConj (continuant [-2, -3]) (continuant [4]) ∧
      ¬ IsMinimalForConjClass (continuant [-2, -3]) [-2, -3] :=
  let hc : IsConj (continuant [-2, -3]) (continuant [4]) :=
    (isConj_continuant_pair_add_two_two (-3)).symm.trans
      (by simpa using isConj_continuant_neg_one_pair 2)
  ⟨by decide, by decide, hc, fun hm ↦
    ((isMinimalForConjClass_pair_iff_not_exists_length_one (-2) (-3)).mp hm) ⟨4, hc⟩⟩
/-- Explicit `SL(2, ℤ)` conjugation `B * M(3) * B⁻¹ = -M(-3)` with `B = [[-1, 1], [1, -2]]`. -/
theorem conj_singleContinuant_three_eq_neg_three :
    let B : SL(2, ℤ) := ⟨Matrix.of ![![-1, 1], ![1, -2]], by decide⟩
    B * SpecialLinearGroup.singleContinuant 3 * B⁻¹ =
      -SpecialLinearGroup.singleContinuant (-3) := by
  intro B; refine mul_inv_eq_of_eq_mul (Subtype.ext ?_)
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg,
    SpecialLinearGroup.coe_singleContinuant, SpecialLinearGroup.coe_singleContinuant]
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
/-- `[3, 3]` and `[-3, -3]` are distinct conjugate length-`2` continuants in `PSL(2, ℤ)` despite
having `|3| > 2` and no entry `-2`. -/
theorem counterexample_dimtwo_three_three :
    (2 < |(3 : ℤ)|) ∧ IsConj (continuant [3, 3]) (continuant [-3, -3]) ∧
      ([-3, -3] : List ℤ) ≠ [3, 3] := by
  set B : SL(2, ℤ) := ⟨Matrix.of ![![-1, 1], ![1, -2]], by decide⟩
  have h3 : (B : PSL(2, ℤ)) * singleContinuant 3 * (B : PSL(2, ℤ))⁻¹ = singleContinuant (-3) := by
    rw [← mk_singleContinuant, ← mk_singleContinuant, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, conj_singleContinuant_three_eq_neg_three,
      mk_neg]
  refine ⟨by decide, isConj_iff.mpr ⟨(B : PSL(2, ℤ)), ?_⟩, by decide⟩
  calc _ = ((B : PSL(2, ℤ)) * singleContinuant 3 * (B : PSL(2, ℤ))⁻¹) *
            ((B : PSL(2, ℤ)) * singleContinuant 3 * (B : PSL(2, ℤ))⁻¹) := by
            simp only [continuant_cons, continuant_nil, mul_one]; group
    _ = continuant [-3, -3] := by rw [h3]; simp

/-! ### 3. `PairTwoFlip` Equivalence and Sharp Repaired Lemma 5.12(iv) -/

/-- Single length-`2` conjugacy move generated by entry swap and the `(a + 2, 2) ↔ (-2, a)` flip. -/
inductive PairTwoStep : (ℤ × ℤ) → (ℤ × ℤ) → Prop
  | swap (x y : ℤ) : PairTwoStep (x, y) (y, x)
  | twoToNegTwo (a : ℤ) : PairTwoStep (a + 2, 2) (-2, a)
  | negTwoToTwo (a : ℤ) : PairTwoStep (-2, a) (a + 2, 2)
theorem PairTwoStep.symm {p q : ℤ × ℤ} (h : PairTwoStep p q) : PairTwoStep q p :=
  match h with
  | .swap x y => .swap y x | .twoToNegTwo a => .negTwoToTwo a | .negTwoToTwo a => .twoToNegTwo a
theorem PairTwoStep.isConj {p q : ℤ × ℤ} (h : PairTwoStep p q) :
    IsConj (continuant [p.1, p.2]) (continuant [q.1, q.2]) :=
  match h with
  | .swap x y => isConj_continuant_pair_swap x y
  | .twoToNegTwo a => isConj_continuant_pair_add_two_two a
  | .negTwoToTwo a => (isConj_continuant_pair_add_two_two a).symm
/-- Equivalence relation on `ℤ × ℤ` generated by entry swap and `(a + 2, 2) ↔ (-2, a)`. -/
def PairTwoFlip : (ℤ × ℤ) → (ℤ × ℤ) → Prop := Relation.ReflTransGen PairTwoStep
theorem pairTwoFlip_def (p q : ℤ × ℤ) :
    PairTwoFlip p q ↔ Relation.ReflTransGen PairTwoStep p q := Iff.rfl
@[simp] theorem PairTwoFlip.refl (p : ℤ × ℤ) : PairTwoFlip p p := Relation.ReflTransGen.refl
theorem PairTwoFlip.single {p q : ℤ × ℤ} (h : PairTwoStep p q) : PairTwoFlip p q :=
  Relation.ReflTransGen.single h
theorem PairTwoFlip.trans {p q r : ℤ × ℤ} (h₁ : PairTwoFlip p q) (h₂ : PairTwoFlip q r) :
    PairTwoFlip p r := Relation.ReflTransGen.trans h₁ h₂
theorem PairTwoFlip.symm {p q : ℤ × ℤ} (h : PairTwoFlip p q) : PairTwoFlip q p :=
  h.rec (.refl _) fun _ hst ih ↦ (PairTwoFlip.single hst.symm).trans ih
theorem PairTwoFlip.swap (x y : ℤ) : PairTwoFlip (x, y) (y, x) := .single (.swap x y)
theorem PairTwoFlip.twoToNegTwo (a : ℤ) : PairTwoFlip (a + 2, 2) (-2, a) := .single (.twoToNegTwo a)
theorem PairTwoFlip.negTwoToTwo (a : ℤ) : PairTwoFlip (-2, a) (a + 2, 2) := .single (.negTwoToTwo a)
theorem PairTwoFlip.isConj {p q : ℤ × ℤ} (h : PairTwoFlip p q) :
    IsConj (continuant [p.1, p.2]) (continuant [q.1, q.2]) :=
  h.rec (IsConj.refl _) fun _ hst ih ↦ ih.trans hst.isConj
private lemma pairTwoFlip_closed {P : ℤ × ℤ → Prop} {p q : ℤ × ℤ} (hp : P p)
    (hstep : ∀ x y, P x → PairTwoStep x y → P y) (h : PairTwoFlip p q) : P q :=
  h.rec hp fun _ hst ih ↦ hstep _ _ ih hst
/-- When neither entry has absolute value `2`, `PairTwoFlip` reduces to equality or swapping. -/
theorem pairTwoFlip_iff_eq_or_swap_of_abs_ne_two {a₁ a₂ b₁ b₂ : ℤ}
    (h1 : |a₁| ≠ 2) (h2 : |a₂| ≠ 2) :
    PairTwoFlip (a₁, a₂) (b₁, b₂) ↔ (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  refine ⟨pairTwoFlip_closed (P := fun q ↦ (q.1 = a₁ ∧ q.2 = a₂) ∨ (q.1 = a₂ ∧ q.2 = a₁))
    (.inl ⟨rfl, rfl⟩) fun _ _ hx hst ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ .refl _)
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ .swap _ _)⟩
  cases hst with
  | swap _ _ => dsimp only at hx ⊢; tauto
  | twoToNegTwo _ =>
    rcases hx with ⟨_, e⟩ | ⟨_, e⟩; · exact absurd (by simp [← e]) h2
    · exact absurd (by simp [← e]) h1
  | negTwoToTwo _ =>
    rcases hx with ⟨e, _⟩ | ⟨e, _⟩; · exact absurd (by simp [← e]) h1
    · exact absurd (by simp [← e]) h2
/-- Every pair `(a₁, a₂) : ℤ × ℤ` is `PairTwoFlip`-equivalent to a pair containing no `-2`. -/
theorem exists_pairTwoFlip_ne_neg_two (a₁ a₂ : ℤ) :
    ∃ x₁ x₂ : ℤ, PairTwoFlip (a₁, a₂) (x₁, x₂) ∧ x₁ ≠ -2 ∧ x₂ ≠ -2 := by
  have from_neg_two (y : ℤ) : ∃ x₁ x₂ : ℤ, PairTwoFlip (-2, y) (x₁, x₂) ∧ x₁ ≠ -2 ∧ x₂ ≠ -2 := by
    by_cases h1 : y = -2
    · exact ⟨2, 0, h1 ▸ (PairTwoFlip.negTwoToTwo (-2)).trans (by simpa using PairTwoFlip.swap 0 2),
        by decide, by decide⟩
    · by_cases h2 : y = -4
      · exact ⟨4, 2, h2 ▸ (show PairTwoFlip (-2, -4) (-2, 2) by
          simpa using PairTwoFlip.negTwoToTwo (-4)).trans
          (by simpa using PairTwoFlip.negTwoToTwo 2), by decide, by decide⟩
      · exact ⟨y + 2, 2, PairTwoFlip.negTwoToTwo y, by omega, by decide⟩
  by_cases ha1 : a₁ = -2; · exact ha1 ▸ from_neg_two a₂
  by_cases ha2 : a₂ = -2
  · obtain ⟨x₁, x₂, hf, h1, h2⟩ := from_neg_two a₁
    exact ⟨x₁, x₂, ha2 ▸ (PairTwoFlip.swap a₁ (-2)).trans hf, h1, h2⟩
  · exact ⟨a₁, a₂, .refl _, ha1, ha2⟩

private lemma getElem?_sep_eq_some_iff (e : PSyllable) (p q i : ℕ) :
    (e :: List.replicate p e.inv ++ e :: List.replicate q e.inv)[i]? = some e ↔
      i = 0 ∨ i = p + 1 := by
  have hne : e.inv ≠ e := by cases e <;> simp
  set u := e :: List.replicate p e.inv; set v := e :: List.replicate q e.inv
  have hlu : u.length = p + 1 := by simp [u]
  by_cases hiu : i < u.length
  · rw [List.getElem?_append_left hiu]; rcases i with _ | j; · simp [u]
    · simp only [u, List.getElem?_cons_succ, List.getElem?_replicate]
      split_ifs <;> simp [hne] <;> omega
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hiu)]; rcases hk : i - u.length with _ | j
    · simp [v]; omega
    · simp only [v, List.getElem?_cons_succ, List.getElem?_replicate]
      split_ifs <;> simp [hne] <;> omega
private lemma not_isRotated_rep_append_sep (e : PSyllable) {n m p q : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hq : 1 ≤ q) : ¬ List.IsRotated (List.replicate n e ++ List.replicate m e.inv)
      (e :: List.replicate p e.inv ++ e :: List.replicate q e.inv) := by
  intro hr; set s := e :: List.replicate p e.inv ++ e :: List.replicate q e.inv
  have hslen : s.length = p + q + 2 := by simp [s]; omega
  obtain ⟨k, hk⟩ := hr.symm; set r := k % s.length
  have hrlt : r < s.length := Nat.mod_lt _ (by omega)
  have hrot : s.rotate r = [e, e] ++ (List.replicate (n - 2) e ++ List.replicate m e.inv) := by
    rw [List.rotate_mod, hk, show n = 2 + (n - 2) by omega, List.replicate_add]; simp
  have h0 : s[r]? = some e := by
    have := congrArg (·[0]?) hrot
    rw [List.getElem?_rotate (by omega)] at this; simpa [Nat.mod_eq_of_lt hrlt] using this
  have h1 : s[(r + 1) % s.length]? = some e := by
    have := congrArg (·[1]?) hrot
    rw [List.getElem?_rotate (by omega)] at this; simpa [add_comm] using this
  rcases (getElem?_sep_eq_some_iff e p q r).mp h0 with hr0 | hrp
  · rw [hr0, Nat.mod_eq_of_lt (by omega)] at h1
    rcases (getElem?_sep_eq_some_iff e p q 1).mp h1 with h | h <;> omega
  · rw [hrp, Nat.mod_eq_of_lt (by omega)] at h1
    rcases (getElem?_sep_eq_some_iff e p q (p + 2)).mp h1 with h | h <;> omega
private lemma sep_eq_of_isRotated {e : PSyllable} {p q p' q' : ℕ}
    (h : List.IsRotated (e :: List.replicate p e.inv ++ e :: List.replicate q e.inv)
      (e :: List.replicate p' e.inv ++ e :: List.replicate q' e.inv)) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  set u := e :: List.replicate p e.inv; set v := e :: List.replicate q e.inv
  set s₁ := u ++ v; set s₂ := e :: List.replicate p' e.inv ++ e :: List.replicate q' e.inv
  have hlen1 : s₁.length = p + q + 2 := by simp [s₁, u, v]; omega
  have hsum : p + q = p' + q' := by have := h.perm.length_eq; simp [s₁, s₂, u, v] at this; omega
  obtain ⟨k, hk⟩ := h; set r := k % s₁.length; have hrlt : r < s₁.length := Nat.mod_lt _ (by omega)
  have hrot : s₁.rotate r = s₂ := (List.rotate_mod s₁ k).trans hk
  have h0 : s₁[r]? = some e := by
    have := congrArg (·[0]?) hrot
    rw [List.getElem?_rotate (by omega)] at this; simpa [s₂, Nat.mod_eq_of_lt hrlt] using this
  have hs₂p' : s₂[p' + 1]? = some e := (getElem?_sep_eq_some_iff e p' q' (p' + 1)).mpr (.inr rfl)
  rcases (getElem?_sep_eq_some_iff e p q r).mp h0 with hr0 | hrp
  · rw [hr0, List.rotate_zero] at hrot
    rcases (getElem?_sep_eq_some_iff e p q (p' + 1)).mp (hrot.symm ▸ hs₂p' : s₁[p' + 1]? = some e)
      with h | h <;> omega
  · have hrot' : v ++ u = s₂ := by
      have := List.rotate_append_length_eq u v
      rw [show u.length = p + 1 by simp [u]] at this; rw [← this, ← hrp, hrot]
    rcases (getElem?_sep_eq_some_iff e q p (p' + 1)).mp
      (hrot'.symm ▸ hs₂p' : (v ++ u)[p' + 1]? = some e) with h | h <;> omega

private inductive PairClassTag
  | id | allOne (n : ℕ) | allTwo (n : ℕ) | block (A B : ℕ) | sepTwo (p q : ℕ) | sepOne (p q : ℕ)
private def PairClassTag.list : PairClassTag → List PSyllable
  | .id => [] | .allOne n => List.replicate n .one | .allTwo n => List.replicate n .two
  | .block A B => List.replicate A .one ++ List.replicate B .two
  | .sepTwo p q => .two :: List.replicate p .one ++ .two :: List.replicate q .one
  | .sepOne p q => .one :: List.replicate p .two ++ .one :: List.replicate q .two
private def PairClassTag.toConjClassSP : PairClassTag → ConjClassSP
  | .id => .id | t => .hyp t.list
private def PairClassTag.counts : PairClassTag → ℕ × ℕ
  | .id => (0, 0) | .allOne n => (n, 0) | .allTwo n => (0, n)
  | .block A B => (A, B) | .sepTwo p q => (p + q, 2) | .sepOne p q => (2, p + q)
private def PairClassTag.Valid : PairClassTag → Prop
  | .id => True | .allOne n => 2 ≤ n | .allTwo n => 2 ≤ n
  | .block A B => 2 ≤ A ∧ 2 ≤ B | .sepTwo p q => 1 ≤ p ∧ 1 ≤ q | .sepOne p q => 1 ≤ p ∧ 1 ≤ q
private def PairClassTag.Matches (x₁ x₂ : ℤ) : PairClassTag → Prop
  | .id => x₁ = 0 ∧ x₂ = 0 | .allOne n => (x₁ = n ∧ x₂ = 0) ∨ (x₁ = 0 ∧ x₂ = n)
  | .allTwo n => (n = 2 ∧ x₁ = 2 ∧ x₂ = 2) ∨ (3 ≤ n ∧ ((x₁ = -n ∧ x₂ = 0) ∨ (x₁ = 0 ∧ x₂ = -n)))
  | .block A B => (B = 2 ∧ ((x₁ = A + 2 ∧ x₂ = 2) ∨ (x₁ = 2 ∧ x₂ = A + 2))) ∨
      (3 ≤ B ∧ ((x₁ = A ∧ x₂ = -B) ∨ (x₁ = -B ∧ x₂ = A)))
  | .sepTwo p q => x₁ = p + 2 ∧ x₂ = q + 2 | .sepOne p q => x₁ = -(p + 2) ∧ x₂ = -(q + 2)
private lemma PairClassTag.list_counts (t : PairClassTag) :
    t.list.count .one = t.counts.1 ∧ t.list.count .two = t.counts.2 := by
  have h12 : ∀ n, (List.replicate n PSyllable.two).count .one = 0 := by simp [List.count_replicate]
  have h21 : ∀ n, (List.replicate n PSyllable.one).count .two = 0 := by simp [List.count_replicate]
  cases t <;> simp [PairClassTag.list, PairClassTag.counts, h12, h21]
private lemma exists_tag_of_no_neg_two {x₁ x₂ : ℤ}
    (hmin : IsMinimalForConjClass (continuant [x₁, x₂]) [x₁, x₂]) (hx₁ : x₁ ≠ -2) (hx₂ : x₂ ≠ -2) :
    ∃ t : PairClassTag, t.Valid ∧ t.Matches x₁ x₂ ∧
      (conjClassSP (continuant [x₁, x₂])).Equiv t.toConjClassSP := by
  have hm := (isMinimalForConjClass_pair_iff x₁ x₂).mp hmin
  have h1 : x₁ ≤ -3 ∨ x₁ = 0 ∨ 2 ≤ x₁ := by
    have : x₁ ≠ 1 ∧ x₁ ≠ -1 := ⟨fun e ↦ hm.1 (by simp [e]), fun e ↦ hm.1 (by simp [e])⟩; omega
  have h2 : x₂ ≤ -3 ∨ x₂ = 0 ∨ 2 ≤ x₂ := by
    have : x₂ ≠ 1 ∧ x₂ ≠ -1 := ⟨fun e ↦ hm.2.1 (by simp [e]), fun e ↦ hm.2.1 (by simp [e])⟩; omega
  rcases h1 with h1 | rfl | h1 <;> rcases h2 with h2 | rfl | h2
  · exact ⟨.sepOne (-x₁ - 2).toNat (-x₂ - 2).toNat, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      by rw [conjClassSP_continuant_pair_of_le_neg_two (by omega) (by omega)]; rfl⟩
  · exact ⟨.allTwo (-x₁).toNat, by simp [PairClassTag.Valid]; omega,
      .inr ⟨by omega, .inl ⟨by omega, rfl⟩⟩,
      by rw [conjClassSP_continuant_pair_neg_zero (by omega)]; rfl⟩
  · exact ⟨.block x₂.toNat (-x₁).toNat, ⟨by omega, by omega⟩,
      .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩,
      (conjClassSP_continuant_pair_of_neg_pos (by omega) (by omega)).trans
        ((ConjClassSP.equiv_hyp_iff _ _).mpr List.isRotated_append)⟩
  · exact ⟨.allTwo (-x₂).toNat, by simp [PairClassTag.Valid]; omega,
      .inr ⟨by omega, .inr ⟨rfl, by omega⟩⟩,
      by rw [conjClassSP_continuant_pair_zero_neg (by omega)]; rfl⟩
  · exact ⟨.id, trivial, ⟨rfl, rfl⟩, by rw [conjClassSP_continuant_pair_zero_zero]; rfl⟩
  · exact ⟨.allOne x₂.toNat, by simp [PairClassTag.Valid]; omega, .inr ⟨rfl, by omega⟩,
      by rw [conjClassSP_continuant_pair_zero_pos (by omega)]; rfl⟩
  · exact ⟨.block x₁.toNat (-x₂).toNat, ⟨by omega, by omega⟩,
      .inr ⟨by omega, .inl ⟨by omega, by omega⟩⟩,
      by rw [conjClassSP_continuant_pair_of_pos_neg (by omega) (by omega)]; rfl⟩
  · exact ⟨.allOne x₁.toNat, by simp [PairClassTag.Valid]; omega, .inl ⟨by omega, rfl⟩,
      by rw [conjClassSP_continuant_pair_pos_zero (by omega)]; rfl⟩
  · rcases (show x₁ = 2 ∨ 3 ≤ x₁ by omega) with rfl | h1' <;>
      rcases (show x₂ = 2 ∨ 3 ≤ x₂ by omega) with rfl | h2'
    · exact ⟨.allTwo 2, le_rfl, .inl ⟨rfl, rfl, rfl⟩,
        by rw [conjClassSP_continuant_pair_of_two_le (by omega) (by omega)]; rfl⟩
    · have : 4 ≤ x₂ := by have : x₂ ≠ 3 := fun e ↦ hm.2.2.1 ⟨rfl, e⟩; omega
      exact ⟨.block (x₂ - 2).toNat 2, ⟨by omega, by omega⟩, .inl ⟨rfl, .inr ⟨rfl, by omega⟩⟩, by
        rw [conjClassSP_continuant_pair_of_two_le (by omega) (by omega)]
        exact (ConjClassSP.equiv_hyp_iff _ _).mpr
          ⟨2, by simp [PairClassTag.list, List.rotate_cons_succ]⟩⟩
    · have : 4 ≤ x₁ := by have : x₁ ≠ 3 := fun e ↦ hm.2.2.2.1 ⟨e, rfl⟩; omega
      exact ⟨.block (x₁ - 2).toNat 2, ⟨by omega, by omega⟩, .inl ⟨rfl, .inl ⟨by omega, rfl⟩⟩, by
        rw [conjClassSP_continuant_pair_of_two_le (by omega) (by omega)]
        exact (ConjClassSP.equiv_hyp_iff _ _).mpr
          ⟨1, by simp [PairClassTag.list, List.rotate_cons_succ, List.append_assoc]⟩⟩
    · exact ⟨.sepTwo (x₁ - 2).toNat (x₂ - 2).toNat, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        by rw [conjClassSP_continuant_pair_of_two_le (by omega) (by omega)]; rfl⟩
private lemma pairClassTag_equiv_implies {t₁ t₂ : PairClassTag} (hv₁ : t₁.Valid) (hv₂ : t₂.Valid)
    (heq : t₁.toConjClassSP.Equiv t₂.toConjClassSP) :
    t₁ = t₂ ∨ (∃ p q, t₁ = .sepTwo p q ∧ t₂ = .sepTwo q p) ∨
      (∃ p q, t₁ = .sepOne p q ∧ t₂ = .sepOne q p) ∨
      (t₁ = .sepTwo 1 1 ∧ t₂ = .sepOne 1 1) ∨ (t₁ = .sepOne 1 1 ∧ t₂ = .sepTwo 1 1) := by
  have hrot_of : ∀ (u v : PairClassTag), u ≠ .id → v ≠ .id →
      u.toConjClassSP.Equiv v.toConjClassSP →
      List.IsRotated u.list v.list ∧ u.counts.1 = v.counts.1 ∧ u.counts.2 = v.counts.2 := by
    intro u v hu hv h
    have hr : List.IsRotated u.list v.list := by
      cases u <;> cases v <;> first | contradiction | exact (ConjClassSP.equiv_hyp_iff _ _).mp h
    exact ⟨hr, (u.list_counts.1.symm.trans (hr.perm.count_eq .one)).trans v.list_counts.1,
      (u.list_counts.2.symm.trans (hr.perm.count_eq .two)).trans v.list_counts.2⟩
  match t₁, t₂ with
  | .id, .id => exact .inl rfl
  | .id, .allOne _ | .id, .allTwo _ | .id, .block _ _ | .id, .sepTwo _ _ | .id, .sepOne _ _
  | .allOne _, .id | .allTwo _, .id | .block _ _, .id | .sepTwo _ _, .id | .sepOne _ _, .id =>
    simp [PairClassTag.toConjClassSP, ConjClassSP.equiv_def] at heq
  | .block _ _, .sepTwo _ _ =>
    exact absurd (List.isRotated_append.trans (hrot_of _ _ (by simp) (by simp) heq).1)
      (by simpa [PairClassTag.list] using not_isRotated_rep_append_sep .two hv₁.2 hv₂.1 hv₂.2)
  | .block _ _, .sepOne _ _ =>
    exact absurd (hrot_of _ _ (by simp) (by simp) heq).1
      (by simpa [PairClassTag.list] using not_isRotated_rep_append_sep .one hv₁.1 hv₂.1 hv₂.2)
  | .sepTwo _ _, .block _ _ =>
    exact absurd (List.isRotated_append.trans (hrot_of _ _ (by simp) (by simp) heq).1.symm)
      (by simpa [PairClassTag.list] using not_isRotated_rep_append_sep .two hv₂.2 hv₁.1 hv₁.2)
  | .sepOne _ _, .block _ _ =>
    exact absurd (hrot_of _ _ (by simp) (by simp) heq).1.symm
      (by simpa [PairClassTag.list] using not_isRotated_rep_append_sep .one hv₂.1 hv₁.1 hv₁.2)
  | .sepTwo _ _, .sepTwo _ _ =>
    rcases sep_eq_of_isRotated (e := .two) (by
      simpa [PairClassTag.list] using (hrot_of _ _ (by simp) (by simp) heq).1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.inl rfl, .inr (.inl ⟨_, _, rfl, rfl⟩)]
  | .sepOne _ _, .sepOne _ _ =>
    rcases sep_eq_of_isRotated (e := .one) (by
      simpa [PairClassTag.list] using (hrot_of _ _ (by simp) (by simp) heq).1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.inl rfl, .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))]
  | .sepTwo _ _, .sepOne _ _ =>
    obtain ⟨_, c1, c2⟩ := hrot_of _ _ (by simp) (by simp) heq
    simp only [PairClassTag.Valid, PairClassTag.counts] at hv₁ hv₂ c1 c2
    exact .inr (.inr (.inr (.inl ⟨by congr <;> omega, by congr <;> omega⟩)))
  | .sepOne _ _, .sepTwo _ _ =>
    obtain ⟨_, c1, c2⟩ := hrot_of _ _ (by simp) (by simp) heq
    simp only [PairClassTag.Valid, PairClassTag.counts] at hv₁ hv₂ c1 c2
    exact .inr (.inr (.inr (.inr ⟨by congr <;> omega, by congr <;> omega⟩)))
  | .allOne _, .allOne _ | .allTwo _, .allTwo _ | .block _ _, .block _ _ =>
    obtain ⟨_, c1, c2⟩ := hrot_of _ _ (by simp) (by simp) heq
    simp only [PairClassTag.counts] at c1 c2; exact .inl (by congr)
  | .allOne _, .allTwo _ | .allOne _, .block _ _ | .allOne _, .sepTwo _ _ | .allOne _, .sepOne _ _
  | .allTwo _, .allOne _ | .allTwo _, .block _ _ | .allTwo _, .sepTwo _ _ | .allTwo _, .sepOne _ _
  | .block _ _, .allOne _ | .block _ _, .allTwo _ | .sepTwo _ _, .allOne _ | .sepTwo _ _, .allTwo _
  | .sepOne _ _, .allOne _ | .sepOne _ _, .allTwo _ =>
    obtain ⟨_, c1, c2⟩ := hrot_of _ _ (by simp) (by simp) heq
    simp only [PairClassTag.Valid, PairClassTag.counts] at hv₁ hv₂ c1 c2; omega
private lemma eq_or_swap_of_matches_eq {x₁ x₂ y₁ y₂ : ℤ} {t : PairClassTag}
    (hx : t.Matches x₁ x₂) (hy : t.Matches y₁ y₂) : (y₁ = x₁ ∧ y₂ = x₂) ∨ (y₁ = x₂ ∧ y₂ = x₁) := by
  cases t with
  | id | sepTwo _ _ | sepOne _ _ => rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩; simp
  | allOne _ =>
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  | allTwo _ =>
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases hy with ⟨_, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      first | (exfalso; omega) | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  | block _ _ =>
    rcases hx with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases hy with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      first | (exfalso; omega) | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
private lemma isConj_pair_no_neg_two_implies {x₁ x₂ y₁ y₂ : ℤ}
    (hmin : IsMinimalForConjClass (continuant [x₁, x₂]) [x₁, x₂])
    (hx₁ : x₁ ≠ -2) (hx₂ : x₂ ≠ -2) (hy₁ : y₁ ≠ -2) (hy₂ : y₂ ≠ -2)
    (hc : IsConj (continuant [x₁, x₂]) (continuant [y₁, y₂])) :
    (y₁ = x₁ ∧ y₂ = x₂) ∨ (y₁ = x₂ ∧ y₂ = x₁) ∨
    (x₁ = 3 ∧ x₂ = 3 ∧ y₁ = -3 ∧ y₂ = -3) ∨ (x₁ = -3 ∧ x₂ = -3 ∧ y₁ = 3 ∧ y₂ = 3) := by
  have hminy := hmin.of_isConj hc (isPresentation_continuant_of_ne_nil (by simp)) le_rfl
  obtain ⟨t₁, hv₁, hm₁, heq₁⟩ := exists_tag_of_no_neg_two hmin hx₁ hx₂
  obtain ⟨t₂, hv₂, hm₂, heq₂⟩ := exists_tag_of_no_neg_two hminy hy₁ hy₂
  rcases pairClassTag_equiv_implies hv₁ hv₂
    (heq₁.symm.trans (((isConj_iff_conjClassSP_equiv _ _).mp hc).trans heq₂)) with
    rfl | ⟨p, q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (eq_or_swap_of_matches_eq hm₁ hm₂).imp id .inl
  · rcases hm₁ with ⟨rfl, rfl⟩; rcases hm₂ with ⟨rfl, rfl⟩; exact .inr (.inl ⟨rfl, rfl⟩)
  · rcases hm₁ with ⟨rfl, rfl⟩; rcases hm₂ with ⟨rfl, rfl⟩; exact .inr (.inl ⟨rfl, rfl⟩)
  · rcases hm₁ with ⟨rfl, rfl⟩; rcases hm₂ with ⟨rfl, rfl⟩; exact .inr (.inr (.inl (by norm_num)))
  · rcases hm₁ with ⟨rfl, rfl⟩; rcases hm₂ with ⟨rfl, rfl⟩; exact .inr (.inr (.inr (by norm_num)))

/-- Master classification of conjugacy among length-`2` continuants that are minimal for their
conjugacy class: conjugacy holds iff the pairs are `PairTwoFlip`-equivalent or `{(3, 3), (-3, -3)}`.
-/
theorem isConj_continuant_pair_iff {a₁ a₂ : ℤ}
    (hmin : IsMinimalForConjClass (continuant [a₁, a₂]) [a₁, a₂]) (b₁ b₂ : ℤ) :
    IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂]) ↔
      PairTwoFlip (a₁, a₂) (b₁, b₂) ∨
      (a₁ = 3 ∧ a₂ = 3 ∧ b₁ = -3 ∧ b₂ = -3) ∨ (a₁ = -3 ∧ a₂ = -3 ∧ b₁ = 3 ∧ b₂ = 3) := by
  have eq_of_flip_diag {u v c : ℤ} (hc : |c| ≠ 2) (hf : PairTwoFlip (u, v) (c, c)) :
      u = c ∧ v = c := by
    rcases (pairTwoFlip_iff_eq_or_swap_of_abs_ne_two hc hc).mp hf.symm with h | h <;> exact h
  constructor
  · intro hc
    obtain ⟨x₁, x₂, hfx, hx1, hx2⟩ := exists_pairTwoFlip_ne_neg_two a₁ a₂
    obtain ⟨y₁, y₂, hfy, hy1, hy2⟩ := exists_pairTwoFlip_ne_neg_two b₁ b₂
    have hminx := hmin.of_isConj hfx.isConj (isPresentation_continuant_of_ne_nil (by simp)) le_rfl
    have hcxy := hfx.isConj.symm.trans (hc.trans hfy.isConj)
    rcases isConj_pair_no_neg_two_implies hminx hx1 hx2 hy1 hy2 hcxy with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact .inl (hfx.trans hfy.symm)
    · exact .inl (hfx.trans ((PairTwoFlip.swap _ _).trans hfy.symm))
    · obtain ⟨rfl, rfl⟩ := eq_of_flip_diag (by decide) hfx
      obtain ⟨rfl, rfl⟩ := eq_of_flip_diag (by decide) hfy; exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := eq_of_flip_diag (by decide) hfx
      obtain ⟨rfl, rfl⟩ := eq_of_flip_diag (by decide) hfy; exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)
  · rintro (hf | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact hf.isConj
    · exact counterexample_dimtwo_three_three.2.1
    · exact counterexample_dimtwo_three_three.2.1.symm
/-- A length-`2` continuant `[b₁, b₂]` is conjugate to `[0, 0]` iff `b₁ = 0` and `b₂ = 0`. -/
theorem isConj_continuant_pair_zero_zero_iff (b₁ b₂ : ℤ) :
    IsConj (continuant [0, 0]) (continuant [b₁, b₂]) ↔ b₁ = 0 ∧ b₂ = 0 := by
  rw [isConj_continuant_pair_iff ((isMinimalForConjClass_pair_iff 0 0).mpr (by decide)),
    pairTwoFlip_iff_eq_or_swap_of_abs_ne_two (by decide) (by decide)]; simp
/-- When one entry is `0` and the other has absolute value `> 2`, `[b₁, b₂]` is conjugate to
`[a₁, a₂]` iff `(b₁, b₂)` equals `(a₁, a₂)` or `(a₂, a₁)`. -/
theorem isConj_continuant_pair_zero_gt_two_iff {a₁ a₂ : ℤ}
    (h : (2 < |a₁| ∧ a₂ = 0) ∨ (a₁ = 0 ∧ 2 < |a₂|)) (b₁ b₂ : ℤ) :
    IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂]) ↔
      (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  rcases h with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
  · rw [isConj_continuant_pair_iff ((isMinimalForConjClass_pair_iff a₁ 0).mpr (by
        rcases abs_choice a₁ with h | h <;> simp <;> omega)),
      pairTwoFlip_iff_eq_or_swap_of_abs_ne_two (by omega) (by decide)]; simp
  · rw [isConj_continuant_pair_iff ((isMinimalForConjClass_pair_iff 0 a₂).mpr (by
        rcases abs_choice a₂ with h | h <;> simp <;> omega)),
      pairTwoFlip_iff_eq_or_swap_of_abs_ne_two (by decide) (by omega)]; simp
/-- When `|a₁| > 2`, `|a₂| > 2`, and `(a₁, a₂) ≠ (±3, ±3)`, `[b₁, b₂]` is conjugate to `[a₁, a₂]`
iff `(b₁, b₂)` equals `(a₁, a₂)` or `(a₂, a₁)`. -/
theorem isConj_continuant_pair_gt_two_iff {a₁ a₂ : ℤ} (h₁ : 2 < |a₁|) (h₂ : 2 < |a₂|)
    (h3 : ¬ (a₁ = 3 ∧ a₂ = 3)) (hm3 : ¬ (a₁ = -3 ∧ a₂ = -3)) (b₁ b₂ : ℤ) :
    IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂]) ↔
      (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  rw [isConj_continuant_pair_iff ((isMinimalForConjClass_pair_iff a₁ a₂).mpr (by
      rcases abs_choice a₁ with h | h <;> rcases abs_choice a₂ with h' | h' <;> omega)),
    pairTwoFlip_iff_eq_or_swap_of_abs_ne_two (by omega) (by omega)]; tauto
/-- For `(a₁, a₂) ∈ {(3, 3), (-3, -3)}`, `[b₁, b₂]` is conjugate to `[a₁, a₂]` iff
`(b₁, b₂) ∈ {(3, 3), (-3, -3)}`. -/
theorem isConj_continuant_pair_three_three_iff {a₁ a₂ : ℤ}
    (h : (a₁ = 3 ∧ a₂ = 3) ∨ (a₁ = -3 ∧ a₂ = -3)) (b₁ b₂ : ℤ) :
    IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂]) ↔
      (b₁ = 3 ∧ b₂ = 3) ∨ (b₁ = -3 ∧ b₂ = -3) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [isConj_continuant_pair_iff ((isMinimalForConjClass_pair_iff _ _).mpr (by decide)),
      pairTwoFlip_iff_eq_or_swap_of_abs_ne_two (by decide) (by decide)] <;>
    simp [or_comm]
/-- When `[a₁, a₂]` is minimal for its conjugacy class and `|a₁| = 2 ∨ |a₂| = 2`, `[b₁, b₂]` is
conjugate to `[a₁, a₂]` iff `PairTwoFlip (a₁, a₂) (b₁, b₂)`. -/
theorem isConj_continuant_pair_abs_eq_two_iff {a₁ a₂ : ℤ}
    (hmin : IsMinimalForConjClass (continuant [a₁, a₂]) [a₁, a₂])
    (h2 : |a₁| = 2 ∨ |a₂| = 2) (b₁ b₂ : ℤ) :
    IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂]) ↔ PairTwoFlip (a₁, a₂) (b₁, b₂) := by
  rw [isConj_continuant_pair_iff hmin]
  have : ¬ (a₁ = 3 ∧ a₂ = 3) ∧ ¬ (a₁ = -3 ∧ a₂ = -3) := by
    rcases abs_choice a₁ with h | h <;> rcases abs_choice a₂ with h' | h' <;> omega
  tauto
/-- Explicit `PairTwoFlip` orbit of `(2, 2)`: `{(2, 2), (-2, 0), (0, -2)}`. -/
theorem pairTwoFlip_two_two_iff (b₁ b₂ : ℤ) :
    PairTwoFlip (2, 2) (b₁, b₂) ↔ (b₁ = 2 ∧ b₂ = 2) ∨ (b₁ = -2 ∧ b₂ = 0) ∨ (b₁ = 0 ∧ b₂ = -2) := by
  refine ⟨pairTwoFlip_closed (P := fun q ↦ (q.1 = 2 ∧ q.2 = 2) ∨ (q.1 = -2 ∧ q.2 = 0) ∨
      (q.1 = 0 ∧ q.2 = -2)) (.inl ⟨rfl, rfl⟩)
      (fun _ _ hx hst ↦ by cases hst <;> (dsimp only at hx ⊢; omega)), ?_⟩
  have h0 : PairTwoFlip (2, 2) (-2, 0) := by simpa using PairTwoFlip.twoToNegTwo 0
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.refl _, h0, h0.trans (.swap _ _)]
/-- Explicit `PairTwoFlip` orbit of `(-2, -2)`: `{(-2, -2), (2, 0), (0, 2)}`. -/
theorem pairTwoFlip_neg_two_neg_two_iff (b₁ b₂ : ℤ) :
    PairTwoFlip (-2, -2) (b₁, b₂) ↔
      (b₁ = -2 ∧ b₂ = -2) ∨ (b₁ = 2 ∧ b₂ = 0) ∨ (b₁ = 0 ∧ b₂ = 2) := by
  refine ⟨pairTwoFlip_closed (P := fun q ↦ (q.1 = -2 ∧ q.2 = -2) ∨ (q.1 = 2 ∧ q.2 = 0) ∨
      (q.1 = 0 ∧ q.2 = 2)) (.inl ⟨rfl, rfl⟩)
      (fun _ _ hx hst ↦ by cases hst <;> (dsimp only at hx ⊢; omega)), ?_⟩
  have h0 : PairTwoFlip (-2, -2) (0, 2) := by simpa using PairTwoFlip.negTwoToTwo (-2)
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.refl _, h0.trans (.swap _ _), h0]
/-- Explicit `PairTwoFlip` orbit of `(4, 2)`. -/
theorem pairTwoFlip_four_two_iff (b₁ b₂ : ℤ) :
    PairTwoFlip (4, 2) (b₁, b₂) ↔ (b₁ = 4 ∧ b₂ = 2) ∨ (b₁ = 2 ∧ b₂ = 4) ∨ (b₁ = 2 ∧ b₂ = -2) ∨
      (b₁ = -2 ∧ b₂ = 2) ∨ (b₁ = -4 ∧ b₂ = -2) ∨ (b₁ = -2 ∧ b₂ = -4) := by
  refine ⟨pairTwoFlip_closed (P := fun q ↦ (q.1 = 4 ∧ q.2 = 2) ∨ (q.1 = 2 ∧ q.2 = 4) ∨
      (q.1 = 2 ∧ q.2 = -2) ∨ (q.1 = -2 ∧ q.2 = 2) ∨ (q.1 = -4 ∧ q.2 = -2) ∨ (q.1 = -2 ∧ q.2 = -4))
      (.inl ⟨rfl, rfl⟩) (fun _ _ hx hst ↦ by cases hst <;> (dsimp only at hx ⊢; omega)), ?_⟩
  have h42 : PairTwoFlip (4, 2) (-2, 2) := by simpa using PairTwoFlip.twoToNegTwo 2
  have hm24 : PairTwoFlip (-2, 2) (-2, -4) := by simpa using PairTwoFlip.twoToNegTwo (-4)
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [.refl _, .swap 4 2, h42.trans (.swap (-2) 2), h42,
    (h42.trans hm24).trans (.swap (-2) (-4)), h42.trans hm24]
/-- Explicit `PairTwoFlip` orbit of `(a + 2, 2)` for `a ≥ 3` or `a ≤ -5`. -/
theorem pairTwoFlip_add_two_two_iff {a : ℤ} (ha : a ≤ -5 ∨ 3 ≤ a) (b₁ b₂ : ℤ) :
    PairTwoFlip (a + 2, 2) (b₁, b₂) ↔ (b₁ = a + 2 ∧ b₂ = 2) ∨ (b₁ = 2 ∧ b₂ = a + 2) ∨
      (b₁ = a ∧ b₂ = -2) ∨ (b₁ = -2 ∧ b₂ = a) := by
  refine ⟨pairTwoFlip_closed (P := fun q ↦ (q.1 = a + 2 ∧ q.2 = 2) ∨ (q.1 = 2 ∧ q.2 = a + 2) ∨
      (q.1 = a ∧ q.2 = -2) ∨ (q.1 = -2 ∧ q.2 = a)) (.inl ⟨rfl, rfl⟩)
      (fun _ _ hx hst ↦ by cases hst <;> (dsimp only at hx ⊢; omega)), ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2]
  exacts [.refl _, .swap _ _, (PairTwoFlip.twoToNegTwo a).trans (.swap (-2) a), .twoToNegTwo a]

/-! ### 4. Sharp Repaired Corollary 5.13 -/

/-- Uniqueness up to entry swap for conjugacy-class minimal length-`2` continuants avoiding `±2`
and `(±3, ±3)`. -/
theorem isConj_pair_unique_of_ne_two {a₁ a₂ b₁ b₂ : ℤ}
    (hmin : IsMinimalForConjClass (continuant [a₁, a₂]) [a₁, a₂])
    (h1 : |a₁| ≠ 2) (h2 : |a₂| ≠ 2) (h3 : ¬ (a₁ = 3 ∧ a₂ = 3)) (hm3 : ¬ (a₁ = -3 ∧ a₂ = -3))
    (hc : IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂])) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  rw [isConj_continuant_pair_iff hmin, pairTwoFlip_iff_eq_or_swap_of_abs_ne_two h1 h2] at hc; tauto
/-- Uniqueness up to entry swap among conjugacy-class minimal length-`2` continuants disallowing
`-2` and excluding `(±3, ±3)`. -/
theorem isConj_pair_unique_of_ne_neg_two {a₁ a₂ b₁ b₂ : ℤ}
    (hmin : IsMinimalForConjClass (continuant [a₁, a₂]) [a₁, a₂])
    (ha1 : a₁ ≠ -2) (ha2 : a₂ ≠ -2) (hb1 : b₁ ≠ -2) (hb2 : b₂ ≠ -2)
    (h3 : ¬ (a₁ = 3 ∧ a₂ = 3)) (hm3 : ¬ (a₁ = -3 ∧ a₂ = -3))
    (hc : IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂])) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
  rcases isConj_pair_no_neg_two_implies hmin ha1 ha2 hb1 hb2 hc with
    h | h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  exacts [.inl h, .inr h, absurd ⟨h1, h2⟩ h3, absurd ⟨h1, h2⟩ hm3]
/-- Every length-`2` continuant is conjugate to one avoiding `-2`. -/
theorem exists_isConj_pair_ne_neg_two (a₁ a₂ : ℤ) :
    ∃ b₁ b₂ : ℤ, b₁ ≠ -2 ∧ b₂ ≠ -2 ∧ IsConj (continuant [a₁, a₂]) (continuant [b₁, b₂]) :=
  let ⟨b₁, b₂, hf, h1, h2⟩ := exists_pairTwoFlip_ne_neg_two a₁ a₂; ⟨b₁, b₂, h1, h2, hf.isConj⟩

/-! ### 5. Example 5.14(a)–(d) (``) -/

private lemma mk_eq_continuant_of_sl_eq {A : SL(2, ℤ)} {c : List ℤ}
    (h : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.continuant c ∨
      (A : Matrix (Fin 2) (Fin 2) ℤ) = -Matrix.continuant c) : (A : PSL(2, ℤ)) = continuant c := by
  rw [← mk_continuant]
  rcases h with h | h
  · exact congrArg QuotientGroup.mk (Subtype.ext (by simpa using h))
  · rw [show A = -SpecialLinearGroup.continuant c from Subtype.ext (by simpa using h), mk_neg]
private lemma mk_eq_continuant_pair {A : SL(2, ℤ)} {x y : ℤ}
    (h : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![x * y - 1, -x], ![y, -1]] ∨
      (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-(x * y - 1), x], ![-y, 1]]) :
    (A : PSL(2, ℤ)) = continuant [x, y] :=
  mk_eq_continuant_of_sl_eq <| h.imp
    (fun e ↦ e.trans (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.singleContinuant_mul]))
    (fun e ↦ e.trans (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.singleContinuant_mul]))
/-- `M(3, -1) = [[4, 3], [1, 1]]` conjugated by `M(1, 0)` equals `M(5) = [[5, -1], [1, 0]]`. -/
theorem example_dimtwo_a :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![4, 3], ![1, 1]], by decide⟩
    let C : SL(2, ℤ) := ⟨Matrix.of ![![5, -1], ![1, 0]], by decide⟩
    (A : PSL(2, ℤ)) = continuant [3, -1] ∧ (C : PSL(2, ℤ)) = continuant [5] ∧
      continuant [1, 0] * continuant [3, -1] * (continuant [1, 0])⁻¹ = continuant [5] := by
  intro A C
  refine ⟨mk_eq_continuant_pair (.inr (by decide)),
    mk_eq_continuant_of_sl_eq (.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp [C])), ?_⟩
  have h10 : (continuant [1, 0] : PSL(2, ℤ))⁻¹ = continuant [-1, 0] :=
    inv_eq_of_mul_eq_one_right (by
      rw [show continuant [1, 0] * continuant [-1, 0] =
          continuant [1, 0, -1] * singleContinuant (0 : ℤ) by simp [mul_assoc],
        continuant_triple_zero]
      simpa using (continuant_zero_zero (R := ℤ)))
  calc _ = continuant [1, 0, 3] * continuant [-1, -1, 0] := by rw [h10]; simp [mul_assoc]
    _ = continuant [4, -1, -1, 0] := by rw [continuant_triple_zero]; norm_num
    _ = continuant [5] := by
          rw [← mk_continuant, ← mk_continuant]; exact congrArg QuotientGroup.mk (Subtype.ext (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.singleContinuant_mul]))
/-- `M(-4, -2)`, `M(-2, 2)`, and `M(2, 4)` are mutually conjugate in `PSL(2, ℤ)`. -/
theorem example_dimtwo_b :
    let B₁ : SL(2, ℤ) := ⟨Matrix.of ![![-7, -4], ![2, 1]], by decide⟩
    let B₂ : SL(2, ℤ) := ⟨Matrix.of ![![-5, 2], ![2, -1]], by decide⟩
    let B₃ : SL(2, ℤ) := ⟨Matrix.of ![![7, -2], ![4, -1]], by decide⟩
    (B₁ : PSL(2, ℤ)) = continuant [-4, -2] ∧ (B₂ : PSL(2, ℤ)) = continuant [-2, 2] ∧
      (B₃ : PSL(2, ℤ)) = continuant [2, 4] ∧ IsConj (B₁ : PSL(2, ℤ)) (B₂ : PSL(2, ℤ)) ∧
      IsConj (B₂ : PSL(2, ℤ)) (B₃ : PSL(2, ℤ)) ∧ IsConj (B₁ : PSL(2, ℤ)) (B₃ : PSL(2, ℤ)) := by
  intro B₁ B₂ B₃
  have h1 : (B₁ : PSL(2, ℤ)) = continuant [-4, -2] := mk_eq_continuant_pair (.inr (by decide))
  have h2 : (B₂ : PSL(2, ℤ)) = continuant [-2, 2] := mk_eq_continuant_pair (.inl (by decide))
  have h3 : (B₃ : PSL(2, ℤ)) = continuant [2, 4] := mk_eq_continuant_pair (.inl (by decide))
  have hc12 := (isConj_continuant_pair_two_family (-4)).2.2.1.symm
  have hc23 := (isConj_continuant_pair_two_family 2).2.2.2.1.symm
  exact ⟨h1, h2, h3, h1 ▸ h2 ▸ hc12, h2 ▸ h3 ▸ hc23, h1 ▸ h3 ▸ hc12.trans hc23⟩
/-- `M(7, 2)` and `M(5, -2)` are conjugate in `PSL(2, ℤ)`. -/
theorem example_dimtwo_c :
    let C₁ : SL(2, ℤ) := ⟨Matrix.of ![![13, -7], ![2, -1]], by decide⟩
    let C₂ : SL(2, ℤ) := ⟨Matrix.of ![![11, 5], ![2, 1]], by decide⟩
    (C₁ : PSL(2, ℤ)) = continuant [7, 2] ∧ (C₂ : PSL(2, ℤ)) = continuant [5, -2] ∧
      IsConj (C₁ : PSL(2, ℤ)) (C₂ : PSL(2, ℤ)) := by
  intro C₁ C₂
  have h1 : (C₁ : PSL(2, ℤ)) = continuant [7, 2] := mk_eq_continuant_pair (.inl (by decide))
  have h2 : (C₂ : PSL(2, ℤ)) = continuant [5, -2] := mk_eq_continuant_pair (.inr (by decide))
  exact ⟨h1, h2, h1 ▸ h2 ▸ (isConj_continuant_pair_two_family 5).2.2.1⟩
/-- `M(5, -3)` and `M(-3, 5)` are the only length-`2` continuants in their conjugacy class. -/
theorem example_dimtwo_d :
    let D₁ : SL(2, ℤ) := ⟨Matrix.of ![![16, 5], ![3, 1]], by decide⟩
    let D₂ : SL(2, ℤ) := ⟨Matrix.of ![![-16, 3], ![5, -1]], by decide⟩
    (D₁ : PSL(2, ℤ)) = continuant [5, -3] ∧ (D₂ : PSL(2, ℤ)) = continuant [-3, 5] ∧
      IsConj (D₁ : PSL(2, ℤ)) (D₂ : PSL(2, ℤ)) ∧
      ∀ b₁ b₂ : ℤ, IsConj (D₁ : PSL(2, ℤ)) (continuant [b₁, b₂]) ↔
        (b₁ = 5 ∧ b₂ = -3) ∨ (b₁ = -3 ∧ b₂ = 5) := by
  intro D₁ D₂
  have h1 : (D₁ : PSL(2, ℤ)) = continuant [5, -3] := mk_eq_continuant_pair (.inr (by decide))
  have h2 : (D₂ : PSL(2, ℤ)) = continuant [-3, 5] := mk_eq_continuant_pair (.inl (by decide))
  exact ⟨h1, h2, h1 ▸ h2 ▸ isConj_continuant_pair_swap 5 (-3), fun b₁ b₂ ↦ h1 ▸
    isConj_continuant_pair_gt_two_iff (by decide) (by decide) (by decide) (by decide) b₁ b₂⟩

end Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
