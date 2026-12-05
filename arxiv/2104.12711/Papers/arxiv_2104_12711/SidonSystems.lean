module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson,
   "The Bose-Chowla argument for Sidon sets", arXiv:2104.12711,
   https://arxiv.org/abs/2104.12711 (DOI: https://doi.org/10.1016/j.jnt.2021.08.005).
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.LinearFormSidon.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $\varphi$-Sidon Systems for Linear Forms

This module formalizes Section 3 of Melvyn B. Nathanson,
*The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`), under standard Lean axioms:
* linear forms $\varphi(x_1, \dots, x_h) = c_1 x_1 + \cdots + c_h x_h$ with integer coefficients,
  built on the canonical `Finset.linearFormEval` carrier, their image $\varphi(\mathcal{A})$ on
  an $h$-tuple of subsets of $\mathbb{Z}$, and the representation function
  $R_{\mathcal{A}, \varphi}(n)$;
* $\varphi$-Sidon systems of multiplicity $g$ on a target set $W \subseteq \mathbb{Z}$ and on
  $\mathbb{Z}$, together with the equivalence with the single-set predicate
  `Set.IsLinearFormSidon` when $g = 1$ and $A_1 = \cdots = A_h = A$;
* the finite-set counting identities $\prod_{i=1}^h |A_i| = \sum_{w \in \varphi(\mathcal{A})}
  R_{\mathcal{A}, \varphi}(w)$ and $\prod_{i=1}^h |A_i| \le g |\varphi(\mathcal{A})|$;
* the mixed-radix example $A_i = [0, d_i - 1]$ for $\varphi = x_1 + d_1 x_2 + \cdots +
  d_1 \cdots d_{h-1} x_h$ and a concrete non-degenerate witness at $h = 2$, $d = (2, 3)$.

## Main declarations

* `Papers.arxiv_2104_12711.linearFormEval`: evaluation
  $\varphi(a_1, \dots, a_h) = \sum_{i=1}^h c_i a_i$ (reusing `Finset.linearFormEval`).
* `Papers.arxiv_2104_12711.linearFormImage`, `Papers.arxiv_2104_12711.linearFormRepCount`:
  image $\varphi(\mathcal{A})$ and representation function $R_{\mathcal{A}, \varphi}(n)$ on an
  $h$-tuple of subsets of $\mathbb{Z}$.
* `Papers.arxiv_2104_12711.IsLinearFormSidonOn`, `Papers.arxiv_2104_12711.IsLinearFormSidon`,
  `Papers.arxiv_2104_12711.isLinearFormSidon_const_one_iff`: $\varphi$-Sidon systems of
  multiplicity $g$ on $W \subseteq \mathbb{Z}$ and on $\mathbb{Z}$, and the bridge to
  `Set.IsLinearFormSidon`.
* `Papers.arxiv_2104_12711.finsetLinearFormImage`,
  `Papers.arxiv_2104_12711.prod_card_eq_sum_linearFormRepCount`,
  `Papers.arxiv_2104_12711.sum_linearFormRepCount_eq_card_image_of_isLinearFormSidon`,
  `Papers.arxiv_2104_12711.prod_card_le_mul_card_finsetLinearFormImage`:
  Section 3 finite-set counting identities and inequalities.
* `Papers.arxiv_2104_12711.mixedRadixCoeff`, `Papers.arxiv_2104_12711.mixedRadixSets`,
  `Papers.arxiv_2104_12711.mixedRadix_linearFormRepCount_eq_one`,
  `Papers.arxiv_2104_12711.mixedRadix_linearFormRepCount_eq_zero`,
  `Papers.arxiv_2104_12711.mixedRadix_isLinearFormSidon`,
  `Papers.arxiv_2104_12711.exists_isLinearFormSidon_witness`:
  the mixed-radix $\varphi$-Sidon system example and a concrete non-degenerate witness.

## Source correspondence

Corresponds to Section 3 (lines 437–512) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12711

/-! ### Linear Forms $\varphi(x_1, \dots, x_h) = \sum_{i=1}^h c_i x_i$ -/

/-- Evaluation of the integer linear form $\varphi(a_1, \dots, a_h) = \sum_{i=1}^h c_i a_i$,
reusing the canonical carrier `Finset.linearFormEval`. -/
abbrev linearFormEval {h : ℕ} (c a : Fin h → ℤ) : ℤ :=
  PaperLib.Finset.linearFormEval c a

/-- Definitional unfolding of `linearFormEval`. -/
theorem linearFormEval_def {h : ℕ} (c a : Fin h → ℤ) :
    linearFormEval c a = ∑ i, c i * a i := by
  simp [linearFormEval, PaperLib.Finset.linearFormEval_def]

/-- Additivity of `linearFormEval` in the tuple argument. -/
@[simp]
theorem linearFormEval_add {h : ℕ} (c a t : Fin h → ℤ) :
    linearFormEval c (fun i ↦ a i + t i) = linearFormEval c a + linearFormEval c t := by
  simp only [linearFormEval_def, mul_add, Finset.sum_add_distrib]

/-! ### $\varphi$-Sidon Systems on Sets of Integers -/

/-- The image $\varphi(\mathcal{A}) = \{\varphi(a_1, \dots, a_h) : a_i \in A_i\}$ of an $h$-tuple
of integer sets under a linear form $\varphi$. -/
def linearFormImage {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) : Set ℤ :=
  {w | ∃ a : Fin h → ℤ, (∀ i, a i ∈ A i) ∧ linearFormEval c a = w}

/-- Definitional unfolding of `linearFormImage`. -/
theorem linearFormImage_def {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) :
    linearFormImage c A = {w | ∃ a : Fin h → ℤ, (∀ i, a i ∈ A i) ∧ linearFormEval c a = w} := by
  unfold linearFormImage; rfl

/-- Membership characterization for `linearFormImage`. -/
@[simp, grind =]
theorem mem_linearFormImage_iff {h : ℕ} {c : Fin h → ℤ} {A : Fin h → Set ℤ} {w : ℤ} :
    w ∈ linearFormImage c A ↔ ∃ a : Fin h → ℤ, (∀ i, a i ∈ A i) ∧ linearFormEval c a = w :=
  Iff.rfl

/-- The representation function $R_{\mathcal{A}, \varphi}(n)$ counting the number of $h$-tuples
$(a_1, \dots, a_h) \in A_1 \times \cdots \times A_h$ with $\varphi(a_1, \dots, a_h) = n$. -/
noncomputable def linearFormRepCount {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) (n : ℤ) : ℕ :=
  {a : Fin h → ℤ | (∀ i, a i ∈ A i) ∧ linearFormEval c a = n}.ncard

/-- Definitional unfolding of `linearFormRepCount`. -/
theorem linearFormRepCount_def {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) (n : ℤ) :
    linearFormRepCount c A n =
      {a : Fin h → ℤ | (∀ i, a i ∈ A i) ∧ linearFormEval c a = n}.ncard := by
  unfold linearFormRepCount; rfl

/-- An $h$-tuple $\mathcal{A} = (A_1, \dots, A_h)$ of sets of integers is a *$\varphi$-Sidon system
of multiplicity `g` for `W`* if every $w \in W$ has at most `g` representations in
$A_1 \times \cdots \times A_h$ under $\varphi$ (stated with finite fiber sets so no implicit
finiteness assumption is needed). -/
def IsLinearFormSidonOn {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) (W : Set ℤ) (g : ℕ) : Prop :=
  ∀ w ∈ W, ∀ F : Finset (Fin h → ℤ),
    (∀ a ∈ F, (∀ i, a i ∈ A i) ∧ linearFormEval c a = w) → F.card ≤ g

/-- Definitional unfolding of `IsLinearFormSidonOn`. -/
theorem isLinearFormSidonOn_def {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) (W : Set ℤ) (g : ℕ) :
    IsLinearFormSidonOn c A W g =
      (∀ w ∈ W, ∀ F : Finset (Fin h → ℤ),
        (∀ a ∈ F, (∀ i, a i ∈ A i) ∧ linearFormEval c a = w) → F.card ≤ g) := by
  unfold IsLinearFormSidonOn; rfl

/-- An $h$-tuple $\mathcal{A}$ is a *$\varphi$-Sidon system of multiplicity `g`* (on $\mathbb{Z}$)
if `IsLinearFormSidonOn c A Set.univ g`. -/
def IsLinearFormSidon {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) (g : ℕ) : Prop :=
  IsLinearFormSidonOn c A Set.univ g

/-- Definitional unfolding of `IsLinearFormSidon`. -/
theorem isLinearFormSidon_def {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ) (g : ℕ) :
    IsLinearFormSidon c A g = IsLinearFormSidonOn c A Set.univ g := by
  unfold IsLinearFormSidon; rfl

/-- Uniqueness characterization of a $\varphi$-Sidon system of multiplicity $1$ for $W$. -/
theorem isLinearFormSidonOn_one_iff {h : ℕ} {c : Fin h → ℤ} {A : Fin h → Set ℤ} {W : Set ℤ} :
    IsLinearFormSidonOn c A W 1 ↔
      ∀ a b : Fin h → ℤ, (∀ i, a i ∈ A i) → (∀ i, b i ∈ A i) →
        linearFormEval c a ∈ W → linearFormEval c a = linearFormEval c b → a = b := by
  classical
  constructor
  · intro hS a b ha hb hw hab
    have hle := hS (linearFormEval c a) hw {a, b} fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨ha, rfl⟩
      · rw [Finset.mem_singleton.mp hx']
        exact ⟨hb, hab.symm⟩
    by_contra hne
    have h2 : ({a, b} : Finset (Fin h → ℤ)).card = 2 := Finset.card_pair hne
    omega
  · intro huniq w hw F hF
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    exact huniq a b (hF a ha).1 (hF b hb).1 ((hF a ha).2 ▸ hw)
      ((hF a ha).2.trans (hF b hb).2.symm)

/-- For a constant $h$-tuple $(A, \dots, A)$, being a $\varphi$-Sidon system of multiplicity $1$
agrees with the canonical single-set predicate `Set.IsLinearFormSidon`. -/
theorem isLinearFormSidon_const_one_iff {h : ℕ} {c : Fin h → ℤ} {A : Set ℤ} :
    IsLinearFormSidon c (fun _ ↦ A) 1 ↔ PaperLib.Set.IsLinearFormSidon c A := by
  rw [isLinearFormSidon_def, isLinearFormSidonOn_one_iff, PaperLib.Set.isLinearFormSidon_iff]
  constructor
  · intro hS x y hx hy hxy
    exact hS x y hx hy (Set.mem_univ _) hxy
  · intro hS a b ha hb _ hab
    exact hS ha hb hab

/-- Monotonicity of `IsLinearFormSidonOn` in the multiplicity bound `g`. -/
theorem IsLinearFormSidonOn.mono_bound {h : ℕ} {c : Fin h → ℤ} {A : Fin h → Set ℤ}
    {W : Set ℤ} {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) (hS : IsLinearFormSidonOn c A W g₁) :
    IsLinearFormSidonOn c A W g₂ :=
  fun w hw F hF ↦ (hS w hw F hF).trans hg

/-- Monotonicity of `IsLinearFormSidon` in the multiplicity bound `g`. -/
theorem IsLinearFormSidon.mono_bound {h : ℕ} {c : Fin h → ℤ} {A : Fin h → Set ℤ}
    {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) (hS : IsLinearFormSidon c A g₁) :
    IsLinearFormSidon c A g₂ :=
  IsLinearFormSidonOn.mono_bound hg hS

/-- For an $h$-tuple of finite sets, `IsLinearFormSidonOn c A W g` is equivalent to
$R_{\mathcal{A}, \varphi}(w) \le g$ for all $w \in W$. -/
theorem isLinearFormSidonOn_iff_forall_repCount_le {h : ℕ} {c : Fin h → ℤ}
    {A : Fin h → Set ℤ} (hA : ∀ i, (A i).Finite) {W : Set ℤ} {g : ℕ} :
    IsLinearFormSidonOn c A W g ↔ ∀ w ∈ W, linearFormRepCount c A w ≤ g := by
  classical
  have hpiFin : {a : Fin h → ℤ | ∀ i, a i ∈ A i}.Finite := Set.Finite.pi' hA
  constructor
  · intro hS w hw
    rw [linearFormRepCount_def]
    have hfin : {a : Fin h → ℤ | (∀ i, a i ∈ A i) ∧ linearFormEval c a = w}.Finite :=
      hpiFin.subset fun a ha ↦ ha.1
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
    exact hS w hw hfin.toFinset fun a ha ↦ hfin.mem_toFinset.mp ha
  · intro hrep w hw F hF
    have hfin : {a : Fin h → ℤ | (∀ i, a i ∈ A i) ∧ linearFormEval c a = w}.Finite :=
      hpiFin.subset fun a ha ↦ ha.1
    calc
      F.card = (F : Set (Fin h → ℤ)).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ {a : Fin h → ℤ | (∀ i, a i ∈ A i) ∧ linearFormEval c a = w}.ncard :=
          Set.ncard_le_ncard (fun a ha ↦ hF a ha) hfin
      _ = linearFormRepCount c A w := rfl
      _ ≤ g := hrep w hw

/-! ### Finite-Set Counting Identities -/

/-- The finite image $\varphi(\mathcal{A})$ for an $h$-tuple of `Finset ℤ`. -/
def finsetLinearFormImage {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Finset ℤ) : Finset ℤ :=
  (Fintype.piFinset A).image (linearFormEval c)

/-- Definitional unfolding of `finsetLinearFormImage`. -/
theorem finsetLinearFormImage_def {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Finset ℤ) :
    finsetLinearFormImage c A = (Fintype.piFinset A).image (linearFormEval c) := by
  unfold finsetLinearFormImage; rfl

/-- Membership characterization for `finsetLinearFormImage`. -/
@[simp, grind =]
theorem mem_finsetLinearFormImage_iff {h : ℕ} {c : Fin h → ℤ} {A : Fin h → Finset ℤ} {w : ℤ} :
    w ∈ finsetLinearFormImage c A ↔
      ∃ a : Fin h → ℤ, (∀ i, a i ∈ A i) ∧ linearFormEval c a = w := by
  simp [finsetLinearFormImage_def, Fintype.mem_piFinset]

/-- Coercion of `finsetLinearFormImage` to `linearFormImage`. -/
@[simp]
theorem coe_finsetLinearFormImage {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Finset ℤ) :
    (finsetLinearFormImage c A : Set ℤ) = linearFormImage c (fun i ↦ (A i : Set ℤ)) := by
  ext w
  simp

/-- Fiber-cardinality formula for `linearFormRepCount` on an $h$-tuple of `Finset ℤ`. -/
theorem linearFormRepCount_coe_finset {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Finset ℤ) (w : ℤ) :
    linearFormRepCount c (fun i ↦ (A i : Set ℤ)) w =
      ((Fintype.piFinset A).filter fun a ↦ linearFormEval c a = w).card := by
  rw [linearFormRepCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp [Fintype.mem_piFinset]

/-- Fundamental counting identity:
$\prod_{i=1}^h |A_i| = \sum_{w \in \varphi(\mathcal{A})} R_{\mathcal{A}, \varphi}(w)$. -/
theorem prod_card_eq_sum_linearFormRepCount {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Finset ℤ) :
    ∏ i, (A i).card =
      ∑ w ∈ finsetLinearFormImage c A, linearFormRepCount c (fun i ↦ (A i : Set ℤ)) w := by
  simp_rw [linearFormRepCount_coe_finset]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.mpr,
    Fintype.card_piFinset]
  intro a ha
  exact Finset.mem_image_of_mem _ ha

/-- If $\mathcal{A}$ is a $\varphi$-Sidon system of multiplicity $1$, then
$\sum_{w \in \varphi(\mathcal{A})} R_{\mathcal{A}, \varphi}(w) = |\varphi(\mathcal{A})|$. -/
theorem sum_linearFormRepCount_eq_card_image_of_isLinearFormSidon {h : ℕ} {c : Fin h → ℤ}
    {A : Fin h → Finset ℤ}
    (hS : IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) 1) :
    ∑ w ∈ finsetLinearFormImage c A, linearFormRepCount c (fun i ↦ (A i : Set ℤ)) w =
      (finsetLinearFormImage c A).card := by
  have hrep : ∀ w ∈ finsetLinearFormImage c A,
      linearFormRepCount c (fun i ↦ (A i : Set ℤ)) w = 1 := by
    intro w hw
    have hle : linearFormRepCount c (fun i ↦ (A i : Set ℤ)) w ≤ 1 :=
      (isLinearFormSidonOn_iff_forall_repCount_le (fun i ↦ (A i).finite_toSet)).mp hS w
        (Set.mem_univ w)
    obtain ⟨a, ha, rfl⟩ := mem_finsetLinearFormImage_iff.mp hw
    have hpos : 1 ≤ linearFormRepCount c (fun i ↦ (A i : Set ℤ)) (linearFormEval c a) := by
      rw [linearFormRepCount_coe_finset]
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha, rfl⟩⟩
    omega
  calc
    ∑ w ∈ finsetLinearFormImage c A, linearFormRepCount c (fun i ↦ (A i : Set ℤ)) w
        = ∑ _w ∈ finsetLinearFormImage c A, 1 := Finset.sum_congr rfl hrep
    _ = (finsetLinearFormImage c A).card := by simp

/-- If $\mathcal{A}$ is a $\varphi$-Sidon system of multiplicity `g`, then
$\prod_{i=1}^h |A_i| \le g |\varphi(\mathcal{A})|$. -/
theorem prod_card_le_mul_card_finsetLinearFormImage {h g : ℕ} {c : Fin h → ℤ}
    {A : Fin h → Finset ℤ}
    (hS : IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g) :
    ∏ i, (A i).card ≤ g * (finsetLinearFormImage c A).card := by
  rw [prod_card_eq_sum_linearFormRepCount]
  calc
    ∑ w ∈ finsetLinearFormImage c A, linearFormRepCount c (fun i ↦ (A i : Set ℤ)) w
        ≤ ∑ _w ∈ finsetLinearFormImage c A, g := Finset.sum_le_sum fun w _ ↦
          (isLinearFormSidonOn_iff_forall_repCount_le (fun i ↦ (A i).finite_toSet)).mp hS w
            (Set.mem_univ w)
    _ = (finsetLinearFormImage c A).card * g := by simp
    _ = g * (finsetLinearFormImage c A).card := mul_comm _ _

/-! ### Mixed-Radix Example -/

/-- Mixed-radix coefficients $c_i = \prod_{j < i} d_j$ for bases $d_1, \dots, d_h$. -/
def mixedRadixCoeff {h : ℕ} (d : Fin h → ℕ) (i : Fin h) : ℤ :=
  ∏ j ∈ Finset.univ.filter (· < i), (d j : ℤ)

/-- Definitional unfolding of `mixedRadixCoeff`. -/
theorem mixedRadixCoeff_def {h : ℕ} (d : Fin h → ℕ) (i : Fin h) :
    mixedRadixCoeff d i = ∏ j ∈ Finset.univ.filter (· < i), (d j : ℤ) := by
  unfold mixedRadixCoeff; rfl

/-- Mixed-radix digit intervals $A_i = \{0, 1, \dots, d_i - 1\} \subseteq \mathbb{Z}$. -/
def mixedRadixSets {h : ℕ} (d : Fin h → ℕ) (i : Fin h) : Finset ℤ :=
  Finset.Ico (0 : ℤ) (d i)

/-- Definitional unfolding of `mixedRadixSets`. -/
theorem mixedRadixSets_def {h : ℕ} (d : Fin h → ℕ) (i : Fin h) :
    mixedRadixSets d i = Finset.Ico (0 : ℤ) (d i) := by
  unfold mixedRadixSets; rfl

/-- Every natural number $w < \prod_{i=1}^h d_i$ has a unique mixed-radix expansion with digits
$0 \le a_i < d_i$. -/
private lemma mixedRadix_existsUnique :
    ∀ (h : ℕ) (d : Fin h → ℕ), (∀ i, 2 ≤ d i) →
      ∀ w : ℕ, w < ∏ i, d i →
        ∃! a : Fin h → ℕ, (∀ i, a i < d i) ∧
          (∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j) * a i) = w
  | 0, d, _, w, hw => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.lt_one_iff] at hw
    subst hw
    refine ⟨Fin.elim0, ⟨fun i ↦ i.elim0, by simp⟩, fun a _ ↦ funext fun i ↦ i.elim0⟩
  | h + 1, d, hd, w, hw => by
    have hd0 : 0 < d 0 := by have := hd 0; omega
    have hprod_split : ∏ i : Fin (h + 1), d i = d 0 * ∏ i : Fin h, d i.succ :=
      Fin.prod_univ_succ d
    rw [hprod_split] at hw
    have hq_lt : w / d 0 < ∏ i : Fin h, d i.succ := (Nat.div_lt_iff_lt_mul hd0).mpr (by linarith)
    obtain ⟨a', ⟨ha'_lt, ha'_sum⟩, ha'_uniq⟩ :=
      mixedRadix_existsUnique h (fun i ↦ d i.succ) (fun i ↦ hd i.succ) (w / d 0) hq_lt
    have hprod_succ : ∀ i : Fin h,
        (∏ j ∈ Finset.univ.filter (· < i.succ), d j) =
          d 0 * ∏ j ∈ Finset.univ.filter (· < i), d j.succ := by
      intro i
      have hset : Finset.univ.filter (· < i.succ) =
          insert 0 ((Finset.univ.filter (· < i)).image Fin.succ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        cases j using Fin.cases with
        | zero => simp [Fin.succ_pos]
        | succ k => simp [Fin.succ_lt_succ_iff]
      rw [hset, Finset.prod_insert (by simp),
        Finset.prod_image (by intro x _ y _ hxy; exact Fin.succ_injective _ hxy)]
    have hsum_step : ∀ a : Fin (h + 1) → ℕ,
        (∑ i : Fin (h + 1), (∏ j ∈ Finset.univ.filter (· < i), d j) * a i) =
          a 0 + d 0 * ∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j.succ) * a i.succ := by
      intro a
      rw [Fin.sum_univ_succ]
      have h0 : Finset.univ.filter (· < (0 : Fin (h + 1))) = ∅ := by
        ext j; simp
      rw [h0, Finset.prod_empty, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hprod_succ i, mul_assoc]
    refine ⟨Fin.cons (w % d 0) a', ⟨?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using Nat.mod_lt w hd0
      | succ k => simpa using ha'_lt k
    · rw [hsum_step]
      simp only [Fin.cons_zero, Fin.cons_succ, ha'_sum]
      have := Nat.mod_add_div w (d 0)
      omega
    · rintro b ⟨hb_lt, hb_sum⟩
      rw [hsum_step] at hb_sum
      have hb0_mod : b 0 = w % d 0 := by
        have hmod : (b 0 + d 0 * ∑ i : Fin h,
            (∏ j ∈ Finset.univ.filter (· < i), d j.succ) * b i.succ) % d 0 = b 0 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb_lt 0)]
        rw [← hb_sum, hmod]
      have htail_eq :
          (∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j.succ) * b i.succ) = w / d 0 := by
        have hdiv : (b 0 + d 0 * ∑ i : Fin h,
            (∏ j ∈ Finset.univ.filter (· < i), d j.succ) * b i.succ) / d 0 =
            ∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j.succ) * b i.succ := by
          rw [Nat.add_mul_div_left _ _ hd0, Nat.div_eq_of_lt (hb_lt 0), zero_add]
        rw [← hb_sum, hdiv]
      have htail : (fun i : Fin h ↦ b i.succ) = a' :=
        ha'_uniq (fun i ↦ b i.succ) ⟨fun i ↦ hb_lt i.succ, htail_eq⟩
      ext i
      cases i using Fin.cases with
      | zero => exact hb0_mod
      | succ k => exact congrFun htail k

/-- Mixed-radix upper bound: every mixed-radix combination with digits $0 \le a_i < d_i$ lies in
$[0, \prod d_i - 1]$. -/
private lemma mixedRadix_sum_lt :
    ∀ (h : ℕ) (d : Fin h → ℕ) (a : Fin h → ℕ), (∀ i, a i < d i) →
      (∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j) * a i) < ∏ i, d i
  | 0, _, _, _ => by simp
  | h + 1, d, a, ha => by
    have hprod_succ : ∀ i : Fin h,
        (∏ j ∈ Finset.univ.filter (· < i.succ), d j) =
          d 0 * ∏ j ∈ Finset.univ.filter (· < i), d j.succ := by
      intro i
      have hset : Finset.univ.filter (· < i.succ) =
          insert 0 ((Finset.univ.filter (· < i)).image Fin.succ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        cases j using Fin.cases with
        | zero => simp [Fin.succ_pos]
        | succ k => simp [Fin.succ_lt_succ_iff]
      rw [hset, Finset.prod_insert (by simp),
        Finset.prod_image (by intro x _ y _ hxy; exact Fin.succ_injective _ hxy)]
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h0 : Finset.univ.filter (· < (0 : Fin (h + 1))) = ∅ := by ext j; simp
    rw [h0, Finset.prod_empty, one_mul]
    have hih := mixedRadix_sum_lt h (fun i ↦ d i.succ) (fun i ↦ a i.succ) (fun i ↦ ha i.succ)
    have hrew : (∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i.succ), d j) * a i.succ) =
        d 0 * ∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j.succ) * a i.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hprod_succ i, mul_assoc]
    rw [hrew]
    have h1 : a 0 + 1 ≤ d 0 := ha 0
    have h2 : (∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j.succ) * a i.succ) + 1 ≤
        ∏ i : Fin h, d i.succ := hih
    nlinarith

/-- For bases $d_i \ge 2$ and $d = \prod_{i=1}^h d_i$, the mixed-radix system has
$R_{\mathcal{A}, \varphi}(w) = 1$ for every $w \in [0, d - 1]$. -/
theorem mixedRadix_linearFormRepCount_eq_one {h : ℕ} {d : Fin h → ℕ} (hd : ∀ i, 2 ≤ d i)
    {w : ℤ} (hw0 : 0 ≤ w) (hw_lt : w < (∏ i, d i : ℕ)) :
    linearFormRepCount (mixedRadixCoeff d) (fun i ↦ (mixedRadixSets d i : Set ℤ)) w = 1 := by
  lift w to ℕ using hw0
  have hw_nat : w < ∏ i, d i := by exact_mod_cast hw_lt
  obtain ⟨a, ⟨ha_lt, ha_sum⟩, ha_uniq⟩ := mixedRadix_existsUnique h d hd w hw_nat
  rw [linearFormRepCount_coe_finset]
  refine Finset.card_eq_one.mpr ⟨fun i ↦ (a i : ℤ), ?_⟩
  ext b
  simp only [Finset.mem_filter, Fintype.mem_piFinset, mixedRadixSets_def, Finset.mem_Ico,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hb_mem, hb_eval⟩
    have hb_nat : ∀ i, (b i).toNat < d i := fun i ↦ by
      have h1 := (hb_mem i).1
      have h2 := (hb_mem i).2
      omega
    have hb_eq_nat : ∀ i, ((b i).toNat : ℤ) = b i := fun i ↦ Int.toNat_of_nonneg (hb_mem i).1
    have hb_sum_nat :
        (∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j) * (b i).toNat) = w := by
      have hcast :
          ((∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j) * (b i).toNat : ℕ) : ℤ) =
            (w : ℤ) := by
        rw [Nat.cast_sum, ← hb_eval, linearFormEval_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_mul, Nat.cast_prod, hb_eq_nat i, mixedRadixCoeff_def]
      exact_mod_cast hcast
    have hfun : (fun i ↦ (b i).toNat) = a := ha_uniq _ ⟨hb_nat, hb_sum_nat⟩
    ext i
    rw [← hb_eq_nat i, congrFun hfun i]
  · rintro rfl
    refine ⟨fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ha_lt i)⟩, ?_⟩
    rw [linearFormEval_def]
    have : (∑ i : Fin h, mixedRadixCoeff d i * (a i : ℤ)) =
        ((∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j) * a i : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_prod, mixedRadixCoeff_def]
    rw [this, ha_sum]

/-- For bases $d_i \ge 2$ and $d = \prod_{i=1}^h d_i$, the mixed-radix system has
$R_{\mathcal{A}, \varphi}(w) = 0$ for every $w \notin [0, d - 1]$. -/
theorem mixedRadix_linearFormRepCount_eq_zero {h : ℕ} {d : Fin h → ℕ}
    {w : ℤ} (hw : w < 0 ∨ (∏ i, d i : ℕ) ≤ w) :
    linearFormRepCount (mixedRadixCoeff d) (fun i ↦ (mixedRadixSets d i : Set ℤ)) w = 0 := by
  rw [linearFormRepCount_coe_finset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha heval
  have ha' : ∀ i, 0 ≤ a i ∧ a i < (d i : ℤ) := fun i ↦ by
    simpa [mixedRadixSets_def] using Fintype.mem_piFinset.mp ha i
  have hnonneg : 0 ≤ linearFormEval (mixedRadixCoeff d) a := by
    rw [linearFormEval_def]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (ha' i).1
    rw [mixedRadixCoeff_def]
    exact Finset.prod_nonneg fun j _ ↦ Int.natCast_nonneg _
  have hlt_nat : (∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j) * (a i).toNat) <
      ∏ i, d i :=
    mixedRadix_sum_lt h d (fun i ↦ (a i).toNat) fun i ↦ by
      have h1 := (ha' i).1; have h2 := (ha' i).2; omega
  have hlt : linearFormEval (mixedRadixCoeff d) a < (∏ i, d i : ℕ) := by
    have hcast : linearFormEval (mixedRadixCoeff d) a =
        ((∑ i : Fin h, (∏ j ∈ Finset.univ.filter (· < i), d j) * (a i).toNat : ℕ) : ℤ) := by
      rw [linearFormEval_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_prod, Int.toNat_of_nonneg (ha' i).1, mixedRadixCoeff_def]
    rw [hcast]
    exact_mod_cast hlt_nat
  rcases hw with hneg | hge <;> linarith

/-- The mixed-radix system $\mathcal{A} = ([0, d_1 - 1], \dots, [0, d_h - 1])$ is a
$\varphi$-Sidon system (of multiplicity $1$). -/
theorem mixedRadix_isLinearFormSidon {h : ℕ} {d : Fin h → ℕ} (hd : ∀ i, 2 ≤ d i) :
    IsLinearFormSidon (mixedRadixCoeff d) (fun i ↦ (mixedRadixSets d i : Set ℤ)) 1 := by
  rw [isLinearFormSidon_def,
    isLinearFormSidonOn_iff_forall_repCount_le (fun i ↦ (mixedRadixSets d i).finite_toSet)]
  intro w _
  by_cases h0 : 0 ≤ w
  · by_cases hlt : w < (∏ i, d i : ℕ)
    · rw [mixedRadix_linearFormRepCount_eq_one hd h0 hlt]
    · push Not at hlt
      rw [mixedRadix_linearFormRepCount_eq_zero (Or.inr hlt)]
      exact Nat.zero_le 1
  · push Not at h0
    rw [mixedRadix_linearFormRepCount_eq_zero (Or.inl h0)]
    exact Nat.zero_le 1

/-- Non-degenerate witness of a $\varphi$-Sidon system of multiplicity $1$ for $h = 2$,
instantiating the mixed-radix example at bases $d = (2, 3)$ (with nonzero coefficients,
$|A_1| = 2$, and $|A_2| = 3$). -/
theorem exists_isLinearFormSidon_witness :
    ∃ (c : Fin 2 → ℤ) (A : Fin 2 → Finset ℤ),
      (∀ i, c i ≠ 0) ∧ (A 0).card = 2 ∧ (A 1).card = 3 ∧
        IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) 1 := by
  refine ⟨mixedRadixCoeff ![2, 3], mixedRadixSets ![2, 3], ?_, ?_, ?_, ?_⟩
  · intro i
    rw [mixedRadixCoeff_def]
    fin_cases i <;> decide
  · simp [mixedRadixSets_def]
  · simp [mixedRadixSets_def]
  · exact mixedRadix_isLinearFormSidon (d := ![2, 3]) fun i ↦ by fin_cases i <;> decide

end Papers.arxiv_2104_12711
