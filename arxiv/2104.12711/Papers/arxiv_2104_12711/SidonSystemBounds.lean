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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2104_12711.SidonSystems

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Translation Equivariance and Upper Bounds for $\varphi$-Sidon Systems

This module formalizes Section 4 of Melvyn B. Nathanson,
*The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`), under standard Lean axioms:
* coordinatewise translation $\mathcal{A} + \mathbf{t} = (A_1 + t_1, \dots, A_h + t_h)$,
  translation equivariance $R_{\mathcal{A} + \mathbf{t}, \varphi}(b + \varphi(\mathbf{t})) =
  R_{\mathcal{A}, \varphi}(b)$, translation invariance of $\varphi$-Sidon systems, and
  normalization of nonempty bounded-below systems to nonnegative sets containing $0$;
* the coefficient $\ell^1$-norm $C = \sum_{i=1}^h |c_i|$, the image bound
  $|\varphi(\mathcal{A})| \le 2 C n + 1$, and the equal-size counting inequality
  $q^h \le g (2 C n + 1)$;
* the extremal function $F_{\varphi, g}(n)$ and the asymptotic upper bound
  $\limsup_{n \to \infty} F_{\varphi, g}(n) / n^{1/h} \le (2 g C)^{1/h} < \infty$.

## Main declarations

* `Papers.arxiv_2104_12711.translateTuple`,
  `Papers.arxiv_2104_12711.linearFormRepCount_translateTuple`,
  `Papers.arxiv_2104_12711.isLinearFormSidon_translateTuple_iff`,
  `Papers.arxiv_2104_12711.exists_translateTuple_nonneg_zero_mem`:
  translation equivariance, invariance of $\varphi$-Sidon systems, and normalization to
  nonnegative sets containing $0$.
* `Papers.arxiv_2104_12711.linearFormL1Norm`,
  `Papers.arxiv_2104_12711.linearFormL1Norm_pos`,
  `Papers.arxiv_2104_12711.abs_linearFormEval_le`,
  `Papers.arxiv_2104_12711.card_finsetLinearFormImage_le`,
  `Papers.arxiv_2104_12711.pow_le_mul_two_mul_add_one`:
  the bounds $|\varphi(\mathcal{A})| \le 2 C n + 1$ and $q^h \le g (2 C n + 1)$.
* `Papers.arxiv_2104_12711.maxLinearFormSidonCard`,
  `Papers.arxiv_2104_12711.le_maxLinearFormSidonCard`,
  `Papers.arxiv_2104_12711.maxLinearFormSidonCard_mono`,
  `Papers.arxiv_2104_12711.maxLinearFormSidonCard_pow_le`,
  `Papers.arxiv_2104_12711.limsup_maxLinearFormSidonCard_div_rpow_le`,
  `Papers.arxiv_2104_12711.limsup_maxLinearFormSidonCard_div_rpow_lt_top`:
  the extremal function $F_{\varphi, g}(n)$ and the asymptotic upper bound
  $\limsup_{n \to \infty} F_{\varphi, g}(n) / n^{1/h} \le (2 g C)^{1/h} < \infty$.

## Source correspondence

Corresponds to Section 4 (lines 524–600, ``, ``) of
`main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12711

open Filter
open scoped Topology

/-! ### Translation Equivariance and Normalization -/

/-- Coordinatewise translation $\mathcal{A} + \mathbf{t} = (A_1 + t_1, \dots, A_h + t_h)$. -/
def translateTuple {h : ℕ} (A : Fin h → Set ℤ) (t : Fin h → ℤ) : Fin h → Set ℤ :=
  fun i ↦ {x | ∃ a ∈ A i, a + t i = x}

/-- Definitional unfolding of `translateTuple`. -/
theorem translateTuple_def {h : ℕ} (A : Fin h → Set ℤ) (t : Fin h → ℤ) :
    translateTuple A t = fun i ↦ {x | ∃ a ∈ A i, a + t i = x} := by
  unfold translateTuple; rfl

/-- Membership characterization for a coordinate of `translateTuple`. -/
@[simp, grind =]
theorem mem_translateTuple_iff {h : ℕ} {A : Fin h → Set ℤ} {t : Fin h → ℤ} {i : Fin h} {x : ℤ} :
    x ∈ translateTuple A t i ↔ ∃ a ∈ A i, a + t i = x :=
  Iff.rfl

/-- Translation equivariance of the representation function:
$R_{\mathcal{A} + \mathbf{t}, \varphi}(b + \varphi(\mathbf{t})) = R_{\mathcal{A}, \varphi}(b)$. -/
theorem linearFormRepCount_translateTuple {h : ℕ} (c : Fin h → ℤ) (A : Fin h → Set ℤ)
    (t : Fin h → ℤ) (b : ℤ) :
    linearFormRepCount c (translateTuple A t) (b + linearFormEval c t) =
      linearFormRepCount c A b := by
  rw [linearFormRepCount_def, linearFormRepCount_def]
  have himg : {x : Fin h → ℤ | (∀ i, x i ∈ translateTuple A t i) ∧
        linearFormEval c x = b + linearFormEval c t} =
      (fun a : Fin h → ℤ ↦ fun i ↦ a i + t i) ''
        {a : Fin h → ℤ | (∀ i, a i ∈ A i) ∧ linearFormEval c a = b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_translateTuple_iff]
    constructor
    · rintro ⟨hx, heval⟩
      refine ⟨fun i ↦ x i - t i, ⟨fun i ↦ ?_, ?_⟩, by ext i; ring⟩
      · obtain ⟨a, ha, hat⟩ := hx i
        change x i - t i ∈ A i
        have : x i - t i = a := by linarith
        rwa [this]
      · have h1 : linearFormEval c (fun i ↦ (x i - t i) + t i) =
            linearFormEval c (fun i ↦ x i - t i) + linearFormEval c t :=
          linearFormEval_add c (fun i ↦ x i - t i) t
        have h2 : (fun i ↦ (x i - t i) + t i) = x := by ext i; ring
        rw [h2, heval] at h1
        linarith
    · rintro ⟨a, ⟨ha, heval⟩, rfl⟩
      exact ⟨fun i ↦ ⟨a i, ha i, rfl⟩, by rw [linearFormEval_add, heval]⟩
  rw [himg]
  exact Set.ncard_image_of_injective _ fun a₁ a₂ heq ↦ by
    ext i
    have hi : a₁ i + t i = a₂ i + t i := congrFun heq i
    linarith

private lemma isLinearFormSidon_translateTuple_of {h g : ℕ} {c : Fin h → ℤ} {A : Fin h → Set ℤ}
    {t : Fin h → ℤ} (hS : IsLinearFormSidon c A g) :
    IsLinearFormSidon c (translateTuple A t) g := by
  classical
  rw [isLinearFormSidon_def, isLinearFormSidonOn_def] at hS ⊢
  intro w _ F hF
  let f : (Fin h → ℤ) → (Fin h → ℤ) := fun x i ↦ x i - t i
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    ext i
    have hi : x i - t i = y i - t i := congrFun hxy i
    linarith
  have hcard : (F.image f).card = F.card := Finset.card_image_of_injective F hf_inj
  rw [← hcard]
  refine hS (w - linearFormEval c t) (Set.mem_univ _) (F.image f) ?_
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hxA, hxeval⟩ := hF x hx
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨a₀, ha₀, hxt⟩ := mem_translateTuple_iff.mp (hxA i)
    have heq : f x i = a₀ := by dsimp [f]; linarith
    rwa [heq]
  · have h1 : linearFormEval c (fun i ↦ f x i + t i) =
        linearFormEval c (f x) + linearFormEval c t :=
      linearFormEval_add c (f x) t
    have h2 : (fun i ↦ f x i + t i) = x := by ext i; dsimp [f]; ring
    rw [h2, hxeval] at h1
    linarith

/-- Translation invariance of $\varphi$-Sidon systems: $\mathcal{A} + \mathbf{t}$ is a
$\varphi$-Sidon system of multiplicity `g` if and only if $\mathcal{A}$ is. -/
theorem isLinearFormSidon_translateTuple_iff {h g : ℕ} {c : Fin h → ℤ} {A : Fin h → Set ℤ}
    {t : Fin h → ℤ} :
    IsLinearFormSidon c (translateTuple A t) g ↔ IsLinearFormSidon c A g := by
  constructor
  · intro hS
    have hback : translateTuple (translateTuple A t) (fun i ↦ -t i) = A := by
      funext i
      ext x
      simp only [mem_translateTuple_iff]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        simpa using ha
      · intro hx
        exact ⟨x + t i, ⟨x, hx, rfl⟩, by ring⟩
    rw [← hback]
    exact isLinearFormSidon_translateTuple_of hS
  · exact isLinearFormSidon_translateTuple_of

/-- Normalization of a $\varphi$-Sidon system of nonempty sets bounded below: there exists a
translation vector $\mathbf{t} \in \mathbb{Z}^h$ such that every translated set $A_i + t_i$
contains $0$, consists of nonnegative integers, and forms a $\varphi$-Sidon system of the same
multiplicity `g`. -/
theorem exists_translateTuple_nonneg_zero_mem {h g : ℕ} {c : Fin h → ℤ} {A : Fin h → Set ℤ}
    (hne : ∀ i, (A i).Nonempty) (hbdd : ∀ i, BddBelow (A i))
    (hS : IsLinearFormSidon c A g) :
    ∃ t : Fin h → ℤ,
      (∀ i, (0 : ℤ) ∈ translateTuple A t i) ∧
      (∀ i, ∀ x ∈ translateTuple A t i, 0 ≤ x) ∧
      IsLinearFormSidon c (translateTuple A t) g := by
  have hmin : ∀ i, ∃ m ∈ A i, ∀ a ∈ A i, m ≤ a := fun i ↦ by
    obtain ⟨b, hb⟩ := hbdd i
    exact Int.exists_least_of_bdd ⟨b, fun a ha ↦ hb ha⟩ (hne i)
  choose m hm_mem hm_le using hmin
  refine ⟨fun i ↦ -m i, ?_, ?_, isLinearFormSidon_translateTuple_iff.mpr hS⟩
  · intro i
    exact mem_translateTuple_iff.mpr ⟨m i, hm_mem i, by ring⟩
  · intro i x hx
    obtain ⟨a, ha, rfl⟩ := mem_translateTuple_iff.mp hx
    have hle := hm_le i a ha
    linarith

/-! ### Coefficient $\ell^1$-Norm and Interval Counting Bounds -/

/-- The $\ell^1$-norm $C = \sum_{i=1}^h |c_i|$ of the coefficient vector `c : Fin h → ℤ`. -/
def linearFormL1Norm {h : ℕ} (c : Fin h → ℤ) : ℕ :=
  ∑ i, (c i).natAbs

/-- Definitional unfolding of `linearFormL1Norm`. -/
theorem linearFormL1Norm_def {h : ℕ} (c : Fin h → ℤ) :
    linearFormL1Norm c = ∑ i, (c i).natAbs := by
  unfold linearFormL1Norm; rfl

/-- If `h ≥ 1` and all coefficients `c i` are nonzero, then `linearFormL1Norm c > 0`. -/
theorem linearFormL1Norm_pos {h : ℕ} (hh : 1 ≤ h) {c : Fin h → ℤ} (hc : ∀ i, c i ≠ 0) :
    0 < linearFormL1Norm c := by
  rw [linearFormL1Norm_def]
  exact Finset.sum_pos (fun i _ ↦ Int.natAbs_pos.mpr (hc i))
    ⟨⟨0, hh⟩, Finset.mem_univ _⟩

/-- Triangle inequality bound $|\varphi(a)| \le C n$ when $|a_i| \le n$ for all $i$. -/
theorem abs_linearFormEval_le {h : ℕ} (c a : Fin h → ℤ) {n : ℕ}
    (ha : ∀ i, |a i| ≤ (n : ℤ)) :
    |linearFormEval c a| ≤ (linearFormL1Norm c : ℤ) * (n : ℤ) := by
  rw [linearFormEval_def, linearFormL1Norm_def]
  calc
    |∑ i, c i * a i| ≤ ∑ i, |c i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |a i| := by simp [abs_mul]
    _ ≤ ∑ i, |c i| * (n : ℤ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
    _ = (∑ i, |c i|) * (n : ℤ) := (Finset.sum_mul _ _ _).symm
    _ = ((∑ i, (c i).natAbs : ℕ) : ℤ) * (n : ℤ) := by
      congr 1
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Int.natCast_natAbs (c i)).symm

/-- If every element $a \in A_i$ satisfies $|a| \le n$, then
$\varphi(\mathcal{A}) \subseteq [-Cn, Cn]$ and $|\varphi(\mathcal{A})| \le 2Cn + 1$. -/
theorem card_finsetLinearFormImage_le {h n : ℕ} (c : Fin h → ℤ) (A : Fin h → Finset ℤ)
    (hbound : ∀ i, ∀ a ∈ A i, |a| ≤ (n : ℤ)) :
    (finsetLinearFormImage c A).card ≤ 2 * linearFormL1Norm c * n + 1 := by
  set C := linearFormL1Norm c
  have hsub : finsetLinearFormImage c A ⊆ Finset.Icc (-(C : ℤ) * n) ((C : ℤ) * n) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_finsetLinearFormImage_iff.mp hw
    have habs : |linearFormEval c a| ≤ (C : ℤ) * (n : ℤ) :=
      abs_linearFormEval_le c a fun i ↦ hbound i (a i) (ha i)
    rw [Finset.mem_Icc]
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  calc
    (finsetLinearFormImage c A).card ≤ (Finset.Icc (-(C : ℤ) * n) ((C : ℤ) * n)).card :=
      Finset.card_le_card hsub
    _ = 2 * C * n + 1 := by
      rw [Int.card_Icc]
      have hcast : ((C : ℤ) * (n : ℤ) + 1 - -(C : ℤ) * (n : ℤ)) =
          ((2 * C * n + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hcast, Int.toNat_natCast]

/-- Equal-size interval counting bound: if $\mathcal{A}$ is a $\varphi$-Sidon system of
multiplicity `g` with $|a| \le n$ for all $a \in A_i$ and $|A_i| = q$ for all $i$, then
$q^h \le g (2 C n + 1)$, where $C = \sum_{i=1}^h |c_i|$. -/
theorem pow_le_mul_two_mul_add_one {h g n q : ℕ} {c : Fin h → ℤ} {A : Fin h → Finset ℤ}
    (hbound : ∀ i, ∀ a ∈ A i, |a| ≤ (n : ℤ))
    (hcard : ∀ i, (A i).card = q)
    (hS : IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g) :
    q ^ h ≤ g * (2 * linearFormL1Norm c * n + 1) := by
  have hprod : ∏ i : Fin h, (A i).card = q ^ h := by
    simp [hcard]
  rw [← hprod]
  exact (prod_card_le_mul_card_finsetLinearFormImage hS).trans
    (Nat.mul_le_mul_left g (card_finsetLinearFormImage_le c A hbound))

/-! ### Extremal Function $F_{\varphi, g}(n)$ and Asymptotic Upper Bound -/

/-- The largest integer $q = F_{\varphi, g}(n)$ such that there exists a $\varphi$-Sidon system
$\mathcal{A} = (A_1, \dots, A_h)$ of multiplicity `g` with $A_i \subseteq \{1, \dots, n\}$ and
$|A_i| = q$ for all $i$. -/
noncomputable def maxLinearFormSidonCard {h : ℕ} (c : Fin h → ℤ) (g n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ A : Fin h → Finset ℤ,
    (∀ i, ∀ a ∈ A i, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
    (∀ i, (A i).card = q) ∧
    IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g}

/-- Definitional unfolding of `maxLinearFormSidonCard`. -/
theorem maxLinearFormSidonCard_def {h : ℕ} (c : Fin h → ℤ) (g n : ℕ) :
    maxLinearFormSidonCard c g n =
      sSup {q : ℕ | ∃ A : Fin h → Finset ℤ,
        (∀ i, ∀ a ∈ A i, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
        (∀ i, (A i).card = q) ∧
        IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g} := by
  unfold maxLinearFormSidonCard; rfl

/-- For `h ≥ 1`, the set of achievable equal-size cardinalities in $\{1, \dots, n\}$ is bounded
above by `n`. -/
theorem bddAbove_linearFormSidonCardSet {h : ℕ} (hh : 1 ≤ h) (c : Fin h → ℤ) (g n : ℕ) :
    BddAbove {q : ℕ | ∃ A : Fin h → Finset ℤ,
      (∀ i, ∀ a ∈ A i, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
      (∀ i, (A i).card = q) ∧
      IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g} := by
  refine ⟨n, ?_⟩
  rintro q ⟨A, hA_sub, hA_card, _⟩
  let i₀ : Fin h := ⟨0, hh⟩
  have hsub : A i₀ ⊆ Finset.Icc (1 : ℤ) n := fun a ha ↦ Finset.mem_Icc.mpr (hA_sub i₀ a ha)
  calc
    q = (A i₀).card := (hA_card i₀).symm
    _ ≤ (Finset.Icc (1 : ℤ) n).card := Finset.card_le_card hsub
    _ = n := by simp

/-- For `h ≥ 1`, the empty $h$-tuple witnesses `0` in the defining set of
`maxLinearFormSidonCard`. -/
theorem zero_mem_linearFormSidonCardSet {h : ℕ} (hh : 1 ≤ h) (c : Fin h → ℤ) (g n : ℕ) :
    0 ∈ {q : ℕ | ∃ A : Fin h → Finset ℤ,
      (∀ i, ∀ a ∈ A i, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
      (∀ i, (A i).card = q) ∧
      IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g} := by
  refine ⟨fun _ ↦ ∅, by simp, by simp, ?_⟩
  rw [isLinearFormSidon_def, isLinearFormSidonOn_def]
  intro w _ F hF
  have hF_empty : F = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
    have h0 := (hF a ha).1 ⟨0, hh⟩
    simp at h0
  simp [hF_empty]

/-- Lower bound criterion for $F_{\varphi, g}(n)$ from any witness $\varphi$-Sidon system in
$\{1, \dots, n\}$. -/
theorem le_maxLinearFormSidonCard {h g n q : ℕ} (hh : 1 ≤ h) {c : Fin h → ℤ}
    {A : Fin h → Finset ℤ}
    (hA_sub : ∀ i, ∀ a ∈ A i, (1 : ℤ) ≤ a ∧ a ≤ n)
    (hA_card : ∀ i, (A i).card = q)
    (hS : IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g) :
    q ≤ maxLinearFormSidonCard c g n :=
  le_csSup (bddAbove_linearFormSidonCardSet hh c g n) ⟨A, hA_sub, hA_card, hS⟩

/-- Monotonicity of $F_{\varphi, g}(n)$ in $n$ for `h ≥ 1`. -/
theorem maxLinearFormSidonCard_mono {h : ℕ} (hh : 1 ≤ h) (c : Fin h → ℤ) (g : ℕ) :
    Monotone (maxLinearFormSidonCard c g) := by
  intro m n hmn
  refine csSup_le_csSup (bddAbove_linearFormSidonCardSet hh c g n)
    ⟨0, zero_mem_linearFormSidonCardSet hh c g m⟩ ?_
  rintro q ⟨A, hA_sub, hA_card, hS⟩
  exact ⟨A, fun i a ha ↦ ⟨(hA_sub i a ha).1, (hA_sub i a ha).2.trans (Int.ofNat_le.mpr hmn)⟩,
    hA_card, hS⟩

/-- Finite counting upper bound for $F_{\varphi, g}(n)$:
$F_{\varphi, g}(n)^h \le g (2 C n + 1)$. -/
theorem maxLinearFormSidonCard_pow_le {h g n : ℕ} (hh : 1 ≤ h) (c : Fin h → ℤ) :
    maxLinearFormSidonCard c g n ^ h ≤ g * (2 * linearFormL1Norm c * n + 1) := by
  have hmem : maxLinearFormSidonCard c g n ∈
      {q : ℕ | ∃ A : Fin h → Finset ℤ,
        (∀ i, ∀ a ∈ A i, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
        (∀ i, (A i).card = q) ∧
        IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) g} :=
    Nat.sSup_mem ⟨0, zero_mem_linearFormSidonCardSet hh c g n⟩
      (bddAbove_linearFormSidonCardSet hh c g n)
  obtain ⟨A, hA_sub, hA_card, hS⟩ := hmem
  refine pow_le_mul_two_mul_add_one (fun i a ha ↦ ?_) hA_card hS
  have h1 := (hA_sub i a ha).1
  have h2 := (hA_sub i a ha).2
  rw [abs_of_nonneg (by linarith)]
  exact h2

/-- Asymptotic upper bound for $F_{\varphi, g}(n)$: for `h ≥ 2`, `g ≥ 1`, and any linear form
$\varphi = c_1 x_1 + \cdots + c_h x_h$ with nonzero integer coefficients,
$\limsup_{n \to \infty} \frac{F_{\varphi, g}(n)}{n^{1/h}} \le (2 g C)^{1/h} < \infty$
in `EReal`, where $C = \sum_{i=1}^h |c_i|$. -/
theorem limsup_maxLinearFormSidonCard_div_rpow_le {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {c : Fin h → ℤ} (hc : ∀ i, c i ≠ 0) :
    Filter.limsup
        (fun n : ℕ ↦
          (((maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop ≤
      (((2 * (g : ℝ) * (linearFormL1Norm c : ℝ)) ^ ((1 : ℝ) / h) : ℝ) : EReal) := by
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : (0 : ℝ) < (linearFormL1Norm c : ℝ) :=
    Nat.cast_pos.mpr (linearFormL1Norm_pos hh1 hc)
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  set L : ℝ := (2 * (g : ℝ) * (linearFormL1Norm c : ℝ)) ^ ((1 : ℝ) / h)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) ≤
        (2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_nat : (maxLinearFormSidonCard c g n : ℝ) ^ h ≤
        (g : ℝ) * (2 * (linearFormL1Norm c : ℝ) * (n : ℝ) + 1) := by
      exact_mod_cast maxLinearFormSidonCard_pow_le (g := g) (n := n) hh1 c
    have hdiv_pow : ((maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h)) ^ h ≤
        2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ) := by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / h)) h,
        ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hh_pos.ne', Real.rpow_one,
        div_le_iff₀ hn_pos]
      calc
        (maxLinearFormSidonCard c g n : ℝ) ^ h
            ≤ (g : ℝ) * (2 * (linearFormL1Norm c : ℝ) * (n : ℝ) + 1) := hpow_nat
        _ = (2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ)) * (n : ℝ) := by
          field_simp [hn_pos.ne']
    have hnn_lhs : 0 ≤ (maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) := by
      positivity
    calc
      (maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h)
          = (((maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h)) ^ h) ^
              ((1 : ℝ) / h) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_lhs, mul_one_div_cancel hh_pos.ne',
              Real.rpow_one]
      _ ≤ (2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) :=
        Real.rpow_le_rpow (by positivity) hdiv_pow (by positivity)
  have htend : Tendsto
      (fun n : ℕ ↦ (2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h))
      atTop (𝓝 L) := by
    have h0 : Tendsto (fun n : ℕ ↦ (g : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ ↦ 2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ))
        atTop (𝓝 (2 * (g : ℝ) * (linearFormL1Norm c : ℝ))) := by
      simpa using tendsto_const_nhds.add h0
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / h))
        (2 * (g : ℝ) * (linearFormL1Norm c : ℝ)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
    exact hcont.tendsto.comp hadd
  have htend_ereal : Tendsto
      (fun n : ℕ ↦
        (((2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) : ℝ) :
          EReal))
      atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp htend
  calc
    Filter.limsup
        (fun n : ℕ ↦
          (((maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop
        ≤ Filter.limsup
          (fun n : ℕ ↦
            (((2 * (g : ℝ) * (linearFormL1Norm c : ℝ) + (g : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / h) : ℝ) :
              EReal))
          atTop :=
      Filter.limsup_le_limsup (hbound.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn)
    _ = (L : EReal) := htend_ereal.limsup_eq

/-- Strict finiteness of the asymptotic upper limit for $F_{\varphi, g}(n)$:
$\limsup_{n \to \infty} \frac{F_{\varphi, g}(n)}{n^{1/h}} < \infty$ in `EReal`. -/
theorem limsup_maxLinearFormSidonCard_div_rpow_lt_top {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {c : Fin h → ℤ} (hc : ∀ i, c i ≠ 0) :
    Filter.limsup
        (fun n : ℕ ↦
          (((maxLinearFormSidonCard c g n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop < ⊤ :=
  (limsup_maxLinearFormSidonCard_div_rpow_le hh hg hc).trans_lt (EReal.coe_lt_top _)

end Papers.arxiv_2104_12711
