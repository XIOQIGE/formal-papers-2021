module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João N. Esteves, "A Quantization of the
   Loday-Ronco Hopf Algebra", arXiv:2109.09680 (v2), https://arxiv.org/abs/2109.09680, DOI:
   https://doi.org/10.1007/s10468-024-10253-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2109_09680.ClassicalLodayRoncoBridge
public import Papers.arxiv_2109_09680.TopologicalRecursionSubalgebra

import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel

/-!
# Higher-Genus Loop Contraction, Correlation Expansions, and Grading Notes

This module completes the formalization of Section 3.2 (*Genus higher than 0*), the correlation
modules $\mathbf{Corr}$ and $\mathbf{Corr}_{\mathbf{h}}$ and full quantum graphs $t_h$ of
Section 4 (*A quantization of Loday-Ronco Hopf algebra*) of João N. Esteves, *A Quantization of the
Loday-Ronco Hopf Algebra* (`arXiv:2109.09680v2`), together with formalization notes on correlation
grading and Euler-characteristic ranges and a joint non-vacuity witness over `ℂ`, proved under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Section 3.2 (Free-leaf counting, Definition 2 contraction chain, Definition 3)**:
  `isLeafContracted`, `freeLeafCount`, `freeLeafCount_of_isRegularGraph`,
  `euler_freeLeafCount_of_isRegularGraph`, `freeLeafCount_of_contractLeaves_regular`,
  `orderThreeContractionChain`, `psiAllLoopGraphs`, `psiRegularLoopGraphs`,
  `toRegular_psiAllLoopGraphs`.
- **Section 4 (`Corr`, `Corr_h`, full quantum graphs $t_h$, and statement discrepancy checks)**:
  `ClassicalCorr`, `ClassicalCorr.corrZero`, `ClassicalCorr.coeffZero`,
  `ClassicalCorr.toPolyLinear`, `ClassicalCorr.corrZero_mul`, `ClassicalCorr.homogeneousSubmodule`,
  `ClassicalCorr.toPolyAlgEquiv`, `ClassicalCorr.toLodayRonco`,
  `ClassicalCorr.toLodayRonco_injective`, `StableCorrIdx`, `QuantumCorr`, `QuantumCorr.corrW`,
  `QuantumCorr.coeffIdx`, `QuantumCorr.degreeSubmodule`, `QuantumCorr.liftLinear`,
  `corrFullSeries`, `corrFullSeries_even`, `corrFullSeries_odd`, `psiCorrToRegular`,
  `psiCorrToRegular_corrW`, `psiCorrToRegular_corrFullSeries`,
  `psiCorrToRegular_corrFullSeries_mul`, `psiCorrToRegular_corrFullSeries_mem_topRecSubalgebra`,
  `quantumTreeSum`, `quantumTreeSum_corolla`, `toRegular_sum_quantumTreeSum`,
  `freeLeafCount_at_maxGenus`.
- **Statement discrepancy disproofs and joint `ℂ` witness**:
  `corrZero_mul_three_three_ne_six`, `exists_punctures_euler_iff`,
  `irregular_oneTwoLoopOneIrreg_fails_euler`, `irregular_threeLoops_fails_euler`,
  `allLoopGraphs_three_two_ne_regular`, `euler_k_plus_one_punctures_ne_neg_add`,
  `genusExpansion_nonvacuous_complex`.

## Source correspondence

* `Loday-Ronco-quantum-revised-arxiv.tex`, Section 3.2 (Genus higher than 0,
  lines 363–378): Definition 2, chain
  $W^0_5 \to W^1_3 \to W^2_1$ (`orderThreeContractionChain`), and Definition 3
  (`psiAllLoopGraphs`, `psiRegularLoopGraphs`, `toRegular_psiAllLoopGraphs`).
* Section 4 (lines 379–412, full correlation function) and Section 4.1 (lines 807–812):
  `ClassicalCorr`, `QuantumCorr`, even/odd $h$-expansions `corrFullSeries_even` /
  `corrFullSeries_odd`, induced multiplicative grading `psiCorrToRegular_corrFullSeries_mul`, and
  full quantum graphs `quantumTreeSum` / `quantumTreeSum_corolla`.

## Formalization notes

* In `arXiv:2109.09680v2`, Section 4 (`Loday-Ronco-quantum-revised-arxiv.tex:384`), the classical
  product on `Corr` is written as $W^0_k \ast W^0_l = W^0_{k+l}$, which contradicts order additivity
  $-\chi(W^0_k) = k - 2$ at $k = l = 3$ (`corrZero_mul_three_three_ne_six`); the sharp
  order-preserving law is $W^0_k \ast W^0_l = W^0_{k+l-2}$ (`ClassicalCorr.corrZero_mul`).
* In `Loday-Ronco-quantum-revised-arxiv.tex:410,455`, the direct sum for $k[Y^\infty]_h$ restricts
  to $(g, k)$ with $2g + k - 2 = n$, whereas irregular graphs such as `oneTwoLoopOneIrreg`
  (`n = 2, g = 2`) and all-bridge `n = 3, g = 3` trees occur in `QuantumLodayRonco` yet admit no
  $k \ge 1$ satisfying $2g + k - 2 = n$ (`irregular_oneTwoLoopOneIrreg_fails_euler`,
  `irregular_threeLoops_fails_euler`); at `(n, g) = (3, 2)` Definition 3 (`L373-378`)
  sums all $15$ graphs of $(Y^3)^2$ including $10$ irregular graphs rather than the $5$ regular
  graphs of Section 4.1 (`L782-796`, `allLoopGraphs_three_two_ne_regular`); and Section 4.1
  (`L807`) writes $\chi = 2 - 2q - k$ rather than $\chi = 1 - 2q - k$ for $k + 1$ punctures (`L782`)
  (`euler_k_plus_one_punctures_ne_neg_add`).
-/

public section

namespace Papers.arxiv_2109_09680

open scoped BinaryTree TensorProduct
open BinaryTree Equiv.Perm QuantumLodayRonco

universe u

/-! ### 1. Section 3.2: Free-leaf counting, Definition 2 contraction, and Definition 3 -/

section HigherGenusContraction

/-- Whether leaf `j` (for `0 ≤ j < g.numLeaves = g.numNodes + 1`) is incident to a contracted
loop cleft in `g : BinaryTree Bool`. -/
def isLeafContracted (g : BinaryTree Bool) (j : ℕ) : Bool :=
  (if 0 < j then (inOrderLoops g)[j - 1]?.getD false else false) ||
    (inOrderLoops g)[j]?.getD false

/-- Number of free (uncontracted) leaves of a loop graph `g : BinaryTree Bool`. -/
def freeLeafCount (g : BinaryTree Bool) : ℕ :=
  ((Finset.range g.numLeaves).filter fun j ↦ isLeafContracted g j = false).card

theorem isLeafContracted_def (g : BinaryTree Bool) (j : ℕ) :
    isLeafContracted g j =
      ((if 0 < j then (inOrderLoops g)[j - 1]?.getD false else false) ||
        (inOrderLoops g)[j]?.getD false) := by rfl

theorem freeLeafCount_def (g : BinaryTree Bool) :
    freeLeafCount g =
      ((Finset.range g.numLeaves).filter fun j ↦ isLeafContracted g j = false).card := by rfl

private def wordFreeLeafCount (w : List Bool) : ℕ :=
  ((Finset.range (w.length + 1)).filter fun j ↦
    ((if 0 < j then w[j - 1]?.getD false else false) || w[j]?.getD false) = false).card

private lemma wordFreeLeafCount_nil : wordFreeLeafCount [] = 1 := by decide

private lemma wordFreeLeafCount_singleton_false : wordFreeLeafCount [false] = 2 := by decide

private lemma wordFreeLeafCount_singleton_true : wordFreeLeafCount [true] = 0 := by decide

private lemma wordFreeLeafCount_false_cons (w : List Bool) :
    wordFreeLeafCount (false :: w) = wordFreeLeafCount w + 1 := by
  have hPsucc (k : ℕ) :
      ((if 0 < k + 1 then (false :: w)[(k + 1) - 1]?.getD false else false) ||
          (false :: w)[k + 1]?.getD false) =
        ((if 0 < k then w[k - 1]?.getD false else false) || w[k]?.getD false) := by
    cases k <;> simp
  let S₁ := (Finset.range (w.length + 1 + 1)).filter fun j ↦
    ((if 0 < j then (false :: w)[j - 1]?.getD false else false) ||
      (false :: w)[j]?.getD false) = false
  have hsplit : S₁ = insert 0
      (((Finset.range (w.length + 1)).filter fun k ↦
        ((if 0 < k then w[k - 1]?.getD false else false) || w[k]?.getD false) = false).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
    ext j
    rcases j with _ | k
    · simp [S₁]
    · simp only [S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro ⟨hk, hp⟩
        right
        refine ⟨k, ⟨by omega, ?_⟩, rfl⟩
        rw [← hPsucc k]
        exact hp
      · rintro (h0 | ⟨m, ⟨hm, hmP⟩, hmk⟩)
        · exact absurd h0 (Nat.succ_ne_zero k)
        · have hm' : m = k := Nat.succ.inj hmk
          subst m
          exact ⟨by omega, by rw [hPsucc]; exact hmP⟩
  change S₁.card = wordFreeLeafCount w + 1
  rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map]
  rfl

private lemma wordFreeLeafCount_true_false_cons (w : List Bool) :
    wordFreeLeafCount (true :: false :: w) = wordFreeLeafCount w := by
  let S₁ := (Finset.range (w.length + 2 + 1)).filter fun j ↦
    ((if 0 < j then (true :: false :: w)[j - 1]?.getD false else false) ||
      (true :: false :: w)[j]?.getD false) = false
  have hP2 (k : ℕ) :
      ((if 0 < k + 2 then (true :: false :: w)[(k + 2) - 1]?.getD false else false) ||
          (true :: false :: w)[k + 2]?.getD false) =
        ((if 0 < k then w[k - 1]?.getD false else false) || w[k]?.getD false) := by
    cases k <;> simp
  have hmap : S₁ = ((Finset.range (w.length + 1)).filter fun k ↦
      ((if 0 < k then w[k - 1]?.getD false else false) || w[k]?.getD false) = false).map
        ⟨(· + 2), fun _ _ h ↦ Nat.add_right_cancel h⟩ := by
    ext j
    rcases j with _ | _ | k
    · simp only [S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_map]
      constructor
      · intro h; simp at h
      · rintro ⟨m, _, hm⟩; change m + 2 = 0 at hm; omega
    · simp only [S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_map]
      constructor
      · intro h; simp at h
      · rintro ⟨m, _, hm⟩; change m + 2 = 1 at hm; omega
    · simp only [S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_map]
      constructor
      · rintro ⟨hk, hp⟩
        refine ⟨k, ⟨by omega, ?_⟩, rfl⟩
        rw [← hP2 k]
        exact hp
      · rintro ⟨m, ⟨hm, hmP⟩, hmk⟩
        change m + 2 = k + 2 at hmk
        have hm' : m = k := Nat.add_right_cancel hmk
        subst m
        exact ⟨by omega, by rw [hP2]; exact hmP⟩
  change S₁.card = wordFreeLeafCount w
  rw [hmap, Finset.card_map]
  rfl

private lemma wordFreeLeafCount_add_two_mul_count (w : List Bool) (hw : IsRegularWord w) :
    wordFreeLeafCount w + 2 * w.count true = w.length + 1 := by
  match w with
  | [] => simp [wordFreeLeafCount_nil]
  | [false] => simp [wordFreeLeafCount_singleton_false]
  | [true] => simp [wordFreeLeafCount_singleton_true]
  | false :: b₂ :: rest =>
    have hrest : IsRegularWord (b₂ :: rest) := ((isRegularWord_cons_cons _ _ _).mp hw).2
    have ih := wordFreeLeafCount_add_two_mul_count (b₂ :: rest) hrest
    rw [wordFreeLeafCount_false_cons, List.count_cons_of_ne (by decide), List.length_cons]
    omega
  | true :: false :: rest =>
    have hrest : IsRegularWord rest := by
      cases rest with
      | nil => exact isRegularWord_nil
      | cons b₃ tail =>
        exact ((isRegularWord_cons_cons _ _ _).mp ((isRegularWord_cons_cons _ _ _).mp hw).2).2
    have ih := wordFreeLeafCount_add_two_mul_count rest hrest
    rw [wordFreeLeafCount_true_false_cons, List.count_cons_self,
      List.count_cons_of_ne (by decide), List.length_cons, List.length_cons]
    omega
  | true :: true :: _ =>
    exact absurd ⟨rfl, rfl⟩ ((isRegularWord_cons_cons _ _ _).mp hw).1

/-- For any regular loop graph `g`, the free leaves plus twice the contracted loops equal the
total number of leaves: `freeLeafCount g + 2 * loopGenus g = g.numLeaves`. -/
theorem freeLeafCount_of_isRegularGraph {g : BinaryTree Bool} (hg : IsRegularGraph g) :
    freeLeafCount g + 2 * loopGenus g = g.numLeaves := by
  have h := wordFreeLeafCount_add_two_mul_count (inOrderLoops g) ((isRegularGraph_def g).mp hg)
  rw [length_inOrderLoops, ← numLeaves_eq_numNodes_succ, ← loopGenus_def] at h
  simpa [freeLeafCount_def, isLeafContracted_def, wordFreeLeafCount,
    numLeaves_eq_numNodes_succ, length_inOrderLoops] using h

/-- Riemann-surface Euler characteristic identity for every regular loop graph `g` with
`k = freeLeafCount g + 1` external punctures (root `p` plus `freeLeafCount g` free leaves):
`2 * loopGenus g + k - 2 = g.numNodes`. -/
theorem euler_freeLeafCount_of_isRegularGraph {g : BinaryTree Bool} (hg : IsRegularGraph g) :
    2 * loopGenus g + (freeLeafCount g + 1) - 2 = g.numNodes := by
  have h := freeLeafCount_of_isRegularGraph hg
  rw [numLeaves_eq_numNodes_succ] at h
  omega

/-- Under Definition 2 (`defn:connecting`), contracting leaf pair `(i, i + 1)` to a regular
graph `g'` decreases `freeLeafCount` by `2`. -/
theorem freeLeafCount_of_contractLeaves_regular {i : ℕ} {g g' : BinaryTree Bool}
    (hc : contractLeaves i g = some g') (hg' : IsRegularGraph g') :
    freeLeafCount g' + 2 = freeLeafCount g := by
  have hg : IsRegularGraph g := isRegularGraph_of_contractLeaves hc hg'
  have h1 := freeLeafCount_of_isRegularGraph hg
  have h2 := freeLeafCount_of_isRegularGraph hg'
  have hn := numNodes_of_contractLeaves hc
  have hgen := loopGenus_of_contractLeaves hc
  rw [numLeaves_eq_numNodes_succ] at h1 h2
  omega

/-- Explicit order-$3$ contraction sequence $W^0_5 \to W^1_3 \to W^2_1$ (`L365`):
contracting `(0, 1)` then `(2, 3)` on `embedTree (BinaryTree.corolla △ BinaryTree.corolla)`
yields `graftPlain oneLoop oneLoop`, stepping free-leaf count $4 \to 2 \to 0$ with constant order
$3$ and Euler characteristic $-3$. -/
theorem orderThreeContractionChain :
    let g₀ := embedTree (BinaryTree.corolla △ BinaryTree.corolla)
    ∃ g₁ g₂ : BinaryTree Bool,
      contractLeaves 0 g₀ = some g₁ ∧ contractLeaves 2 g₁ = some g₂ ∧
        IsRegularGraph g₀ ∧ IsRegularGraph g₁ ∧ IsRegularGraph g₂ ∧
        freeLeafCount g₀ = 4 ∧ freeLeafCount g₁ = 2 ∧ freeLeafCount g₂ = 0 ∧
        g₂.numNodes = 3 ∧ loopGenus g₂ = 2 := by
  let g₀ := embedTree (BinaryTree.corolla △ BinaryTree.corolla)
  let g₁ := graftPlain oneLoop (embedTree BinaryTree.corolla)
  let g₂ := graftPlain oneLoop oneLoop
  have hc1 : contractLeaves 0 g₀ = some g₁ := by
    simp [g₀, g₁, embedTree_node, embedTree_corolla, elementaryTree_def, oneLoop_def]
  have hc2 : contractLeaves 2 g₁ = some g₂ := by
    simp [g₁, g₂, embedTree_corolla, elementaryTree_def, oneLoop_def]
  have hg₀ : IsRegularGraph g₀ := isRegularGraph_embedTree _
  have hg₁ : IsRegularGraph g₁ := by
    rw [isRegularGraph_graftPlain]; exact ⟨isRegularGraph_oneLoop, isRegularGraph_embedTree _⟩
  have hg₂ : IsRegularGraph g₂ := by
    rw [isRegularGraph_graftPlain]; exact ⟨isRegularGraph_oneLoop, isRegularGraph_oneLoop⟩
  have hn₀ : g₀.numNodes = 3 := by simp [g₀, BinaryTree.corolla_def]
  have hn₁ : g₁.numNodes = 3 := numNodes_of_contractLeaves hc1 |>.trans hn₀
  have hn₂ : g₂.numNodes = 3 := numNodes_of_contractLeaves hc2 |>.trans hn₁
  have hgen₀ : loopGenus g₀ = 0 := loopGenus_embedTree _
  have hgen₁ : loopGenus g₁ = 1 := (loopGenus_of_contractLeaves hc1).trans (by omega)
  have hgen₂ : loopGenus g₂ = 2 := (loopGenus_of_contractLeaves hc2).trans (by omega)
  have hf₀ := freeLeafCount_of_isRegularGraph hg₀
  have hf₁ := freeLeafCount_of_isRegularGraph hg₁
  have hf₂ := freeLeafCount_of_isRegularGraph hg₂
  rw [numLeaves_eq_numNodes_succ, hn₀, hgen₀] at hf₀
  rw [numLeaves_eq_numNodes_succ, hn₁, hgen₁] at hf₁
  rw [numLeaves_eq_numNodes_succ, hn₂, hgen₂] at hf₂
  exact ⟨g₁, g₂, hc1, hc2, hg₀, hg₁, hg₂, by omega, by omega, by omega, hn₂, hgen₂⟩

section DefinitionThree

variable (R : Type u) [CommSemiring R] in
/-- Definition 3 (`Loday-Ronco-quantum-revised-arxiv.tex:373-378`): sum over all loop graphs in
$(Y^n)^g$ inside
`QuantumLodayRonco R`. -/
noncomputable def psiAllLoopGraphs (n g : ℕ) : QuantumLodayRonco R :=
  ∑ x ∈ loopGraphsOfOrderGenus n g, QuantumLodayRonco.of x

/-- Regular quotient image of Definition 3, summing only the regular loop graphs of order `n` and
genus `g` in `RegularQuantumAlgebra R`. -/
noncomputable def psiRegularLoopGraphs {R : Type u} [CommRing R] (n g : ℕ) :
    RegularQuantumAlgebra R :=
  ∑ x ∈ regularLoopGraphsOfOrderGenus n g, ofReg x

theorem psiAllLoopGraphs_def {R : Type u} [CommSemiring R] (n g : ℕ) :
    psiAllLoopGraphs R n g = ∑ x ∈ loopGraphsOfOrderGenus n g, QuantumLodayRonco.of x := by rfl

theorem psiRegularLoopGraphs_def {R : Type u} [CommRing R] (n g : ℕ) :
    psiRegularLoopGraphs (R := R) n g =
      ∑ x ∈ regularLoopGraphsOfOrderGenus n g, ofReg x := by rfl

theorem toRegular_psiAllLoopGraphs {R : Type u} [CommRing R] (n g : ℕ) :
    toRegular R (psiAllLoopGraphs R n g) = psiRegularLoopGraphs n g := by
  rw [psiAllLoopGraphs_def, psiRegularLoopGraphs_def, regularLoopGraphsOfOrderGenus_def, map_sum]
  simp only [← ofReg_def]
  symm
  refine Finset.sum_subset (Finset.filter_subset IsRegularGraph (loopGraphsOfOrderGenus n g))
    fun x hx hnot ↦ ?_
  have hreg : ¬ IsRegularGraph x := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
  exact ofReg_eq_zero_of_not_isRegular (R := R) hreg

end DefinitionThree
end HigherGenusContraction

/-! ### 2. Section 4: `Corr`, `Corr_h`, and full quantum graphs `t_h` -/

section CorrelationModules

/-- Classical genus-$0$ correlation module $\mathbf{Corr} = \bigoplus_{n \ge 0}
\mathbf{Corr}^{(n)}$ spanned freely over `R` by $W^0_k$ ($k \ge 2$). -/
structure ClassicalCorr (R : Type u) [CommSemiring R] : Type u where
  /-- Underlying finitely supported coefficient map indexed by `{ k : ℕ // 2 ≤ k }`. -/
  toFinsupp : { k : ℕ // 2 ≤ k } →₀ R

namespace ClassicalCorr
section ModuleAndPoly
variable {R : Type u} [CommSemiring R]

noncomputable instance instAddCommMonoid : AddCommMonoid (ClassicalCorr R) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc x y z := congrArg mk (add_assoc x.1 y.1 z.1)
  zero_add x := congrArg mk (zero_add x.1)
  add_zero x := congrArg mk (add_zero x.1)
  nsmul_zero x := congrArg mk (zero_nsmul x.1)
  nsmul_succ n x := congrArg mk (succ_nsmul x.1 n)
  add_comm x y := congrArg mk (add_comm x.1 y.1)

noncomputable instance instModule : Module R (ClassicalCorr R) where
  smul r x := ⟨r • x.1⟩
  one_smul x := congrArg mk (one_smul R x.1)
  mul_smul r s x := congrArg mk (mul_smul r s x.1)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := congrArg mk (smul_add r x.1 y.1)
  add_smul r s x := congrArg mk (add_smul r s x.1)
  zero_smul x := congrArg mk (zero_smul R x.1)

/-- Basis correlation symbol $W^0_k$ (`2 ≤ k`) in `ClassicalCorr R`, of order `k - 2`. -/
noncomputable def corrZero (k : ℕ) (hk : 2 ≤ k) : ClassicalCorr R :=
  ⟨Finsupp.single ⟨k, hk⟩ 1⟩

/-- Coordinate functional extracting the $W^0_k$ coefficient of an element of `ClassicalCorr R`. -/
def coeffZero (k : ℕ) (hk : 2 ≤ k) : ClassicalCorr R →ₗ[R] R :=
  { toFun := fun x ↦ x.toFinsupp ⟨k, hk⟩, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }

@[ext] theorem ext {x y : ClassicalCorr R}
    (h : ∀ (k : ℕ) (hk : 2 ≤ k), coeffZero k hk x = coeffZero k hk y) : x = y := by
  cases x; cases y; congr 1; ext ⟨k, hk⟩; exact h k hk

@[simp] theorem coeffZero_corrZero (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    coeffZero (R := R) k hk (corrZero l hl) = if l = k then 1 else 0 := by
  change (Finsupp.single (⟨l, hl⟩ : { m : ℕ // 2 ≤ m }) (1 : R)) ⟨k, hk⟩ = _
  rw [Finsupp.single_apply]
  by_cases h : l = k
  · subst h; simp
  · simp [h]

private noncomputable def equivFinsupp : ClassicalCorr R ≃ₗ[R] ({ k : ℕ // 2 ≤ k } →₀ R) where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def shiftOrderEquiv : { k : ℕ // 2 ≤ k } ≃ ℕ where
  toFun k := k.1 - 2
  invFun n := ⟨n + 2, by omega⟩
  left_inv k := Subtype.ext (by dsimp only; have := k.2; omega)
  right_inv n := by dsimp only; omega

variable (R) in
/-- Canonical `R`-linear isomorphism `ClassicalCorr R ≃ₗ[R] Polynomial R`, sending $W^0_k$ to
$X^{k-2}$. -/
noncomputable def toPolyLinear : ClassicalCorr R ≃ₗ[R] Polynomial R :=
  equivFinsupp.trans <| (Finsupp.domLCongr shiftOrderEquiv).trans
    (AddMonoidAlgebra.coeffLinearEquiv R).symm

@[simp] theorem toPolyLinear_corrZero (k : ℕ) (hk : 2 ≤ k) :
    toPolyLinear R (corrZero k hk) = Polynomial.X ^ (k - 2) := by
  rw [toPolyLinear, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  change (AddMonoidAlgebra.coeffLinearEquiv R).symm
      (Finsupp.domLCongr shiftOrderEquiv (Finsupp.single (⟨k, hk⟩ : { m // 2 ≤ m }) 1)) =
    Polynomial.X ^ (k - 2)
  rw [Finsupp.domLCongr_single]
  change AddMonoidAlgebra.ofCoeff (Finsupp.single (k - 2) (1 : R)) = Polynomial.X ^ (k - 2)
  rw [AddMonoidAlgebra.ofCoeff_single, Polynomial.single_eq_monomial,
    Polynomial.monomial_one_right_eq_X_pow]

@[simp] theorem toPolyLinear_symm_X_pow (n : ℕ) :
    (toPolyLinear R).symm (Polynomial.X ^ n) = corrZero (n + 2) (by omega) := by
  apply (toPolyLinear R).injective
  simp

noncomputable instance instCommSemiring : CommSemiring (ClassicalCorr R) where
  one := corrZero 2 le_rfl
  mul x y := (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R y)
  mul_assoc x y z := by
    apply (toPolyLinear R).injective
    change toPolyLinear R ((toPolyLinear R).symm (toPolyLinear R ((toPolyLinear R).symm _) * _)) =
      toPolyLinear R ((toPolyLinear R).symm (_ * toPolyLinear R ((toPolyLinear R).symm _)))
    simp [mul_assoc]
  one_mul x := by
    change (toPolyLinear R).symm (toPolyLinear R (corrZero 2 le_rfl) * _) = x
    simp
  mul_one x := by
    change (toPolyLinear R).symm (_ * toPolyLinear R (corrZero 2 le_rfl)) = x
    simp
  zero_mul x := by change (toPolyLinear R).symm (toPolyLinear R 0 * _) = 0; simp
  mul_zero x := by change (toPolyLinear R).symm (_ * toPolyLinear R 0) = 0; simp
  left_distrib x y z := by
    change (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R (y + z)) =
      (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R y) +
        (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R z)
    rw [map_add, mul_add, map_add]
  right_distrib x y z := by
    change (toPolyLinear R).symm (toPolyLinear R (x + y) * toPolyLinear R z) =
      (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R z) +
        (toPolyLinear R).symm (toPolyLinear R y * toPolyLinear R z)
    rw [map_add, add_mul, map_add]
  mul_comm x y := by
    change (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R y) =
      (toPolyLinear R).symm (toPolyLinear R y * toPolyLinear R x)
    rw [mul_comm]

theorem one_def : (1 : ClassicalCorr R) = corrZero 2 le_rfl := by rfl

noncomputable instance instAlgebra : Algebra R (ClassicalCorr R) :=
  Algebra.ofModule
    (fun r x y ↦ by
      change (toPolyLinear R).symm (toPolyLinear R (r • x) * toPolyLinear R y) =
        r • (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R y)
      rw [map_smul, smul_mul_assoc, map_smul])
    (fun r x y ↦ by
      change (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R (r • y)) =
        r • (toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R y)
      rw [map_smul, mul_smul_comm, map_smul])

/-- Sharp multiplication law in $\mathbf{Corr}$: $W^0_k \ast W^0_l = W^0_{k+l-2}$ for
$k, l \ge 2$. -/
theorem corrZero_mul (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    corrZero (R := R) k hk * corrZero l hl = corrZero (k + l - 2) (by omega) := by
  change (toPolyLinear R).symm (toPolyLinear R (corrZero k hk) * toPolyLinear R (corrZero l hl)) =
    _
  rw [toPolyLinear_corrZero, toPolyLinear_corrZero, ← pow_add,
    show k - 2 + (l - 2) = (k + l - 2) - 2 by omega, ← toPolyLinear_corrZero,
    LinearEquiv.symm_apply_apply]

variable (R) in
/-- Graded degree-$n$ submodule $\mathbf{Corr}^{(n)}$ (`χ = -n`), spanned over `R` by
$W^0_{n+2}$. -/
noncomputable def homogeneousSubmodule (n : ℕ) : Submodule R (ClassicalCorr R) :=
  Submodule.span R {corrZero (n + 2) (by omega)}

theorem corrZero_mem_homogeneousSubmodule (k : ℕ) (hk : 2 ≤ k) :
    corrZero (R := R) k hk ∈ homogeneousSubmodule R (k - 2) := by
  have h : corrZero (R := R) (k - 2 + 2) (by omega) = corrZero k hk := by
    ext l hl
    simp [show k - 2 + 2 = k by omega]
  rw [← h]
  exact Submodule.subset_span rfl

variable (R) in
/-- Canonical `R`-algebra isomorphism `ClassicalCorr R ≃ₐ[R] Polynomial R` sending $W^0_k$ to
$X^{k-2}$. -/
noncomputable def toPolyAlgEquiv : ClassicalCorr R ≃ₐ[R] Polynomial R where
  __ := toPolyLinear R
  map_mul' x y := by
    change toPolyLinear R ((toPolyLinear R).symm (toPolyLinear R x * toPolyLinear R y)) =
      toPolyLinear R x * toPolyLinear R y
    rw [LinearEquiv.apply_symm_apply]
  commutes' r := by
    change toPolyLinear R (r • corrZero 2 le_rfl) = algebraMap R (Polynomial R) r
    rw [map_smul, toPolyLinear_corrZero, pow_zero, Algebra.algebraMap_eq_smul_one]

@[simp] theorem toPolyAlgEquiv_apply (x : ClassicalCorr R) :
    toPolyAlgEquiv R x = toPolyLinear R x := by rfl

variable (R) in
/-- Canonical injective `R`-algebra homomorphism `ClassicalCorr R →ₐ[R] LodayRonco R` sending
$W^0_k \mapsto \mathbf{(1)}^{k-2}$. -/
noncomputable def toLodayRonco : ClassicalCorr R →ₐ[R] BinaryTree.LodayRonco R :=
  (Polynomial.aeval (LodayRonco.of (R := R) BinaryTree.corolla)).comp (toPolyAlgEquiv R).toAlgHom

@[simp] theorem toLodayRonco_corrZero (k : ℕ) (hk : 2 ≤ k) :
    toLodayRonco R (corrZero k hk) = psiCorrZero R k := by
  rw [toLodayRonco, AlgHom.comp_apply]
  change Polynomial.aeval (LodayRonco.of BinaryTree.corolla)
      (toPolyAlgEquiv R (corrZero k hk)) = _
  rw [toPolyAlgEquiv_apply, toPolyLinear_corrZero, map_pow, Polynomial.aeval_X, psiCorrZero_def]

private lemma coeff_leftComb_aeval_corolla (p : Polynomial R) (n : ℕ) :
    LodayRonco.coeff (BinaryTree.leftComb n)
        (Polynomial.aeval (LodayRonco.of (R := R) BinaryTree.corolla) p) = p.coeff n := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  by_cases hn : n < p.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · rw [map_smul, LodayRonco.of_corolla_pow, map_sum,
        Finset.sum_eq_single (BinaryTree.leftComb n)]
      · simp
      · intro t _ hne
        rw [LodayRonco.coeff_of, ite_eq_right_iff]
        exact fun heq ↦ absurd heq hne
      · intro hnot
        exact (hnot (BinaryTree.mem_treesOfNumNodesEq.mpr (BinaryTree.numNodes_leftComb n))).elim
    · intro m _ hm
      rw [map_smul, LodayRonco.of_corolla_pow, map_sum, Finset.sum_eq_zero, smul_zero]
      intro t ht
      rw [LodayRonco.coeff_of, ite_eq_right_iff]
      exact fun heq ↦ absurd (by
        have hdeg := congrArg BinaryTree.numNodes heq
        rwa [BinaryTree.mem_treesOfNumNodesEq.mp ht, BinaryTree.numNodes_leftComb] at hdeg) hm
    · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_succ_le (Nat.le_of_not_lt hn))).symm
    · intro m hm
      rw [map_smul, LodayRonco.of_corolla_pow, map_sum, Finset.sum_eq_zero, smul_zero]
      intro t ht
      rw [LodayRonco.coeff_of, ite_eq_right_iff]
      intro heq
      have hdeg := congrArg BinaryTree.numNodes heq
      rw [BinaryTree.mem_treesOfNumNodesEq.mp ht, BinaryTree.numNodes_leftComb] at hdeg
      have hm' := Finset.mem_range.mp hm
      omega

theorem toLodayRonco_injective : Function.Injective (toLodayRonco R) := by
  intro x y hxy
  apply (toPolyAlgEquiv R).injective
  ext n
  rw [← coeff_leftComb_aeval_corolla (toPolyAlgEquiv R x) n,
    ← coeff_leftComb_aeval_corolla (toPolyAlgEquiv R y) n]
  exact congrArg (LodayRonco.coeff (BinaryTree.leftComb n)) hxy

end ModuleAndPoly
end ClassicalCorr

/-- Indexing type for stable genus-$g$, $k$-point correlation symbols $W^g_k$ (`1 ≤ k`,
`2 ≤ 2 * g + k`) with Euler-characteristic degree `2 * g + k - 2 ≥ 0`. -/
structure StableCorrIdx : Type where
  /-- Genus $g$. -/
  genus : ℕ
  /-- Number of punctures $k$ (including root $p$, so $k \ge 1$). -/
  punctures : ℕ
  /-- Every correlation symbol has at least the root puncture $p$ ($k \ge 1$). -/
  one_le_punctures : 1 ≤ punctures
  /-- Nonnegative order $-\chi = 2g + k - 2 \ge 0$. -/
  two_le_two_mul_add : 2 ≤ 2 * genus + punctures
  deriving DecidableEq

/-- Euler-characteristic order $n = -\chi = 2g + k - 2$ of a `StableCorrIdx`. -/
def StableCorrIdx.order (idx : StableCorrIdx) : ℕ := 2 * idx.genus + idx.punctures - 2

/-- Quantized formal correlation module $\mathbf{Corr}_{\mathbf{h}} = \bigoplus_{n \ge 0}
\mathbf{Corr}_{\mathbf{h}}^{(n)}$ over $R\llbracket h \rrbracket$ (`PowerSeries R`), generated
freely by stable symbols $W^g_k$. -/
structure QuantumCorr (R : Type u) [CommRing R] : Type u where
  /-- Finitely supported $R\llbracket h \rrbracket$-valued coefficients on `StableCorrIdx`. -/
  toFinsupp : StableCorrIdx →₀ PowerSeries R

namespace QuantumCorr
variable {R : Type u} [CommRing R]

noncomputable instance instAddCommGroup : AddCommGroup (QuantumCorr R) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  add_assoc x y z := congrArg mk (add_assoc x.1 y.1 z.1)
  zero_add x := congrArg mk (zero_add x.1)
  add_zero x := congrArg mk (add_zero x.1)
  nsmul_zero x := congrArg mk (zero_nsmul x.1)
  nsmul_succ n x := congrArg mk (succ_nsmul x.1 n)
  zsmul_zero' x := congrArg mk (zero_zsmul x.1)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.1)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.1)
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.1 y.1)
  add_comm x y := congrArg mk (add_comm x.1 y.1)

noncomputable instance instModule : Module (PowerSeries R) (QuantumCorr R) where
  smul r x := ⟨r • x.1⟩
  one_smul x := congrArg mk (one_smul (PowerSeries R) x.1)
  mul_smul r s x := congrArg mk (mul_smul r s x.1)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := congrArg mk (smul_add r x.1 y.1)
  add_smul r s x := congrArg mk (add_smul r s x.1)
  zero_smul x := congrArg mk (zero_smul (PowerSeries R) x.1)

private noncomputable def toFinsuppLinearEquiv :
    QuantumCorr R ≃ₗ[PowerSeries R] (StableCorrIdx →₀ PowerSeries R) where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Basis correlation symbol $W^g_k$ in `QuantumCorr R`. -/
noncomputable def corrW (g k : ℕ) (hk : 1 ≤ k) (hχ : 2 ≤ 2 * g + k) : QuantumCorr R :=
  ⟨Finsupp.single ⟨g, k, hk, hχ⟩ 1⟩

/-- Coordinate functional extracting the coefficient of `idx : StableCorrIdx` in `QuantumCorr R`. -/
def coeffIdx (idx : StableCorrIdx) : QuantumCorr R →ₗ[PowerSeries R] PowerSeries R :=
  { toFun := fun x ↦ x.toFinsupp idx, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }

@[ext] theorem ext {x y : QuantumCorr R}
    (h : ∀ idx : StableCorrIdx, coeffIdx idx x = coeffIdx idx y) : x = y := by
  cases x; cases y; congr 1; apply Finsupp.ext; exact h

@[simp] theorem coeffIdx_corrW (idx : StableCorrIdx) (g k : ℕ) (hk : 1 ≤ k)
    (hχ : 2 ≤ 2 * g + k) :
    coeffIdx (R := R) idx (corrW g k hk hχ) =
      if idx = ⟨g, k, hk, hχ⟩ then 1 else 0 := by
  change (Finsupp.single (⟨g, k, hk, hχ⟩ : StableCorrIdx) (1 : PowerSeries R)) idx = _
  simp only [Finsupp.single_apply, eq_comm]

variable (R) in
/-- Graded degree-$n$ submodule $\mathbf{Corr}_{\mathbf{h}}^{(n)} \subset
\mathbf{Corr}_{\mathbf{h}}$ (`χ = -n`). -/
def degreeSubmodule (n : ℕ) : Submodule (PowerSeries R) (QuantumCorr R) where
  carrier := {x | ∀ idx : StableCorrIdx, idx.order ≠ n → coeffIdx idx x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy idx hne := by rw [map_add, hx idx hne, hy idx hne, add_zero]
  smul_mem' r x hx idx hne := by rw [map_smul, hx idx hne, smul_eq_mul, mul_zero]

theorem corrW_mem_degreeSubmodule (g k : ℕ) (hk : 1 ≤ k) (hχ : 2 ≤ 2 * g + k) :
    corrW (R := R) g k hk hχ ∈ degreeSubmodule R (2 * g + k - 2) := fun idx hne ↦ by
  rw [coeffIdx_corrW, ite_eq_right_iff]
  exact fun h ↦ absurd (congrArg StableCorrIdx.order h) hne

variable (R) in
private noncomputable def funToRingLmapEquiv
    {M : Type*} [AddCommMonoid M] [Module (PowerSeries R) M] :
    (StableCorrIdx → M) ≃ₗ[PowerSeries R]
      (StableCorrIdx → PowerSeries R →ₗ[PowerSeries R] M) where
  toFun f idx := (LinearMap.ringLmapEquivSelf (PowerSeries R) (PowerSeries R) M).symm (f idx)
  invFun φ idx := LinearMap.ringLmapEquivSelf (PowerSeries R) (PowerSeries R) M (φ idx)
  left_inv f := by ext idx; simp
  right_inv φ := by ext idx; simp
  map_add' f₁ f₂ := by ext idx; simp
  map_smul' r f := by ext idx; simp

variable (R) in
/-- Universal $R\llbracket h \rrbracket$-linear equivalence out of `QuantumCorr R`. -/
noncomputable def liftLinear {M : Type*} [AddCommMonoid M] [Module (PowerSeries R) M] :
    (StableCorrIdx → M) ≃ₗ[PowerSeries R] (QuantumCorr R →ₗ[PowerSeries R] M) :=
  (funToRingLmapEquiv R).trans <| (Finsupp.lsum (PowerSeries R)).trans <|
    LinearEquiv.arrowCongr (toFinsuppLinearEquiv).symm (LinearEquiv.refl (PowerSeries R) M)

@[simp] theorem liftLinear_corrW {M : Type*} [AddCommMonoid M] [Module (PowerSeries R) M]
    (f : StableCorrIdx → M) (g k : ℕ) (hk : 1 ≤ k) (hχ : 2 ≤ 2 * g + k) :
    liftLinear R f (corrW g k hk hχ) = f ⟨g, k, hk, hχ⟩ := by
  simp [liftLinear, funToRingLmapEquiv, toFinsuppLinearEquiv, corrW]

end QuantumCorr

section QuantizedSeries
variable {R : Type u} [CommRing R]

variable (R) in
/-- Full $h$-expanded correlation function $W^{(n)} = \sum_{g=0}^{\lfloor (n+1)/2 \rfloor}
h^g W^g_{n+2-2g}$ in $\mathbf{Corr}_{\mathbf{h}}^{(n)}$ (`eq:fullcorrfun`, lines 390-398). -/
noncomputable def corrFullSeries (n : ℕ) : QuantumCorr R :=
  ∑ g ∈ Finset.range ((n + 1) / 2 + 1),
    if hg : 2 * g ≤ n + 1 then
      (PowerSeries.X (R := R) ^ g) •
        QuantumCorr.corrW g (n + 2 - 2 * g) (by omega) (by omega)
    else 0

theorem corrFullSeries_mem_degreeSubmodule (n : ℕ) :
    corrFullSeries R n ∈ QuantumCorr.degreeSubmodule R n := by
  refine Submodule.sum_mem _ fun g _ ↦ ?_
  split_ifs with hg
  · refine Submodule.smul_mem _ _ ?_
    have hm := QuantumCorr.corrW_mem_degreeSubmodule (R := R) g (n + 2 - 2 * g)
      (by omega) (by omega)
    rwa [show 2 * g + (n + 2 - 2 * g) - 2 = n by omega] at hm
  · exact Submodule.zero_mem _

/-- Even-order expansion (`eq:fullcorrfun`, lines 390-393): for $n = 2m$, the final term is
$h^m W^m_2$. -/
theorem corrFullSeries_even (m : ℕ) :
    corrFullSeries R (2 * m) =
      ∑ g ∈ (Finset.range m).attach,
        (PowerSeries.X (R := R) ^ g.1) •
          QuantumCorr.corrW g.1 (2 * m + 2 - 2 * g.1)
            (by have := Finset.mem_range.mp g.2; omega)
            (by have := Finset.mem_range.mp g.2; omega) +
      (PowerSeries.X (R := R) ^ m) •
        QuantumCorr.corrW m 2 (by omega) (by omega) := by
  rw [corrFullSeries, show (2 * m + 1) / 2 = m by omega, Finset.sum_range_succ,
    dite_eq_left (by omega)]
  congr 1
  · rw [← Finset.sum_attach (Finset.range m)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hg : g.1 < m := Finset.mem_range.mp g.2
    rw [dite_eq_left (by omega)]
  · simp only [show 2 * m + 2 - 2 * m = 2 by omega]

/-- Odd-order expansion (lines 395-398): for $n = 2m + 1$, the final term is
$h^{m+1} W^{m+1}_1$. -/
theorem corrFullSeries_odd (m : ℕ) :
    corrFullSeries R (2 * m + 1) =
      ∑ g ∈ (Finset.range (m + 1)).attach,
        (PowerSeries.X (R := R) ^ g.1) •
          QuantumCorr.corrW g.1 (2 * m + 1 + 2 - 2 * g.1)
            (by have := Finset.mem_range.mp g.2; omega)
            (by have := Finset.mem_range.mp g.2; omega) +
      (PowerSeries.X (R := R) ^ (m + 1)) •
        QuantumCorr.corrW (m + 1) 1 le_rfl (by omega) := by
  rw [corrFullSeries, show (2 * m + 1 + 1) / 2 = m + 1 by omega, Finset.sum_range_succ,
    dite_eq_left (by omega)]
  congr 1
  · rw [← Finset.sum_attach (Finset.range (m + 1))]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hg : g.1 < m + 1 := Finset.mem_range.mp g.2
    rw [dite_eq_left (by omega)]
  · simp only [show 2 * m + 1 + 2 - 2 * (m + 1) = 1 by omega]

variable (R) in
/-- Representation map $\psi : \mathbf{Corr}_{\mathbf{h}} \to
\mathcal{A}_{\mathrm{Reg}}^h(R\llbracket h \rrbracket)$ sending $W^g_k$ to the sum of all regular
loop graphs of order $2g + k - 2$ and genus $g$. -/
noncomputable def psiCorrToRegular :
    QuantumCorr R →ₗ[PowerSeries R] RegularQuantumAlgebra (PowerSeries R) :=
  QuantumCorr.liftLinear R fun idx ↦ psiRegularLoopGraphs idx.order idx.genus

@[simp] theorem psiCorrToRegular_corrW (g k : ℕ) (hk : 1 ≤ k) (hχ : 2 ≤ 2 * g + k) :
    psiCorrToRegular R (QuantumCorr.corrW g k hk hχ) =
      psiRegularLoopGraphs (R := PowerSeries R) (2 * g + k - 2) g :=
  QuantumCorr.liftLinear_corrW _ g k hk hχ

/-- Compatibility between `psiCorrToRegular R (corrFullSeries R n)` in Section 4 and
`psiCorrelation PowerSeries.X n` in Section 4.1. -/
theorem psiCorrToRegular_corrFullSeries (n : ℕ) :
    psiCorrToRegular R (corrFullSeries R n) =
      psiCorrelation (R := PowerSeries R) (PowerSeries.X (R := R)) n := by
  rw [corrFullSeries, map_sum, psiCorrelation_eq_sum_graphs]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hgn : g < (n + 1) / 2 + 1 := Finset.mem_range.mp hg
  rw [dite_eq_left (by omega), map_smul, psiCorrToRegular_corrW]
  simp only [show 2 * g + (n + 2 - 2 * g) - 2 = n by omega, psiRegularLoopGraphs_def]

/-- Multiplicativity of full correlation series representations induced by
$\mathcal{A}^h_{\mathrm{TopRec}}$ (`Loday-Ronco-quantum-revised-arxiv.tex:413,807`):
$\psi(W^{(m)}) \ast_h \psi(W^{(n)}) = \psi(W^{(m+n)})$. -/
theorem psiCorrToRegular_corrFullSeries_mul (m n : ℕ) :
    psiCorrToRegular R (corrFullSeries R m) * psiCorrToRegular R (corrFullSeries R n) =
      psiCorrToRegular R (corrFullSeries R (m + n)) := by
  rw [psiCorrToRegular_corrFullSeries, psiCorrToRegular_corrFullSeries,
    psiCorrToRegular_corrFullSeries, psiCorrelation_def, psiCorrelation_def, psiCorrelation_def,
    ← pow_add]

theorem psiCorrToRegular_corrFullSeries_mem_topRecSubalgebra (n : ℕ) :
    psiCorrToRegular R (corrFullSeries R n) ∈ topRecSubalgebra (PowerSeries R) := by
  rw [psiCorrToRegular_corrFullSeries, psiCorrelation_def]
  exact Subalgebra.pow_mem _
    (Subalgebra.add_mem _ treeReg_mem_topRecSubalgebra
      (Subalgebra.smul_mem _ oneLoopReg_mem_topRecSubalgebra _)) n

variable (R) in
/-- Regular $h$-expanded quantum graph sum $t_h = \sum_{g=0}^{\lfloor (|t|+1)/2 \rfloor}
h^g \sum_{t^g} t^g$ above a planar binary tree `t`, valued in
`QuantumLodayRonco (PowerSeries R)` (`Loday-Ronco-quantum-revised-arxiv.tex:400-407`). -/
noncomputable def quantumTreeSum (t : BinaryTree Unit) : QuantumLodayRonco (PowerSeries R) :=
  ∑ g ∈ Finset.range ((t.numNodes + 1) / 2 + 1),
    (PowerSeries.X (R := R) ^ g) •
      ∑ x ∈ (regularLoopGraphsOfOrderGenus t.numNodes g).filter
          (fun x ↦ underlyingTree x = t),
        QuantumLodayRonco.of x

/-- At the elementary corolla $\tree$, `quantumTreeSum R BinaryTree.corolla` evaluates to
$\tree + h \oneloop$ (`Loday-Ronco-quantum-revised-arxiv.tex:406`). -/
theorem quantumTreeSum_corolla :
    quantumTreeSum R BinaryTree.corolla =
      QuantumLodayRonco.of elementaryTree +
        PowerSeries.X (R := R) • QuantumLodayRonco.of oneLoop := by
  have h0 : (regularLoopGraphsOfOrderGenus 1 0).filter
      (fun x ↦ underlyingTree x = BinaryTree.corolla) = {elementaryTree} := by
    ext x
    simp only [Finset.mem_filter, mem_regularLoopGraphsOfOrderGenus_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn, hg, _⟩, _⟩
      cases x with
      | nil => simp at hn
      | node b l r =>
        have hl : l = .nil :=
          loopGraph_numNodes_eq_zero_iff.mp (by simp only [BinaryTree.numNodes] at hn; omega)
        have hr : r = .nil :=
          loopGraph_numNodes_eq_zero_iff.mp (by simp only [BinaryTree.numNodes] at hn; omega)
        subst hl hr
        cases b
        · rw [elementaryTree_def, graftPlain_eq]
        · simp [loopGenus_def] at hg
    · rintro rfl
      exact ⟨⟨by simp [elementaryTree_def], by simp [elementaryTree_def],
        isRegularGraph_elementaryTree⟩, by simp [elementaryTree_def, BinaryTree.corolla_def]⟩
  have h1 : (regularLoopGraphsOfOrderGenus 1 1).filter
      (fun x ↦ underlyingTree x = BinaryTree.corolla) = {oneLoop} := by
    ext x
    simp only [Finset.mem_filter, mem_regularLoopGraphsOfOrderGenus_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn, hg, _⟩, _⟩
      cases x with
      | nil => simp at hn
      | node b l r =>
        have hl : l = .nil :=
          loopGraph_numNodes_eq_zero_iff.mp (by simp only [BinaryTree.numNodes] at hn; omega)
        have hr : r = .nil :=
          loopGraph_numNodes_eq_zero_iff.mp (by simp only [BinaryTree.numNodes] at hn; omega)
        subst hl hr
        cases b
        · simp [loopGenus_def] at hg
        · rw [oneLoop_def, graftBridge_eq]
    · rintro rfl
      exact ⟨⟨by simp [oneLoop_def], by simp [oneLoop_def], isRegularGraph_oneLoop⟩,
        by simp [oneLoop_def, BinaryTree.corolla_def]⟩
  rw [quantumTreeSum, BinaryTree.numNodes_corolla,
    show ((1 : ℕ) + 1) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1]
  simp

/-- Summing `quantumTreeSum R t` over all $t \in Y^n$ and projecting to regular graphs recovers
$\psi(W^n) = (\tree + h \oneloop)^n$. -/
theorem toRegular_sum_quantumTreeSum (n : ℕ) :
    toRegular (PowerSeries R)
        (∑ t ∈ BinaryTree.treesOfNumNodesEq n, quantumTreeSum R t) =
      psiCorrelation (R := PowerSeries R) (PowerSeries.X (R := R)) n := by
  have hrewrite :
      toRegular (PowerSeries R)
          (∑ t ∈ BinaryTree.treesOfNumNodesEq n, quantumTreeSum R t) =
        ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
          ∑ g ∈ Finset.range ((n + 1) / 2 + 1),
            (PowerSeries.X (R := R) ^ g) •
              ∑ x ∈ (regularLoopGraphsOfOrderGenus n g).filter
                  (fun x ↦ underlyingTree x = t),
                ofReg (R := PowerSeries R) x := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [quantumTreeSum, BinaryTree.mem_treesOfNumNodesEq.mp ht, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, map_sum]
    simp only [← ofReg_def]
  rw [psiCorrelation_eq_sum_graphs, hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.smul_sum, ← Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, BinaryTree.mem_treesOfNumNodesEq,
      mem_regularLoopGraphsOfOrderGenus_iff]
    constructor
    · rintro ⟨t, _, ⟨hn, hg, hreg⟩, rfl⟩; exact ⟨hn, hg, hreg⟩
    · rintro ⟨hn, hg, hreg⟩
      exact ⟨underlyingTree x, by rw [numNodes_underlyingTree, hn], ⟨hn, hg, hreg⟩, rfl⟩
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun x h₁ h₂ ↦ ?_
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- Maximum genus bound (`Loday-Ronco-quantum-revised-arxiv.tex:404`): at $g = \lfloor (n + 1) /
2 \rfloor$,
a regular loop graph of order $n$ has $1$ free leaf ($k = 2$) when $n$ is even and $0$ free leaves
($k = 1$) when $n$ is odd. -/
theorem freeLeafCount_at_maxGenus {x : BinaryTree Bool} (hg : IsRegularGraph x)
    (hmax : loopGenus x = (x.numNodes + 1) / 2) :
    freeLeafCount x = if Even x.numNodes then 1 else 0 := by
  have h := freeLeafCount_of_isRegularGraph hg
  rw [numLeaves_eq_numNodes_succ, hmax] at h
  split_ifs with hev
  · rcases hev with ⟨m, hm⟩
    rw [hm] at h
    omega
  · rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩
    rw [hm] at h
    omega

end QuantizedSeries
end CorrelationModules

/-! ### 3. Statement discrepancy disproofs and joint complex non-vacuity witness -/

section DiscrepanciesAndWitness

/-- **Formalization note 2a** (`Loday-Ronco-quantum-revised-arxiv.tex:384`): the literal product
$W^0_k \ast W^0_l = W^0_{k+l}$ in $\mathbf{Corr}$ fails already at $k = l = 3$ (and at
$k = 2, l = 3$), whereas the sharp order-preserving multiplication law is
$W^0_k \ast W^0_l = W^0_{k+l-2}$ (`ClassicalCorr.corrZero_mul`). -/
theorem corrZero_mul_three_three_ne_six (R : Type u) [CommSemiring R] [Nontrivial R] :
    ClassicalCorr.corrZero (R := R) 3 (by omega) * ClassicalCorr.corrZero 3 (by omega) ≠
        ClassicalCorr.corrZero 6 (by omega) ∧
      psiCorrZero R 3 * psiCorrZero R 3 ≠ psiCorrZero R 6 ∧
      ClassicalCorr.corrZero (R := R) 2 le_rfl * ClassicalCorr.corrZero 3 (by omega) ≠
        ClassicalCorr.corrZero 5 (by omega) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [ClassicalCorr.corrZero_mul] at h
    have hc := congrArg (ClassicalCorr.coeffZero (R := R) 4 (by omega)) h
    simp at hc
  · intro h
    rw [psiCorrZero_mul (by omega) (by omega), psiCorrZero_def, psiCorrZero_def,
      LodayRonco.of_corolla_pow, LodayRonco.of_corolla_pow] at h
    have hc := congrArg (LodayRonco.coeff (BinaryTree.leftComb 2)) h
    have hL : LodayRonco.coeff (R := R) (BinaryTree.leftComb 2)
        (∑ t ∈ BinaryTree.treesOfNumNodesEq (4 - 2), LodayRonco.of t) = 1 := by
      rw [show 4 - 2 = 2 by rfl, map_sum, Finset.sum_eq_single (BinaryTree.leftComb 2)]
      · simp
      · intro t _ hne
        rw [LodayRonco.coeff_of, ite_eq_right_iff]
        exact fun heq ↦ absurd heq hne
      · intro hnot
        exact (hnot (BinaryTree.mem_treesOfNumNodesEq.mpr (BinaryTree.numNodes_leftComb 2))).elim
    have hR : LodayRonco.coeff (R := R) (BinaryTree.leftComb 2)
        (∑ t ∈ BinaryTree.treesOfNumNodesEq (6 - 2), LodayRonco.of t) = 0 := by
      rw [show 6 - 2 = 4 by rfl, map_sum, Finset.sum_eq_zero]
      intro t ht
      rw [LodayRonco.coeff_of, ite_eq_right_iff]
      intro heq
      have hd := congrArg BinaryTree.numNodes heq
      rw [BinaryTree.mem_treesOfNumNodesEq.mp ht, BinaryTree.numNodes_leftComb] at hd
      omega
    rw [hL, hR] at hc
    exact one_ne_zero hc
  · intro h
    rw [ClassicalCorr.corrZero_mul] at h
    have hc := congrArg (ClassicalCorr.coeffZero (R := R) 3 (by omega)) h
    simp at hc

/-- Sharp characterization of when an order-`n`, genus-`g` graph admits a number of punctures
$k \ge 1$ satisfying the Riemann-surface Euler relation $2g + k - 2 = n$. -/
theorem exists_punctures_euler_iff {n g : ℕ} :
    (∃ k : ℕ, 1 ≤ k ∧ 2 * g + k - 2 = n) ↔ 2 * g ≤ n + 1 := by
  constructor
  · rintro ⟨k, hk, heq⟩; omega
  · intro hle
    exact ⟨n + 2 - 2 * g, by omega, by omega⟩

/-- **Formalization note 2b** (`Loday-Ronco-quantum-revised-arxiv.tex:410,455`):
`oneTwoLoopOneIrreg` lies in
$(Y^2)^2$ and appears with nonzero coefficient in $\oneloop \ast_h \oneloop$, yet admits no
number of punctures $k \ge 1$ satisfying $2g + k - 2 = n$ (and specifically $k = 1$ gives
$2 - 2(2) - 1 = -3 \ne -2$). -/
theorem irregular_oneTwoLoopOneIrreg_fails_euler (R : Type u) [CommSemiring R]
    [Nontrivial R] :
    oneTwoLoopOneIrreg ∈ loopGraphsOfOrderGenus 2 2 ∧
      QuantumLodayRonco.coeff (R := R) oneTwoLoopOneIrreg
        (QuantumLodayRonco.of oneLoop * QuantumLodayRonco.of oneLoop) = 1 ∧
      QuantumLodayRonco.coeff (R := R) oneTwoLoopOneIrreg
        (QuantumLodayRonco.of oneLoop * QuantumLodayRonco.of oneLoop) ≠ 0 ∧
      ¬ (∃ k : ℕ, 1 ≤ k ∧
          2 * loopGenus oneTwoLoopOneIrreg + k - 2 = oneTwoLoopOneIrreg.numNodes) ∧
      (2 : ℤ) - 2 * (loopGenus oneTwoLoopOneIrreg : ℤ) - 1 ≠
        -(oneTwoLoopOneIrreg.numNodes : ℤ) := by
  have hn : oneTwoLoopOneIrreg.numNodes = 2 := by
    simp [oneTwoLoopOneIrreg_def, oneLoop_def]
  have hg : loopGenus oneTwoLoopOneIrreg = 2 := by
    simp [oneTwoLoopOneIrreg_def, oneLoop_def]
  have hne : twoOneLoopOneIrreg ≠ oneTwoLoopOneIrreg := fun heq ↦ by
    have hL := congrArg BinaryTree.left heq
    rw [twoOneLoopOneIrreg_def, oneTwoLoopOneIrreg_def, graftBridge_eq, graftBridge_eq] at hL
    simp [oneLoop_def] at hL
  have hcoeff : QuantumLodayRonco.coeff (R := R) oneTwoLoopOneIrreg
      (QuantumLodayRonco.of oneLoop * QuantumLodayRonco.of oneLoop) = 1 := by
    rw [of_oneLoop_mul_of_oneLoop, map_add, coeff_of_self, coeff_of_ne hne, zero_add]
  refine ⟨mem_loopGraphsOfOrderGenus_iff.mpr ⟨hn, hg⟩, hcoeff, hcoeff ▸ one_ne_zero, ?_, ?_⟩
  · rintro ⟨k, hk, heq⟩
    rw [hn, hg] at heq
    omega
  · rw [hn, hg]
    omega

/-- **Formalization note 2b (all-bridge graphs)** (`Loday-Ronco-quantum-revised-arxiv.tex:410`):
the all-bridge
graph of order $3$ and genus $3$ occurs in $\oneloop^3 \in k[Y^\infty]_h$ with nonzero
coefficient, yet admits no $k : \mathbb{N}$ satisfying $2g + k - 2 = n$. -/
theorem irregular_threeLoops_fails_euler (R : Type u) [CommSemiring R] [Nontrivial R] :
    let g₃ := colorTree (BinaryTree.leftComb 3) [true, true, true]
    g₃ ∈ loopGraphsOfOrderGenus 3 3 ∧
      QuantumLodayRonco.coeff (R := R) g₃ (QuantumLodayRonco.of oneLoop ^ 3) = 1 ∧
      QuantumLodayRonco.coeff (R := R) g₃ (QuantumLodayRonco.of oneLoop ^ 3) ≠ 0 ∧
      ¬ (∃ k : ℕ, 2 * loopGenus g₃ + k - 2 = g₃.numNodes) := by
  intro g₃
  have hmem : g₃ ∈ loopGraphsOfOrderGenus 3 3 := by
    rw [mem_loopGraphsOfOrderGenus_iff]
    refine ⟨?_, ?_⟩
    · rw [numNodes_colorTree, BinaryTree.numNodes_leftComb]
    · rw [loopGenus_colorTree (by rw [BinaryTree.numNodes_leftComb]; rfl)]
      rfl
  have hpow : QuantumLodayRonco.of (R := R) oneLoop ^ 3 =
      wordProduct [true, true, true] := by
    simp [wordProduct_def, pow_succ, mul_assoc]
  have hcoeff : QuantumLodayRonco.coeff (R := R) g₃ (QuantumLodayRonco.of oneLoop ^ 3) = 1 := by
    rw [hpow, wordProduct_eq_sum, map_sum, Finset.sum_eq_single (BinaryTree.leftComb 3)]
    · simp [g₃]
    · intro t _ hne
      refine coeff_of_ne fun h ↦ hne ?_
      have hu := congrArg underlyingTree h
      rwa [underlyingTree_colorTree, underlyingTree_colorTree] at hu
    · intro hnot
      exact (hnot (BinaryTree.mem_treesOfNumNodesEq.mpr (BinaryTree.numNodes_leftComb 3))).elim
  refine ⟨hmem, hcoeff, hcoeff ▸ one_ne_zero, ?_⟩
  have hn : g₃.numNodes = 3 := by rw [numNodes_colorTree, BinaryTree.numNodes_leftComb]
  have hg : loopGenus g₃ = 3 := by
    rw [loopGenus_colorTree (by rw [BinaryTree.numNodes_leftComb]; rfl)]; rfl
  rintro ⟨k, hk⟩
  omega

private lemma card_loopGraphsOfOrderGenus (n g : ℕ) :
    (loopGraphsOfOrderGenus n g).card =
      catalan n * ((boolWordsOfLength n).filter fun w ↦ w.count true = g).card := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan, ← Finset.card_product]
  refine Finset.card_nbij' (fun x ↦ (underlyingTree x, inOrderLoops x))
    (fun tw ↦ colorTree tw.1 tw.2) ?_ ?_ ?_ ?_
  · intro x hx
    rcases mem_loopGraphsOfOrderGenus_iff.mp hx with ⟨hn, hg⟩
    simp [hn, ← loopGenus_def, hg]
  · intro tw htw
    rcases tw with ⟨t, w⟩
    rcases Finset.mem_product.mp htw with ⟨ht, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hw, hcount⟩
    have hlen : w.length = t.numNodes := by
      rw [mem_boolWordsOfLength_iff.mp hw, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    simp [BinaryTree.mem_treesOfNumNodesEq.mp ht, loopGenus_colorTree hlen, hcount]
  · intro x _
    exact colorTree_underlyingTree_inOrderLoops x
  · intro tw htw
    rcases tw with ⟨t, w⟩
    rcases Finset.mem_product.mp htw with ⟨ht, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hw, _⟩
    have hlen : w.length = t.numNodes := by
      rw [mem_boolWordsOfLength_iff.mp hw, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    simp [inOrderLoops_colorTree hlen]

private lemma boolWordsOfLength_three_count_two :
    ((boolWordsOfLength 3).filter fun w ↦ w.count true = 2) =
      {[true, true, false], [true, false, true], [false, true, true]} := by
  ext w
  rw [Finset.mem_filter, mem_boolWordsOfLength_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases w with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩
  · simp
  · simp
  · simp
  · cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  · simp

/-- **Formalization note 2c** (`Loday-Ronco-quantum-revised-arxiv.tex:373-378` vs. lines
782-796): Definition 3
sums over all $15$ graphs of $(Y^3)^2$, strictly differing from the $5$ regular graphs of order $3$
and genus $2$ that represent $W^2_1(p)$ in $\mathcal{A}^h_{\mathrm{TopRec}}$. -/
theorem allLoopGraphs_three_two_ne_regular (R : Type u) [CommSemiring R] [Nontrivial R] :
    (loopGraphsOfOrderGenus 3 2).card = 15 ∧
      (regularLoopGraphsOfOrderGenus 3 2).card = 5 ∧
      psiAllLoopGraphs R 3 2 ≠
        ∑ x ∈ regularLoopGraphsOfOrderGenus 3 2, QuantumLodayRonco.of x := by
  have hcard15 : (loopGraphsOfOrderGenus 3 2).card = 15 := by
    have hcat : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide
    rw [card_loopGraphsOfOrderGenus, hcat, boolWordsOfLength_three_count_two,
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hmem1 : threeTwoOneTwoLoopIrreg ∈ loopGraphsOfOrderGenus 3 2 := by
    rw [mem_loopGraphsOfOrderGenus_iff, threeTwoOneTwoLoopIrreg_def, twoOneLoopOneIrreg_def,
      oneLoop_def]
    simp
  have hmem2 : threeTwoOneTwoLoopIrreg ∉ regularLoopGraphsOfOrderGenus 3 2 := by
    rw [mem_regularLoopGraphsOfOrderGenus_iff]
    exact fun ⟨_, _, hreg⟩ ↦ not_isRegularGraph_threeTwoOneTwoLoopIrreg hreg
  refine ⟨hcard15, card_regularLoopGraphsOfOrderGenus_three_two, fun h ↦ ?_⟩
  have hc := congrArg (QuantumLodayRonco.coeff (R := R) threeTwoOneTwoLoopIrreg) h
  have hL : QuantumLodayRonco.coeff (R := R) threeTwoOneTwoLoopIrreg
      (psiAllLoopGraphs R 3 2) = 1 := by
    rw [psiAllLoopGraphs_def, map_sum, Finset.sum_eq_single threeTwoOneTwoLoopIrreg]
    · simp
    · intro x _ hne; exact coeff_of_ne hne
    · intro hnot; exact (hnot hmem1).elim
  have hR : QuantumLodayRonco.coeff (R := R) threeTwoOneTwoLoopIrreg
      (∑ x ∈ regularLoopGraphsOfOrderGenus 3 2, QuantumLodayRonco.of x) = 0 := by
    rw [map_sum, Finset.sum_eq_zero]
    intro x hx
    exact coeff_of_ne fun heq ↦ hmem2 (heq ▸ hx)
  rw [hL, hR] at hc
  exact one_ne_zero hc

/-- **Formalization note 2d** (`Loday-Ronco-quantum-revised-arxiv.tex:807` vs. line 782): for $k
+ 1$ external
legs with $p = 1$ ($\tree$) and $q = 0$ (no loops), so $k + 1 = 3$ ($k = 2$), line 807's
$\chi = 2 - 2q - k$ gives $0 \ne -1$, whereas line 782's $\chi = 1 - 2q - k$ gives
$-1 = -(p + q)$. -/
theorem euler_k_plus_one_punctures_ne_neg_add :
    let p : ℤ := 1
    let q : ℤ := 0
    let k : ℤ := 2
    (2 : ℤ) - 2 * q - k ≠ -(p + q) ∧ (1 : ℤ) - 2 * q - k = -(p + q) := by
  decide

/-- Joint non-vacuity witness over `ℂ` exercising the Loday-Ronco / Malvenuto-Reutenauer / quantum
embeddings, leaf-labeled genus-$0$ trees, contraction chain $W^0_5 \to W^1_3 \to W^2_1$, full
quantum tree $\tree_h = \tree + h \oneloop$, regularized correlation series, and grading
discrepancy witnesses. -/
theorem genusExpansion_nonvacuous_complex :
    BinaryTree.LodayRonco.toMalvenutoReutenauer ℂ
        ((LodayRonco.of BinaryTree.corolla) ^ 3) =
        (MalvenutoReutenauer.of (R := ℂ) 1 1) ^ 3 ∧
      lodayRoncoToQuantumHom ℂ ((LodayRonco.of BinaryTree.corolla) ^ 3) =
        QuantumLodayRonco.of elementaryTree ^ 3 ∧
      sumLeafLabeledTrees ℂ 1 = (2 : ℂ) • LodayRonco.of BinaryTree.corolla ∧
      psiCorrToRegular ℂ (corrFullSeries ℂ 3) =
        psiCorrelation (R := PowerSeries ℂ) (PowerSeries.X (R := ℂ)) 3 ∧
      quantumTreeSum ℂ BinaryTree.corolla =
        QuantumLodayRonco.of elementaryTree +
          PowerSeries.X (R := ℂ) • QuantumLodayRonco.of oneLoop ∧
      ClassicalCorr.corrZero (R := ℂ) 3 (by omega) * ClassicalCorr.corrZero 3 (by omega) ≠
        ClassicalCorr.corrZero 6 (by omega) ∧
      psiAllLoopGraphs ℂ 3 2 ≠
        ∑ x ∈ regularLoopGraphsOfOrderGenus 3 2, QuantumLodayRonco.of x :=
  ⟨(toMalvenutoReutenauer_corolla_node_corolla_and_cube ℂ).2.2,
    lodayRoncoToQuantumHom_of_corolla_pow 3,
    sumLeafLabeledTrees_one,
    psiCorrToRegular_corrFullSeries 3,
    quantumTreeSum_corolla,
    (corrZero_mul_three_three_ne_six ℂ).1,
    (allLoopGraphs_three_two_ne_regular ℂ).2.2⟩

end DiscrepanciesAndWitness

end Papers.arxiv_2109_09680
