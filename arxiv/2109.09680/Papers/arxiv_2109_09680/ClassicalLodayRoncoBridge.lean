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

public import PaperLib.Combinatorics.PlanarBinaryTree.LodayRoncoEmbedding
public import Papers.arxiv_2109_09680.QuantumHopf

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

/-!
# Classical Loday-Ronco Bridge, Genus-0 Quantum Embedding, and Leaf-Labeled Trees

This module formalizes Section 2 (*Hopf algebra of Loday-Ronco*) and Section 3.1 (*Genus 0*) of
João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra* (`arXiv:2109.09680v2`), together
with the canonical injective bialgebra embedding `lodayRoncoToQuantumHom` from
`BinaryTree.LodayRonco R` into the genus-$0$ sector of `QuantumLodayRonco R`, proved under standard
Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Section 2 (Shuffles, Loday-Ronco identities, and genus-$0$ quantum embedding)**:
  `shufflesFinset_one_two`, `malvenutoReutenauer_of_one_cube_eq`, `lodayRonco_of_corolla_cube_eq`,
  `toMalvenutoReutenauer_corolla_node_corolla_and_cube`, `lodayRonco_graft_mul_graft`,
  `lodayRonco_mul_one_and_one_mul`, `lodayRoncoToQuantumLinear`, `lodayRoncoToQuantumLinear_of`,
  `coeff_embedTree_lodayRoncoToQuantumLinear`, `lodayRoncoToQuantumLinear_injective`,
  `lodayRoncoToQuantumHom`, `lodayRoncoToQuantumHom_of`, `lodayRoncoToQuantumHom_injective`,
  `lodayRoncoToQuantumHom_of_corolla`, `lodayRoncoToQuantumHom_of_corolla_pow`,
  `lodayRoncoToQuantumHom_antipode`.
- **Section 3.1 (Leaf-labeled trees, Definition 1, Example 2, Proposition 1, Theorem 1)**:
  `numLeaves_eq_numNodes_succ`, `leafLabeledTreesFinset`, `leafLabeledTreesFinset_def`,
  `mem_leafLabeledTreesFinset_iff`, `card_leafLabeledTreesFinset`, `graftLeafLabeled`,
  `sumLeafLabeledTrees`, `sumLeafLabeledTrees_def`, `sumLeafLabeledTrees_eq_factorial_smul_sum`,
  `sumLeafLabeledTrees_zero`, `sumLeafLabeledTrees_one`, `sum_treesOfNumNodesEq_succ_graftLin`,
  `sumLeafLabeledTrees_succ_graftLin`, `sumLeafLabeledTrees_eq_factorial_mul_corolla_pow`,
  `psiCorrZero`, `psiCorrZero_def`, `psiCorrZero_two`, `psiCorrZero_three`, `psiCorrZero_mul`,
  `lodayRoncoToQuantumHom_psiCorrZero`.

## Source correspondence

* `Loday-Ronco-quantum-revised-arxiv.tex`, Section 2 (lines 180–250,
  planar binary tree figures 2.1–2.4): `(1,2)`-shuffles, $\mathbf{(1)}^3$ in $k[S^\infty]$ and
  $k[Y^\infty]$, recursive identities for grafting and units, and
  Hopf embedding `lodayRoncoToQuantumHom`.
* Section 3.1 (Genus 0, lines 329–361): Definition 1, Example 2, Proposition 1, and Theorem 1.

## Formalization notes

None (see `AiryCurve.lean`, `GenusExpansion.lean`, and `Cohomology.lean` for Section 3, Section 4,
and Section 5 statement discrepancy notes).
-/

public section

namespace Papers.arxiv_2109_09680

open scoped BinaryTree TensorProduct
open BinaryTree Equiv.Perm QuantumLodayRonco

universe u

/-! ### 1. Section 2: Symmetric-group shuffles, Loday-Ronco, and genus-0 quantum embedding -/

section SectionTwo

/-- The three $(1, 2)$-shuffles in $S_3$: `(123)`, `(213)`, and `(312)`. -/
theorem shufflesFinset_one_two :
    Equiv.Perm.shufflesFinset 1 2 =
      {(1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1,
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1} := by
  ext w
  rw [Equiv.Perm.mem_shufflesFinset, Equiv.Perm.isShufflePerm_iff]
  fin_cases w <;> decide

/-- Explicit $6$-term expansion of $(1) \ast (1) \ast (1)$ in the Malvenuto-Reutenauer Hopf
algebra $k[S^\infty]$ (Figure 2.4). -/
theorem malvenutoReutenauer_of_one_cube_eq (R : Type u) [CommSemiring R] :
    (MalvenutoReutenauer.of (R := R) 1 1) ^ 3 =
      MalvenutoReutenauer.of 3 (1 : Equiv.Perm (Fin 3)) +
        MalvenutoReutenauer.of 3 (Equiv.swap (0 : Fin 3) 2) +
        MalvenutoReutenauer.of 3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) +
        MalvenutoReutenauer.of 3 (Equiv.swap (1 : Fin 3) 2) +
        MalvenutoReutenauer.of 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) +
        MalvenutoReutenauer.of 3 (Equiv.swap (0 : Fin 3) 1) := by
  have h1 : MalvenutoReutenauer.of (R := R) 1 1 =
      BinaryTree.LodayRonco.toMalvenutoReutenauer R (LodayRonco.of BinaryTree.corolla) :=
    BinaryTree.LodayRonco.toMalvenutoReutenauer_of_corolla.symm
  rw [h1, ← map_pow, BinaryTree.LodayRonco.toMalvenutoReutenauer_of_corolla_pow 3]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap (0 : Fin 3) 2, Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1,
        Equiv.swap (1 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2,
        Equiv.swap (0 : Fin 3) 1} := by
    ext σ; fin_cases σ <;> decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma treesOfNumNodesEq_three_eq :
    BinaryTree.treesOfNumNodesEq 3 =
      {BinaryTree.leftComb 3, BinaryTree.rightComb 3,
        .nil △ (BinaryTree.corolla △ .nil), BinaryTree.corolla △ BinaryTree.corolla,
        (.nil △ BinaryTree.corolla) △ .nil} := by
  ext t
  rw [BinaryTree.mem_treesOfNumNodesEq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    cases t with
    | nil => simp at ht
    | node u l r =>
      cases u
      cases l with
      | nil =>
        cases r with
        | nil => simp at ht
        | node ur lr rr =>
          cases ur
          cases lr with
          | nil =>
            cases rr with
            | nil => simp at ht
            | node urr lrr rrr =>
              cases urr
              simp only [BinaryTree.numNodes] at ht
              have hlrr : lrr = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
              have hrrr : rrr = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
              subst hlrr hrrr
              right; left; rfl
          | node url lrl rrl =>
            cases url
            simp only [BinaryTree.numNodes] at ht
            have hlrl : lrl = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
            have hrrl : rrl = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
            have hrr : rr = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
            subst hlrl hrrl hrr
            right; right; left; rfl
      | node ul ll rl =>
        cases ul
        cases ll with
        | nil =>
          cases rl with
          | nil =>
            cases r with
            | nil => simp at ht
            | node ur lr rr =>
              cases ur
              simp only [BinaryTree.numNodes] at ht
              have hlr : lr = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
              have hrr : rr = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
              subst hlr hrr
              right; right; right; left; rfl
          | node url lrl rrl =>
            cases url
            simp only [BinaryTree.numNodes] at ht
            have hlrl : lrl = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
            have hrrl : rrl = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
            have hr : r = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
            subst hlrl hrrl hr
            right; right; right; right; rfl
        | node ull lll rll =>
          cases ull
          simp only [BinaryTree.numNodes] at ht
          have hlll : lll = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
          have hrll : rll = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
          have hrl : rl = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
          have hr : r = .nil := BinaryTree.numNodes_eq_zero_iff.mp (by omega)
          subst hlll hrll hrl hr
          left; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [BinaryTree.corolla_def]

/-- Explicit $5$-tree expansion of $(1)^3$ in the Loday-Ronco Hopf algebra $k[Y^\infty]$
(Figure 2.4), where `corolla △ corolla` carries coefficient $1$ in
$k[Y^\infty]$ because its permutation fiber `{ (132), (231) }` in $k[S^\infty]$ accounts for both
permutations. -/
theorem lodayRonco_of_corolla_cube_eq (R : Type u) [CommSemiring R] :
    (LodayRonco.of (R := R) BinaryTree.corolla) ^ 3 =
      LodayRonco.of (BinaryTree.leftComb 3) +
        LodayRonco.of (BinaryTree.rightComb 3) +
        LodayRonco.of (.nil △ (BinaryTree.corolla △ .nil)) +
        LodayRonco.of (BinaryTree.corolla △ BinaryTree.corolla) +
        LodayRonco.of ((.nil △ BinaryTree.corolla) △ .nil) := by
  rw [LodayRonco.of_corolla_pow 3, treesOfNumNodesEq_three_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- Under `LodayRonco.toMalvenutoReutenauer R`, the five trees of $Y^3$ split into four singleton
fibers (`(123)`, `(321)`, `(312)`, `(213)`) and the $2$-element fiber
`{(132), (231)}` of `corolla △ corolla` (Figures 2.1, 2.2, and 2.4). -/
theorem toMalvenutoReutenauer_corolla_node_corolla_and_cube (R : Type u) [CommSemiring R] :
    Equiv.Perm.permToTree (Equiv.swap (1 : Fin 3) 2) = BinaryTree.corolla △ BinaryTree.corolla ∧
      BinaryTree.LodayRonco.toMalvenutoReutenauer R (LodayRonco.of (BinaryTree.corolla △
        BinaryTree.corolla)) =
        MalvenutoReutenauer.of 3 (Equiv.swap (1 : Fin 3) 2) +
          MalvenutoReutenauer.of 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∧
      BinaryTree.LodayRonco.toMalvenutoReutenauer R ((LodayRonco.of BinaryTree.corolla) ^ 3) =
        (MalvenutoReutenauer.of (R := R) 1 1) ^ 3 := by
  refine ⟨Equiv.Perm.permToTree_swap_one_two,
    BinaryTree.LodayRonco.toMalvenutoReutenauer_of_corolla_node_corolla, ?_⟩
  rw [map_pow, BinaryTree.LodayRonco.toMalvenutoReutenauer_of_corolla]

/-- Recursive Loday-Ronco product identity (Section 2, lines 243–245). -/
theorem lodayRonco_graft_mul_graft (R : Type u) [CommSemiring R]
    (t₁ t₂ t₁' t₂' : BinaryTree Unit) :
    LodayRonco.of (R := R) (t₁ △ t₂) * LodayRonco.of (t₁' △ t₂') =
      LodayRonco.graftLin (LodayRonco.of t₁) (LodayRonco.of t₂ * LodayRonco.of (t₁' △ t₂')) +
        LodayRonco.graftLin (LodayRonco.of (t₁ △ t₂) * LodayRonco.of t₁') (LodayRonco.of t₂') := by
  rw [LodayRonco.of_mul_of, LodayRonco.mulTree_node_node, add_comm]
  simp

/-- Unit laws for the empty tree $|$ (Section 2, lines 247–249). -/
theorem lodayRonco_mul_one_and_one_mul (R : Type u) [CommSemiring R] (t : BinaryTree Unit) :
    LodayRonco.of (R := R) t * LodayRonco.of .nil = LodayRonco.of t ∧
      LodayRonco.of (R := R) .nil * LodayRonco.of t = LodayRonco.of t :=
  ⟨LodayRonco.mul_of_nil _, LodayRonco.of_nil_mul _⟩

section LodayRoncoToQuantum
variable {R : Type u} [CommSemiring R]

variable (R) in
/-- Canonical `R`-linear embedding sending `BinaryTree.LodayRonco R` into the genus-$0$ sector of
`QuantumLodayRonco R` via `of t ↦ of (embedTree t)`. -/
noncomputable def lodayRoncoToQuantumLinear :
    BinaryTree.LodayRonco R →ₗ[R] QuantumLodayRonco R :=
  LodayRonco.liftLinear R fun t ↦ QuantumLodayRonco.of (embedTree t)

@[simp, grind =] theorem lodayRoncoToQuantumLinear_of (t : BinaryTree Unit) :
    lodayRoncoToQuantumLinear R (LodayRonco.of t) = QuantumLodayRonco.of (embedTree t) :=
  LodayRonco.liftLinear_of _ t

theorem coeff_embedTree_lodayRoncoToQuantumLinear (t : BinaryTree Unit)
    (x : BinaryTree.LodayRonco R) :
    QuantumLodayRonco.coeff (embedTree t) (lodayRoncoToQuantumLinear R x) =
      LodayRonco.coeff t x := by
  induction x using LodayRonco.induction_on with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | smul_of s r => simp [embedTree_inj]

theorem lodayRoncoToQuantumLinear_injective :
    Function.Injective (lodayRoncoToQuantumLinear R) := by
  intro x y hxy
  ext t
  rw [← coeff_embedTree_lodayRoncoToQuantumLinear t x,
    ← coeff_embedTree_lodayRoncoToQuantumLinear t y, hxy]

private lemma lodayRoncoToQuantumLinear_one :
    lodayRoncoToQuantumLinear R (1 : BinaryTree.LodayRonco R) = 1 := by
  rw [LodayRonco.one_def, lodayRoncoToQuantumLinear_of, embedTree_nil, QuantumLodayRonco.one_def]

private lemma lodayRoncoToQuantumLinear_graftLin (x y : BinaryTree.LodayRonco R) :
    lodayRoncoToQuantumLinear R (LodayRonco.graftLin x y) =
      plainGraftLin (lodayRoncoToQuantumLinear R x) (lodayRoncoToQuantumLinear R y) := by
  induction x using LodayRonco.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | smul_of l r₁ =>
    simp only [map_smul, LinearMap.smul_apply]; congr 1
    induction y using LodayRonco.induction_on with
    | zero => simp
    | add c d hc hd => simp [map_add, hc, hd]
    | smul_of r r₂ => simp

private lemma lodayRoncoToQuantumLinear_mul_tree (n : ℕ) (t₁ t₂ : BinaryTree Unit)
    (hn : t₁.numNodes + t₂.numNodes ≤ n) :
    lodayRoncoToQuantumLinear R (LodayRonco.of t₁ * LodayRonco.of t₂) =
      lodayRoncoToQuantumLinear R (LodayRonco.of t₁) *
        lodayRoncoToQuantumLinear R (LodayRonco.of t₂) := by
  induction n using Nat.strong_induction_on generalizing t₁ t₂ with
  | ind n ih =>
    cases t₁ using BinaryTree.unitRecOn with
    | base =>
      rw [LodayRonco.of_nil_mul, LodayRonco.of_nil_eq_one, lodayRoncoToQuantumLinear_one, one_mul]
    | ind l₁ r₁ =>
      cases t₂ using BinaryTree.unitRecOn with
      | base =>
        rw [LodayRonco.mul_of_nil, LodayRonco.of_nil_eq_one, lodayRoncoToQuantumLinear_one,
          mul_one]
      | ind l₂ r₂ =>
        have h1 : (l₁ △ r₁).numNodes + l₂.numNodes < n := by
          simp only [BinaryTree.numNodes] at hn ⊢; omega
        have h2 : r₁.numNodes + (l₂ △ r₂).numNodes < n := by
          simp only [BinaryTree.numNodes] at hn ⊢; omega
        have ih1 := ih _ h1 (l₁ △ r₁) l₂ le_rfl
        have ih2 := ih _ h2 r₁ (l₂ △ r₂) le_rfl
        rw [LodayRonco.of_mul_of, LodayRonco.mulTree_node_node, map_add,
          lodayRoncoToQuantumLinear_graftLin, lodayRoncoToQuantumLinear_graftLin,
          ← LodayRonco.of_mul_of, ← LodayRonco.of_mul_of, ih1, ih2]
        simp only [lodayRoncoToQuantumLinear_of, embedTree_node]
        rw [of_graftPlain_mul_of_graftPlain]

private lemma lodayRoncoToQuantumLinear_mul (x y : BinaryTree.LodayRonco R) :
    lodayRoncoToQuantumLinear R (x * y) =
      lodayRoncoToQuantumLinear R x * lodayRoncoToQuantumLinear R y := by
  induction x using LodayRonco.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | smul_of s₁ c₁ =>
    simp only [smul_mul_assoc, map_smul]; congr 1
    induction y using LodayRonco.induction_on with
    | zero => simp
    | add d e hd he => simp only [mul_add, map_add, hd, he]
    | smul_of s₂ c₂ =>
      simp only [mul_smul_comm, map_smul]
      exact congrArg (c₂ • ·) (lodayRoncoToQuantumLinear_mul_tree _ s₁ s₂ le_rfl)

private lemma lodayRoncoToQuantumLinear_comul_tree (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (lodayRoncoToQuantumLinear R (LodayRonco.of t)) =
      _root_.TensorProduct.map (lodayRoncoToQuantumLinear R) (lodayRoncoToQuantumLinear R)
        (Coalgebra.comul (R := R) (LodayRonco.of t)) := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    rw [LodayRonco.of_nil_eq_one, lodayRoncoToQuantumLinear_one, Bialgebra.comul_one,
      Bialgebra.comul_one]
    change (1 : QuantumLodayRonco R) ⊗ₜ[R] 1 = _root_.TensorProduct.map
      (lodayRoncoToQuantumLinear R) (lodayRoncoToQuantumLinear R) (1 ⊗ₜ[R] 1)
    rw [_root_.TensorProduct.map_tmul, lodayRoncoToQuantumLinear_one]
  | ind l r ihl ihr =>
    rw [lodayRoncoToQuantumLinear_of, embedTree_node, comul_of_graftPlain,
      LodayRonco.comul_of_node, map_add, _root_.TensorProduct.map_tmul,
      lodayRoncoToQuantumLinear_of, ← LodayRonco.of_nil_eq_one,
      LodayRonco.of_nil_eq_one, lodayRoncoToQuantumLinear_one,
      ← lodayRoncoToQuantumLinear_of l, ← lodayRoncoToQuantumLinear_of r, ihl, ihr]
    have hgt : ∀ U V : BinaryTree.LodayRonco R ⊗[R] BinaryTree.LodayRonco R,
        _root_.TensorProduct.map (lodayRoncoToQuantumLinear R) (lodayRoncoToQuantumLinear R)
          (LodayRonco.graftTensor U V) =
          graftTensor false
            (_root_.TensorProduct.map (lodayRoncoToQuantumLinear R)
              (lodayRoncoToQuantumLinear R) U)
            (_root_.TensorProduct.map (lodayRoncoToQuantumLinear R)
              (lodayRoncoToQuantumLinear R) V) := by
      intro U V
      induction U using _root_.TensorProduct.inductionOn with
      | add a b ha hb => simp [ha, hb]
      | tmul u₁ u₂ =>
        induction V using _root_.TensorProduct.inductionOn with
        | add c d hc hd => simp [hc, hd]
        | tmul v₁ v₂ =>
          simp [LodayRonco.graftTensor_tmul, graftTensor_tmul, lodayRoncoToQuantumLinear_mul,
            lodayRoncoToQuantumLinear_graftLin, plainGraftLin_def]
    rw [hgt, add_comm, embedTree_node]

variable (R) in
/-- Canonical injective `R`-bialgebra embedding from `BinaryTree.LodayRonco R` into
`QuantumLodayRonco R`, identifying $k[Y^\infty]$ with the genus-$0$ sub-Hopf algebra of
$k[Y^\infty]_h$. -/
noncomputable def lodayRoncoToQuantumHom :
    BinaryTree.LodayRonco R →ₐc[R] QuantumLodayRonco R where
  toLinearMap := lodayRoncoToQuantumLinear R
  counit_comp := LodayRonco.linearMap_ext fun t ↦ by
    simp only [LinearMap.comp_apply, lodayRoncoToQuantumLinear_of, QuantumLodayRonco.counit_of,
      LodayRonco.counit_of, embedTree_eq_nil_iff]
  map_comp_comul := LodayRonco.linearMap_ext fun t ↦
    (lodayRoncoToQuantumLinear_comul_tree t).symm
  map_one' := lodayRoncoToQuantumLinear_one
  map_mul' := lodayRoncoToQuantumLinear_mul

@[simp, grind =] theorem lodayRoncoToQuantumHom_of (t : BinaryTree Unit) :
    lodayRoncoToQuantumHom R (LodayRonco.of t) = QuantumLodayRonco.of (embedTree t) :=
  lodayRoncoToQuantumLinear_of t

theorem lodayRoncoToQuantumHom_injective :
    Function.Injective (lodayRoncoToQuantumHom R) :=
  lodayRoncoToQuantumLinear_injective

theorem lodayRoncoToQuantumHom_of_corolla :
    lodayRoncoToQuantumHom R (LodayRonco.of BinaryTree.corolla) =
      QuantumLodayRonco.of elementaryTree := by
  simp

theorem lodayRoncoToQuantumHom_of_corolla_pow (n : ℕ) :
    lodayRoncoToQuantumHom R ((LodayRonco.of BinaryTree.corolla) ^ n) =
      QuantumLodayRonco.of elementaryTree ^ n := by
  rw [map_pow, lodayRoncoToQuantumHom_of_corolla]

theorem lodayRoncoToQuantumHom_antipode {S : Type u} [CommRing S] (x : BinaryTree.LodayRonco S) :
    lodayRoncoToQuantumHom S (HopfAlgebra.antipode S x) =
      HopfAlgebra.antipode S (lodayRoncoToQuantumHom S x) :=
  BialgHomClass.map_antipode (lodayRoncoToQuantumHom S) x

end LodayRoncoToQuantum
end SectionTwo

/-! ### 2. Section 3.1: Leaf-labeled planar binary trees, Definition 1, Example 2, Proposition 1,
and Theorem 1 -/

section GenusZeroCorrelation

/-- Every planar binary tree with `n` internal vertices has `n + 1` leaves. -/
theorem numLeaves_eq_numNodes_succ {α : Type*} (t : BinaryTree α) :
    t.numLeaves = t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp only [BinaryTree.numLeaves, BinaryTree.numNodes]
    omega

/-- The finite set of leaf-labeled planar binary trees of order `n`, consisting of a planar binary
tree `t ∈ Y^n` (`t.numLeaves = n + 1`) paired with a permutation of its `n + 1` leaf labels
`{p_1, ..., p_{n+1}}`. -/
def leafLabeledTreesFinset (n : ℕ) : Finset (BinaryTree Unit × Equiv.Perm (Fin (n + 1))) :=
  BinaryTree.treesOfNumNodesEq n ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))

theorem leafLabeledTreesFinset_def (n : ℕ) :
    leafLabeledTreesFinset n =
      BinaryTree.treesOfNumNodesEq n ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))) := by
  rfl

@[simp, grind =] theorem mem_leafLabeledTreesFinset_iff {n : ℕ}
    {x : BinaryTree Unit × Equiv.Perm (Fin (n + 1))} :
    x ∈ leafLabeledTreesFinset n ↔ x.1.numNodes = n := by
  simp [leafLabeledTreesFinset_def]

theorem card_leafLabeledTreesFinset (n : ℕ) :
    (leafLabeledTreesFinset n).card = catalan n * (n + 1).factorial := by
  rw [leafLabeledTreesFinset_def, Finset.card_product,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

/-- Grafting two leaf-labeled trees of orders `p` and `q` along a `(p + 1, q + 1)`-shuffle of the
`n + 1` leaf labels (`p + q + 1 = n`, Proposition 1). -/
def graftLeafLabeled {p q n : ℕ} (hpq : p + q + 1 = n)
    (l : BinaryTree Unit × Equiv.Perm (Fin (p + 1)))
    (r : BinaryTree Unit × Equiv.Perm (Fin (q + 1)))
    (w : Equiv.Perm (Fin ((p + 1) + (q + 1)))) :
    BinaryTree Unit × Equiv.Perm (Fin (n + 1)) :=
  (l.1 △ r.1,
    (finCongr (by omega : (p + 1) + (q + 1) = n + 1)).permCongr (concatPerm l.2 r.2 * w⁻¹))

private lemma graftLeafLabeled_inj {p q n : ℕ} (hpq : p + q + 1 = n)
    {l₁ l₂ : BinaryTree Unit × Equiv.Perm (Fin (p + 1))}
    {r₁ r₂ : BinaryTree Unit × Equiv.Perm (Fin (q + 1))}
    {w₁ w₂ : Equiv.Perm (Fin ((p + 1) + (q + 1)))}
    (hw₁ : w₁ ∈ Equiv.Perm.shufflesFinset (p + 1) (q + 1))
    (hw₂ : w₂ ∈ Equiv.Perm.shufflesFinset (p + 1) (q + 1))
    (heq : graftLeafLabeled hpq l₁ r₁ w₁ = graftLeafLabeled hpq l₂ r₂ w₂) :
    l₁ = l₂ ∧ r₁ = r₂ ∧ w₁ = w₂ := by
  have ht : l₁.1 △ r₁.1 = l₂.1 △ r₂.1 := congrArg Prod.fst heq
  have hl_t : l₁.1 = l₂.1 := (BinaryTree.node.inj ht).2.1
  have hr_t : r₁.1 = r₂.1 := (BinaryTree.node.inj ht).2.2
  have hperm := (finCongr (by omega : (p + 1) + (q + 1) = n + 1)).permCongr.injective
    (congrArg Prod.snd heq)
  have hsp1 := eq_shuffleSplit_of_mul_inv hw₁ (rfl : concatPerm l₁.2 r₁.2 * w₁⁻¹ = _)
  have hsp2 := eq_shuffleSplit_of_mul_inv hw₂ hperm.symm
  exact ⟨Prod.ext hl_t (hsp1.1.trans hsp2.1.symm), Prod.ext hr_t (hsp1.2.1.trans hsp2.2.1.symm),
    hsp1.2.2.trans hsp2.2.2.symm⟩

section Representations
variable {R : Type u} [CommSemiring R]

variable (R) in
/-- Representation $\psi(W^0_{n+2}(p, p_1, \dots, p_{n+1}))$ in `LodayRonco R` as the sum over all
planar binary trees of order `n` and all $(n + 1)!$ permutations of their leaf labels
(Definition 1). -/
noncomputable def sumLeafLabeledTrees (n : ℕ) : BinaryTree.LodayRonco R :=
  ∑ x ∈ leafLabeledTreesFinset n, LodayRonco.of x.1

theorem sumLeafLabeledTrees_def (n : ℕ) :
    sumLeafLabeledTrees R n = ∑ x ∈ leafLabeledTreesFinset n, LodayRonco.of x.1 := by rfl

theorem sumLeafLabeledTrees_eq_factorial_smul_sum (n : ℕ) :
    sumLeafLabeledTrees R n =
      ((n + 1).factorial : R) •
        ∑ t ∈ BinaryTree.treesOfNumNodesEq n, LodayRonco.of (R := R) t := by
  rw [sumLeafLabeledTrees_def, leafLabeledTreesFinset_def, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Finset.smul_sum, Nat.cast_smul_eq_nsmul]

/-- Definition 1 at $n = 0$: the cylinder $W^0_2$ maps to the empty tree $| = 1$. -/
theorem sumLeafLabeledTrees_zero : sumLeafLabeledTrees R 0 = 1 := by
  simp [sumLeafLabeledTrees_eq_factorial_smul_sum, BinaryTree.treesOfNumNodesEq_zero]

/-- **Example 2**: the $3$-point function $W^0_3(p, p_1, p_2)$ maps to the sum
over both leaf-label permutations of $| \vee | = \tree$, equal to $2 \cdot \tree$. -/
theorem sumLeafLabeledTrees_one :
    sumLeafLabeledTrees R 1 = (2 : R) • LodayRonco.of BinaryTree.corolla := by
  have h1 : BinaryTree.treesOfNumNodesEq 1 = {BinaryTree.corolla} := by
    ext t
    rw [BinaryTree.mem_treesOfNumNodesEq, Finset.mem_singleton]
    cases t with
    | nil => simp [BinaryTree.corolla_def]
    | node u l r =>
      cases u
      cases l <;> cases r <;> simp [BinaryTree.corolla_def]
  rw [sumLeafLabeledTrees_eq_factorial_smul_sum, h1, Finset.sum_singleton]
  simp [Nat.factorial]

/-- Unlabeled **Proposition 1**: for order $n = m + 1 \ge 1$, the sum of
all trees of order `n` decomposes via root grafting across $p + q + 1 = n$. -/
theorem sum_treesOfNumNodesEq_succ_graftLin (m : ℕ) :
    ∑ t ∈ BinaryTree.treesOfNumNodesEq (m + 1), LodayRonco.of (R := R) t =
      ∑ ij ∈ Finset.antidiagonal m,
        LodayRonco.graftLin
          (∑ t₁ ∈ BinaryTree.treesOfNumNodesEq ij.1, LodayRonco.of (R := R) t₁)
          (∑ t₂ ∈ BinaryTree.treesOfNumNodesEq ij.2, LodayRonco.of (R := R) t₂) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [BinaryTree.pairwiseNode, Finset.sum_map, Finset.sum_product]
    simp only [map_sum, LinearMap.sum_apply, LodayRonco.graftLin_of]
    rw [Finset.sum_comm]
    rfl
  · intro ij₁ _ ij₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    simp only [BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product,
      BinaryTree.mem_treesOfNumNodesEq, Prod.exists] at ht₁ ht₂
    rcases ht₁ with ⟨l₁, r₁, ⟨hl₁, hr₁⟩, rfl⟩
    rcases ht₂ with ⟨l₂, r₂, ⟨hl₂, hr₂⟩, hEq⟩
    rcases BinaryTree.node.inj hEq with ⟨_, rfl, rfl⟩
    exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

/-- Leaf-labeled **Proposition 1**: for order $n = m + 1 \ge 1$, summing
over `leafLabeledTreesFinset (m + 1)` partitions bijectively over $p + q + 1 = n$ and
$(p+1, q+1)$-shuffles distributing the $n + 1$ leaf labels between left and right subtrees. -/
theorem sumLeafLabeledTrees_succ_graftLin (m : ℕ) :
    sumLeafLabeledTrees R (m + 1) =
      ∑ ij ∈ Finset.antidiagonal m,
        (Equiv.Perm.shufflesFinset (ij.1 + 1) (ij.2 + 1)).card •
          LodayRonco.graftLin (sumLeafLabeledTrees R ij.1) (sumLeafLabeledTrees R ij.2) := by
  rw [sumLeafLabeledTrees_def]
  have hsum :
      ∑ ij ∈ Finset.antidiagonal m,
          (Equiv.Perm.shufflesFinset (ij.1 + 1) (ij.2 + 1)).card •
            LodayRonco.graftLin (sumLeafLabeledTrees R ij.1) (sumLeafLabeledTrees R ij.2) =
        ∑ s ∈ (Finset.antidiagonal m).attach.sigma (fun ij ↦
            leafLabeledTreesFinset ij.1.1 ×ˢ leafLabeledTreesFinset ij.1.2 ×ˢ
              Equiv.Perm.shufflesFinset (ij.1.1 + 1) (ij.1.2 + 1)),
          LodayRonco.of (R := R) (s.2.1.1 △ s.2.2.1.1) := by
    symm
    rw [Finset.sum_sigma, Finset.sum_attach (Finset.antidiagonal m) fun ij ↦
      ∑ x ∈ leafLabeledTreesFinset ij.1 ×ˢ leafLabeledTreesFinset ij.2 ×ˢ
        Equiv.Perm.shufflesFinset (ij.1 + 1) (ij.2 + 1), LodayRonco.of (R := R) (x.1.1 △ x.2.1.1)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, Finset.sum_const]
    rw [sumLeafLabeledTrees_def, sumLeafLabeledTrees_def]
    simp only [map_sum, LinearMap.sum_apply, LodayRonco.graftLin_of, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  refine (Finset.sum_bij
    (fun s _ ↦ graftLeafLabeled (by have := Finset.mem_antidiagonal.mp s.1.2; omega)
      s.2.1 s.2.2.1 s.2.2.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro s hs
    have hs2 := (Finset.mem_sigma.mp hs).2
    rcases Finset.mem_product.mp hs2 with ⟨hl, hrw⟩
    rcases Finset.mem_product.mp hrw with ⟨hr, _⟩
    rw [mem_leafLabeledTreesFinset_iff] at hl hr ⊢
    simp [graftLeafLabeled, hl, hr, Finset.mem_antidiagonal.mp s.1.2]
  · intro s₁ hs₁ s₂ hs₂ hEq
    have h₁ := Finset.mem_antidiagonal.mp s₁.1.2
    have h₂ := Finset.mem_antidiagonal.mp s₂.1.2
    have ht : s₁.2.1.1 △ s₁.2.2.1.1 = s₂.2.1.1 △ s₂.2.2.1.1 := congrArg Prod.fst hEq
    have hl1 := (mem_leafLabeledTreesFinset_iff.mp
      (Finset.mem_product.mp (Finset.mem_sigma.mp hs₁).2).1)
    have hl2 := (mem_leafLabeledTreesFinset_iff.mp
      (Finset.mem_product.mp (Finset.mem_sigma.mp hs₂).2).1)
    have hp_eq : s₁.1.1.1 = s₂.1.1.1 := by
      rw [← hl1, ← hl2]; exact congrArg BinaryTree.numNodes (BinaryTree.node.inj ht).2.1
    have hq_eq : s₁.1.1.2 = s₂.1.1.2 := by omega
    rcases s₁ with ⟨⟨⟨p₁, q₁⟩, hpq₁⟩, l₁, r₁, w₁⟩
    rcases s₂ with ⟨⟨⟨p₂, q₂⟩, hpq₂⟩, l₂, r₂, w₂⟩
    dsimp only at hp_eq hq_eq
    subst hp_eq; subst hq_eq
    have hw₁ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs₁).2).2).2
    have hw₂ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs₂).2).2).2
    obtain ⟨rfl, rfl, rfl⟩ := graftLeafLabeled_inj _ hw₁ hw₂ hEq
    rfl
  · rintro ⟨t, π⟩ htπ
    rw [mem_leafLabeledTreesFinset_iff] at htπ
    cases t with
    | nil => simp at htπ
    | node u t₁ t₂ =>
      cases u
      have ht₁₂ : t₁.numNodes + t₂.numNodes = m := by
        simp only [BinaryTree.numNodes] at htπ; omega
      let ij : ↥(Finset.antidiagonal m) :=
        ⟨(t₁.numNodes, t₂.numNodes), Finset.mem_antidiagonal.mpr ht₁₂⟩
      let π' : Equiv.Perm (Fin ((t₁.numNodes + 1) + (t₂.numNodes + 1))) :=
        (finCongr (by omega : (t₁.numNodes + 1) + (t₂.numNodes + 1) = m + 1 + 1)).symm.permCongr π
      let π₁ := Equiv.Perm.shuffleSplitLeft (t₁.numNodes + 1) (t₂.numNodes + 1) π'
      let π₂ := Equiv.Perm.shuffleSplitRight (t₁.numNodes + 1) (t₂.numNodes + 1) π'
      let w := Equiv.Perm.shuffleSplitShuffle (t₁.numNodes + 1) (t₂.numNodes + 1) π'
      refine ⟨⟨ij, ((t₁, π₁), (t₂, π₂), w)⟩, ?_, ?_⟩
      · exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_product.mpr ⟨mem_leafLabeledTreesFinset_iff.mpr rfl,
            Finset.mem_product.mpr ⟨mem_leafLabeledTreesFinset_iff.mpr rfl,
              Equiv.Perm.mem_shufflesFinset.mpr
                (Equiv.Perm.isShufflePerm_shuffleSplitShuffle _ _ π')⟩⟩⟩
      · dsimp only [graftLeafLabeled]
        refine Prod.ext rfl ?_
        rw [Equiv.Perm.concatPerm_shuffleSplit_mul_inv (t₁.numNodes + 1) (t₂.numNodes + 1) π']
        ext z; simp [π']

/-- **Theorem 1**: the order-$n$ genus-$0$ correlation sum equals
`(LodayRonco.of BinaryTree.corolla) ^ n` (respectively `(n + 1)! • (of corolla) ^ n` after
summing over all permutations of the $n + 1$ leaf labels `{p_1, ..., p_{n+1}}`). -/
theorem sumLeafLabeledTrees_eq_factorial_mul_corolla_pow (n : ℕ) :
    (∑ t ∈ BinaryTree.treesOfNumNodesEq n, LodayRonco.of (R := R) t =
        (LodayRonco.of (R := R) BinaryTree.corolla) ^ n) ∧
      sumLeafLabeledTrees R n =
        ((n + 1).factorial : R) • (LodayRonco.of (R := R) BinaryTree.corolla) ^ n := by
  refine ⟨(LodayRonco.of_corolla_pow n).symm, ?_⟩
  rw [sumLeafLabeledTrees_eq_factorial_smul_sum, LodayRonco.of_corolla_pow]

variable (R) in
/-- Genus-$0$ tree representation $\psi_0(W^0_k) = \mathbf{(1)}^{k-2}$ in `LodayRonco R`
for $k \ge 2$. -/
noncomputable def psiCorrZero (k : ℕ) : BinaryTree.LodayRonco R :=
  (LodayRonco.of (R := R) BinaryTree.corolla) ^ (k - 2)

theorem psiCorrZero_def (k : ℕ) :
    psiCorrZero R k = (LodayRonco.of (R := R) BinaryTree.corolla) ^ (k - 2) := by rfl

@[simp] theorem psiCorrZero_two : psiCorrZero R 2 = 1 := by simp [psiCorrZero_def]
theorem psiCorrZero_three : psiCorrZero R 3 = LodayRonco.of BinaryTree.corolla := by
  simp [psiCorrZero_def]

theorem psiCorrZero_mul {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    psiCorrZero R k * psiCorrZero R l = psiCorrZero R (k + l - 2) := by
  simp only [psiCorrZero_def, ← pow_add]
  congr 1; omega

theorem lodayRoncoToQuantumHom_psiCorrZero (k : ℕ) :
    lodayRoncoToQuantumHom R (psiCorrZero R k) = QuantumLodayRonco.of elementaryTree ^ (k - 2) := by
  rw [psiCorrZero_def, lodayRoncoToQuantumHom_of_corolla_pow]

end Representations
end GenusZeroCorrelation

end Papers.arxiv_2109_09680
