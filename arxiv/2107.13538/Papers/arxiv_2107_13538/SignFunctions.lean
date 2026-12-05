module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2107_13538.HammingSpectrum

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# Sign Functions of (Anti-)Self-Dual Generalized Bent Functions

This module formalizes Section 5
(``) of arXiv:2107.13538v1,
proving from first principles both the eigenspace decomposition of $\mathcal{H}_n$ on
$\mathbb{C}^{2^n}$ and the linear-span dimension theorem (Theorem ``)
together with the component orthogonality relations (Theorem ``) and the
$n = 2$ classification:

1. **Eigenspace decomposition of $\mathcal{H}_n$**:
   - The subspaces `hadamardPlusEigenspace n` $= \ker(\mathcal{H}_n - I)$ and
     `hadamardMinusEigenspace n` $= \ker(\mathcal{H}_n + I)$ decompose
     $(\mathbb{F}_2^n \to \mathbb{C})$ into a direct sum (`isCompl_hadamardEigenspaces`), are
     mutually orthogonal under the Hermitian inner product (`hadamardEigenspaces_orthogonal`),
     and for every $n \ge 1$ each has $\mathbb{C}$-dimension $2^{n - 1}$
     (`finrank_hadamardPlusEigenspace`, `finrank_hadamardMinusEigenspace`).
2. **Dimension of the linear span of sign functions (Theorem ``)**:
   - For $n = 2$ and even $q \ge 2$, every self-dual gbent function in $\mathrm{SB}_q^+(2)$ is a
     constant shift of $\frac{q}{2} x_0 x_1$, so $|\mathrm{SB}_q^+(2)| = q$
     (`card_selfDualGbentSet_two`).
   - For every even $n = 2m \ge 4$ ($m \ge 2$) and even $q \ge 2$, the $\mathbb{C}$-linear span
     of sign functions of self-dual (respectively, anti-self-dual) gbent functions in $n$ variables
     equals the full $+1$ (respectively, $-1$) eigenspace of $\mathcal{H}_n$ and therefore has
     dimension $2^{n - 1}$ (`span_signFun_selfDual_eq_eigenspace`,
     `finrank_span_signFun_selfDual`, `finrank_span_signFun_antiSelfDual`).
3. **Four-component Hermitian orthogonality (Theorem ``)**:
   For $f \in \mathrm{SB}_q^+(2 + m)$ (corresponding to $n = m + 2 \ge 2$, in particular all
   $n \ge 4$), decomposing $\omega^f = (F^{00}, F^{01}, F^{10}, F^{11})$ into its four blocks on
   $\mathbb{F}_2^m$ satisfies
   $$\langle F^{00}, F^{01} \rangle + \langle F^{10}, F^{11} \rangle = 0, \qquad
     \langle F^{00}, F^{10} \rangle + \langle F^{01}, F^{11} \rangle = 0.$$

## Main declarations

- `Papers.arxiv_2107_13538.hadamardPlusEigenspace`,
  `Papers.arxiv_2107_13538.hadamardMinusEigenspace`: $\ker(\mathcal{H}_n - I)$ and
  $\ker(\mathcal{H}_n + I)$ as $\mathbb{C}$-submodules.
- `Papers.arxiv_2107_13538.isCompl_hadamardEigenspaces`,
  `Papers.arxiv_2107_13538.finrank_hadamardPlusEigenspace`,
  `Papers.arxiv_2107_13538.finrank_hadamardMinusEigenspace`: direct-sum decomposition and
  dimension $2^{n - 1}$.
- `Papers.arxiv_2107_13538.card_selfDualGbentSet_two`: $|\mathrm{SB}_q^+(2)| = q$ for even $q \ge
  2$.
- `Papers.arxiv_2107_13538.span_signFun_selfDual_eq_eigenspace`,
  `Papers.arxiv_2107_13538.finrank_span_signFun_selfDual`,
  `Papers.arxiv_2107_13538.finrank_span_signFun_antiSelfDual`: Theorem
  `` (repaired with `Even n`).
- `Papers.arxiv_2107_13538.counterexample_basis_generalized_selfDual_q2_n5`,
  `Papers.arxiv_2107_13538.counterexample_basis_generalized_antiSelfDual_q2_n5`: odd-$n$
  counterexamples at $n = 5, q = 2$ showing necessity of `Even n`.
- `Papers.arxiv_2107_13538.hermitianInner`,
  `Papers.arxiv_2107_13538.signComponents_orthogonality`: Theorem ``.

## Source correspondence

Section 5 (``, lines 516–698)
of Aleksandr Kutsenko, *On constructions and properties of self-dual generalized bent functions*
(`arXiv:2107.13538v1`).

## Formalization Notes

See `README.md#formalization-notes` for Theorem `` (lines 550–556):
the source statement writes $n \ge 4$ without $n$ even, whereas for odd $n = 5$ and $q = 2$,
$\mathrm{SB}_2^+(5) = \mathrm{SB}_2^-(5) = \emptyset$ and the span dimension is $0 \ne 2^{5 - 1}$
(`counterexample_basis_generalized_selfDual_q2_n5`,
`counterexample_basis_generalized_antiSelfDual_q2_n5`).
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators Matrix ComplexConjugate

/-! ### Hermitian Inner Product and Eigenspaces of $\mathcal{H}_n$ -/

/-- Standard Hermitian inner product $\langle F, G \rangle = \sum_{x \in \mathbb{F}_2^n}
F(x) \overline{G(x)}$ on $(\mathbb{F}_2^n \to \mathbb{C})$. -/
def hermitianInner {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) : ℂ :=
  ∑ x : Fin n → ZMod 2, F x * conj (G x)

/-- Definitional unfolding of `hermitianInner`. -/
lemma hermitianInner_def {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) :
    hermitianInner F G = ∑ x : Fin n → ZMod 2, F x * conj (G x) :=
  rfl

/-- Conjugate symmetry: $\overline{\langle F, G \rangle} = \langle G, F \rangle$. -/
lemma conj_hermitianInner {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) :
    conj (hermitianInner F G) = hermitianInner G F := by
  simp only [hermitianInner_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm]

/-- Additivity of `hermitianInner` in the first argument. -/
lemma hermitianInner_add_left {n : ℕ} (F₁ F₂ G : (Fin n → ZMod 2) → ℂ) :
    hermitianInner (F₁ + F₂) G = hermitianInner F₁ G + hermitianInner F₂ G := by
  simp only [hermitianInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `hermitianInner` in the second argument. -/
lemma hermitianInner_add_right {n : ℕ} (F G₁ G₂ : (Fin n → ZMod 2) → ℂ) :
    hermitianInner F (G₁ + G₂) = hermitianInner F G₁ + hermitianInner F G₂ := by
  simp only [hermitianInner_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- Negation in the first argument of `hermitianInner`. -/
lemma hermitianInner_neg_left {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) :
    hermitianInner (-F) G = -hermitianInner F G := by
  simp only [hermitianInner_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Negation in the second argument of `hermitianInner`. -/
lemma hermitianInner_neg_right {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) :
    hermitianInner F (-G) = -hermitianInner F G := by
  simp only [hermitianInner_def, Pi.neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib]

/-- The $+1$-eigenspace $\ker(\mathcal{H}_n - I)$ of the normalized Walsh–Hadamard operator. -/
noncomputable def hadamardPlusEigenspace (n : ℕ) : Submodule ℂ ((Fin n → ZMod 2) → ℂ) :=
  LinearMap.ker (normHadamardLinear n - LinearMap.id)

/-- Membership in `hadamardPlusEigenspace n` iff $\mathcal{H}_n F = F$. -/
@[simp, grind =]
lemma mem_hadamardPlusEigenspace_iff {n : ℕ} {F : (Fin n → ZMod 2) → ℂ} :
    F ∈ hadamardPlusEigenspace n ↔ normHadamard F = F := by
  rw [hadamardPlusEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, normHadamardLinear_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- The $-1$-eigenspace $\ker(\mathcal{H}_n + I)$ of the normalized Walsh–Hadamard operator. -/
noncomputable def hadamardMinusEigenspace (n : ℕ) : Submodule ℂ ((Fin n → ZMod 2) → ℂ) :=
  LinearMap.ker (normHadamardLinear n + LinearMap.id)

/-- Membership in `hadamardMinusEigenspace n` iff $\mathcal{H}_n F = -F$. -/
@[simp, grind =]
lemma mem_hadamardMinusEigenspace_iff {n : ℕ} {F : (Fin n → ZMod 2) → ℂ} :
    F ∈ hadamardMinusEigenspace n ↔ normHadamard F = -F := by
  rw [hadamardMinusEigenspace, LinearMap.mem_ker, LinearMap.add_apply, normHadamardLinear_apply,
    LinearMap.id_apply, add_eq_zero_iff_eq_neg]

/-- Mutual orthogonality of the $+1$ and $-1$ eigenspaces of $\mathcal{H}_n$. -/
theorem hadamardEigenspaces_orthogonal {n : ℕ} {F G : (Fin n → ZMod 2) → ℂ}
    (hF : F ∈ hadamardPlusEigenspace n) (hG : G ∈ hadamardMinusEigenspace n) :
    hermitianInner F G = 0 := by
  rw [mem_hadamardPlusEigenspace_iff] at hF
  rw [mem_hadamardMinusEigenspace_iff] at hG
  have h1 := normHadamard_selfAdjoint F G
  rw [hF, hG] at h1
  change hermitianInner F G = hermitianInner F (-G) at h1
  rw [hermitianInner_neg_right] at h1
  have h2 : (2 : ℂ) * hermitianInner F G = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Direct-sum complementarity $\mathbb{C}^{2^n} = \ker(\mathcal{H}_n - I) \oplus
\ker(\mathcal{H}_n + I)$. -/
theorem isCompl_hadamardEigenspaces (n : ℕ) :
    IsCompl (hadamardPlusEigenspace n) (hadamardMinusEigenspace n) := by
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro F hplus hminus
    rw [mem_hadamardPlusEigenspace_iff] at hplus
    rw [mem_hadamardMinusEigenspace_iff] at hminus
    have heq : F = -F := hplus.symm.trans hminus
    funext x
    have hx := congrFun heq x
    simp only [Pi.neg_apply] at hx
    have : (2 : ℂ) * F x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  · rw [codisjoint_iff_le_sup]
    intro F _
    let Fp : (Fin n → ZMod 2) → ℂ := (1 / 2 : ℂ) • (F + normHadamard F)
    let Fm : (Fin n → ZMod 2) → ℂ := (1 / 2 : ℂ) • (F - normHadamard F)
    have hFp : Fp ∈ hadamardPlusEigenspace n := by
      rw [mem_hadamardPlusEigenspace_iff]
      dsimp only [Fp]
      rw [normHadamard_smul, normHadamard_add, normHadamard_involutive, add_comm]
    have hFm : Fm ∈ hadamardMinusEigenspace n := by
      rw [mem_hadamardMinusEigenspace_iff]
      dsimp only [Fm]
      have hsub : F - normHadamard F = F + (-1 : ℂ) • normHadamard F := by
        funext x; simp [sub_eq_add_neg]
      rw [hsub, normHadamard_smul, normHadamard_add, normHadamard_smul, normHadamard_involutive]
      funext x; simp; ring
    have hsum : Fp + Fm = F := by
      funext x; dsimp only [Fp, Fm]; simp; ring
    rw [← hsum]
    exact Submodule.add_mem_sup hFp hFm

/-- For $n \ge 1$, the $+1$ and $-1$ eigenspaces of $\mathcal{H}_n$ are $\mathbb{C}$-linearly
isomorphic via `signShiftModLinear (Pi.single 0 1)`. -/
noncomputable def hadamardPlusEquivMinus {n : ℕ} (hn : 1 ≤ n) :
    hadamardPlusEigenspace n ≃ₗ[ℂ] hadamardMinusEigenspace n := by
  let c : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have hcc : walshChar c c = -1 := by
    rw [walshChar_def, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [c, ZMod.val_one]
    · intro j _ hj; simp [c, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfwd : ∀ F ∈ hadamardPlusEigenspace n,
      signShiftModLinear c F ∈ hadamardMinusEigenspace n := by
    intro F hF
    rw [mem_hadamardPlusEigenspace_iff] at hF
    rw [mem_hadamardMinusEigenspace_iff, normHadamard_signShiftModLinear, hF, hcc]
    funext x
    rw [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_one_mul]
  have hbwd : ∀ G ∈ hadamardMinusEigenspace n,
      -(signShiftModLinear c G) ∈ hadamardPlusEigenspace n := by
    intro G hG
    rw [mem_hadamardMinusEigenspace_iff] at hG
    rw [mem_hadamardPlusEigenspace_iff]
    have hneg : -(signShiftModLinear c G) = (-1 : ℂ) • signShiftModLinear c G := by
      funext x; rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    rw [hneg, normHadamard_smul, normHadamard_signShiftModLinear, hG, hcc, map_neg]
    funext x
    rw [Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  exact
    { toFun := fun F ↦ ⟨signShiftModLinear c F.1, hfwd F.1 F.2⟩
      map_add' := fun F₁ F₂ ↦ Subtype.ext (map_add (signShiftModLinear c) F₁.1 F₂.1)
      map_smul' := fun a F ↦ Subtype.ext (map_smul (signShiftModLinear c) a F.1)
      invFun := fun G ↦ ⟨-(signShiftModLinear c G.1), hbwd G.1 G.2⟩
      left_inv := fun F ↦ Subtype.ext (by
        funext x
        change -(signShiftModLinear c (signShiftModLinear c F.1) x) = F.1 x
        rw [signShiftModLinear_comp_self, hcc, Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_neg])
      right_inv := fun G ↦ Subtype.ext (by
        funext x
        change signShiftModLinear c (-(signShiftModLinear c G.1)) x = G.1 x
        rw [map_neg, signShiftModLinear_comp_self, hcc, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          neg_one_mul, neg_neg]) }

/-- For $n \ge 1$, $\dim_{\mathbb{C}} \ker(\mathcal{H}_n - I) = 2^{n - 1}$. -/
theorem finrank_hadamardPlusEigenspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (hadamardPlusEigenspace n) = 2 ^ (n - 1) := by
  have htot := Submodule.finrank_sup_add_finrank_inf_eq
    (hadamardPlusEigenspace n) (hadamardMinusEigenspace n)
  have hsup : hadamardPlusEigenspace n ⊔ hadamardMinusEigenspace n = ⊤ :=
    (isCompl_hadamardEigenspaces n).sup_eq_top
  have hinf : hadamardPlusEigenspace n ⊓ hadamardMinusEigenspace n = ⊥ :=
    (isCompl_hadamardEigenspaces n).inf_eq_bot
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at htot
  have hcard : Module.finrank ℂ ((Fin n → ZMod 2) → ℂ) = 2 ^ n := by
    rw [Module.finrank_pi, Fintype.card_pi]
    simp
  have heq : Module.finrank ℂ (hadamardPlusEigenspace n) =
      Module.finrank ℂ (hadamardMinusEigenspace n) :=
    LinearEquiv.finrank_eq (hadamardPlusEquivMinus hn)
  rw [hcard, ← heq] at htot
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- For $n \ge 1$, $\dim_{\mathbb{C}} \ker(\mathcal{H}_n + I) = 2^{n - 1}$. -/
theorem finrank_hadamardMinusEigenspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (hadamardMinusEigenspace n) = 2 ^ (n - 1) := by
  rw [← LinearEquiv.finrank_eq (hadamardPlusEquivMinus hn), finrank_hadamardPlusEigenspace hn]

/-! ### Four-Component Orthogonality (Theorem ``) -/

/-- Reconstructing any vector $V : \mathbb{F}_2^{2 + m} \to \mathbb{C}$ as `concatFourVec` of its
four slice functions along `splitTwoEquiv m`. -/
private lemma eq_concatFourVec_slices {m : ℕ} (V : (Fin (2 + m) → ZMod 2) → ℂ) :
    V = concatFourVec
      (fun x ↦ V (splitTwoEquiv m ((0, 0), x)))
      (fun x ↦ V (splitTwoEquiv m ((0, 1), x)))
      (fun x ↦ V (splitTwoEquiv m ((1, 0), x)))
      (fun x ↦ V (splitTwoEquiv m ((1, 1), x))) := by
  funext w
  set u := w ⟨0, by omega⟩
  set v := w ⟨1, by omega⟩
  set x : Fin m → ZMod 2 := fun j ↦ w (Fin.natAdd 2 j)
  have hw : w = splitTwoEquiv m ((u, v), x) := ((splitTwoEquiv m).right_inv w).symm
  rw [hw, concatFourVec_split]
  rcases zmod2_eq_zero_or_one u with hu | hu <;>
    rcases zmod2_eq_zero_or_one v with hv | hv <;>
    simp [hu, hv, show (1 : ZMod 2) ≠ 0 by decide]

/-- Block decomposition of any vector $V \in \ker(\mathcal{H}_{2 + m} - I)$ into
$A, F \in \ker(\mathcal{H}_m - I)$ and $B, G \in \ker(\mathcal{H}_m + I)$ such that
$(V_{00}, V_{01}, V_{10}, V_{11}) = (F + G + A,\; F - G - B,\; F - G + B,\; -F - G + A)$. -/
private lemma mem_hadamardPlus_add_two_decomp {m : ℕ}
    {V00 V01 V10 V11 : (Fin m → ZMod 2) → ℂ}
    (hV : concatFourVec V00 V01 V10 V11 ∈ hadamardPlusEigenspace (2 + m)) :
    let A : (Fin m → ZMod 2) → ℂ := (1 / 2 : ℂ) • (V00 + V11)
    let B : (Fin m → ZMod 2) → ℂ := (1 / 2 : ℂ) • (V10 - V01)
    let F : (Fin m → ZMod 2) → ℂ := (1 / 4 : ℂ) • (V00 + V01 + V10 - V11)
    let G : (Fin m → ZMod 2) → ℂ := (1 / 4 : ℂ) • (V00 - V01 - V10 - V11)
    A ∈ hadamardPlusEigenspace m ∧
    B ∈ hadamardMinusEigenspace m ∧
    F ∈ hadamardPlusEigenspace m ∧
    G ∈ hadamardMinusEigenspace m ∧
    V00 = F + G + A ∧
    V01 = F - G - B ∧
    V10 = F - G + B ∧
    V11 = -F - G + A := by
  intro A B F G
  rw [mem_hadamardPlusEigenspace_iff, normHadamard_concatFourVec] at hV
  have hblk (a b : ZMod 2) (y : Fin m → ZMod 2) :=
    congrFun hV (splitTwoEquiv m ((a, b), y))
  have h00 : ∀ y, (1 / 2 : ℂ) * (normHadamard V00 y + normHadamard V01 y +
      normHadamard V10 y + normHadamard V11 y) = V00 y := fun y ↦ by
    simpa only [concatFourVec_split, ↓reduceIte] using hblk 0 0 y
  have h01 : ∀ y, (1 / 2 : ℂ) * (normHadamard V00 y - normHadamard V01 y +
      normHadamard V10 y - normHadamard V11 y) = V01 y := fun y ↦ by
    have h10ne : (1 : ZMod 2) ≠ 0 := by decide
    simpa only [concatFourVec_split, h10ne, ↓reduceIte] using hblk 0 1 y
  have h10 : ∀ y, (1 / 2 : ℂ) * (normHadamard V00 y + normHadamard V01 y -
      normHadamard V10 y - normHadamard V11 y) = V10 y := fun y ↦ by
    have h10ne : (1 : ZMod 2) ≠ 0 := by decide
    simpa only [concatFourVec_split, h10ne, ↓reduceIte] using hblk 1 0 y
  have h11 : ∀ y, (1 / 2 : ℂ) * (normHadamard V00 y - normHadamard V01 y -
      normHadamard V10 y + normHadamard V11 y) = V11 y := fun y ↦ by
    have h10ne : (1 : ZMod 2) ≠ 0 := by decide
    simpa only [concatFourVec_split, h10ne, ↓reduceIte] using hblk 1 1 y
  have hlin_sub : ∀ U W : (Fin m → ZMod 2) → ℂ,
      normHadamard (U - W) = normHadamard U - normHadamard W := fun U W ↦ by
    have : U - W = U + (-1 : ℂ) • W := by funext x; simp [sub_eq_add_neg]
    rw [this, normHadamard_add, normHadamard_smul]
    funext x; simp [sub_eq_add_neg]
  have hA : A ∈ hadamardPlusEigenspace m := by
    rw [mem_hadamardPlusEigenspace_iff]
    dsimp only [A]
    rw [normHadamard_smul, normHadamard_add]
    funext y
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h00 y + (1 / 2 : ℂ) * h11 y
  have hB : B ∈ hadamardMinusEigenspace m := by
    rw [mem_hadamardMinusEigenspace_iff]
    dsimp only [B]
    rw [normHadamard_smul, hlin_sub]
    funext y
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h01 y - (1 / 2 : ℂ) * h10 y
  have hF : F ∈ hadamardPlusEigenspace m := by
    rw [mem_hadamardPlusEigenspace_iff]
    dsimp only [F]
    rw [normHadamard_smul, hlin_sub, normHadamard_add, normHadamard_add]
    funext y
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (1 / 4 : ℂ) * h00 y + (1 / 4 : ℂ) * h01 y +
      (1 / 4 : ℂ) * h10 y - (1 / 4 : ℂ) * h11 y
  have hG : G ∈ hadamardMinusEigenspace m := by
    rw [mem_hadamardMinusEigenspace_iff]
    dsimp only [G]
    rw [normHadamard_smul, hlin_sub, hlin_sub, hlin_sub]
    funext y
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination -(1 / 4 : ℂ) * h00 y + (1 / 4 : ℂ) * h01 y +
      (1 / 4 : ℂ) * h10 y + (1 / 4 : ℂ) * h11 y
  refine ⟨hA, hB, hF, hG, ?_, ?_, ?_, ?_⟩ <;>
    (funext y; dsimp only [A, B, F, G]; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]; ring)

/-- **Theorem ``**: Let $f \in \mathrm{SB}_q^+(2 + m)$ (corresponding
to $n = m + 2$ variables, in particular all $n \ge 4$). Decomposing the sign function
$\omega^f$ into its four component vectors $F^{00}, F^{01}, F^{10}, F^{11}$ on $\mathbb{F}_2^m$,
it holds that
$$\langle F^{00}, F^{01} \rangle + \langle F^{10}, F^{11} \rangle = 0 \qquad \text{and} \qquad
  \langle F^{00}, F^{10} \rangle + \langle F^{01}, F^{11} \rangle = 0.$$ -/
theorem signComponents_orthogonality {m q : ℕ} {f : GenBoolFun (2 + m) q}
    (hf : IsSelfDualGbent f) :
    let F00 : (Fin m → ZMod 2) → ℂ := fun x ↦ signFun f (splitTwoEquiv m ((0, 0), x))
    let F01 : (Fin m → ZMod 2) → ℂ := fun x ↦ signFun f (splitTwoEquiv m ((0, 1), x))
    let F10 : (Fin m → ZMod 2) → ℂ := fun x ↦ signFun f (splitTwoEquiv m ((1, 0), x))
    let F11 : (Fin m → ZMod 2) → ℂ := fun x ↦ signFun f (splitTwoEquiv m ((1, 1), x))
    hermitianInner F00 F01 + hermitianInner F10 F11 = 0 ∧
    hermitianInner F00 F10 + hermitianInner F01 F11 = 0 := by
  intro F00 F01 F10 F11
  have hconcat : signFun f = concatFourVec F00 F01 F10 F11 := eq_concatFourVec_slices (signFun f)
  have hV : concatFourVec F00 F01 F10 F11 ∈ hadamardPlusEigenspace (2 + m) := by
    rw [← hconcat, mem_hadamardPlusEigenspace_iff]
    exact isSelfDualGbent_iff_normHadamard.mp hf
  rcases mem_hadamardPlus_add_two_decomp hV with
    ⟨hA, hB, hF, hG, hF00_eq, hF01_eq, hF10_eq, hF11_eq⟩
  set A : (Fin m → ZMod 2) → ℂ := (1 / 2 : ℂ) • (F00 + F11)
  set B : (Fin m → ZMod 2) → ℂ := (1 / 2 : ℂ) • (F10 - F01)
  set Fv : (Fin m → ZMod 2) → ℂ := (1 / 4 : ℂ) • (F00 + F01 + F10 - F11)
  set Gv : (Fin m → ZMod 2) → ℂ := (1 / 4 : ℂ) • (F00 - F01 - F10 - F11)
  have hFB : hermitianInner Fv B = 0 := hadamardEigenspaces_orthogonal hF hB
  have hBF : hermitianInner B Fv = 0 := by rw [← conj_hermitianInner, hFB, map_zero]
  have hAG : hermitianInner A Gv = 0 := hadamardEigenspaces_orthogonal hA hG
  have hGA : hermitianInner Gv A = 0 := by rw [← conj_hermitianInner, hAG, map_zero]
  have hFG : hermitianInner Fv Gv = 0 := hadamardEigenspaces_orthogonal hF hG
  have hGF : hermitianInner Gv Fv = 0 := by rw [← conj_hermitianInner, hFG, map_zero]
  have hAB : hermitianInner A B = 0 := hadamardEigenspaces_orthogonal hA hB
  have hBA : hermitianInner B A = 0 := by rw [← conj_hermitianInner, hAB, map_zero]
  have hconjhalf : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  have hAFG : hermitianInner A (Fv + Gv) + hermitianInner (Fv + Gv) A = 0 := by
    rw [hermitianInner_def, hermitianInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hsum_x : Fv x + Gv x = (1 / 2 : ℂ) * (F00 x - F11 x) := by
      dsimp only [Fv, Gv]; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hA_x : A x = (1 / 2 : ℂ) * (F00 x + F11 x) := by
      dsimp only [A]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hn00 : F00 x * conj (F00 x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_signFun]; norm_num
    have hn11 : F11 x * conj (F11 x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_signFun]; norm_num
    change A x * conj (Fv x + Gv x) + (Fv x + Gv x) * conj (A x) = 0
    rw [hsum_x, hA_x, map_mul, map_sub, map_mul, map_add, hconjhalf]
    calc
      1 / 2 * (F00 x + F11 x) * (1 / 2 * (conj (F00 x) - conj (F11 x))) +
          1 / 2 * (F00 x - F11 x) * (1 / 2 * (conj (F00 x) + conj (F11 x)))
        = (1 / 2 : ℂ) * (F00 x * conj (F00 x) - F11 x * conj (F11 x)) := by ring
      _ = 0 := by rw [hn00, hn11, sub_self, mul_zero]
  have hBFG : hermitianInner B (Fv - Gv) + hermitianInner (Fv - Gv) B = 0 := by
    rw [hermitianInner_def, hermitianInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hsub_x : Fv x - Gv x = (1 / 2 : ℂ) * (F01 x + F10 x) := by
      dsimp only [Fv, Gv]; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hB_x : B x = (1 / 2 : ℂ) * (F10 x - F01 x) := by
      dsimp only [B]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hn01 : F01 x * conj (F01 x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_signFun]; norm_num
    have hn10 : F10 x * conj (F10 x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_signFun]; norm_num
    change B x * conj (Fv x - Gv x) + (Fv x - Gv x) * conj (B x) = 0
    rw [hsub_x, hB_x, map_mul, map_add, map_mul, map_sub, hconjhalf]
    calc
      1 / 2 * (F10 x - F01 x) * (1 / 2 * (conj (F01 x) + conj (F10 x))) +
          1 / 2 * (F01 x + F10 x) * (1 / 2 * (conj (F10 x) - conj (F01 x)))
        = (1 / 2 : ℂ) * (F10 x * conj (F10 x) - F01 x * conj (F01 x)) := by ring
      _ = 0 := by rw [hn10, hn01, sub_self, mul_zero]
  have hAF_zero : hermitianInner A Fv + hermitianInner Fv A = 0 := by
    rw [hermitianInner_add_right, hermitianInner_add_left, hAG, hGA, add_zero, add_zero] at hAFG
    exact hAFG
  have hBG_zero : hermitianInner B Gv + hermitianInner Gv B = 0 := by
    have hsub1 : Fv - Gv = Fv + (-Gv) := sub_eq_add_neg Fv Gv
    rw [hsub1, hermitianInner_add_right, hermitianInner_neg_right, hermitianInner_add_left,
      hermitianInner_neg_left, hFB, hBF, zero_add, zero_add] at hBFG
    linear_combination -hBFG
  have hlin_sub_l : ∀ U₁ U₂ W : (Fin m → ZMod 2) → ℂ,
      hermitianInner (U₁ - U₂) W = hermitianInner U₁ W - hermitianInner U₂ W := fun U₁ U₂ W ↦ by
    rw [sub_eq_add_neg, hermitianInner_add_left, hermitianInner_neg_left, sub_eq_add_neg]
  have hlin_sub_r : ∀ U W₁ W₂ : (Fin m → ZMod 2) → ℂ,
      hermitianInner U (W₁ - W₂) = hermitianInner U W₁ - hermitianInner U W₂ := fun U W₁ W₂ ↦ by
    rw [sub_eq_add_neg, hermitianInner_add_right, hermitianInner_neg_right, sub_eq_add_neg]
  constructor
  · rw [hF00_eq, hF01_eq, hF10_eq, hF11_eq]
    simp only [hermitianInner_add_left, hermitianInner_add_right, hlin_sub_l, hlin_sub_r,
      hermitianInner_neg_right, hFB, hBF, hAG, hGA, hFG, hGF, hAB, hBA]
    linear_combination hAF_zero - hBG_zero
  · rw [hF00_eq, hF01_eq, hF10_eq, hF11_eq]
    simp only [hermitianInner_add_left, hermitianInner_add_right, hlin_sub_l, hlin_sub_r,
      hermitianInner_neg_right, hFB, hBF, hAG, hGA, hFG, hGF, hAB, hBA]
    linear_combination hAF_zero + hBG_zero

/-! ### Exact Classification for $n = 2$: $|\mathrm{SB}_q^+(2)| = q$ -/

/-- For $n = 2$ and even $q \ge 2$, every self-dual gbent function $f \in \mathrm{SB}_q^+(2)$ has
the form $f(x_0, x_1) = \frac{q}{2} x_0 x_1 + f(0, 0)$. -/
theorem eq_andTwo_shift_of_isSelfDualGbent_two {q : ℕ} [NeZero q] (heven : Even q)
    {f : GenBoolFun 2 q} (hf : IsSelfDualGbent f) (x : Fin 2 → ZMod 2) :
    f x = ((q / 2 : ℕ) : ZMod q) * ((x 0 * x 1).val : ZMod q) + f 0 := by
  have hnorm := isSelfDualGbent_iff_normHadamard.mp hf
  have hscale : (((2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 / 2 := by
    have hr : (2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = 1 / 2 := by
      rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      norm_num
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    simpa using hc
  let v00 : Fin 2 → ZMod 2 := ![0, 0]
  let v01 : Fin 2 → ZMod 2 := ![0, 1]
  let v10 : Fin 2 → ZMod 2 := ![1, 0]
  let v11 : Fin 2 → ZMod 2 := ![1, 1]
  have hsum4 : ∀ G : (Fin 2 → ZMod 2) → ℂ,
      (∑ z : Fin 2 → ZMod 2, G z) = G v00 + G v01 + G v10 + G v11 := by
    intro G
    rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ g : ZMod 2 → ℂ, (∑ a : ZMod 2, g a) = g 0 + g 1 := Fin.sum_univ_two
    simp_rw [hs2]
    change (G ![0, 0] + G ![0, 1]) + (G ![1, 0] + G ![1, 1]) = _
    ring
  have heq_y : ∀ y : Fin 2 → ZMod 2,
      (1 / 2 : ℂ) * (signFun f v00 * walshChar v00 y + signFun f v01 * walshChar v01 y +
        signFun f v10 * walshChar v10 y + signFun f v11 * walshChar v11 y) = signFun f y := by
    intro y
    have hy := congrFun hnorm y
    rw [normHadamard_def, hscale, hsum4] at hy
    exact hy
  have hw00 : ∀ z, walshChar z v00 = 1 := fun z ↦ by
    rw [walshChar_def, dotProduct, Fin.sum_univ_two]; simp [v00]
  have hw01 : walshChar v00 v01 = 1 ∧ walshChar v01 v01 = -1 ∧
      walshChar v10 v01 = 1 ∧ walshChar v11 v01 = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [walshChar_def, dotProduct, Fin.sum_univ_two]; simp [v00, v01, v10, v11, ZMod.val_one])
  have hw10 : walshChar v00 v10 = 1 ∧ walshChar v01 v10 = 1 ∧
      walshChar v10 v10 = -1 ∧ walshChar v11 v10 = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [walshChar_def, dotProduct, Fin.sum_univ_two]; simp [v00, v01, v10, v11, ZMod.val_one])
  have e00 := heq_y v00
  simp only [hw00, mul_one] at e00
  have e01 := heq_y v01
  rw [hw01.1, hw01.2.1, hw01.2.2.1, hw01.2.2.2] at e01
  have e10 := heq_y v10
  rw [hw10.1, hw10.2.1, hw10.2.2.1, hw10.2.2.2] at e10
  have hF01_eq_F10 : signFun f v01 = signFun f v10 := by
    have : (2 : ℂ) * (signFun f v01 - signFun f v10) = 0 := by linear_combination e10 - e01
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have h2F01 : 2 * signFun f v01 = signFun f v00 - signFun f v11 := by
    linear_combination -e01 - e10 + hF01_eq_F10
  have hF11_eq : signFun f v11 = -signFun f v00 := by
    have hn00 : ‖signFun f v00‖ ^ 2 = 1 := by simp
    have hn11 : ‖signFun f v11‖ ^ 2 = 1 := by simp
    have hn_diff : ‖signFun f v00 - signFun f v11‖ ^ 2 = 4 := by
      rw [← h2F01, norm_mul, norm_signFun]; norm_num
    have hpara : ‖signFun f v00 + signFun f v11‖ ^ 2 + ‖signFun f v00 - signFun f v11‖ ^ 2 =
        2 * (‖signFun f v00‖ ^ 2 + ‖signFun f v11‖ ^ 2) := by
      have hc : (‖signFun f v00 + signFun f v11‖ ^ 2 : ℂ) +
          (‖signFun f v00 - signFun f v11‖ ^ 2 : ℂ) =
          2 * ((‖signFun f v00‖ ^ 2 : ℂ) + (‖signFun f v11‖ ^ 2 : ℂ)) := by
        simp_rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          map_add, map_sub]
        ring
      exact_mod_cast hc
    have hsum_sq : ‖signFun f v00 + signFun f v11‖ ^ 2 = 0 := by linarith
    have hnorm0 : ‖signFun f v00 + signFun f v11‖ = 0 := sq_eq_zero_iff.mp hsum_sq
    have hadd0 : signFun f v00 + signFun f v11 = 0 := norm_eq_zero.mp hnorm0
    linear_combination hadd0
  have hF01_eq : signFun f v01 = signFun f v00 := by
    have : 2 * signFun f v01 = 2 * signFun f v00 := by linear_combination h2F01 - hF11_eq
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
  have hv00_zero : v00 = 0 := by funext i; fin_cases i <;> rfl
  apply omega_pow_zmod_inj
  rw [← signFun_def, omega_pow_zmod_add, omega_pow_half_mul_zmod2 heven, ← signFun_def,
    ← hv00_zero]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1
  · have hx : x = v00 := by funext i; fin_cases i <;> simp [v00, hx0, hx1]
    rw [hx0, hx1, hx]; simp
  · have hx : x = v01 := by funext i; fin_cases i <;> simp [v01, hx0, hx1]
    rw [hx0, hx1, hx, hF01_eq]; simp
  · have hx : x = v10 := by funext i; fin_cases i <;> simp [v10, hx0, hx1]
    rw [hx0, hx1, hx, ← hF01_eq_F10, hF01_eq]; simp
  · have hx : x = v11 := by funext i; fin_cases i <;> simp [v11, hx0, hx1]
    rw [hx0, hx1, hx, hF11_eq, mul_one, ZMod.val_one, pow_one]; ring

/-- For $n = 2$ and even $q \ge 2$, $|\mathrm{SB}_q^+(2)| = q$ (Section 5, line 585). -/
theorem card_selfDualGbentSet_two {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q) :
    Nat.card (selfDualGbentSet 2 q) = q := by
  let base : GenBoolFun 2 q := fun x ↦ ((q / 2 : ℕ) : ZMod q) * ((x 0 * x 1).val : ZMod q)
  have hbase : IsSelfDualGbent base := by
    let L : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    have hL : L ∈ Matrix.orthogonalGroup (Fin 1) (ZMod 2) := Submonoid.one_mem _
    have hb0 : Even (hammingNorm (0 : Fin 1 → ZMod 2)) := by simp
    have hmm := (mem_selfDualMMSet_iff hq2 heven).mpr ⟨L, hL, 0, hb0, (0 : ZMod q), rfl⟩
    have heq : base = genMMParamFun L 0 0 := by
      funext x
      have h0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
      have h1 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
      simp only [base, genMMParamFun_def, fstHalf_def, sndHalf_def, L, add_zero, Matrix.one_mulVec,
        dotProduct, Fin.sum_univ_one, h0, h1, Pi.zero_apply, zero_mul, ZMod.val_zero,
        Nat.cast_zero, mul_zero]
    rw [heq]
    exact hmm.2
  let equiv : ZMod q ≃ selfDualGbentSet 2 q :=
    { toFun := fun d ↦ ⟨fun x ↦ base x + d, hbase.add_const d⟩
      invFun := fun f ↦ f.1 0
      left_inv := fun d ↦ by simp [base]
      right_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext; funext x
        exact (eq_andTwo_shift_of_isSelfDualGbent_two heven hf x).symm }
  rw [← Nat.card_congr equiv, Nat.card_zmod]

/-! ### Base Case $n = 4$ and Inductive Span Theorem (Theorem ``) -/

/-- Coordinate permutation action preserves self-duality. -/
private lemma isSelfDualGbent_comp_perm {n q : ℕ} [NeZero q] (heven : Even q)
    (σ : Equiv.Perm (Fin n)) {f : GenBoolFun n q} (hf : IsSelfDualGbent f) :
    IsSelfDualGbent (fun x ↦ f (fun i ↦ x (σ i))) := by
  have hL := permOrthMatrix_mem_orthogonalGroup σ
  have hc : Even (hammingNorm (0 : Fin n → ZMod 2)) := by simp
  have hact := isSelfDualGbent_extendedOrthAction heven hL hc 0 hf
  have heq : extendedOrthAction (permOrthMatrix σ) 0 0 f = fun x ↦ f (fun i ↦ x (σ i)) := by
    funext x
    simp only [extendedOrthAction_def, add_zero, zero_dotProduct, ZMod.val_zero, Nat.cast_zero,
      mul_zero]
    congr 1; funext i; exact permOrthMatrix_mulVec σ x i
  rwa [heq] at hact

/-- Eight explicit self-dual Boolean bent functions in $4$ variables whose sign vectors span
$\ker(\mathcal{H}_4 - I)$ (dimension $8$). -/
private theorem span_signFun_selfDual_bool_four :
    Submodule.span ℂ (signFun '' selfDualGbentSet 4 2) = hadamardPlusEigenspace 4 := by
  have hle : Submodule.span ℂ (signFun '' selfDualGbentSet 4 2) ≤ hadamardPlusEigenspace 4 := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact mem_hadamardPlusEigenspace_iff.mpr (isSelfDualGbent_iff_normHadamard.mp hf)
  apply Submodule.eq_of_le_of_finrank_eq hle
  apply le_antisymm (Submodule.finrank_mono hle)
  rw [finrank_hadamardPlusEigenspace (by norm_num : 1 ≤ 4)]
  let f₂ : GenBoolFun 2 2 := fun x ↦ x 0 * x 1
  have hf₂ : IsSelfDualGbent f₂ := by
    let L : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    have hL : L ∈ Matrix.orthogonalGroup (Fin 1) (ZMod 2) := Submonoid.one_mem _
    have hb0 : Even (hammingNorm (0 : Fin 1 → ZMod 2)) := by simp
    have hmm := (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
      ⟨L, hL, 0, hb0, (0 : ZMod 2), rfl⟩
    have heq : f₂ = genMMParamFun L 0 0 := by
      funext x
      have hval : ∀ a : ZMod 2, (a.val : ZMod 2) = a := fun a ↦ by
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
      have h0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
      have h1 : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := rfl
      simp only [f₂, genMMParamFun_def, fstHalf_def, sndHalf_def, L, add_zero, Matrix.one_mulVec,
        dotProduct, Fin.sum_univ_one, h0, h1, Pi.zero_apply, zero_mul, ZMod.val_zero,
        Nat.cast_zero, mul_zero, show ((2 / 2 : ℕ) : ZMod 2) = 1 by decide, one_mul, hval]
    rw [heq]; exact hmm.2
  let e₀_2 : Fin 2 → ZMod 2 := ![1, 0]
  have he₀_odd : Odd (hammingNorm e₀_2) := by decide
  let g₂ : GenBoolFun 2 2 := extendedOrthAction 1 e₀_2 0 f₂
  have hg₂ : IsAntiSelfDualGbent g₂ :=
    isAntiSelfDualGbent_extendedOrthAction_of_odd (by decide : Even 2) (Submonoid.one_mem _)
      he₀_odd 0 hf₂
  let seedA : GenBoolFun 4 2 := concatFour f₂ f₂ f₂ (fun x ↦ f₂ x + 1)
  have hseedA : IsSelfDualGbent seedA :=
    isSelfDualGbent_iterative_one (by decide : Even 2) hf₂
  let seedB : GenBoolFun 4 2 := concatFour f₂ g₂ (fun x ↦ g₂ x + 1) f₂
  have hseedB : IsSelfDualGbent seedB :=
    isSelfDualGbent_iterative_two (by decide : Even 2) hf₂ hg₂
  let c0101 : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
  have hc0101 : Even (hammingNorm c0101) := by decide
  let p_12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let p_13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let p_01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let p_02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let p_03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let bFun : Fin 8 → GenBoolFun 4 2
    | 0 => seedA
    | 1 => extendedOrthAction 1 c0101 0 seedA
    | 2 => fun x ↦ seedA (fun i ↦ x (p_12 i))
    | 3 => fun x ↦ seedA (fun i ↦ x (p_13 i))
    | 4 => seedB
    | 5 => fun x ↦ seedB (fun i ↦ x (p_01 i))
    | 6 => fun x ↦ seedB (fun i ↦ x (p_02 i))
    | 7 => fun x ↦ seedB (fun i ↦ x (p_03 i))
  have hb_sd : ∀ k : Fin 8, bFun k ∈ selfDualGbentSet 4 2 := by
    intro k
    rw [mem_selfDualGbentSet_iff]
    fin_cases k
    · exact hseedA
    · exact isSelfDualGbent_extendedOrthAction (by decide) (Submonoid.one_mem _) hc0101 0 hseedA
    · exact isSelfDualGbent_comp_perm (by decide) p_12 hseedA
    · exact isSelfDualGbent_comp_perm (by decide) p_13 hseedA
    · exact hseedB
    · exact isSelfDualGbent_comp_perm (by decide) p_01 hseedB
    · exact isSelfDualGbent_comp_perm (by decide) p_02 hseedB
    · exact isSelfDualGbent_comp_perm (by decide) p_03 hseedB
  let xPt : Fin 8 → (Fin 4 → ZMod 2)
    | 0 => ![0, 0, 0, 0]
    | 1 => ![0, 0, 0, 1]
    | 2 => ![0, 0, 1, 0]
    | 3 => ![0, 0, 1, 1]
    | 4 => ![0, 1, 0, 0]
    | 5 => ![0, 1, 0, 1]
    | 6 => ![0, 1, 1, 0]
    | 7 => ![0, 1, 1, 1]
  let intMat : Matrix (Fin 8) (Fin 8) ℤ :=
    Matrix.of fun k j ↦ (-1 : ℤ) ^ (bFun k (xPt j)).val
  have hind : LinearIndependent ℂ (fun k : Fin 8 ↦ signFun (bFun k)) := by
    let invMat : Matrix (Fin 8) (Fin 8) ℤ :=
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => -1 | 0, 1 => 2  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => 1  | 0, _ => 0
        | 1, 1 => -1 | 1, 2 => -1 | 1, 3 => 1  | 1, 5 => 1  | 1, 6 => 1  | 1, 7 => -1 | 1, _ => 0
        | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1 | 2, 5 => 1  | 2, 6 => -1 | 2, 7 => 1  | 2, _ => 0
        | 3, 0 => -1 | 3, 2 => 1  | 3, 3 => 1  | 3, 4 => -1 | 3, _ => 0
        | 4, 0 => 2  | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1 | 4, 5 => -1 | 4, 6 => 1
        | 4, 7 => 1  | 4, _ => 0
        | 5, 0 => 1  | 5, 2 => -1 | 5, 3 => 1  | 5, 4 => -1 | 5, _ => 0
        | 6, 0 => 1  | 6, 2 => 1  | 6, 3 => -1 | 6, 4 => -1 | 6, _ => 0
        | 7, 1 => -1 | 7, 2 => -1 | 7, 3 => -1 | 7, 5 => 1  | 7, 6 => 1  | 7, 7 => 1  | 7, _ => 0
        | _, _ => 0
    have hmul_right : intMat * invMat = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      decide
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h2 : omega 2 = -1 := by
      simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    have hentry : ∀ k j : Fin 8, signFun (bFun k) (xPt j) = (intMat k j : ℂ) := by
      intro k j
      rw [signFun_def, h2]
      simp [intMat]
    have hrow : ∀ j : Fin 8, (∑ k : Fin 8, c k * (intMat k j : ℂ)) = 0 := by
      intro j
      have hj := congrFun hc (xPt j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hentry] at hj
      exact hj
    have h4ci : (∑ j : Fin 8, (∑ k : Fin 8, c k * (intMat k j : ℂ)) * (invMat j i : ℂ)) =
        4 * c i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin 8,
          (∑ j : Fin 8, c k * (intMat k j : ℂ) * (invMat j i : ℂ)) =
            c k * (((intMat * invMat) k i : ℤ) : ℂ) := by
        intro k
        rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring
      simp_rw [hinner, hmul_right, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hki; simp [hki]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hrow, zero_mul, Finset.sum_const_zero] at h4ci
    exact (mul_eq_zero.mp h4ci.symm).resolve_left (by norm_num)
  have hle_span : Submodule.span ℂ (Set.range fun k : Fin 8 ↦ signFun (bFun k)) ≤
      Submodule.span ℂ (signFun '' selfDualGbentSet 4 2) := by
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨bFun k, hb_sd k, rfl⟩
  have hdim8 : Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun k : Fin 8 ↦ signFun (bFun k))) = 8 := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hle_dim := Submodule.finrank_mono hle_span
  rw [hdim8] at hle_dim
  simpa using hle_dim

/-- Inductive step for the Boolean self-dual sign span: if $\mathrm{span}(\mathrm{SB}_2^+(m)) =
\ker(\mathcal{H}_m - I)$ for $m \ge 1$, then $\mathrm{span}(\mathrm{SB}_2^+(2 + m)) =
\ker(\mathcal{H}_{2 + m} - I)$. -/
private lemma span_signFun_selfDual_bool_step {m : ℕ} (hm : 1 ≤ m)
    (ih : Submodule.span ℂ (signFun '' selfDualGbentSet m 2) = hadamardPlusEigenspace m) :
    Submodule.span ℂ (signFun '' selfDualGbentSet (2 + m) 2) =
      hadamardPlusEigenspace (2 + m) := by
  have ih_minus :
      Submodule.span ℂ (signFun '' antiSelfDualGbentSet m 2) = hadamardMinusEigenspace m := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact mem_hadamardMinusEigenspace_iff.mpr
        ((isAntiSelfDualGbent_iff_normHadamard (by decide : Even 2)).mp hg)
    · intro G hG
      let c₀ : Fin m → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
      have hc₀ : Odd (hammingNorm c₀) := by
        rw [← dotProduct_self_eq_one_iff_odd, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [c₀]
        · intro j _ hj; simp [c₀, Pi.single_eq_of_ne hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hcc : walshChar c₀ c₀ = -1 := by
        rw [walshChar_def, (dotProduct_self_eq_one_iff_odd c₀).mpr hc₀, ZMod.val_one, pow_one]
      let F := -(signShiftModLinear c₀ G)
      have hF : F ∈ Submodule.span ℂ (signFun '' selfDualGbentSet m 2) := by
        rw [ih, mem_hadamardPlusEigenspace_iff]
        dsimp only [F]
        have hneg : -signShiftModLinear c₀ G = (-1 : ℂ) • signShiftModLinear c₀ G := by
          funext x; rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
        rw [hneg, normHadamard_smul, normHadamard_signShiftModLinear,
          mem_hadamardMinusEigenspace_iff.mp hG, hcc, map_neg]
        funext x
        rw [Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        ring
      have hGF : signShiftModLinear c₀ F = G := by
        dsimp only [F]
        rw [map_neg, signShiftModLinear_comp_self, hcc]
        funext x
        rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_neg]
      rw [← hGF]
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun a u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hu) hF
      rintro _ ⟨f, hf, rfl⟩
      rw [signShiftModLinear_signFun (by decide : Even 2) c₀ f]
      apply Submodule.subset_span
      exact ⟨extendedOrthAction 1 c₀ 0 f,
        isAntiSelfDualGbent_extendedOrthAction_of_odd (by decide : Even 2)
          (Submonoid.one_mem _) hc₀ 0 hf, rfl⟩
  set SpanNext := Submodule.span ℂ (signFun '' selfDualGbentSet (2 + m) 2)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact mem_hadamardPlusEigenspace_iff.mpr (isSelfDualGbent_iff_normHadamard.mp hf)
  · have hex_f₀ : ∃ f₀ : GenBoolFun m 2, IsSelfDualGbent f₀ := by
      by_contra hall
      push Not at hall
      have hempty : selfDualGbentSet m 2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr hall
      rw [hempty, Set.image_empty, Submodule.span_empty] at ih
      have hdim := finrank_hadamardPlusEigenspace hm
      rw [← ih, finrank_bot] at hdim
      have hpos : 0 < 2 ^ (m - 1) := by positivity
      omega
    rcases hex_f₀ with ⟨f₀, hf₀⟩
    let c₀ : Fin m → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
    have hc₀ : Odd (hammingNorm c₀) := by
      rw [← dotProduct_self_eq_one_iff_odd, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [c₀]
      · intro j _ hj; simp [c₀, Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let g₀ : GenBoolFun m 2 := extendedOrthAction 1 c₀ 0 f₀
    have hg₀ : IsAntiSelfDualGbent g₀ :=
      isAntiSelfDualGbent_extendedOrthAction_of_odd (by decide : Even 2)
        (Submonoid.one_mem _) hc₀ 0 hf₀
    let L1 : ((Fin m → ZMod 2) → ℂ) →ₗ[ℂ] ((Fin (2 + m) → ZMod 2) → ℂ) :=
      { toFun := fun F ↦ concatFourVec F F F (-F)
        map_add' := fun F₁ F₂ ↦ by
          funext z
          simp only [concatFourVec_def, Pi.add_apply, Pi.neg_apply]
          split_ifs <;> ring
        map_smul' := fun a F ↦ by
          funext z
          simp only [concatFourVec_def, Pi.smul_apply, Pi.neg_apply, RingHom.id_apply,
            smul_eq_mul]
          split_ifs <;> ring }
    let L2 : ((Fin m → ZMod 2) → ℂ) →ₗ[ℂ] ((Fin (2 + m) → ZMod 2) → ℂ) :=
      { toFun := fun G ↦ concatFourVec G (-G) (-G) (-G)
        map_add' := fun G₁ G₂ ↦ by
          funext z
          simp only [concatFourVec_def, Pi.add_apply, Pi.neg_apply]
          split_ifs <;> ring
        map_smul' := fun a G ↦ by
          funext z
          simp only [concatFourVec_def, Pi.smul_apply, Pi.neg_apply, RingHom.id_apply,
            smul_eq_mul]
          split_ifs <;> ring }
    let L3 : ((Fin m → ZMod 2) → ℂ) →ₗ[ℂ] ((Fin (2 + m) → ZMod 2) → ℂ) :=
      { toFun := fun A ↦ concatFourVec A 0 0 A
        map_add' := fun A₁ A₂ ↦ by
          funext z
          simp only [concatFourVec_def, Pi.add_apply, Pi.zero_apply]
          split_ifs <;> ring
        map_smul' := fun a A ↦ by
          funext z
          simp only [concatFourVec_def, Pi.smul_apply, Pi.zero_apply, RingHom.id_apply,
            smul_eq_mul]
          split_ifs <;> ring }
    let L4 : ((Fin m → ZMod 2) → ℂ) →ₗ[ℂ] ((Fin (2 + m) → ZMod 2) → ℂ) :=
      { toFun := fun B ↦ concatFourVec 0 (-B) B 0
        map_add' := fun B₁ B₂ ↦ by
          funext z
          simp only [concatFourVec_def, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
          split_ifs <;> ring
        map_smul' := fun a B ↦ by
          funext z
          simp only [concatFourVec_def, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
            RingHom.id_apply, smul_eq_mul]
          split_ifs <;> ring }
    have hneg_sign : ∀ h : GenBoolFun m 2, signFun (fun x ↦ h x + 1) = -signFun h := by
      intro h; funext x
      have : ((1 : ZMod 2) : ZMod 2) = ((2 / 2 : ℕ) : ZMod 2) := by decide
      rw [this]; exact omega_pow_add_half (by decide : Even 2) (h x)
    have hL1 : ∀ F ∈ hadamardPlusEigenspace m, L1 F ∈ SpanNext := by
      intro F hF; rw [← ih] at hF
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact SpanNext.add_mem hu hv)
        (fun a u _ hu ↦ by rw [map_smul]; exact SpanNext.smul_mem a hu) hF
      rintro _ ⟨f, hf, rfl⟩
      apply Submodule.subset_span
      refine ⟨concatFour f f f (fun x ↦ f x + 1), isSelfDualGbent_iterative_one (by decide) hf, ?_⟩
      rw [signFun_concatFour, hneg_sign]; rfl
    have hL2 : ∀ G ∈ hadamardMinusEigenspace m, L2 G ∈ SpanNext := by
      intro G hG; rw [← ih_minus] at hG
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact SpanNext.add_mem hu hv)
        (fun a u _ hu ↦ by rw [map_smul]; exact SpanNext.smul_mem a hu) hG
      rintro _ ⟨g, hg, rfl⟩
      apply Submodule.subset_span
      refine ⟨concatFour g (fun x ↦ g x + 1) (fun x ↦ g x + 1) (fun x ↦ g x + 1),
        isSelfDualGbent_iterative_one (by decide) hg, ?_⟩
      rw [signFun_concatFour, hneg_sign]; rfl
    have hL3 : ∀ A ∈ hadamardPlusEigenspace m, L3 A ∈ SpanNext := by
      intro A hA; rw [← ih] at hA
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact SpanNext.add_mem hu hv)
        (fun a u _ hu ↦ by rw [map_smul]; exact SpanNext.smul_mem a hu) hA
      rintro _ ⟨a, ha, rfl⟩
      have hg₀_plus1 : IsAntiSelfDualGbent (fun x ↦ g₀ x + 1) :=
        hg₀.add_const (by decide : Even 2) 1
      have hm1 : signFun (concatFour a g₀ (fun x ↦ g₀ x + 1) a) ∈ SpanNext :=
        Submodule.subset_span ⟨_, isSelfDualGbent_iterative_two (by decide) ha hg₀, rfl⟩
      have hm2 : signFun (concatFour a (fun x ↦ g₀ x + 1)
          (fun x ↦ (g₀ x + 1) + 1) a) ∈ SpanNext :=
        Submodule.subset_span ⟨_, isSelfDualGbent_iterative_two (by decide) ha hg₀_plus1, rfl⟩
      have heq : L3 (signFun a) =
          (1 / 2 : ℂ) • (signFun (concatFour a g₀ (fun x ↦ g₀ x + 1) a) +
            signFun (concatFour a (fun x ↦ g₀ x + 1) (fun x ↦ (g₀ x + 1) + 1) a)) := by
        rw [signFun_concatFour, signFun_concatFour, hneg_sign g₀, hneg_sign (fun x ↦ g₀ x + 1),
          hneg_sign g₀]
        funext z
        change concatFourVec (signFun a) 0 0 (signFun a) z =
          (1 / 2 : ℂ) * (concatFourVec (signFun a) (signFun g₀) (-signFun g₀) (signFun a) z +
            concatFourVec (signFun a) (-signFun g₀) (- -signFun g₀) (signFun a) z)
        simp only [concatFourVec_def, Pi.zero_apply, Pi.neg_apply]
        split_ifs <;> ring
      rw [heq]
      exact SpanNext.smul_mem (1 / 2 : ℂ) (SpanNext.add_mem hm1 hm2)
    have hL4 : ∀ B ∈ hadamardMinusEigenspace m, L4 B ∈ SpanNext := by
      intro B hB; rw [← ih_minus] at hB
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact SpanNext.add_mem hu hv)
        (fun a u _ hu ↦ by rw [map_smul]; exact SpanNext.smul_mem a hu) hB
      rintro _ ⟨b, hb, rfl⟩
      have hb_plus1 : IsAntiSelfDualGbent (fun x ↦ b x + 1) :=
        hb.add_const (by decide : Even 2) 1
      have hm1 : signFun (concatFour f₀ (fun x ↦ b x + 1)
          (fun x ↦ (b x + 1) + 1) f₀) ∈ SpanNext :=
        Submodule.subset_span ⟨_, isSelfDualGbent_iterative_two (by decide) hf₀ hb_plus1, rfl⟩
      have hm2 : signFun (concatFour f₀ b (fun x ↦ b x + 1) f₀) ∈ SpanNext :=
        Submodule.subset_span ⟨_, isSelfDualGbent_iterative_two (by decide) hf₀ hb, rfl⟩
      have heq : L4 (signFun b) =
          (1 / 2 : ℂ) • (signFun (concatFour f₀ (fun x ↦ b x + 1)
              (fun x ↦ (b x + 1) + 1) f₀) -
            signFun (concatFour f₀ b (fun x ↦ b x + 1) f₀)) := by
        rw [signFun_concatFour, signFun_concatFour, hneg_sign (fun x ↦ b x + 1), hneg_sign b]
        funext z
        change concatFourVec 0 (-signFun b) (signFun b) 0 z =
          (1 / 2 : ℂ) * (concatFourVec (signFun f₀) (-signFun b) (- -signFun b) (signFun f₀) z -
            concatFourVec (signFun f₀) (signFun b) (-signFun b) (signFun f₀) z)
        simp only [concatFourVec_def, Pi.zero_apply, Pi.neg_apply]
        split_ifs <;> ring
      rw [heq]
      exact SpanNext.smul_mem (1 / 2 : ℂ) (SpanNext.sub_mem hm1 hm2)
    intro V hV
    let V00 : (Fin m → ZMod 2) → ℂ := fun x ↦ V (splitTwoEquiv m ((0, 0), x))
    let V01 : (Fin m → ZMod 2) → ℂ := fun x ↦ V (splitTwoEquiv m ((0, 1), x))
    let V10 : (Fin m → ZMod 2) → ℂ := fun x ↦ V (splitTwoEquiv m ((1, 0), x))
    let V11 : (Fin m → ZMod 2) → ℂ := fun x ↦ V (splitTwoEquiv m ((1, 1), x))
    have hV_eq : V = concatFourVec V00 V01 V10 V11 := eq_concatFourVec_slices V
    rw [hV_eq] at hV ⊢
    rcases mem_hadamardPlus_add_two_decomp hV with ⟨hA, hB, hF, hG, e00, e01, e10, e11⟩
    set A : (Fin m → ZMod 2) → ℂ := (1 / 2 : ℂ) • (V00 + V11)
    set B : (Fin m → ZMod 2) → ℂ := (1 / 2 : ℂ) • (V10 - V01)
    set F : (Fin m → ZMod 2) → ℂ := (1 / 4 : ℂ) • (V00 + V01 + V10 - V11)
    set G : (Fin m → ZMod 2) → ℂ := (1 / 4 : ℂ) • (V00 - V01 - V10 - V11)
    have hsum_V : concatFourVec V00 V01 V10 V11 = L1 F + L2 G + L3 A + L4 B := by
      rw [e00, e01, e10, e11]
      funext z
      change concatFourVec (F + G + A) (F - G - B) (F - G + B) (-F - G + A) z =
        concatFourVec F F F (-F) z + concatFourVec G (-G) (-G) (-G) z +
          concatFourVec A 0 0 A z + concatFourVec 0 (-B) B 0 z
      simp only [concatFourVec_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
      split_ifs <;> ring
    rw [hsum_V]
    exact SpanNext.add_mem
      (SpanNext.add_mem (SpanNext.add_mem (hL1 F hF) (hL2 G hG)) (hL3 A hA)) (hL4 B hB)

/-- Inductive span equality for Boolean self-dual bent functions in every even dimension
$2m \ge 4$. -/
private lemma span_signFun_selfDual_bool_even :
    ∀ m : ℕ, 2 ≤ m →
      Submodule.span ℂ (signFun '' selfDualGbentSet (2 * m) 2) =
        hadamardPlusEigenspace (2 * m)
  | 2, _ => span_signFun_selfDual_bool_four
  | m + 1, hm => by
    by_cases hm2 : m = 1
    · subst hm2; exact span_signFun_selfDual_bool_four
    · have hm_ge : 2 ≤ m := by omega
      have ih := span_signFun_selfDual_bool_even m hm_ge
      have hstep := span_signFun_selfDual_bool_step (by omega : 1 ≤ 2 * m) ih
      have heq : 2 + 2 * m = 2 * (m + 1) := by ring
      exact heq ▸ hstep

/-- **Theorem `` (subspace equality for self-dual gbent functions)**:
For every even $n \ge 4$ and even $q \ge 2$, the $\mathbb{C}$-linear span of sign functions of
self-dual gbent functions in $n$ variables equals $\ker(\mathcal{H}_n - I)$. -/
theorem span_signFun_selfDual_eq_eigenspace {n q : ℕ} [NeZero q]
    (hn4 : 4 ≤ n) (hneven : Even n) (heven : Even q) :
    Submodule.span ℂ (signFun '' selfDualGbentSet n q) = hadamardPlusEigenspace n := by
  rcases hneven with ⟨m, rfl⟩
  have hm2 : 2 ≤ m := by omega
  have h2m : m + m = 2 * m := by ring
  rw [h2m]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact mem_hadamardPlusEigenspace_iff.mpr (isSelfDualGbent_iff_normHadamard.mp hf)
  · rw [← span_signFun_selfDual_bool_even m hm2]
    apply Submodule.span_mono
    rintro _ ⟨h, hh, rfl⟩
    let f : GenBoolFun (2 * m) q := fun x ↦ ((q / 2 : ℕ) : ZMod q) * ((h x).val : ZMod q)
    have hf : f ∈ selfDualGbentSet (2 * m) q :=
      (isSelfDualGbent_half_mul_bool_iff heven h).mpr hh
    exact ⟨f, hf, signFun_half_mul_bool heven h⟩

/-- **Theorem `` (self-dual dimension)**:
For every even $n \ge 4$ and even $q \ge 2$, the $\mathbb{C}$-linear span of sign functions of
self-dual gbent functions in $n$ variables has dimension $2^{n - 1}$. -/
theorem finrank_span_signFun_selfDual {n q : ℕ} [NeZero q]
    (hn4 : 4 ≤ n) (hneven : Even n) (heven : Even q) :
    Module.finrank ℂ (Submodule.span ℂ (signFun '' selfDualGbentSet n q)) = 2 ^ (n - 1) := by
  rw [span_signFun_selfDual_eq_eigenspace hn4 hneven heven,
    finrank_hadamardPlusEigenspace (by omega)]

/-- **Theorem `` (anti-self-dual dimension)**:
For every even $n \ge 4$ and even $q \ge 2$, the $\mathbb{C}$-linear span of sign functions of
anti-self-dual gbent functions in $n$ variables has dimension $2^{n - 1}$. -/
theorem finrank_span_signFun_antiSelfDual {n q : ℕ} [NeZero q]
    (hn4 : 4 ≤ n) (hneven : Even n) (heven : Even q) :
    Module.finrank ℂ (Submodule.span ℂ (signFun '' antiSelfDualGbentSet n q)) = 2 ^ (n - 1) := by
  have heq : Submodule.span ℂ (signFun '' antiSelfDualGbentSet n q) =
      hadamardMinusEigenspace n := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact mem_hadamardMinusEigenspace_iff.mpr
        ((isAntiSelfDualGbent_iff_normHadamard heven).mp hg)
    · intro G hG
      let c₀ : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
      have hc₀ : Odd (hammingNorm c₀) := by
        rw [← dotProduct_self_eq_one_iff_odd, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [c₀]
        · intro j _ hj; simp [c₀, Pi.single_eq_of_ne hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hcc : walshChar c₀ c₀ = -1 := by
        rw [walshChar_def, (dotProduct_self_eq_one_iff_odd c₀).mpr hc₀, ZMod.val_one, pow_one]
      let F := -(signShiftModLinear c₀ G)
      have hF : F ∈ Submodule.span ℂ (signFun '' selfDualGbentSet n q) := by
        rw [span_signFun_selfDual_eq_eigenspace hn4 hneven heven, mem_hadamardPlusEigenspace_iff]
        dsimp only [F]
        have hneg : -signShiftModLinear c₀ G = (-1 : ℂ) • signShiftModLinear c₀ G := by
          funext x; rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
        rw [hneg, normHadamard_smul, normHadamard_signShiftModLinear,
          mem_hadamardMinusEigenspace_iff.mp hG, hcc, map_neg]
        funext x
        rw [Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        ring
      have hGF : signShiftModLinear c₀ F = G := by
        dsimp only [F]
        rw [map_neg, signShiftModLinear_comp_self, hcc]
        funext x
        rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, neg_neg]
      rw [← hGF]
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun a u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hu) hF
      rintro _ ⟨f, hf, rfl⟩
      rw [signShiftModLinear_signFun heven c₀ f]
      apply Submodule.subset_span
      exact ⟨extendedOrthAction 1 c₀ 0 f,
        isAntiSelfDualGbent_extendedOrthAction_of_odd heven (Submonoid.one_mem _) hc₀ 0 hf, rfl⟩
  rw [heq, finrank_hadamardMinusEigenspace (by omega)]

/-- Helper: no Boolean generalized bent function exists in $5$ variables, since $H_f(0) \in
\mathbb{Z}$ cannot satisfy $H_f(0)^2 = 2^5 = 32$. -/
private lemma not_isGbent_five_two (f : GenBoolFun 5 2) : ¬ IsGbent f := by
  intro hf
  have h0 := hf 0
  have hom2 : omega 2 = -1 := by
    simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
  let S : ℤ := ∑ x : Fin 5 → ZMod 2, if f x = 0 then 1 else -1
  have hS : genWalshHadamard f 0 = (S : ℂ) := by
    rw [genWalshHadamard_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [walshChar_zero_right, mul_one, signFun_def, hom2]
    rcases zmod2_eq_zero_or_one (f x) with hx | hx
    · simp [hx]
    · simp [hx, ZMod.val_one, show (1 : ZMod 2) ≠ 0 by decide]
  rw [hS, Complex.norm_intCast] at h0
  have hsq_r : ((|(S : ℝ)|) ^ 2) = ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := congrArg (· ^ 2) h0
  rw [sq_abs] at hsq_r
  conv_rhs at hsq_r =>
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h32 : ((S ^ 2 : ℤ) : ℝ) = (32 : ℝ) := by
    norm_num at hsq_r
    exact_mod_cast hsq_r
  have hsq_z : S ^ 2 = 32 := by exact_mod_cast h32
  have hle : S ≤ 5 → S ^ 2 ≠ 32 := by
    intro h
    by_cases hn : -5 ≤ S
    · interval_cases S <;> norm_num
    · nlinarith
  by_cases h5 : S ≤ 5
  · exact hle h5 hsq_z
  · nlinarith

/-- **Counterexample to Theorem `` without `Even n` (`main.tex`,
lines 550–552)**:
For odd $n = 5 \ge 4$ and positive even $q = 2$, $\mathrm{SB}_2^+(5) = \emptyset$, so the
$\mathbb{C}$-linear span of sign functions of self-dual gbent functions in $5$ variables has
dimension $0 \ne 2^{5 - 1}$. -/
theorem counterexample_basis_generalized_selfDual_q2_n5 :
    selfDualGbentSet 5 2 = ∅ ∧
      Module.finrank ℂ (Submodule.span ℂ (signFun '' selfDualGbentSet 5 2)) ≠ 2 ^ (5 - 1) := by
  have hempty : selfDualGbentSet 5 2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro f hf
    exact not_isGbent_five_two f hf.isGbent
  refine ⟨hempty, ?_⟩
  rw [hempty, Set.image_empty, Submodule.span_empty, finrank_bot]
  norm_num

/-- **Counterexample to Theorem `` without `Even n` (anti-self-dual
case, `main.tex`, lines 550–552)**:
For odd $n = 5 \ge 4$ and positive even $q = 2$, $\mathrm{SB}_2^-(5) = \emptyset$, so the
$\mathbb{C}$-linear span of sign functions of anti-self-dual gbent functions in $5$ variables has
dimension $0 \ne 2^{5 - 1}$. -/
theorem counterexample_basis_generalized_antiSelfDual_q2_n5 :
    antiSelfDualGbentSet 5 2 = ∅ ∧
      Module.finrank ℂ (Submodule.span ℂ (signFun '' antiSelfDualGbentSet 5 2)) ≠ 2 ^ (5 - 1) := by
  have hempty : antiSelfDualGbentSet 5 2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro f hf
    exact not_isGbent_five_two f hf.isGbent
  refine ⟨hempty, ?_⟩
  rw [hempty, Set.image_empty, Submodule.span_empty, finrank_bot]
  norm_num

end Papers.arxiv_2107_13538
