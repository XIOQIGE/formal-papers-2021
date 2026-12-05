module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "On weight spectrum of
   linear codes", arXiv:2107.14576 (v1), https://arxiv.org/abs/2107.14576, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.InformationTheory.Coding.WeightShell
public import Papers.arxiv_2107_14576.WeightSpectrumIdentity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Eigenfunctions of the Binary Fourier Transform and Minimum Support

This module formalizes Section 4 of Vladimir N. Potapov, *On weight spectrum of linear codes*
(`arXiv:2107.14576v1`), establishing the support uncertainty lower bound for eigenfunctions of the
normalized binary Fourier transform on $(\iota \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{R}$ and
constructing extremal eigenfunctions of minimum support size $2^{n/2}$ for even code length
$n = 2m$.

## Main declarations

* `Papers.arxiv_2107_14576.eq_one_or_eq_neg_one_of_binaryFourierTransform_eq_smul`:
  any nonzero eigenfunction $\widehat{f} = c f$ of `binaryFourierTransform` has eigenvalue
  $c \in \{1, -1\}$.
* `Papers.arxiv_2107_14576.card_le_ncard_support_mul_ncard_support_binaryFourierTransform`
  (`ebent1`): binary Donoho–Stark support uncertainty inequality
  $2^{|\iota|} \le |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\widehat{f})|$ for $f \neq 0$.
* `Papers.arxiv_2107_14576.card_le_ncard_support_sq_of_binaryFourierTransform_eq_pm`,
  `Papers.arxiv_2107_14576.two_pow_half_le_ncard_support_of_binaryFourierTransform_eq_pm`:
  any nonzero $\pm 1$-eigenfunction satisfies $2^{|\iota|} \le |\mathrm{supp}(f)|^2$, hence
  $2^m \le |\mathrm{supp}(f)|$ when $|\iota| = 2m$.
* `Papers.arxiv_2107_14576.minimalSupportEigenfunction`:
  the function $g : (\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m \to \mathbb{Z}/2\mathbb{Z}) \to
  \mathbb{R}$ given by $g(x, x \oplus \bar{1}) = (-1)^{\mathrm{wt}(x)}$ and $0$ otherwise.
* `Papers.arxiv_2107_14576.support_minimalSupportEigenfunction_subset_weightShell`,
  `Papers.arxiv_2107_14576.ncard_support_minimalSupportEigenfunction`:
  $\mathrm{supp}(g) \subseteq \mathcal{A}_m$ and $|\mathrm{supp}(g)| = 2^m$.
* `Papers.arxiv_2107_14576.binaryFourierTransform_minimalSupportEigenfunction`,
  `Papers.arxiv_2107_14576.binaryFourierTransform_minimalSupportEigenfunction_of_even`,
  `Papers.arxiv_2107_14576.binaryFourierTransform_minimalSupportEigenfunction_of_odd`:
  exact eigenvalue equation $\widehat{g} = (-1)^m g$, specializing to $\widehat{g} = g$ for even
  $m$ and $\widehat{g} = -g$ for odd $m$.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2107.14576v1`):
* Eigenvalues $\pm 1$ of $\widehat{\cdot}$ on $Q_2^n$:
  `eq_one_or_eq_neg_one_of_binaryFourierTransform_eq_smul`.
* ``: `card_le_ncard_support_mul_ncard_support_binaryFourierTransform`.
* Support lower bound $|\mathrm{supp}(f)| \ge 2^{n/2}$ for $\widehat{f} = \pm f$:
  `card_le_ncard_support_sq_of_binaryFourierTransform_eq_pm`,
  `sqrt_two_pow_le_ncard_support_of_binaryFourierTransform_eq_pm`,
  `two_pow_half_le_ncard_support_of_binaryFourierTransform_eq_pm`.
* Extremal construction $g$ for $n = 2m$: `minimalSupportEigenfunction`,
  `support_minimalSupportEigenfunction_subset_weightShell`,
  `ncard_support_minimalSupportEigenfunction`,
  `binaryFourierTransform_minimalSupportEigenfunction`,
  `binaryFourierTransform_minimalSupportEigenfunction_of_even`,
  `binaryFourierTransform_minimalSupportEigenfunction_of_odd`.

## Formalization Notes

* Equation `` and the subsequent bound $|\mathrm{supp}(f)| \ge 2^{n/2}$ in Section 4
  (`arXiv:2107.14576v1`) leave the hypothesis $f \neq 0$ implicit (for $f = 0$,
  $|\mathrm{supp}(0)| = 0 < 2^n$); all support lower bounds include `(hf : f ≠ 0)` explicitly.
* Section 4 (`arXiv:2107.14576v1`) writes $g = \widehat{g}$ for all even $n = 2m$, whereas direct
  calculation yields $\widehat{g} = (-1)^m g = (-1)^{n/2} g$: when $m$ is even ($n \equiv 0
  \pmod 4$) indeed $\widehat{g} = g$, while when $m$ is odd ($n \equiv 2 \pmod 4$, e.g. $m = 1$,
  $n = 2$) one has $\widehat{g} = -g \neq g$
  (`binaryFourierTransform_minimalSupportEigenfunction_of_odd`,
  `binaryFourierTransform_minimalSupportEigenfunction_one_ne`).
-/

public section

namespace Papers.arxiv_2107_14576

open Finset Matrix

/-! ### Linearity and Eigenvalues of the Binary Fourier Transform -/

section Eigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The binary Fourier transform of the zero function vanishes. -/
@[simp]
theorem binaryFourierTransform_zero :
    binaryFourierTransform (0 : (ι → ZMod 2) → ℝ) = 0 := by
  ext z; simp [binaryFourierTransform_apply]

/-- Additivity of `binaryFourierTransform`. -/
theorem binaryFourierTransform_add (f₁ f₂ : (ι → ZMod 2) → ℝ) :
    binaryFourierTransform (f₁ + f₂) =
      binaryFourierTransform f₁ + binaryFourierTransform f₂ := by
  ext z
  simp only [Pi.add_apply, binaryFourierTransform_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Real scalar homogeneity of `binaryFourierTransform`. -/
theorem binaryFourierTransform_smul (c : ℝ) (f : (ι → ZMod 2) → ℝ) :
    binaryFourierTransform (c • f) = c • binaryFourierTransform f := by
  ext z
  simp only [Pi.smul_apply, smul_eq_mul, binaryFourierTransform_apply]
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Negation equivariance of `binaryFourierTransform`. -/
@[simp]
theorem binaryFourierTransform_neg (f : (ι → ZMod 2) → ℝ) :
    binaryFourierTransform (-f) = -binaryFourierTransform f := by
  simpa using binaryFourierTransform_smul (-1 : ℝ) f

/-- Because `binaryFourierTransform` is a linear involution on `(ι → ZMod 2) → ℝ`, every nonzero
eigenfunction `binaryFourierTransform f = c • f` has eigenvalue `c = 1` or `c = -1`. -/
theorem eq_one_or_eq_neg_one_of_binaryFourierTransform_eq_smul {f : (ι → ZMod 2) → ℝ} {c : ℝ}
    (hf : f ≠ 0) (heig : binaryFourierTransform f = c • f) : c = 1 ∨ c = -1 := by
  have hsq_fn : f = (c ^ 2) • f := by
    calc f = binaryFourierTransform (binaryFourierTransform f) :=
          (binaryFourierTransform_binaryFourierTransform f).symm
      _ = binaryFourierTransform (c • f) := by rw [heig]
      _ = c • binaryFourierTransform f := binaryFourierTransform_smul c f
      _ = (c ^ 2) • f := by rw [heig, smul_smul, sq]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  have hx_eq : c ^ 2 * f x = 1 * f x := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hsq_fn x).symm
  exact sq_eq_one_iff.mp (mul_right_cancel₀ hx hx_eq)

end Eigenvalues

/-! ### Binary Uncertainty Principle and Eigenfunction Support Lower Bound -/

section UncertaintyBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coercing a real function on `ι → ZMod 2` to `ℂ` preserves the support of its normalized
Fourier transform. -/
theorem support_binaryFourierTransform_eq (f : (ι → ZMod 2) → ℝ) :
    Function.support (binaryFourierTransform f) =
      Function.support (fourierTransform ZMod.stdAddChar (fun x ↦ (f x : ℂ))) := by
  ext z
  rw [Function.mem_support, Function.mem_support, ← Complex.ofReal_ne_zero,
    ofReal_binaryFourierTransform]

/-- Support cardinality of `binaryFourierTransform f` agrees with that of `AddChar.dft` applied to
the complex-cast function `x ↦ (f x : ℂ)`. -/
theorem ncard_support_binaryFourierTransform_eq_dft (f : (ι → ZMod 2) → ℝ) :
    (Function.support (binaryFourierTransform f)).ncard =
      (Function.support (AddChar.dft (fun x ↦ (f x : ℂ)))).ncard := by
  rw [support_binaryFourierTransform_eq,
    ncard_support_fourierTransform_eq_dft (ZMod.isPrimitive_stdAddChar 2)]

/-- Equation `ebent1`: binary Fourier support uncertainty inequality
$2^{|\iota|} \le |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\widehat{f})|$ for every nonzero real
function $f$ on $\iota \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem card_le_ncard_support_mul_ncard_support_binaryFourierTransform
    {f : (ι → ZMod 2) → ℝ} (hf : f ≠ 0) :
    2 ^ Fintype.card ι ≤
      (Function.support f).ncard * (Function.support (binaryFourierTransform f)).ncard := by
  let fℂ : (ι → ZMod 2) → ℂ := fun x ↦ (f x : ℂ)
  have hfℂ : fℂ ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact Function.ne_iff.mpr ⟨x, Complex.ofReal_ne_zero.mpr hx⟩
  have hsupp_f : Function.support fℂ = Function.support f := by ext x; simp [fℂ]
  have hcard : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by simp
  have hds := AddChar.card_le_ncard_support_mul_ncard_support_dft hfℂ
  rw [hcard, hsupp_f, ← ncard_support_binaryFourierTransform_eq_dft] at hds
  exact hds

/-- Quadratic support lower bound for nonzero $\pm 1$-eigenfunctions of `binaryFourierTransform`:
if $f \neq 0$ and $\widehat{f} = \pm f$, then $2^{|\iota|} \le |\mathrm{supp}(f)|^2$. -/
theorem card_le_ncard_support_sq_of_binaryFourierTransform_eq_pm {f : (ι → ZMod 2) → ℝ}
    (hf : f ≠ 0) (heig : binaryFourierTransform f = f ∨ binaryFourierTransform f = -f) :
    2 ^ Fintype.card ι ≤ (Function.support f).ncard ^ 2 := by
  have hsupp : (Function.support (binaryFourierTransform f)).ncard =
      (Function.support f).ncard := by rcases heig with h | h <;> simp [h]
  simpa [hsupp, sq] using card_le_ncard_support_mul_ncard_support_binaryFourierTransform hf

/-- Real square-root support lower bound $\sqrt{2^{|\iota|}} \le |\mathrm{supp}(f)|$ for any
nonzero $\pm 1$-eigenfunction of `binaryFourierTransform`. -/
theorem sqrt_two_pow_le_ncard_support_of_binaryFourierTransform_eq_pm {f : (ι → ZMod 2) → ℝ}
    (hf : f ≠ 0) (heig : binaryFourierTransform f = f ∨ binaryFourierTransform f = -f) :
    Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ ((Function.support f).ncard : ℝ) := by
  have hreal : (2 : ℝ) ^ Fintype.card ι ≤ ((Function.support f).ncard : ℝ) ^ 2 := by
    exact_mod_cast card_le_ncard_support_sq_of_binaryFourierTransform_eq_pm hf heig
  simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using Real.sqrt_le_sqrt hreal

/-- Integer half-length support lower bound: when $|\iota| = 2m$, any nonzero function $f$ with
$\widehat{f} = f$ or $\widehat{f} = -f$ satisfies $2^m \le |\mathrm{supp}(f)|$. -/
theorem two_pow_half_le_ncard_support_of_binaryFourierTransform_eq_pm {m : ℕ}
    (hcard : Fintype.card ι = 2 * m) {f : (ι → ZMod 2) → ℝ} (hf : f ≠ 0)
    (heig : binaryFourierTransform f = f ∨ binaryFourierTransform f = -f) :
    2 ^ m ≤ (Function.support f).ncard := by
  have hsq := card_le_ncard_support_sq_of_binaryFourierTransform_eq_pm hf heig
  rw [hcard, mul_comm 2 m, pow_mul] at hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) hsq

end UncertaintyBound

/-! ### Minimal-Support Eigenfunction $g$ for Even Code Length $n = 2m$ -/

section MinimalSupportEigenfunction

/-- The minimal-support Fourier eigenfunction $g : Q_2^{2m} \to \{0, \pm 1\}$ on
`Fin m ⊕ Fin m → ZMod 2`, defined by $g(x, x \oplus \bar{1}) = (-1)^{\mathrm{wt}(x)}$ and $0$
otherwise. -/
@[expose] noncomputable def minimalSupportEigenfunction (m : ℕ) :
    (Fin m ⊕ Fin m → ZMod 2) → ℝ :=
  fun y ↦
    if (fun i ↦ y (Sum.inr i)) = (fun i ↦ y (Sum.inl i) + 1) then
      (-1 : ℝ) ^ hammingNorm (fun i ↦ y (Sum.inl i))
    else 0

/-- Function-level definitional unfolding of `minimalSupportEigenfunction`. -/
theorem minimalSupportEigenfunction_def (m : ℕ) :
    minimalSupportEigenfunction m =
      fun y ↦
        if (fun i ↦ y (Sum.inr i)) = (fun i ↦ y (Sum.inl i) + 1) then
          (-1 : ℝ) ^ hammingNorm (fun i ↦ y (Sum.inl i))
        else 0 :=
  rfl

/-- Pointwise evaluation formula for `minimalSupportEigenfunction`. -/
@[simp, grind =]
theorem minimalSupportEigenfunction_apply (m : ℕ) (y : Fin m ⊕ Fin m → ZMod 2) :
    minimalSupportEigenfunction m y =
      if (fun i ↦ y (Sum.inr i)) = (fun i ↦ y (Sum.inl i) + 1) then
        (-1 : ℝ) ^ hammingNorm (fun i ↦ y (Sum.inl i))
      else 0 :=
  rfl

/-- Exact support of `minimalSupportEigenfunction m`: the affine subspace
$M_{2m, 0} = \{(x, x \oplus \bar{1}) : x \in Q_2^m\}$. -/
theorem support_minimalSupportEigenfunction (m : ℕ) :
    Function.support (minimalSupportEigenfunction m) =
      {y : Fin m ⊕ Fin m → ZMod 2 | (fun i ↦ y (Sum.inr i)) = (fun i ↦ y (Sum.inl i) + 1)} := by
  ext y
  rw [Function.mem_support, minimalSupportEigenfunction_apply]
  split_ifs with hy
  · exact iff_of_true (pow_ne_zero _ (by norm_num)) hy
  · exact iff_of_false (not_not.mpr rfl) hy

/-- `minimalSupportEigenfunction m` is nonzero for every `m : ℕ`. -/
theorem minimalSupportEigenfunction_ne_zero (m : ℕ) :
    minimalSupportEigenfunction m ≠ 0 := by
  let y₀ : Fin m ⊕ Fin m → ZMod 2 :=
    Sum.elim (0 : Fin m → ZMod 2) (fun _ : Fin m ↦ (1 : ZMod 2))
  have hy₀ : y₀ ∈ Function.support (minimalSupportEigenfunction m) := by
    rw [support_minimalSupportEigenfunction]
    ext i
    simp [y₀]
  intro h0
  rw [h0] at hy₀
  exact hy₀ rfl

private lemma zmodTwo_ne_zero_add_succ_ne_zero (a : ZMod 2) :
    (if a ≠ 0 then 1 else 0) + (if a + 1 ≠ 0 then 1 else 0) = (1 : ℕ) := by
  fin_cases a <;> decide

private lemma hammingNorm_eq_of_inr_eq_inl_add_one {m : ℕ} {y : Fin m ⊕ Fin m → ZMod 2}
    (hy : (fun i ↦ y (Sum.inr i)) = (fun i ↦ y (Sum.inl i) + 1)) :
    hammingNorm y = m := by
  have hnorm : hammingNorm y = ∑ s : Fin m ⊕ Fin m, if y s ≠ 0 then 1 else 0 := by
    simp only [hammingNorm, Finset.card_filter]
  rw [hnorm, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin m,
      (if y (Sum.inl i) ≠ 0 then 1 else 0) + (if y (Sum.inr i) ≠ 0 then 1 else 0) = 1 := by
    intro i
    have hi : y (Sum.inr i) = y (Sum.inl i) + 1 := congrFun hy i
    rw [hi]
    exact zmodTwo_ne_zero_add_succ_ne_zero (y (Sum.inl i))
  simp_rw [hterm]
  simp

/-- Every word in the support of `minimalSupportEigenfunction m` has Hamming weight `m`, so
$\mathrm{supp}(g) \subseteq \mathcal{A}_m(Q_2^{2m})$. -/
theorem support_minimalSupportEigenfunction_subset_weightShell (m : ℕ) :
    Function.support (minimalSupportEigenfunction m) ⊆
      (TauCeti.weightShell (Fin m ⊕ Fin m) (ZMod 2) m : Set (Fin m ⊕ Fin m → ZMod 2)) := by
  intro y hy
  rw [support_minimalSupportEigenfunction] at hy
  rw [SetLike.mem_coe, TauCeti.mem_weightShell]
  exact hammingNorm_eq_of_inr_eq_inl_add_one hy

/-- The support of `minimalSupportEigenfunction m` has cardinality $2^m$, saturating the
uncertainty lower bound `two_pow_half_le_ncard_support_of_binaryFourierTransform_eq_pm`. -/
theorem ncard_support_minimalSupportEigenfunction (m : ℕ) :
    (Function.support (minimalSupportEigenfunction m)).ncard = 2 ^ m := by
  let Φ : (Fin m → ZMod 2) → (Fin m ⊕ Fin m → ZMod 2) :=
    fun x ↦ Sum.elim x (fun i ↦ x i + 1)
  have hinj : Function.Injective Φ := by
    intro x₁ x₂ h
    ext i
    simpa [Φ] using congrFun h (Sum.inl i)
  have hrange : Function.support (minimalSupportEigenfunction m) = Set.range Φ := by
    rw [support_minimalSupportEigenfunction]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_range, Φ]
    constructor
    · intro hy
      refine ⟨fun i ↦ y (Sum.inl i), ?_⟩
      ext s
      rcases s with i | i
      · rfl
      · exact (congrFun hy i).symm
    · rintro ⟨x, rfl⟩
      rfl
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp

private def zmodTwoSign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

private lemma zmodTwoSign_zero : zmodTwoSign 0 = 1 :=
  rfl

private lemma zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  have hz : (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then (1 : ℤ) else -1) := by
    fin_cases a <;> fin_cases b <;> decide
  have hreal := congrArg (Int.cast (R := ℝ)) hz
  simpa [zmodTwoSign] using hreal

private lemma zmodTwoSign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    zmodTwoSign (∑ i ∈ s, f i) = ∏ i ∈ s, zmodTwoSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodTwoSign_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, zmodTwoSign_add, ih, Finset.prod_insert ha]

private lemma neg_one_pow_hammingNorm_eq_prod {α : Type*} [Fintype α] (x : α → ZMod 2) :
    (-1 : ℝ) ^ hammingNorm x = ∏ i : α, zmodTwoSign (x i) := by
  have hnorm : hammingNorm x = ∑ i : α, if x i ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  rw [hnorm, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  generalize x i = a
  fin_cases a <;> simp [zmodTwoSign]

private lemma sum_zmodTwoSign_pair (b₁ b₂ : ZMod 2) :
    (∑ a : ZMod 2, zmodTwoSign a * zmodTwoSign (a * b₁ + (a + 1) * b₂)) =
      if b₂ = b₁ + 1 then -2 * zmodTwoSign b₁ else 0 := by
  have hz : (∑ a : ZMod 2,
      (if a = 0 then (1 : ℤ) else -1) *
        (if a * b₁ + (a + 1) * b₂ = 0 then (1 : ℤ) else -1)) =
      if b₂ = b₁ + 1 then -2 * (if b₁ = 0 then (1 : ℤ) else -1) else 0 := by
    fin_cases b₁ <;> fin_cases b₂ <;> decide
  have hreal := congrArg (Int.cast (R := ℝ)) hz
  simpa [zmodTwoSign] using hreal

private lemma sum_minimalSupportEigenfunction_mul_sign (m : ℕ) (z : Fin m ⊕ Fin m → ZMod 2) :
    (∑ y : Fin m ⊕ Fin m → ZMod 2, minimalSupportEigenfunction m y * zmodTwoSign (y ⬝ᵥ z)) =
      (-2 : ℝ) ^ m * minimalSupportEigenfunction m z := by
  let e : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ (Fin m ⊕ Fin m → ZMod 2) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (ZMod 2)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin m → ZMod 2,
      (∑ w : Fin m → ZMod 2, minimalSupportEigenfunction m (e (x, w)) *
          zmodTwoSign (e (x, w) ⬝ᵥ z)) =
        (-1 : ℝ) ^ hammingNorm x *
          zmodTwoSign (Sum.elim x (fun i ↦ x i + 1) ⬝ᵥ z) := by
    intro x
    rw [Finset.sum_eq_single (fun i ↦ x i + 1)]
    · have he : e (x, fun i ↦ x i + 1) = Sum.elim x (fun i ↦ x i + 1) := by
        ext s
        rcases s with i | i <;> simp [e]
      rw [he, minimalSupportEigenfunction_apply]
      simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte]
    · intro w _ hw
      have hne : (fun i ↦ (e (x, w)) (Sum.inr i)) ≠ (fun i ↦ (e (x, w)) (Sum.inl i) + 1) := by
        simpa [e] using hw
      rw [minimalSupportEigenfunction_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  have hfactor : ∀ x : Fin m → ZMod 2,
      (-1 : ℝ) ^ hammingNorm x * zmodTwoSign (Sum.elim x (fun i ↦ x i + 1) ⬝ᵥ z) =
        ∏ i : Fin m, zmodTwoSign (x i) *
          zmodTwoSign (x i * z (Sum.inl i) + (x i + 1) * z (Sum.inr i)) := by
    intro x
    have hdot : Sum.elim x (fun i ↦ x i + 1) ⬝ᵥ z =
        ∑ i : Fin m, (x i * z (Sum.inl i) + (x i + 1) * z (Sum.inr i)) := by
      simp [dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [neg_one_pow_hammingNorm_eq_prod x, hdot, zmodTwoSign_sum, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (i : Fin m) (a : ZMod 2) ↦
    zmodTwoSign a * zmodTwoSign (a * z (Sum.inl i) + (a + 1) * z (Sum.inr i)))]
  simp_rw [sum_zmodTwoSign_pair]
  rw [minimalSupportEigenfunction_apply]
  by_cases hz : (fun i ↦ z (Sum.inr i)) = (fun i ↦ z (Sum.inl i) + 1)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    have hpt : ∀ i : Fin m,
        (if z (Sum.inr i) = z (Sum.inl i) + 1 then -2 * zmodTwoSign (z (Sum.inl i)) else 0) =
          (-2 : ℝ) * zmodTwoSign (z (Sum.inl i)) := fun i ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (congrFun hz i) h
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← neg_one_pow_hammingNorm_eq_prod]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, mul_zero]
    have hex : ∃ i : Fin m, z (Sum.inr i) ≠ z (Sum.inl i) + 1 := by
      by_contra hnot; push Not at hnot; exact hz (funext hnot)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)

/-- Exact Fourier eigenvalue formula for `minimalSupportEigenfunction`:
$\widehat{g} = (-1)^m g$ for every $m \in \mathbb{N}$. -/
theorem binaryFourierTransform_minimalSupportEigenfunction (m : ℕ) :
    binaryFourierTransform (minimalSupportEigenfunction m) =
      (-1 : ℝ) ^ m • minimalSupportEigenfunction m := by
  ext z
  rw [Pi.smul_apply, smul_eq_mul, binaryFourierTransform_apply]
  have hsum : (∑ x : Fin m ⊕ Fin m → ZMod 2,
      minimalSupportEigenfunction m x * if x ⬝ᵥ z = 0 then (1 : ℝ) else -1) =
      (-2 : ℝ) ^ m * minimalSupportEigenfunction m z :=
    sum_minimalSupportEigenfunction_mul_sign m z
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp [two_mul]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ Fintype.card (Fin m ⊕ Fin m)) = (2 : ℝ) ^ m := by
    rw [hcard, mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity)]
  have hpow : (-2 : ℝ) ^ m = (-1 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  rw [hsum, hsqrt, hpow]
  field_simp

/-- When `m` is even ($n = 2m \equiv 0 \pmod 4$), `minimalSupportEigenfunction m` is a
$+1$-eigenfunction of `binaryFourierTransform`: $\widehat{g} = g$. -/
theorem binaryFourierTransform_minimalSupportEigenfunction_of_even {m : ℕ} (hm : Even m) :
    binaryFourierTransform (minimalSupportEigenfunction m) = minimalSupportEigenfunction m := by
  rw [binaryFourierTransform_minimalSupportEigenfunction, hm.neg_one_pow, one_smul]

/-- When `m` is odd ($n = 2m \equiv 2 \pmod 4$), `minimalSupportEigenfunction m` is a
$-1$-eigenfunction of `binaryFourierTransform`: $\widehat{g} = -g$.

Note: `main.tex:406` wrote $g = \widehat{g}$ for all even $n = 2m$, whereas the true eigenvalue is
$(-1)^{n/2} = (-1)^m$, so $\widehat{g} = -g$ when $n \equiv 2 \pmod 4$ (e.g. $m = 1$, $n = 2$). -/
theorem binaryFourierTransform_minimalSupportEigenfunction_of_odd {m : ℕ} (hm : Odd m) :
    binaryFourierTransform (minimalSupportEigenfunction m) = -minimalSupportEigenfunction m := by
  rw [binaryFourierTransform_minimalSupportEigenfunction, hm.neg_one_pow, neg_one_smul]

/-- For every `m : ℕ`, `minimalSupportEigenfunction m` is a $\pm 1$-eigenfunction of
`binaryFourierTransform`, matching the hypothesis of
`two_pow_half_le_ncard_support_of_binaryFourierTransform_eq_pm`. -/
theorem binaryFourierTransform_minimalSupportEigenfunction_eq_pm (m : ℕ) :
    binaryFourierTransform (minimalSupportEigenfunction m) = minimalSupportEigenfunction m ∨
      binaryFourierTransform (minimalSupportEigenfunction m) = -minimalSupportEigenfunction m := by
  rcases Nat.even_or_odd m with hm | hm
  · exact Or.inl (binaryFourierTransform_minimalSupportEigenfunction_of_even hm)
  · exact Or.inr (binaryFourierTransform_minimalSupportEigenfunction_of_odd hm)

/-- Concrete witness at $m = 1$ ($n = 2$) showing $\widehat{g} \neq g$, confirming that the sign
$(-1)^m$ in `binaryFourierTransform_minimalSupportEigenfunction` cannot be omitted for odd $m$. -/
theorem binaryFourierTransform_minimalSupportEigenfunction_one_ne :
    binaryFourierTransform (minimalSupportEigenfunction 1) ≠ minimalSupportEigenfunction 1 := by
  rw [binaryFourierTransform_minimalSupportEigenfunction_of_odd odd_one]
  intro h
  have h2 : (2 : ℝ) • minimalSupportEigenfunction 1 = 0 := by
    ext y
    have hy := congrFun h y
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy ⊢
    linarith
  exact minimalSupportEigenfunction_ne_zero 1 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end MinimalSupportEigenfunction

end Papers.arxiv_2107_14576
