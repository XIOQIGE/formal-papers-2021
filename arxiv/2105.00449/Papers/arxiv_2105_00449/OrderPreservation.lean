module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Akira Sakai,
   Hisayoshi Toyokawa, Yuki Ueda, "Stability of energy landscape for Ising models",
   arXiv:2105.00449, https://arxiv.org/abs/2105.00449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00449.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Order Preservation of Ising Energy

Deterministic stability of the energy landscape for finite-graph Ising Hamiltonians under uniform
coupling and external-field perturbations, proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2105.00449».variance_le_totalMargin_sq`,
  `Papers.«arxiv-2105.00449».sqrt_variance_le_totalMargin`: variance upper bound in terms of the
  total energy margin $R_H$ for any probability distribution on $\{-1, 1\}^V$.
- `Papers.«arxiv-2105.00449».uniformMean_isingEnergy`,
  `Papers.«arxiv-2105.00449».uniformSecondMoment_isingEnergy`: uniform first and second moments of
  `isingEnergy G J h`.
- `Papers.«arxiv-2105.00449».sqrt_couplingsEnergy_le_totalMargin`: lower bound
  $R_H \ge \sqrt{v_H}$ on the total energy margin.
- `Papers.«arxiv-2105.00449».isingEnergy_pert_sub_le`,
  `Papers.«arxiv-2105.00449».isingEnergy_sub_le_two_mul_delta_add`,
  `Papers.«arxiv-2105.00449».card_linkDiffSet_add_card_spinDiffSet_le`: perturbation difference
  bounds in terms of the link and spin disagreement sets $W_{\sigma,\tau}$ and $D_{\sigma,\tau}$.
- `Papers.«arxiv-2105.00449».order_preservation_nonneg`,
  `Papers.«arxiv-2105.00449».order_preservation`,
  `Papers.«arxiv-2105.00449».order_preservation_binaryTrunc`: deterministic order preservation
  under $\delta$-perturbations and $N$-bit binary round-off truncation.

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 2 (`sec:settings`, lines 204–210): `isPerturbedWithin_binaryTrunc`,
  `order_preservation_binaryTrunc`.
- Section 3.1 (lines 272–343): `sqrt_variance_le_totalMargin`, `uniformMean_isingEnergy`,
  `uniformSecondMoment_isingEnergy`, `sqrt_couplingsEnergy_le_totalMargin`,
  `isingEnergy_sub_le_two_mul_delta_add`, `order_preservation`.

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset ProbabilityTheory SimpleGraph

section VarianceBound

variable {V : Type*}

/-- For any probability weights `μ` on `V → Bool` and any observable `H`, the variance is at most
`totalMargin H ^ 2`. -/
theorem variance_le_totalMargin_sq [Finite V] [Fintype (V → Bool)] {μ : (V → Bool) → ℝ}
    (hμ_nonneg : ∀ σ, 0 ≤ μ σ) (hμ_sum : ∑ σ, μ σ = 1) (H : (V → Bool) → ℝ) :
    ∑ σ, μ σ * H σ ^ 2 - (∑ σ, μ σ * H σ) ^ 2 ≤ totalMargin H ^ 2 := by
  have hid :
      2 * (∑ σ, μ σ * H σ ^ 2 - (∑ σ, μ σ * H σ) ^ 2) =
        ∑ ξ : V → Bool, ∑ η : V → Bool, μ ξ * μ η * (H ξ - H η) ^ 2 := by
    have hexpand :
        ∑ ξ : V → Bool, ∑ η : V → Bool, μ ξ * μ η * (H ξ - H η) ^ 2 =
          (∑ ξ, μ ξ * H ξ ^ 2) * (∑ η, μ η) -
            2 * ((∑ ξ, μ ξ * H ξ) * (∑ η, μ η * H η)) +
            (∑ ξ, μ ξ) * (∑ η, μ η * H η ^ 2) := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ ↦ by ring
        · rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ ↦ by ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ by ring
    rw [hexpand, hμ_sum]
    ring
  have hbound :
      ∑ ξ : V → Bool, ∑ η : V → Bool, μ ξ * μ η * (H ξ - H η) ^ 2 ≤ totalMargin H ^ 2 := by
    calc ∑ ξ : V → Bool, ∑ η : V → Bool, μ ξ * μ η * (H ξ - H η) ^ 2
        ≤ ∑ ξ : V → Bool, ∑ η : V → Bool, μ ξ * μ η * totalMargin H ^ 2 := by
          refine Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun η _ ↦ ?_
          have hsq : (H ξ - H η) ^ 2 ≤ totalMargin H ^ 2 := by
            rw [← sq_abs (H ξ - H η)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_totalMargin H ξ η) 2
          exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hμ_nonneg ξ) (hμ_nonneg η))
      _ = (∑ ξ : V → Bool, μ ξ) * (∑ η : V → Bool, μ η) * totalMargin H ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = totalMargin H ^ 2 := by rw [hμ_sum]; ring
  have hnonneg : 0 ≤ ∑ ξ : V → Bool, ∑ η : V → Bool, μ ξ * μ η * (H ξ - H η) ^ 2 :=
    Finset.sum_nonneg fun ξ _ ↦ Finset.sum_nonneg fun η _ ↦
      mul_nonneg (mul_nonneg (hμ_nonneg ξ) (hμ_nonneg η)) (sq_nonneg _)
  linarith

/-- For any probability weights `μ` on `V → Bool`, the standard deviation of `H` is bounded above
by `totalMargin H`. -/
theorem sqrt_variance_le_totalMargin [Finite V] [Fintype (V → Bool)] {μ : (V → Bool) → ℝ}
    (hμ_nonneg : ∀ σ, 0 ≤ μ σ) (hμ_sum : ∑ σ, μ σ = 1) (H : (V → Bool) → ℝ) :
    Real.sqrt (∑ σ, μ σ * H σ ^ 2 - (∑ σ, μ σ * H σ) ^ 2) ≤ totalMargin H :=
  Real.sqrt_le_iff.mpr ⟨totalMargin_nonneg H, variance_le_totalMargin_sq hμ_nonneg hμ_sum H⟩

end VarianceBound

section UniformMoments

variable {V : Type*}

private def flipAt [DecidableEq V] (w : V) (σ : V → Bool) : V → Bool :=
  Function.update σ w (!σ w)

private lemma flipAt_involutive [DecidableEq V] (w : V) : Function.Involutive (flipAt w) := by
  intro σ
  ext u
  by_cases h : u = w
  · subst h
    simp [flipAt]
  · simp [flipAt, h]

private def flipAtEquiv [DecidableEq V] (w : V) : (V → Bool) ≃ (V → Bool) :=
  (flipAt_involutive w).toPerm

private lemma flipAtEquiv_apply [DecidableEq V] (w : V) (σ : V → Bool) :
    flipAtEquiv w σ = flipAt w σ :=
  rfl

private lemma isingSpin_flipAt_self [DecidableEq V] (w : V) (σ : V → Bool) :
    isingSpin (flipAt w σ w) = -isingSpin (σ w) := by
  simp [flipAt, isingSpin_not]

private lemma isingSpin_flipAt_of_ne [DecidableEq V] {w u : V} (h : u ≠ w) (σ : V → Bool) :
    isingSpin (flipAt w σ u) = isingSpin (σ u) := by
  simp [flipAt, h]

private lemma sum_eq_zero_of_equiv_neg {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℝ)
    (hf : ∀ a, f (e a) = -f a) : ∑ a : α, f a = 0 := by
  have h : ∑ a : α, f a = ∑ a : α, f (e a) := (Equiv.sum_comp e f).symm
  simp_rw [hf, Finset.sum_neg_distrib] at h
  linarith

/-- Uniform sum of a single spin coordinate vanishes. -/
theorem sum_isingSpin_eq_zero [Fintype (V → Bool)] (x : V) :
    ∑ σ : V → Bool, isingSpin (σ x) = 0 := by
  classical
  exact sum_eq_zero_of_equiv_neg (flipAtEquiv x) _ fun σ ↦ isingSpin_flipAt_self x σ

/-- Uniform sum of the product of two distinct spin coordinates vanishes. -/
theorem sum_isingSpin_mul_eq_zero [Fintype (V → Bool)] {x y : V} (hxy : x ≠ y) :
    ∑ σ : V → Bool, isingSpin (σ x) * isingSpin (σ y) = 0 := by
  classical
  refine sum_eq_zero_of_equiv_neg (flipAtEquiv x) _ fun σ ↦ ?_
  rw [flipAtEquiv_apply, isingSpin_flipAt_self, isingSpin_flipAt_of_ne hxy.symm, neg_mul]

/-- Uniform sum of a non-diagonal edge spin product vanishes. -/
theorem sum_edgeSpinProd_eq_zero [Fintype (V → Bool)] {e : Sym2 V} (he : ¬ e.IsDiag) :
    ∑ σ : V → Bool, edgeSpinProd σ e = 0 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he
    simp_rw [edgeSpinProd_mk]
    exact sum_isingSpin_mul_eq_zero hxy

/-- Uniform sum of a non-diagonal edge spin product times any single spin vanishes. -/
theorem sum_edgeSpinProd_mul_isingSpin_eq_zero [Fintype (V → Bool)] {e : Sym2 V}
    (he : ¬ e.IsDiag) (z : V) :
    ∑ σ : V → Bool, edgeSpinProd σ e * isingSpin (σ z) = 0 := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he
    simp_rw [edgeSpinProd_mk]
    by_cases hxz : x = z
    · subst hxz
      refine sum_eq_zero_of_equiv_neg (flipAtEquiv y) _ fun σ ↦ ?_
      rw [flipAtEquiv_apply, isingSpin_flipAt_of_ne hxy, isingSpin_flipAt_self]
      ring
    · refine sum_eq_zero_of_equiv_neg (flipAtEquiv x) _ fun σ ↦ ?_
      rw [flipAtEquiv_apply, isingSpin_flipAt_self, isingSpin_flipAt_of_ne hxy.symm,
        isingSpin_flipAt_of_ne (Ne.symm hxz)]
      ring

/-- Uniform sum of the product of two distinct non-diagonal edge spin products vanishes. -/
theorem sum_edgeSpinProd_mul_edgeSpinProd_eq_zero [Fintype (V → Bool)] {e₁ e₂ : Sym2 V}
    (h₁ : ¬ e₁.IsDiag) (hne : e₁ ≠ e₂) :
    ∑ σ : V → Bool, edgeSpinProd σ e₁ * edgeSpinProd σ e₂ = 0 := by
  classical
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      have hxy₁ : x₁ ≠ y₁ := by simpa [Sym2.mk_isDiag_iff] using h₁
      simp_rw [edgeSpinProd_mk]
      have hpick : (x₁ ≠ x₂ ∧ x₁ ≠ y₂) ∨ (y₁ ≠ x₂ ∧ y₁ ≠ y₂) := by
        by_contra h
        push Not at h
        have hx₁ : x₁ = x₂ ∨ x₁ = y₂ := by
          by_cases hx : x₁ = x₂
          · exact Or.inl hx
          · exact Or.inr (h.1 hx)
        have hy₁ : y₁ = x₂ ∨ y₁ = y₂ := by
          by_cases hy : y₁ = x₂
          · exact Or.inl hy
          · exact Or.inr (h.2 hy)
        rcases hx₁ with rfl | rfl <;> rcases hy₁ with h' | h'
        · exact hxy₁ h'.symm
        · subst h'; exact hne rfl
        · subst h'; exact hne (Sym2.eq_swap)
        · exact hxy₁ h'.symm
      rcases hpick with ⟨hx₁₂, hx₁y₂⟩ | ⟨hy₁x₂, hy₁y₂⟩
      · refine sum_eq_zero_of_equiv_neg (flipAtEquiv x₁) _ fun σ ↦ ?_
        rw [flipAtEquiv_apply, isingSpin_flipAt_self, isingSpin_flipAt_of_ne hxy₁.symm,
          isingSpin_flipAt_of_ne hx₁₂.symm, isingSpin_flipAt_of_ne hx₁y₂.symm]
        ring
      · refine sum_eq_zero_of_equiv_neg (flipAtEquiv y₁) _ fun σ ↦ ?_
        rw [flipAtEquiv_apply, isingSpin_flipAt_of_ne hxy₁, isingSpin_flipAt_self,
          isingSpin_flipAt_of_ne hy₁x₂.symm, isingSpin_flipAt_of_ne hy₁y₂.symm]
        ring

private lemma card_fun_bool_eq_two_pow [Fintype V] [Fintype (V → Bool)] :
    (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
  have hcard : Fintype.card (V → Bool) = 2 ^ Fintype.card V := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  exact_mod_cast hcard

/-- The sum of `isingEnergy G J h` over all spin configurations vanishes. -/
theorem sum_isingEnergy_eq_zero [Fintype V] [Fintype (V → Bool)] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : G.edgeSet → ℝ) (h : V → ℝ) :
    ∑ σ : V → Bool, isingEnergy G J h σ = 0 := by
  simp_rw [isingEnergy_def]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hJ : ∑ σ : V → Bool, ∑ b : G.edgeSet, J b * edgeSpinProd σ b.1 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← Finset.mul_sum, sum_edgeSpinProd_eq_zero (G.not_isDiag_of_mem_edgeSet b.2), mul_zero]
  have hh : ∑ σ : V → Bool, ∑ x : V, h x * isingSpin (σ x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← Finset.mul_sum, sum_isingSpin_eq_zero, mul_zero]
  rw [hJ, hh]
  ring

/-- The uniform expectation of `isingEnergy G J h` over $\{-1, 1\}^V$ equals $0$. -/
theorem uniformMean_isingEnergy [Fintype V] [Fintype (V → Bool)] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : G.edgeSet → ℝ) (h : V → ℝ) :
    (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ σ : V → Bool, isingEnergy G J h σ = 0 := by
  rw [sum_isingEnergy_eq_zero, mul_zero]

/-- The uniform second moment of `isingEnergy G J h` over $\{-1, 1\}^V$ equals
`couplingsEnergy G J h`. -/
theorem uniformSecondMoment_isingEnergy [Fintype V] [Fintype (V → Bool)] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : G.edgeSet → ℝ) (h : V → ℝ) :
    (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ σ : V → Bool, isingEnergy G J h σ ^ 2 =
      couplingsEnergy G J h := by
  let A : (V → Bool) → ℝ := fun σ ↦ ∑ b : G.edgeSet, J b * edgeSpinProd σ b.1
  let B : (V → Bool) → ℝ := fun σ ↦ ∑ x : V, h x * isingSpin (σ x)
  have hsq : ∀ σ, isingEnergy G J h σ ^ 2 = A σ ^ 2 + 2 * (A σ * B σ) + B σ ^ 2 := fun σ ↦ by
    rw [isingEnergy_def]
    ring
  have hAB : ∑ σ : V → Bool, A σ * B σ = 0 := by
    simp_rw [A, B, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hmul :
        ∑ σ : V → Bool, J b * edgeSpinProd σ b.1 * (h x * isingSpin (σ x)) =
          J b * h x * ∑ σ : V → Bool, edgeSpinProd σ b.1 * isingSpin (σ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hmul, sum_edgeSpinProd_mul_isingSpin_eq_zero (G.not_isDiag_of_mem_edgeSet b.2) x, mul_zero]
  have hA2 : ∑ σ : V → Bool, A σ ^ 2 = (2 : ℝ) ^ Fintype.card V * ∑ b : G.edgeSet, J b ^ 2 := by
    simp_rw [A, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hdiag : ∀ b₁ : G.edgeSet,
        ∑ σ : V → Bool, ∑ b₂ : G.edgeSet,
          J b₁ * edgeSpinProd σ b₁.1 * (J b₂ * edgeSpinProd σ b₂.1) =
          (2 : ℝ) ^ Fintype.card V * (J b₁ * J b₁) := fun b₁ ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single b₁]
      · have hterm :
            ∑ σ : V → Bool, J b₁ * edgeSpinProd σ b₁.1 * (J b₁ * edgeSpinProd σ b₁.1) =
              ∑ _σ : V → Bool, J b₁ * J b₁ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have h1 : edgeSpinProd σ b₁.1 * edgeSpinProd σ b₁.1 = 1 := by
            rw [← sq, edgeSpinProd_sq]
          calc J b₁ * edgeSpinProd σ b₁.1 * (J b₁ * edgeSpinProd σ b₁.1)
              = J b₁ * J b₁ * (edgeSpinProd σ b₁.1 * edgeSpinProd σ b₁.1) := by ring
            _ = J b₁ * J b₁ := by rw [h1, mul_one]
        rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_bool_eq_two_pow]
      · intro b₂ _ hb₂
        have hmul :
            ∑ σ : V → Bool, J b₁ * edgeSpinProd σ b₁.1 * (J b₂ * edgeSpinProd σ b₂.1) =
              J b₁ * J b₂ * ∑ σ : V → Bool, edgeSpinProd σ b₁.1 * edgeSpinProd σ b₂.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ by ring
        rw [hmul, sum_edgeSpinProd_mul_edgeSpinProd_eq_zero
          (G.not_isDiag_of_mem_edgeSet b₁.2) (fun h' ↦ hb₂ (Subtype.ext h'.symm)), mul_zero]
      · intro hb₁
        exact absurd (Finset.mem_univ b₁) hb₁
    simp_rw [hdiag]
  have hB2 : ∑ σ : V → Bool, B σ ^ 2 = (2 : ℝ) ^ Fintype.card V * ∑ x : V, h x ^ 2 := by
    simp_rw [B, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hdiag : ∀ x : V,
        ∑ σ : V → Bool, ∑ y : V, h x * isingSpin (σ x) * (h y * isingSpin (σ y)) =
          (2 : ℝ) ^ Fintype.card V * (h x * h x) := fun x ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single x]
      · have hterm :
            ∑ σ : V → Bool, h x * isingSpin (σ x) * (h x * isingSpin (σ x)) =
              ∑ _σ : V → Bool, h x * h x := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have h1 : isingSpin (σ x) * isingSpin (σ x) = 1 := by
            rw [← sq, isingSpin_sq]
          calc h x * isingSpin (σ x) * (h x * isingSpin (σ x))
              = h x * h x * (isingSpin (σ x) * isingSpin (σ x)) := by ring
            _ = h x * h x := by rw [h1, mul_one]
        rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_bool_eq_two_pow]
      · intro y _ hy
        have hmul :
            ∑ σ : V → Bool, h x * isingSpin (σ x) * (h y * isingSpin (σ y)) =
              h x * h y * ∑ σ : V → Bool, isingSpin (σ x) * isingSpin (σ y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ by ring
        rw [hmul, sum_isingSpin_mul_eq_zero hy.symm, mul_zero]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    simp_rw [hdiag]
  have hsum : ∑ σ : V → Bool, isingEnergy G J h σ ^ 2 =
      (2 : ℝ) ^ Fintype.card V * couplingsEnergy G J h := by
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hA2, hAB, hB2, couplingsEnergy_def]
    ring
  rw [hsum, ← mul_assoc, ← mul_pow]
  norm_num

/-- Total energy margin lower bound: $R_H \ge \sqrt{v_H}$. -/
theorem sqrt_couplingsEnergy_le_totalMargin [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : G.edgeSet → ℝ) (h : V → ℝ) :
    Real.sqrt (couplingsEnergy G J h) ≤ totalMargin (isingEnergy G J h) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let μ : (V → Bool) → ℝ := fun _ ↦ (2 : ℝ)⁻¹ ^ Fintype.card V
  have hμ_nonneg : ∀ σ, 0 ≤ μ σ := fun _ ↦ by positivity
  have hμ_sum : ∑ σ : V → Bool, μ σ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_bool_eq_two_pow]
    rw [← mul_pow]
    norm_num
  have hvar :
      ∑ σ : V → Bool, μ σ * isingEnergy G J h σ ^ 2 -
          (∑ σ : V → Bool, μ σ * isingEnergy G J h σ) ^ 2 =
        couplingsEnergy G J h := by
    dsimp only [μ]
    rw [← Finset.mul_sum, ← Finset.mul_sum, uniformSecondMoment_isingEnergy,
      uniformMean_isingEnergy]
    ring
  rw [← hvar]
  exact sqrt_variance_le_totalMargin hμ_nonneg hμ_sum (isingEnergy G J h)

end UniformMoments

section PerturbationAndOrderPreservation

variable {V : Type*}

/-- Sharp perturbation difference bound in terms of the link and spin disagreement sets
$W_{\sigma,\tau}$ and $D_{\sigma,\tau}$. -/
theorem isingEnergy_pert_sub_le_sum_abs [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J J' : G.edgeSet → ℝ) (h h' : V → ℝ) (σ τ : V → Bool) :
    (isingEnergy G J' h' σ - isingEnergy G J h σ) -
        (isingEnergy G J' h' τ - isingEnergy G J h τ) ≤
      2 * ∑ b ∈ linkDiffSet G σ τ, |J b - J' b| +
        2 * ∑ x ∈ spinDiffSet σ τ, |h x - h' x| := by
  classical
  have hdiff :
      (isingEnergy G J' h' σ - isingEnergy G J h σ) -
          (isingEnergy G J' h' τ - isingEnergy G J h τ) =
        ∑ b : G.edgeSet, (J b - J' b) * (edgeSpinProd σ b.1 - edgeSpinProd τ b.1) +
          ∑ x : V, (h x - h' x) * (isingSpin (σ x) - isingSpin (τ x)) := by
    simp only [isingEnergy_def]
    have h1 :
        ∑ b : G.edgeSet, (J b - J' b) * (edgeSpinProd σ b.1 - edgeSpinProd τ b.1) =
          (∑ b : G.edgeSet, J b * edgeSpinProd σ b.1 -
            ∑ b : G.edgeSet, J' b * edgeSpinProd σ b.1) -
          (∑ b : G.edgeSet, J b * edgeSpinProd τ b.1 -
            ∑ b : G.edgeSet, J' b * edgeSpinProd τ b.1) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 :
        ∑ x : V, (h x - h' x) * (isingSpin (σ x) - isingSpin (τ x)) =
          (∑ x : V, h x * isingSpin (σ x) - ∑ x : V, h' x * isingSpin (σ x)) -
          (∑ x : V, h x * isingSpin (τ x) - ∑ x : V, h' x * isingSpin (τ x)) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  rw [hdiff]
  have hE :
      ∑ b : G.edgeSet, (J b - J' b) * (edgeSpinProd σ b.1 - edgeSpinProd τ b.1) ≤
        2 * ∑ b ∈ linkDiffSet G σ τ, |J b - J' b| := by
    rw [Finset.mul_sum]
    calc ∑ b : G.edgeSet, (J b - J' b) * (edgeSpinProd σ b.1 - edgeSpinProd τ b.1)
        ≤ ∑ b : G.edgeSet,
            if b ∈ linkDiffSet G σ τ then 2 * |J b - J' b| else 0 := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          by_cases hb : b ∈ linkDiffSet G σ τ
          · simp only [hb, ↓reduceIte]
            have habs : |edgeSpinProd σ b.1 - edgeSpinProd τ b.1| = 2 := by
              have hne : edgeSpinProd σ b.1 ≠ edgeSpinProd τ b.1 :=
                (mem_linkDiffSet_iff G σ τ b).mp hb
              rcases edgeSpinProd_eq_one_or_neg_one σ b.1 with hσ | hσ <;>
                rcases edgeSpinProd_eq_one_or_neg_one τ b.1 with hτ | hτ <;>
                simp [hσ, hτ] at hne ⊢ <;> norm_num
            calc (J b - J' b) * (edgeSpinProd σ b.1 - edgeSpinProd τ b.1)
                ≤ |(J b - J' b) * (edgeSpinProd σ b.1 - edgeSpinProd τ b.1)| := le_abs_self _
              _ = |J b - J' b| * |edgeSpinProd σ b.1 - edgeSpinProd τ b.1| := abs_mul _ _
              _ = 2 * |J b - J' b| := by rw [habs, mul_comm]
          · simp only [hb, ↓reduceIte]
            have heq : edgeSpinProd σ b.1 = edgeSpinProd τ b.1 := by
              by_contra hne
              exact hb ((mem_linkDiffSet_iff G σ τ b).mpr hne)
            simp [heq]
      _ = ∑ b ∈ Finset.univ.filter (fun b ↦ b ∈ linkDiffSet G σ τ), 2 * |J b - J' b| := by
          rw [Finset.sum_filter]
      _ = ∑ b ∈ linkDiffSet G σ τ, 2 * |J b - J' b| := by
          congr 1
          ext b
          simp
  have hV :
      ∑ x : V, (h x - h' x) * (isingSpin (σ x) - isingSpin (τ x)) ≤
        2 * ∑ x ∈ spinDiffSet σ τ, |h x - h' x| := by
    rw [Finset.mul_sum]
    calc ∑ x : V, (h x - h' x) * (isingSpin (σ x) - isingSpin (τ x))
        ≤ ∑ x : V, if x ∈ spinDiffSet σ τ then 2 * |h x - h' x| else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : x ∈ spinDiffSet σ τ
          · simp only [hx, ↓reduceIte]
            have habs : |isingSpin (σ x) - isingSpin (τ x)| = 2 := by
              have hne : σ x ≠ τ x := (mem_spinDiffSet_iff σ τ x).mp hx
              cases hσ : σ x <;> cases hτ : τ x <;> simp [hσ, hτ] at hne ⊢ <;> norm_num
            calc (h x - h' x) * (isingSpin (σ x) - isingSpin (τ x))
                ≤ |(h x - h' x) * (isingSpin (σ x) - isingSpin (τ x))| := le_abs_self _
              _ = |h x - h' x| * |isingSpin (σ x) - isingSpin (τ x)| := abs_mul _ _
              _ = 2 * |h x - h' x| := by rw [habs, mul_comm]
          · simp only [hx, ↓reduceIte]
            have heq : σ x = τ x := by
              by_contra hne
              exact hx ((mem_spinDiffSet_iff σ τ x).mpr hne)
            simp [heq]
      _ = ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ spinDiffSet σ τ), 2 * |h x - h' x| := by
          rw [Finset.sum_filter]
      _ = ∑ x ∈ spinDiffSet σ τ, 2 * |h x - h' x| := by
          congr 1
          ext x
          simp
  exact add_le_add hE hV

/-- Under a $\delta$-perturbation, the difference of perturbation errors between two configurations
$\sigma, \tau$ is at most $2 \delta (|W_{\sigma,\tau}| + |D_{\sigma,\tau}|)$. -/
theorem isingEnergy_pert_sub_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {δ : ℝ} {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hpert : IsPerturbedWithin G δ J J' h h') (σ τ : V → Bool) :
    (isingEnergy G J' h' σ - isingEnergy G J h σ) -
        (isingEnergy G J' h' τ - isingEnergy G J h τ) ≤
      2 * δ * ((linkDiffSet G σ τ).card + (spinDiffSet σ τ).card) := by
  have ⟨hJ, hh⟩ := (isPerturbedWithin_iff G δ J J' h h').mp hpert
  have h1 := isingEnergy_pert_sub_le_sum_abs G J J' h h' σ τ
  have hE : ∑ b ∈ linkDiffSet G σ τ, |J b - J' b| ≤ (linkDiffSet G σ τ).card * δ := by
    calc ∑ b ∈ linkDiffSet G σ τ, |J b - J' b|
        ≤ ∑ _b ∈ linkDiffSet G σ τ, δ := Finset.sum_le_sum fun b _ ↦ hJ b
      _ = (linkDiffSet G σ τ).card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hV : ∑ x ∈ spinDiffSet σ τ, |h x - h' x| ≤ (spinDiffSet σ τ).card * δ := by
    calc ∑ x ∈ spinDiffSet σ τ, |h x - h' x|
        ≤ ∑ _x ∈ spinDiffSet σ τ, δ := Finset.sum_le_sum fun x _ ↦ hh x
      _ = (spinDiffSet σ τ).card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- If $H_\delta(\tau) \le H_\delta(\sigma)$ under a $\delta$-perturbation, then
$H(\tau) - H(\sigma) \le 2 \delta (|W_{\sigma,\tau}| + |D_{\sigma,\tau}|)$. -/
theorem isingEnergy_sub_le_two_mul_delta_add [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {δ : ℝ} {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hpert : IsPerturbedWithin G δ J J' h h') {σ τ : V → Bool}
    (hord : isingEnergy G J' h' τ ≤ isingEnergy G J' h' σ) :
    isingEnergy G J h τ - isingEnergy G J h σ ≤
      2 * δ * ((linkDiffSet G σ τ).card + (spinDiffSet σ τ).card) := by
  have h1 := isingEnergy_pert_sub_le G hpert σ τ
  linarith

/-- The sum of link and spin disagreement cardinalities is at most $k_G = |E| + |V|$. -/
theorem card_linkDiffSet_add_card_spinDiffSet_le [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (σ τ : V → Bool) :
    (linkDiffSet G σ τ).card + (spinDiffSet σ τ).card ≤ graphSizeParam G := by
  rw [graphSizeParam_def]
  exact Nat.add_le_add (card_linkDiffSet_le G σ τ) (card_spinDiffSet_le σ τ)

/-- Nonnegative-parameter version of deterministic order preservation:
if $0 \le \varepsilon$, $0 \le \delta$, $\delta k_G \le \frac{1}{2} \varepsilon \sqrt{v_H}$,
and $H_\delta(\tau) \le H_\delta(\sigma)$, then $H(\sigma) \ge H(\tau) - \varepsilon R_H$. -/
theorem order_preservation_nonneg [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hpert : IsPerturbedWithin G δ J J' h h')
    (hcond : δ * (graphSizeParam G : ℝ) ≤ (1 / 2 : ℝ) * ε * Real.sqrt (couplingsEnergy G J h))
    {σ τ : V → Bool} (hord : isingEnergy G J' h' τ ≤ isingEnergy G J' h' σ) :
    isingEnergy G J h σ ≥ isingEnergy G J h τ - ε * totalMargin (isingEnergy G J h) := by
  have hcard :
      ((linkDiffSet G σ τ).card : ℝ) + ((spinDiffSet σ τ).card : ℝ) ≤
        (graphSizeParam G : ℝ) := by
    exact_mod_cast card_linkDiffSet_add_card_spinDiffSet_le G σ τ
  have h1 : isingEnergy G J h τ - isingEnergy G J h σ ≤ 2 * δ * (graphSizeParam G : ℝ) :=
    (isingEnergy_sub_le_two_mul_delta_add G hpert hord).trans
      (mul_le_mul_of_nonneg_left hcard (by linarith))
  have h2 : 2 * δ * (graphSizeParam G : ℝ) ≤ ε * Real.sqrt (couplingsEnergy G J h) := by
    linarith
  have h3 : ε * Real.sqrt (couplingsEnergy G J h) ≤ ε * totalMargin (isingEnergy G J h) :=
    mul_le_mul_of_nonneg_left (sqrt_couplingsEnergy_le_totalMargin G J h) hε
  linarith

/-- Order preservation of Ising energy: given $\varepsilon > 0$, if
$0 < \delta k_G \le \frac{1}{2} \varepsilon \sqrt{v_H}$ and $H_\delta(\sigma) \ge H_\delta(\tau)$,
then $H(\sigma) \ge H(\tau) - \varepsilon R_H$. -/
theorem order_preservation [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {ε δ : ℝ} {J J' : G.edgeSet → ℝ} {h h' : V → ℝ}
    (hε : 0 < ε) (hδ_pos : 0 < δ * (graphSizeParam G : ℝ))
    (hcond : δ * (graphSizeParam G : ℝ) ≤ (1 / 2 : ℝ) * ε * Real.sqrt (couplingsEnergy G J h))
    (hpert : IsPerturbedWithin G δ J J' h h')
    {σ τ : V → Bool} (hord : isingEnergy G J' h' τ ≤ isingEnergy G J' h' σ) :
    isingEnergy G J h σ ≥ isingEnergy G J h τ - ε * totalMargin (isingEnergy G J h) := by
  have hδ : 0 ≤ δ := by
    by_contra hneg
    push Not at hneg
    have hmul : δ * (graphSizeParam G : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
    linarith
  exact order_preservation_nonneg G hε.le hδ hpert hcond hord

/-- Rounding every coupling and external field to $N$ fractional binary digits produces a
$2^{-N}$-perturbation. -/
theorem isPerturbedWithin_binaryTrunc (G : SimpleGraph V) (J : G.edgeSet → ℝ) (h : V → ℝ)
    (N : ℕ) :
    IsPerturbedWithin G ((2 : ℝ)⁻¹ ^ N) J (fun b ↦ binaryTrunc (J b) N) h
      (fun x ↦ binaryTrunc (h x) N) :=
  (isPerturbedWithin_iff G _ _ _ _ _).mpr
    ⟨fun b ↦ abs_sub_binaryTrunc_le (J b) N, fun x ↦ abs_sub_binaryTrunc_le (h x) N⟩

/-- Order preservation under $N$-bit binary round-off truncation of couplings and external
fields. -/
theorem order_preservation_binaryTrunc [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : G.edgeSet → ℝ) (h : V → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : (2 : ℝ)⁻¹ ^ N * (graphSizeParam G : ℝ) ≤
      (1 / 2 : ℝ) * ε * Real.sqrt (couplingsEnergy G J h))
    {σ τ : V → Bool}
    (hord :
      isingEnergy G (fun b ↦ binaryTrunc (J b) N) (fun x ↦ binaryTrunc (h x) N) τ ≤
        isingEnergy G (fun b ↦ binaryTrunc (J b) N) (fun x ↦ binaryTrunc (h x) N) σ) :
    isingEnergy G J h σ ≥ isingEnergy G J h τ - ε * totalMargin (isingEnergy G J h) :=
  order_preservation_nonneg G hε (by positivity) (isPerturbedWithin_binaryTrunc G J h N) hcond hord

end PerturbationAndOrderPreservation

section NonVacuity

/-- Intended-domain non-vacuity sanity check for `order_preservation` on the triangle graph $K_3$
with nonzero couplings, non-constant external fields, a nontrivial perturbation, and distinct
configurations. -/
theorem triangle_order_preservation_sanity :
    let G : SimpleGraph (Fin 3) := ⊤
    let J : G.edgeSet → ℝ := fun _ ↦ 1
    let h : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else 1
    let J' : G.edgeSet → ℝ := fun _ ↦ 3 / 4
    let h' : Fin 3 → ℝ := fun i ↦ h i - 1 / 4
    let δ : ℝ := 1 / 4
    let ε : ℝ := 1
    let σ : Fin 3 → Bool := fun i ↦ i ≠ 0
    let τ : Fin 3 → Bool := fun _ ↦ true
    (0 < ε) ∧
      (0 < δ * (graphSizeParam G : ℝ)) ∧
      (δ * (graphSizeParam G : ℝ) ≤ (1 / 2 : ℝ) * ε * Real.sqrt (couplingsEnergy G J h)) ∧
      IsPerturbedWithin G δ J J' h h' ∧
      (isingEnergy G J' h' τ ≤ isingEnergy G J' h' σ) ∧
      (isingEnergy G J h σ ≥ isingEnergy G J h τ - ε * totalMargin (isingEnergy G J h)) := by
  intro G J h J' h' δ ε σ τ
  have hkG : graphSizeParam G = 6 := by rw [graphSizeParam_def]; decide
  have hcardE : Fintype.card G.edgeSet = 3 := by decide
  have hvH : couplingsEnergy G J h = 9 := by
    rw [couplingsEnergy_def]
    have hJsum : ∑ b : G.edgeSet, J b ^ 2 = 3 := by
      simp [J, hcardE]
    have hhsum : ∑ x : Fin 3, h x ^ 2 = 6 := by
      rw [Fin.sum_univ_three]
      norm_num [h]
    linarith
  have hsqrt : Real.sqrt (couplingsEnergy G J h) = 3 := by
    rw [hvH, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε : 0 < ε := by norm_num [ε]
  have hδ_pos : 0 < δ * (graphSizeParam G : ℝ) := by
    rw [hkG]
    norm_num [δ]
  have hcond :
      δ * (graphSizeParam G : ℝ) ≤ (1 / 2 : ℝ) * ε * Real.sqrt (couplingsEnergy G J h) := by
    rw [hkG, hsqrt]
    norm_num [δ, ε]
  have hpert : IsPerturbedWithin G δ J J' h h' := by
    rw [isPerturbedWithin_iff]
    refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
    · norm_num [J, J', δ]
    · simp only [h', sub_sub_cancel]
      norm_num [δ]
  have hord : isingEnergy G J' h' τ ≤ isingEnergy G J' h' σ := by
    rw [isingEnergy_def, isingEnergy_def]
    have hE_le : ∑ b : G.edgeSet, J' b * edgeSpinProd σ b.1 ≤
        ∑ b : G.edgeSet, J' b * edgeSpinProd τ b.1 := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hτ1 : edgeSpinProd τ b.1 = 1 := by
        obtain ⟨e, _⟩ := b
        induction e using Sym2.ind with
        | _ x y => simp [edgeSpinProd_mk, τ]
      rw [hτ1]
      rcases edgeSpinProd_eq_one_or_neg_one σ b.1 with hs | hs <;> norm_num [J', hs]
    have hV_le : ∑ x : Fin 3, h' x * isingSpin (σ x) ≤ ∑ x : Fin 3, h' x * isingSpin (τ x) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [h', h, σ, τ]
    linarith
  exact ⟨hε, hδ_pos, hcond, hpert, hord,
    order_preservation G hε hδ_pos hcond hpert hord⟩

end NonVacuity

end Papers.arxiv_2105_00449
