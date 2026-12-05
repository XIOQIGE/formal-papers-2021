module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Variable Reduction
   For Quadratic Unconstrained Binary Optimization", arXiv:2105.07032,
   https://arxiv.org/abs/2105.07032. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07032.QuboBridges
public import Papers.arxiv_2105_07032.SlackEncoding

/-!
# Equality-Constraint and Multi-Constraint Penalized QUBO Equivalence (`arXiv:2105.07032v1`)

This module formalizes the exact penalty equivalence for linear equality constraints (single-row
and multi-row) and the multi-constraint padded and $\rho$-scaled penalized QUBO theory from Verma
and Lewis, *Variable Reduction For Quadratic Unconstrained Binary Optimization*
(`arXiv:2105.07032v1`, `ReducedSlacksv8.tex`, Section 1, line 131, and Section 2, lines 142, 173,
and 179), proved entirely under standard Lean axioms:

1. **Equality-constraint penalty equivalence** (`eqFeasibleSet`, `penalizedEqQubo`,
   `penalizedEqQubo_exact_equivalence`, `multiEqFeasibleSet`, `multiPenalizedEqQubo`,
   `multiPenalizedEqQubo_exact_equivalence`): for `quboSpread Q < M`, minimizing
   $x^\top Q x + M (a^\top x - b)^2$ or $x^\top Q x + M \sum_i ((A x)_i - b_i)^2$ over
   $x \in \{0, 1\}^n$ is exact for constrained QUBO optimality over the equality feasible set
   (whenever the feasible set is nonempty for the converse).
2. **Multi-constraint padded penalized QUBO and $\rho$-scaling** (`multiPaddedPenalizedQubo`,
   `multiPaddedPenalizedTransformedQubo`, `multiPaddedPenalizedQubo_exact_equivalence`,
   `multiPaddedPenalizedTransformedQubo_eq_scaled_base`,
   `exists_zero_multiTransformed_penalty_iff`, `multiPenalizedTransformedQubo_opt_of_dvd`):
   exact penalty threshold equivalence for $A x \le b$ with $A \ge 0$, quadratic penalty rescaling
   under $M' = \rho^2 M$, divisibility characterization of zero multi-row scaled penalty, and exact
   optimality transfer when $\rho \mid (A x^*)_i$ for every row $i$.
3. **Concrete non-vacuity witnesses** (`example_multiEq_penalized_opt_witness`,
   `example_multiConstraint_penalized_opt_witness`): explicit 2-row, 3-variable binary instances
   with indefinite symmetric QUBO objectives exercising `multiPenalizedEqQubo_exact_equivalence` and
   `multiPenalizedTransformedQubo_opt_of_dvd`.
-/

public section

open Set Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2105_07032

/-! ### Internal Helpers -/

section PrivateHelpers

private lemma one_le_sq_of_eq_int_cast {r : ℝ} {k : ℤ} (h : r = (k : ℝ)) (hne : r ≠ 0) :
    (1 : ℝ) ≤ r ^ 2 := by
  have hk : k ≠ 0 := fun hk0 ↦ hne (by rw [h, hk0, Int.cast_zero])
  have hsq_int : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk, sq_abs k]
  rw [h]
  exact_mod_cast hsq_int

private lemma sq_le_sum_sq {m : Type*} [Fintype m] (f : m → ℝ) (i₀ : m) :
    (f i₀) ^ 2 ≤ ∑ i : m, (f i) ^ 2 :=
  Finset.single_le_sum (f := fun i ↦ (f i) ^ 2) (fun i _ ↦ sq_nonneg (f i)) (Finset.mem_univ i₀)

private lemma sum_sq_eq_zero_of_forall {m : Type*} [Fintype m] {f : m → ℝ}
    (h : ∀ i : m, f i = 0) : ∑ i : m, (f i) ^ 2 = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by simp [h i]

private lemma quboObj_lt_add_mul_of_one_le {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    {M p : ℝ} (hM : quboSpread Q < M) (hp : 1 ≤ p) {x₀ x : n → ℝ}
    (hx₀ : UnitCommitment.IsBinaryVec x₀) (hx : UnitCommitment.IsBinaryVec x) :
    Optimization.Qubo.quboObj Q 0 0 x₀ < Optimization.Qubo.quboObj Q 0 0 x + M * p := by
  have hM_pos : 0 < M := lt_of_le_of_lt (quboSpread_nonneg Q) hM
  have hdiff := quboObj_sub_le_quboSpread Q hx₀ hx
  nlinarith

private lemma one_le_eq_residual_sq {n : Type*} [Fintype n] (a : n → ℤ) (b : ℤ) {x : n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hne : intLinForm a x - (b : ℝ) ≠ 0) :
    (1 : ℝ) ≤ (intLinForm a x - (b : ℝ)) ^ 2 :=
  one_le_sq_of_eq_int_cast (k := linFormInt a x - b)
    (by simp only [intLinForm_eq_linFormInt a hx, Int.cast_sub]) hne

private lemma one_le_row_base_residual_sq {n : Type*} [Fintype n] (a : n → ℤ) (b : ℕ)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    {s : Fin (minSlackVars b) → ℝ} (hs : UnitCommitment.IsBinaryVec s)
    (hne : intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s ≠ 0) :
    (1 : ℝ) ≤ (intLinForm a x +
      (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_binaryAncillaVal hs
  exact one_le_sq_of_eq_int_cast (k := linFormInt a x + (slackPadding b : ℤ) - (N : ℤ))
    (by simp only [intLinForm_eq_linFormInt a hx, hN, Int.cast_sub, Int.cast_add,
      Int.cast_natCast]) hne

private lemma one_le_row_scaled_residual_sq {n : Type*} [Fintype n] (a : n → ℤ) (ρ : ℕ) (c' : ℤ)
    {m' : ℕ} {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    {s' : Fin m' → ℝ} (hs' : UnitCommitment.IsBinaryVec s')
    (hne : intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
      (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' ≠ 0) :
    (1 : ℝ) ≤ (intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
      (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_binaryAncillaVal hs'
  exact one_le_sq_of_eq_int_cast (k := linFormInt a x + (ρ : ℤ) * (c' - (N : ℤ)))
    (by
      simp only [intLinForm_eq_linFormInt a hx, hN, Int.cast_add, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast]
      ring) hne

private lemma scaled_row_residual_mul_rho {n : Type*} [Fintype n] (a : n → ℤ) {ρ : ℕ}
    (hρ : 0 < ρ) (c' : ℝ) {m' : ℕ} (x : n → ℝ) (s' : Fin m' → ℝ) :
    (intLinForm a x / (ρ : ℝ) + c' - Optimization.Qubo.binaryAncillaVal s') * (ρ : ℝ) =
      intLinForm a x + (ρ : ℝ) * c' - (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  field_simp [hρ_ne]

private lemma exists_zero_row_base_penalty_iff {n : Type*} [Fintype n] {a : n → ℤ}
    (ha : ∀ j, 0 ≤ a j) (b : ℕ) {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    (∃ s : Fin (minSlackVars b) → ℝ,
      UnitCommitment.IsBinaryVec s ∧
        intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s = 0) ↔
      linFormInt a x ≤ (b : ℤ) := by
  have hv_toNat : ((linFormInt a x).toNat : ℤ) = linFormInt a x :=
    Int.toNat_of_nonneg (linFormInt_nonneg ha x)
  have hcast_v : (((linFormInt a x).toNat : ℕ) : ℝ) = intLinForm a x := by
    rw [← Int.cast_natCast, hv_toNat, intLinForm_eq_linFormInt a hx]
  constructor
  · rintro ⟨s, hs, hzero⟩
    have hnat_le : (linFormInt a x).toNat ≤ b :=
      (le_iff_exists_padded_binaryAncilla (linFormInt a x).toNat b).mpr
        ⟨s, hs, by rw [hcast_v]; linarith⟩
    exact hv_toNat ▸ Int.ofNat_le.mpr hnat_le
  · intro hle
    have hnat_le : (linFormInt a x).toNat ≤ b := Int.ofNat_le.mp (hv_toNat.symm ▸ hle)
    obtain ⟨s, hs, heq⟩ :=
      (le_iff_exists_padded_binaryAncilla (linFormInt a x).toNat b).mp hnat_le
    exact ⟨s, hs, by rw [← hcast_v]; linarith⟩

private lemma exists_zero_row_transformed_penalty_iff {n : Type*} [Fintype n] {a : n → ℤ}
    (ha : ∀ j, 0 ≤ a j) (b : ℕ) {ρ : ℕ} (hρ : 0 < ρ) {x : n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    (∃ s' : Fin (minSlackVars (b / ρ)) → ℝ,
      UnitCommitment.IsBinaryVec s' ∧
        intLinForm a x / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal s' = 0) ↔
      linFormInt a x ≤ (b : ℤ) ∧ ((ρ : ℤ) ∣ linFormInt a x) := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  have hv_nonneg : 0 ≤ linFormInt a x := linFormInt_nonneg ha x
  have hv_toNat : ((linFormInt a x).toNat : ℤ) = linFormInt a x := Int.toNat_of_nonneg hv_nonneg
  constructor
  · rintro ⟨s', hs', hzero⟩
    obtain ⟨N, hN⟩ := exists_nat_binaryAncillaVal hs'
    have hmul :
        intLinForm a x + (ρ : ℝ) * (slackPadding (b / ρ) : ℝ) -
          (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' = 0 := by
      rw [← scaled_row_residual_mul_rho a hρ (slackPadding (b / ρ) : ℝ) x s', hzero, zero_mul]
    have hint : linFormInt a x = (ρ : ℤ) * ((N : ℤ) - (slackPadding (b / ρ) : ℤ)) := by
      have hcast : (linFormInt a x : ℝ) =
          (ρ : ℝ) * (((N : ℤ) - (slackPadding (b / ρ) : ℤ) : ℤ) : ℝ) := by
        rw [← intLinForm_eq_linFormInt a hx]; rw [hN] at hmul
        simp only [Int.cast_sub, Int.cast_natCast]; linarith
      exact_mod_cast hcast
    have hdvd : (ρ : ℤ) ∣ linFormInt a x := ⟨(N : ℤ) - (slackPadding (b / ρ) : ℤ), hint⟩
    have hdvd_nat : ρ ∣ (linFormInt a x).toNat := Int.ofNat_dvd.mp (hv_toNat.symm ▸ hdvd)
    have hpad_le : slackPadding (b / ρ) ≤ N := by
      have := nonneg_of_mul_nonneg_right (hint ▸ hv_nonneg) (Int.natCast_pos.mpr hρ)
      omega
    have hdiv_eq : (linFormInt a x).toNat / ρ + slackPadding (b / ρ) = N := by
      have hnat_mul : (linFormInt a x).toNat = ρ * (N - slackPadding (b / ρ)) := by
        apply Int.ofNat.inj
        change ((linFormInt a x).toNat : ℤ) = ((ρ * (N - slackPadding (b / ρ)) : ℕ) : ℤ)
        rw [hv_toNat, hint, Nat.cast_mul, Int.ofNat_sub hpad_le]
      rw [hnat_mul, Nat.mul_div_cancel_left _ hρ]; omega
    have hdiv_le : (linFormInt a x).toNat / ρ ≤ b / ρ :=
      (le_iff_exists_padded_binaryAncilla ((linFormInt a x).toNat / ρ) (b / ρ)).mpr
        ⟨s', hs', by rw [hN, ← hdiv_eq, Nat.cast_add]⟩
    have hnat_le : (linFormInt a x).toNat ≤ b :=
      calc (linFormInt a x).toNat = ρ * ((linFormInt a x).toNat / ρ) :=
            (Nat.mul_div_cancel' hdvd_nat).symm
        _ ≤ ρ * (b / ρ) := Nat.mul_le_mul_left ρ hdiv_le
        _ ≤ b := Nat.mul_div_le b ρ
    exact ⟨hv_toNat ▸ Int.ofNat_le.mpr hnat_le, hdvd⟩
  · rintro ⟨hle, hdvd⟩
    have hdvd_nat : ρ ∣ (linFormInt a x).toNat := Int.ofNat_dvd.mp (hv_toNat.symm ▸ hdvd)
    have hdiv_le : (linFormInt a x).toNat / ρ ≤ b / ρ :=
      Nat.div_le_div_right (Int.ofNat_le.mp (hv_toNat.symm ▸ hle))
    obtain ⟨s', hs', heq⟩ :=
      (le_iff_exists_padded_binaryAncilla ((linFormInt a x).toNat / ρ) (b / ρ)).mp hdiv_le
    have hlin_div : intLinForm a x / (ρ : ℝ) = (((linFormInt a x).toNat / ρ : ℕ) : ℝ) := by
      have hcast : intLinForm a x = (((linFormInt a x).toNat : ℕ) : ℝ) := by
        rw [intLinForm_eq_linFormInt a hx, ← Int.cast_natCast, hv_toNat]
      rw [hcast]
      nth_rw 1 [← Nat.mul_div_cancel' hdvd_nat]
      rw [Nat.cast_mul, mul_div_cancel_left₀ _ hρ_ne]
    exact ⟨s', hs', by rw [hlin_div]; linarith⟩

private lemma zero_mem_multiBaseFeasibleSet_nat {m n : Type*} [Fintype n] (A : Matrix m n ℤ)
    (b : m → ℕ) : (0 : n → ℝ) ∈ multiBaseFeasibleSet A (fun i ↦ (b i : ℤ)) := by
  rw [mem_multiBaseFeasibleSet_iff]
  refine ⟨UnitCommitment.isBinaryVec_zero, fun i ↦ ?_⟩
  simp [Nat.cast_nonneg]

private lemma exists_zero_multiBase_penalty_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ}
    (ha : ∀ i j, 0 ≤ A i j) (b : m → ℕ) {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    (∃ s : (i : m) → Fin (minSlackVars (b i)) → ℝ,
      (∀ i : m, UnitCommitment.IsBinaryVec (s i)) ∧
      ∀ i : m,
        intLinForm (A i) x + (slackPadding (b i) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (s i) = 0) ↔
      x ∈ multiBaseFeasibleSet A (fun i ↦ (b i : ℤ)) := by
  rw [mem_multiBaseFeasibleSet_iff_linFormInt]
  constructor
  · rintro ⟨s, hs, hzero⟩
    exact ⟨hx, fun i ↦ (exists_zero_row_base_penalty_iff (ha i) (b i) hx).mp ⟨s i, hs i, hzero i⟩⟩
  · rintro ⟨_, hle⟩
    have hex : ∀ i : m, ∃ si : Fin (minSlackVars (b i)) → ℝ,
        UnitCommitment.IsBinaryVec si ∧
          intLinForm (A i) x + (slackPadding (b i) : ℝ) -
            Optimization.Qubo.binaryAncillaVal si = 0 :=
      fun i ↦ (exists_zero_row_base_penalty_iff (ha i) (b i) hx).mpr (hle i)
    exact ⟨fun i ↦ Classical.choose (hex i),
      fun i ↦ (Classical.choose_spec (hex i)).1,
      fun i ↦ (Classical.choose_spec (hex i)).2⟩

end PrivateHelpers

/-! ### Equality-Constraint Penalty Equivalence -/

section EqualityPenalty

variable {m n : Type*} [Fintype n]

/-- Equality-constrained binary feasible set `{x ∈ {0,1}^n | aᵀ x = b}`. -/
def eqFeasibleSet (a : n → ℤ) (b : ℤ) : Set (n → ℝ) :=
  {x | UnitCommitment.IsBinaryVec x ∧ intLinForm a x = (b : ℝ)}

/-- Definitional unfolding lemma for `eqFeasibleSet`. -/
lemma eqFeasibleSet_def (a : n → ℤ) (b : ℤ) :
    eqFeasibleSet a b = {x | UnitCommitment.IsBinaryVec x ∧ intLinForm a x = (b : ℝ)} := by
  unfold eqFeasibleSet; rfl

/-- Membership characterization for `eqFeasibleSet`. -/
@[simp, grind =]
lemma mem_eqFeasibleSet_iff {a : n → ℤ} {b : ℤ} {x : n → ℝ} :
    x ∈ eqFeasibleSet a b ↔ UnitCommitment.IsBinaryVec x ∧ intLinForm a x = (b : ℝ) := by
  unfold eqFeasibleSet; rfl

/-- Equality-penalized QUBO objective `xᵀ Q x + M (aᵀ x - b)^2`. -/
def penalizedEqQubo (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℤ) (M : ℝ) (x : n → ℝ) : ℝ :=
  Optimization.Qubo.quboObj Q 0 0 x + M * (intLinForm a x - (b : ℝ)) ^ 2

/-- Definitional unfolding lemma for `penalizedEqQubo`. -/
lemma penalizedEqQubo_def (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℤ) (M : ℝ) (x : n → ℝ) :
    penalizedEqQubo Q a b M x =
      Optimization.Qubo.quboObj Q 0 0 x + M * (intLinForm a x - (b : ℝ)) ^ 2 := by
  unfold penalizedEqQubo; rfl

/-- Evaluation lemma for `penalizedEqQubo`. -/
@[simp, grind =]
lemma penalizedEqQubo_apply (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℤ) (M : ℝ) (x : n → ℝ) :
    penalizedEqQubo Q a b M x =
      Optimization.Qubo.quboObj Q 0 0 x + M * (intLinForm a x - (b : ℝ)) ^ 2 := by
  unfold penalizedEqQubo; rfl

/-- Exact penalty equivalence for a single integer linear equality constraint: whenever
`quboSpread Q < M`, constrained minimizers on `eqFeasibleSet a b` are unconstrained binary
minimizers of `penalizedEqQubo Q a b M`, and conversely when `eqFeasibleSet a b` is nonempty. -/
theorem penalizedEqQubo_exact_equivalence (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℤ) {M : ℝ}
    (hM : quboSpread Q < M) :
    (∀ xStar : n → ℝ, IsConstrainedOptimal Q (eqFeasibleSet a b) xStar →
      ∀ x : n → ℝ, UnitCommitment.IsBinaryVec x →
        penalizedEqQubo Q a b M xStar ≤ penalizedEqQubo Q a b M x) ∧
    ((eqFeasibleSet a b).Nonempty →
      ∀ xHat : n → ℝ, UnitCommitment.IsBinaryVec xHat →
        (∀ x : n → ℝ, UnitCommitment.IsBinaryVec x →
          penalizedEqQubo Q a b M xHat ≤ penalizedEqQubo Q a b M x) →
        IsConstrainedOptimal Q (eqFeasibleSet a b) xHat) := by
  have hlt : ∀ {x₀ x : n → ℝ}, UnitCommitment.IsBinaryVec x₀ → UnitCommitment.IsBinaryVec x →
      intLinForm a x - (b : ℝ) ≠ 0 →
      Optimization.Qubo.quboObj Q 0 0 x₀ < penalizedEqQubo Q a b M x := fun hx₀ hx hne ↦
    quboObj_lt_add_mul_of_one_le Q hM (one_le_eq_residual_sq a b hx hne) hx₀ hx
  constructor
  · intro xStar hxStar x hx
    rcases isConstrainedOptimal_iff.mp hxStar with ⟨hxStar_mem, hxStar_min⟩
    rcases mem_eqFeasibleSet_iff.mp hxStar_mem with ⟨hxStar_bin, hxStar_eq⟩
    rw [penalizedEqQubo_apply, hxStar_eq, sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
    by_cases hres : intLinForm a x - (b : ℝ) = 0
    · rw [penalizedEqQubo_apply, hres, zero_pow two_ne_zero, mul_zero, add_zero]
      exact hxStar_min x (mem_eqFeasibleSet_iff.mpr ⟨hx, sub_eq_zero.mp hres⟩)
    · exact le_of_lt (hlt hxStar_bin hx hres)
  · rintro ⟨x₀, hx₀⟩ xHat hxHat hmin
    rcases mem_eqFeasibleSet_iff.mp hx₀ with ⟨hx₀_bin, hx₀_eq⟩
    have hval₀ : penalizedEqQubo Q a b M x₀ = Optimization.Qubo.quboObj Q 0 0 x₀ := by
      rw [penalizedEqQubo_apply, hx₀_eq]
      ring
    have hresHat : intLinForm a xHat - (b : ℝ) = 0 := by
      by_contra hne
      linarith [hlt hx₀_bin hxHat hne, hmin x₀ hx₀_bin]
    refine isConstrainedOptimal_iff.mpr
      ⟨mem_eqFeasibleSet_iff.mpr ⟨hxHat, sub_eq_zero.mp hresHat⟩, fun x hx ↦ ?_⟩
    rcases mem_eqFeasibleSet_iff.mp hx with ⟨hx_bin, hx_eq⟩
    have hle := hmin x hx_bin
    simp only [penalizedEqQubo_apply, hresHat, hx_eq, sub_self, zero_pow two_ne_zero, mul_zero,
      add_zero] at hle
    exact hle

/-- Multi-row equality-constrained binary feasible set `{x ∈ {0,1}^n | ∀ i, (A x)_i = b_i}`. -/
def multiEqFeasibleSet (A : Matrix m n ℤ) (b : m → ℤ) : Set (n → ℝ) :=
  {x | UnitCommitment.IsBinaryVec x ∧ ∀ i : m, multiIntLinForm A x i = (b i : ℝ)}

/-- Definitional unfolding lemma for `multiEqFeasibleSet`. -/
lemma multiEqFeasibleSet_def (A : Matrix m n ℤ) (b : m → ℤ) :
    multiEqFeasibleSet A b =
      {x | UnitCommitment.IsBinaryVec x ∧ ∀ i : m, multiIntLinForm A x i = (b i : ℝ)} := by
  unfold multiEqFeasibleSet; rfl

/-- Membership characterization for `multiEqFeasibleSet`. -/
@[simp, grind =]
lemma mem_multiEqFeasibleSet_iff {A : Matrix m n ℤ} {b : m → ℤ} {x : n → ℝ} :
    x ∈ multiEqFeasibleSet A b ↔
      UnitCommitment.IsBinaryVec x ∧ ∀ i : m, multiIntLinForm A x i = (b i : ℝ) := by
  unfold multiEqFeasibleSet; rfl

/-- Multi-row equality-penalized QUBO objective `xᵀ Q x + M * ∑ i, ((A x)_i - b_i)^2`. -/
def multiPenalizedEqQubo [Fintype m] (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℤ) (M : ℝ)
    (x : n → ℝ) : ℝ :=
  Optimization.Qubo.quboObj Q 0 0 x + M * ∑ i : m, (multiIntLinForm A x i - (b i : ℝ)) ^ 2

/-- Definitional unfolding lemma for `multiPenalizedEqQubo`. -/
lemma multiPenalizedEqQubo_def [Fintype m] (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℤ)
    (M : ℝ) (x : n → ℝ) :
    multiPenalizedEqQubo Q A b M x =
      Optimization.Qubo.quboObj Q 0 0 x + M * ∑ i : m, (multiIntLinForm A x i - (b i : ℝ)) ^ 2 := by
  unfold multiPenalizedEqQubo; rfl

/-- Evaluation lemma for `multiPenalizedEqQubo`. -/
@[simp, grind =]
lemma multiPenalizedEqQubo_apply [Fintype m] (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℤ)
    (M : ℝ) (x : n → ℝ) :
    multiPenalizedEqQubo Q A b M x =
      Optimization.Qubo.quboObj Q 0 0 x + M * ∑ i : m, (multiIntLinForm A x i - (b i : ℝ)) ^ 2 := by
  unfold multiPenalizedEqQubo; rfl

/-- Exact penalty equivalence for multi-row integer linear equality constraints: whenever
`quboSpread Q < M`, constrained minimizers on `multiEqFeasibleSet A b` are unconstrained binary
minimizers of `multiPenalizedEqQubo Q A b M`, and conversely when `multiEqFeasibleSet A b` is
nonempty. -/
theorem multiPenalizedEqQubo_exact_equivalence [Fintype m] (Q : Matrix n n ℝ) (A : Matrix m n ℤ)
    (b : m → ℤ) {M : ℝ} (hM : quboSpread Q < M) :
    (∀ xStar : n → ℝ, IsConstrainedOptimal Q (multiEqFeasibleSet A b) xStar →
      ∀ x : n → ℝ, UnitCommitment.IsBinaryVec x →
        multiPenalizedEqQubo Q A b M xStar ≤ multiPenalizedEqQubo Q A b M x) ∧
    ((multiEqFeasibleSet A b).Nonempty →
      ∀ xHat : n → ℝ, UnitCommitment.IsBinaryVec xHat →
        (∀ x : n → ℝ, UnitCommitment.IsBinaryVec x →
          multiPenalizedEqQubo Q A b M xHat ≤ multiPenalizedEqQubo Q A b M x) →
        IsConstrainedOptimal Q (multiEqFeasibleSet A b) xHat) := by
  have hlt : ∀ {x₀ x : n → ℝ}, UnitCommitment.IsBinaryVec x₀ → UnitCommitment.IsBinaryVec x →
      (∃ i : m, multiIntLinForm A x i - (b i : ℝ) ≠ 0) →
      Optimization.Qubo.quboObj Q 0 0 x₀ < multiPenalizedEqQubo Q A b M x := by
    rintro x₀ x hx₀ hx ⟨i₀, hi₀⟩
    have hsq : (1 : ℝ) ≤ (multiIntLinForm A x i₀ - (b i₀ : ℝ)) ^ 2 := by
      rw [multiIntLinForm_apply] at hi₀ ⊢
      exact one_le_eq_residual_sq (A i₀) (b i₀) hx hi₀
    have hp : (1 : ℝ) ≤ ∑ i : m, (multiIntLinForm A x i - (b i : ℝ)) ^ 2 :=
      hsq.trans (sq_le_sum_sq (fun i ↦ multiIntLinForm A x i - (b i : ℝ)) i₀)
    exact quboObj_lt_add_mul_of_one_le Q hM hp hx₀ hx
  constructor
  · intro xStar hxStar x hx
    rcases isConstrainedOptimal_iff.mp hxStar with ⟨hxStar_mem, hxStar_min⟩
    rcases mem_multiEqFeasibleSet_iff.mp hxStar_mem with ⟨hxStar_bin, hxStar_eq⟩
    rw [multiPenalizedEqQubo_apply,
      sum_sq_eq_zero_of_forall fun i ↦ sub_eq_zero.mpr (hxStar_eq i), mul_zero, add_zero]
    by_cases hall : ∀ i : m, multiIntLinForm A x i - (b i : ℝ) = 0
    · rw [multiPenalizedEqQubo_apply, sum_sq_eq_zero_of_forall hall, mul_zero, add_zero]
      exact hxStar_min x (mem_multiEqFeasibleSet_iff.mpr ⟨hx, fun i ↦ sub_eq_zero.mp (hall i)⟩)
    · push Not at hall
      exact le_of_lt (hlt hxStar_bin hx hall)
  · rintro ⟨x₀, hx₀⟩ xHat hxHat hmin
    rcases mem_multiEqFeasibleSet_iff.mp hx₀ with ⟨hx₀_bin, hx₀_eq⟩
    have hval₀ : multiPenalizedEqQubo Q A b M x₀ = Optimization.Qubo.quboObj Q 0 0 x₀ := by
      rw [multiPenalizedEqQubo_apply,
        sum_sq_eq_zero_of_forall fun i ↦ sub_eq_zero.mpr (hx₀_eq i), mul_zero, add_zero]
    have hallHat : ∀ i : m, multiIntLinForm A xHat i - (b i : ℝ) = 0 := by
      by_contra hnot
      push Not at hnot
      linarith [hlt hx₀_bin hxHat hnot, hmin x₀ hx₀_bin]
    refine isConstrainedOptimal_iff.mpr
      ⟨mem_multiEqFeasibleSet_iff.mpr ⟨hxHat, fun i ↦ sub_eq_zero.mp (hallHat i)⟩,
        fun x hx ↦ ?_⟩
    rcases mem_multiEqFeasibleSet_iff.mp hx with ⟨hx_bin, hx_eq⟩
    have hle := hmin x hx_bin
    rw [multiPenalizedEqQubo_apply, multiPenalizedEqQubo_apply,
      sum_sq_eq_zero_of_forall hallHat,
      sum_sq_eq_zero_of_forall fun i ↦ sub_eq_zero.mpr (hx_eq i),
      mul_zero, add_zero, add_zero] at hle
    exact hle

end EqualityPenalty

/-! ### Multi-Constraint Padded Penalized QUBO and $\rho$-Scaling -/

section MultiConstraintPaddedPenalty

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Multi-constraint padded penalized QUBO objective
`xᵀ Q x + M * ∑ i, ((A x)_i + slackPadding (b i) - D_i s_i)^2`. -/
def multiPaddedPenalizedQubo (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℕ) (M : ℝ)
    (x : n → ℝ) (s : (i : m) → Fin (minSlackVars (b i)) → ℝ) : ℝ :=
  Optimization.Qubo.quboObj Q 0 0 x +
    M * ∑ i : m,
      (intLinForm (A i) x + (slackPadding (b i) : ℝ) -
        Optimization.Qubo.binaryAncillaVal (s i)) ^ 2

/-- Definitional unfolding lemma for `multiPaddedPenalizedQubo`. -/
lemma multiPaddedPenalizedQubo_def (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℕ) (M : ℝ)
    (x : n → ℝ) (s : (i : m) → Fin (minSlackVars (b i)) → ℝ) :
    multiPaddedPenalizedQubo Q A b M x s =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * ∑ i : m,
          (intLinForm (A i) x + (slackPadding (b i) : ℝ) -
            Optimization.Qubo.binaryAncillaVal (s i)) ^ 2 := by
  unfold multiPaddedPenalizedQubo; rfl

/-- Evaluation lemma for `multiPaddedPenalizedQubo`. -/
@[simp, grind =]
lemma multiPaddedPenalizedQubo_apply (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℕ) (M : ℝ)
    (x : n → ℝ) (s : (i : m) → Fin (minSlackVars (b i)) → ℝ) :
    multiPaddedPenalizedQubo Q A b M x s =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * ∑ i : m,
          (intLinForm (A i) x + (slackPadding (b i) : ℝ) -
            Optimization.Qubo.binaryAncillaVal (s i)) ^ 2 := by
  unfold multiPaddedPenalizedQubo; rfl

/-- Multi-constraint $\rho$-scaled padded penalized QUBO objective
`xᵀ Q x + M' * ∑ i, ((A x)_i / ρ + slackPadding (b i / ρ) - D'_i s'_i)^2`. -/
noncomputable def multiPaddedPenalizedTransformedQubo (Q : Matrix n n ℝ) (A : Matrix m n ℤ)
    (b : m → ℕ) (ρ : ℕ) (M : ℝ) (x : n → ℝ)
    (s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ) : ℝ :=
  Optimization.Qubo.quboObj Q 0 0 x +
    transformedPenaltyWeight ρ M * ∑ i : m,
      (intLinForm (A i) x / (ρ : ℝ) + (slackPadding (b i / ρ) : ℝ) -
        Optimization.Qubo.binaryAncillaVal (s' i)) ^ 2

/-- Definitional unfolding lemma for `multiPaddedPenalizedTransformedQubo`. -/
lemma multiPaddedPenalizedTransformedQubo_def (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℕ)
    (ρ : ℕ) (M : ℝ) (x : n → ℝ) (s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ) :
    multiPaddedPenalizedTransformedQubo Q A b ρ M x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        transformedPenaltyWeight ρ M * ∑ i : m,
          (intLinForm (A i) x / (ρ : ℝ) + (slackPadding (b i / ρ) : ℝ) -
            Optimization.Qubo.binaryAncillaVal (s' i)) ^ 2 := by
  unfold multiPaddedPenalizedTransformedQubo; rfl

/-- Evaluation lemma for `multiPaddedPenalizedTransformedQubo`. -/
@[simp, grind =]
lemma multiPaddedPenalizedTransformedQubo_apply (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℕ)
    (ρ : ℕ) (M : ℝ) (x : n → ℝ) (s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ) :
    multiPaddedPenalizedTransformedQubo Q A b ρ M x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        transformedPenaltyWeight ρ M * ∑ i : m,
          (intLinForm (A i) x / (ρ : ℝ) + (slackPadding (b i / ρ) : ℝ) -
            Optimization.Qubo.binaryAncillaVal (s' i)) ^ 2 := by
  unfold multiPaddedPenalizedTransformedQubo; rfl

/-- Exact penalty equivalence for the multi-constraint padded QUBO: whenever `A ≥ 0`,
`b : m → ℕ`, and `quboSpread Q < M`, minimizing `multiPaddedPenalizedQubo Q A b M` over binary
decision and row-wise slack vectors is exact for constrained QUBO minimization over
`multiBaseFeasibleSet A (fun i ↦ (b i : ℤ))`. -/
theorem multiPaddedPenalizedQubo_exact_equivalence (Q : Matrix n n ℝ) {A : Matrix m n ℤ}
    (ha : ∀ i j, 0 ≤ A i j) (b : m → ℕ) {M : ℝ} (hM : quboSpread Q < M) :
    (∀ xStar : n → ℝ,
      IsConstrainedOptimal Q (multiBaseFeasibleSet A (fun i ↦ (b i : ℤ))) xStar →
        ∃ sStar : (i : m) → Fin (minSlackVars (b i)) → ℝ,
          (∀ i : m, UnitCommitment.IsBinaryVec (sStar i)) ∧
          ∀ x : n → ℝ, ∀ s : (i : m) → Fin (minSlackVars (b i)) → ℝ,
            UnitCommitment.IsBinaryVec x → (∀ i : m, UnitCommitment.IsBinaryVec (s i)) →
            multiPaddedPenalizedQubo Q A b M xStar sStar ≤
              multiPaddedPenalizedQubo Q A b M x s) ∧
    (∀ xHat : n → ℝ, ∀ sHat : (i : m) → Fin (minSlackVars (b i)) → ℝ,
      UnitCommitment.IsBinaryVec xHat → (∀ i : m, UnitCommitment.IsBinaryVec (sHat i)) →
      (∀ x : n → ℝ, ∀ s : (i : m) → Fin (minSlackVars (b i)) → ℝ,
        UnitCommitment.IsBinaryVec x → (∀ i : m, UnitCommitment.IsBinaryVec (s i)) →
        multiPaddedPenalizedQubo Q A b M xHat sHat ≤
          multiPaddedPenalizedQubo Q A b M x s) →
      IsConstrainedOptimal Q (multiBaseFeasibleSet A (fun i ↦ (b i : ℤ))) xHat) := by
  have hlt :
      ∀ {x₀ x : n → ℝ} {s : (i : m) → Fin (minSlackVars (b i)) → ℝ},
        UnitCommitment.IsBinaryVec x₀ → UnitCommitment.IsBinaryVec x →
        (∀ i : m, UnitCommitment.IsBinaryVec (s i)) →
        (∃ i : m, intLinForm (A i) x + (slackPadding (b i) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (s i) ≠ 0) →
        Optimization.Qubo.quboObj Q 0 0 x₀ < multiPaddedPenalizedQubo Q A b M x s := by
    rintro x₀ x s hx₀ hx hs ⟨i₀, hi₀⟩
    have hp : (1 : ℝ) ≤ ∑ i : m, (intLinForm (A i) x + (slackPadding (b i) : ℝ) -
        Optimization.Qubo.binaryAncillaVal (s i)) ^ 2 :=
      (one_le_row_base_residual_sq (A i₀) (b i₀) hx (hs i₀) hi₀).trans
        (sq_le_sum_sq (fun i ↦ intLinForm (A i) x + (slackPadding (b i) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (s i)) i₀)
    exact quboObj_lt_add_mul_of_one_le Q hM hp hx₀ hx
  constructor
  · intro xStar hxStar
    rcases isConstrainedOptimal_iff.mp hxStar with ⟨hxStar_mem, hxStar_min⟩
    obtain ⟨sStar, hsStar, hzeroStar⟩ :=
      (exists_zero_multiBase_penalty_iff ha b hxStar_mem.1).mpr hxStar_mem
    refine ⟨sStar, hsStar, fun x s hx hs ↦ ?_⟩
    rw [multiPaddedPenalizedQubo_apply, sum_sq_eq_zero_of_forall hzeroStar, mul_zero, add_zero]
    by_cases hall : ∀ i : m, intLinForm (A i) x + (slackPadding (b i) : ℝ) -
        Optimization.Qubo.binaryAncillaVal (s i) = 0
    · rw [multiPaddedPenalizedQubo_apply, sum_sq_eq_zero_of_forall hall, mul_zero, add_zero]
      exact hxStar_min x ((exists_zero_multiBase_penalty_iff ha b hx).mp ⟨s, hs, hall⟩)
    · push Not at hall
      exact le_of_lt (hlt hxStar_mem.1 hx hs hall)
  · intro xHat sHat hxHat hsHat hmin
    have hzero_mem := zero_mem_multiBaseFeasibleSet_nat A b
    obtain ⟨s₀, hs₀, hres₀⟩ := (exists_zero_multiBase_penalty_iff ha b hzero_mem.1).mpr hzero_mem
    have hval₀ : multiPaddedPenalizedQubo Q A b M 0 s₀ = Optimization.Qubo.quboObj Q 0 0 0 := by
      rw [multiPaddedPenalizedQubo_apply, sum_sq_eq_zero_of_forall hres₀, mul_zero, add_zero]
    have hallHat : ∀ i : m, intLinForm (A i) xHat + (slackPadding (b i) : ℝ) -
        Optimization.Qubo.binaryAncillaVal (sHat i) = 0 := by
      by_contra hnot
      push Not at hnot
      linarith [hlt hzero_mem.1 hxHat hsHat hnot, hmin 0 s₀ hzero_mem.1 hs₀]
    refine isConstrainedOptimal_iff.mpr
      ⟨(exists_zero_multiBase_penalty_iff ha b hxHat).mp ⟨sHat, hsHat, hallHat⟩, fun x hx ↦ ?_⟩
    obtain ⟨s, hs, hres⟩ := (exists_zero_multiBase_penalty_iff ha b hx.1).mpr hx
    have hle := hmin x s hx.1 hs
    rw [multiPaddedPenalizedQubo_apply, multiPaddedPenalizedQubo_apply,
      sum_sq_eq_zero_of_forall hallHat, sum_sq_eq_zero_of_forall hres,
      mul_zero, add_zero, add_zero] at hle
    exact hle

/-- Multi-constraint quadratic penalty rescaling identity under `M' = ρ^2 * M` for `0 < ρ`:
distributing `ρ^2` into each squared row residual restores the unscaled integer-level penalty. -/
theorem multiPaddedPenalizedTransformedQubo_eq_scaled_base (Q : Matrix n n ℝ) (A : Matrix m n ℤ)
    (b : m → ℕ) {ρ : ℕ} (hρ : 0 < ρ) (M : ℝ) (x : n → ℝ)
    (s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ) :
    multiPaddedPenalizedTransformedQubo Q A b ρ M x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * ∑ i : m,
          (intLinForm (A i) x + (ρ : ℝ) * (slackPadding (b i / ρ) : ℝ) -
            (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal (s' i)) ^ 2 := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  simp only [multiPaddedPenalizedTransformedQubo_apply, transformedPenaltyWeight_apply]
  congr 1
  rw [mul_comm ((ρ : ℝ) ^ 2) M, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hρ_ne]

/-- Zero-penalty divisibility characterization for the multi-constraint $\rho$-scaled formulation:
for `A ≥ 0`, `b : m → ℕ`, `0 < ρ`, and binary `x`, the multi-row scaled quadratic penalty vanishes
for some row-wise binary slack assignment `s'` if and only if
`x ∈ multiBaseFeasibleSet A (fun i ↦ (b i : ℤ))` and `(ρ : ℤ) ∣ linFormInt (A i) x` for all
rows `i`. -/
theorem exists_zero_multiTransformed_penalty_iff (A : Matrix m n ℤ) (ha : ∀ i j, 0 ≤ A i j)
    (b : m → ℕ) {ρ : ℕ} (hρ : 0 < ρ) {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    (∃ s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ,
      (∀ i : m, UnitCommitment.IsBinaryVec (s' i)) ∧
      ∑ i : m,
        (intLinForm (A i) x / (ρ : ℝ) + (slackPadding (b i / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (s' i)) ^ 2 = 0) ↔
      x ∈ multiBaseFeasibleSet A (fun i ↦ (b i : ℤ)) ∧
        ∀ i : m, (ρ : ℤ) ∣ linFormInt (A i) x := by
  rw [mem_multiBaseFeasibleSet_iff_linFormInt]
  constructor
  · rintro ⟨s', hs', hsum⟩
    have hrow : ∀ i : m,
        intLinForm (A i) x / (ρ : ℝ) + (slackPadding (b i / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (s' i) = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i
        (Finset.mem_univ i))
    have hboth := fun i ↦
      (exists_zero_row_transformed_penalty_iff (ha i) (b i) hρ hx).mp ⟨s' i, hs' i, hrow i⟩
    exact ⟨⟨hx, fun i ↦ (hboth i).1⟩, fun i ↦ (hboth i).2⟩
  · rintro ⟨⟨_, hle⟩, hdvd⟩
    have hex : ∀ i : m, ∃ si' : Fin (minSlackVars (b i / ρ)) → ℝ,
        UnitCommitment.IsBinaryVec si' ∧
          intLinForm (A i) x / (ρ : ℝ) + (slackPadding (b i / ρ) : ℝ) -
            Optimization.Qubo.binaryAncillaVal si' = 0 :=
      fun i ↦ (exists_zero_row_transformed_penalty_iff (ha i) (b i) hρ hx).mpr ⟨hle i, hdvd i⟩
    exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ (Classical.choose_spec (hex i)).1,
      sum_sq_eq_zero_of_forall fun i ↦ (Classical.choose_spec (hex i)).2⟩

/-- Exact penalized QUBO optimality transfer for the multi-constraint $\rho$-scaled formulation:
when `A ≥ 0`, `0 < ρ`, `quboSpread Q < M`, and a base constrained-optimal vector `xStar` satisfies
`(ρ : ℤ) ∣ linFormInt (A i) xStar` for every row `i`, there is a binary slack assignment `sStar'`
attaining `quboObj Q 0 0 xStar` and globally minimizing `multiPaddedPenalizedTransformedQubo`, and
every binary global minimizer `(xHat, sHat')` recovers a base feasible solution `xHat` with
`∀ i, (ρ : ℤ) ∣ linFormInt (A i) xHat` and `quboObj Q 0 0 xHat = quboObj Q 0 0 xStar`. -/
theorem multiPenalizedTransformedQubo_opt_of_dvd (Q : Matrix n n ℝ) {A : Matrix m n ℤ}
    (ha : ∀ i j, 0 ≤ A i j) (b : m → ℕ) {ρ : ℕ} (hρ : 0 < ρ) {M : ℝ} (hM : quboSpread Q < M)
    {xStar : n → ℝ}
    (hxStar : IsConstrainedOptimal Q (multiBaseFeasibleSet A (fun i ↦ (b i : ℤ))) xStar)
    (hρAx : ∀ i : m, (ρ : ℤ) ∣ linFormInt (A i) xStar) :
    (∃ sStar' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ,
      (∀ i : m, UnitCommitment.IsBinaryVec (sStar' i)) ∧
        multiPaddedPenalizedTransformedQubo Q A b ρ M xStar sStar' =
          Optimization.Qubo.quboObj Q 0 0 xStar ∧
        ∀ x : n → ℝ, ∀ s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ,
          UnitCommitment.IsBinaryVec x → (∀ i : m, UnitCommitment.IsBinaryVec (s' i)) →
          multiPaddedPenalizedTransformedQubo Q A b ρ M xStar sStar' ≤
            multiPaddedPenalizedTransformedQubo Q A b ρ M x s') ∧
    (∀ xHat : n → ℝ, ∀ sHat' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ,
      UnitCommitment.IsBinaryVec xHat → (∀ i : m, UnitCommitment.IsBinaryVec (sHat' i)) →
      (∀ x : n → ℝ, ∀ s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ,
        UnitCommitment.IsBinaryVec x → (∀ i : m, UnitCommitment.IsBinaryVec (s' i)) →
        multiPaddedPenalizedTransformedQubo Q A b ρ M xHat sHat' ≤
          multiPaddedPenalizedTransformedQubo Q A b ρ M x s') →
      xHat ∈ multiBaseFeasibleSet A (fun i ↦ (b i : ℤ)) ∧
        (∀ i : m, (ρ : ℤ) ∣ linFormInt (A i) xHat) ∧
        Optimization.Qubo.quboObj Q 0 0 xHat = Optimization.Qubo.quboObj Q 0 0 xStar) := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  rcases isConstrainedOptimal_iff.mp hxStar with ⟨hxStar_mem, hxStar_min⟩
  obtain ⟨sStar', hsStar', hsumStar'⟩ :=
    (exists_zero_multiTransformed_penalty_iff A ha b hρ hxStar_mem.1).mpr ⟨hxStar_mem, hρAx⟩
  have hvalStar :
      multiPaddedPenalizedTransformedQubo Q A b ρ M xStar sStar' =
        Optimization.Qubo.quboObj Q 0 0 xStar := by
    rw [multiPaddedPenalizedTransformedQubo_apply, hsumStar', mul_zero, add_zero]
  have hlt :
      ∀ {x : n → ℝ} {s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ},
        UnitCommitment.IsBinaryVec x → (∀ i : m, UnitCommitment.IsBinaryVec (s' i)) →
        (∃ i : m, intLinForm (A i) x + (ρ : ℝ) * (slackPadding (b i / ρ) : ℝ) -
          (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal (s' i) ≠ 0) →
        Optimization.Qubo.quboObj Q 0 0 xStar <
          multiPaddedPenalizedTransformedQubo Q A b ρ M x s' := by
    rintro x s' hx hs' ⟨i₀, hi₀⟩
    have hsq := one_le_row_scaled_residual_sq (A i₀) ρ (slackPadding (b i₀ / ρ) : ℤ) hx (hs' i₀)
      (by simpa only [Int.cast_natCast] using hi₀)
    simp only [Int.cast_natCast] at hsq
    have hp : (1 : ℝ) ≤ ∑ i : m, (intLinForm (A i) x + (ρ : ℝ) * (slackPadding (b i / ρ) : ℝ) -
        (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal (s' i)) ^ 2 :=
      hsq.trans (sq_le_sum_sq (fun i ↦ intLinForm (A i) x +
        (ρ : ℝ) * (slackPadding (b i / ρ) : ℝ) -
        (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal (s' i)) i₀)
    rw [multiPaddedPenalizedTransformedQubo_eq_scaled_base Q A b hρ M x s']
    exact quboObj_lt_add_mul_of_one_le Q hM hp hxStar_mem.1 hx
  have hsum_of_mul_zero :
      ∀ {x : n → ℝ} {s' : (i : m) → Fin (minSlackVars (b i / ρ)) → ℝ},
        (∀ i : m, intLinForm (A i) x + (ρ : ℝ) * (slackPadding (b i / ρ) : ℝ) -
          (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal (s' i) = 0) →
        ∑ i : m, (intLinForm (A i) x / (ρ : ℝ) + (slackPadding (b i / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (s' i)) ^ 2 = 0 := by
    intro x s' hall
    exact sum_sq_eq_zero_of_forall fun i ↦ by
      have hmul := scaled_row_residual_mul_rho (A i) hρ (slackPadding (b i / ρ) : ℝ) x (s' i)
      rw [hall i] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right hρ_ne
  refine ⟨⟨sStar', hsStar', hvalStar, fun x s' hx hs' ↦ ?_⟩,
    fun xHat sHat' hxHat hsHat' hminHat ↦ ?_⟩
  · rw [hvalStar]
    by_cases hall : ∀ i : m, intLinForm (A i) x + (ρ : ℝ) * (slackPadding (b i / ρ) : ℝ) -
        (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal (s' i) = 0
    · have hsum_zero := hsum_of_mul_zero hall
      have hx_mem :=
        ((exists_zero_multiTransformed_penalty_iff A ha b hρ hx).mp ⟨s', hs', hsum_zero⟩).1
      rw [multiPaddedPenalizedTransformedQubo_apply, hsum_zero, mul_zero, add_zero]
      exact hxStar_min x hx_mem
    · push Not at hall
      exact le_of_lt (hlt hx hs' hall)
  · have hle_star :
        multiPaddedPenalizedTransformedQubo Q A b ρ M xHat sHat' ≤
          Optimization.Qubo.quboObj Q 0 0 xStar := by
      linarith [hminHat xStar sStar' hxStar_mem.1 hsStar']
    have hallHat : ∀ i : m, intLinForm (A i) xHat + (ρ : ℝ) * (slackPadding (b i / ρ) : ℝ) -
        (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal (sHat' i) = 0 := by
      by_contra hnot
      push Not at hnot
      linarith [hlt hxHat hsHat' hnot]
    have hsumHat := hsum_of_mul_zero hallHat
    obtain ⟨hxHat_mem, hdvdHat⟩ :=
      (exists_zero_multiTransformed_penalty_iff A ha b hρ hxHat).mp ⟨sHat', hsHat', hsumHat⟩
    rw [multiPaddedPenalizedTransformedQubo_apply, hsumHat, mul_zero, add_zero] at hle_star
    exact ⟨hxHat_mem, hdvdHat, le_antisymm hle_star (hxStar_min xHat hxHat_mem)⟩

end MultiConstraintPaddedPenalty

/-! ### Concrete Non-Vacuity Witnesses -/

section MultiConstraintWitnesses

/-- Non-vacuity witness for `multiPenalizedEqQubo_exact_equivalence` on the 2-row equality system
$x_0 + x_1 = 1$, $x_1 + x_2 = 1$ with indefinite symmetric `Q` and `M = quboSpread Q + 1`:
`xStar = (0, 1, 0)` is optimal with value `-3` and globally minimizes `multiPenalizedEqQubo`. -/
theorem example_multiEq_penalized_opt_witness :
    let A : Matrix (Fin 2) (Fin 3) ℤ := ![![1, 1, 0], ![0, 1, 1]]
    let b : Fin 2 → ℤ := ![1, 1]
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => -2 | 1, 1 => -3 | 2, 2 => -2 | 0, 2 => 3 | 2, 0 => 3 | _, _ => 0
    let M : ℝ := quboSpread Q + 1
    let xStar : Fin 3 → ℝ := ![0, 1, 0]
    IsConstrainedOptimal Q (multiEqFeasibleSet A b) xStar ∧
      Optimization.Qubo.quboObj Q 0 0 xStar = -3 ∧
      ∀ x : Fin 3 → ℝ, UnitCommitment.IsBinaryVec x →
        multiPenalizedEqQubo Q A b M xStar ≤ multiPenalizedEqQubo Q A b M x := by
  intro A b Q M xStar
  have hobj : Optimization.Qubo.quboObj Q 0 0 xStar = -3 := by
    simp only [Q, xStar, Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply,
      zero_mul, add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  have hopt : IsConstrainedOptimal Q (multiEqFeasibleSet A b) xStar := by
    refine isConstrainedOptimal_iff.mpr ⟨mem_multiEqFeasibleSet_iff.mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩
    · exact (UnitCommitment.isBinaryVec_iff _).mpr fun j ↦ by fin_cases j <;> simp [xStar]
    · fin_cases i <;>
        (rw [multiIntLinForm_apply, intLinForm_apply]
         simp [A, b, xStar, Fin.sum_univ_three])
    · intro x hx
      rcases mem_multiEqFeasibleSet_iff.mp hx with ⟨hx_bin, hx_eq⟩
      have hrow0 := hx_eq 0; have hrow1 := hx_eq 1
      rw [multiIntLinForm_apply, intLinForm_apply] at hrow0 hrow1
      simp only [A, b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Int.cast_zero, Int.cast_one] at hrow0 hrow1
      rw [hobj]
      simp only [Q, Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply,
        zero_mul, add_zero, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 0 with h0 | h0 <;>
        rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 1 with h1 | h1 <;>
        rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 2 with h2 | h2 <;>
        (rw [h0, h1, h2] at hrow0 hrow1 ⊢; linarith)
  exact ⟨hopt, hobj,
    (multiPenalizedEqQubo_exact_equivalence Q A b (lt_add_one (quboSpread Q))).1 xStar hopt⟩

/-- Non-vacuity witness for `multiPenalizedTransformedQubo_opt_of_dvd` on the 2-row inequality
system $2 x_0 + 4 x_1 + 2 x_2 \le 6$, $4 x_0 + 2 x_1 + 6 x_2 \le 6$ with `ρ = 2`, indefinite
symmetric `Q`, and `M = quboSpread Q + 1`: `xStar = (1, 1, 0)` is optimal at `-7` with
`2 ∣ (A xStar)_i` and admits a binary slack minimizer `sStar'` attaining `-7`. -/
theorem example_multiConstraint_penalized_opt_witness :
    let A : Matrix (Fin 2) (Fin 3) ℤ := ![![2, 4, 2], ![4, 2, 6]]
    let b : Fin 2 → ℕ := ![6, 6]
    let ρ : ℕ := 2
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => -4 | 1, 1 => -5 | 2, 2 => -3
        | 0, 1 => 1 | 1, 0 => 1 | 0, 2 => 5 | 2, 0 => 5 | _, _ => 0
    let M : ℝ := quboSpread Q + 1
    let xStar : Fin 3 → ℝ := ![1, 1, 0]
    IsConstrainedOptimal Q (multiBaseFeasibleSet A (fun i ↦ (b i : ℤ))) xStar ∧
      (∀ i : Fin 2, ((ρ : ℕ) : ℤ) ∣ linFormInt (A i) xStar) ∧
      Optimization.Qubo.quboObj Q 0 0 xStar = -7 ∧
      ∃ sStar' : (i : Fin 2) → Fin (minSlackVars (b i / ρ)) → ℝ,
        (∀ i : Fin 2, UnitCommitment.IsBinaryVec (sStar' i)) ∧
          multiPaddedPenalizedTransformedQubo Q A b ρ M xStar sStar' = -7 ∧
          ∀ x : Fin 3 → ℝ, ∀ s' : (i : Fin 2) → Fin (minSlackVars (b i / ρ)) → ℝ,
            UnitCommitment.IsBinaryVec x → (∀ i : Fin 2, UnitCommitment.IsBinaryVec (s' i)) →
            multiPaddedPenalizedTransformedQubo Q A b ρ M xStar sStar' ≤
              multiPaddedPenalizedTransformedQubo Q A b ρ M x s' := by
  intro A b ρ Q M xStar
  have ha : ∀ (i : Fin 2) (j : Fin 3), 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hobj : Optimization.Qubo.quboObj Q 0 0 xStar = -7 := by
    simp only [Q, xStar, Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply,
      zero_mul, add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  have hdvd : ∀ i : Fin 2, ((ρ : ℕ) : ℤ) ∣ linFormInt (A i) xStar := fun i ↦ by
    fin_cases i <;> (rw [linFormInt_apply]; simp [ρ, A, xStar, Fin.sum_univ_three])
  have hopt : IsConstrainedOptimal Q (multiBaseFeasibleSet A (fun i ↦ (b i : ℤ))) xStar := by
    refine isConstrainedOptimal_iff.mpr ⟨mem_multiBaseFeasibleSet_iff.mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩
    · exact (UnitCommitment.isBinaryVec_iff _).mpr fun j ↦ by fin_cases j <;> simp [xStar]
    · fin_cases i <;>
        (rw [multiIntLinForm_apply, intLinForm_apply]
         simp only [A, b, xStar, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, Fin.isValue]; norm_num)
    · intro x hx
      rcases mem_multiBaseFeasibleSet_iff.mp hx with ⟨hx_bin, hx_le⟩
      have hrow0 := hx_le 0; have hrow1 := hx_le 1
      rw [multiIntLinForm_apply, intLinForm_apply] at hrow0 hrow1
      simp only [A, b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Int.cast_ofNat, Nat.cast_ofNat] at hrow0 hrow1
      rw [hobj]
      simp only [Q, Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply,
        zero_mul, add_zero, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 0 with h0 | h0 <;>
        rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 1 with h1 | h1 <;>
        rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 2 with h2 | h2 <;>
        (rw [h0, h1, h2] at hrow0 hrow1 ⊢; linarith)
  obtain ⟨⟨sStar', hsStar', hval, hmin⟩, _⟩ :=
    multiPenalizedTransformedQubo_opt_of_dvd Q ha b (by decide) (lt_add_one (quboSpread Q))
      hopt hdvd
  exact ⟨hopt, hdvd, hobj, sStar', hsStar', hval.trans hobj, hmin⟩

end MultiConstraintWitnesses

end Papers.arxiv_2105_07032
