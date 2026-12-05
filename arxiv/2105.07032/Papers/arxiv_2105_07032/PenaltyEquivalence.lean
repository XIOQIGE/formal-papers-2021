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
# Exact Penalty Thresholds and Scaled Penalty Equivalence (`arXiv:2105.07032v1`)

This module formalizes the exact penalty threshold theorem for the base padded QUBO formulation
and the penalty scaling and optimality transfer properties of the $\rho$-scaled slack-variable
reduction in Verma and Lewis, *Variable Reduction For Quadratic Unconstrained Binary Optimization*
(`arXiv:2105.07032v1`, Section 1, lines 131–136, and Section 2, lines 163, 173, and 179):

1. **Exact penalty equivalence for the base padded QUBO**
   (`paddedPenalizedQubo_exact_equivalence`, `isQUBOMinSol_augmentedQuboMatrix_iff`):
   When $M > \mathrm{quboSpread}(Q)$, minimizing the padded quadratic penalty objective
   $x^\top Q x + M (a^\top x + c - D s)^2$ over $(x, s) \in \{0,1\}^n \times \{0,1\}^m$ is
   exact for constrained QUBO optimality over $\{x \in \{0,1\}^n \mid a^\top x \le b\}$, and
   matches unconstrained minimization of the $(n + m) \times (n + m)$ matrix
   `augmentedQuboMatrix`.
2. **Penalty coefficient adjustment $M' = \rho^2 M$**
   (`penalizedTransformedQubo_eq_scaled_base`, `paddedPenalizedTransformedQubo_eq_scaled_base`):
   Multiplying the penalty weight by $\rho^2$ restores the exact magnitude of the unscaled
   quadratic penalty term on both unpadded and padded objectives.
3. **Divisibility characterization of zero residual penalty**
   (`exists_zero_transformed_penalty_iff`, `positive_transformed_penalty_of_not_dvd`):
   For a binary vector $x \in \{0,1\}^n$ with $0 \le a$, $0 \le b$, and $\rho > 0$, the padded
   scaled penalty with $m' = \mathrm{minSlackVars}(\lfloor b / \rho \rfloor)$ and
   $c' = \mathrm{slackPadding}(\lfloor b / \rho \rfloor)$ vanishes for some binary slack vector
   $s' \in \{0,1\}^{m'}$ if and only if $x \in \mathrm{baseFeasibleSet}(a, b)$ and
   $\rho \mid a^\top x$; whenever $\rho \nmid a^\top x$, every binary slack assignment incurs
   residual penalty at least $M$.
4. **Optimality transfer under $\rho \mid a^\top x^*$** (`penalizedTransformedQubo_opt_of_dvd`,
   `isQUBOMinSol_augmentedTransformedQuboMatrix_iff`):
   When $M > \mathrm{quboSpread}(Q)$, $0 \le a$, $\rho > 0$, and a constrained optimal solution
   $x^*$ of the base problem satisfies $\rho \mid a^\top x^*$, the padded scaled penalized QUBO
   (and its $(n + m') \times (n + m')$ matrix `augmentedTransformedQuboMatrix`) attains the exact
   base optimal value $x^{*\top} Q x^*$ and every global minimizer $(\hat{x}, \hat{s}')$ recovers
   a base feasible solution $\hat{x}$ with $\rho \mid a^\top \hat{x}$ and
   $\hat{x}^\top Q \hat{x} = x^{*\top} Q x^*$.

## Main declarations

- `Papers.arxiv_2105_07032.paddedPenalizedQubo_exact_equivalence`: exact penalty threshold
  equivalence between constrained QUBO optimality on `baseFeasibleSet a b` and unconstrained
  binary minimization of `paddedPenalizedQubo Q a b M` for `quboSpread Q < M`.
- `Papers.arxiv_2105_07032.isQUBOMinSol_augmentedQuboMatrix_iff`: characterization of
  unconstrained QUBO minimizers of `augmentedQuboMatrix` via `Optimization.Qubo.IsQUBOMinSol`.
- `Papers.arxiv_2105_07032.penalizedTransformedQubo_eq_scaled_base` and
  `Papers.arxiv_2105_07032.paddedPenalizedTransformedQubo_eq_scaled_base`: quadratic penalty
  scaling identities under $M' = \rho^2 M$.
- `Papers.arxiv_2105_07032.exists_zero_transformed_penalty_iff` and
  `Papers.arxiv_2105_07032.positive_transformed_penalty_of_not_dvd`: divisibility criterion for
  zero scaled penalty and uniform lower bound $M$ on non-divisible residual penalties.
- `Papers.arxiv_2105_07032.penalizedTransformedQubo_opt_of_dvd` and
  `Papers.arxiv_2105_07032.isQUBOMinSol_augmentedTransformedQuboMatrix_iff`: exact penalized QUBO
  and augmented transformed QUBO matrix optimality transfer when $\rho \mid a^\top x^*$.
-/

public section

open Set Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2105_07032

/-! ### Internal Helpers for Binary Vectors and Integer Residuals -/

section PrivateHelpers

private lemma isBinaryVec_sum_iff {α β : Type*} (z : α ⊕ β → ℝ) :
    UnitCommitment.IsBinaryVec z ↔
      UnitCommitment.IsBinaryVec (z ∘ Sum.inl) ∧ UnitCommitment.IsBinaryVec (z ∘ Sum.inr) := by
  rw [UnitCommitment.isBinaryVec_iff, UnitCommitment.isBinaryVec_iff,
    UnitCommitment.isBinaryVec_iff]
  refine ⟨fun hz ↦ ⟨fun i ↦ hz (Sum.inl i), fun j ↦ hz (Sum.inr j)⟩, fun ⟨hl, hr⟩ idx ↦ ?_⟩
  rcases idx with i | j
  · exact hl i
  · exact hr j

private lemma sum_elim_comp_inl_inr {α β : Type*} (z : α ⊕ β → ℝ) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
  ext idx
  rcases idx with i | j <;> rfl

private lemma exists_zero_base_penalty_iff {n : Type*} [Fintype n] {a : n → ℤ}
    (ha : ∀ i, 0 ≤ a i) (b : ℕ) {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    (∃ s : Fin (minSlackVars b) → ℝ,
      UnitCommitment.IsBinaryVec s ∧
        intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s = 0) ↔
      x ∈ baseFeasibleSet a (b : ℤ) := by
  have hv_nonneg : 0 ≤ linFormInt a x := linFormInt_nonneg ha x
  have hv_toNat : ((linFormInt a x).toNat : ℤ) = linFormInt a x := Int.toNat_of_nonneg hv_nonneg
  have hcast_v : (((linFormInt a x).toNat : ℕ) : ℝ) = intLinForm a x := by
    calc
      (((linFormInt a x).toNat : ℕ) : ℝ) = (((linFormInt a x).toNat : ℤ) : ℝ) := by
        rw [Int.cast_natCast]
      _ = (linFormInt a x : ℝ) := by rw [hv_toNat]
      _ = intLinForm a x := (intLinForm_eq_linFormInt a hx).symm
  rw [mem_baseFeasibleSet_iff_linFormInt]
  constructor
  · rintro ⟨s, hs, hzero⟩
    refine ⟨hx, ?_⟩
    have heq : (((linFormInt a x).toNat : ℕ) : ℝ) + (slackPadding b : ℝ) =
        Optimization.Qubo.binaryAncillaVal s := by
      rw [hcast_v]
      linarith
    have hnat_le : (linFormInt a x).toNat ≤ b :=
      (le_iff_exists_padded_binaryAncilla (linFormInt a x).toNat b).mpr ⟨s, hs, heq⟩
    have hint_le : ((linFormInt a x).toNat : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hnat_le
    rwa [hv_toNat] at hint_le
  · rintro ⟨_, hle⟩
    have hnat_le : (linFormInt a x).toNat ≤ b := by
      apply Int.ofNat_le.mp
      rwa [hv_toNat]
    obtain ⟨s, hs, heq⟩ :=
      (le_iff_exists_padded_binaryAncilla (linFormInt a x).toNat b).mp hnat_le
    refine ⟨s, hs, ?_⟩
    rw [← hcast_v]
    linarith

private lemma one_le_int_cast_sq {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
  have habs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have hsq_int : (1 : ℤ) ≤ k ^ 2 := by
    nlinarith [sq_abs k]
  exact_mod_cast hsq_int

private lemma one_le_base_residual_sq {n : Type*} [Fintype n] (a : n → ℤ) (b : ℕ)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    {s : Fin (minSlackVars b) → ℝ} (hs : UnitCommitment.IsBinaryVec s)
    (hne : intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s ≠ 0) :
    (1 : ℝ) ≤ (intLinForm a x +
      (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_binaryAncillaVal hs
  let k : ℤ := linFormInt a x + (slackPadding b : ℤ) - (N : ℤ)
  have hk_cast : intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s =
      (k : ℝ) := by
    simp only [k, intLinForm_eq_linFormInt a hx, hN, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  have hk_ne : k ≠ 0 := by
    intro hk0
    apply hne
    rw [hk_cast, hk0, Int.cast_zero]
  rw [hk_cast]
  exact one_le_int_cast_sq hk_ne

private lemma quboObj_lt_paddedPenalizedQubo_of_nonzero_residual {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) {M : ℝ} (hM : quboSpread Q < M)
    {xStar : n → ℝ} (hxStar : UnitCommitment.IsBinaryVec xStar)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    {s : Fin (minSlackVars b) → ℝ} (hs : UnitCommitment.IsBinaryVec s)
    (hne : intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s ≠ 0) :
    Optimization.Qubo.quboObj Q 0 0 xStar < paddedPenalizedQubo Q a b M x s := by
  have hM_pos : 0 < M := lt_of_le_of_lt (quboSpread_nonneg Q) hM
  have hsq : (1 : ℝ) ≤
      (intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2 :=
    one_le_base_residual_sq a b hx hs hne
  have hpen : M ≤
      M * (intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2 := by
    nlinarith
  have hdiff : Optimization.Qubo.quboObj Q 0 0 xStar - Optimization.Qubo.quboObj Q 0 0 x ≤
      quboSpread Q :=
    quboObj_sub_le_quboSpread Q hxStar hx
  rw [paddedPenalizedQubo_apply]
  linarith

private lemma scaled_residual_mul_rho {n : Type*} [Fintype n] (a : n → ℤ) {ρ : ℕ} (hρ : 0 < ρ)
    (c' : ℝ) {m' : ℕ} (x : n → ℝ) (s' : Fin m' → ℝ) :
    (intLinForm a x / (ρ : ℝ) + c' - Optimization.Qubo.binaryAncillaVal s') * (ρ : ℝ) =
      intLinForm a x + (ρ : ℝ) * c' - (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  calc
    (intLinForm a x / (ρ : ℝ) + c' - Optimization.Qubo.binaryAncillaVal s') * (ρ : ℝ) =
        intLinForm a x / (ρ : ℝ) * (ρ : ℝ) + c' * (ρ : ℝ) -
          Optimization.Qubo.binaryAncillaVal s' * (ρ : ℝ) := by ring
    _ = intLinForm a x + (ρ : ℝ) * c' - (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' := by
        rw [div_mul_cancel₀ _ hρ_ne]
        ring

private lemma one_le_scaled_residual_sq_of_ne_zero {n : Type*} [Fintype n] (a : n → ℤ) (ρ : ℕ)
    (c' : ℤ) {m' : ℕ} {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    {s' : Fin m' → ℝ} (hs' : UnitCommitment.IsBinaryVec s')
    (hne : intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
      (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' ≠ 0) :
    (1 : ℝ) ≤ (intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
      (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_binaryAncillaVal hs'
  let k : ℤ := linFormInt a x + (ρ : ℤ) * (c' - (N : ℤ))
  have hk_cast :
      intLinForm a x + (ρ : ℝ) * (c' : ℝ) - (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' =
        (k : ℝ) := by
    simp only [k, intLinForm_eq_linFormInt a hx, hN, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast]
    ring
  have hk_ne : k ≠ 0 := by
    intro hk0
    apply hne
    rw [hk_cast, hk0, Int.cast_zero]
  rw [hk_cast]
  exact one_le_int_cast_sq hk_ne

private lemma scaled_residual_ne_zero_of_not_dvd {n : Type*} [Fintype n] (a : n → ℤ) (ρ : ℕ)
    (c' : ℤ) {m' : ℕ} {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    (hndvd : ¬ ((ρ : ℤ) ∣ linFormInt a x)) {s' : Fin m' → ℝ}
    (hs' : UnitCommitment.IsBinaryVec s') :
    intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
      (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_nat_binaryAncillaVal hs'
  intro hzero
  have hcast :
      ((linFormInt a x : ℝ)) = (ρ : ℝ) * (((N : ℤ) - c' : ℤ) : ℝ) := by
    rw [intLinForm_eq_linFormInt a hx, hN] at hzero
    simp only [Int.cast_sub, Int.cast_natCast]
    linarith
  have hint : linFormInt a x = (ρ : ℤ) * ((N : ℤ) - c') := by
    exact_mod_cast hcast
  exact hndvd ⟨(N : ℤ) - c', hint⟩

end PrivateHelpers

/-! ### Exact Penalty Threshold for the Base Padded QUBO -/

section BaseExactPenalty

/-- **Exact penalty equivalence for the base padded QUBO (`ReducedSlacksv8.tex`, lines 131–136)**:
whenever `M > quboSpread Q` and `0 ≤ a`, minimizing `paddedPenalizedQubo Q a b M` over binary
vectors `(x, s) ∈ {0,1}^n × {0,1}^m` (with `m = minSlackVars b`) is exact for constrained QUBO
minimization over `baseFeasibleSet a b`. -/
theorem paddedPenalizedQubo_exact_equivalence {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (b : ℕ) {M : ℝ} (hM : quboSpread Q < M) :
    (∀ xStar : n → ℝ, IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) xStar →
      ∃ sStar : Fin (minSlackVars b) → ℝ, UnitCommitment.IsBinaryVec sStar ∧
        ∀ x : n → ℝ, ∀ s : Fin (minSlackVars b) → ℝ,
          UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s →
          paddedPenalizedQubo Q a b M xStar sStar ≤ paddedPenalizedQubo Q a b M x s) ∧
    (∀ xHat : n → ℝ, ∀ sHat : Fin (minSlackVars b) → ℝ,
      UnitCommitment.IsBinaryVec xHat → UnitCommitment.IsBinaryVec sHat →
      (∀ x : n → ℝ, ∀ s : Fin (minSlackVars b) → ℝ,
        UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s →
        paddedPenalizedQubo Q a b M xHat sHat ≤ paddedPenalizedQubo Q a b M x s) →
      IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) xHat) := by
  constructor
  · intro xStar hxStar
    rcases isConstrainedOptimal_iff.mp hxStar with ⟨hxStar_mem, hxStar_min⟩
    have hxStar_bin : UnitCommitment.IsBinaryVec xStar := hxStar_mem.1
    obtain ⟨sStar, hsStar, hzeroStar⟩ :=
      (exists_zero_base_penalty_iff ha b hxStar_bin).mpr hxStar_mem
    refine ⟨sStar, hsStar, fun x s hx hs ↦ ?_⟩
    have hvalStar : paddedPenalizedQubo Q a b M xStar sStar =
      Optimization.Qubo.quboObj Q 0 0 xStar := by
      rw [paddedPenalizedQubo_apply, hzeroStar]
      ring
    rw [hvalStar]
    by_cases hres :
        intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s = 0
    · have hx_mem : x ∈ baseFeasibleSet a (b : ℤ) :=
        (exists_zero_base_penalty_iff ha b hx).mp ⟨s, hs, hres⟩
      have hval : paddedPenalizedQubo Q a b M x s = Optimization.Qubo.quboObj Q 0 0 x := by
        rw [paddedPenalizedQubo_apply, hres]
        ring
      rw [hval]
      exact hxStar_min x hx_mem
    · exact le_of_lt
        (quboObj_lt_paddedPenalizedQubo_of_nonzero_residual Q a b hM hxStar_bin hx hs hres)
  · intro xHat sHat hxHat hsHat hmin
    have hzero_mem : (0 : n → ℝ) ∈ baseFeasibleSet a (b : ℤ) :=
      zero_mem_baseFeasibleSet_of_nonneg a (Int.natCast_nonneg b)
    have hzero_bin : UnitCommitment.IsBinaryVec (0 : n → ℝ) := hzero_mem.1
    obtain ⟨s₀, hs₀, hres₀⟩ := (exists_zero_base_penalty_iff ha b hzero_bin).mpr hzero_mem
    have hval₀ : paddedPenalizedQubo Q a b M 0 s₀ = Optimization.Qubo.quboObj Q 0 0 0 := by
      rw [paddedPenalizedQubo_apply, hres₀]
      ring
    have hresHat :
        intLinForm a xHat + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal sHat = 0 := by
      by_contra hne
      have hlt :=
        quboObj_lt_paddedPenalizedQubo_of_nonzero_residual Q a b hM hzero_bin hxHat hsHat hne
      have hle := hmin 0 s₀ hzero_bin hs₀
      linarith
    have hxHat_mem : xHat ∈ baseFeasibleSet a (b : ℤ) :=
      (exists_zero_base_penalty_iff ha b hxHat).mp ⟨sHat, hsHat, hresHat⟩
    have hvalHat : paddedPenalizedQubo Q a b M xHat sHat =
      Optimization.Qubo.quboObj Q 0 0 xHat := by
      rw [paddedPenalizedQubo_apply, hresHat]
      ring
    refine isConstrainedOptimal_iff.mpr ⟨hxHat_mem, fun x hx ↦ ?_⟩
    obtain ⟨s, hs, hres⟩ := (exists_zero_base_penalty_iff ha b hx.1).mpr hx
    have hval : paddedPenalizedQubo Q a b M x s = Optimization.Qubo.quboObj Q 0 0 x := by
      rw [paddedPenalizedQubo_apply, hres]
      ring
    have hle := hmin x s hx.1 hs
    linarith

/-- **Unconstrained QUBO optimality equivalence for `augmentedQuboMatrix`**: a vector
`z : n ⊕ Fin (minSlackVars b) → ℝ` is a global minimizer of `augmentedQuboMatrix` in the sense of
`Optimization.Qubo.IsQUBOMinSol` if and only if its slack part is binary, its decision part
`z ∘ Sum.inl` is constrained-optimal on `baseFeasibleSet a b`, and the slack equality holds with
zero residual. -/
theorem isQUBOMinSol_augmentedQuboMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (b : ℕ) {M : ℝ} (hM : quboSpread Q < M)
    (z : n ⊕ Fin (minSlackVars b) → ℝ) :
    Optimization.Qubo.IsQUBOMinSol
        (augmentedQuboMatrix Q a (slackPadding b : ℤ) M (minSlackVars b))
        0 (M * ((slackPadding b : ℤ) : ℝ) ^ 2) z ↔
      UnitCommitment.IsBinaryVec (z ∘ Sum.inr) ∧
        IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) (z ∘ Sum.inl) ∧
        intLinForm a (z ∘ Sum.inl) + (slackPadding b : ℝ) -
          Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr) = 0 := by
  have hM_pos : 0 < M := lt_of_le_of_lt (quboSpread_nonneg Q) hM
  have hequiv := paddedPenalizedQubo_exact_equivalence Q ha b hM
  rw [Optimization.Qubo.isQUBOMinSol_iff]
  constructor
  · rintro ⟨hz_bin, hz_min⟩
    rcases (isBinaryVec_sum_iff z).mp hz_bin with ⟨hx_bin, hs_bin⟩
    have hpair_min :
        ∀ x : n → ℝ, ∀ s : Fin (minSlackVars b) → ℝ,
          UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s →
          paddedPenalizedQubo Q a b M (z ∘ Sum.inl) (z ∘ Sum.inr) ≤
            paddedPenalizedQubo Q a b M x s := by
      intro x s hx hs
      have hw_bin : UnitCommitment.IsBinaryVec (Sum.elim x s) :=
        (isBinaryVec_sum_iff (Sum.elim x s)).mpr ⟨hx, hs⟩
      have hle := hz_min (Sum.elim x s) hw_bin
      rw [← sum_elim_comp_inl_inr z,
        quboObj_augmentedQuboMatrix Q a (slackPadding b : ℤ) M (minSlackVars b) hx_bin hs_bin,
        quboObj_augmentedQuboMatrix Q a (slackPadding b : ℤ) M (minSlackVars b) hx hs] at hle
      simpa only [paddedPenalizedQubo_apply, Int.cast_natCast] using hle
    have hopt : IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) (z ∘ Sum.inl) :=
      hequiv.2 (z ∘ Sum.inl) (z ∘ Sum.inr) hx_bin hs_bin hpair_min
    obtain ⟨sStar, hsStar, hzeroStar⟩ :=
      (exists_zero_base_penalty_iff ha b hx_bin).mpr hopt.1
    have hleStar := hpair_min (z ∘ Sum.inl) sStar hx_bin hsStar
    rw [paddedPenalizedQubo_apply, paddedPenalizedQubo_apply, hzeroStar] at hleStar
    have hpen_nonpos :
        M * (intLinForm a (z ∘ Sum.inl) + (slackPadding b : ℝ) -
          Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr)) ^ 2 ≤ 0 := by
      linarith
    have hsq_nonpos :
        (intLinForm a (z ∘ Sum.inl) + (slackPadding b : ℝ) -
          Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr)) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hpen_nonpos hM_pos
    have hsq_eq :
        (intLinForm a (z ∘ Sum.inl) + (slackPadding b : ℝ) -
          Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr)) ^ 2 = 0 :=
      le_antisymm hsq_nonpos (sq_nonneg _)
    exact ⟨hs_bin, hopt, sq_eq_zero_iff.mp hsq_eq⟩
  · rintro ⟨hs_bin, hopt, hzero⟩
    have hx_bin : UnitCommitment.IsBinaryVec (z ∘ Sum.inl) := hopt.1.1
    have hz_bin : UnitCommitment.IsBinaryVec z :=
      (isBinaryVec_sum_iff z).mpr ⟨hx_bin, hs_bin⟩
    obtain ⟨sStar, hsStar, hminStar⟩ := hequiv.1 (z ∘ Sum.inl) hopt
    have hval_z :
        paddedPenalizedQubo Q a b M (z ∘ Sum.inl) (z ∘ Sum.inr) =
          Optimization.Qubo.quboObj Q 0 0 (z ∘ Sum.inl) := by
      rw [paddedPenalizedQubo_apply, hzero]
      ring
    have hle_sStar :
        paddedPenalizedQubo Q a b M (z ∘ Sum.inl) (z ∘ Sum.inr) ≤
          paddedPenalizedQubo Q a b M (z ∘ Sum.inl) sStar := by
      rw [hval_z, paddedPenalizedQubo_apply]
      have hsq_nonneg :
          0 ≤ M * (intLinForm a (z ∘ Sum.inl) + (slackPadding b : ℝ) -
            Optimization.Qubo.binaryAncillaVal sStar) ^ 2 :=
        mul_nonneg hM_pos.le (sq_nonneg _)
      linarith
    refine ⟨hz_bin, fun w hw ↦ ?_⟩
    rcases (isBinaryVec_sum_iff w).mp hw with ⟨hwl, hwr⟩
    have hle_w := hminStar (w ∘ Sum.inl) (w ∘ Sum.inr) hwl hwr
    rw [← sum_elim_comp_inl_inr z, ← sum_elim_comp_inl_inr w,
      quboObj_augmentedQuboMatrix Q a (slackPadding b : ℤ) M (minSlackVars b) hx_bin hs_bin,
      quboObj_augmentedQuboMatrix Q a (slackPadding b : ℤ) M (minSlackVars b) hwl hwr]
    simp only [Int.cast_natCast, ← paddedPenalizedQubo_apply]
    exact hle_sStar.trans hle_w

end BaseExactPenalty

/-! ### Penalty Coefficient Scaling $M' = \rho^2 M$ -/

section PenaltyScaling

/-- **Unpadded penalty scaling identity (`ReducedSlacksv8.tex`, line 179)**: setting
$M' = \rho^2 M$ rescales the unpadded transformed penalty term
$M' (a^\top x / \rho - D' s')^2$ to $M (a^\top x - \rho D' s')^2$. -/
theorem penalizedTransformedQubo_eq_scaled_base {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (a : n → ℤ) {ρ : ℕ} (hρ : 0 < ρ) (M : ℝ) (m' : ℕ) (x : n → ℝ) (s' : Fin m' → ℝ) :
    penalizedTransformedQubo Q a ρ (transformedPenaltyWeight ρ M) m' x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * (intLinForm a x - (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  simp only [penalizedTransformedQubo_apply, transformedPenaltyWeight_apply]
  congr 1
  field_simp [hρ_ne]

/-- **Padded penalty scaling identity (`ReducedSlacksv8.tex`, line 179)**: setting
$M' = \rho^2 M$ rescales the padded transformed penalty term
$M' (a^\top x / \rho + c' - D' s')^2$ to $M (a^\top x + \rho c' - \rho D' s')^2$. -/
theorem paddedPenalizedTransformedQubo_eq_scaled_base {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (a : n → ℤ) (b : ℕ) {ρ : ℕ} (hρ : 0 < ρ) (M : ℝ) (x : n → ℝ)
    (s' : Fin (minSlackVars (b / ρ)) → ℝ) :
    paddedPenalizedTransformedQubo Q a b ρ M x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * (intLinForm a x + (ρ : ℝ) * (slackPadding (b / ρ) : ℝ) -
          (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  simp only [paddedPenalizedTransformedQubo_apply, transformedPenaltyWeight_apply]
  congr 1
  field_simp [hρ_ne]

end PenaltyScaling

/-! ### Divisibility Characterization of Zero Scaled Penalty -/

section DivisibilityAndResidualPenalty

/-- **Zero-penalty divisibility characterization (`ReducedSlacksv8.tex`, lines 163 and 173)**:
for a binary vector `x ∈ {0,1}^n` with `0 ≤ a`, `0 ≤ b`, and `0 < ρ`, the padded scaled slack
equality $a^\top x / \rho + c' = D' s'$ (with $m' = \mathrm{minSlackVars}(\lfloor b / \rho \rfloor)$
and $c' = \mathrm{slackPadding}(\lfloor b / \rho \rfloor)$) is solvable by some binary slack vector
$s' \in \{0,1\}^{m'}$ if and only if $x \in \mathrm{baseFeasibleSet}(a, b)$ and
$\rho \mid a^\top x$. -/
theorem exists_zero_transformed_penalty_iff {n : Type*} [Fintype n] (a : n → ℤ)
    (ha : ∀ i, 0 ≤ a i) {b : ℤ} (hb0 : 0 ≤ b) {ρ : ℕ} (hρ : 0 < ρ)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    (∃ s' : Fin (minSlackVars (b.toNat / ρ)) → ℝ,
      UnitCommitment.IsBinaryVec s' ∧
        intLinForm a x / (ρ : ℝ) + (slackPadding (b.toNat / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal s' = 0) ↔
      x ∈ baseFeasibleSet a b ∧ ((ρ : ℤ) ∣ linFormInt a x) := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  have hv_nonneg : 0 ≤ linFormInt a x := linFormInt_nonneg ha x
  have hv_toNat : ((linFormInt a x).toNat : ℤ) = linFormInt a x := Int.toNat_of_nonneg hv_nonneg
  have hb_toNat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  rw [mem_baseFeasibleSet_iff_linFormInt]
  constructor
  · rintro ⟨s', hs', hzero⟩
    obtain ⟨N, hN⟩ := exists_nat_binaryAncillaVal hs'
    have hmul :
        intLinForm a x + (ρ : ℝ) * (slackPadding (b.toNat / ρ) : ℝ) -
          (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' = 0 := by
      rw [← scaled_residual_mul_rho a hρ (slackPadding (b.toNat / ρ) : ℝ) x s', hzero, zero_mul]
    have hcast :
        (linFormInt a x : ℝ) =
          (ρ : ℝ) * (((N : ℤ) - (slackPadding (b.toNat / ρ) : ℤ) : ℤ) : ℝ) := by
      rw [← intLinForm_eq_linFormInt a hx]
      rw [hN] at hmul
      simp only [Int.cast_sub, Int.cast_natCast]
      linarith
    have hint : linFormInt a x = (ρ : ℤ) * ((N : ℤ) - (slackPadding (b.toNat / ρ) : ℤ)) := by
      exact_mod_cast hcast
    have hdvd : (ρ : ℤ) ∣ linFormInt a x := ⟨(N : ℤ) - (slackPadding (b.toNat / ρ) : ℤ), hint⟩
    have hdvd_nat : ρ ∣ (linFormInt a x).toNat := by
      apply Int.ofNat_dvd.mp
      rwa [hv_toNat]
    have hpad_le : slackPadding (b.toNat / ρ) ≤ N := by
      have hpos : (0 : ℤ) < (ρ : ℤ) := Int.natCast_pos.mpr hρ
      have hdiff_nonneg : (0 : ℤ) ≤ (N : ℤ) - (slackPadding (b.toNat / ρ) : ℤ) :=
        nonneg_of_mul_nonneg_right (hint ▸ hv_nonneg) hpos
      omega
    have hdiv_eq : (linFormInt a x).toNat / ρ + slackPadding (b.toNat / ρ) = N := by
      have hnat_mul : (linFormInt a x).toNat = ρ * (N - slackPadding (b.toNat / ρ)) := by
        apply Int.ofNat.inj
        calc
          ((linFormInt a x).toNat : ℤ) = linFormInt a x := hv_toNat
          _ = (ρ : ℤ) * ((N : ℤ) - (slackPadding (b.toNat / ρ) : ℤ)) := hint
          _ = ((ρ * (N - slackPadding (b.toNat / ρ)) : ℕ) : ℤ) := by
              rw [Nat.cast_mul, Int.ofNat_sub hpad_le]
      rw [hnat_mul, Nat.mul_div_cancel_left _ hρ]
      omega
    have hdiv_le : (linFormInt a x).toNat / ρ ≤ b.toNat / ρ := by
      refine (le_iff_exists_padded_binaryAncilla ((linFormInt a x).toNat / ρ) (b.toNat / ρ)).mpr
        ⟨s', hs', ?_⟩
      rw [hN, ← hdiv_eq, Nat.cast_add]
    have hnat_le : (linFormInt a x).toNat ≤ b.toNat := by
      calc
        (linFormInt a x).toNat = ρ * ((linFormInt a x).toNat / ρ) :=
          (Nat.mul_div_cancel' hdvd_nat).symm
        _ ≤ ρ * (b.toNat / ρ) := Nat.mul_le_mul_left ρ hdiv_le
        _ ≤ b.toNat := Nat.mul_div_le b.toNat ρ
    have hle : linFormInt a x ≤ b := by
      rw [← hv_toNat, ← hb_toNat]
      exact Int.ofNat_le.mpr hnat_le
    exact ⟨⟨hx, hle⟩, hdvd⟩
  · rintro ⟨⟨_, hle⟩, hdvd⟩
    have hdvd_nat : ρ ∣ (linFormInt a x).toNat := by
      apply Int.ofNat_dvd.mp
      rwa [hv_toNat]
    have hnat_le : (linFormInt a x).toNat ≤ b.toNat := by
      apply Int.ofNat_le.mp
      rwa [hv_toNat, hb_toNat]
    have hdiv_le : (linFormInt a x).toNat / ρ ≤ b.toNat / ρ := Nat.div_le_div_right hnat_le
    obtain ⟨s', hs', heq⟩ :=
      (le_iff_exists_padded_binaryAncilla ((linFormInt a x).toNat / ρ) (b.toNat / ρ)).mp hdiv_le
    have hlin_div : intLinForm a x / (ρ : ℝ) = (((linFormInt a x).toNat / ρ : ℕ) : ℝ) := by
      have hnat_mul : (linFormInt a x).toNat = ρ * ((linFormInt a x).toNat / ρ) :=
        (Nat.mul_div_cancel' hdvd_nat).symm
      have hint_cast : intLinForm a x = (((linFormInt a x).toNat : ℕ) : ℝ) := by
        calc
          intLinForm a x = (linFormInt a x : ℝ) := intLinForm_eq_linFormInt a hx
          _ = (((linFormInt a x).toNat : ℤ) : ℝ) := by rw [hv_toNat]
          _ = (((linFormInt a x).toNat : ℕ) : ℝ) := Int.cast_natCast _
      calc
        intLinForm a x / (ρ : ℝ) = (((linFormInt a x).toNat : ℕ) : ℝ) / (ρ : ℝ) := by
          rw [hint_cast]
        _ = ((ρ * ((linFormInt a x).toNat / ρ) : ℕ) : ℝ) / (ρ : ℝ) := by
          congr 2
        _ = (((linFormInt a x).toNat / ρ : ℕ) : ℝ) := by
          rw [Nat.cast_mul, mul_div_cancel_left₀ _ hρ_ne]
    refine ⟨s', hs', ?_⟩
    rw [hlin_div]
    linarith

/-- **Uniform positive residual penalty when $\rho \nmid a^\top x$ (`ReducedSlacksv8.tex`,
line 173)**: whenever `x ∈ {0,1}^n` has $\rho \nmid a^\top x$ and `0 < M`, every binary slack
vector $s' \in \{0,1\}^{m'}$ incurs a transformed quadratic penalty of at least $M$. -/
theorem positive_transformed_penalty_of_not_dvd {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (a : n → ℤ) {ρ : ℕ} (hρ : 0 < ρ) {M : ℝ} (hM : 0 < M) (c' : ℤ) (m' : ℕ)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) (hndvd : ¬ ((ρ : ℤ) ∣ linFormInt a x))
    {s' : Fin m' → ℝ} (hs' : UnitCommitment.IsBinaryVec s') :
    Optimization.Qubo.quboObj Q 0 0 x + M ≤
      Optimization.Qubo.quboObj Q 0 0 x +
        transformedPenaltyWeight ρ M *
          (intLinForm a x / (ρ : ℝ) + (c' : ℝ) - Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  have hne :
      intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
        (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' ≠ 0 :=
    scaled_residual_ne_zero_of_not_dvd a ρ c' hx hndvd hs'
  have hsq :
      (1 : ℝ) ≤ (intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
        (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s') ^ 2 :=
    one_le_scaled_residual_sq_of_ne_zero a ρ c' hx hs' hne
  have hscale :
      transformedPenaltyWeight ρ M *
          (intLinForm a x / (ρ : ℝ) + (c' : ℝ) - Optimization.Qubo.binaryAncillaVal s') ^ 2 =
        M * (intLinForm a x + (ρ : ℝ) * (c' : ℝ) -
          (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
    simp only [transformedPenaltyWeight_apply]
    field_simp [hρ_ne]
  rw [hscale]
  nlinarith

end DivisibilityAndResidualPenalty

/-! ### Exact Penalized QUBO Optimality Transfer under $\rho \mid a^\top x^*$ -/

section TransformedOptimalityTransfer

/-- **Exact penalized QUBO optimality transfer under $\rho \mid a^\top x^*$
(`ReducedSlacksv8.tex`, line 173)**: suppose `0 ≤ a`, `0 < ρ`, and `quboSpread Q < M`.
If `xStar` is constrained-optimal for the base problem `baseFeasibleSet a b` and satisfies
$\rho \mid a^\top x^*$, then:
1. there exists a binary slack vector `sStar' : Fin (minSlackVars (b / ρ)) → ℝ` achieving zero
   residual penalty and globally minimizing `paddedPenalizedTransformedQubo Q a b ρ M` over all
   binary pairs `(x, s')`;
2. conversely, every binary global minimizer `(xHat, sHat')` of
   `paddedPenalizedTransformedQubo Q a b ρ M` satisfies `xHat ∈ baseFeasibleSet a b`,
   $\rho \mid a^\top \hat{x}$, and $\hat{x}^\top Q \hat{x} = x^{*\top} Q x^*$. -/
theorem penalizedTransformedQubo_opt_of_dvd {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (b : ℕ) {ρ : ℕ} (hρ : 0 < ρ)
    {M : ℝ} (hM : quboSpread Q < M) {xStar : n → ℝ}
    (hxStar : IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) xStar)
    (hρAx : (ρ : ℤ) ∣ linFormInt a xStar) :
    (∃ sStar' : Fin (minSlackVars (b / ρ)) → ℝ,
      UnitCommitment.IsBinaryVec sStar' ∧
        paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' =
          Optimization.Qubo.quboObj Q 0 0 xStar ∧
        ∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / ρ)) → ℝ,
          UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
          paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' ≤
            paddedPenalizedTransformedQubo Q a b ρ M x s') ∧
    (∀ xHat : n → ℝ, ∀ sHat' : Fin (minSlackVars (b / ρ)) → ℝ,
      UnitCommitment.IsBinaryVec xHat → UnitCommitment.IsBinaryVec sHat' →
      (∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / ρ)) → ℝ,
        UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
        paddedPenalizedTransformedQubo Q a b ρ M xHat sHat' ≤
          paddedPenalizedTransformedQubo Q a b ρ M x s') →
      xHat ∈ baseFeasibleSet a (b : ℤ) ∧
        ((ρ : ℤ) ∣ linFormInt a xHat) ∧
        Optimization.Qubo.quboObj Q 0 0 xHat = Optimization.Qubo.quboObj Q 0 0 xStar) := by
  have hM_pos : 0 < M := lt_of_le_of_lt (quboSpread_nonneg Q) hM
  have hρ_ne : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
  have hb_toNat : (b : ℤ).toNat = b := Int.toNat_natCast b
  rcases isConstrainedOptimal_iff.mp hxStar with ⟨hxStar_mem, hxStar_min⟩
  have hxStar_bin : UnitCommitment.IsBinaryVec xStar := hxStar_mem.1
  have hzero_iff := fun {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) ↦
    exists_zero_transformed_penalty_iff a ha (Int.natCast_nonneg b) hρ hx
  simp only [hb_toNat] at hzero_iff
  obtain ⟨sStar', hsStar', hresStar'⟩ := (hzero_iff hxStar_bin).mpr ⟨hxStar_mem, hρAx⟩
  have hvalStar :
      paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' =
        Optimization.Qubo.quboObj Q 0 0 xStar := by
    rw [paddedPenalizedTransformedQubo_apply, hresStar']
    ring
  have hmin_all :
      ∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / ρ)) → ℝ,
        UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
        paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' ≤
          paddedPenalizedTransformedQubo Q a b ρ M x s' := by
    intro x s' hx hs'
    rw [hvalStar]
    have hdiff : Optimization.Qubo.quboObj Q 0 0 xStar - Optimization.Qubo.quboObj Q 0 0 x ≤
        quboSpread Q :=
      quboObj_sub_le_quboSpread Q hxStar_bin hx
    by_cases hdvd : (ρ : ℤ) ∣ linFormInt a x
    · by_cases hres :
          intLinForm a x + (ρ : ℝ) * (slackPadding (b / ρ) : ℝ) -
            (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal s' = 0
      · have hdiv_zero :
            intLinForm a x / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
              Optimization.Qubo.binaryAncillaVal s' = 0 := by
          have hmul := scaled_residual_mul_rho a hρ (slackPadding (b / ρ) : ℝ) x s'
          rw [hres] at hmul
          exact (mul_eq_zero.mp hmul).resolve_right hρ_ne
        have hx_mem : x ∈ baseFeasibleSet a (b : ℤ) :=
          ((hzero_iff hx).mp ⟨s', hs', hdiv_zero⟩).1
        rw [paddedPenalizedTransformedQubo_eq_scaled_base Q a b hρ M x s', hres]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        exact hxStar_min x hx_mem
      · have hsq := one_le_scaled_residual_sq_of_ne_zero a ρ (slackPadding (b / ρ) : ℤ) hx hs' hres
        simp only [Int.cast_natCast] at hsq
        rw [paddedPenalizedTransformedQubo_eq_scaled_base Q a b hρ M x s']
        nlinarith
    · have hpos_pen :=
        positive_transformed_penalty_of_not_dvd Q a hρ hM_pos (slackPadding (b / ρ) : ℤ)
          (minSlackVars (b / ρ)) hx hdvd hs'
      simp only [Int.cast_natCast] at hpos_pen
      rw [paddedPenalizedTransformedQubo_apply]
      linarith
  refine ⟨⟨sStar', hsStar', hvalStar, hmin_all⟩, fun xHat sHat' hxHat hsHat' hminHat ↦ ?_⟩
  have hle_star :
      paddedPenalizedTransformedQubo Q a b ρ M xHat sHat' ≤
        Optimization.Qubo.quboObj Q 0 0 xStar := by
    have hle := hminHat xStar sStar' hxStar_bin hsStar'
    linarith
  have hdiff : Optimization.Qubo.quboObj Q 0 0 xStar - Optimization.Qubo.quboObj Q 0 0 xHat ≤
      quboSpread Q :=
    quboObj_sub_le_quboSpread Q hxStar_bin hxHat
  have hresHat_mul :
      intLinForm a xHat + (ρ : ℝ) * (slackPadding (b / ρ) : ℝ) -
        (ρ : ℝ) * Optimization.Qubo.binaryAncillaVal sHat' = 0 := by
    by_contra hne
    have hsq := one_le_scaled_residual_sq_of_ne_zero a ρ (slackPadding (b / ρ) : ℤ) hxHat hsHat' hne
    simp only [Int.cast_natCast] at hsq
    rw [paddedPenalizedTransformedQubo_eq_scaled_base Q a b hρ M xHat sHat'] at hle_star
    nlinarith
  have hresHat :
      intLinForm a xHat / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
        Optimization.Qubo.binaryAncillaVal sHat' = 0 := by
    have hmul := scaled_residual_mul_rho a hρ (slackPadding (b / ρ) : ℝ) xHat sHat'
    rw [hresHat_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hρ_ne
  obtain ⟨hxHat_mem, hdvdHat⟩ := (hzero_iff hxHat).mp ⟨sHat', hsHat', hresHat⟩
  have hvalHat :
      paddedPenalizedTransformedQubo Q a b ρ M xHat sHat' =
        Optimization.Qubo.quboObj Q 0 0 xHat := by
    rw [paddedPenalizedTransformedQubo_apply, hresHat]
    ring
  have hobj_le : Optimization.Qubo.quboObj Q 0 0 xHat ≤ Optimization.Qubo.quboObj Q 0 0 xStar := by
    linarith
  have hobj_ge : Optimization.Qubo.quboObj Q 0 0 xStar ≤ Optimization.Qubo.quboObj Q 0 0 xHat :=
    hxStar_min xHat hxHat_mem
  exact ⟨hxHat_mem, hdvdHat, le_antisymm hobj_le hobj_ge⟩

/-- **Unconstrained QUBO optimality equivalence for `augmentedTransformedQuboMatrix`**:
suppose `0 ≤ a`, `0 < ρ`, `quboSpread Q < M`, and `xStar` is constrained-optimal on
`baseFeasibleSet a b` with $\rho \mid a^\top x^*$. Then a vector
`z : n ⊕ Fin (minSlackVars (b / ρ)) → ℝ` is an unconstrained global minimizer of
`augmentedTransformedQuboMatrix Q a b ρ M` in the sense of `Optimization.Qubo.IsQUBOMinSol` if and
only if its slack part `z ∘ Sum.inr` is binary, `z ∘ Sum.inl ∈ baseFeasibleSet a b`,
$\rho \mid a^\top (z \circ \mathrm{inl})$, `z ∘ Sum.inl` attains the optimal base objective
`Optimization.Qubo.quboObj Q 0 0 xStar`, and the transformed slack residual vanishes. -/
theorem isQUBOMinSol_augmentedTransformedQuboMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (b : ℕ) {ρ : ℕ} (hρ : 0 < ρ)
    {M : ℝ} (hM : quboSpread Q < M) {xStar : n → ℝ}
    (hxStar : IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) xStar)
    (hρAx : (ρ : ℤ) ∣ linFormInt a xStar) (z : n ⊕ Fin (minSlackVars (b / ρ)) → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (augmentedTransformedQuboMatrix Q a b ρ M) 0
        (transformedPenaltyWeight ρ M * (slackPadding (b / ρ) : ℝ) ^ 2) z ↔
      UnitCommitment.IsBinaryVec (z ∘ Sum.inr) ∧
        z ∘ Sum.inl ∈ baseFeasibleSet a (b : ℤ) ∧
        ((ρ : ℤ) ∣ linFormInt a (z ∘ Sum.inl)) ∧
        Optimization.Qubo.quboObj Q 0 0 (z ∘ Sum.inl) =
          Optimization.Qubo.quboObj Q 0 0 xStar ∧
        intLinForm a (z ∘ Sum.inl) / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr) = 0 := by
  have hM_pos : 0 < M := lt_of_le_of_lt (quboSpread_nonneg Q) hM
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hM'_pos : 0 < transformedPenaltyWeight ρ M := by
    rw [transformedPenaltyWeight_apply]
    exact mul_pos (sq_pos_of_pos hρ_pos) hM_pos
  obtain ⟨⟨sStar', hsStar', hvalStar, hminStar⟩, hconv⟩ :=
    penalizedTransformedQubo_opt_of_dvd Q ha b hρ hM hxStar hρAx
  rw [Optimization.Qubo.isQUBOMinSol_iff]
  constructor
  · rintro ⟨hz_bin, hz_min⟩
    rcases (isBinaryVec_sum_iff z).mp hz_bin with ⟨hx_bin, hs_bin⟩
    have hpair_min :
        ∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / ρ)) → ℝ,
          UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
          paddedPenalizedTransformedQubo Q a b ρ M (z ∘ Sum.inl) (z ∘ Sum.inr) ≤
            paddedPenalizedTransformedQubo Q a b ρ M x s' := by
      intro x s' hx hs'
      have hw_bin : UnitCommitment.IsBinaryVec (Sum.elim x s') :=
        (isBinaryVec_sum_iff (Sum.elim x s')).mpr ⟨hx, hs'⟩
      have hle := hz_min (Sum.elim x s') hw_bin
      rw [← sum_elim_comp_inl_inr z,
        quboObj_augmentedTransformedQuboMatrix Q a b ρ M hx_bin hs_bin,
        quboObj_augmentedTransformedQuboMatrix Q a b ρ M hx hs'] at hle
      exact hle
    obtain ⟨hx_mem, hdvd, hobj_eq⟩ := hconv (z ∘ Sum.inl) (z ∘ Sum.inr) hx_bin hs_bin hpair_min
    have hle_star := hpair_min xStar sStar' hxStar.1.1 hsStar'
    rw [paddedPenalizedTransformedQubo_apply, hvalStar, hobj_eq] at hle_star
    have hpen_nonpos :
        transformedPenaltyWeight ρ M *
          (intLinForm a (z ∘ Sum.inl) / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
            Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr)) ^ 2 ≤ 0 := by
      linarith
    have hsq_nonpos :
        (intLinForm a (z ∘ Sum.inl) / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr)) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hpen_nonpos hM'_pos
    have hsq_eq :
        (intLinForm a (z ∘ Sum.inl) / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
          Optimization.Qubo.binaryAncillaVal (z ∘ Sum.inr)) ^ 2 = 0 :=
      le_antisymm hsq_nonpos (sq_nonneg _)
    exact ⟨hs_bin, hx_mem, hdvd, hobj_eq, sq_eq_zero_iff.mp hsq_eq⟩
  · rintro ⟨hs_bin, hx_mem, _, hobj_eq, hzero⟩
    have hx_bin : UnitCommitment.IsBinaryVec (z ∘ Sum.inl) := hx_mem.1
    have hz_bin : UnitCommitment.IsBinaryVec z :=
      (isBinaryVec_sum_iff z).mpr ⟨hx_bin, hs_bin⟩
    have hval_z :
        paddedPenalizedTransformedQubo Q a b ρ M (z ∘ Sum.inl) (z ∘ Sum.inr) =
          Optimization.Qubo.quboObj Q 0 0 xStar := by
      rw [paddedPenalizedTransformedQubo_apply, hzero, hobj_eq]
      ring
    refine ⟨hz_bin, fun w hw ↦ ?_⟩
    rcases (isBinaryVec_sum_iff w).mp hw with ⟨hwl, hwr⟩
    have hle_w := hminStar (w ∘ Sum.inl) (w ∘ Sum.inr) hwl hwr
    rw [← sum_elim_comp_inl_inr z, ← sum_elim_comp_inl_inr w,
      quboObj_augmentedTransformedQuboMatrix Q a b ρ M hx_bin hs_bin,
      quboObj_augmentedTransformedQuboMatrix Q a b ρ M hwl hwr]
    linarith

end TransformedOptimalityTransfer

end Papers.arxiv_2105_07032
