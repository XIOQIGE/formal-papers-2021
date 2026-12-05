module

public import Papers.arxiv_2112_15486.DFedAvgM

/-!
# Convergence Rate Constants for DFedAvgM

This module defines and analyzes the general nonconvex convergence rate constants for Decentralized
Federated Averaging with Momentum (DFedAvgM) from Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen
Qian, and Bao Wang, *"Efficient and Reliable Overlay Networks for Decentralized Federated Learning"*
(`arXiv:2112.15486v1`, `CC0 1.0`), `main.tex`
(Section 2.1 `\label{thm:gen-nonconvexity}`, lines 266–284, and Appendix A
`\label{thm:gen-nonconvexity-restate}`, lines 712–725):

- **Paper constants**: `convGamma`, `convAlpha`, `convXi`, `convXiFull`, `convGamma_pos`,
  `convAlpha_nonneg`, `convXi_nonneg`, `convXi_le_convXiFull`, `convXiFull_nonneg`, and
  `strictMonoOn_convRate_mixingRate` (`lam ↦ convXiFull L σ ζ B K η β / (1 - lam) ^ 2` on `[0, 1)`).
- **Exact-momentum cumulative weights & repaired constants**: `cumulMomentumWeight`,
  `repairedConvGamma`, `repairedConvAlpha`, `repairedConvXiFull`, `repairedConvGamma_pos`,
  `repairedConvAlpha_nonneg`, `repairedConvXiFull_nonneg`,
  `strictMonoOn_repairedConvRate_mixingRate`, and `convGamma_zero_beta_le_repaired`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_15486

/-! ### 1. Paper Convergence Rate Constants and Monotonicity -/

section PaperConstants

/-- Denominator rate constant `γ(L, K, η, β)` in Theorem 2.2 of `arXiv:2112.15486v1`. -/
def convGamma (L : ℝ) (K : ℕ) (η β : ℝ) : ℝ :=
  η * ((K : ℝ) - β) / (1 - β) - 64 * (1 - β) * L ^ 2 * (K : ℝ) ^ 4 * η ^ 3 / ((K : ℝ) - β) -
    64 * L * (K : ℝ) ^ 2 * η ^ 2

/-- Evaluation of `Papers.«arxiv-2112.15486».convGamma`. -/
@[simp, grind =] theorem convGamma_apply (L : ℝ) (K : ℕ) (η β : ℝ) :
    convGamma L K η β = η * ((K : ℝ) - β) / (1 - β) -
      64 * (1 - β) * L ^ 2 * (K : ℝ) ^ 4 * η ^ 3 / ((K : ℝ) - β) - 64 * L * (K : ℝ) ^ 2 * η ^ 2 :=
  rfl

/-- Topology-independent additive floor constant `α(L, σ, ζ, B, K, η, β)`. -/
def convAlpha (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) : ℝ :=
  (((1 - β) * L ^ 2 * (K : ℝ) ^ 2 * η ^ 3 / ((K : ℝ) - β) + L * η ^ 2) *
    (8 * (K : ℝ) * σ ^ 2 + 32 * (K : ℝ) ^ 2 * ζ ^ 2 +
      64 * (K : ℝ) ^ 2 * β ^ 2 * (σ ^ 2 + B ^ 2) / (1 - β) ^ 2)) / convGamma L K η β

/-- Evaluation of `Papers.«arxiv-2112.15486».convAlpha`. -/
@[simp, grind =] theorem convAlpha_apply (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) :
    convAlpha L σ ζ B K η β = (((1 - β) * L ^ 2 * (K : ℝ) ^ 2 * η ^ 3 / ((K : ℝ) - β) + L * η ^ 2) *
      (8 * (K : ℝ) * σ ^ 2 + 32 * (K : ℝ) ^ 2 * ζ ^ 2 +
        64 * (K : ℝ) ^ 2 * β ^ 2 * (σ ^ 2 + B ^ 2) / (1 - β) ^ 2)) / convGamma L K η β := rfl

/-- Consensus-coupling constant `Ξ` without the `32 K^2 B^2` drift term. -/
def convXi (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) : ℝ :=
  (64 * (1 - β) * L ^ 4 * (K : ℝ) ^ 4 * η ^ 5 / ((K : ℝ) - β) + 64 * L ^ 3 * (K : ℝ) ^ 2 * η ^ 4) *
    ((8 * (K : ℝ) * σ ^ 2 + 32 * (K : ℝ) ^ 2 * ζ ^ 2 +
      64 * (K : ℝ) ^ 2 * β ^ 2 * (σ ^ 2 + B ^ 2) / (1 - β) ^ 2) / convGamma L K η β)

/-- Evaluation of `Papers.«arxiv-2112.15486».convXi`. -/
@[simp, grind =] theorem convXi_apply (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) :
    convXi L σ ζ B K η β = (64 * (1 - β) * L ^ 4 * (K : ℝ) ^ 4 * η ^ 5 / ((K : ℝ) - β) +
      64 * L ^ 3 * (K : ℝ) ^ 2 * η ^ 4) * ((8 * (K : ℝ) * σ ^ 2 + 32 * (K : ℝ) ^ 2 * ζ ^ 2 +
        64 * (K : ℝ) ^ 2 * β ^ 2 * (σ ^ 2 + B ^ 2) / (1 - β) ^ 2) / convGamma L K η β) := rfl

/-- Full consensus-coupling constant `Ξ(L, σ, ζ, B, K, η, β)` from Appendix A of
`arXiv:2112.15486v1`. -/
def convXiFull (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) : ℝ :=
  (64 * (1 - β) * L ^ 4 * (K : ℝ) ^ 4 * η ^ 5 / ((K : ℝ) - β) + 64 * L ^ 3 * (K : ℝ) ^ 2 * η ^ 4) *
    ((8 * (K : ℝ) * σ ^ 2 + 32 * (K : ℝ) ^ 2 * ζ ^ 2 + 32 * (K : ℝ) ^ 2 * B ^ 2 +
      64 * (K : ℝ) ^ 2 * β ^ 2 * (σ ^ 2 + B ^ 2) / (1 - β) ^ 2) / convGamma L K η β)

/-- Evaluation of `Papers.«arxiv-2112.15486».convXiFull`. -/
@[simp, grind =] theorem convXiFull_apply (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) :
    convXiFull L σ ζ B K η β = (64 * (1 - β) * L ^ 4 * (K : ℝ) ^ 4 * η ^ 5 / ((K : ℝ) - β) +
      64 * L ^ 3 * (K : ℝ) ^ 2 * η ^ 4) * ((8 * (K : ℝ) * σ ^ 2 + 32 * (K : ℝ) ^ 2 * ζ ^ 2 +
        32 * (K : ℝ) ^ 2 * B ^ 2 + 64 * (K : ℝ) ^ 2 * β ^ 2 * (σ ^ 2 + B ^ 2) / (1 - β) ^ 2) /
      convGamma L K η β) := rfl

private lemma paperConst_denom_bounds {β : ℝ} {K : ℕ} (hK : 1 ≤ K) (hβ₁ : β < 1) :
    (1 : ℝ) ≤ (K : ℝ) ∧ 0 < 1 - β ∧ 0 < (K : ℝ) - β :=
  ⟨Nat.one_le_cast.mpr hK, sub_pos.mpr hβ₁, by have := Nat.one_le_cast (α := ℝ).mpr hK; linarith⟩

/-- Positivity of `convGamma L K η β` under the step-size condition
`64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 + 64 * L * (K : ℝ) * η < 1`. -/
theorem convGamma_pos {L η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hη₀ : 0 < η) (hη_quad : 64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 + 64 * L * (K : ℝ) * η < 1) :
    0 < convGamma L K η β := by
  obtain ⟨hK1, h1mβ, hKmβ⟩ := paperConst_denom_bounds hK hβ₁
  have hηK : 0 < η * (K : ℝ) := by positivity
  have hterm1 : η * (K : ℝ) ≤ η * ((K : ℝ) - β) / (1 - β) := by
    have hK_le : (K : ℝ) ≤ ((K : ℝ) - β) / (1 - β) := (le_div_iff₀ h1mβ).mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hK_le hη₀.le,
      show η * (((K : ℝ) - β) / (1 - β)) = η * ((K : ℝ) - β) / (1 - β) by ring]
  have hterm2 : 64 * (1 - β) * L ^ 2 * (K : ℝ) ^ 4 * η ^ 3 / ((K : ℝ) - β) ≤
      (η * (K : ℝ)) * (64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2) := by
    have hratio : ((1 - β) * (K : ℝ)) / ((K : ℝ) - β) ≤ 1 := (div_le_one hKmβ).mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ (η * (K : ℝ)) * (64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2) by positivity)
    linarith [show 64 * (1 - β) * L ^ 2 * (K : ℝ) ^ 4 * η ^ 3 / ((K : ℝ) - β) =
      (((1 - β) * (K : ℝ)) / ((K : ℝ) - β)) *
        ((η * (K : ℝ)) * (64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2)) by ring]
  rw [convGamma_apply,
    show 64 * L * (K : ℝ) ^ 2 * η ^ 2 = (η * (K : ℝ)) * (64 * L * (K : ℝ) * η) by ring]
  nlinarith

/-- Nonnegativity of `convAlpha L σ ζ B K η β`. -/
theorem convAlpha_nonneg {L σ ζ B η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη₀ : 0 < η)
    (hη_quad : 64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 + 64 * L * (K : ℝ) * η < 1) :
    0 ≤ convAlpha L σ ζ B K η β := by
  obtain ⟨h1, h2, h3⟩ := paperConst_denom_bounds hK hβ₁; rw [convAlpha_apply]
  exact div_nonneg (mul_nonneg (by positivity) (by positivity))
    (convGamma_pos hL hK hβ₀ hβ₁ hη₀ hη_quad).le

/-- Nonnegativity of `convXi L σ ζ B K η β`. -/
theorem convXi_nonneg {L σ ζ B η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη₀ : 0 < η)
    (hη_quad : 64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 + 64 * L * (K : ℝ) * η < 1) :
    0 ≤ convXi L σ ζ B K η β := by
  obtain ⟨h1, h2, h3⟩ := paperConst_denom_bounds hK hβ₁; rw [convXi_apply]
  exact mul_nonneg (by positivity) (div_nonneg (by positivity)
    (convGamma_pos hL hK hβ₀ hβ₁ hη₀ hη_quad).le)

/-- Monotonicity `convXi ≤ convXiFull` from the additional `32 * K ^ 2 * B ^ 2` term. -/
theorem convXi_le_convXiFull {L σ ζ B η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hη₀ : 0 < η)
    (hη_quad : 64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 + 64 * L * (K : ℝ) * η < 1) :
    convXi L σ ζ B K η β ≤ convXiFull L σ ζ B K η β := by
  obtain ⟨h1, h2, h3⟩ := paperConst_denom_bounds hK hβ₁; rw [convXi_apply, convXiFull_apply]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by linarith [show 0 ≤ 32 * (K : ℝ) ^ 2 * B ^ 2 by positivity])
    (convGamma_pos hL hK hβ₀ hβ₁ hη₀ hη_quad).le) (by positivity)

/-- Nonnegativity of `convXiFull L σ ζ B K η β`. -/
theorem convXiFull_nonneg {L σ ζ B η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hη₀ : 0 < η)
    (hη_quad : 64 * L ^ 2 * (K : ℝ) ^ 2 * η ^ 2 + 64 * L * (K : ℝ) * η < 1) :
    0 ≤ convXiFull L σ ζ B K η β :=
  (convXi_nonneg hL hK hβ₀ hβ₁ hη₀ hη_quad).trans (convXi_le_convXiFull hL hK hβ₀ hβ₁ hη₀ hη_quad)

/-- Strict monotonicity of the topology-dependent convergence rate penalty
`lam ↦ convXiFull L σ ζ B K η β / (1 - lam) ^ 2` with respect to the mixing rate
`lam ∈ Set.Ico 0 1` whenever `0 < convXiFull L σ ζ B K η β`. -/
theorem strictMonoOn_convRate_mixingRate {L σ ζ B η β : ℝ} {K : ℕ}
    (hXi : 0 < convXiFull L σ ζ B K η β) :
    StrictMonoOn (fun lam : ℝ ↦ convXiFull L σ ζ B K η β / (1 - lam) ^ 2) (Set.Ico 0 1) := by
  intro lam₁ _ lam₂ hlam₂ hlt
  have h1 : 0 < 1 - lam₂ := sub_pos.mpr hlam₂.2
  have h2 : 1 - lam₂ < 1 - lam₁ := sub_lt_sub_left hlt 1
  exact div_lt_div_of_pos_left hXi (sq_pos_of_pos h1) (by nlinarith)

end PaperConstants

/-! ### 2. Cumulative Momentum Weights and Repaired Rate Constants -/

section RepairedConstants

/-- Total cumulative momentum weight `∑ s ∈ Finset.range K, momentumWeight K β s` across `K` local
iterations (`w^{t,-1}_i = w^{t,0}_i`). -/
def cumulMomentumWeight (K : ℕ) (β : ℝ) : ℝ := ∑ s ∈ Finset.range K, momentumWeight K β s

/-- Evaluation of `Papers.«arxiv-2112.15486».cumulMomentumWeight`. -/
@[simp, grind =] theorem cumulMomentumWeight_apply (K : ℕ) (β : ℝ) :
    cumulMomentumWeight K β = ∑ s ∈ Finset.range K, momentumWeight K β s := rfl

/-- Nonnegativity of `cumulMomentumWeight K β` for `0 ≤ β`. -/
theorem cumulMomentumWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) : 0 ≤ cumulMomentumWeight K β :=
  Finset.sum_nonneg fun s _ ↦ momentumWeight_nonneg hβ K s

/-- Evaluation of `cumulMomentumWeight` at `β = 0`: `cumulMomentumWeight K 0 = K`. -/
theorem cumulMomentumWeight_zero_beta (K : ℕ) : cumulMomentumWeight K 0 = (K : ℝ) := by
  rw [cumulMomentumWeight_apply, Finset.sum_congr rfl fun s hs ↦
    momentumWeight_zero_beta_of_lt (Finset.mem_range.mp hs)]; simp

/-- Evaluation of `cumulMomentumWeight` at `K = 1`: `cumulMomentumWeight 1 β = 1`. -/
theorem cumulMomentumWeight_one (β : ℝ) : cumulMomentumWeight 1 β = 1 := by
  simp [cumulMomentumWeight_apply, momentumWeight_apply]

/-- Lower bound `(K : ℝ) ≤ cumulMomentumWeight K β` for `0 ≤ β`. -/
theorem natCast_le_cumulMomentumWeight {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) :
    (K : ℝ) ≤ cumulMomentumWeight K β := by
  rw [cumulMomentumWeight_apply]
  have hterm : ∀ s ∈ Finset.range K, (1 : ℝ) ≤ momentumWeight K β s := fun s hs ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (Finset.mem_range.mp hs)).ne'
    rw [momentumWeight_apply, hd, Finset.sum_range_succ', pow_zero]
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range d) ↦ pow_nonneg hβ (m + 1)]
  exact (by simp : (K : ℝ) = ∑ _s ∈ Finset.range K, (1 : ℝ)).trans_le (Finset.sum_le_sum hterm)

/-- Upper bound `cumulMomentumWeight K β ≤ (K : ℝ) / (1 - β)` for `0 ≤ β < 1`. -/
theorem cumulMomentumWeight_le_div {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (K : ℕ) :
    cumulMomentumWeight K β ≤ (K : ℝ) / (1 - β) := by
  rw [cumulMomentumWeight_apply]
  exact (Finset.sum_le_sum fun s _ ↦ momentumWeight_le_inv_one_sub hβ₀ hβ₁ K s).trans_eq
    (by simp [div_eq_mul_inv])

/-- Repaired denominator constant using the exact cumulative momentum weight
`cumulMomentumWeight K β`. -/
def repairedConvGamma (L : ℝ) (K : ℕ) (η β : ℝ) : ℝ :=
  η * cumulMomentumWeight K β - 16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3

/-- Evaluation of `Papers.«arxiv-2112.15486».repairedConvGamma`. -/
@[simp, grind =] theorem repairedConvGamma_apply (L : ℝ) (K : ℕ) (η β : ℝ) :
    repairedConvGamma L K η β =
      η * cumulMomentumWeight K β - 16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 := rfl

/-- Repaired topology-independent additive floor constant using exact cumulative momentum
weights. -/
def repairedConvAlpha (L σ ζ : ℝ) (K : ℕ) (η β : ℝ) : ℝ :=
  (2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
    16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2)) /
    repairedConvGamma L K η β

/-- Evaluation of `Papers.«arxiv-2112.15486».repairedConvAlpha`. -/
@[simp, grind =] theorem repairedConvAlpha_apply (L σ ζ : ℝ) (K : ℕ) (η β : ℝ) :
    repairedConvAlpha L σ ζ K η β =
      (2 * L * η ^ 2 * (∑ s ∈ Finset.range K, momentumWeight K β s ^ 2) * σ ^ 2 +
        16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2)) /
        repairedConvGamma L K η β := rfl

/-- Repaired consensus-coupling constant using the exact cumulative momentum weight
`cumulMomentumWeight K β`. -/
def repairedConvXiFull (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) : ℝ :=
  (256 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2 + B ^ 2)) /
    repairedConvGamma L K η β

/-- Evaluation of `Papers.«arxiv-2112.15486».repairedConvXiFull`. -/
@[simp, grind =] theorem repairedConvXiFull_apply (L σ ζ B : ℝ) (K : ℕ) (η β : ℝ) :
    repairedConvXiFull L σ ζ B K η β =
      (256 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 * (σ ^ 2 + ζ ^ 2 + B ^ 2)) /
        repairedConvGamma L K η β := rfl

/-- Strict positivity of `repairedConvGamma L K η β` whenever `η ≤ (1 - β) / (8 * L * K)`. -/
theorem repairedConvGamma_pos {L η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hη₀ : 0 < η) (hη_step : η ≤ (1 - β) / (8 * L * (K : ℝ))) :
    0 < repairedConvGamma L K η β := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hK)
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ₁
  have hQ_pos := hKpos.trans_le (natCast_le_cumulMomentumWeight hβ₀ K)
  have hQ_le := cumulMomentumWeight_le_div hβ₀ hβ₁ K
  have hLQη : L * cumulMomentumWeight K β * η ≤ 1 / 8 := by
    have h1 : L * cumulMomentumWeight K β * η ≤ L * ((K : ℝ) / (1 - β)) * η := by gcongr
    rw [le_div_iff₀ (by positivity)] at hη_step
    have h2 : L * ((K : ℝ) / (1 - β)) * η ≤ 1 / 8 := by
      rw [show L * ((K : ℝ) / (1 - β)) * η = (L * (K : ℝ) * η) / (1 - β) by ring,
        div_le_iff₀ h1mβ]; linarith
    exact h1.trans h2
  have hsq : 16 * L ^ 2 * cumulMomentumWeight K β ^ 2 * η ^ 2 ≤ 1 / 4 := by
    have hpos : 0 ≤ L * cumulMomentumWeight K β * η := by positivity
    nlinarith
  rw [repairedConvGamma_apply, show η * cumulMomentumWeight K β -
      16 * L ^ 2 * cumulMomentumWeight K β ^ 3 * η ^ 3 =
    (η * cumulMomentumWeight K β) * (1 - 16 * L ^ 2 * cumulMomentumWeight K β ^ 2 * η ^ 2) by ring]
  exact mul_pos (mul_pos hη₀ hQ_pos) (by linarith)

/-- Nonnegativity of `repairedConvAlpha L σ ζ K η β`. -/
theorem repairedConvAlpha_nonneg {L σ ζ η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hη₀ : 0 < η) (hη_step : η ≤ (1 - β) / (8 * L * (K : ℝ))) :
    0 ≤ repairedConvAlpha L σ ζ K η β := by
  have hγ := repairedConvGamma_pos hL hK hβ₀ hβ₁ hη₀ hη_step
  have hQ := cumulMomentumWeight_nonneg hβ₀ K
  have hS2 : 0 ≤ ∑ s ∈ Finset.range K, momentumWeight K β s ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [repairedConvAlpha_apply]; exact div_nonneg (by positivity) hγ.le

/-- Nonnegativity of `repairedConvXiFull L σ ζ B K η β`. -/
theorem repairedConvXiFull_nonneg {L σ ζ B η β : ℝ} {K : ℕ} (hL : 0 < L) (hK : 1 ≤ K) (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hη₀ : 0 < η) (hη_step : η ≤ (1 - β) / (8 * L * (K : ℝ))) :
    0 ≤ repairedConvXiFull L σ ζ B K η β := by
  have hγ := repairedConvGamma_pos hL hK hβ₀ hβ₁ hη₀ hη_step
  have hQ := cumulMomentumWeight_nonneg hβ₀ K
  rw [repairedConvXiFull_apply]; exact div_nonneg (by positivity) hγ.le

/-- Strict monotonicity of `lam ↦ repairedConvXiFull L σ ζ B K η β / (1 - lam) ^ 2` on
`Set.Ico 0 1` whenever `0 < repairedConvXiFull L σ ζ B K η β`. -/
theorem strictMonoOn_repairedConvRate_mixingRate {L σ ζ B η β : ℝ} {K : ℕ}
    (hXi : 0 < repairedConvXiFull L σ ζ B K η β) :
    StrictMonoOn (fun lam : ℝ ↦ repairedConvXiFull L σ ζ B K η β / (1 - lam) ^ 2)
      (Set.Ico 0 1) := by
  intro lam₁ _ lam₂ hlam₂ hlt
  have h1 : 0 < 1 - lam₂ := sub_pos.mpr hlam₂.2
  have h2 : 1 - lam₂ < 1 - lam₁ := sub_lt_sub_left hlt 1
  exact div_lt_div_of_pos_left hXi (sq_pos_of_pos h1) (by nlinarith)

/-- At `β = 0`, `convGamma L K η 0 ≤ repairedConvGamma L K η 0`. -/
theorem convGamma_zero_beta_le_repaired {L η : ℝ} {K : ℕ} (hL : 0 < L) (hη₀ : 0 < η) :
    convGamma L K η 0 ≤ repairedConvGamma L K η 0 := by
  rw [convGamma_apply, repairedConvGamma_apply, cumulMomentumWeight_zero_beta]
  simp only [sub_zero, div_one, mul_one]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    rw [show 64 * L ^ 2 * (K : ℝ) ^ 4 * η ^ 3 / (K : ℝ) = 64 * L ^ 2 * (K : ℝ) ^ 3 * η ^ 3 by
      field_simp [hKpos.ne']]
    nlinarith [show 0 < L ^ 2 * (K : ℝ) ^ 3 * η ^ 3 by positivity,
      show 0 ≤ 64 * L * (K : ℝ) ^ 2 * η ^ 2 by positivity]

end RepairedConstants

end Papers.arxiv_2112_15486

end
