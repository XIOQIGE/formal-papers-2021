module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.Distances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic

/-!
# Section 2.2: Kuramoto-Type Swarmalator Model and Solution Predicates

Defines the phase/scalar diameter functional `phaseDiam`, the coupling structure
`SwarmalatorCoupling` (`\eqref{B-5}`–`\eqref{B-7}`), its Kuramoto-cosine specialization
`kuramotoSwarmalatorCoupling` (`\eqref{B-8}`), the vector fields `swarmPosDeriv` and
`swarmPhaseDeriv`, total velocity conservation `sum_swarmPosDeriv`, and the global classical
solution predicate `IsSwarmalatorSolution` (`arXiv:2110.15539v1`, Section 2.2).
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

/-- Phase/scalar diameter `D(Θ) = max_{i, j} |Θ i - Θ j|` (`\eqref{B-7}`). -/
noncomputable def phaseDiam {N : ℕ} (Θ : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
    Finset.univ.sup' h fun p ↦ |Θ p.1 - Θ p.2|
  else 0

lemma phaseDiam_def {N : ℕ} (Θ : Fin N → ℝ) :
    phaseDiam Θ = if h : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
      Finset.univ.sup' h fun p ↦ |Θ p.1 - Θ p.2| else 0 := by rfl

lemma abs_sub_le_phaseDiam {N : ℕ} (Θ : Fin N → ℝ) (i j : Fin N) :
    |Θ i - Θ j| ≤ phaseDiam Θ := by
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  simp only [phaseDiam, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin N × Fin N ↦ |Θ p.1 - Θ p.2|) (Finset.mem_univ (i, j))

lemma phaseDiam_nonneg {N : ℕ} (Θ : Fin N → ℝ) : 0 ≤ phaseDiam Θ := by
  by_cases hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty
  · obtain ⟨p, _⟩ := hne; exact (abs_nonneg _).trans (abs_sub_le_phaseDiam Θ p.1 p.2)
  · simp only [phaseDiam, hne, ↓reduceDIte, le_refl]

lemma phaseDiam_eq_zero_iff {N : ℕ} (Θ : Fin N → ℝ) :
    phaseDiam Θ = 0 ↔ ∀ i j : Fin N, Θ i = Θ j := by
  refine ⟨fun h0 i j ↦ sub_eq_zero.1 (abs_nonpos_iff.1 (h0 ▸ abs_sub_le_phaseDiam Θ i j)),
    fun heq ↦ ?_⟩
  by_cases hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty
  · simp only [phaseDiam, hne, ↓reduceDIte]; obtain ⟨p, hp⟩ := hne
    refine le_antisymm ((Finset.sup'_le_iff _ _).2 fun q _ ↦ ?_)
      ((abs_nonneg _).trans (Finset.le_sup' (fun q : Fin N × Fin N ↦ |Θ q.1 - Θ q.2|) hp))
    rw [heq q.1 q.2, sub_self, abs_zero]
  · simp only [phaseDiam, hne, ↓reduceDIte]

lemma exists_pair_eq_phaseDiam {N : ℕ} (hN : 1 ≤ N) (Θ : Fin N → ℝ) :
    ∃ i j : Fin N, Θ i - Θ j = phaseDiam Θ := by
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, _, heq⟩ := Finset.exists_mem_eq_sup' hne fun p : Fin N × Fin N ↦ |Θ p.1 - Θ p.2|
  have hdiam : phaseDiam Θ = |Θ i - Θ j| := by simp only [phaseDiam, hne, ↓reduceDIte, heq]
  rcases le_total (Θ j) (Θ i) with hle | hle
  · exact ⟨i, j, by rw [hdiam, abs_of_nonneg (sub_nonneg.2 hle)]⟩
  · exact ⟨j, i, by rw [hdiam, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]⟩

lemma continuous_phaseDiam {N : ℕ} : Continuous (fun Θ : Fin N → ℝ ↦ phaseDiam Θ) := by
  have haux : ∀ (s : Finset (Fin N × Fin N)) (hs : s.Nonempty),
      Continuous (fun Θ : Fin N → ℝ ↦ s.sup' hs fun p ↦ |Θ p.1 - Θ p.2|) := by
    classical
    intro s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton p =>
      simpa [Finset.sup'_singleton] using ((continuous_apply p.1).sub (continuous_apply p.2)).abs
    | cons p s hp hs ih =>
      rw [show (fun Θ : Fin N → ℝ ↦ (Finset.cons p s hp).sup' _ fun q ↦ |Θ q.1 - Θ q.2|) =
        fun Θ ↦ max |Θ p.1 - Θ p.2| (s.sup' hs fun q ↦ |Θ q.1 - Θ q.2|) from funext fun Θ ↦
          Finset.sup'_cons (H := hs) (f := fun q : Fin N × Fin N ↦ |Θ q.1 - Θ q.2|)]
      exact (((continuous_apply p.1).sub (continuous_apply p.2)).abs).max ih
  by_cases hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty
  · simpa [phaseDiam, hne] using haux Finset.univ hne
  · simpa [phaseDiam, hne] using continuous_const

/-- Interaction parameters and coupling functions of the `N`-particle Kuramoto-type swarmalator
system in `ℝ^d` (`\eqref{B-5}`–`\eqref{B-6}`, Section 2.2). -/
@[ext]
structure SwarmalatorCoupling (N d : ℕ) where
  /-- Number of particles satisfies `2 ≤ N`. -/
  hN : 2 ≤ N
  /-- Attractive force exponent `α`. -/
  α : ℝ
  /-- Repulsive force exponent `β`. -/
  β : ℝ
  /-- Phase-position interaction exponent `γ`. -/
  γ : ℝ
  /-- Phase coupling strength `κ`. -/
  κ : ℝ
  /-- Lower bound `1 ≤ α` (`\eqref{B-6}`). -/
  hα : 1 ≤ α
  /-- Dominance of short-range repulsion `α < β` (`\eqref{B-6}`). -/
  hαβ : α < β
  /-- Intrinsic natural spatial velocities `w_i ∈ ℝ^d` (`\eqref{B-5}`). -/
  w : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Intrinsic natural oscillation frequencies `ν_i ∈ ℝ` (`\eqref{B-5}`). -/
  ν : Fin N → ℝ
  /-- Attractive phase-coupling function `Ψ̃_a` (`\eqref{B-5}`). -/
  Ψa : ℝ → ℝ
  /-- Repulsive phase-coupling function `Ψ̃_r` (`\eqref{B-5}`). -/
  Ψr : ℝ → ℝ
  /-- Positive lower bound `m_a` on `Ψ̃_a` (`\eqref{B-6}`). -/
  ma : ℝ
  /-- Upper bound `M_a` on `Ψ̃_a` (`\eqref{B-6}`). -/
  Ma : ℝ
  /-- Positive lower bound `m_r` on `Ψ̃_r` (`\eqref{B-6}`). -/
  mr : ℝ
  /-- Upper bound `M_r` on `Ψ̃_r` (`\eqref{B-6}`). -/
  Mr : ℝ
  /-- Positivity of `m_a`. -/
  hma : 0 < ma
  /-- Positivity of `m_r`. -/
  hmr : 0 < mr
  /-- Evenness of `Ψ̃_a`. -/
  hΨa_even : ∀ θ, Ψa (-θ) = Ψa θ
  /-- Evenness of `Ψ̃_r`. -/
  hΨr_even : ∀ θ, Ψr (-θ) = Ψr θ
  /-- Uniform bounds `m_a ≤ Ψ̃_a(θ) ≤ M_a`. -/
  hΨa_mem : ∀ θ, Ψa θ ∈ Icc ma Ma
  /-- Uniform bounds `m_r ≤ Ψ̃_r(θ) ≤ M_r`. -/
  hΨr_mem : ∀ θ, Ψr θ ∈ Icc mr Mr
  /-- Lipschitz continuity of `Ψ̃_a`. -/
  hΨa_lip : ∃ K : ℝ≥0, LipschitzWith K Ψa
  /-- Lipschitz continuity of `Ψ̃_r`. -/
  hΨr_lip : ∃ K : ℝ≥0, LipschitzWith K Ψr

/-- Concrete Kuramoto-cosine swarmalator specialization (`\eqref{B-8}`, lines 328–338):
`Ψ̃_a(θ) = 1 + J cos θ` and `Ψ̃_r(θ) = 1` for `|J| < 1`. -/
noncomputable def kuramotoSwarmalatorCoupling {N d : ℕ} (hN : 2 ≤ N)
    (α β γ κ J : ℝ) (hα : 1 ≤ α) (hαβ : α < β) (hJ : |J| < 1)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (ν : Fin N → ℝ) : SwarmalatorCoupling N d where
  hN := hN; α := α; β := β; γ := γ; κ := κ; hα := hα; hαβ := hαβ; w := w; ν := ν
  Ψa := fun θ ↦ 1 + J * Real.cos θ; Ψr := fun _ ↦ 1
  ma := 1 - |J|; Ma := 1 + |J|; mr := 1; Mr := 1; hma := sub_pos.2 hJ; hmr := one_pos
  hΨa_even := fun θ ↦ by rw [Real.cos_neg]
  hΨr_even := fun _ ↦ rfl
  hΨa_mem := fun θ ↦ by
    have hp := abs_le.1 ((abs_mul J (Real.cos θ)).trans_le
      (mul_le_of_le_one_right (abs_nonneg J) (Real.abs_cos_le_one θ)))
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  hΨr_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩
  hΨa_lip := ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show 1 + J * Real.cos x - (1 + J * Real.cos y) = J * (Real.cos x - Real.cos y) by ring,
      abs_mul]
    have hc := Real.lipschitzWith_cos.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hc
    exact (mul_le_mul_of_nonneg_right hJ.le (abs_nonneg _)).trans (by linarith)⟩
  hΨr_lip := ⟨0, LipschitzWith.const 1⟩

section KuramotoAPI
variable {N d : ℕ} (hN : 2 ≤ N) (α β γ κ J : ℝ) (hα : 1 ≤ α) (hαβ : α < β) (hJ : |J| < 1)
  (w : Fin N → EuclideanSpace ℝ (Fin d)) (ν : Fin N → ℝ)
lemma kuramotoSwarmalatorCoupling_α :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).α = α := by rfl
lemma kuramotoSwarmalatorCoupling_β :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).β = β := by rfl
lemma kuramotoSwarmalatorCoupling_κ :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).κ = κ := by rfl
lemma kuramotoSwarmalatorCoupling_w :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).w = w := by rfl
lemma kuramotoSwarmalatorCoupling_ν :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).ν = ν := by rfl
lemma kuramotoSwarmalatorCoupling_Ψa (θ : ℝ) :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).Ψa θ = 1 + J * Real.cos θ := by rfl
lemma kuramotoSwarmalatorCoupling_Ψr (θ : ℝ) :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).Ψr θ = 1 := by rfl
lemma kuramotoSwarmalatorCoupling_ma :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).ma = 1 - |J| := by rfl
lemma kuramotoSwarmalatorCoupling_Mr :
    (kuramotoSwarmalatorCoupling hN α β γ κ J hα hαβ hJ w ν).Mr = 1 := by rfl
end KuramotoAPI

section CouplingAPI
variable {N d : ℕ} (S : SwarmalatorCoupling N d)
lemma SwarmalatorCoupling.Ma_pos : 0 < S.Ma := by
  exact S.hma.trans_le ((S.hΨa_mem 0).1.trans (S.hΨa_mem 0).2)
lemma SwarmalatorCoupling.Mr_pos : 0 < S.Mr := by
  exact S.hmr.trans_le ((S.hΨr_mem 0).1.trans (S.hΨr_mem 0).2)
lemma SwarmalatorCoupling.one_lt_β : 1 < S.β := by linarith [S.hα, S.hαβ]
lemma SwarmalatorCoupling.β_pos : 0 < S.β := by linarith [S.hα, S.hαβ]
lemma SwarmalatorCoupling.β_sub_α_pos : 0 < S.β - S.α := by exact sub_pos.2 S.hαβ
lemma SwarmalatorCoupling.β_sub_one_pos : 0 < S.β - 1 := by linarith [S.hα, S.hαβ]
lemma SwarmalatorCoupling.N_pos (S : SwarmalatorCoupling N d) : 0 < (N : ℝ) := by
  exact_mod_cast lt_of_lt_of_le zero_lt_two S.hN
/-- Lower-bound dissipation coefficient `γ₁ = 2 m_a / N` (`\eqref{B-7-2}`). -/
noncomputable def SwarmalatorCoupling.gamma1 : ℝ := 2 * S.ma / N
/-- Upper-bound repulsion coefficient `γ₂ = 2 M_r / N` (`\eqref{B-7-2}`). -/
noncomputable def SwarmalatorCoupling.gamma2 : ℝ := 2 * S.Mr / N
/-- Velocity spread diameter `γ₃ = max_{i,j} ‖w_i - w_j‖` (`\eqref{B-7-2}`). -/
noncomputable def SwarmalatorCoupling.velDiam : ℝ := maxDist S.w
/-- Intrinsic frequency diameter `D(ν) = max_{i,j} |ν_i - ν_j|`. -/
noncomputable def SwarmalatorCoupling.freqDiam : ℝ := phaseDiam S.ν
/-- Auxiliary positive constant `B̃ = m_r / (2 (M_a + M_r) + D(w))` (`\eqref{B-7}`). -/
noncomputable def SwarmalatorCoupling.Btilde : ℝ := S.mr / (2 * (S.Ma + S.Mr) + S.velDiam)
/-- Literal parameter `Λ` printed in `\eqref{B-7}` (`SIR.tex` line 273). -/
noncomputable def SwarmalatorCoupling.swarmLambda (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let Q : ℝ := numPairs N
  (1 / 2 : ℝ) ^ Q * (max (minDist X₀) 1) ^ Q *
    (max ((S.mr / (2 * S.Ma)) ^ (1 / (S.β - S.α))) 1) ^ Q * (S.Btilde / N) ^ (Q / (S.β - 1))
/-- Scalar diameter-rate function `y ↦ -γ₁ y^{1 - α} + γ₂ y^{1 - β} + γ₃` of `\eqref{B-7-2}`. -/
noncomputable def SwarmalatorCoupling.diamRate (y : ℝ) : ℝ :=
  -S.gamma1 * y ^ (1 - S.α) + S.gamma2 * y ^ (1 - S.β) + S.velDiam
/-- Critical radius `y_c = ((γ₂ (β - 1)) / (γ₁ (α - 1)))^{1 / (β - α)}` minimizing `diamRate`. -/
noncomputable def SwarmalatorCoupling.critDiam : ℝ :=
  ((S.gamma2 * (S.β - 1)) / (S.gamma1 * (S.α - 1))) ^ (1 / (S.β - S.α))
lemma SwarmalatorCoupling.gamma1_pos : 0 < S.gamma1 := by
  exact div_pos (mul_pos two_pos S.hma) S.N_pos
lemma SwarmalatorCoupling.gamma2_pos : 0 < S.gamma2 := by
  exact div_pos (mul_pos two_pos S.Mr_pos) S.N_pos
lemma SwarmalatorCoupling.gamma1_le_ma : S.gamma1 ≤ S.ma := by
  rw [SwarmalatorCoupling.gamma1, div_le_iff₀ S.N_pos]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast S.hN
  nlinarith [S.hma]
lemma SwarmalatorCoupling.velDiam_nonneg : 0 ≤ S.velDiam := by exact maxDist_nonneg S.w
lemma SwarmalatorCoupling.Btilde_pos : 0 < S.Btilde := by
  exact div_pos S.hmr (by linarith [S.Ma_pos, S.Mr_pos, S.velDiam_nonneg])
lemma SwarmalatorCoupling.critDiam_pos (hα1 : 1 < S.α) : 0 < S.critDiam := by
  exact Real.rpow_pos_of_pos (div_pos (mul_pos S.gamma2_pos S.β_sub_one_pos)
    (mul_pos S.gamma1_pos (sub_pos.2 hα1))) _
lemma SwarmalatorCoupling.swarmLambda_pos (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 < S.swarmLambda X₀ := by
  dsimp [SwarmalatorCoupling.swarmLambda]
  have h1 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (numPairs N)
  have h2 := Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos : 0 < max (minDist X₀) 1) (numPairs N)
  have h3 := Real.rpow_pos_of_pos
    (lt_max_of_lt_right one_pos : 0 < max ((S.mr / (2 * S.Ma)) ^ (1 / (S.β - S.α))) 1) (numPairs N)
  have h4 := Real.rpow_pos_of_pos (div_pos S.Btilde_pos S.N_pos) ((numPairs N : ℝ) / (S.β - 1))
  positivity
lemma SwarmalatorCoupling.gamma1_def : S.gamma1 = 2 * S.ma / N := by rfl
lemma SwarmalatorCoupling.gamma2_def : S.gamma2 = 2 * S.Mr / N := by rfl
lemma SwarmalatorCoupling.velDiam_def : S.velDiam = maxDist S.w := by rfl
lemma SwarmalatorCoupling.freqDiam_def : S.freqDiam = phaseDiam S.ν := by rfl
lemma SwarmalatorCoupling.Btilde_def : S.Btilde = S.mr / (2 * (S.Ma + S.Mr) + S.velDiam) := by rfl
lemma SwarmalatorCoupling.swarmLambda_def (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    let Q : ℝ := numPairs N
    S.swarmLambda X₀ = (1 / 2 : ℝ) ^ Q * (max (minDist X₀) 1) ^ Q *
      (max ((S.mr / (2 * S.Ma)) ^ (1 / (S.β - S.α))) 1) ^ Q *
        (S.Btilde / N) ^ (Q / (S.β - 1)) := by rfl
lemma SwarmalatorCoupling.diamRate_def (y : ℝ) :
    S.diamRate y = -S.gamma1 * y ^ (1 - S.α) + S.gamma2 * y ^ (1 - S.β) + S.velDiam := by rfl
lemma SwarmalatorCoupling.critDiam_def :
    S.critDiam = ((S.gamma2 * (S.β - 1)) / (S.gamma1 * (S.α - 1))) ^ (1 / (S.β - S.α)) := by rfl
end CouplingAPI

/-- Spatial velocity vector field of particle `i` in `\eqref{B-5}_1`. -/
noncomputable def swarmPosDeriv {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (Θ : Fin N → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  S.w i + ((1 : ℝ) / N) • ∑ j ∈ Finset.univ.erase i,
    (S.Ψa (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.α) -
      S.Ψr (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.β)) • (X j - X i)

/-- Phase velocity of particle `i` in `\eqref{B-5}_2`. -/
noncomputable def swarmPhaseDeriv {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (Θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  S.ν i + (S.κ / N) * ∑ j ∈ Finset.univ.erase i, Real.sin (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.γ)

lemma swarmPosDeriv_def {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (Θ : Fin N → ℝ) (i : Fin N) :
    swarmPosDeriv S X Θ i = S.w i + ((1 : ℝ) / N) • ∑ j ∈ Finset.univ.erase i,
      (S.Ψa (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.α) -
        S.Ψr (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.β)) • (X j - X i) := by rfl

lemma swarmPhaseDeriv_def {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (Θ : Fin N → ℝ) (i : Fin N) :
    swarmPhaseDeriv S X Θ i = S.ν i + (S.κ / N) * ∑ j ∈ Finset.univ.erase i,
      Real.sin (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.γ) := by rfl

lemma sum_swarmPosDeriv {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (Θ : Fin N → ℝ) :
    ∑ i : Fin N, swarmPosDeriv S X Θ i = ∑ i : Fin N, S.w i := by
  let K : Fin N → Fin N → ℝ := fun i j ↦
    S.Ψa (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.α) - S.Ψr (Θ j - Θ i) * ‖X j - X i‖ ^ (-S.β)
  have hK : ∀ i j, K i j = K j i := fun i j ↦ by
    dsimp [K]; rw [show Θ i - Θ j = -(Θ j - Θ i) by ring, S.hΨa_even, S.hΨr_even, norm_sub_rev]
  have hdiag : ∀ i, ∑ j ∈ Finset.univ.erase i, K i j • (X j - X i) =
      ∑ j : Fin N, K i j • (X j - X i) := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, smul_zero, zero_add]
  have hneg : ∑ i : Fin N, ∑ j : Fin N, K i j • (X j - X i) =
      -(∑ i : Fin N, ∑ j : Fin N, K i j • (X j - X i)) := by
    calc ∑ i : Fin N, ∑ j : Fin N, K i j • (X j - X i)
        = ∑ j : Fin N, ∑ i : Fin N, -(K j i • (X i - X j)) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i _ ↦ by rw [hK i j, ← smul_neg, neg_sub]
      _ = -(∑ j : Fin N, ∑ i : Fin N, K j i • (X i - X j)) := by simp only [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, K i j • (X j - X i) = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _
  simp only [swarmPosDeriv, Finset.sum_add_distrib, ← Finset.smul_sum]
  change (∑ x : Fin N, S.w x) + ((1 : ℝ) / N) •
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K i j • (X j - X i)) = ∑ i : Fin N, S.w i
  simp_rw [hdiag]; rw [smul_eq_zero.1 h2 |>.resolve_left two_ne_zero, smul_zero, add_zero]

/-- Global non-collisional classical solution predicate for `\eqref{B-5}` on `[0, ∞)`. -/
def IsSwarmalatorSolution {N d : ℕ} (S : SwarmalatorCoupling N d)
    (X₀ : Fin N → EuclideanSpace ℝ (Fin d)) (Θ₀ : Fin N → ℝ)
    (X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (Θ : ℝ → Fin N → ℝ) : Prop :=
  (∀ t ≥ 0, IsNoncollisional (X t)) ∧ ContinuousOn X (Ici 0) ∧ ContinuousOn Θ (Ici 0) ∧
  X 0 = X₀ ∧ Θ 0 = Θ₀ ∧
  (∀ t ∈ Ici 0, ∀ i, HasDerivWithinAt (fun s ↦ X s i) (swarmPosDeriv S (X t) (Θ t) i) (Ici 0) t) ∧
  (∀ t ∈ Ici 0, ∀ i, HasDerivWithinAt (fun s ↦ Θ s i) (swarmPhaseDeriv S (X t) (Θ t) i) (Ici 0) t)

@[grind =]
lemma isSwarmalatorSolution_iff {N d : ℕ} {S : SwarmalatorCoupling N d}
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ} :
    IsSwarmalatorSolution S X₀ Θ₀ X Θ ↔
      (∀ t ≥ 0, IsNoncollisional (X t)) ∧ ContinuousOn X (Ici 0) ∧ ContinuousOn Θ (Ici 0) ∧
      X 0 = X₀ ∧ Θ 0 = Θ₀ ∧
      (∀ t ∈ Ici 0, ∀ i,
        HasDerivWithinAt (fun s ↦ X s i) (swarmPosDeriv S (X t) (Θ t) i) (Ici 0) t) ∧
      (∀ t ∈ Ici 0, ∀ i,
        HasDerivWithinAt (fun s ↦ Θ s i) (swarmPhaseDeriv S (X t) (Θ t) i) (Ici 0) t) := by
  rfl

section SwarmSolutionAPI
variable {N d : ℕ} {S : SwarmalatorCoupling N d} {X₀ : Fin N → EuclideanSpace ℝ (Fin d)}
  {Θ₀ : Fin N → ℝ} {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
lemma IsSwarmalatorSolution.noncollisional (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) {t : ℝ}
    (ht : 0 ≤ t) : IsNoncollisional (X t) := by exact h.1 t ht
lemma IsSwarmalatorSolution.continuousOn_X (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) :
    ContinuousOn X (Ici 0) := by exact h.2.1
lemma IsSwarmalatorSolution.continuousOn_Θ (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) :
    ContinuousOn Θ (Ici 0) := by exact h.2.2.1
lemma IsSwarmalatorSolution.X_zero (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) : X 0 = X₀ := by
  exact h.2.2.2.1
lemma IsSwarmalatorSolution.Θ_zero (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) : Θ 0 = Θ₀ := by
  exact h.2.2.2.2.1
lemma IsSwarmalatorSolution.hasDerivWithinAt_X (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ X s i) (swarmPosDeriv S (X t) (Θ t) i) (Ici 0) t := by
  exact h.2.2.2.2.2.1 t ht i
lemma IsSwarmalatorSolution.hasDerivWithinAt_Θ (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ Θ s i) (swarmPhaseDeriv S (X t) (Θ t) i) (Ici 0) t := by
  exact h.2.2.2.2.2.2 t ht i
lemma IsSwarmalatorSolution.hasDerivAt_X (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) {t : ℝ}
    (ht : 0 < t) (i : Fin N) : HasDerivAt (fun s ↦ X s i) (swarmPosDeriv S (X t) (Θ t) i) t := by
  exact (h.hasDerivWithinAt_X ht.le i).hasDerivAt (Ici_mem_nhds ht)
lemma IsSwarmalatorSolution.hasDerivAt_Θ (h : IsSwarmalatorSolution S X₀ Θ₀ X Θ) {t : ℝ}
    (ht : 0 < t) (i : Fin N) :
    HasDerivAt (fun s ↦ Θ s i) (swarmPhaseDeriv S (X t) (Θ t) i) t := by
  exact (h.hasDerivWithinAt_Θ ht.le i).hasDerivAt (Ici_mem_nhds ht)
end SwarmSolutionAPI

end Papers.arxiv_2110_15539
