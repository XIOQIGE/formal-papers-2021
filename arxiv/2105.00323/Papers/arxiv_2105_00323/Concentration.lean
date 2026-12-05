module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.LinearCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pairwise-Independent Bernoulli Chebyshev Concentration on `globalStateCachePMF`

This module establishes the finite-blocklength law-of-large-numbers concentration bounds on
`globalStateCachePMF` used across all achievability protocols of `arXiv:2105.00323v1`:

1. `pmf_pairwise_bernoulli_chebyshev`: general variance/Markov bound
   $\Pr(|\#\{i \in I \mid A_i = \mathrm{true}\} - |I| q| \ge \Delta) \le |I| / (4 \Delta^2)$ for
   pairwise-independent Boolean events on a finite `PMF`.
2. `sum_globalStateCachePMF_eq`: iterated expectation formula over the four independent
   `iidBernoulliPMF` components `(s₁, s₂, e₁, e₂)` of `globalStateCachePMF`.
3. `globalStateCachePMF_s1_s2_chebyshev`, `globalStateCachePMF_e1_chebyshev`,
   `globalStateCachePMF_e2_chebyshev`, and `globalStateCachePMF_e2_s_emb_chebyshev`: instantiated
   concentration bounds for joint channel states, cache masks, and Phase I uncoded embeddings.

## Source correspondence

In `main.tex` and `Hetro_BIC.tex`:
- `\label{Section:Achievability_NonBlind}` (lines 687–745),
  `\label{Section:Achievability_Delayed}` (lines 747–845),
  `\label{Section:Achievability_Hetro}` (`Hetro_BIC.tex` lines 1–133),
  `\label{Section:Achievability_Blind}` (lines 872–913),
  `\label{Section:Achievability_BlindInner}` (lines 915–972): law-of-large-numbers concentration
  for i.i.d. Bernoulli erasure and cache-state counts as $n \to \infty$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-- **Pairwise-independent Bernoulli Chebyshev concentration on a finite PMF**: if a family of
Boolean events `A : ι → Ω → Bool` over `I : Finset ι` has common marginal probability `q` and
pairwise product probability `q * q` for distinct indices in `I`, then for every `Δ > 0`,
$\Pr(|\#\{i \in I \mid A_i = \mathrm{true}\} - |I| q| \ge \Delta) \le \frac{|I|}{4 \Delta^2}$. -/
theorem pmf_pairwise_bernoulli_chebyshev {Ω ι : Type*} [Fintype Ω]
    (P : PMF Ω) (I : Finset ι) (A : ι → Ω → Bool) {q Δ : ℝ} (hΔ : 0 < Δ)
    (hmean : ∀ i ∈ I, ∑ ω : Ω, (P ω).toReal * (if A i ω then 1 else 0) = q)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ ω : Ω, (P ω).toReal * (if (A i ω && A j ω) then 1 else 0) = q * q) :
    ∑ ω : Ω,
      (if Δ ≤ |(((I.filter fun i ↦ A i ω = true).card : ℝ) - (I.card : ℝ) * q)| then
        (P ω).toReal else 0) ≤
      (I.card : ℝ) / (4 * Δ ^ 2) := by
  classical
  let X : ι → Ω → ℝ := fun i ω ↦ if A i ω then 1 else 0
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - q
  have hsumY (ω : Ω) :
      ∑ i ∈ I, Y i ω = ((I.filter fun i ↦ A i ω = true).card : ℝ) - (I.card : ℝ) * q := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp only [X, Finset.sum_boole]
  have hX_sq (i : ι) (ω : Ω) : X i ω * X i ω = X i ω := by
    dsimp [X]; cases A i ω <;> norm_num
  have hX_mul (i j : ι) (ω : Ω) : X i ω * X j ω = if (A i ω && A j ω) then 1 else 0 := by
    dsimp [X]; cases A i ω <;> cases A j ω <;> norm_num
  have hcov (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      ∑ ω : Ω, (P ω).toReal * (Y i ω * Y j ω) = if i = j then q * (1 - q) else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hexp (ω : Ω) : (P ω).toReal * (Y i ω * Y i ω) =
          (1 - 2 * q) * ((P ω).toReal * X i ω) + q ^ 2 * (P ω).toReal := by
        dsimp [Y]; linear_combination (P ω).toReal * hX_sq i ω
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [X]
      rw [hmean i hi, P.sum_toReal_eq_one]
      ring
    · simp only [hij, ↓reduceIte]
      have hexp (ω : Ω) : (P ω).toReal * (Y i ω * Y j ω) =
          (P ω).toReal * (if (A i ω && A j ω) then 1 else 0) -
            q * ((P ω).toReal * X i ω) - q * ((P ω).toReal * X j ω) +
            q ^ 2 * (P ω).toReal := by
        dsimp [Y]; rw [← hX_mul i j ω]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [X]
      rw [hpair i hi j hj hij, hmean i hi, hmean j hj, P.sum_toReal_eq_one]
      ring
  have hvar : ∑ ω : Ω, (P ω).toReal * (∑ i ∈ I, Y i ω) ^ 2 = (I.card : ℝ) * (q * (1 - q)) := by
    have hsq (ω : Ω) : (P ω).toReal * (∑ i ∈ I, Y i ω) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, (P ω).toReal * (Y i ω * Y j ω) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
    calc
      ∑ ω : Ω, (P ω).toReal * (∑ i ∈ I, Y i ω) ^ 2
        = ∑ ω : Ω, ∑ i ∈ I, ∑ j ∈ I, (P ω).toReal * (Y i ω * Y j ω) :=
          Finset.sum_congr rfl fun ω _ ↦ hsq ω
      _ = ∑ i ∈ I, ∑ ω : Ω, ∑ j ∈ I, (P ω).toReal * (Y i ω * Y j ω) := Finset.sum_comm
      _ = ∑ i ∈ I, (q * (1 - q)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_comm]
          calc
            ∑ j ∈ I, ∑ ω : Ω, (P ω).toReal * (Y i ω * Y j ω)
              = ∑ j ∈ I, (if i = j then q * (1 - q) else 0) :=
                Finset.sum_congr rfl fun j hj ↦ hcov i hi j hj
            _ = q * (1 - q) := by simp [hi]
      _ = (I.card : ℝ) * (q * (1 - q)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hq_quarter : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hmarkov : Δ ^ 2 * ∑ ω : Ω,
      (if Δ ≤ |∑ i ∈ I, Y i ω| then (P ω).toReal else 0) ≤
      ∑ ω : Ω, (P ω).toReal * (∑ i ∈ I, Y i ω) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hp_nn : 0 ≤ (P ω).toReal := ENNReal.toReal_nonneg
    split_ifs with hge
    · have hsq_le : Δ ^ 2 ≤ (∑ i ∈ I, Y i ω) ^ 2 := by
        rw [← sq_abs (∑ i ∈ I, Y i ω)]
        exact pow_le_pow_left₀ hΔ.le hge 2
      nlinarith
    · rw [mul_zero]
      exact mul_nonneg hp_nn (sq_nonneg _)
  have hΔ2_pos : 0 < 4 * Δ ^ 2 := by positivity
  simp_rw [← hsumY]
  rw [le_div_iff₀ hΔ2_pos]
  have hvar_le : ∑ ω : Ω, (P ω).toReal * (∑ i ∈ I, Y i ω) ^ 2 ≤ (I.card : ℝ) / 4 := by
    rw [hvar]
    have hcard_nn : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  nlinarith

/-- Iterated expectation formula over the four independent `iidBernoulliPMF` components of
`globalStateCachePMF`. -/
theorem sum_globalStateCachePMF_eq {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (F : (Fin n → Bool) → (Fin n → Bool) → (Fin m₂ → Bool) → (Fin m₁ → Bool) → ℝ) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
        F g.s₁ g.s₂ g.e₁ g.e₂ =
      ∑ s₁, (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1 s₁).toReal *
        ∑ s₂, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
          ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
            ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal * F s₁ s₂ e₁ e₂ := by
  rw [← (GlobalStateCache.equivProd n m₁ m₂).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
    Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  simp only [GlobalStateCache.equivProd_symm_apply, globalStateCachePMF_apply, ENNReal.toReal_mul]
  ring

private lemma sum_iidBernoulliPMF_coord_eq_sum {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : Fin n) (φ : Bool → ℝ) :
    ∑ s : Fin n → Bool, (iidBernoulliPMF n δ hδ0 hδ1 s).toReal * φ (s t) =
      ∑ b : Bool, (if b then 1 - δ else δ) * φ b := by
  rw [sum_iidBernoulliPMF_coord hδ0 hδ1 t φ, Fintype.sum_bool]
  simp

/-- Chebyshev concentration on any subset `I : Finset (Fin n)` for joint channel-state indicators
`pred (g.s₁ t) (g.s₂ t) = true`: for `Δ > 0`, the tail probability is at most
`I.card / (4 * Δ ^ 2)`. -/
theorem globalStateCachePMF_s1_s2_chebyshev {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (I : Finset (Fin n)) (pred : Bool → Bool → Bool) {Δ : ℝ} (hΔ : 0 < Δ) :
    let q : ℝ := ∑ b₁ : Bool, ∑ b₂ : Bool,
      (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
        (if pred b₁ b₂ then 1 else 0)
    ∑ g : GlobalStateCache n m₁ m₂,
      (if Δ ≤ |(((I.filter fun t ↦ pred (g.s₁ t) (g.s₂ t) = true).card : ℝ) -
          (I.card : ℝ) * q)| then
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal else 0) ≤
      (I.card : ℝ) / (4 * Δ ^ 2) := by
  intro q
  let P := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  refine pmf_pairwise_bernoulli_chebyshev P I (fun t g ↦ pred (g.s₁ t) (g.s₂ t)) hΔ ?_ ?_
  · intro t _
    rw [sum_globalStateCachePMF_eq (F := fun s₁ s₂ _ _ ↦ if pred (s₁ t) (s₂ t) then 1 else 0)]
    have hs₂ (s₁ : Fin n → Bool) :
        ∑ s₂, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
          ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
            ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
              (if pred (s₁ t) (s₂ t) then (1 : ℝ) else 0) =
          ∑ b₂ : Bool, (if b₂ then 1 - δ₂ else δ₂) *
            (if pred (s₁ t) b₂ then 1 else 0) := by
      simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).sum_toReal_eq_one,
        (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one, one_mul]
      exact sum_iidBernoulliPMF_coord_eq_sum hδ₂0 hδ₂1 t (fun b₂ ↦ if pred (s₁ t) b₂ then 1 else 0)
    simp_rw [hs₂]
    rw [sum_iidBernoulliPMF_coord_eq_sum hδ₁0 hδ₁1 t
      (fun b₁ ↦ ∑ b₂ : Bool, (if b₂ then 1 - δ₂ else δ₂) * (if pred b₁ b₂ then 1 else 0))]
    simp only [q, Fintype.sum_bool]
    ring
  · intro t₁ _ t₂ _ hne
    rw [sum_globalStateCachePMF_eq (F := fun s₁ s₂ _ _ ↦
      if (pred (s₁ t₁) (s₂ t₁) && pred (s₁ t₂) (s₂ t₂)) then 1 else 0)]
    have hs₂ (s₁ : Fin n → Bool) :
        ∑ s₂, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
          ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
            ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
              (if (pred (s₁ t₁) (s₂ t₁) && pred (s₁ t₂) (s₂ t₂)) then (1 : ℝ) else 0) =
          ∑ b₂ : Bool, ∑ c₂ : Bool,
            (if b₂ then 1 - δ₂ else δ₂) * (if c₂ then 1 - δ₂ else δ₂) *
              (if (pred (s₁ t₁) b₂ && pred (s₁ t₂) c₂) then 1 else 0) := by
      simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).sum_toReal_eq_one,
        (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one, one_mul]
      exact sum_iidBernoulliPMF_pair hδ₂0 hδ₂1 hne
        (fun b₂ c₂ ↦ if (pred (s₁ t₁) b₂ && pred (s₁ t₂) c₂) then 1 else 0)
    simp_rw [hs₂]
    rw [sum_iidBernoulliPMF_pair hδ₁0 hδ₁1 hne (fun b₁ c₁ ↦
      ∑ b₂ : Bool, ∑ c₂ : Bool,
        (if b₂ then 1 - δ₂ else δ₂) * (if c₂ then 1 - δ₂ else δ₂) *
          (if (pred b₁ b₂ && pred c₁ c₂) then 1 else 0))]
    have hand (a b : Bool) :
        (if (a && b) then (1 : ℝ) else 0) = (if a then 1 else 0) * (if b then 1 else 0) := by
      cases a <;> cases b <;> norm_num
    simp_rw [hand]
    simp only [q, Fintype.sum_bool]
    ring

/-- Chebyshev concentration for `g.e₁` (`Fin m₂`) under `globalStateCachePMF`. -/
theorem globalStateCachePMF_e1_chebyshev {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (b₀ : Bool) {Δ : ℝ} (hΔ : 0 < Δ) :
    let q : ℝ := if b₀ then 1 - ε₁ else ε₁
    ∑ g : GlobalStateCache n m₁ m₂,
      (if Δ ≤ |(((Finset.univ.filter fun ℓ : Fin m₂ ↦ g.e₁ ℓ = b₀).card : ℝ) -
          (m₂ : ℝ) * q)| then
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal else 0) ≤
      (m₂ : ℝ) / (4 * Δ ^ 2) := by
  intro q
  let P := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hcard : ((Finset.univ : Finset (Fin m₂)).card : ℝ) = (m₂ : ℝ) := by simp
  rw [← hcard]
  have hfilt (g : GlobalStateCache n m₁ m₂) :
      (Finset.univ.filter fun ℓ : Fin m₂ ↦ g.e₁ ℓ = b₀) =
        Finset.univ.filter fun ℓ : Fin m₂ ↦ (g.e₁ ℓ == b₀) = true := by
    ext ℓ; simp
  simp_rw [hfilt]
  refine pmf_pairwise_bernoulli_chebyshev P Finset.univ (fun ℓ g ↦ g.e₁ ℓ == b₀) hΔ ?_ ?_
  · intro ℓ _
    rw [sum_globalStateCachePMF_eq (F := fun _ _ e₁ _ ↦ if (e₁ ℓ == b₀) then 1 else 0)]
    have he₁ :
        ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
          ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
            (if (e₁ ℓ == b₀) then (1 : ℝ) else 0) = q := by
      simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).sum_toReal_eq_one, one_mul]
      rw [sum_iidBernoulliPMF_coord hε₁0 hε₁1 ℓ (fun b ↦ if (b == b₀) then 1 else 0)]
      dsimp [q]; cases b₀ <;> simp
    simp_rw [he₁, ← Finset.sum_mul, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).sum_toReal_eq_one, one_mul]
  · intro ℓ₁ _ ℓ₂ _ hne
    rw [sum_globalStateCachePMF_eq
      (F := fun _ _ e₁ _ ↦ if ((e₁ ℓ₁ == b₀) && (e₁ ℓ₂ == b₀)) then 1 else 0)]
    have he₁ :
        ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
          ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
            (if ((e₁ ℓ₁ == b₀) && (e₁ ℓ₂ == b₀)) then (1 : ℝ) else 0) = q * q := by
      simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).sum_toReal_eq_one, one_mul]
      rw [sum_iidBernoulliPMF_pair hε₁0 hε₁1 hne
        (fun b₁ b₂ ↦ if ((b₁ == b₀) && (b₂ == b₀)) then 1 else 0)]
      cases b₀ <;> simp [q]
    simp_rw [he₁, ← Finset.sum_mul, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).sum_toReal_eq_one, one_mul]

/-- Chebyshev concentration for `g.e₂` (`Fin m₁`) under `globalStateCachePMF`. -/
theorem globalStateCachePMF_e2_chebyshev {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (b₀ : Bool) {Δ : ℝ} (hΔ : 0 < Δ) :
    let q : ℝ := if b₀ then 1 - ε₂ else ε₂
    ∑ g : GlobalStateCache n m₁ m₂,
      (if Δ ≤ |(((Finset.univ.filter fun ℓ : Fin m₁ ↦ g.e₂ ℓ = b₀).card : ℝ) -
          (m₁ : ℝ) * q)| then
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal else 0) ≤
      (m₁ : ℝ) / (4 * Δ ^ 2) := by
  intro q
  let P := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hcard : ((Finset.univ : Finset (Fin m₁)).card : ℝ) = (m₁ : ℝ) := by simp
  rw [← hcard]
  have hfilt (g : GlobalStateCache n m₁ m₂) :
      (Finset.univ.filter fun ℓ : Fin m₁ ↦ g.e₂ ℓ = b₀) =
        Finset.univ.filter fun ℓ : Fin m₁ ↦ (g.e₂ ℓ == b₀) = true := by
    ext ℓ; simp
  simp_rw [hfilt]
  refine pmf_pairwise_bernoulli_chebyshev P Finset.univ (fun ℓ g ↦ g.e₂ ℓ == b₀) hΔ ?_ ?_
  · intro ℓ _
    rw [sum_globalStateCachePMF_eq (F := fun _ _ _ e₂ ↦ if (e₂ ℓ == b₀) then 1 else 0)]
    have he₂ :
        ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
          (if (e₂ ℓ == b₀) then (1 : ℝ) else 0) = q := by
      rw [sum_iidBernoulliPMF_coord hε₂0 hε₂1 ℓ (fun b ↦ if (b == b₀) then 1 else 0)]
      dsimp [q]; cases b₀ <;> simp
    simp_rw [he₂, ← Finset.sum_mul, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).sum_toReal_eq_one, one_mul]
  · intro ℓ₁ _ ℓ₂ _ hne
    rw [sum_globalStateCachePMF_eq
      (F := fun _ _ _ e₂ ↦ if ((e₂ ℓ₁ == b₀) && (e₂ ℓ₂ == b₀)) then 1 else 0)]
    have he₂ :
        ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
          (if ((e₂ ℓ₁ == b₀) && (e₂ ℓ₂ == b₀)) then (1 : ℝ) else 0) = q * q := by
      rw [sum_iidBernoulliPMF_pair hε₂0 hε₂1 hne
        (fun b₁ b₂ ↦ if ((b₁ == b₀) && (b₂ == b₀)) then 1 else 0)]
      cases b₀ <;> simp [q]
    simp_rw [he₂, ← Finset.sum_mul, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).sum_toReal_eq_one, one_mul]

/-- Joint `(g.e₂ ℓ, g.s₁ (emb ℓ), g.s₂ (emb ℓ))` Chebyshev concentration along any embedding
`emb : Fin m₁ ↪ Fin n` (used for Appendix C's Phase I uncoded $W_1$ transmission). -/
theorem globalStateCachePMF_e2_s_emb_chebyshev {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (emb : Fin m₁ ↪ Fin n) (pred : Bool → Bool → Bool → Bool) {Δ : ℝ} (hΔ : 0 < Δ) :
    let q : ℝ := ∑ be : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      (if be then 1 - ε₂ else ε₂) * (if b₁ then 1 - δ₁ else δ₁) *
        (if b₂ then 1 - δ₂ else δ₂) * (if pred be b₁ b₂ then 1 else 0)
    ∑ g : GlobalStateCache n m₁ m₂,
      (if Δ ≤ |(((Finset.univ.filter fun ℓ : Fin m₁ ↦
            pred (g.e₂ ℓ) (g.s₁ (emb ℓ)) (g.s₂ (emb ℓ)) = true).card : ℝ) -
          (m₁ : ℝ) * q)| then
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal else 0) ≤
      (m₁ : ℝ) / (4 * Δ ^ 2) := by
  intro q
  let P := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hcard : ((Finset.univ : Finset (Fin m₁)).card : ℝ) = (m₁ : ℝ) := by simp
  rw [← hcard]
  refine pmf_pairwise_bernoulli_chebyshev P Finset.univ
    (fun ℓ g ↦ pred (g.e₂ ℓ) (g.s₁ (emb ℓ)) (g.s₂ (emb ℓ))) hΔ ?_ ?_
  · intro ℓ _
    rw [sum_globalStateCachePMF_eq (F := fun s₁ s₂ _ e₂ ↦
      if pred (e₂ ℓ) (s₁ (emb ℓ)) (s₂ (emb ℓ)) then 1 else 0)]
    have he₂ (s₁ s₂ : Fin n → Bool) :
        ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
          ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
            (if pred (e₂ ℓ) (s₁ (emb ℓ)) (s₂ (emb ℓ)) then (1 : ℝ) else 0) =
          ∑ be : Bool, (if be then 1 - ε₂ else ε₂) *
            (if pred be (s₁ (emb ℓ)) (s₂ (emb ℓ)) then 1 else 0) := by
      simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one, one_mul]
      exact sum_iidBernoulliPMF_coord_eq_sum hε₂0 hε₂1 ℓ
        (fun be ↦ if pred be (s₁ (emb ℓ)) (s₂ (emb ℓ)) then 1 else 0)
    have hs₂ (s₁ : Fin n → Bool) :
        ∑ s₂, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
          ∑ be : Bool, (if be then 1 - ε₂ else ε₂) *
            (if pred be (s₁ (emb ℓ)) (s₂ (emb ℓ)) then (1 : ℝ) else 0) =
          ∑ b₂ : Bool, (if b₂ then 1 - δ₂ else δ₂) *
            ∑ be : Bool, (if be then 1 - ε₂ else ε₂) *
              (if pred be (s₁ (emb ℓ)) b₂ then 1 else 0) :=
      sum_iidBernoulliPMF_coord_eq_sum hδ₂0 hδ₂1 (emb ℓ)
        (fun b₂ ↦ ∑ be : Bool, (if be then 1 - ε₂ else ε₂) *
          (if pred be (s₁ (emb ℓ)) b₂ then 1 else 0))
    simp_rw [he₂, hs₂]
    rw [sum_iidBernoulliPMF_coord_eq_sum hδ₁0 hδ₁1 (emb ℓ)
      (fun b₁ ↦ ∑ b₂ : Bool, (if b₂ then 1 - δ₂ else δ₂) *
        ∑ be : Bool, (if be then 1 - ε₂ else ε₂) * (if pred be b₁ b₂ then 1 else 0))]
    simp only [q, Fintype.sum_bool]
    ring
  · intro ℓ₁ _ ℓ₂ _ hne
    have hemb_ne : emb ℓ₁ ≠ emb ℓ₂ := fun h ↦ hne (emb.injective h)
    rw [sum_globalStateCachePMF_eq (F := fun s₁ s₂ _ e₂ ↦
      if (pred (e₂ ℓ₁) (s₁ (emb ℓ₁)) (s₂ (emb ℓ₁)) &&
          pred (e₂ ℓ₂) (s₁ (emb ℓ₂)) (s₂ (emb ℓ₂))) then 1 else 0)]
    have he₂ (s₁ s₂ : Fin n → Bool) :
        ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
          ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
            (if (pred (e₂ ℓ₁) (s₁ (emb ℓ₁)) (s₂ (emb ℓ₁)) &&
                pred (e₂ ℓ₂) (s₁ (emb ℓ₂)) (s₂ (emb ℓ₂))) then (1 : ℝ) else 0) =
          ∑ be₁ : Bool, ∑ be₂ : Bool,
            (if be₁ then 1 - ε₂ else ε₂) * (if be₂ then 1 - ε₂ else ε₂) *
              (if (pred be₁ (s₁ (emb ℓ₁)) (s₂ (emb ℓ₁)) &&
                  pred be₂ (s₁ (emb ℓ₂)) (s₂ (emb ℓ₂))) then 1 else 0) := by
      simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one, one_mul]
      exact sum_iidBernoulliPMF_pair hε₂0 hε₂1 hne (fun be₁ be₂ ↦
        if (pred be₁ (s₁ (emb ℓ₁)) (s₂ (emb ℓ₁)) &&
            pred be₂ (s₁ (emb ℓ₂)) (s₂ (emb ℓ₂))) then 1 else 0)
    have hs₂ (s₁ : Fin n → Bool) :
        ∑ s₂, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
          ∑ be₁ : Bool, ∑ be₂ : Bool,
            (if be₁ then 1 - ε₂ else ε₂) * (if be₂ then 1 - ε₂ else ε₂) *
              (if (pred be₁ (s₁ (emb ℓ₁)) (s₂ (emb ℓ₁)) &&
                  pred be₂ (s₁ (emb ℓ₂)) (s₂ (emb ℓ₂))) then (1 : ℝ) else 0) =
          ∑ b₂ : Bool, ∑ c₂ : Bool,
            (if b₂ then 1 - δ₂ else δ₂) * (if c₂ then 1 - δ₂ else δ₂) *
              ∑ be₁ : Bool, ∑ be₂ : Bool,
                (if be₁ then 1 - ε₂ else ε₂) * (if be₂ then 1 - ε₂ else ε₂) *
                  (if (pred be₁ (s₁ (emb ℓ₁)) b₂ &&
                      pred be₂ (s₁ (emb ℓ₂)) c₂) then 1 else 0) :=
      sum_iidBernoulliPMF_pair hδ₂0 hδ₂1 hemb_ne (fun b₂ c₂ ↦
        ∑ be₁ : Bool, ∑ be₂ : Bool,
          (if be₁ then 1 - ε₂ else ε₂) * (if be₂ then 1 - ε₂ else ε₂) *
            (if (pred be₁ (s₁ (emb ℓ₁)) b₂ && pred be₂ (s₁ (emb ℓ₂)) c₂) then 1 else 0))
    simp_rw [he₂, hs₂]
    rw [sum_iidBernoulliPMF_pair hδ₁0 hδ₁1 hemb_ne (fun b₁ c₁ ↦
      ∑ b₂ : Bool, ∑ c₂ : Bool,
        (if b₂ then 1 - δ₂ else δ₂) * (if c₂ then 1 - δ₂ else δ₂) *
          ∑ be₁ : Bool, ∑ be₂ : Bool,
            (if be₁ then 1 - ε₂ else ε₂) * (if be₂ then 1 - ε₂ else ε₂) *
              (if (pred be₁ b₁ b₂ && pred be₂ c₁ c₂) then 1 else 0))]
    have hand (a b : Bool) :
        (if (a && b) then (1 : ℝ) else 0) = (if a then 1 else 0) * (if b then 1 else 0) := by
      cases a <;> cases b <;> norm_num
    simp_rw [hand]
    simp only [q, Fintype.sum_bool]
    ring

end Papers.arxiv_2105_00323

end
