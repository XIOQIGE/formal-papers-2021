module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Bingze, Li Qiong, Mao Haokun, Chen Nan,
   "An efficient hybrid hash based privacy amplification algorithm for quantum key
   distribution", arXiv:2105.13678, https://arxiv.org/abs/2105.13678. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Hashing, Rényi Entropy, and Statistical Distance

This module formalizes the information-theoretic foundations used in Yan, Li, Mao, and Chen,
*An efficient hybrid hash based privacy amplification algorithm for quantum key distribution*
(`arXiv:2105.13678`, `main.tex`), reusing the canonical discrete-probability and universal-hashing
carriers from `Cslib` and `CslibFrontier`:

- Appendix A (`main.tex:493-498`): `δ`-universal `(D; N, M)` hash families and their equivalence
  with `Cslib.Probability.IsUniversalHash` under the uniform seed distribution.
- Appendix B (`main.tex:501-507`): collision probability `Δ_p`, Rényi entropy of order `2`
  `H_Ren(p) = -log₂ Δ_p`, and the Appendix B Lemma `H_Ren(p) ≤ H(p)`.
- Section 3.2.2 (`main.tex:282-294`): conditional collision probability, expected and
  average-collision conditional Rényi entropy, Lemma 1 (`lemma:1`), and Lemma 2 (`lemma:2`).
- Section 3.2.3 (`main.tex:319-338`): Definition 1 (`definition:1`, statistical distance),
  Definition 2 (`definition:2`, `ε`-security), and Lemma 3 (`lemma:3`).
-/

public section

namespace Papers.arxiv_2105_13678

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section UniversalHashing

variable {Seed Seed₁ Seed₂ X Y Y₁ Y₂ : Type*}

/-- Appendix A (`main.tex:495-498`): a `(D; N, M)` hash family indexed by `Seed` is `δ`-universal
when for any two distinct inputs `x₁ ≠ x₂`, at most `δ * |Seed|` seeds make them collide. -/
def IsDeltaUniversalFamily [Fintype Seed] (hash : Seed → X → Y) (δ : ℝ) : Prop :=
  ∀ x₁ x₂ : X, x₁ ≠ x₂ →
    (Nat.card {i : Seed // hash i x₁ = hash i x₂} : ℝ) ≤ δ * (Fintype.card Seed : ℝ)

/-- Under a uniform seed distribution on a nonempty finite family, the counting definition of
Appendix A (`main.tex:497`) is equivalent to `Cslib.Probability.IsUniversalHash` with bound
`ENNReal.ofReal δ` (for `0 ≤ δ`). -/
theorem isDeltaUniversalFamily_iff_isUniversalHash [Fintype Seed] [Nonempty Seed]
    {hash : Seed → X → Y} {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDeltaUniversalFamily hash δ ↔
      IsUniversalHash (PMF.uniformOfFintype Seed) hash (ENNReal.ofReal δ) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard_eq (x₁ x₂ : X) :
      Nat.card {i : Seed // hash i x₁ = hash i x₂} =
        (Finset.univ.filter fun i : Seed => i ∈ {i | hash i x₁ = hash i x₂}).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  constructor
  · intro h x₁ x₂ hne
    rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _),
      PMF.toOuterMeasure_uniformOfFintype_toReal]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hcard_pos, ← hcard_eq]
    exact h x₁ x₂ hne
  · intro h x₁ x₂ hne
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x₁ x₂ hne)
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, ENNReal.toReal_ofReal hδ,
      div_le_iff₀ hcard_pos, ← hcard_eq] at hle
    exact hle

/-- Lemma 2 (`main.tex:291-294`, general seed law): composing an `ε₁`-universal hash family
`f₁ : Seed₁ → X → Y₁` with an `ε₂`-universal hash family `f₂ : Seed₂ → Y₁ → Y₂` under independent
seeds yields an `(ε₁ + ε₂)`-universal hash family from `X` to `Y₂`. -/
theorem lemma2_comp_isUniversalHash {seed₁ : PMF Seed₁} {seed₂ : PMF Seed₂}
    {f₁ : Seed₁ → X → Y₁} {f₂ : Seed₂ → Y₁ → Y₂} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : IsUniversalHash seed₁ f₁ ε₁) (h₂ : IsUniversalHash seed₂ f₂ ε₂) :
    IsUniversalHash (seed₁.bind fun i₁ => seed₂.map (i₁, ·))
      (fun k x => f₂ k.2 (f₁ k.1 x)) (ε₁ + ε₂) := by
  classical
  intro x₁ x₂ hne
  let E : Set (Seed₁ × Seed₂) := {k | f₂ k.2 (f₁ k.1 x₁) = f₂ k.2 (f₁ k.1 x₂)}
  change (seed₁.bind fun i₁ => seed₂.map (i₁, ·)).toOuterMeasure E ≤ ε₁ + ε₂
  rw [PMF.toOuterMeasure_apply]
  have htsum :
      ∑' k : Seed₁ × Seed₂,
          E.indicator (fun k => (seed₁.bind fun i₁ => seed₂.map (i₁, ·)) k) k =
        ∑' i₁ : Seed₁,
          seed₁ i₁ * seed₂.toOuterMeasure {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)} := by
    rw [tsum_prod']
    refine tsum_congr fun i₁ => ?_
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i₂ => ?_
    by_cases hcol : f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)
    · rw [Set.indicator_of_mem (show (i₁, i₂) ∈ E from hcol),
        Set.indicator_of_mem (show i₂ ∈ {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)} from hcol),
        bind_map_prodMk_apply]
    · simp [E, hcol]
  rw [htsum]
  have hpoint (i₁ : Seed₁) :
      seed₁ i₁ * seed₂.toOuterMeasure {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)} ≤
        ({i₁ | f₁ i₁ x₁ = f₁ i₁ x₂} : Set Seed₁).indicator (fun i => seed₁ i) i₁ +
          seed₁ i₁ * ε₂ := by
    by_cases heq : f₁ i₁ x₁ = f₁ i₁ x₂
    · have hle1 : seed₂.toOuterMeasure {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)} ≤ 1 :=
        toOuterMeasure_le_one seed₂ _
      calc
        seed₁ i₁ * seed₂.toOuterMeasure {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)}
            ≤ seed₁ i₁ * 1 := mul_le_mul_right hle1 _
        _ = seed₁ i₁ := mul_one _
        _ ≤ seed₁ i₁ + seed₁ i₁ * ε₂ := le_self_add
        _ = _ := by simp [Set.indicator_of_mem, heq]
    · have hle2 : seed₂.toOuterMeasure {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)} ≤ ε₂ :=
        h₂ (f₁ i₁ x₁) (f₁ i₁ x₂) heq
      calc
        seed₁ i₁ * seed₂.toOuterMeasure {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)}
            ≤ seed₁ i₁ * ε₂ := mul_le_mul_right hle2 _
        _ = _ := by simp [Set.indicator_of_notMem, heq]
  calc
    ∑' i₁ : Seed₁,
        seed₁ i₁ * seed₂.toOuterMeasure {i₂ | f₂ i₂ (f₁ i₁ x₁) = f₂ i₂ (f₁ i₁ x₂)}
        ≤ ∑' i₁ : Seed₁,
            (({i₁ | f₁ i₁ x₁ = f₁ i₁ x₂} : Set Seed₁).indicator (fun i => seed₁ i) i₁ +
              seed₁ i₁ * ε₂) := tsum_le_tsum hpoint
    _ = seed₁.toOuterMeasure {i₁ | f₁ i₁ x₁ = f₁ i₁ x₂} + ε₂ := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right,
            seed₁.tsum_coe, one_mul]
    _ ≤ ε₁ + ε₂ := add_le_add_left (h₁ x₁ x₂ hne) ε₂

/-- Lemma 2 (`main.tex:291-294`, uniform seeds): composing uniform `ε₁`- and `ε₂`-universal
families produces an `(ε₁ + ε₂)`-universal family on the product seed space of size
`|Seed₁| * |Seed₂|`. -/
theorem lemma2_comp_uniform [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂] [Nonempty Seed₂]
    {f₁ : Seed₁ → X → Y₁} {f₂ : Seed₂ → Y₁ → Y₂} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : IsUniversalHash (PMF.uniformOfFintype Seed₁) f₁ ε₁)
    (h₂ : IsUniversalHash (PMF.uniformOfFintype Seed₂) f₂ ε₂) :
    IsUniversalHash (PMF.uniformOfFintype (Seed₁ × Seed₂))
      (fun k x => f₂ k.2 (f₁ k.1 x)) (ε₁ + ε₂) := by
  simpa only [uniformOfFintype_prod] using lemma2_comp_isUniversalHash h₁ h₂

/-- Lemma 2 (`main.tex:291-294`, counting form): if `f₁` is a `δ₁`-universal `(D₁; N, M₁)` family
and `f₂` is a `δ₂`-universal `(D₂; M₁, M₂)` family, then their composition is a
`(δ₁ + δ₂)`-universal `(D₁ * D₂; N, M₂)` family. -/
theorem lemma2_comp_counting [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂] [Nonempty Seed₂]
    {f₁ : Seed₁ → X → Y₁} {f₂ : Seed₂ → Y₁ → Y₂} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : IsDeltaUniversalFamily f₁ δ₁) (h₂ : IsDeltaUniversalFamily f₂ δ₂) :
    IsDeltaUniversalFamily (fun k : Seed₁ × Seed₂ => fun x => f₂ k.2 (f₁ k.1 x)) (δ₁ + δ₂) := by
  rw [isDeltaUniversalFamily_iff_isUniversalHash (add_nonneg hδ₁ hδ₂),
    ENNReal.ofReal_add hδ₁ hδ₂]
  exact lemma2_comp_uniform
    ((isDeltaUniversalFamily_iff_isUniversalHash hδ₁).mp h₁)
    ((isDeltaUniversalFamily_iff_isUniversalHash hδ₂).mp h₂)

end UniversalHashing

section RenyiEntropy

variable {α β Seed X Y : Type*}

/-- Appendix B (`main.tex:504`): collision probability `Δ_p = ∑ x, p(x)^2`, reusing
`Cslib.Probability.PMF.collisionProbability`. -/
noncomputable abbrev collisionProb (p : PMF X) : ℝ :=
  Cslib.Probability.PMF.collisionProbability p

/-- Appendix B (`main.tex:503`): Rényi entropy of order `2`, defined by `H_Ren(p) = -log₂ Δ_p`. -/
noncomputable def renyiEntropy (p : PMF X) : ℝ :=
  -Real.logb 2 (collisionProbability p)

/-- Rényi entropy is nonnegative for every probability mass function. -/
theorem renyiEntropy_nonneg (p : PMF X) : 0 ≤ renyiEntropy p := by
  rw [renyiEntropy, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (collisionProbability_nonneg p)
    (collisionProbability_le_one p)

/-- Rényi entropy of the uniform distribution on a nonempty finite set is `log₂ |X|`. -/
theorem renyiEntropy_uniform [Fintype X] [Nonempty X] :
    renyiEntropy (PMF.uniformOfFintype X) = Real.logb 2 (Fintype.card X) := by
  rw [renyiEntropy, collisionProbability_uniform, Real.logb_inv, neg_neg]

/-- Rényi entropy of a point mass is `0`. -/
@[simp]
theorem renyiEntropy_pure (x : X) : renyiEntropy (PMF.pure x) = 0 := by
  have hcp : collisionProbability (PMF.pure x) = 1 := by
    classical
    rw [collisionProbability, tsum_eq_single x]
    · simp
    · intro y hy
      simp [PMF.pure_apply, hy]
  simp [renyiEntropy, hcp]

/-- Appendix B Lemma (`main.tex:506-507`): for any finite probability distribution `p`, the Rényi
entropy of order `2` is at most the Shannon entropy, `H_Ren(p) ≤ H(p)`. -/
theorem renyiEntropy_le_shannonEntropy [Finite X] (p : PMF X) :
    renyiEntropy p ≤ entropy p := by
  let := Fintype.ofFinite X
  set Δ : ℝ := collisionProbability p
  have hΔ_pos : 0 < Δ := collisionProbability_pos p
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_log : ∑ x : X, (p x).toReal * Real.log (p x).toReal ≤ Real.log Δ := by
    have hpt (x : X) :
        (p x).toReal * Real.log (p x).toReal - (p x).toReal * Real.log Δ ≤
          (p x).toReal ^ 2 / Δ - (p x).toReal := by
      by_cases hx : (p x).toReal = 0
      · simp [hx]
      · have hx_pos : 0 < (p x).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
        have hlog_sub : Real.log ((p x).toReal / Δ) ≤ (p x).toReal / Δ - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hx_pos hΔ_pos)
        rw [Real.log_div hx_pos.ne' hΔ_pos.ne'] at hlog_sub
        have hmul := mul_le_mul_of_nonneg_left hlog_sub hx_pos.le
        have hring : (p x).toReal * ((p x).toReal / Δ - 1) =
            (p x).toReal ^ 2 / Δ - (p x).toReal := by
          ring
        linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      sum_toReal, one_mul] at hsum
    have hcp_sum : ∑ x : X, (p x).toReal ^ 2 = Δ := (collisionProbability_eq_sum p).symm
    rw [hcp_sum, div_self hΔ_pos.ne', sub_self] at hsum
    linarith
  rw [renyiEntropy, entropy_eq_sum, Real.logb, ← neg_div]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Average conditional collision probability `Δ(Y | U) = ∑ u, P(U = u) * Δ(p_{Y | U = u})`
for a joint distribution on `α × β`. -/
noncomputable def condCollisionProb [Fintype α] (joint : PMF (α × β)) : ℝ :=
  ∑ a : α, ((joint.map Prod.fst) a).toReal * collisionProbability (conditionalSnd joint a)

/-- Expansion of `condCollisionProb` as the marginal-weighted sum of conditional collision
probabilities. -/
theorem condCollisionProb_eq_sum [Fintype α] (joint : PMF (α × β)) :
    condCollisionProb joint =
      ∑ a : α, ((joint.map Prod.fst) a).toReal * collisionProbability (conditionalSnd joint a) := by
  rfl

/-- Conditional collision probability is strictly positive. -/
theorem condCollisionProb_pos [Fintype α] (joint : PMF (α × β)) :
    0 < condCollisionProb joint := by
  obtain ⟨a₀, ha₀⟩ := (joint.map Prod.fst).support_nonempty
  have hp_pos : 0 < ((joint.map Prod.fst) a₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha₀) (PMF.apply_ne_top _ _)
  have hterm_pos :
      0 < ((joint.map Prod.fst) a₀).toReal * collisionProbability (conditionalSnd joint a₀) :=
    mul_pos hp_pos (collisionProbability_pos _)
  refine lt_of_lt_of_le hterm_pos ?_
  exact Finset.single_le_sum
    (f := fun a => ((joint.map Prod.fst) a).toReal * collisionProbability (conditionalSnd joint a))
    (fun a _ => mul_nonneg ENNReal.toReal_nonneg (collisionProbability_nonneg _))
    (Finset.mem_univ a₀)

/-- Conditional collision probability for a paired marginal-and-kernel joint distribution. -/
theorem condCollisionProb_bind_pair [Fintype α] (p : PMF α) (kernel : α → PMF β) :
    condCollisionProb (p.bind fun a => (kernel a).map (a, ·)) =
      ∑ a : α, (p a).toReal * collisionProbability (kernel a) := by
  rw [condCollisionProb]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_fst_bind_pair]
  by_cases ha : a ∈ p.support
  · rw [conditionalSnd_bind_pair p kernel a ha]
  · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Conditional Rényi entropy (expected form, matching Stinson 2002 and BBCM 1995):
`H_Ren(Y | U) = ∑ u, P(U = u) * H_Ren(p_{Y | U = u})`. -/
noncomputable def condRenyiEntropy [Fintype α] (joint : PMF (α × β)) : ℝ :=
  ∑ a : α, ((joint.map Prod.fst) a).toReal * renyiEntropy (conditionalSnd joint a)

/-- Average-collision conditional Rényi entropy `-log₂ Δ(Y | U)`. -/
noncomputable def avgCondRenyiEntropy [Fintype α] (joint : PMF (α × β)) : ℝ :=
  -Real.logb 2 (condCollisionProb joint)

/-- Formula relating `avgCondRenyiEntropy` to `condCollisionProb`. -/
theorem avgCondRenyiEntropy_eq_neg_logb [Fintype α] (joint : PMF (α × β)) :
    avgCondRenyiEntropy joint = -Real.logb 2 (condCollisionProb joint) := by
  rfl

/-- Conditional Rényi entropy for a paired marginal-and-kernel joint distribution. -/
theorem condRenyiEntropy_bind_pair [Fintype α] (p : PMF α) (kernel : α → PMF β) :
    condRenyiEntropy (p.bind fun a => (kernel a).map (a, ·)) =
      ∑ a : α, (p a).toReal * renyiEntropy (kernel a) := by
  rw [condRenyiEntropy]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_fst_bind_pair]
  by_cases ha : a ∈ p.support
  · rw [conditionalSnd_bind_pair p kernel a ha]
  · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- By convexity of `-log₂`, the average-collision conditional Rényi entropy lower-bounds the
expected conditional Rényi entropy: `-log₂ Δ(Y | U) ≤ H_Ren(Y | U)`. -/
theorem avgCondRenyiEntropy_le_condRenyiEntropy [Fintype α] (joint : PMF (α × β)) :
    avgCondRenyiEntropy joint ≤ condRenyiEntropy joint := by
  set Δbar : ℝ := condCollisionProb joint
  have hΔbar_pos : 0 < Δbar := condCollisionProb_pos joint
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_log :
      ∑ a : α, ((joint.map Prod.fst) a).toReal *
          Real.log (collisionProbability (conditionalSnd joint a)) ≤
        Real.log Δbar := by
    have hpt (a : α) :
        ((joint.map Prod.fst) a).toReal *
            Real.log (collisionProbability (conditionalSnd joint a)) -
          ((joint.map Prod.fst) a).toReal * Real.log Δbar ≤
          ((joint.map Prod.fst) a).toReal *
            collisionProbability (conditionalSnd joint a) / Δbar -
          ((joint.map Prod.fst) a).toReal := by
      have hcp_pos : 0 < collisionProbability (conditionalSnd joint a) :=
        collisionProbability_pos _
      have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hcp_pos hΔbar_pos)
      rw [Real.log_div hcp_pos.ne' hΔbar_pos.ne'] at hlog_sub
      have hmul := mul_le_mul_of_nonneg_left hlog_sub
        (ENNReal.toReal_nonneg (a := (joint.map Prod.fst) a))
      have hring :
          ((joint.map Prod.fst) a).toReal *
              (collisionProbability (conditionalSnd joint a) / Δbar - 1) =
            ((joint.map Prod.fst) a).toReal *
              collisionProbability (conditionalSnd joint a) / Δbar -
            ((joint.map Prod.fst) a).toReal := by
        ring
      linarith
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      sum_toReal, one_mul] at hsum
    change ∑ a : α, ((joint.map Prod.fst) a).toReal *
        Real.log (collisionProbability (conditionalSnd joint a)) -
        Real.log Δbar ≤ Δbar / Δbar - 1 at hsum
    rw [div_self hΔbar_pos.ne', sub_self] at hsum
    linarith
  rw [avgCondRenyiEntropy, condRenyiEntropy, Real.logb, ← neg_div]
  simp only [renyiEntropy, Real.logb, mul_neg, ← mul_div_assoc, ← Finset.sum_div,
    Finset.sum_neg_distrib, ← neg_div]
  exact div_le_div_of_nonneg_right (neg_le_neg hsum_log) hlog2_pos.le

/-- Conditional Rényi entropy is at most conditional Shannon entropy (`main.tex:280`):
`H_Ren(Y | U) ≤ H(Y | U)`. -/
theorem condRenyiEntropy_le_conditionalEntropy [Fintype α] [Finite β] (joint : PMF (α × β)) :
    condRenyiEntropy joint ≤ conditionalEntropy joint := by
  rw [condRenyiEntropy, conditionalEntropy_eq_sum]
  refine Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (renyiEntropy_le_shannonEntropy _) ENNReal.toReal_nonneg

/-- Average-collision conditional Rényi entropy is at most conditional Shannon entropy. -/
theorem avgCondRenyiEntropy_le_conditionalEntropy [Fintype α] [Finite β] (joint : PMF (α × β)) :
    avgCondRenyiEntropy joint ≤ conditionalEntropy joint :=
  (avgCondRenyiEntropy_le_condRenyiEntropy joint).trans
    (condRenyiEntropy_le_conditionalEntropy joint)

/-- Lemma 1 (`main.tex:282-285`, average-collision conditional Rényi entropy form): for an
`ε`-universal hash family `hash : Seed → X → Y` with independent seed distribution `seed`,
`-log₂ Δ(hash(X) | Seed) ≥ -log₂ (ε + Δ_p)`. -/
theorem lemma1_avgCondRenyiEntropy_ge [Fintype Seed] [Finite X]
    {seed : PMF Seed} {hash : Seed → X → Y} {ε : ℝ≥0∞}
    (hhash : IsUniversalHash seed hash ε) (hε : ε ≠ ⊤) (p : PMF X) :
    -Real.logb 2 (ε.toReal + collisionProbability p) ≤
      avgCondRenyiEntropy (seededHash seed p hash) := by
  have hcp_le : condCollisionProb (seededHash seed p hash) ≤
      ε.toReal + collisionProbability p := by
    have hlaw : seededHash seed p hash =
        seed.bind fun s => (p.map (hash s)).map (s, ·) := by
      simp only [seededHash, PMF.map_comp, Function.comp_def]
    rw [hlaw, condCollisionProb_bind_pair, add_comm]
    exact hhash.collisionProbability_le hε p
  rw [avgCondRenyiEntropy]
  exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (condCollisionProb_pos _) hcp_le)

/-- Lemma 1 (`main.tex:282-285`, expected conditional Rényi entropy form):
`H_Ren(p | u_f) ≥ -log₂ (δ + Δ_p)`. -/
theorem lemma1_condRenyiEntropy_ge [Fintype Seed] [Finite X]
    {seed : PMF Seed} {hash : Seed → X → Y} {ε : ℝ≥0∞}
    (hhash : IsUniversalHash seed hash ε) (hε : ε ≠ ⊤) (p : PMF X) :
    -Real.logb 2 (ε.toReal + collisionProbability p) ≤
      condRenyiEntropy (seededHash seed p hash) :=
  (lemma1_avgCondRenyiEntropy_ge hhash hε p).trans
    (avgCondRenyiEntropy_le_condRenyiEntropy _)

end RenyiEntropy

section CompositionSecurityDefs

variable {W X Y : Type*}

/-- Definition 1 (`main.tex:319-323`): statistical distance between two discrete distributions
`p, q : PMF X`, reusing the `MetricSpace` distance `dist` from
`Cslib.Probability.StatisticalDistance`. -/
noncomputable abbrev statisticalDistance [Fintype X] (p q : PMF X) : ℝ :=
  dist p q

/-- Definition 1 formula (`main.tex:322`): `d(p, q) = (1/2) * ∑ x, |p(x) - q(x)|`. -/
theorem statisticalDistance_eq_half_sum [Fintype X] (p q : PMF X) :
    statisticalDistance p q = (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal| := by
  rw [statisticalDistance, dist_eq]
  ring

/-- Ideal joint distribution pairing the marginal of the public side information `W` with an
independent uniform key on `X`. -/
noncomputable def idealJoint [Fintype X] [Nonempty X] (joint : PMF (W × X)) : PMF (W × X) :=
  (joint.map Prod.fst).bind fun w => (PMF.uniformOfFintype X).map (w, ·)

/-- Definition 2 (`main.tex:326-329`, pointwise form): a distribution `p` on `X` is `ε`-secure
if its statistical distance from the uniform distribution on `X` is at most `ε`. -/
def IsEpsSecure [Fintype X] [Nonempty X] (p : PMF X) (ε : ℝ) : Prop :=
  statisticalDistance p (PMF.uniformOfFintype X) ≤ ε

/-- Definition 2 (`main.tex:326-329`, composable side-information form): a joint distribution
`joint : PMF (W × X)` of side information and key is `ε`-secure with respect to `W` if its
statistical distance from `(W, U_X)` is at most `ε`. -/
def IsJointlyEpsSecure [Fintype W] [Fintype X] [Nonempty X]
    (joint : PMF (W × X)) (ε : ℝ) : Prop :=
  statisticalDistance joint (idealJoint joint) ≤ ε

/-- Characterization of `IsJointlyEpsSecure` as statistical distance to the ideal joint law. -/
theorem isJointlyEpsSecure_iff [Fintype W] [Fintype X] [Nonempty X]
    (joint : PMF (W × X)) (ε : ℝ) :
    IsJointlyEpsSecure joint ε ↔ statisticalDistance joint (idealJoint joint) ≤ ε := by
  rfl

/-- The joint statistical distance to `(W, U_X)` equals the `W`-averaged conditional statistical
distance `∑ w, P(W = w) * d(p_{X | W = w}, U_X)`. -/
theorem statisticalDistance_idealJoint_eq_sum [Fintype W] [Fintype X] [Nonempty X]
    (joint : PMF (W × X)) :
    statisticalDistance joint (idealJoint joint) =
      ∑ w : W, ((joint.map Prod.fst) w).toReal *
        statisticalDistance (conditionalSnd joint w) (PMF.uniformOfFintype X) := by
  have h := dist_bind_pair (joint.map Prod.fst) (conditionalSnd joint)
    (fun _ => PMF.uniformOfFintype X)
  rwa [bind_conditionalSnd joint] at h

/-- `IsJointlyEpsSecure` holds iff the average conditional distance to uniform is at most `ε`. -/
theorem isJointlyEpsSecure_iff_sum [Fintype W] [Fintype X] [Nonempty X]
    (joint : PMF (W × X)) (ε : ℝ) :
    IsJointlyEpsSecure joint ε ↔
      ∑ w : W, ((joint.map Prod.fst) w).toReal *
          statisticalDistance (conditionalSnd joint w) (PMF.uniformOfFintype X) ≤ ε := by
  rw [IsJointlyEpsSecure, statisticalDistance_idealJoint_eq_sum]

/-- Lemma 3 (`main.tex:335-338`): for any finite probability distribution `p` on `Y`,
`d(p, u) ≤ √(Δ_p * |Y| - 1) / 2`, directly recalling `Cslib.Probability.PMF.dist_uniform_le`. -/
theorem lemma3_statisticalDistance_uniform_le [Fintype Y] [Nonempty Y] (p : PMF Y) :
    statisticalDistance p (PMF.uniformOfFintype Y) ≤
      Real.sqrt (collisionProbability p * Fintype.card Y - 1) / 2 := by
  simpa only [mul_comm] using dist_uniform_le p

/-- Conditional Cauchy–Schwarz bound lifting Lemma 3 to joint distributions `(W, Y)`:
`d((W, Y), (W, U_Y)) ≤ √(|Y| * Δ(Y | W) - 1) / 2`. -/
theorem statisticalDistance_idealJoint_le_sqrt [Fintype W] [Fintype Y] [Nonempty Y]
    (joint : PMF (W × Y)) :
    statisticalDistance joint (idealJoint joint) ≤
      Real.sqrt (Fintype.card Y * condCollisionProb joint - 1) / 2 := by
  have hsq : 4 * statisticalDistance joint (idealJoint joint) ^ 2 ≤
      Fintype.card Y * condCollisionProb joint - 1 := by
    have hpair :
        dist joint (idealJoint joint) ^ 2 ≤
          ∑ w : W, ((joint.map Prod.fst) w).toReal *
            dist (conditionalSnd joint w) (PMF.uniformOfFintype Y) ^ 2 := by
      have h := dist_bind_pair_sq_le (joint.map Prod.fst) (conditionalSnd joint)
        (fun _ => PMF.uniformOfFintype Y)
      rwa [bind_conditionalSnd joint] at h
    calc
      4 * statisticalDistance joint (idealJoint joint) ^ 2
          ≤ 4 * ∑ w : W, ((joint.map Prod.fst) w).toReal *
              dist (conditionalSnd joint w) (PMF.uniformOfFintype Y) ^ 2 :=
            mul_le_mul_of_nonneg_left hpair (by norm_num)
      _ = ∑ w : W, ((joint.map Prod.fst) w).toReal *
            (4 * dist (conditionalSnd joint w) (PMF.uniformOfFintype Y) ^ 2) := by
            simp only [Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ w : W, ((joint.map Prod.fst) w).toReal *
            (Fintype.card Y * collisionProbability (conditionalSnd joint w) - 1) := by
            gcongr with w _
            exact dist_uniform_sq_le _
      _ = Fintype.card Y * condCollisionProb joint - 1 := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal,
              condCollisionProb, Finset.mul_sum, mul_left_comm]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply Real.le_sqrt_of_sq_le
  nlinarith

end CompositionSecurityDefs

end Papers.arxiv_2105_13678

end
