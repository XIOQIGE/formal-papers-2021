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

public import CslibFrontier.Probability.MutualInformation
public import Papers.arxiv_2105_13678.EntropyAndHashing
public import Papers.arxiv_2105_13678.HashConstructions
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Analysis of the MMH-MH Privacy Amplification Algorithm

This module formalizes Section 3.2 (and the Section 4 compression-ratio parameter constraint) of
Yan, Li, Mao, and Chen (`arXiv:2105.13678`, `main.tex`):

- Section 3.2.1 (`main.tex:267-273`): eavesdropping model (`eavesdropJoint`, `eavesdropCond`,
  Equation (5)), exact fiber collision probability, unconditional average collision bound
  `Δ(X | W) = |range(e)| / |X| ≤ |W| / |X|`, and counterexample to pointwise `Δ_{p_{x|w}} = |W|/|X|`
  for unbalanced eavesdropping functions (`eavesdrop_pointwise_collisionProb_counterexample`).
- Section 3.2.2 (`main.tex:276-314`): the joint PA experiment (`paJoint`), conditional collision
  bound (`pa_condCollisionProb_le`), repaired Theorem 1 (`theorem1_avgCondRenyiEntropy_ge`,
  `theorem1_condRenyiEntropy_ge`, `theorem1_mmhMH`), counterexample to the literal `|Z|/|X|`
  statement at `main.tex:298` (`theorem1_literal_counterexample`), and the information-theoretic
  mutual information bounds (`mutualInfo_le_log_card_add`, `mutualInfo_le_card_add`,
  `mutualInfo_binary_bound`, `mutualInfo_mmhMH_bound`, `mutualInfo_security_coeff_exact`,
  `mutualInfo_security_coeff_le`).
- Section 3.2.3 (`main.tex:317-345`): composition security bounds (`pa_condCollisionProb_binary_le`,
  `pa_composition_security_general`, `pa_composition_security_binary`,
  `pa_composition_security_mmhMH`, `pa_composition_security_coeff_exact`,
  `pa_composition_security_coeff_le`), plus the sharp lower bound showing why the `2^{m - γ}` term
  cannot be dropped independently of `s` (`uniform_zmod_map_dist_ge`,
  `composition_security_asymptotic_counterexample`).
- Section 4 (`main.tex:391, 394`): block-number constraint `k ≤ 1 / r`
  (`block_number_le_inv_compression_ratio`).
- Intended-domain joint non-vacuity witness on a concrete Mersenne prime MMH-MH instance
  (`mmhMH_joint_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2105_13678

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Section 3.2.1: Eavesdropping Model -/

section Eavesdropping

variable {X W : Type*}

/-- Section 3.2.1 (`main.tex:268`): joint law of Eve's observation `w = e(x)` and the uniform
input `x ∈ X`. -/
noncomputable def eavesdropJoint [Fintype X] [Nonempty X] (e : X → W) : PMF (W × X) :=
  (PMF.uniformOfFintype X).map fun x => (e x, x)

/-- Section 3.2.1 (`main.tex:268-272`): conditional distribution `p_w` on `X` given Eve's
observation `w = e(x)`. -/
noncomputable def eavesdropCond [Fintype X] [Nonempty X] (e : X → W) (w : W) : PMF X :=
  conditionalSnd (eavesdropJoint e) w

/-- Section 3.2.1 (`main.tex:268`): fiber cardinality `c_w = |e⁻¹(w)|`. -/
noncomputable def eavesdropFiberCard (e : X → W) (w : W) : ℕ :=
  Nat.card {x : X // e x = w}

/-- Equation (5) (`main.tex:269-272`): for every observable `w` (with nonempty fiber `e⁻¹(w)`),
`p_w(x) = 1 / c_w` if `e(x) = w` and `0` otherwise. -/
theorem eavesdropCond_apply [Fintype X] [Nonempty X] [DecidableEq W]
    (e : X → W) {w : W} (hw : ∃ x : X, e x = w) (x : X) :
    eavesdropCond e w x =
      if e x = w then (eavesdropFiberCard e w : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have : Nonempty {a : X // e a = w} := let ⟨a, ha⟩ := hw; ⟨⟨a, ha⟩⟩
  rw [eavesdropCond, eavesdropJoint, conditionalSnd_uniform_map, PMF.map_apply]
  by_cases hx : e x = w
  · simp only [hx, ↓reduceIte]
    rw [tsum_eq_single ⟨x, hx⟩]
    · simp only [↓reduceIte, PMF.uniformOfFintype_apply]
      congr 2
      convert (Nat.card_eq_fintype_card (α := {a : X // e a = w})).symm
      rfl
    · intro a ha
      have hne : x ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      simp [hne]
  · simp only [hx, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun a => ?_
    have hne : x ≠ a.1 := fun h => hx (h ▸ a.2)
    simp [hne]

/-- Section 3.2.1 (`main.tex:268`): for every observable `w`, the collision probability of `p_w`
is `Δ_{p_w} = 1 / c_w`. -/
theorem eavesdropCond_collisionProb [Fintype X] [Nonempty X]
    (e : X → W) {w : W} (hw : ∃ x : X, e x = w) :
    collisionProbability (eavesdropCond e w) = (eavesdropFiberCard e w : ℝ)⁻¹ := by
  have : Nonempty {a : X // e a = w} := let ⟨a, ha⟩ := hw; ⟨⟨a, ha⟩⟩
  exact collisionProbability_conditionalSnd_uniform_map e w

/-- Exact average conditional collision probability under the eavesdropping model:
`∑ w, P(e(x) = w) * Δ_{p_w} = |range(e)| / |X|`. -/
theorem eavesdrop_condCollisionProb_eq_range [Fintype X] [Nonempty X] [Fintype W]
    [DecidableEq W] (e : X → W) :
    condCollisionProb (eavesdropJoint e) =
      ((Finset.univ.image e).card : ℝ) / (Fintype.card X : ℝ) := by
  rw [condCollisionProb_eq_sum]
  have hfst : (eavesdropJoint e).map Prod.fst = (PMF.uniformOfFintype X).map e := by
    rw [eavesdropJoint, PMF.map_comp]
    rfl
  rw [hfst]
  have hterm (w : W) :
      (((PMF.uniformOfFintype X).map e) w).toReal * collisionProbability (eavesdropCond e w) =
        if w ∈ Finset.univ.image e then (Fintype.card X : ℝ)⁻¹ else 0 := by
    rw [uniformOfFintype_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    by_cases hw : w ∈ Finset.univ.image e
    · simp only [hw, ↓reduceIte]
      rw [Finset.mem_image] at hw
      obtain ⟨x₀, -, rfl⟩ := hw
      have hne : Nonempty {a : X // e a = e x₀} := ⟨⟨x₀, rfl⟩⟩
      have hfib_pos : (0 : ℝ) < (eavesdropFiberCard e (e x₀) : ℝ) := by
        rw [eavesdropFiberCard, Nat.card_eq_fintype_card]
        exact_mod_cast Fintype.card_pos
      rw [eavesdropCond_collisionProb e ⟨x₀, rfl⟩]
      change (eavesdropFiberCard e (e x₀) : ℝ) / (Fintype.card X : ℝ) *
          (eavesdropFiberCard e (e x₀) : ℝ)⁻¹ = (Fintype.card X : ℝ)⁻¹
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hfib_pos.ne', one_mul]
    · simp only [hw, ↓reduceIte]
      have hzero : Nat.card {a : X // e a = w} = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨x, hx⟩ => hw ?_⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
      rw [hzero, Nat.cast_zero, zero_div, zero_mul]
  change ∑ w : W, (((PMF.uniformOfFintype X).map e) w).toReal *
      collisionProbability (eavesdropCond e w) = _
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Unconditional average collision bound for the eavesdropping model (`main.tex:301` repaired to
average over `w`): for ANY eavesdropping function `e : X → W`,
`Δ(X | W) = ∑ w, P(e(x) = w) * Δ_{p_w} ≤ |W| / |X|`. -/
theorem eavesdrop_condCollisionProb_le [Fintype X] [Nonempty X] [Fintype W] (e : X → W) :
    condCollisionProb (eavesdropJoint e) ≤ (Fintype.card W : ℝ) / (Fintype.card X : ℝ) := by
  classical
  rw [eavesdrop_condCollisionProb_eq_range]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_univ (Finset.univ.image e)

/-- Unbalanced eavesdropping map `Fin 3 → Fin 2` (`0, 1 ↦ 0`, `2 ↦ 1`) witnessing the failure of
pointwise `Δ_{p_{x|w}} = |W| / |X|`. -/
@[expose] def unbalancedEavesdropMap : Fin 3 → Fin 2 :=
  ![0, 0, 1]

/-- Counterexample to the pointwise equality `Δ_{p_{x|w}} = |W| / |X|` asserted in the proof of
Theorem 1 (`main.tex:301`): for the unbalanced eavesdropping map `e : Fin 3 → Fin 2` mapping
`0, 1 ↦ 0` and `2 ↦ 1`, `Δ_{p_0} = 1/2 ≠ 2/3` and `Δ_{p_1} = 1 ≠ 2/3`, whereas the expected
collision probability `Δ(X | W)` equals `2/3 = |W| / |X|`. -/
theorem eavesdrop_pointwise_collisionProb_counterexample :
    collisionProbability (eavesdropCond unbalancedEavesdropMap 0) = 1 / 2 ∧
      collisionProbability (eavesdropCond unbalancedEavesdropMap 1) = 1 ∧
      collisionProbability (eavesdropCond unbalancedEavesdropMap 0) ≠
        (Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 3) ∧
      condCollisionProb (eavesdropJoint unbalancedEavesdropMap) =
        (Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 3) := by
  have hfib0 : eavesdropFiberCard unbalancedEavesdropMap 0 = 2 := by
    rw [eavesdropFiberCard, Nat.card_eq_fintype_card]
    decide
  have hfib1 : eavesdropFiberCard unbalancedEavesdropMap 1 = 1 := by
    rw [eavesdropFiberCard, Nat.card_eq_fintype_card]
    decide
  have hcp0 : collisionProbability (eavesdropCond unbalancedEavesdropMap 0) = 1 / 2 := by
    rw [eavesdropCond_collisionProb unbalancedEavesdropMap (w := 0) ⟨0, rfl⟩, hfib0]
    norm_num
  have hcp1 : collisionProbability (eavesdropCond unbalancedEavesdropMap 1) = 1 := by
    rw [eavesdropCond_collisionProb unbalancedEavesdropMap (w := 1) ⟨2, rfl⟩, hfib1]
    norm_num
  have himg : (Finset.univ.image unbalancedEavesdropMap).card = 2 := by decide
  have havg : condCollisionProb (eavesdropJoint unbalancedEavesdropMap) =
      (Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 3) := by
    rw [eavesdrop_condCollisionProb_eq_range unbalancedEavesdropMap, himg,
      Fintype.card_fin, Fintype.card_fin]
  refine ⟨hcp0, hcp1, ?_, havg⟩
  rw [hcp0, Fintype.card_fin, Fintype.card_fin]
  norm_num

end Eavesdropping

/-! ### Section 3.2.2: Privacy Amplification Joint Law, Theorem 1, and Mutual Information -/

section InformationTheorySecurity

variable {X W SeedG SeedH Y Z : Type*}

/-- Joint distribution of public side information `(w, g, h)` and privacy-amplified key
`z = h(g(x))` when `x` is uniform on `X` and `g ~ seedG`, `h ~ seedH` are drawn independently. -/
noncomputable def paJoint [Fintype X] [Nonempty X] (e : X → W)
    (seedG : PMF SeedG) (seedH : PMF SeedH)
    (g : SeedG → X → Y) (h : SeedH → Y → Z) :
    PMF ((W × SeedG × SeedH) × Z) :=
  (PMF.uniformOfFintype X).bind fun x =>
    seedG.bind fun sg =>
      seedH.map fun sh => ((e x, sg, sh), h sh (g sg x))

/-- Marginal distribution of the public transcript `(w, g, h)` in the PA experiment. -/
noncomputable def paPublicMarginal [Fintype X] [Nonempty X] (e : X → W)
    (seedG : PMF SeedG) (seedH : PMF SeedH) : PMF (W × SeedG × SeedH) :=
  ((PMF.uniformOfFintype X).map e).bind fun w =>
    seedG.bind fun sg =>
      seedH.map fun sh => (w, sg, sh)

/-- Conditioning decomposition of `paJoint`: drawing `x ~ Unif(X)` and independent `(sg, sh)` is
identical to drawing `(w, sg, sh) ~ paPublicMarginal` and then `z = h sh (g sg x)` from
`eavesdropCond e w`. -/
theorem paJoint_eq_bind [Fintype X] [Nonempty X] (e : X → W)
    (seedG : PMF SeedG) (seedH : PMF SeedH)
    (g : SeedG → X → Y) (h : SeedH → Y → Z) :
    paJoint e seedG seedH g h =
      (paPublicMarginal e seedG seedH).bind fun pub =>
        ((eavesdropCond e pub.1).map fun x => h pub.2.2 (g pub.2.1 x)).map (pub, ·) := by
  have hjoint_wx :
      paJoint e seedG seedH g h =
        (eavesdropJoint e).bind fun wx =>
          seedG.bind fun sg =>
            seedH.map fun sh => ((wx.1, sg, sh), h sh (g sg wx.2)) := by
    rw [paJoint, eavesdropJoint, PMF.bind_map]
    rfl
  have hfst : (eavesdropJoint e).map Prod.fst = (PMF.uniformOfFintype X).map e := by
    rw [eavesdropJoint, PMF.map_comp]
    rfl
  rw [hjoint_wx, ← bind_conditionalSnd (eavesdropJoint e), hfst]
  set pW := (PMF.uniformOfFintype X).map e
  have hlhs :
      (pW.bind fun w => (conditionalSnd (eavesdropJoint e) w).map (w, ·)).bind
          (fun wx => seedG.bind fun sg =>
            seedH.map fun sh => ((wx.1, sg, sh), h sh (g sg wx.2))) =
        pW.bind fun w => (eavesdropCond e w).bind fun x =>
          seedG.bind fun sg => seedH.map fun sh => ((w, sg, sh), h sh (g sg x)) := by
    rw [PMF.bind_bind]
    refine congrArg (pW.bind ·) (funext fun w => ?_)
    rw [PMF.bind_map]
    rfl
  have hrhs :
      (paPublicMarginal e seedG seedH).bind
          (fun pub => ((eavesdropCond e pub.1).map fun x => h pub.2.2 (g pub.2.1 x)).map
            (pub, ·)) =
        pW.bind fun w => seedG.bind fun sg => seedH.bind fun sh =>
          (eavesdropCond e w).map fun x => ((w, sg, sh), h sh (g sg x)) := by
    change (pW.bind fun w => seedG.bind fun sg => seedH.map fun sh => (w, sg, sh)).bind _ = _
    rw [PMF.bind_bind]
    refine congrArg (pW.bind ·) (funext fun w => ?_)
    rw [PMF.bind_bind]
    refine congrArg (seedG.bind ·) (funext fun sg => ?_)
    rw [PMF.bind_map]
    refine congrArg (seedH.bind ·) (funext fun sh => ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_comp]
    rfl
  rw [hlhs, hrhs]
  refine congrArg (pW.bind ·) (funext fun w => ?_)
  rw [PMF.bind_comm]
  refine congrArg (seedG.bind ·) (funext fun sg => ?_)
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]

/-- Product-marginal evaluation of `paPublicMarginal`. -/
private theorem paPublicMarginal_apply [Fintype X] [Nonempty X] (e : X → W)
    (seedG : PMF SeedG) (seedH : PMF SeedH) (w : W) (sg : SeedG) (sh : SeedH) :
    paPublicMarginal e seedG seedH (w, sg, sh) =
      ((PMF.uniformOfFintype X).map e) w * (seedG sg * seedH sh) := by
  have h : paPublicMarginal e seedG seedH =
      ((PMF.uniformOfFintype X).map e).bind fun w' =>
        (seedG.bind fun sg' => seedH.map (sg', ·)).map (w', ·) := by
    simp only [paPublicMarginal, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [h, bind_map_prodMk_apply, bind_map_prodMk_apply]

/-- Section 3.2.2–3.2.3 (`main.tex:301, 331`): upper bound on the conditional collision probability
`Δ(q_z | u_g, u_h, e_w) ≤ |W| / |X| + δ_g + δ_h` for any `ε_g`-universal family `g` and
`ε_h`-universal family `h`. -/
theorem pa_condCollisionProb_le [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH]
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z} {εg εh : ℝ≥0∞}
    (hg : IsUniversalHash seedG g εg) (hh : IsUniversalHash seedH h εh)
    (hεg : εg ≠ ⊤) (hεh : εh ≠ ⊤) :
    condCollisionProb (paJoint e seedG seedH g h) ≤
      (Fintype.card W : ℝ) / (Fintype.card X : ℝ) + εg.toReal + εh.toReal := by
  have hcomp := lemma2_comp_isUniversalHash hg hh
  have hεsum : εg + εh ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hεg, hεh⟩
  have hfst : (eavesdropJoint e).map Prod.fst = (PMF.uniformOfFintype X).map e := by
    rw [eavesdropJoint, PMF.map_comp]
    rfl
  rw [paJoint_eq_bind, condCollisionProb_bind_pair, Fintype.sum_prod_type]
  have hinner (w : W) :
      ∑ s : SeedG × SeedH,
          (paPublicMarginal e seedG seedH (w, s)).toReal *
            collisionProbability ((eavesdropCond e w).map fun x => h s.2 (g s.1 x)) ≤
        (((PMF.uniformOfFintype X).map e) w).toReal *
          (collisionProbability (eavesdropCond e w) + (εg + εh).toReal) := by
    have hsplit :
        ∑ s : SeedG × SeedH,
            (paPublicMarginal e seedG seedH (w, s)).toReal *
              collisionProbability ((eavesdropCond e w).map fun x => h s.2 (g s.1 x)) =
          (((PMF.uniformOfFintype X).map e) w).toReal *
            ∑ s : SeedG × SeedH,
              ((seedG.bind fun sg => seedH.map (sg, ·)) s).toReal *
                collisionProbability ((eavesdropCond e w).map fun x => h s.2 (g s.1 x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨sg, sh⟩ _ => ?_
      rw [paPublicMarginal_apply, bind_map_prodMk_apply, ENNReal.toReal_mul, mul_assoc]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (hcomp.collisionProbability_le hεsum (eavesdropCond e w)) ENNReal.toReal_nonneg
  calc
    ∑ w : W, ∑ s : SeedG × SeedH,
        (paPublicMarginal e seedG seedH (w, s)).toReal *
          collisionProbability ((eavesdropCond e w).map fun x => h s.2 (g s.1 x))
        ≤ ∑ w : W, (((PMF.uniformOfFintype X).map e) w).toReal *
            (collisionProbability (eavesdropCond e w) + (εg + εh).toReal) :=
          Finset.sum_le_sum fun w _ => hinner w
    _ = condCollisionProb (eavesdropJoint e) + (εg + εh).toReal := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
            condCollisionProb_eq_sum, hfst, eavesdropCond]
    _ = condCollisionProb (eavesdropJoint e) + εg.toReal + εh.toReal := by
          rw [ENNReal.toReal_add hεg hεh, add_assoc]
    _ ≤ (Fintype.card W : ℝ) / (Fintype.card X : ℝ) + εg.toReal + εh.toReal := by
          linarith [eavesdrop_condCollisionProb_le e]

/-- Theorem 1 (`main.tex:296-302`, repaired with `|W| / |X|` matching the proof at `main.tex:301`,
average-collision conditional Rényi entropy form):
`H_Ren(q_z | u_g, u_h, e_w) ≥ -log₂ (|W| / |X| + δ_g + δ_h)`. -/
theorem theorem1_avgCondRenyiEntropy_ge [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH]
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z} {εg εh : ℝ≥0∞}
    (hg : IsUniversalHash seedG g εg) (hh : IsUniversalHash seedH h εh)
    (hεg : εg ≠ ⊤) (hεh : εh ≠ ⊤) :
    -Real.logb 2 ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) + εg.toReal + εh.toReal) ≤
      avgCondRenyiEntropy (paJoint e seedG seedH g h) := by
  rw [avgCondRenyiEntropy_eq_neg_logb]
  exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num)
    (condCollisionProb_pos _) (pa_condCollisionProb_le e hg hh hεg hεh))

/-- Theorem 1 (`main.tex:296-302`, repaired with `|W| / |X|` matching the proof at `main.tex:301`,
expected conditional Rényi entropy form):
`H_Ren(q_z | u_g, u_h, e_w) ≥ -log₂ (|W| / |X| + δ_g + δ_h)`. -/
theorem theorem1_condRenyiEntropy_ge [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH]
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z} {εg εh : ℝ≥0∞}
    (hg : IsUniversalHash seedG g εg) (hh : IsUniversalHash seedH h εh)
    (hεg : εg ≠ ⊤) (hεh : εh ≠ ⊤) :
    -Real.logb 2 ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) + εg.toReal + εh.toReal) ≤
      condRenyiEntropy (paJoint e seedG seedH g h) :=
  (theorem1_avgCondRenyiEntropy_ge e hg hh hεg hεh).trans
    (avgCondRenyiEntropy_le_condRenyiEntropy _)

/-- Factored universality bounds for the two stages of the MMH-MH pipeline. -/
private theorem mmhMH_stage_universal {p k α β : ℕ} [Fact p.Prime] [NeZero α] (hβα : β ≤ α)
    (hp : p ≤ 2 ^ α) :
    IsUniversalHash (PMF.uniformOfFintype (Fin k → ZMod p)) (mmhEval p k) (p : ℝ≥0∞)⁻¹ ∧
      IsUniversalHash (PMF.uniformOfFintype (MHKey α))
        (fun key y => mhEval α β key (embedZMod p α y)) ((2 ^ β : ℕ) : ℝ≥0∞)⁻¹ ∧
      (p : ℝ≥0∞)⁻¹ ≠ ⊤ ∧ ((2 ^ β : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ⟨mmh_isUniversalHash p k,
    (mh_isUniversalHash hβα).precompose (embedZMod_injective hp),
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    ENNReal.inv_ne_top.mpr (by positivity)⟩

/-- Theorem 1 instantiated concretely on the MMH and MH families (`main.tex:296-302`):
for prime `p ≤ 2^α`, `α ≠ 0`, `β ≤ α`, and any eavesdropping map `e : Z_p^k → W`,
`H_Ren(q_z | u_g, u_h, e_w) ≥ -log₂ (|W| / p^k + 1 / p + 1 / 2^β)`. -/
theorem theorem1_mmhMH {p k α β : ℕ} [Fact p.Prime] [NeZero α] (hβα : β ≤ α) (hp : p ≤ 2 ^ α)
    [Fintype W] (e : (Fin k → ZMod p) → W) :
    -Real.logb 2 ((Fintype.card W : ℝ) / ((p : ℝ) ^ k) + (p : ℝ)⁻¹ + ((2 ^ β : ℕ) : ℝ)⁻¹) ≤
      condRenyiEntropy (paJoint e (PMF.uniformOfFintype (Fin k → ZMod p))
        (PMF.uniformOfFintype (MHKey α)) (mmhEval p k)
        (fun key y => mhEval α β key (embedZMod p α y))) := by
  obtain ⟨hg, hh, hεg, hεh⟩ := mmhMH_stage_universal (k := k) hβα hp
  have h := theorem1_condRenyiEntropy_ge e hg hh hεg hεh
  simpa only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, Nat.cast_ofNat] using h

/-- Concrete Mersenne-prime MMH-MH joint distribution (`p = 3`, `k = 3`, `α = 2`, `β = 1`,
`e = id`) refuting the literal `|Z| / |X|` display of Theorem 1 (`main.tex:298`). -/
noncomputable def theorem1LiteralCounterexampleJoint :
    PMF (((Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × MHKey 2) × ZMod (2 ^ 1)) :=
  paJoint (id : (Fin 3 → ZMod 3) → (Fin 3 → ZMod 3))
    (PMF.uniformOfFintype (Fin 3 → ZMod 3))
    (PMF.uniformOfFintype (MHKey 2))
    (mmhEval 3 3)
    (fun key y => mhEval 2 1 key (embedZMod 3 2 y))

/-- Counterexample to the literal statement of Theorem 1 (`main.tex:298`), which prints `|Z| / |X|`
in place of `|W| / |X|`: on the valid Mersenne-prime MMH-MH instance `p = M_2 = 3`, `k = 3`,
`α = 2`, `β = 1`, `X = W = Z_3^3`, `e = id`, we have `H_Ren(q_z | u_g, u_h, e_w) = 0` (under both
expected and average-collision definitions), whereas `-log₂ (|Z| / |X| + 1 / p + 1 / 2^β) =
-log₂ (49 / 54) > 0`. -/
theorem theorem1_literal_counterexample :
    condRenyiEntropy theorem1LiteralCounterexampleJoint = 0 ∧
      avgCondRenyiEntropy theorem1LiteralCounterexampleJoint = 0 ∧
      ¬ (-Real.logb 2 ((Fintype.card (ZMod (2 ^ 1)) : ℝ) / Fintype.card (Fin 3 → ZMod 3) +
            (3 : ℝ)⁻¹ + ((2 ^ 1 : ℕ) : ℝ)⁻¹) ≤
          condRenyiEntropy theorem1LiteralCounterexampleJoint) ∧
      ¬ (-Real.logb 2 ((Fintype.card (ZMod (2 ^ 1)) : ℝ) / Fintype.card (Fin 3 → ZMod 3) +
            (3 : ℝ)⁻¹ + ((2 ^ 1 : ℕ) : ℝ)⁻¹) ≤
          avgCondRenyiEntropy theorem1LiteralCounterexampleJoint) := by
  have hcond_id (w : Fin 3 → ZMod 3) : eavesdropCond id w = PMF.pure w := by
    ext x
    rw [eavesdropCond_apply id (w := w) ⟨w, rfl⟩ x]
    have hfib : eavesdropFiberCard (id : (Fin 3 → ZMod 3) → (Fin 3 → ZMod 3)) w = 1 := by
      rw [eavesdropFiberCard, Nat.card_eq_fintype_card]
      let : Unique {x : Fin 3 → ZMod 3 // id x = w} :=
        ⟨⟨⟨w, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
      exact Fintype.card_unique
    by_cases hxw : x = w
    · subst hxw
      simp [hfib]
    · simp [hxw, PMF.pure_apply]
  have hrenyi_zero : condRenyiEntropy theorem1LiteralCounterexampleJoint = 0 := by
    dsimp only [theorem1LiteralCounterexampleJoint]
    rw [paJoint_eq_bind, condRenyiEntropy_bind_pair]
    refine Finset.sum_eq_zero fun pub _ => ?_
    rw [hcond_id, PMF.pure_map, renyiEntropy_pure, mul_zero]
  have hcp_one : condCollisionProb theorem1LiteralCounterexampleJoint = 1 := by
    dsimp only [theorem1LiteralCounterexampleJoint]
    rw [paJoint_eq_bind, condCollisionProb_bind_pair]
    have h1 (pub : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × MHKey 2) :
        collisionProbability ((eavesdropCond id pub.1).map
          fun x => mhEval 2 1 pub.2.2 (embedZMod 3 2 (mmhEval 3 3 pub.2.1 x))) = 1 := by
      rw [hcond_id, PMF.pure_map]
      classical
      rw [collisionProbability,
        tsum_eq_single (mhEval 2 1 pub.2.2 (embedZMod 3 2 (mmhEval 3 3 pub.2.1 pub.1)))]
      · simp
      · intro z hz
        simp [PMF.pure_apply, hz]
    simp_rw [h1, mul_one]
    exact sum_toReal _
  have havg_zero : avgCondRenyiEntropy theorem1LiteralCounterexampleJoint = 0 := by
    rw [avgCondRenyiEntropy_eq_neg_logb, hcp_one, Real.logb_one, neg_zero]
  have hpos :
      0 < -Real.logb 2 ((Fintype.card (ZMod (2 ^ 1)) : ℝ) / Fintype.card (Fin 3 → ZMod 3) +
            (3 : ℝ)⁻¹ + ((2 ^ 1 : ℕ) : ℝ)⁻¹) := by
    have hval : (Fintype.card (ZMod (2 ^ 1)) : ℝ) / Fintype.card (Fin 3 → ZMod 3) +
        (3 : ℝ)⁻¹ + ((2 ^ 1 : ℕ) : ℝ)⁻¹ = 49 / 54 := by
      simp only [ZMod.card, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hval, neg_pos]
    exact Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hrenyi_zero, havg_zero, by linarith, by linarith⟩

/-- Section 3.2.2 (`main.tex:280`): mutual information between Eve's view `(W, G, H)` and the PA
output `Z` is bounded by `H(q_z) - H_Ren(q_z | e_w, u_g, u_h)`. -/
theorem mutualInfo_le_entropy_sub_condRenyiEntropy [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH] [Finite Z]
    (e : X → W) (seedG : PMF SeedG) (seedH : PMF SeedH)
    (g : SeedG → X → Y) (h : SeedH → Y → Z) :
    mutualInfo (paJoint e seedG seedH g h) ≤
      entropy ((paJoint e seedG seedH g h).map Prod.snd) -
        condRenyiEntropy (paJoint e seedG seedH g h) := by
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
  linarith [condRenyiEntropy_le_conditionalEntropy (paJoint e seedG seedH g h)]

/-- Section 3.2.2 (`main.tex:280, 304`, sharp `log₂ |Z|` form):
`I(q_z : e_w, u_g, u_h) ≤ log₂ |Z| + log₂ (|W| / |X| + δ_g + δ_h)`. -/
theorem mutualInfo_le_log_card_add [Fintype X] [Nonempty X] [Fintype W]
    [Finite SeedG] [Finite SeedH] [Fintype Z]
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z} {εg εh : ℝ≥0∞}
    (hg : IsUniversalHash seedG g εg) (hh : IsUniversalHash seedH h εh)
    (hεg : εg ≠ ⊤) (hεh : εh ≠ ⊤) :
    mutualInfo (paJoint e seedG seedH g h) ≤
      Real.logb 2 (Fintype.card Z) +
        Real.logb 2 ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) + εg.toReal + εh.toReal) := by
  let := Fintype.ofFinite SeedG
  let := Fintype.ofFinite SeedH
  have h1 := mutualInfo_le_entropy_sub_condRenyiEntropy e seedG seedH g h
  have h2 := entropy_le_log_card ((paJoint e seedG seedH g h).map Prod.snd)
  have h3 := theorem1_condRenyiEntropy_ge e hg hh hεg hεh
  linarith

/-- Section 3.2.2 (`main.tex:304`, literal `|Z|` display): since `log₂ |Z| ≤ |Z|`, the literal
display `I(q_z : e_w, u_g, u_h) ≤ |Z| + log₂ (|W| / |X| + δ_g + δ_h)` also holds. -/
theorem mutualInfo_le_card_add [Fintype X] [Nonempty X] [Fintype W]
    [Finite SeedG] [Finite SeedH] [Fintype Z] [Nonempty Z]
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z} {εg εh : ℝ≥0∞}
    (hg : IsUniversalHash seedG g εg) (hh : IsUniversalHash seedH h εh)
    (hεg : εg ≠ ⊤) (hεh : εh ≠ ⊤) :
    mutualInfo (paJoint e seedG seedH g h) ≤
      (Fintype.card Z : ℝ) +
        Real.logb 2 ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) + εg.toReal + εh.toReal) := by
  have hlog_le : Real.logb 2 (Fintype.card Z) ≤ (Fintype.card Z : ℝ) := by
    have hpos : (0 : ℝ) < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
    have hpow : (Fintype.card Z : ℝ) ≤ (2 : ℝ) ^ (Fintype.card Z : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card Z)).le
    exact (Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr hpow
  linarith [mutualInfo_le_log_card_add e hg hh hεg hεh]

/-- Elementary logarithm inequality: `log₂ (1 + u) ≤ u / ln 2` for all `0 ≤ u`. -/
private theorem logb_two_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    Real.logb 2 (1 + u) ≤ u / Real.log 2 := by
  rw [Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]

/-- Binary-parameter product identity shared by the mutual-information and composition-security
bounds. -/
private theorem binary_card_mul_bound (n t m γ : ℕ) :
    ((2 ^ m : ℕ) : ℝ) *
        (((2 ^ t : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
          (((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹).toReal + (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal) =
      1 + ((2 : ℝ) ^ ((t : ℤ) - n + m) + (2 : ℝ) ^ ((m : ℤ) - γ)) := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast
  rw [← zpow_natCast (2 : ℝ) m, ← zpow_natCast (2 : ℝ) t, ← zpow_natCast (2 : ℝ) n,
    ← zpow_natCast (2 : ℝ) γ, mul_add, mul_add, mul_inv_cancel₀ (zpow_ne_zero _ two_ne_zero),
    mul_div_assoc', ← zpow_add₀ two_ne_zero, ← zpow_sub₀ two_ne_zero,
    ← zpow_neg, ← zpow_add₀ two_ne_zero]
  have h1 : (m : ℤ) + (t : ℤ) - (n : ℤ) = (t : ℤ) - n + m := by omega
  have h2 : (m : ℤ) + -(γ : ℤ) = (m : ℤ) - γ := by omega
  rw [h1, h2]
  ring

/-- Section 3.2.2 (`main.tex:306-309`, with consistent binary sizes `|X| = 2^n`, `|W| = 2^t`,
`|Z| = 2^m`, `δ_g = 2^{-γ}`, `δ_h = 2^{-m}` and `2^{m - γ}`):
`I(q_z : e_w, u_g, u_h) ≤ (2^{t - n + m} + 2^{m - γ}) / ln 2`. -/
theorem mutualInfo_binary_bound [Fintype X] [Nonempty X] [Fintype W] [Nonempty W]
    [Finite SeedG] [Finite SeedH] [Fintype Z] [Nonempty Z]
    {n t m γ : ℕ} (hX : Fintype.card X = 2 ^ n) (hW : Fintype.card W = 2 ^ t)
    (hZ : Fintype.card Z = 2 ^ m)
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z}
    (hg : IsUniversalHash seedG g ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹)
    (hh : IsUniversalHash seedH h ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) :
    mutualInfo (paJoint e seedG seedH g h) ≤
      ((2 : ℝ) ^ ((t : ℤ) - n + m) + (2 : ℝ) ^ ((m : ℤ) - γ)) / Real.log 2 := by
  have hεg : ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hεh : ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hmi := mutualInfo_le_log_card_add e hg hh hεg hεh
  have hZpos : (0 : ℝ) < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have harg_pos :
      0 < (Fintype.card W : ℝ) / (Fintype.card X : ℝ) +
          (((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹).toReal + (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal := by
    have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
    have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  have hprod :
      (Fintype.card Z : ℝ) *
          ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) +
            (((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹).toReal + (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal) =
        1 + ((2 : ℝ) ^ ((t : ℤ) - n + m) + (2 : ℝ) ^ ((m : ℤ) - γ)) := by
    rw [hX, hW, hZ]
    exact binary_card_mul_bound n t m γ
  calc
    mutualInfo (paJoint e seedG seedH g h)
        ≤ Real.logb 2 (Fintype.card Z) +
            Real.logb 2 ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) +
              (((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹).toReal + (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal) := hmi
    _ = Real.logb 2 ((Fintype.card Z : ℝ) *
          ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) +
            (((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹).toReal + (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal)) := by
          rw [Real.logb_mul hZpos.ne' harg_pos.ne']
    _ = Real.logb 2 (1 + ((2 : ℝ) ^ ((t : ℤ) - n + m) + (2 : ℝ) ^ ((m : ℤ) - γ))) := by
          rw [hprod]
    _ ≤ ((2 : ℝ) ^ ((t : ℤ) - n + m) + (2 : ℝ) ^ ((m : ℤ) - γ)) / Real.log 2 :=
          logb_two_one_add_le (by positivity)

/-- Section 3.2.2 (`main.tex:306-309`): exact mutual-information bound for the concrete MMH-MH
construction (`p` prime, `p ≤ 2^α`, `α ≠ 0`, `β ≤ α`):
`I(q_z : e_w, u_g, u_h) ≤ (2^β * |W| / p^k + 2^β / p) / ln 2`. -/
theorem mutualInfo_mmhMH_bound {p k α β : ℕ} [Fact p.Prime] [NeZero α] (hβα : β ≤ α)
    (hp : p ≤ 2 ^ α) [Fintype W] (e : (Fin k → ZMod p) → W) :
    mutualInfo (paJoint e (PMF.uniformOfFintype (Fin k → ZMod p))
      (PMF.uniformOfFintype (MHKey α)) (mmhEval p k)
      (fun key y => mhEval α β key (embedZMod p α y))) ≤
      ((2 : ℝ) ^ β * (Fintype.card W : ℝ) / ((p : ℝ) ^ k) + (2 : ℝ) ^ β / (p : ℝ)) /
        Real.log 2 := by
  obtain ⟨hg, hh, hεg, hεh⟩ := mmhMH_stage_universal (k := k) hβα hp
  have hmi := mutualInfo_le_log_card_add e hg hh hεg hεh
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hZpos : (0 : ℝ) < (Fintype.card (ZMod (2 ^ β)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have harg_pos :
      0 < (Fintype.card W : ℝ) / (Fintype.card (Fin k → ZMod p) : ℝ) +
          ((p : ℝ≥0∞)⁻¹).toReal + (((2 ^ β : ℕ) : ℝ≥0∞)⁻¹).toReal := by
    have h1 : 0 ≤ (Fintype.card W : ℝ) / (Fintype.card (Fin k → ZMod p) : ℝ) := by positivity
    have h2 : 0 < ((p : ℝ≥0∞)⁻¹).toReal := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      positivity
    have h3 : 0 ≤ (((2 ^ β : ℕ) : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_nonneg
    linarith
  have hprod :
      (Fintype.card (ZMod (2 ^ β)) : ℝ) *
          ((Fintype.card W : ℝ) / (Fintype.card (Fin k → ZMod p) : ℝ) +
            ((p : ℝ≥0∞)⁻¹).toReal + (((2 ^ β : ℕ) : ℝ≥0∞)⁻¹).toReal) =
        1 + ((2 : ℝ) ^ β * (Fintype.card W : ℝ) / ((p : ℝ) ^ k) + (2 : ℝ) ^ β / (p : ℝ)) := by
    simp only [ZMod.card, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2ne : (2 : ℝ) ^ β ≠ 0 := by positivity
    field_simp [h2ne, hp_pos.ne']
    ring
  calc
    mutualInfo (paJoint e (PMF.uniformOfFintype (Fin k → ZMod p))
        (PMF.uniformOfFintype (MHKey α)) (mmhEval p k)
        (fun key y => mhEval α β key (embedZMod p α y)))
        ≤ Real.logb 2 (Fintype.card (ZMod (2 ^ β))) +
            Real.logb 2 ((Fintype.card W : ℝ) / (Fintype.card (Fin k → ZMod p) : ℝ) +
              ((p : ℝ≥0∞)⁻¹).toReal + (((2 ^ β : ℕ) : ℝ≥0∞)⁻¹).toReal) := hmi
    _ = Real.logb 2 ((Fintype.card (ZMod (2 ^ β)) : ℝ) *
          ((Fintype.card W : ℝ) / (Fintype.card (Fin k → ZMod p) : ℝ) +
            ((p : ℝ≥0∞)⁻¹).toReal + (((2 ^ β : ℕ) : ℝ≥0∞)⁻¹).toReal)) := by
          rw [Real.logb_mul hZpos.ne' harg_pos.ne']
    _ = Real.logb 2 (1 + ((2 : ℝ) ^ β * (Fintype.card W : ℝ) / ((p : ℝ) ^ k) +
          (2 : ℝ) ^ β / (p : ℝ))) := by rw [hprod]
    _ ≤ ((2 : ℝ) ^ β * (Fintype.card W : ℝ) / ((p : ℝ) ^ k) + (2 : ℝ) ^ β / (p : ℝ)) /
          Real.log 2 := logb_two_one_add_le (by positivity)

/-- Section 3.2.2 (`main.tex:310-313`, exact form with `m = n - t - s`):
`I(q_z : e_w, u_g, u_h) ≤ (2^{-s} + 2^{m - γ}) / ln 2`. -/
theorem mutualInfo_security_coeff_exact [Fintype X] [Nonempty X] [Fintype W] [Nonempty W]
    [Finite SeedG] [Finite SeedH] [Fintype Z] [Nonempty Z]
    {n t m γ s : ℕ} (hX : Fintype.card X = 2 ^ n) (hW : Fintype.card W = 2 ^ t)
    (hZ : Fintype.card Z = 2 ^ m) (hs : m + t + s = n)
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z}
    (hg : IsUniversalHash seedG g ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹)
    (hh : IsUniversalHash seedH h ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) :
    mutualInfo (paJoint e seedG seedH g h) ≤
      ((2 : ℝ) ^ (-(s : ℤ)) + (2 : ℝ) ^ ((m : ℤ) - γ)) / Real.log 2 := by
  have hexp : (t : ℤ) - n + m = -(s : ℤ) := by omega
  simpa only [hexp] using mutualInfo_binary_bound hX hW hZ e hg hh

/-- Section 3.2.2 (`main.tex:310-313`, explicit non-asymptotic condition yielding `2^{-s} / ln 2`):
when `m + t + s + 1 ≤ n` and `m + s + 1 ≤ γ` (making the paper's `m ≪ γ` condition quantitative),
`I(q_z : e_w, u_g, u_h) ≤ 2^{-s} / ln 2`. -/
theorem mutualInfo_security_coeff_le [Fintype X] [Nonempty X] [Fintype W] [Nonempty W]
    [Finite SeedG] [Finite SeedH] [Fintype Z] [Nonempty Z]
    {n t m γ s : ℕ} (hX : Fintype.card X = 2 ^ n) (hW : Fintype.card W = 2 ^ t)
    (hZ : Fintype.card Z = 2 ^ m) (hs₁ : m + t + s + 1 ≤ n) (hs₂ : m + s + 1 ≤ γ)
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z}
    (hg : IsUniversalHash seedG g ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹)
    (hh : IsUniversalHash seedH h ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) :
    mutualInfo (paJoint e seedG seedH g h) ≤ (2 : ℝ) ^ (-(s : ℤ)) / Real.log 2 := by
  have h1 : (2 : ℝ) ^ ((t : ℤ) - n + m) ≤ (2 : ℝ) ^ (-(s : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ ((m : ℤ) - γ) ≤ (2 : ℝ) ^ (-(s : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsum : (2 : ℝ) ^ (-(s : ℤ) - 1) + (2 : ℝ) ^ (-(s : ℤ) - 1) = (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one]
    ring
  refine (mutualInfo_binary_bound hX hW hZ e hg hh).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  linarith

end InformationTheorySecurity

/-! ### Section 3.2.3: Composition Security Analysis -/

section CompositionSecurity

variable {X W SeedG SeedH Y Z : Type*}

/-- Section 3.2.3 (`main.tex:331`): conditional collision probability bound in binary parameters,
`Δ_{q_z | u_g, u_h, e_w} ≤ 2^{-m} + 2^{t - n} + 2^{-γ}`. -/
theorem pa_condCollisionProb_binary_le [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH]
    {n t m γ : ℕ} (hX : Fintype.card X = 2 ^ n) (hW : Fintype.card W = 2 ^ t)
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z}
    (hg : IsUniversalHash seedG g ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹)
    (hh : IsUniversalHash seedH h ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) :
    condCollisionProb (paJoint e seedG seedH g h) ≤
      (2 : ℝ) ^ (-(m : ℤ)) + (2 : ℝ) ^ ((t : ℤ) - n) + (2 : ℝ) ^ (-(γ : ℤ)) := by
  have hεg : ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hεh : ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hle := pa_condCollisionProb_le e hg hh hεg hεh
  rw [hX, hW, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at hle
  push_cast at hle
  have heq :
      (2 : ℝ) ^ t / (2 : ℝ) ^ n + ((2 : ℝ) ^ γ)⁻¹ + ((2 : ℝ) ^ m)⁻¹ =
        (2 : ℝ) ^ (-(m : ℤ)) + (2 : ℝ) ^ ((t : ℤ) - n) + (2 : ℝ) ^ (-(γ : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) t, ← zpow_natCast (2 : ℝ) n, ← zpow_natCast (2 : ℝ) γ,
      ← zpow_natCast (2 : ℝ) m, ← zpow_sub₀ two_ne_zero, ← zpow_neg, ← zpow_neg]
    ring
  linarith

/-- Section 3.2.3 (`main.tex:335-341`, general form): the PA output key is `ε`-secure with respect
to `(W, G, H)` for `ε = √(|Z| * (|W| / |X| + δ_g + δ_h) - 1) / 2`. -/
theorem pa_composition_security_general [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH] [Fintype Z] [Nonempty Z]
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z} {εg εh : ℝ≥0∞}
    (hg : IsUniversalHash seedG g εg) (hh : IsUniversalHash seedH h εh)
    (hεg : εg ≠ ⊤) (hεh : εh ≠ ⊤) :
    IsJointlyEpsSecure (paJoint e seedG seedH g h)
      (Real.sqrt ((Fintype.card Z : ℝ) *
        ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) + εg.toReal + εh.toReal) - 1) / 2) := by
  rw [isJointlyEpsSecure_iff]
  refine (statisticalDistance_idealJoint_le_sqrt _).trans ?_
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
  have hcp := pa_condCollisionProb_le e hg hh hεg hεh
  have hZnn : (0 : ℝ) ≤ (Fintype.card Z : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Section 3.2.3 (`main.tex:341`): in binary parameters `|X| = 2^n`, `|W| = 2^t`, `|Z| = 2^m`,
`δ_g = 2^{-γ}`, `δ_h = 2^{-m}`, the PA output key is `(√(2^{m + t - n} + 2^{m - γ}) / 2)`-secure
with respect to `(W, G, H)`. -/
theorem pa_composition_security_binary [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH] [Fintype Z] [Nonempty Z]
    {n t m γ : ℕ} (hX : Fintype.card X = 2 ^ n) (hW : Fintype.card W = 2 ^ t)
    (hZ : Fintype.card Z = 2 ^ m)
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z}
    (hg : IsUniversalHash seedG g ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹)
    (hh : IsUniversalHash seedH h ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) :
    IsJointlyEpsSecure (paJoint e seedG seedH g h)
      (Real.sqrt ((2 : ℝ) ^ ((m : ℤ) + t - n) + (2 : ℝ) ^ ((m : ℤ) - γ)) / 2) := by
  have hεg : ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hεh : ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hgen := pa_composition_security_general e hg hh hεg hεh
  have hrad :
      (Fintype.card Z : ℝ) *
          ((Fintype.card W : ℝ) / (Fintype.card X : ℝ) +
            (((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹).toReal + (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹).toReal) - 1 =
        (2 : ℝ) ^ ((m : ℤ) + t - n) + (2 : ℝ) ^ ((m : ℤ) - γ) := by
    rw [hX, hW, hZ, binary_card_mul_bound n t m γ]
    have hexp : (t : ℤ) - n + m = (m : ℤ) + t - n := by omega
    rw [hexp]
    ring
  simpa only [hrad] using hgen

/-- Section 3.2.3 (`main.tex:341`): exact composition security bound for the concrete MMH-MH
construction (`p` prime, `p ≤ 2^α`, `α ≠ 0`, `β ≤ α`): the output key is
`(√(2^β * |W| / p^k + 2^β / p) / 2)`-secure with respect to `(W, G, H)`. -/
theorem pa_composition_security_mmhMH {p k α β : ℕ} [Fact p.Prime] [NeZero α] (hβα : β ≤ α)
    (hp : p ≤ 2 ^ α) [Fintype W] (e : (Fin k → ZMod p) → W) :
    IsJointlyEpsSecure
      (paJoint e (PMF.uniformOfFintype (Fin k → ZMod p))
        (PMF.uniformOfFintype (MHKey α)) (mmhEval p k)
        (fun key y => mhEval α β key (embedZMod p α y)))
      (Real.sqrt ((2 : ℝ) ^ β * (Fintype.card W : ℝ) / ((p : ℝ) ^ k) +
        (2 : ℝ) ^ β / (p : ℝ)) / 2) := by
  obtain ⟨hg, hh, hεg, hεh⟩ := mmhMH_stage_universal (k := k) hβα hp
  have hgen := pa_composition_security_general e hg hh hεg hεh
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hrad :
      (Fintype.card (ZMod (2 ^ β)) : ℝ) *
          ((Fintype.card W : ℝ) / (Fintype.card (Fin k → ZMod p) : ℝ) +
            ((p : ℝ≥0∞)⁻¹).toReal + (((2 ^ β : ℕ) : ℝ≥0∞)⁻¹).toReal) - 1 =
        (2 : ℝ) ^ β * (Fintype.card W : ℝ) / ((p : ℝ) ^ k) + (2 : ℝ) ^ β / (p : ℝ) := by
    simp only [ZMod.card, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2ne : (2 : ℝ) ^ β ≠ 0 := by positivity
    field_simp [h2ne, hp_pos.ne']
    ring
  simpa only [hrad] using hgen

/-- Section 3.2.3 (`main.tex:342-344`, exact form with `m = n - t - s`): the output key is
`(√(2^{-s} + 2^{m - γ}) / 2)`-secure. -/
theorem pa_composition_security_coeff_exact [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH] [Fintype Z] [Nonempty Z]
    {n t m γ s : ℕ} (hX : Fintype.card X = 2 ^ n) (hW : Fintype.card W = 2 ^ t)
    (hZ : Fintype.card Z = 2 ^ m) (hs : m + t + s = n)
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z}
    (hg : IsUniversalHash seedG g ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹)
    (hh : IsUniversalHash seedH h ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) :
    IsJointlyEpsSecure (paJoint e seedG seedH g h)
      (Real.sqrt ((2 : ℝ) ^ (-(s : ℤ)) + (2 : ℝ) ^ ((m : ℤ) - γ)) / 2) := by
  have hexp : (m : ℤ) + t - n = -(s : ℤ) := by omega
  simpa only [hexp] using pa_composition_security_binary hX hW hZ e hg hh

/-- Section 3.2.3 (`main.tex:342-344`, explicit non-asymptotic condition yielding `2^{-s/2 - 1}`):
when `m + t + s + 1 ≤ n` and `m + s + 1 ≤ γ`, the output key is `2^{-s/2 - 1}`-secure. -/
theorem pa_composition_security_coeff_le [Fintype X] [Nonempty X] [Fintype W]
    [Fintype SeedG] [Fintype SeedH] [Fintype Z] [Nonempty Z]
    {n t m γ s : ℕ} (hX : Fintype.card X = 2 ^ n) (hW : Fintype.card W = 2 ^ t)
    (hZ : Fintype.card Z = 2 ^ m) (hs₁ : m + t + s + 1 ≤ n) (hs₂ : m + s + 1 ≤ γ)
    (e : X → W) {seedG : PMF SeedG} {seedH : PMF SeedH}
    {g : SeedG → X → Y} {h : SeedH → Y → Z}
    (hg : IsUniversalHash seedG g ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹)
    (hh : IsUniversalHash seedH h ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) :
    IsJointlyEpsSecure (paJoint e seedG seedH g h) ((2 : ℝ) ^ (-(s : ℝ) / 2 - 1)) := by
  have hbin := pa_composition_security_binary hX hW hZ e hg hh
  rw [isJointlyEpsSecure_iff] at hbin ⊢
  refine hbin.trans ?_
  have h1 : (2 : ℝ) ^ ((m : ℤ) + t - n) ≤ (2 : ℝ) ^ (-(s : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ ((m : ℤ) - γ) ≤ (2 : ℝ) ^ (-(s : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsum : (2 : ℝ) ^ (-(s : ℤ) - 1) + (2 : ℝ) ^ (-(s : ℤ) - 1) = (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one]
    ring
  have hsqrt_le :
      Real.sqrt ((2 : ℝ) ^ ((m : ℤ) + t - n) + (2 : ℝ) ^ ((m : ℤ) - γ)) / 2 ≤
        Real.sqrt ((2 : ℝ) ^ (-(s : ℤ))) / 2 :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
  have hpow_eq : Real.sqrt ((2 : ℝ) ^ (-(s : ℤ))) / 2 = (2 : ℝ) ^ (-(s : ℝ) / 2 - 1) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-(s : ℤ)), Int.cast_neg, Int.cast_natCast,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(s : ℝ) * (1 / 2 : ℝ) = -(s : ℝ) / 2 by ring,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  exact hsqrt_le.trans_eq hpow_eq

/-- Sharpness lower bound for hashing a prime field `ZMod p` into `ZMod (2^β)`: whenever
`¬ (2^β ∣ p)` (in particular for every odd prime `p` and `β ≥ 1`), EVERY deterministic map
`f : ZMod p → ZMod (2^β)` pushes the uniform law on `ZMod p` to distance at least `1 / (2 * p)`
from the uniform law on `ZMod (2^β)`. -/
theorem uniform_zmod_map_dist_ge {p β : ℕ} [NeZero p] (hndvd : ¬ 2 ^ β ∣ p)
    (f : ZMod p → ZMod (2 ^ β)) :
    (2 * (p : ℝ))⁻¹ ≤
      statisticalDistance ((PMF.uniformOfFintype (ZMod p)).map f)
        (PMF.uniformOfFintype (ZMod (2 ^ β))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have h2_pos : (0 : ℝ) < (2 ^ β : ℝ) := by positivity
  rw [statisticalDistance_eq_half_sum]
  have hterm (z : ZMod (2 ^ β)) :
      ((p : ℝ) * (2 : ℝ) ^ β)⁻¹ ≤
        |(((PMF.uniformOfFintype (ZMod p)).map f) z).toReal -
          ((PMF.uniformOfFintype (ZMod (2 ^ β))) z).toReal| := by
    rw [uniformOfFintype_map_apply, PMF.uniformOfFintype_apply, ZMod.card, ZMod.card,
      ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    set c : ℕ := Nat.card {a : ZMod p // f a = z}
    have hne_int : (c : ℤ) * (2 ^ β : ℤ) - (p : ℤ) ≠ 0 := by
      intro h0
      have heq_int : ((c * 2 ^ β : ℕ) : ℤ) = (p : ℤ) := by
        push_cast
        exact sub_eq_zero.mp h0
      have heq_nat : c * 2 ^ β = p := Int.ofNat.inj heq_int
      exact hndvd ⟨c, by rw [mul_comm, heq_nat]⟩
    have habs_ge : (1 : ℝ) ≤ |(c : ℝ) * (2 : ℝ) ^ β - (p : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(c : ℤ) * (2 ^ β : ℤ) - (p : ℤ)| :=
        Int.one_le_abs hne_int
      have hcast : ((|(c : ℤ) * (2 ^ β : ℤ) - (p : ℤ)| : ℤ) : ℝ) =
          |(c : ℝ) * (2 : ℝ) ^ β - (p : ℝ)| := by
        push_cast
        rfl
      have h1r : (1 : ℝ) ≤ ((|(c : ℤ) * (2 ^ β : ℤ) - (p : ℤ)| : ℤ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hdiff :
        (c : ℝ) / (p : ℝ) - ((2 : ℝ) ^ β)⁻¹ =
          ((c : ℝ) * (2 : ℝ) ^ β - (p : ℝ)) / ((p : ℝ) * (2 : ℝ) ^ β) := by
      field_simp [hp_pos.ne', h2_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hp_pos h2_pos), inv_eq_one_div]
    exact div_le_div_of_nonneg_right habs_ge (mul_pos hp_pos h2_pos).le
  have hsum :
      (2 : ℝ) ^ β * ((p : ℝ) * (2 : ℝ) ^ β)⁻¹ ≤
        ∑ z : ZMod (2 ^ β),
          |(((PMF.uniformOfFintype (ZMod p)).map f) z).toReal -
            ((PMF.uniformOfFintype (ZMod (2 ^ β))) z).toReal| := by
    calc
      (2 : ℝ) ^ β * ((p : ℝ) * (2 : ℝ) ^ β)⁻¹
          = ∑ _z : ZMod (2 ^ β), ((p : ℝ) * (2 : ℝ) ^ β)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
      _ ≤ _ := Finset.sum_le_sum fun z _ => hterm z
  have hmul : (2 * (p : ℝ))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ β * ((p : ℝ) * (2 : ℝ) ^ β)⁻¹) := by
    field_simp [hp_pos.ne', h2_pos.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Concrete Mersenne-prime MMH-MH joint distribution (`p = M_3 = 7`, `k = 3`, `α = 3`, `β = 1`,
`W = Unit`) witnessing that dropping `2^{m - γ}` in Section 3.2.3 requires `γ - m` to grow
with `s`. -/
noncomputable def compositionAsymptoticCounterexampleJoint :
    PMF ((Unit × (Fin 3 → ZMod 7) × MHKey 3) × ZMod (2 ^ 1)) :=
  paJoint (fun _ : Fin 3 → ZMod 7 => ())
    (PMF.uniformOfFintype (Fin 3 → ZMod 7))
    (PMF.uniformOfFintype (MHKey 3))
    (mmhEval 7 3)
    (fun key y => mhEval 3 1 key (embedZMod 7 3 y))

/-- Counterexample showing why dropping the `2^{m - γ}` term in Section 3.2.3 (`main.tex:342-344`,
`ε ≤ 2^{-s/2 - 1}` when `m = n - t - s`) requires `γ - m` to grow with `s`, not merely `m < γ`:
for the Mersenne prime `p = M_3 = 7` (`γ = 3`), `k = 3`, `β = 1`, zero eavesdropping (`W = Unit`,
`t = 0`), and `s = k * γ - t - β = 8`, the actual statistical distance of MMH-MH is at least
`1 / 14 > 1 / 32 = 2^{-8/2 - 1}`. -/
theorem composition_security_asymptotic_counterexample :
    (1 / 14 : ℝ) ≤ statisticalDistance compositionAsymptoticCounterexampleJoint
        (idealJoint compositionAsymptoticCounterexampleJoint) ∧
      ¬ IsJointlyEpsSecure compositionAsymptoticCounterexampleJoint
        ((2 : ℝ) ^ (-(8 : ℝ) / 2 - 1)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcond_unit : eavesdropCond (fun _ : Fin 3 → ZMod 7 => ()) () =
      PMF.uniformOfFintype (Fin 3 → ZMod 7) := by
    ext x
    rw [eavesdropCond_apply (fun _ : Fin 3 → ZMod 7 => ()) (w := ()) ⟨0, rfl⟩ x]
    have hfib : eavesdropFiberCard (fun _ : Fin 3 → ZMod 7 => ()) () =
        Fintype.card (Fin 3 → ZMod 7) := by
      rw [eavesdropFiberCard, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)
    simp [hfib, PMF.uniformOfFintype_apply]
  have hdist_ge :
      (1 / 14 : ℝ) ≤ statisticalDistance compositionAsymptoticCounterexampleJoint
        (idealJoint compositionAsymptoticCounterexampleJoint) := by
    rw [statisticalDistance_idealJoint_eq_sum]
    have hjoint_rw :
        compositionAsymptoticCounterexampleJoint =
          (paPublicMarginal (fun _ : Fin 3 → ZMod 7 => ())
            (PMF.uniformOfFintype (Fin 3 → ZMod 7))
            (PMF.uniformOfFintype (MHKey 3))).bind fun pub =>
            ((PMF.uniformOfFintype (Fin 3 → ZMod 7)).map
              fun x => mhEval 3 1 pub.2.2 (embedZMod 7 3 (mmhEval 7 3 pub.2.1 x))).map
                (pub, ·) := by
      dsimp only [compositionAsymptoticCounterexampleJoint]
      rw [paJoint_eq_bind]
      refine congrArg _ (funext fun pub => ?_)
      have hu : pub.1 = () := Subsingleton.elim _ _
      rw [hu, hcond_unit]
    have hpt (pub : Unit × (Fin 3 → ZMod 7) × MHKey 3) :
        (1 / 14 : ℝ) ≤
          statisticalDistance (conditionalSnd compositionAsymptoticCounterexampleJoint pub)
            (PMF.uniformOfFintype (ZMod (2 ^ 1))) := by
      have hsupp : pub ∈ (paPublicMarginal (fun _ : Fin 3 → ZMod 7 => ())
          (PMF.uniformOfFintype (Fin 3 → ZMod 7))
          (PMF.uniformOfFintype (MHKey 3))).support := by
        rw [PMF.mem_support_iff, paPublicMarginal_apply, uniformOfFintype_map_apply]
        have hfib : Nat.card {a : Fin 3 → ZMod 7 // () = pub.1} ≠ 0 := by
          rw [Nat.card_eq_fintype_card]
          have : Nonempty {a : Fin 3 → ZMod 7 // () = pub.1} := ⟨⟨0, Subsingleton.elim _ _⟩⟩
          exact Fintype.card_ne_zero
        refine mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr hfib, by simp⟩)
          (mul_ne_zero ?_ ?_)
        · simp [PMF.uniformOfFintype_apply]
        · simp [PMF.uniformOfFintype_apply]
      rw [hjoint_rw, conditionalSnd_bind_pair _ _ pub hsupp]
      by_cases ha : pub.2.1 = 0
      · -- Zero key `a = 0`: output is deterministic, so distance to `Unif(ZMod 2)` is `1/2 ≥ 1/14`.
        have hconst :
            (PMF.uniformOfFintype (Fin 3 → ZMod 7)).map
                (fun x => mhEval 3 1 pub.2.2 (embedZMod 7 3 (mmhEval 7 3 pub.2.1 x))) =
              PMF.pure (mhEval 3 1 pub.2.2 (embedZMod 7 3 0)) := by
          have hfn :
              (fun x : Fin 3 → ZMod 7 =>
                  mhEval 3 1 pub.2.2 (embedZMod 7 3 (mmhEval 7 3 pub.2.1 x))) =
                Function.const _ (mhEval 3 1 pub.2.2 (embedZMod 7 3 0)) := by
            funext x
            rw [ha, mmhEval_zero_left]
            rfl
          rw [hfn, PMF.map_const]
        rw [hconst, statisticalDistance_eq_half_sum]
        set z₀ : ZMod (2 ^ 1) := mhEval 3 1 pub.2.2 (embedZMod 7 3 0)
        have hterm :
            (1 / 2 : ℝ) ≤
              |((PMF.pure z₀) z₀).toReal - ((PMF.uniformOfFintype (ZMod (2 ^ 1))) z₀).toReal| := by
          simp only [PMF.pure_apply_self, ENNReal.toReal_one, PMF.uniformOfFintype_apply,
            ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          norm_num
        have hsum_ge :
            (1 / 2 : ℝ) ≤ ∑ z : ZMod (2 ^ 1),
              |((PMF.pure z₀) z).toReal - ((PMF.uniformOfFintype (ZMod (2 ^ 1))) z).toReal| :=
          hterm.trans (Finset.single_le_sum
            (f := fun z => |((PMF.pure z₀) z).toReal -
              ((PMF.uniformOfFintype (ZMod (2 ^ 1))) z).toReal|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ z₀))
        linarith
      · -- Nonzero key `a ≠ 0`: `mmhEval 7 3 a` maps uniform inputs uniformly onto `ZMod 7`.
        have hcomp :
            (PMF.uniformOfFintype (Fin 3 → ZMod 7)).map
                (fun x => mhEval 3 1 pub.2.2 (embedZMod 7 3 (mmhEval 7 3 pub.2.1 x))) =
              (PMF.uniformOfFintype (ZMod 7)).map
                (fun y => mhEval 3 1 pub.2.2 (embedZMod 7 3 y)) := by
          rw [← mmhEval_map_uniform_of_ne_zero ha, PMF.map_comp]
          rfl
        rw [hcomp]
        have hlb := uniform_zmod_map_dist_ge (p := 7) (β := 1) (by decide)
          (fun y => mhEval 3 1 pub.2.2 (embedZMod 7 3 y))
        norm_num at hlb
        exact hlb
    calc
      (1 / 14 : ℝ) = ∑ pub : Unit × (Fin 3 → ZMod 7) × MHKey 3,
          ((compositionAsymptoticCounterexampleJoint.map Prod.fst) pub).toReal * (1 / 14 : ℝ) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
      _ ≤ ∑ pub : Unit × (Fin 3 → ZMod 7) × MHKey 3,
          ((compositionAsymptoticCounterexampleJoint.map Prod.fst) pub).toReal *
            statisticalDistance (conditionalSnd compositionAsymptoticCounterexampleJoint pub)
              (PMF.uniformOfFintype (ZMod (2 ^ 1))) :=
            Finset.sum_le_sum fun pub _ =>
              mul_le_mul_of_nonneg_left (hpt pub) ENNReal.toReal_nonneg
  have hrhs : (2 : ℝ) ^ (-(8 : ℝ) / 2 - 1) = (1 / 32 : ℝ) := by
    have h1 : (-(8 : ℝ) / 2 - 1 : ℝ) = (-5 : ℤ) := by norm_num
    rw [h1, Real.rpow_intCast]
    norm_num
  refine ⟨hdist_ge, ?_⟩
  rw [isJointlyEpsSecure_iff, hrhs]
  linarith

end CompositionSecurity

/-! ### Section 4 Parameter Constraint and Joint Non-Vacuity Witness -/

section ParameterConstraintAndWitness

/-- Section 4 (`main.tex:391, 394`): when the input block size is `n = k * γ`, the output key
length satisfies `m ≤ γ`, and the compression ratio is `r = m / n > 0`, the block count obeys
`k ≤ 1 / r`. -/
theorem block_number_le_inv_compression_ratio {k γ m n : ℕ} {r : ℝ}
    (hn : n = k * γ) (hm : m ≤ γ) (hr : r = (m : ℝ) / (n : ℝ)) (hr_pos : 0 < r) :
    (k : ℝ) ≤ 1 / r := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    by_contra hle
    push Not at hle
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    rw [hr, hm0, Nat.cast_zero, zero_div] at hr_pos
    exact lt_irrefl _ hr_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    rw [hr, hn0, Nat.cast_zero, div_zero] at hr_pos
    exact lt_irrefl _ hr_pos
  rw [le_div_iff₀ hr_pos, hr, hn, Nat.cast_mul]
  have hmul : (k : ℝ) * ((m : ℝ) / ((k : ℝ) * (γ : ℝ))) = (m : ℝ) / (γ : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := by
      intro h0
      rw [hn, Nat.cast_mul, h0, zero_mul] at hn_pos
      exact lt_irrefl _ hn_pos
    field_simp [hk_ne]
  rw [hmul, div_le_one (by exact_mod_cast (show 0 < γ by
    have : 0 < m := by exact_mod_cast hm_pos
    omega))]
  exact_mod_cast hm

/-- Nontrivial, non-constant, non-injective eavesdropping map `Z_7^2 → Fin 3` for the joint
non-vacuity witness. -/
@[expose] def nonvacuityEavesdropMap (x : Fin 2 → ZMod (mersenne 3)) : Fin 3 :=
  ⟨(x 0).val % 3, Nat.mod_lt _ (by decide)⟩

/-- Concrete Mersenne-prime MMH-MH joint distribution (`γ = 3`, `p = M_3 = 7`, `k = 2`, `β = 2`)
for the joint non-vacuity witness. -/
noncomputable def nonvacuityWitnessJoint :
    PMF ((Fin 3 × (Fin 2 → ZMod (mersenne 3)) × MHKey 3) × ZMod (2 ^ 2)) :=
  paJoint nonvacuityEavesdropMap (PMF.uniformOfFintype (Fin 2 → ZMod (mersenne 3)))
    (PMF.uniformOfFintype (MHKey 3)) (mmhEval (mersenne 3) 2)
    (fun key y => mhEval 3 2 key (embedZMod (mersenne 3) 3 y))

/-- Joint non-vacuity witness on a concrete, non-degenerate Mersenne-prime MMH-MH instance
(`γ = 3`, `p = M_3 = 7` prime, `k = 2`, `β = 2`, nontrivial non-constant non-injective
eavesdropping function `e : Z_7^2 → Fin 3`): simultaneously inhabits MMH two-universality, MH
two-universality, MMH-MH `(1/7 + 1/4)`-universality, Algorithm 1 valid evaluation, Theorem 1, the
mutual-information bound, and the composition-security bound. -/
theorem mmhMH_joint_nonvacuity_witness :
    (¬ Function.Injective nonvacuityEavesdropMap ∧
        ∃ x₁ x₂, nonvacuityEavesdropMap x₁ ≠ nonvacuityEavesdropMap x₂) ∧
      IsTwoUniversal (PMF.uniformOfFintype (Fin 2 → ZMod (mersenne 3)))
        (mmhEval (mersenne 3) 2) ∧
      IsTwoUniversal (PMF.uniformOfFintype (MHKey 3)) (mhEval 3 2) ∧
      IsUniversalHash (PMF.uniformOfFintype ((Fin 2 → ZMod (mersenne 3)) × MHKey 3))
        (mmhMHEval (mersenne 3) 2 3 2)
        ((mersenne 3 : ℝ≥0∞)⁻¹ + ((2 ^ 2 : ℕ) : ℝ≥0∞)⁻¹) ∧
      (∃ x : ZMod (2 ^ (2 * 3)), IsValidMMHInput 2 3 x) ∧
      (-Real.logb 2 ((3 : ℝ) / (7 : ℝ) ^ 2 + (7 : ℝ)⁻¹ + (4 : ℝ)⁻¹) ≤
        condRenyiEntropy nonvacuityWitnessJoint) ∧
      (mutualInfo nonvacuityWitnessJoint ≤
        ((4 : ℝ) * 3 / (7 : ℝ) ^ 2 + (4 : ℝ) / 7) / Real.log 2) ∧
      IsJointlyEpsSecure nonvacuityWitnessJoint
        (Real.sqrt ((4 : ℝ) * 3 / (7 : ℝ) ^ 2 + (4 : ℝ) / 7) / 2) := by
  have hnoninj : ¬ Function.Injective nonvacuityEavesdropMap := by
    intro hinj
    let x₀ : Fin 2 → ZMod (mersenne 3) := fun _ => 0
    let x₁ : Fin 2 → ZMod (mersenne 3) := fun i => if i = 0 then 0 else 1
    have h0 : nonvacuityEavesdropMap x₀ = nonvacuityEavesdropMap x₁ := rfl
    have heq : x₀ = x₁ := hinj h0
    have h1 : x₀ 1 = x₁ 1 := congrFun heq 1
    dsimp only [x₀, x₁] at h1
    exact absurd h1 (by decide)
  have hnonconst : ∃ x₁ x₂, nonvacuityEavesdropMap x₁ ≠ nonvacuityEavesdropMap x₂ :=
    ⟨fun _ => 0, fun _ => 1, by decide⟩
  let : Fact (mersenne 3).Prime := ⟨by decide⟩
  have hvalid : ∃ x : ZMod (2 ^ (2 * 3)), IsValidMMHInput 2 3 x :=
    ⟨0, isValidMMHInput_zero 2 3 (by decide)⟩
  have hm7 : (mersenne 3 : ℝ) = 7 := by
    rw [mersenne_eq]
    norm_num
  have hth1 : -Real.logb 2 ((3 : ℝ) / (7 : ℝ) ^ 2 + (7 : ℝ)⁻¹ + (4 : ℝ)⁻¹) ≤
      condRenyiEntropy nonvacuityWitnessJoint := by
    dsimp only [nonvacuityWitnessJoint]
    have h := theorem1_mmhMH (p := mersenne 3) (k := 2) (α := 3) (β := 2)
      (by decide) (by decide) nonvacuityEavesdropMap
    simpa only [Fintype.card_fin, hm7, Nat.cast_ofNat, show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num]
      using h
  have hmi :
      mutualInfo nonvacuityWitnessJoint ≤
        ((4 : ℝ) * 3 / (7 : ℝ) ^ 2 + (4 : ℝ) / 7) / Real.log 2 := by
    dsimp only [nonvacuityWitnessJoint]
    have h := mutualInfo_mmhMH_bound (p := mersenne 3) (k := 2) (α := 3) (β := 2)
      (by decide) (by decide) nonvacuityEavesdropMap
    simpa only [Fintype.card_fin, hm7, Nat.cast_ofNat, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      using h
  have hcomp : IsJointlyEpsSecure nonvacuityWitnessJoint
      (Real.sqrt ((4 : ℝ) * 3 / (7 : ℝ) ^ 2 + (4 : ℝ) / 7) / 2) := by
    dsimp only [nonvacuityWitnessJoint]
    have h := pa_composition_security_mmhMH (p := mersenne 3) (k := 2) (α := 3) (β := 2)
      (by decide) (by decide) nonvacuityEavesdropMap
    simpa only [Fintype.card_fin, hm7, Nat.cast_ofNat, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      using h
  exact ⟨⟨hnoninj, hnonconst⟩, mmh_isTwoUniversal (mersenne 3) 2, mh_isTwoUniversal (by decide),
    mmhMH_mersenne_isUniversalHash (by decide) (by decide), hvalid, hth1, hmi, hcomp⟩

end ParameterConstraintAndWitness

end Papers.arxiv_2105_13678

end
