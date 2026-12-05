module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.IntersectionCoreBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intersection Terms Bound (`lem:intersection-terms`, `psdness.tex` §6.8)

Assembly of `lem:intersection-terms` (`psdness.tex:1262-1269, 1668-1725`) on top of
`IntersectionCoreBounds`:

- `intersection_high_pattern_single`: pointwise sharp Frobenius bound for a single collapsed
  intersection pattern whose middle factor lies in the high-excess regime.
- `intersection_terms_depth_bound`: depth-`j` (`1 ≤ j ≤ 2 d`) operator-norm bound
  `matOpNorm (sparseAugDecompF n d D_V C j k p ω) ≤ 1 / (8 * d)` with failure probability
  `< ε / d`.
- `intersection_terms_bound`: assembled `lem:intersection-terms`, proving that with failure
  probability `< 2 * ε`,
  `matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d), (-1 : ℝ) ^ j • sparseAugDecompF n d D_V C j k p ω)
    ≤ 1 / 4`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### High-Excess Middle Factor Pointwise Frobenius Bound (`intersection_high_pattern_single`) -/

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Helper: algebraic product inequality for the high-excess single-pattern Frobenius bound. -/
private lemma high_pattern_algebra {d D_V j k_i : ℕ} {M_m B_c K_dec E_sum w_τ : ℝ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hj : 1 ≤ j)
    (hMm : 1 ≤ M_m) (hBc : 1 ≤ B_c) (hK_nn : 0 ≤ K_dec)
    (hEw : E_sum = w_τ + (k_i : ℝ)) (hw_nn : 0 ≤ w_τ)
    (hE_half : (j : ℝ) / 2 ≤ E_sum)
    (hdecay : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec ≤ 1) :
    (2 * (d : ℝ)) *
      ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
        (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
      ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
      ((2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
        (((3 * D_V : ℕ) : ℝ)) ^ w_τ * K_dec ^ E_sum) ≤ 1 := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hE_ge_half : (1 / 2 : ℝ) ≤ E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hE_nn : 0 ≤ E_sum := by linarith
  have h2j1_le : ((2 * j + 1 : ℕ) : ℝ) ≤ 6 * E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast; linarith
  have hki_le : (k_i : ℝ) ≤ E_sum := by linarith
  have h240_pow : (3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j + 1) ≤
      ((240 * (d : ℝ)) ^ 6) ^ E_sum := by
    rw [← mul_pow, ← mul_pow, show 3 * (d : ℝ) * 40 * 2 = 240 * (d : ℝ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_natCast (240 * (d : ℝ)) 6,
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h2k_pow : (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum ≤ (8 * (d : ℝ)) ^ E_sum := by
    have h1 : (2 : ℝ) ^ k_i ≤ (2 : ℝ) ^ E_sum := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hki_le
    calc (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum
        ≤ (2 : ℝ) ^ E_sum * (4 * (d : ℝ)) ^ E_sum := by gcongr
      _ = (8 * (d : ℝ)) ^ E_sum := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have h4d : 2 * (d : ℝ) * 2 ≤ ((4 * (d : ℝ)) ^ 2) ^ E_sum := by
    rw [show 2 * (d : ℝ) * 2 = 4 * (d : ℝ) by ring,
      ← Real.rpow_natCast (4 * (d : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    conv_lhs => rw [← Real.rpow_one (4 * (d : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h3DV_comb : (((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ =
      (3 * (D_V : ℝ)) ^ E_sum := by
    have h3pos : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_add h3pos, hEw, add_comm]
    push_cast; rfl
  have hconst_le : (4 * (d : ℝ)) ^ 2 * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
        (2 : ℝ) ^ 21 * (d : ℝ) ^ 2 ≤ 2 ^ 90 * (d : ℝ) ^ 11 := by
    have hcoef : (4 : ℝ) ^ 2 * 240 ^ 6 * 8 * 2 ^ 21 ≤ 2 ^ 90 := by norm_num
    have hre : (4 * (d : ℝ)) ^ 2 * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
          (2 : ℝ) ^ 21 * (d : ℝ) ^ 2 =
        ((4 : ℝ) ^ 2 * 240 ^ 6 * 8 * 2 ^ 21) * (d : ℝ) ^ 11 := by ring
    rw [hre]; gcongr
  have hre : (2 * (d : ℝ)) *
        ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
          (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
        ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
        ((2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
          (((3 * D_V : ℕ) : ℝ)) ^ w_τ * K_dec ^ E_sum) =
      (2 * (d : ℝ) * 2) *
        ((3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j + 1)) *
        ((2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum) *
        ((((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ) *
        B_c ^ E_sum * M_m ^ (2 * E_sum) * (2 : ℝ) ^ (21 * E_sum) *
        (d : ℝ) ^ (2 * E_sum) * K_dec ^ E_sum := by
    rw [pow_succ (2 : ℝ) k_i]; ring
  rw [hre, h3DV_comb]
  have hM2 : M_m ^ (2 * E_sum) = (M_m ^ 2) ^ E_sum := by
    rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have h221 : (2 : ℝ) ^ (21 * E_sum) = ((2 : ℝ) ^ 21) ^ E_sum := by
    rw [← Real.rpow_natCast (2 : ℝ) 21, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have hd2 : (d : ℝ) ^ (2 * E_sum) = ((d : ℝ) ^ 2) ^ E_sum := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  rw [hM2, h221, hd2]
  calc _ ≤ (((4 * (d : ℝ)) ^ 2) ^ E_sum) * (((240 * (d : ℝ)) ^ 6) ^ E_sum) *
          ((8 * (d : ℝ)) ^ E_sum) * (3 * (D_V : ℝ)) ^ E_sum *
          B_c ^ E_sum * (M_m ^ 2) ^ E_sum * ((2 : ℝ) ^ 21) ^ E_sum *
          ((d : ℝ) ^ 2) ^ E_sum * K_dec ^ E_sum := by gcongr
    _ = (((4 * (d : ℝ)) ^ 2 * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
            (2 : ℝ) ^ 21 * (d : ℝ) ^ 2) *
          M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec) ^ E_sum := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec) ^ E_sum := by
        refine Real.rpow_le_rpow (by positivity) ?_ hE_nn
        gcongr
    _ ≤ 1 := Real.rpow_le_one (by positivity) hdecay hE_nn

/-- Helper: `x ^ z = (√x ^ z) ^ 2` for `0 ≤ x` and `z : ℤ`. -/
private lemma zpow_eq_sqrt_zpow_sq {x : ℝ} (hx : 0 ≤ x) (z : ℤ) :
    x ^ z = ((Real.sqrt x) ^ z) ^ 2 := by
  rw [← zpow_natCast _ 2, ← _root_.zpow_mul, mul_comm z ((2 : ℕ) : ℤ), _root_.zpow_mul,
    zpow_natCast, Real.sq_sqrt hx]

/-- Helper: `√x / x ≤ 1` for `1 ≤ x`. -/
private lemma sqrt_div_self_le_one {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x / x ≤ 1 := by
  rw [div_le_one (by linarith)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Factor-wise magnitude bound on `chainCondWeight` for any pattern `(O, orb)` at depth `j ≥ 1`. -/
theorem chainCondWeight_prod_bound {n d D_V C j : ℕ} {k p M_m : ℝ}
    (hn : 1 ≤ n) (hj : 1 ≤ j) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    let x₀ := chainPermOrbitRep orb
    let τ := (chainPermOrbitPattern orb).toAugShape
    let E_sum := chainVertexExcessSum x₀.1.1 x₀.1.2
    |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| ≤
      (2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum) *
        (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
  classical
  intro x₀ τ E_sum
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let P := chainPermOrbitPattern orb
  let α := chainFactorShape O
  have hprops := chainFactorShape_props O orb
  have hE_eq : ∑ i : Fin (2 * j + 1), (α i).vertexExcess = E_sum := hprops.2.2.2.2
  have hx₀v : x₀ ∈ validChainItems n d D_V C j := (chainPermOrbitRep_props orb).2.1
  have hval := (mem_validChainItems.mp hx₀v).1
  have hlen₀ : x₀.1.1.length = j := isValidMidIntChainSk_length hval
  have h1 := chainCondWeight_abs_le (k := k) hp0 hp12 h8 hx₀v hlen₀
  have hφ := chainPermOrbitFactorEmbeds_spec orb
  have hE_sum_eq : ∑ i : Fin (2 * j + 1), (chainFactor x₀ hlen₀ i).E.card = τ.E.card := by
    have h2 : ∑ i : Fin (2 * j + 1), (α i).E.card = τ.E.card := by
      change _ = (∑ i : Fin (2 * j + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card
      have hms : ∀ (s : Finset (Fin (2 * j + 1)))
          (f : Fin (2 * j + 1) → Multiset (NonDiagEdge τ.v)),
          (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.card_add, ih,
          Finset.sum_insert ha]
      symm
      trans (∑ i : Fin (2 * j + 1), ((α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).card)
      · exact hms Finset.univ _
      · exact Finset.sum_congr rfl fun i _ ↦ Multiset.card_map ..
    rw [← h2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hφ i]; exact Multiset.card_map ..
  have hprod_le : ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x₀ hlen₀ i)| ≤
      M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
    have hfac : ∀ i : Fin (2 * j + 1),
        |stdWeight k p (chainFactor x₀ hlen₀ i)| ≤
          M_m ^ (2 * (α i).vertexExcess) * (k / (n : ℝ)) ^ (α i).vertexExcess *
            (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card := fun i ↦ by
      have hnn : 0 ≤ stdWeight k p (chainFactor x₀ hlen₀ i) := by
        simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]; positivity
      rw [abs_of_nonneg hnn]; simp only [stdWeight_eq, ribbonCoeff_eq]
      have hV_i : (chainFactor x₀ hlen₀ i).V.card = (α i).v := by
        rw [← hφ i]
        change (Finset.univ.map (chainPermOrbitFactorEmbeds orb i)).card = (α i).v
        simp [Finset.card_map, Fintype.card_fin]; rfl
      have hA_i : (chainFactor x₀ hlen₀ i).A.card = (α i).U.card := by
        rw [← hφ i]
        change ((α i).U.map (chainPermOrbitFactorEmbeds orb i)).card = (α i).U.card
        simp [Finset.card_map]
      have hB_i : (chainFactor x₀ hlen₀ i).B.card = (α i).V.card := by
        rw [← hφ i]
        change ((α i).V.map (chainPermOrbitFactorEmbeds orb i)).card = (α i).V.card
        simp [Finset.card_map]
      have hnab_i : ((chainFactor x₀ hlen₀ i).toRibbon.V \
          ((chainFactor x₀ hlen₀ i).toRibbon.A ∩ (chainFactor x₀ hlen₀ i).toRibbon.B)).card =
          (α i).nonABVerts.card := by
        rw [← hφ i]
        change ((Finset.univ.map (chainPermOrbitFactorEmbeds orb i)) \
          ((α i).U.map (chainPermOrbitFactorEmbeds orb i) ∩
            (α i).V.map (chainPermOrbitFactorEmbeds orb i))).card = (α i).nonABVerts.card
        rw [← Finset.map_inter, ← Finset.map_sdiff, Finset.card_map]; rfl
      have hm : AugRibbon.mFactor p (chainFactor x₀ hlen₀ i).toRibbon ≤
          M_m ^ (2 * (α i).vertexExcess) := by
        have h1' := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1
          (chainFactor x₀ hlen₀ i).toRibbon
          (by change (chainFactor x₀ hlen₀ i).A.card ≤ d; rw [hA_i]; exact (hprops.1 i).1.2.1)
          (by change (chainFactor x₀ hlen₀ i).B.card ≤ d; rw [hB_i]; exact (hprops.1 i).1.2.2.1)
        have h2' : (((chainFactor x₀ hlen₀ i).toRibbon.V \
            ((chainFactor x₀ hlen₀ i).toRibbon.A ∩ (chainFactor x₀ hlen₀ i).toRibbon.B)).card : ℝ)
            ≤ 2 * (α i).vertexExcess := by
          rw [hnab_i]; linarith [(α i).vertexExcess_ge.2]
        exact h1'.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
          (Real.rpow_le_rpow_of_exponent_le hMm_ge1 h2'))
      have hex_i : ((chainFactor x₀ hlen₀ i).toRibbon.V.card : ℝ) -
          (((chainFactor x₀ hlen₀ i).toRibbon.A.card +
            (chainFactor x₀ hlen₀ i).toRibbon.B.card : ℕ) : ℝ) / 2 = (α i).vertexExcess := by
        change ((chainFactor x₀ hlen₀ i).V.card : ℝ) -
          (((chainFactor x₀ hlen₀ i).A.card + (chainFactor x₀ hlen₀ i).B.card : ℕ) : ℝ) / 2 = _
        rw [hV_i, hA_i, hB_i]; rfl
      rw [hex_i, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
        (by positivity)
    calc ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x₀ hlen₀ i)|
        ≤ ∏ i : Fin (2 * j + 1), (M_m ^ (2 * (α i).vertexExcess) *
            (k / (n : ℝ)) ^ (α i).vertexExcess *
            (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card) :=
          prod_le_prod_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfac i
      _ = (∏ i : Fin (2 * j + 1), M_m ^ (2 * (α i).vertexExcess)) *
          (∏ i : Fin (2 * j + 1), (k / (n : ℝ)) ^ (α i).vertexExcess) *
          (∏ i : Fin (2 * j + 1),
            (Real.sqrt (p / (1 - p))) ^ (chainFactor x₀ hlen₀ i).E.card) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
          rw [← Real.rpow_sum_of_pos (by linarith : 0 < M_m), ← Finset.mul_sum, hE_eq,
            Finset.prod_pow_eq_pow_sum, hE_sum_eq]
          congr 2
          by_cases hk0 : k = 0
          · subst hk0
            have hE_pos : 0 < E_sum := by
              have h1 := chainVertexExcessSum_ge_half_depth hval
              have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
              linarith
            rw [zero_div, Real.zero_rpow hE_pos.ne']
            have hex_pos : ∃ i : Fin (2 * j + 1), 0 < (α i).vertexExcess := by
              by_contra hno; push Not at hno
              have hle0 : ∑ i : Fin (2 * j + 1), (α i).vertexExcess ≤ 0 :=
                Finset.sum_nonpos fun i _ ↦ hno i
              linarith
            obtain ⟨i₀, hi₀⟩ := hex_pos
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Real.zero_rpow hi₀.ne')
          · have hkn_pos : 0 < k / (n : ℝ) :=
              div_pos (lt_of_le_of_ne hk (Ne.symm hk0)) hn_pos
            rw [← Real.rpow_sum_of_pos hkn_pos, hE_eq]
  exact h1.trans (by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * j + 1)))

/-- Multiplicity-times-factorial bound `(c_orb / |Aut(τ)|) * √(|U ∩ V|!) ≤ d^{2 E_sum}`. -/
theorem chainPermOrbitMult_sqrt_fac_le {n d D_V C j : ℕ} (hd : 1 ≤ d)
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    let x₀ := chainPermOrbitRep orb
    let τ := (chainPermOrbitPattern orb).toAugShape
    ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) ≤
      (d : ℝ) ^ (2 * chainVertexExcessSum x₀.1.1 x₀.1.2) := by
  classical
  intro x₀ τ
  let P := chainPermOrbitPattern orb
  let E_sum := chainVertexExcessSum x₀.1.1 x₀.1.2
  have hprops := chainFactorShape_props O orb
  have haut_pos : (0 : ℝ) < (Fintype.card τ.autGroup : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : τ.autGroup)⟩
  have hEw : E_sum = τ.vertexExcess + (P.numIntersections : ℝ) := by
    dsimp only [E_sum]
    rw [← hprops.2.2.2.2]
    exact AugIntersectionPattern.sum_excess_eq_toAugShape_add_intersections hprops.2.2.1 P
  have hnp := AugIntersectionPattern.bound_np (D_SoS := d) hd hprops.2.2.1
    (fun i ↦ (hprops.1 i).2.2.1) (hprops.1 0).1.2.1 P
  have hc_le : (chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ) ≤
      (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) /
        (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) := by
    rw [div_le_iff₀ haut_pos]
    exact (Nat.cast_le.mpr (chainPermOrbitMult_le_numDecomp orb)).trans hnp
  have hfac1 : Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) /
        (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ) ≤ 1 :=
    sqrt_div_self_le_one (by exact_mod_cast Nat.factorial_pos _)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hw_nn : 0 ≤ τ.vertexExcess :=
    le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) τ.vertexExcess_ge.2
  calc ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ)
      ≤ ((d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) /
          (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ)) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) := by gcongr
    _ = (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) *
          (Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) /
            (((τ.U ∩ τ.V).card.factorial : ℕ) : ℝ)) := by ring
    _ ≤ (d : ℝ) ^ (2 * (P.numIntersections : ℝ) + τ.vertexExcess) * 1 := by gcongr
    _ ≤ (d : ℝ) ^ (2 * E_sum) := by
        rw [mul_one, hEw]
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)

/-- Pure scalar assembly for high-excess Frobenius pattern bounds (avoids `whnf` on shape terms). -/
private lemma high_frob_assemble {two_d patD w_abs S_tr mult_r W_r twoE_r fac_r dv_r pn_r pE_r
    patD_hi dv_ex d2E W_hi two21E kn_E np_E δ_hi p_ex δ_frob : ℝ}
    (htwo_d : 0 ≤ two_d) (hpatD : 0 ≤ patD) (hmult : 0 ≤ mult_r) (hW : 0 ≤ W_r)
    (htwoE : 0 ≤ twoE_r) (hdv : 0 ≤ dv_r) (hpn : 0 ≤ pn_r)
    (hpE : 0 ≤ pE_r) (hpatD_hi : 0 ≤ patD_hi) (hdv_ex : 0 ≤ dv_ex) (hd2E : 0 ≤ d2E)
    (hW_hi : 0 ≤ W_hi) (htwo21 : 0 ≤ two21E) (hkn : 0 ≤ kn_E)
    (hδ_hi : 0 ≤ δ_hi) (hp_ex : 0 ≤ p_ex)
    (hw_eq : w_abs = mult_r * W_r)
    (hS_le : S_tr ≤ twoE_r * fac_r * dv_r * pn_r)
    (hmult_fac : mult_r * fac_r ≤ d2E)
    (hW_le : W_r ≤ W_hi * kn_E * pE_r)
    (h2E_le : twoE_r ≤ two21E)
    (hpn_le : pE_r * pn_r ≤ np_E * δ_hi * p_ex)
    (hden_le : patD ≤ patD_hi * dv_ex)
    (halg : two_d * patD_hi * W_hi * (two21E * d2E * dv_r * (kn_E * np_E)) ≤ 1)
    (hcancel : dv_ex * p_ex ≤ 1)
    (hδ : δ_hi ≤ δ_frob) :
    two_d * patD * (w_abs * S_tr) ≤ δ_frob := by
  calc two_d * patD * (w_abs * S_tr)
      ≤ two_d * patD * ((mult_r * W_r) * (twoE_r * fac_r * dv_r * pn_r)) := by
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS_le (mul_nonneg hmult hW)) (mul_nonneg htwo_d hpatD)
    _ = two_d * patD * (mult_r * fac_r) * W_r * twoE_r * dv_r * pn_r := by ring
    _ ≤ two_d * patD * d2E * (W_hi * kn_E * pE_r) * two21E * dv_r * pn_r := by
        have h1 : two_d * patD * (mult_r * fac_r) ≤ two_d * patD * d2E :=
          mul_le_mul_of_nonneg_left hmult_fac (mul_nonneg htwo_d hpatD)
        have h2 : two_d * patD * (mult_r * fac_r) * W_r ≤
            two_d * patD * d2E * (W_hi * kn_E * pE_r) :=
          mul_le_mul h1 hW_le hW (by positivity)
        have h3 : two_d * patD * (mult_r * fac_r) * W_r * twoE_r ≤
            two_d * patD * d2E * (W_hi * kn_E * pE_r) * two21E :=
          mul_le_mul h2 h2E_le htwoE (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hdv) hpn
    _ = two_d * patD * W_hi * (two21E * d2E * dv_r) * kn_E * (pE_r * pn_r) := by ring
    _ ≤ two_d * (patD_hi * dv_ex) * W_hi * (two21E * d2E * dv_r) * kn_E *
          (np_E * δ_hi * p_ex) := by
        have h1 : two_d * patD * W_hi * (two21E * d2E * dv_r) * kn_E ≤
            two_d * (patD_hi * dv_ex) * W_hi * (two21E * d2E * dv_r) * kn_E := by gcongr
        exact mul_le_mul h1 hpn_le (mul_nonneg hpE hpn) (by positivity)
    _ = (two_d * patD_hi * W_hi * (two21E * d2E * dv_r * (kn_E * np_E))) *
          (dv_ex * p_ex) * δ_hi := by ring
    _ ≤ 1 * 1 * δ_frob :=
        mul_le_mul (mul_le_mul halg hcancel (by positivity) (by norm_num)) hδ hδ_hi (by norm_num)
    _ = δ_frob := by ring

/-- Helper: `a * b * x ≤ c → x ≤ (c / a) * b⁻¹` for `0 < a, 0 < b`. -/
private lemma le_div_mul_inv_of_mul_le {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a * b * x ≤ c) : x ≤ c / a * b⁻¹ := by
  have hab : 0 < a * b := mul_pos ha hb
  calc x = (a * b)⁻¹ * (a * b * x) := by field_simp [ha.ne', hb.ne']
    _ ≤ (a * b)⁻¹ * c := mul_le_mul_of_nonneg_left h (by positivity)
    _ = c / a * b⁻¹ := by field_simp [ha.ne', hb.ne']

/-- **Pointwise high-excess Frobenius bound (`lem:intersection-terms`, high-excess middle factor)**:
for any `1 ≤ j ≤ 2 d`, `O ∈ chainFactorOrbits`, `orb ∈ chainPermOrbits O` whose middle factor
`α j` lies in the high-excess regime of `cFunction d D_V (C + 1) 10`:
`|w| * √(E[tr(M_τ M_τᵀ)]) ≤ (δ_frob / (2 * d)) * (patDenom O orb)⁻¹`. -/
theorem intersection_high_pattern_single {n d D_V C j : ℕ} {k p M_m δ_frob : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hj : 1 ≤ j)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hδ_bound : (Real.sqrt (2 * (n : ℝ) * p)) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hdecay : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) *
        (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1)
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O})
    (hlarge : (C + 1) * d < (chainFactorShape O ⟨j, by omega⟩).nonABVerts.card)
    (hhigh : (chainFactorShape O ⟨j, by omega⟩).nonABVerts.card + (C + 1) * d <
      (chainFactorShape O ⟨j, by omega⟩).E.card) :
    let x₀ := chainPermOrbitRep orb
    let P := chainPermOrbitPattern orb
    let w := ((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) /
      (Fintype.card P.toAugShape.autGroup : ℝ)
    |w| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
      Matrix.trace (P.toAugShape.subGraphMatrix n d p ω *
        (P.toAugShape.subGraphMatrix n d p ω)ᵀ))) ≤
      (δ_frob / (2 * (d : ℝ))) * (patDenom O orb)⁻¹ := by
  classical
  intro x₀ P w
  let α := chainFactorShape O
  let τ := P.toAugShape
  set ψ := chainPermOrbitEmbed orb
  set R := (augChainOfSk x₀.1.1 x₀.2).toRibbon
  set E_sum := chainVertexExcessSum x₀.1.1 x₀.1.2
  set B_c := cBase d (C + 1)
  set j_mid : Fin (2 * j + 1) := ⟨j, by omega⟩
  set r_ex : ℕ := (α j_mid).E.card - (α j_mid).nonABVerts.card - (C + 1) * d
  have hBc_ge1 : (1 : ℝ) ≤ B_c := cBase_ge_one hd (by omega)
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hprops := chainFactorShape_props O orb
  have hE_eq : ∑ i : Fin (2 * j + 1), (α i).vertexExcess = E_sum := hprops.2.2.2.2
  have hx₀v := (chainPermOrbitRep_props orb).2.1
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hx₀v
  have hlen₀ := isValidMidIntChainSk_length hval
  have hR_eq : τ.embed ψ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
  have hRv_eq : R.V.card = τ.v := by
    have : R.V = Finset.univ.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).V = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hRA_eq : R.A.card = τ.U.card := by
    have : R.A = τ.U.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).A = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map]
  have hRB_eq : R.B.card = τ.V.card := by
    have : R.B = τ.V.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).B = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map]
  have hU_τ : τ.U.card ≤ d := by
    change ((α 0).U.map (P.augFactorEmbed 0)).card ≤ d
    rw [Finset.card_map]; exact (hprops.1 0).1.2.1
  have hv_τ : τ.v ≤ 3 * D_V :=
    (AugIntersectionPattern.card_parts_le_gluedVerts P).trans hprops.2.2.2.1
  have hden_pos : 0 < patDenom O orb := patDenom_pos hd hDV (by omega) O orb
  have haut_pos : (0 : ℝ) < (Fintype.card τ.autGroup : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  -- Step 1: Bound `patDenom O orb` with `(8 * D_V) ^ r_ex`:
  have hCprod_le : ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i) ≤
      (40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_ex := by
    have hfac : ∀ i : Fin (2 * j + 1),
        cFunction d D_V (C + 1) 10 (α i) ≤
          (40 * B_c ^ (α i).vertexExcess) *
            if i = j_mid then (8 * (D_V : ℝ)) ^ r_ex else 1 := fun i ↦ by
      by_cases hij : i = j_mid
      · subst hij
        rw [ite_eq_left rfl]
        exact cFunction_le_high hd (by omega) (hprops.1 j_mid).1 hlarge hhigh
      · rw [ite_eq_right hij, mul_one]
        exact cFunction_le_core_or_triv hd (by omega) (hprops.1 i).1 (hprops.1 i).2.1
          (Or.inr (hprops.2.1 i (fun h ↦ hij (Fin.ext h))).2)
    calc ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i)
        ≤ ∏ i : Fin (2 * j + 1), ((40 * B_c ^ (α i).vertexExcess) *
            if i = j_mid then (8 * (D_V : ℝ)) ^ r_ex else 1) :=
          prod_le_prod_nonneg Finset.univ
            (fun i _ ↦ (cFunction_pos hd hDV (by omega) _).le) fun i _ ↦ hfac i
      _ = (∏ i : Fin (2 * j + 1), (40 * B_c ^ (α i).vertexExcess)) *
            (∏ i : Fin (2 * j + 1), if i = j_mid then (8 * (D_V : ℝ)) ^ r_ex else 1) :=
          Finset.prod_mul_distrib
      _ = (40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_ex := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_sum_of_pos (by linarith : 0 < B_c), hE_eq, Finset.prod_ite_eq']
          simp
  have hden_le : patDenom O orb ≤
      ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
        (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
        (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections) * (8 * (D_V : ℝ)) ^ r_ex := by
    simp only [patDenom_eq]; rw [hE_eq]
    calc _ ≤ (3 * (d : ℝ)) ^ (2 * j + 1) *
            ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_ex) *
            (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
            (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections := by gcongr
      _ = _ := by ring
  -- Step 2: Apply `improper_frobenius_trick_first_part` and take `√`!
  have hfrob := improper_frobenius_trick_first_part (n := n) (d := d) hp0 hp12 τ
  dsimp only at hfrob
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_mem_eq_sup' τ.activeLinSet_nonempty fun S ↦
    (((1 - p) / p) ^ ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
      (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)
  have hfrob_S : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
      (4 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
        ((τ.U ∩ τ.V).card.factorial : ℝ) * (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) *
        ((((1 - p) / p) ^ ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
          (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) := by
    exact hfrob.trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun S' hS' ↦
        (Finset.le_sup' (f := fun S' ↦
          (((1 - p) / p) ^ ((τ.E.card : ℤ) - (S'.card : ℤ) -
            2 * ((τ.edgeSupport \ S').card : ℤ))) *
            (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S').isolatedVerts.card))
          (show S' ∈ τ.activeLinSet from by simpa [AugShape.mem_activeLinSet] using hS')).trans_eq
          hSmax) (by positivity))
  have hsqrt_frob : Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
      (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) *
        (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
        ((Real.sqrt ((1 - p) / p)) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
        (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) := by
    have h4 : (4 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) =
        ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have hv_pow : (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) ≤
        ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 := by
      have hnab_eq : τ.v - (τ.U ∩ τ.V).card = τ.nonABVerts.card := by
        simp [AugShape.nonABVerts_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hnab_le : (τ.nonABVerts.card : ℝ) ≤ 2 * τ.vertexExcess := by
        linarith [τ.vertexExcess_ge.2]
      have h3ge1 : (1 : ℝ) ≤ ((3 * D_V : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 3 * D_V by omega)
      calc (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card)
          ≤ (((3 * D_V : ℕ) : ℝ)) ^ τ.nonABVerts.card := by
            rw [hnab_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv_τ) _
        _ ≤ (((3 * D_V : ℕ) : ℝ)) ^ (2 * τ.vertexExcess) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h3ge1 hnab_le
        _ = ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have h1p_sq : ((1 - p) / p) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ)) =
        ((Real.sqrt ((1 - p) / p)) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) ^ 2 :=
      zpow_eq_sqrt_zpow_sq (by positivity) _
    have hn_sq : (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) =
        ((Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt hn_pos.le]
    have hsq_le : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
        ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
          Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) *
          (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
          ((Real.sqrt ((1 - p) / p)) ^
            ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
          (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2 := by
      refine hfrob_S.trans ?_
      rw [h4, h1p_sq, hn_sq]
      calc ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) ^ 2 *
            ((τ.U ∩ τ.V).card.factorial : ℝ) * (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) *
            (((Real.sqrt ((1 - p) / p)) ^
              ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) ^ 2 *
              ((Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2)
          ≤ ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) ^ 2 *
              (Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ)) ^ 2 *
              ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 *
              (((Real.sqrt ((1 - p) / p)) ^
                ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) ^ 2 *
                ((Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]; gcongr
        _ = _ := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  -- Step 3: Apply `excess_charging_lin` + `aug_chain_tradeoff_lin_nat` to `(R, E_lin, U)`!
  obtain ⟨hElin_sub, hsdiff_card, hdrop, hiso_card, _⟩ := transport_activeLin O orb hS
  set E_lin := S.map (mapNonDiagEdgeEmb ψ)
  have hconn := aug_chain_connected hval hU
  have hU_sub_E : x₀.2.toRibbon.edgeSupport ⊆ R.edgeSupport := by
    have hroles := chainFactorList_roles x₀.1.1 x₀.2 j
      (by rw [chainFactorList_length, hlen₀]; omega)
    have hU_fac : chainFactor x₀ hlen₀ j_mid = x₀.2 := hroles.1 hlen₀.symm
    have hE_all := (augChainOfSk_fields_eq_chainFactor hx₀v hlen₀).2.2.2.1
    intro e he
    simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
      Multiset.mem_toFinset] at he ⊢
    change e ∈ (augChainOfSk x₀.1.1 x₀.2).E
    rw [hE_all]
    have hmem : ∀ (s : Finset (Fin (2 * j + 1))) (i : Fin (2 * j + 1)), i ∈ s →
        ∀ (f : Fin (2 * j + 1) → Multiset (NonDiagEdge n)), e ∈ f i → e ∈ ∑ k ∈ s, f k := by
      intro s i hi f hfi; induction s using Finset.induction_on with
      | empty => exact (Finset.notMem_empty _ hi).elim
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Multiset.mem_add]
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hfi
        · exact Or.inr (ih his)
    exact hmem Finset.univ j_mid (Finset.mem_univ _) _ (hU_fac.symm ▸ he)
  have hex_ch := excess_charging_lin R hconn (V₀ := x₀.2.V) (E₀ := x₀.2.toRibbon.edgeSupport)
    hU_sub_E (fun e he v hv ↦ x₀.2.hE e (Multiset.mem_toFinset.mp he) v hv) hElin_sub
  -- Relate `x₀.2` counts to `α j_mid`:
  have hφ_mid : (α j_mid).embed (chainPermOrbitFactorEmbeds orb j_mid) = x₀.2 := by
    rw [chainPermOrbitFactorEmbeds_spec orb j_mid]
    exact (chainFactorList_roles x₀.1.1 x₀.2 j
      (by rw [chainFactorList_length, hlen₀]; omega)).1 hlen₀.symm
  have hUE_card : x₀.2.toRibbon.edgeSupport.card = (α j_mid).E.card := by
    have h1 : x₀.2.E.card = (α j_mid).E.card := by rw [← hφ_mid]; exact Multiset.card_map ..
    have hT₀sk := (isValidMidIntChainSk_pieces hval).1
    have hUp := (mem_permMiddleOfMidSet_props hT₀sk hU).1
    rw [← h1]; exact Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hUp)
  have hUV_le : x₀.2.V.card ≤ (α j_mid).nonABVerts.card + d := by
    have h1 : x₀.2.V.card = (α j_mid).v := by
      rw [← hφ_mid]
      change (Finset.univ.map (chainPermOrbitFactorEmbeds orb j_mid)).card = (α j_mid).v
      simp [Finset.card_map, Fintype.card_fin]; rfl
    have h2 : (α j_mid).nonABVerts.card + ((α j_mid).U ∩ (α j_mid).V).card = (α j_mid).v := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((α j_mid).U ∩ (α j_mid).V))
      simpa [AugShape.nonABVerts_eq, Fintype.card_fin] using this
    have h3 : ((α j_mid).U ∩ (α j_mid).V).card ≤ d :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hprops.1 j_mid).1.2.1
    omega
  have hedge_lb : τ.v + (τ.withSimpleEdges S).isolatedVerts.card + (C - 1) * d + r_ex ≤
      S.card + 2 * (τ.edgeSupport \ S).card := by
    have h2_c : (α j_mid).nonABVerts.card + (C + 1) * d < (α j_mid).E.card := hhigh
    have h3_c : (R.edgeSupport \ E_lin).card = (τ.edgeSupport \ S).card := hsdiff_card
    have h4_c : (τ.withSimpleEdges S).isolatedVerts.card = (isolatedVertsOfEdgeSet R E_lin).card :=
      hiso_card
    rw [hRv_eq, ← h4_c, hUE_card, Finset.card_map, h3_c, hRA_eq] at hex_ch
    dsimp only [r_ex]
    have hCd : (C - 1) * d + 2 * d = (C + 1) * d := by
      have : C - 1 + 2 = C + 1 := by omega
      calc (C - 1) * d + 2 * d = (C - 1 + 2) * d := by ring
        _ = (C + 1) * d := by rw [this]
    omega
  -- Also `τ.v + |I_β| ≤ E_sum + d` from `aug_chain_tradeoff_lin_nat`!
  have hvI_le : ((τ.v + (τ.withSimpleEdges S).isolatedVerts.card : ℕ) : ℝ) ≤ E_sum + (d : ℝ) := by
    have htr := aug_chain_tradeoff_lin_nat hval hU hElin_sub hdrop
    have hEx_eq := chainVertexExcessSum_eq hval
    have hbd_mono := validMidIntChainSk_bd_mono hval
    have hT₀sk := (isValidMidIntChainSk_pieces hval).1
    have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
    have hvab := augChainOfSk_vab x₀.1.1 (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
      (congrArg Ribbon.B hsk)
    have hs_le : mvsCard (graphOfEdgeSet E_lin) R.A R.B ≤ d :=
      (mvsCard_le_left _ _ _).trans (hRA_eq.symm ▸ hU_τ)
    have htr_R : ((τ.v + (τ.withSimpleEdges S).isolatedVerts.card +
          chainPairBdSum x₀.1.1 + x₀.1.2.A.card : ℕ) : ℝ) ≤
        ((x₀.1.2.V.card + chainPairVertSum x₀.1.1 + d : ℕ) : ℝ) := by
      rw [← hRv_eq, hiso_card]
      exact_mod_cast (htr.trans (Nat.add_le_add_left hs_le _))
    have h1 : (x₀.1.2.A.card : ℝ) ≤ ((chainRibbon x₀.1.1 x₀.1.2).A.card : ℝ) := by
      exact_mod_cast hbd_mono.2.1
    have h2 : (x₀.1.2.A.card : ℝ) ≤ ((chainRibbon x₀.1.1 x₀.1.2).B.card : ℝ) := by
      exact_mod_cast hbd_mono.2.2
    dsimp only [E_sum]; rw [hEx_eq]
    push_cast at htr_R ⊢; linarith
  -- Combine `√(p/(1-p))` and `√n` factors:
  have hsqrt_pos : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 h1p)
  have hsqrt_inv : Real.sqrt ((1 - p) / p) = (Real.sqrt (p / (1 - p)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2np_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) := by
    rw [Real.one_le_sqrt]; linarith
  have hpn_bound : (Real.sqrt (p / (1 - p))) ^ τ.E.card *
        ((Real.sqrt ((1 - p) / p)) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
        (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum *
        ((Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt (2 * p)) ^ ((C - 1) * d)) *
        (Real.sqrt (2 * p)) ^ r_ex := by
    have h1 : (Real.sqrt (p / (1 - p))) ^ τ.E.card *
          ((Real.sqrt ((1 - p) / p)) ^
            ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) =
        (Real.sqrt (p / (1 - p))) ^ (S.card + 2 * (τ.edgeSupport \ S).card) := by
      rw [hsqrt_inv, _root_.inv_zpow', ← zpow_natCast, ← zpow_add₀ hsqrt_pos.ne',
        show ((τ.E.card : ℤ) + -((τ.E.card : ℤ) - (S.card : ℤ) -
          2 * ((τ.edgeSupport \ S).card : ℤ))) =
          ((S.card + 2 * (τ.edgeSupport \ S).card : ℕ) : ℤ) by omega,
        zpow_natCast]
    rw [h1]
    have h2 : (Real.sqrt (p / (1 - p))) ^ (S.card + 2 * (τ.edgeSupport \ S).card) ≤
        (Real.sqrt (2 * p)) ^
          (τ.v + (τ.withSimpleEdges S).isolatedVerts.card + (C - 1) * d + r_ex) :=
      (pow_le_pow_of_le_one hsqrt_pos.le hsqrt_le_1 hedge_lb).trans
        (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le_2p _)
    have h3 : (Real.sqrt (2 * p)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) *
          (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) ≤
        (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ d := by
      rw [← mul_pow, ← Real.sqrt_mul (by positivity),
        show 2 * p * (n : ℝ) = 2 * (n : ℝ) * p by ring,
        ← Real.rpow_natCast, ← Real.rpow_natCast _ d,
        ← Real.rpow_add (Real.sqrt_pos.mpr (by positivity))]
      exact Real.rpow_le_rpow_of_exponent_le h2np_ge1 hvI_le
    calc _ ≤ (Real.sqrt (2 * p)) ^
            (τ.v + (τ.withSimpleEdges S).isolatedVerts.card + (C - 1) * d + r_ex) *
            (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) := by gcongr
      _ = ((Real.sqrt (2 * p)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) *
            (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) *
            (Real.sqrt (2 * p)) ^ ((C - 1) * d) * (Real.sqrt (2 * p)) ^ r_ex := by
          rw [pow_add, pow_add]; ring
      _ ≤ ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ d) *
            (Real.sqrt (2 * p)) ^ ((C - 1) * d) * (Real.sqrt (2 * p)) ^ r_ex := by gcongr
      _ = _ := by ring
  -- Step 4: Bound `c_orb / |Aut(τ)| * √(|U ∩ V|!) ≤ d^{2 E_sum}`:
  have hEw : E_sum = τ.vertexExcess + (P.numIntersections : ℝ) := by
    rw [← hE_eq]
    exact AugIntersectionPattern.sum_excess_eq_toAugShape_add_intersections hprops.2.2.1 P
  have hmult_fac : ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) ≤ (d : ℝ) ^ (2 * E_sum) :=
    chainPermOrbitMult_sqrt_fac_le hd O orb
  -- Step 5: Bound `|chainCondWeight|` and `2^{|E| - |E_unique|}`:
  have hW_le : |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| ≤
      (2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum) *
        (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card :=
    chainCondWeight_prod_bound hn hj hp0 hp12 hk h8 hMm_ge1 hMm O orb
  have h2E_le : (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) ≤ (2 : ℝ) ^ (21 * E_sum) := by
    have h1 : ((τ.E.card - τ.edgeSupport.card : ℕ) : ℝ) ≤ (τ.E.card : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le ..)
    have h2 := pattern_E_card_le O orb; rw [hE_eq] at h2
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h1.trans h2)
  -- Step 6: Assemble via `high_pattern_algebra`!
  have hw_abs : |w| = ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
      |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| := by
    dsimp only [w]
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg haut_pos.le]
    ring
  have h8DV_cancel : (8 * (D_V : ℝ)) ^ r_ex * (Real.sqrt (2 * p)) ^ r_ex ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h8_sqrt
  have htarget : (2 * (d : ℝ)) * patDenom O orb *
      (|w| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)))) ≤ δ_frob := by
    have hkn : (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum =
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
    have hw_nn : 0 ≤ τ.vertexExcess :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) τ.vertexExcess_ge.2
    have halg := high_pattern_algebra hd hDV hj hMm_ge1 hBc_ge1 (by positivity)
      hEw hw_nn (chainVertexExcessSum_ge_half_depth hval) hdecay
    rw [← hkn] at halg
    have hS_le' : Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
        (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
          Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) *
          (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
          ((Real.sqrt ((1 - p) / p)) ^
            ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ)) *
            (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) := by
      simpa only [mul_assoc] using hsqrt_frob
    have hW_le' : |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| ≤
        ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
          (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := hW_le
    have hpn_le' : (Real.sqrt (p / (1 - p))) ^ τ.E.card *
          ((Real.sqrt ((1 - p) / p)) ^
            ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ)) *
            (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ≤
        (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum *
          ((Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt (2 * p)) ^ ((C - 1) * d)) *
          (Real.sqrt (2 * p)) ^ r_ex := by
      simpa only [mul_assoc] using hpn_bound
    exact high_frob_assemble (by positivity) hden_pos.le (by positivity) (abs_nonneg _)
      (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _) (pow_nonneg (Real.sqrt_nonneg _) _))
      (pow_nonneg (Real.sqrt_nonneg _) _)
      (by positivity) (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (by positivity) (by positivity) (Real.rpow_nonneg (by positivity) _)
      (by positivity) (by positivity)
      hw_abs hS_le' hmult_fac hW_le' h2E_le hpn_le' hden_le halg
      h8DV_cancel hδ_bound
  exact le_div_mul_inv_of_mul_le (by positivity) hden_pos htarget

/-! ### Depth-`j` Bound and Assembled `lem:intersection-terms` -/

/-- Depth-`j` (`1 ≤ j ≤ 2 d`) bound: with failure probability strictly less than `ε / d`,
`matOpNorm (sparseAugDecompF n d D_V C j k p ω) ≤ 1 / (8 * d)`. -/
theorem intersection_terms_depth_bound {n d D_V C j : ℕ} {k p ε M_m δ_frob : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hj : 1 ≤ j)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ_pos : 0 ≤ δ_frob) (hδ_eps : 128 * (d : ℝ) * δ_frob ^ 2 ≤ ε)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hδ_bound : (Real.sqrt (2 * (n : ℝ) * p)) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hdecay_core : ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
      (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
        (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_frob : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) *
        (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / (8 * (d : ℝ))) < matOpNorm (sparseAugDecompF n d D_V C j k p ω)
      then (1 : ℝ) else 0) < ε / (d : ℝ) := by
  classical
  have hp1 : p < 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let O_all := (chainFactorOrbits n d D_V C j).attach
  let isCoreO : {O // O ∈ chainFactorOrbits n d D_V C j} → Prop := fun O ↦
    (chainFactorShape O ⟨j, by omega⟩).nonABVerts.card ≤ (C + 1) * d ∨
    (chainFactorShape O ⟨j, by omega⟩).E.card ≤
      (chainFactorShape O ⟨j, by omega⟩).nonABVerts.card + (C + 1) * d
  let O_core := O_all.filter isCoreO
  let O_high := O_all.filter fun O ↦ ¬ isCoreO O
  let wtTerm : (O : {O // O ∈ chainFactorOrbits n d D_V C j}) →
      {orb // orb ∈ chainPermOrbits O} → ℝ := fun O orb ↦
    let x₀ := chainPermOrbitRep orb
    let P := chainPermOrbitPattern orb
    ((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) /
      (Fintype.card P.toAugShape.autGroup : ℝ)
  let pairCore := O_core.sigma fun O ↦ (chainPermOrbits O).attach
  let pairHigh := O_high.sigma fun O ↦ (chainPermOrbits O).attach
  let M_core : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun ω ↦
    ∑ z ∈ pairCore, wtTerm z.1 z.2 • (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω
  let M_high : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun ω ↦
    ∑ z ∈ pairHigh, wtTerm z.1 z.2 • (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω
  have hM_split : ∀ ω : NonDiagEdge n → Bool,
      sparseAugDecompF n d D_V C j k p ω = M_core ω + M_high ω := fun ω ↦ by
    rw [sparseAugDecompF_eq_sum_patterns]
    have hdisj : Disjoint O_core O_high := Finset.disjoint_left.mpr fun O h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : O_core ∪ O_high = O_all := by
      ext O; simp only [O_core, O_high, Finset.mem_union, Finset.mem_filter]
      by_cases h : isCoreO O <;> simp [h]
    change ∑ O ∈ O_all, ∑ orb ∈ (chainPermOrbits O).attach,
        wtTerm O orb • (chainPermOrbitPattern orb).toAugShape.subGraphMatrix n d p ω = _
    rw [← hunion, Finset.sum_union hdisj]
    simp only [M_core, M_high, pairCore, pairHigh, Finset.sum_sigma]
  have hsum_inv_sub : ∀ sub : Finset {O // O ∈ chainFactorOrbits n d D_V C j},
      ∑ z ∈ sub.sigma (fun O ↦ (chainPermOrbits O).attach), (patDenom z.1 z.2)⁻¹ ≤ 1 := fun sub ↦ by
    rw [Finset.sum_sigma]
    calc ∑ O ∈ sub, ∑ orb ∈ (chainPermOrbits O).attach, (patDenom O orb)⁻¹
        ≤ ∑ O ∈ O_all, ∑ orb ∈ (chainPermOrbits O).attach, (patDenom O orb)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun O _ ↦ Finset.mem_attach _ O)
            fun O _ _ ↦ Finset.sum_nonneg fun orb _ ↦
              inv_nonneg.mpr (patDenom_pos hd hDV (by omega) O orb).le
      _ ≤ 1 := sum_inv_patDenom_le_one hd hDV hC
  -- Part 1: Core failure probability `< ε / (2 * d)`:
  have hcore_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω) then (1 : ℝ) else 0) < ε / (2 * (d : ℝ)) := by
    by_cases hne : pairCore.Nonempty
    · let bad : (Σ O : {O // O ∈ chainFactorOrbits n d D_V C j},
          {orb // orb ∈ chainPermOrbits O}) → (NonDiagEdge n → Bool) → Prop := fun z ω ↦
        (1 / (16 * (d : ℝ))) * (patDenom z.1 z.2)⁻¹ <
          |wtTerm z.1 z.2| *
            matOpNorm ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)
      have himp : ∀ ω : NonDiagEdge n → Bool,
          (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω) → ∃ z ∈ pairCore, bad z ω := by
        intro ω hgt; by_contra hnone; push Not at hnone
        have hle : matOpNorm (M_core ω) ≤ 1 / (16 * (d : ℝ)) := by
          calc matOpNorm (M_core ω)
              ≤ ∑ z ∈ pairCore, matOpNorm (wtTerm z.1 z.2 •
                  (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) :=
                matOpNorm_sum_le pairCore _
            _ = ∑ z ∈ pairCore, |wtTerm z.1 z.2| *
                  matOpNorm ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) :=
                Finset.sum_congr rfl fun z _ ↦ matOpNorm_smul _ _
            _ ≤ ∑ z ∈ pairCore, (1 / (16 * (d : ℝ))) * (patDenom z.1 z.2)⁻¹ :=
                Finset.sum_le_sum fun z hz ↦ not_lt.mp (hnone z hz)
            _ = (1 / (16 * (d : ℝ))) * ∑ z ∈ pairCore, (patDenom z.1 z.2)⁻¹ := by
                rw [Finset.mul_sum]
            _ ≤ (1 / (16 * (d : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left (hsum_inv_sub O_core) (by positivity)
            _ = 1 / (16 * (d : ℝ)) := mul_one _
        linarith
      have hstep1 : Cslib.BitString.bernoulliAverage p (fun ω ↦
            if (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω) then (1 : ℝ) else 0) ≤
          ∑ z ∈ pairCore, Cslib.BitString.bernoulliAverage p (fun ω ↦
            if bad z ω then (1 : ℝ) else 0) :=
        (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
          by_cases h : (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω)
          · rw [ite_eq_left h, ite_eq_left (himp ω h)]
          · rw [ite_eq_right h]; split_ifs <;> norm_num).trans
          (bernoulliAverage_exists_le_sum hp0.le hp1.le pairCore bad)
      have hstep2 : ∑ z ∈ pairCore, Cslib.BitString.bernoulliAverage p (fun ω ↦
            if bad z ω then (1 : ℝ) else 0) <
          ∑ z ∈ pairCore, (ε / (2 * (d : ℝ))) * (patDenom z.1 z.2)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty hne fun z hz ↦ by
          have hOc : isCoreO z.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).1).2
          exact intersection_core_pattern_single hn hd hDV hC hj hDV_log hp0 hp12 hnp_ge1 hk hε hε1
            h8 hMm_ge1 hMm hsep_cancel hdecay_core z.1 z.2 hOc
      have hstep3 : ∑ z ∈ pairCore, (ε / (2 * (d : ℝ))) * (patDenom z.1 z.2)⁻¹ ≤
          ε / (2 * (d : ℝ)) := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hsum_inv_sub O_core) (by positivity)).trans_eq (mul_one _)
      linarith
    · have hem : pairCore = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have h0 : ∀ ω, M_core ω = 0 := fun ω ↦ by simp [M_core, hem]
      have hzero : Cslib.BitString.bernoulliAverage p (fun ω ↦
            if (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω) then (1 : ℝ) else 0) = 0 := by
        have : (fun ω ↦ if (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω) then (1 : ℝ) else 0) =
            fun _ ↦ 0 := by
          funext ω; rw [h0 ω, matOpNorm_zero]; exact ite_eq_right (not_lt.mpr (by positivity))
        rw [this]; unfold Cslib.BitString.bernoulliAverage; simp
      rw [hzero]; positivity
  -- Part 2: High-excess failure probability `< ε / (2 * d)` via Frobenius trick + Markov:
  have hhigh_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / (16 * (d : ℝ))) < matOpNorm (M_high ω) then (1 : ℝ) else 0) < ε / (2 * (d : ℝ)) := by
    have htr_le : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (M_high ω * (M_high ω)ᵀ)) ≤ (δ_frob / (2 * (d : ℝ))) ^ 2 := by
      have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
        (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
        (fun ω ↦ by
          unfold Cslib.BitString.bernoulliWeight
          exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
        pairHigh (fun z ω ↦ wtTerm z.1 z.2 •
          (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)
      have hterm : ∀ z ∈ pairHigh,
          Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((wtTerm z.1 z.2 •
              (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
              (wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ))) ≤
          (δ_frob / (2 * (d : ℝ))) * (patDenom z.1 z.2)⁻¹ := fun z hz ↦ by
        have htr_smul : ∀ ω, Matrix.trace ((wtTerm z.1 z.2 •
              (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
              (wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ) =
            (wtTerm z.1 z.2) ^ 2 *
              Matrix.trace ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω *
                ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.trace_smul, smul_eq_mul, sq]
        have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
              Matrix.trace ((wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
                (wtTerm z.1 z.2 •
                  (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ)) =
            (wtTerm z.1 z.2) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
              Matrix.trace ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω *
                ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ)) := by
          simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [havg_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
        have hnotc : ¬ isCoreO z.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).1).2
        simp only [isCoreO, not_or, not_le] at hnotc
        exact intersection_high_pattern_single hn hd hDV hC hj hp0 hp12 hnp_ge1 hk h8
          hMm_ge1 hMm h8_sqrt hδ_bound hdecay_frob z.1 z.2 hnotc.1 hnotc.2
      have hsum_le : ∑ z ∈ pairHigh, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((wtTerm z.1 z.2 •
              (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
              (wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ))) ≤
          δ_frob / (2 * (d : ℝ)) := by
        calc _ ≤ ∑ z ∈ pairHigh, (δ_frob / (2 * (d : ℝ))) * (patDenom z.1 z.2)⁻¹ :=
              Finset.sum_le_sum hterm
          _ = (δ_frob / (2 * (d : ℝ))) * ∑ z ∈ pairHigh, (patDenom z.1 z.2)⁻¹ := by
              rw [Finset.mul_sum]
          _ ≤ (δ_frob / (2 * (d : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left (hsum_inv_sub O_high) (by positivity)
          _ = δ_frob / (2 * (d : ℝ)) := mul_one _
      exact hfrob2.trans (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2)
    have hsq_exp : Cslib.BitString.bernoulliAverage p (fun ω ↦ (matOpNorm (M_high ω)) ^ 2) ≤
        (ε / (2 * (d : ℝ))) * (1 / (16 * (d : ℝ))) ^ 2 := by
      have hpt : ∀ ω, (matOpNorm (M_high ω)) ^ 2 ≤ Matrix.trace (M_high ω * (M_high ω)ᵀ) :=
        fun ω ↦ by
        simpa using matOpNorm_pow_two_mul_le_trace_pow (M_high ω) (q := 1) le_rfl
      have hδsq : (δ_frob / (2 * (d : ℝ))) ^ 2 ≤
          (ε / (2 * (d : ℝ))) * (1 / (16 * (d : ℝ))) ^ 2 := by
        have hpos3 : 0 < 512 * (d : ℝ) ^ 3 := by positivity
        rw [show (δ_frob / (2 * (d : ℝ))) ^ 2 = (128 * (d : ℝ) * δ_frob ^ 2) / (512 * (d : ℝ) ^ 3)
          by field_simp [hd_pos.ne']; ring]
        rw [show (ε / (2 * (d : ℝ))) * (1 / (16 * (d : ℝ))) ^ 2 = ε / (512 * (d : ℝ) ^ 3)
          by field_simp [hd_pos.ne']; ring]
        exact div_le_div_of_nonneg_right hδ_eps hpos3.le
      exact ((Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le hpt).trans htr_le).trans hδsq
    have hmarkov := bernoulliAverage_markov_lt hp0.le hp1.le
      (f := fun ω ↦ (matOpNorm (M_high ω)) ^ 2) (fun _ ↦ sq_nonneg _)
      (t := (1 / (16 * (d : ℝ))) ^ 2) (by positivity) (by positivity) hsq_exp
    refine lt_of_le_of_lt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_) hmarkov
    by_cases h : (1 / (16 * (d : ℝ))) < matOpNorm (M_high ω)
    · have hsq : (1 / (16 * (d : ℝ))) ^ 2 < (matOpNorm (M_high ω)) ^ 2 := by
        nlinarith [show (0 : ℝ) < 1 / (16 * (d : ℝ)) by positivity]
      rw [ite_eq_left h, ite_eq_left hsq]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  -- Combine Core and High-Excess:
  have h816 : (1 / (16 * (d : ℝ))) + (1 / (16 * (d : ℝ))) = 1 / (8 * (d : ℝ)) := by
    field_simp [hd_pos.ne']; ring
  have heps2 : ε / (2 * (d : ℝ)) + ε / (2 * (d : ℝ)) = ε / (d : ℝ) := by
    field_simp [hd_pos.ne']; ring
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / (8 * (d : ℝ))) < matOpNorm (sparseAugDecompF n d D_V C j k p ω)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω) then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / (16 * (d : ℝ))) < matOpNorm (M_high ω) then (1 : ℝ) else 0) :=
    (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
      by_cases h : (1 / (8 * (d : ℝ))) < matOpNorm (sparseAugDecompF n d D_V C j k p ω)
      · have htri : matOpNorm (sparseAugDecompF n d D_V C j k p ω) ≤
            matOpNorm (M_core ω) + matOpNorm (M_high ω) := by
          rw [hM_split ω]; exact matOpNorm_add_le _ _
        have hdisj : (1 / (16 * (d : ℝ))) < matOpNorm (M_core ω) ∨
            (1 / (16 * (d : ℝ))) < matOpNorm (M_high ω) := by
          by_contra hboth; push Not at hboth; linarith
        rw [ite_eq_left h, ite_eq_left hdisj]
      · rw [ite_eq_right h]; split_ifs <;> norm_num).trans
      (bernoulliAverage_or_le_add hp0.le hp1.le _ _)
  linarith

/-- **Lemma (`lem:intersection-terms`, `psdness.tex:1262-1269, 1668-1725`)**:
under the spectral-norm and Frobenius decay hypotheses, with failure probability strictly less
than `2 * ε`,
`matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d), (-1 : ℝ) ^ j • sparseAugDecompF n d D_V C j k p ω)
  ≤ 1 / 4`. -/
theorem intersection_terms_bound {n d D_V C : ℕ} {k p ε M_m δ_frob : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ_pos : 0 ≤ δ_frob) (hδ_eps : 128 * (d : ℝ) * δ_frob ^ 2 ≤ ε)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hδ_bound : (Real.sqrt (2 * (n : ℝ) * p)) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hdecay_core : ((4 * (d : ℝ) / ε) ^ (1 / (D_V : ℝ))) *
      (2 ^ 140 * (d : ℝ) ^ 18 * M_m ^ 2 * (cBase d (C + 1)) ^ 2 *
        (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_frob : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) *
        (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
        ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω)
      then (1 : ℝ) else 0) < 2 * ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let bad : ℕ → (NonDiagEdge n → Bool) → Prop := fun j ω ↦
    (1 / (8 * (d : ℝ))) < matOpNorm (sparseAugDecompF n d D_V C j k p ω)
  have hIcc_ne : (Finset.Icc 1 (2 * d)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hIcc_card : (Finset.Icc 1 (2 * d)).card = 2 * d := by simp
  have himp : ∀ ω : NonDiagEdge n → Bool,
      (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
        ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) →
      ∃ j ∈ Finset.Icc 1 (2 * d), bad j ω := by
    intro ω hgt; by_contra hnone; push Not at hnone
    have hle : matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
        ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) ≤ 1 / 4 := by
      calc matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
              ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω)
          ≤ ∑ j ∈ Finset.Icc 1 (2 * d),
              matOpNorm (((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) :=
            matOpNorm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc 1 (2 * d), matOpNorm (sparseAugDecompF n d D_V C j k p ω) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [matOpNorm_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ _j ∈ Finset.Icc 1 (2 * d), (1 / (8 * (d : ℝ))) :=
            Finset.sum_le_sum fun j hj ↦ not_lt.mp (hnone j hj)
        _ = ((2 * d : ℕ) : ℝ) * (1 / (8 * (d : ℝ))) := by
            rw [Finset.sum_const, hIcc_card, nsmul_eq_mul]
        _ = 1 / 4 := by push_cast; field_simp [hd_pos.ne']; ring
    linarith
  have hstep1 : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
          ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω)
        then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.Icc 1 (2 * d), Cslib.BitString.bernoulliAverage p (fun ω ↦
        if bad j ω then (1 : ℝ) else 0) :=
    (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
      by_cases h : (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
          ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω)
      · rw [ite_eq_left h, ite_eq_left (himp ω h)]
      · rw [ite_eq_right h]; split_ifs <;> norm_num).trans
      (bernoulliAverage_exists_le_sum hp0.le hp1.le _ bad)
  have hstep2 : ∑ j ∈ Finset.Icc 1 (2 * d), Cslib.BitString.bernoulliAverage p (fun ω ↦
        if bad j ω then (1 : ℝ) else 0) <
      ∑ _j ∈ Finset.Icc 1 (2 * d), (ε / (d : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hIcc_ne fun j hj ↦
      intersection_terms_depth_bound hn hd hDV hC (Finset.mem_Icc.mp hj).1 hDV_log hp0 hp12
        hnp_ge1 hk hε hε1 hδ_pos hδ_eps h8 hMm_ge1 hMm hsep_cancel h8_sqrt hδ_bound
        hdecay_core hdecay_frob
  have hstep3 : ∑ _j ∈ Finset.Icc 1 (2 * d), (ε / (d : ℝ)) = 2 * ε := by
    rw [Finset.sum_const, hIcc_card, nsmul_eq_mul]
    push_cast; field_simp [hd_pos.ne']
  linarith

end Papers.arxiv_2111_09250
