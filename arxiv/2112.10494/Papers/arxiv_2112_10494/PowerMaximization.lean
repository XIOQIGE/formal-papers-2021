module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Bahonar, Mohammad Javad
   Omidi, "Centralized QoS-Aware Resource Allocation for D2D Communications with Multiple D2D
   Pairs in One Resource Block", arXiv:2112.10494 (v1), https://arxiv.org/abs/2112.10494, DOI:
   https://doi.org/10.1109/ICEE.2018.8472554. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10494.SystemModel
public import Papers.arxiv_2112_10494.MultiPairAllocation
public import Papers.arxiv_2112_10494.ComplexityAnalysis

/-!
# Hyperplane-Slope Power Maximization on a Shared Resource Block (`arXiv:2112.10494v1`)

This module formalizes Section IV-D (`\label{SubSec4}`, lines 401–417) and the fallback single-CUE
power assignment of Algorithm 1 (`\label{Alg_MulD2D}`, lines 353–361) of Mohammad Hossein Bahonar
and Mohammad Javad Omidi, *Centralized QoS-Aware Resource Allocation for D2D Communications with
Multiple D2D Pairs in One Resource Block* (`arXiv:2112.10494v1`).

## Main declarations

* `rbSumRate`: base-2 sum-rate of CUE `i` and an admitted D2D set `S` on CUE `i`'s resource block,
  bridged to `totalSumRate` via `totalSumRate_eq_sum_rbSumRate`.
* `rbCueSinr_empty`, `rbSumRate_empty`, `isRbAdmissible_empty_iff`, `rbSumRate_empty_le_pCMax`,
  and `rbSumRate_empty_lt_pCMax`: optimality of `pC = net.pCMax, pD = 0` when no D2D pair is
  admitted on CUE `i`'s resource block.
* `rbCueSinr_eq_gammaCMin_add` and `rbD2dSinr_eq_gammaDMin_add`: exact SINR excess identities in
  terms of the active-QoS linear residual `(rbQoSMatrix net i S *ᵥ x) u - rbQoSRhs net i S u`.
* `hyperplaneAscentPoint`: trajectory `rbMinPower net i S + t • d` along the hyperplane-slope
  direction `d = hyperplaneSlopeDir net i S (Finset.univ.erase s) s` preserving all other `K`
  active QoS equalities (`hyperplaneAscentPoint_other_sinr_eq`), strictly increasing user `s`'s SINR
  (`hyperplaneAscentPoint_cue_sinr_strictMono`, `hyperplaneAscentPoint_d2d_sinr_strictMono`), and
  strictly increasing the single-RB sum-rate (`rbSumRate_strictMono_along_hyperplane`).
* `rbBoxCap`, `rbMaxBoxStep`, `rbMaxBoxStep_nonneg`, `rbMaxBoxStep_pos`,
  `add_smul_le_rbBoxCap_of_le_rbMaxBoxStep`, `exists_saturating_coord_at_rbMaxBoxStep`,
  `hyperplaneAscentPoint_at_rbMaxBoxStep_feasible_and_saturates`, and
  `rbSumRate_lt_at_rbMaxBoxStep`: maximum box-feasible ascent step size, power-cap saturation,
  and strict sum-rate gain.
* `powerMaximization_witness`: concrete multi-CUE, multi-D2D-per-RB witness (`n = 2, m = 3`,
  `S = {0, 1}`) demonstrating strictly positive ascent step size, power-cap saturation, and
  strict sum-rate increase over `rbMinPower`.

## Source correspondence

All references are to compiled lines of `bare_conf.tex`
(`arXiv:2112.10494v1`), stopping before `\end{document}` and ignoring `%`-commented blocks:
* Section III-B (lines 214–224) and Section IV-D (`\label{SubSec4}`, lines 401–417): `rbSumRate`
  and `totalSumRate_eq_sum_rbSumRate`.
* Algorithm 1 (`\label{Alg_MulD2D}`, lines 359–361): `rbCueSinr_empty`, `rbSumRate_empty`,
  `isRbAdmissible_empty_iff`, `rbSumRate_empty_le_pCMax`, and `rbSumRate_empty_lt_pCMax`.
* Section IV-D (`\label{SubSec4}`, lines 403–416) and Algorithm 1 (lines 353–356):
  `hyperplaneAscentPoint`, `hyperplaneAscentPoint_other_sinr_eq`,
  `rbSumRate_strictMono_along_hyperplane`, `rbMaxBoxStep`,
  `hyperplaneAscentPoint_at_rbMaxBoxStep_feasible_and_saturates`, and
  `rbSumRate_lt_at_rbMaxBoxStep`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2112_10494

@[expose] public section

open Finset
open scoped Matrix

variable {n m : ℕ}

/-! ### 1. Single-RB Sum-Rate and Empty-RB Fallback Optimality -/

section SingleRbRate

variable (net : D2DCellularNetwork n m) (i : Fin n) (S : Finset (Fin m))

/-- Base-2 sum-rate achieved on CUE `i`'s resource block when shared with D2D pairs `S`. -/
noncomputable def rbSumRate (pC : ℝ) (pD : Fin m → ℝ) : ℝ :=
  Real.logb 2 (1 + rbCueSinr net i S pC pD) +
    ∑ j ∈ S, Real.logb 2 (1 + rbD2dSinr net i S pC pD j)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.rbSumRate`. -/
theorem rbSumRate_def :
    rbSumRate net i S = fun pC pD ↦
      Real.logb 2 (1 + rbCueSinr net i S pC pD) +
        ∑ j ∈ S, Real.logb 2 (1 + rbD2dSinr net i S pC pD j) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.rbSumRate`. -/
@[simp, grind =]
theorem rbSumRate_apply (pC : ℝ) (pD : Fin m → ℝ) :
    rbSumRate net i S pC pD =
      Real.logb 2 (1 + rbCueSinr net i S pC pD) +
        ∑ j ∈ S, Real.logb 2 (1 + rbD2dSinr net i S pC pD j) :=
  rfl

end SingleRbRate

/-- Under a valid reuse matrix where denied D2D pairs transmit with zero power, `totalSumRate`
equals the sum of `rbSumRate net i (rbD2dSet ρ i) (p.pC i) p.pD` over all resource blocks `i`. -/
theorem totalSumRate_eq_sum_rbSumRate (net : D2DCellularNetwork n m) (p : PowerAllocation n m)
    {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    (hclean : ∀ j, reuseCount ρ j = 0 → p.pD j = 0) :
    totalSumRate net p ρ = ∑ i, rbSumRate net i (rbD2dSet ρ i) (p.pC i) p.pD := by
  rw [totalSumRate_eq_sum_rb net p hρ hclean]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rbSumRate_apply, rbD2dSet_apply, rbCueSinr_eq_cueSinr net p hρ i]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : ρ i j = 1
  · rw [ite_eq_left hij, hij, Nat.cast_one, one_mul, rbD2dSinr_eq_d2dSinr net p hρ hij]
  · rcases hρ.1 i j with h0 | h1
    · simp [h0]
    · exact absurd h1 hij

/-- When no D2D pair reuses CUE `i`'s resource block (`S = ∅`), `rbCueSinr` simplifies to
`(pC * net.gCB i) / totalNoise net`. -/
theorem rbCueSinr_empty (net : D2DCellularNetwork n m) (i : Fin n) (pC : ℝ) (pD : Fin m → ℝ) :
    rbCueSinr net i ∅ pC pD = (pC * net.gCB i) / totalNoise net := by
  rw [rbCueSinr_apply, Finset.sum_empty, zero_add]

/-- When `S = ∅`, `rbSumRate` reduces to CUE `i`'s individual rate. -/
theorem rbSumRate_empty (net : D2DCellularNetwork n m) (i : Fin n) (pC : ℝ) (pD : Fin m → ℝ) :
    rbSumRate net i ∅ pC pD = Real.logb 2 (1 + rbCueSinr net i ∅ pC pD) := by
  rw [rbSumRate_apply, Finset.sum_empty, add_zero]

/-- On an empty D2D set `S = ∅`, `IsRbAdmissible net i ∅` holds iff CUE `i`'s maximum power budget
achieves at least `net.gammaCMin i`. -/
theorem isRbAdmissible_empty_iff (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n) :
    IsRbAdmissible net i ∅ ↔ net.gammaCMin i ≤ rbCueSinr net i ∅ net.pCMax (fun _ ↦ 0) := by
  rw [← exists_feasible_rbPower_iff net i ∅, rbCueSinr_empty]
  constructor
  · rintro ⟨pC, _, hpC0, hpCMax, _, hc, _⟩
    rw [rbCueSinr_empty] at hc
    exact hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpCMax (IsWellPosed.gCB_pos i).le) (totalNoise_nonneg net))
  · intro hc
    exact ⟨net.pCMax, fun _ ↦ 0, (IsWellPosed.pCMax_pos (net := net)).le, le_rfl,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h), by rwa [rbCueSinr_empty],
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Optimality of the Algorithm 1 line 360 fallback (`pC = net.pCMax, pD = 0`) when no D2D pair is
admitted on CUE `i`'s resource block: no box-feasible `pC ≤ net.pCMax` achieves higher rate. -/
theorem rbSumRate_empty_le_pCMax (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n)
    {pC : ℝ} (hpC0 : 0 ≤ pC) (hpCMax : pC ≤ net.pCMax) (pD : Fin m → ℝ) :
    rbSumRate net i ∅ pC pD ≤ rbSumRate net i ∅ net.pCMax (fun _ ↦ 0) := by
  rw [rbSumRate_empty, rbSumRate_empty, rbCueSinr_empty, rbCueSinr_empty]
  have hsinr_nonneg : 0 ≤ (pC * net.gCB i) / totalNoise net :=
    div_nonneg (mul_nonneg hpC0 (IsWellPosed.gCB_pos i).le) (totalNoise_nonneg net)
  have hsinr_le : (pC * net.gCB i) / totalNoise net ≤ (net.pCMax * net.gCB i) / totalNoise net :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpCMax (IsWellPosed.gCB_pos i).le) (totalNoise_nonneg net)
  exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (add_pos_of_pos_of_nonneg zero_lt_one hsinr_nonneg)
    (add_pos_of_pos_of_nonneg zero_lt_one (hsinr_nonneg.trans hsinr_le))).mpr
    (add_le_add_right hsinr_le 1)

/-- Strict rate improvement of `pC = net.pCMax` over any strictly smaller `0 ≤ pC < net.pCMax` on
an empty D2D set `S = ∅`. -/
theorem rbSumRate_empty_lt_pCMax (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n)
    {pC : ℝ} (hpC0 : 0 ≤ pC) (hpCLt : pC < net.pCMax) (pD : Fin m → ℝ) :
    rbSumRate net i ∅ pC pD < rbSumRate net i ∅ net.pCMax (fun _ ↦ 0) := by
  rw [rbSumRate_empty, rbSumRate_empty, rbCueSinr_empty, rbCueSinr_empty]
  have hsinr_nonneg : 0 ≤ (pC * net.gCB i) / totalNoise net :=
    div_nonneg (mul_nonneg hpC0 (IsWellPosed.gCB_pos i).le) (totalNoise_nonneg net)
  have hsinr_lt : (pC * net.gCB i) / totalNoise net < (net.pCMax * net.gCB i) / totalNoise net :=
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right hpCLt (IsWellPosed.gCB_pos i)) (totalNoise_pos net)
  exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (add_pos_of_pos_of_nonneg zero_lt_one hsinr_nonneg)
    (add_lt_add_right hsinr_lt 1)

/-! ### 2. Exact SINR Residual Identities and Hyperplane-Slope Ascent -/

section ResidualIdentities

variable (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n) (S : Finset (Fin m))

/-- Expresses `rbCueSinr` as `net.gammaCMin i` plus the normalized active-QoS linear residual at
`Sum.inl ()`. -/
theorem rbCueSinr_eq_gammaCMin_add {x : (Unit ⊕ S) → ℝ} (hx : ∀ u, 0 ≤ x u) :
    rbCueSinr net i S (x (Sum.inl ())) (rbD2dPower S x) =
      net.gammaCMin i +
        ((rbQoSMatrix net i S *ᵥ x) (Sum.inl ()) - rbQoSRhs net i S (Sum.inl ())) /
          ((∑ k ∈ S, rbD2dPower S x k * net.hDB k) + totalNoise net) := by
  have hpD : ∀ k ∈ S, 0 ≤ rbD2dPower S x k := fun k _ ↦ rbD2dPower_nonneg hx k
  have hden_ne : (∑ k ∈ S, rbD2dPower S x k * net.hDB k) + totalNoise net ≠ 0 :=
    (rbCueSinr_denom_pos net S hpD).ne'
  rw [rbCueSinr_apply, rbQoSRhs_apply_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton]
  simp only [PUnit.default_eq_unit, rbQoSMatrix_apply, Sum.elim_inl, Sum.elim_inr]
  have hsum : (∑ k : S, -net.gammaCMin i * net.hDB k.1 * x (Sum.inr k)) =
      -net.gammaCMin i * ∑ k ∈ S, rbD2dPower S x k * net.hDB k := by
    rw [← Finset.sum_coe_sort S (fun k ↦ rbD2dPower S x k * net.hDB k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [rbD2dPower_of_mem x k.2]; ring
  rw [hsum, add_div' _ _ _ hden_ne]
  congr 1
  ring

/-- Expresses `rbD2dSinr` at `j : S` as `net.gammaDMin j.1` plus the normalized active-QoS linear
residual at `Sum.inr j`. -/
theorem rbD2dSinr_eq_gammaDMin_add {x : (Unit ⊕ S) → ℝ} (hx : ∀ u, 0 ≤ x u) (j : S) :
    rbD2dSinr net i S (x (Sum.inl ())) (rbD2dPower S x) j.1 =
      net.gammaDMin j.1 +
        ((rbQoSMatrix net i S *ᵥ x) (Sum.inr j) - rbQoSRhs net i S (Sum.inr j)) /
          (x (Sum.inl ()) * net.hCD i j.1 +
            (∑ k ∈ S.erase j.1, rbD2dPower S x k * net.hDD k j.1) + totalNoise net) := by
  have hpD : ∀ k ∈ S, 0 ≤ rbD2dPower S x k := fun k _ ↦ rbD2dPower_nonneg hx k
  have hden_ne :
      x (Sum.inl ()) * net.hCD i j.1 +
        (∑ k ∈ S.erase j.1, rbD2dPower S x k * net.hDD k j.1) + totalNoise net ≠ 0 :=
    (rbD2dSinr_denom_pos net i S (hx (Sum.inl ())) hpD j.1).ne'
  rw [rbD2dSinr_apply, rbQoSRhs_apply_inr, rbD2dPower_of_mem x j.2, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [PUnit.default_eq_unit, rbQoSMatrix_apply, Sum.elim_inr, Sum.elim_inl, ↓reduceIte]
  have h1 : (∑ k ∈ Finset.univ.erase j,
      (if j = k then net.gD j.1 else -net.gammaDMin j.1 * net.hDD k.1 j.1) * x (Sum.inr k)) =
      -net.gammaDMin j.1 * ∑ k ∈ S.erase j.1, rbD2dPower S x k * net.hDD k j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (mem_erase.mp hk).1, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, mem_of_mem_erase hk⟩, mem_erase.mpr
        ⟨fun h ↦ (mem_erase.mp hk).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      fun k hk ↦ ?_
    rw [ite_eq_right (mem_erase.mp hk).1.symm, rbD2dPower_of_mem x k.2]
    ring
  rw [h1, add_div' _ _ _ hden_ne]
  congr 1
  ring

end ResidualIdentities

section HyperplaneAscent

variable (net : D2DCellularNetwork n m) (i : Fin n) (S : Finset (Fin m)) (s : Unit ⊕ S)

/-- Power vector obtained by advancing from `rbMinPower net i S` by step `t` along the
hyperplane-slope direction preserving all `K` active QoS equalities in `Finset.univ.erase s`. -/
noncomputable def hyperplaneAscentPoint (t : ℝ) : (Unit ⊕ S) → ℝ :=
  rbMinPower net i S + t • hyperplaneSlopeDir net i S (Finset.univ.erase s) s

/-- Definitional unfolding of `Papers.arxiv_2112_10494.hyperplaneAscentPoint`. -/
theorem hyperplaneAscentPoint_def (t : ℝ) :
    hyperplaneAscentPoint net i S s t =
      rbMinPower net i S + t • hyperplaneSlopeDir net i S (Finset.univ.erase s) s :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.hyperplaneAscentPoint`. -/
@[simp, grind =]
theorem hyperplaneAscentPoint_apply (t : ℝ) (u : Unit ⊕ S) :
    hyperplaneAscentPoint net i S s t u =
      rbMinPower net i S u + t * hyperplaneSlopeDir net i S (Finset.univ.erase s) s u :=
  rfl

/-- Witness that `hyperplaneSlopeDir net i S (Finset.univ.erase s) s` has a strictly positive
coordinate (namely at `s`, where it equals `1`). -/
theorem exists_hyperplaneSlopeDir_pos :
    ∃ u : Unit ⊕ S, 0 < hyperplaneSlopeDir net i S (Finset.univ.erase s) s u :=
  ⟨s, by
    rw [hyperplaneSlopeDir_self net i S (Finset.notMem_erase s Finset.univ)]
    exact zero_lt_one⟩

end HyperplaneAscent

private lemma ratio_strictMono_of_pos_of_nonneg {B C D t₁ t₂ : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hD : 0 ≤ D) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    (t₁ * B) / (C + t₁ * D) < (t₂ * B) / (C + t₂ * D) := by
  have hden₁ : 0 < C + t₁ * D := by nlinarith
  have hden₂ : 0 < C + t₂ * D := by nlinarith
  have hdiff : 0 < (t₂ - t₁) * B * C := mul_pos (mul_pos (sub_pos.mpr ht) hB) hC
  rw [div_lt_div_iff₀ hden₁ hden₂]
  have heq : t₂ * B * (C + t₁ * D) - t₁ * B * (C + t₂ * D) = (t₂ - t₁) * B * C := by
    ring
  linarith

section WellPosedAscent

variable (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n) (S : Finset (Fin m))
  (s : Unit ⊕ S)

/-- Every coordinate of `hyperplaneAscentPoint net i S s t` is strictly positive for `0 ≤ t`
whenever `rbQoSMatrix net i S` is a nonsingular M-matrix. -/
theorem hyperplaneAscentPoint_pos (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    {t : ℝ} (ht : 0 ≤ t) (u : Unit ⊕ S) :
    0 < hyperplaneAscentPoint net i S s t u := by
  rw [hyperplaneAscentPoint_apply]
  have hp0 : 0 < rbMinPower net i S u := rbMinPower_pos_of_isNonsingularMMatrix net i S hM u
  have hd0 : 0 ≤ hyperplaneSlopeDir net i S (Finset.univ.erase s) s u :=
    hyperplaneSlopeDir_nonneg net i S hM (Finset.notMem_erase s Finset.univ) u
  exact add_pos_of_pos_of_nonneg hp0 (mul_nonneg ht hd0)

/-- Along `hyperplaneAscentPoint net i S s t` for `0 ≤ t`, every user `v ≠ s` preserves its exact
minimum SINR threshold. -/
theorem hyperplaneAscentPoint_other_sinr_eq (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    {t : ℝ} (ht : 0 ≤ t) :
    (s ≠ Sum.inl () →
      rbCueSinr net i S (hyperplaneAscentPoint net i S s t (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S s t)) = net.gammaCMin i) ∧
    ∀ j : S, s ≠ Sum.inr j →
      rbD2dSinr net i S (hyperplaneAscentPoint net i S s t (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S s t)) j.1 = net.gammaDMin j.1 := by
  have hx : ∀ u, 0 ≤ hyperplaneAscentPoint net i S s t u :=
    fun u ↦ (hyperplaneAscentPoint_pos net i S s hM ht u).le
  have hmul : ∀ v ∈ Finset.univ.erase s,
      (rbQoSMatrix net i S *ᵥ hyperplaneAscentPoint net i S s t) v = rbQoSRhs net i S v := by
    intro v hv
    rw [hyperplaneAscentPoint_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, congrFun (rbMinPower_mulVec_eq net i S hM) v,
      rbQoSMatrix_mulVec_hyperplaneSlopeDir_eq_zero net i S hM
        (Finset.notMem_erase s Finset.univ) hv,
      mul_zero, add_zero]
  refine ⟨fun hne ↦ ?_, fun j hne ↦ ?_⟩
  · have hmem : Sum.inl () ∈ Finset.univ.erase s :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [rbCueSinr_eq_gammaCMin_add net i S hx, hmul (Sum.inl ()) hmem, sub_self, zero_div,
      add_zero]
  · have hmem : Sum.inr j ∈ Finset.univ.erase s :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [rbD2dSinr_eq_gammaDMin_add net i S hx j, hmul (Sum.inr j) hmem, sub_self, zero_div,
      add_zero]

/-- When `s = Sum.inl ()`, CUE `i`'s SINR along `hyperplaneAscentPoint net i S (Sum.inl ()) t`
is strictly increasing in `t ≥ 0`. -/
theorem hyperplaneAscentPoint_cue_sinr_strictMono
    (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    rbCueSinr net i S (hyperplaneAscentPoint net i S (Sum.inl ()) t₁ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) t₁)) <
      rbCueSinr net i S (hyperplaneAscentPoint net i S (Sum.inl ()) t₂ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) t₂)) := by
  let s₀ : Unit ⊕ S := Sum.inl ()
  let d := hyperplaneSlopeDir net i S (Finset.univ.erase s₀) s₀
  have hx₁ : ∀ u, 0 ≤ hyperplaneAscentPoint net i S s₀ t₁ u :=
    fun u ↦ (hyperplaneAscentPoint_pos net i S s₀ hM ht₁ u).le
  have hx₂ : ∀ u, 0 ≤ hyperplaneAscentPoint net i S s₀ t₂ u :=
    fun u ↦ (hyperplaneAscentPoint_pos net i S s₀ hM (ht₁.trans ht.le) u).le
  have hd_nonneg : ∀ k ∈ S, 0 ≤ rbD2dPower S d k := fun k hk ↦ by
    rw [rbD2dPower_of_mem d hk]
    exact hyperplaneSlopeDir_nonneg net i S hM
      (Finset.notMem_erase s₀ Finset.univ) (Sum.inr ⟨k, hk⟩)
  have hp₀_nonneg : ∀ k ∈ S, 0 ≤ rbD2dPower S (rbMinPower net i S) k := fun k hk ↦ by
    rw [rbD2dPower_of_mem _ hk]
    exact (rbMinPower_pos_of_isNonsingularMMatrix net i S hM (Sum.inr ⟨k, hk⟩)).le
  have hres : ∀ t : ℝ,
      (rbQoSMatrix net i S *ᵥ hyperplaneAscentPoint net i S s₀ t) s₀ - rbQoSRhs net i S s₀ =
        t * (rbQoSMatrix net i S *ᵥ d) s₀ := fun t ↦ by
    rw [hyperplaneAscentPoint_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, congrFun (rbMinPower_mulVec_eq net i S hM) s₀]
    ring
  have hden_eq : ∀ t : ℝ,
      (∑ k ∈ S, rbD2dPower S (hyperplaneAscentPoint net i S s₀ t) k * net.hDB k) +
          totalNoise net =
        ((∑ k ∈ S, rbD2dPower S (rbMinPower net i S) k * net.hDB k) + totalNoise net) +
          t * (∑ k ∈ S, rbD2dPower S d k * net.hDB k) := fun t ↦ by
    have hsum :
        (∑ k ∈ S, rbD2dPower S (hyperplaneAscentPoint net i S s₀ t) k * net.hDB k) =
          (∑ k ∈ S, rbD2dPower S (rbMinPower net i S) k * net.hDB k) +
            t * (∑ k ∈ S, rbD2dPower S d k * net.hDB k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [rbD2dPower_of_mem _ hk, rbD2dPower_of_mem _ hk, rbD2dPower_of_mem _ hk,
        hyperplaneAscentPoint_apply]
      ring
    rw [hsum]
    ring
  rw [rbCueSinr_eq_gammaCMin_add net i S hx₁, rbCueSinr_eq_gammaCMin_add net i S hx₂,
    hres t₁, hres t₂, hden_eq t₁, hden_eq t₂, add_lt_add_iff_left]
  exact ratio_strictMono_of_pos_of_nonneg
    (rbQoSMatrix_mulVec_hyperplaneSlopeDir_pos net i S hM (Finset.notMem_erase s₀ Finset.univ))
    (rbCueSinr_denom_pos net S hp₀_nonneg)
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hd_nonneg k hk) (IsWellPosed.hDB_nonneg k))
    ht₁ ht

/-- When `s = Sum.inr j`, D2D pair `j.1`'s SINR along `hyperplaneAscentPoint net i S (Sum.inr j) t`
is strictly increasing in `t ≥ 0`. -/
theorem hyperplaneAscentPoint_d2d_sinr_strictMono
    (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix) (j : S) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht : t₁ < t₂) :
    rbD2dSinr net i S (hyperplaneAscentPoint net i S (Sum.inr j) t₁ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j) t₁)) j.1 <
      rbD2dSinr net i S (hyperplaneAscentPoint net i S (Sum.inr j) t₂ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j) t₂)) j.1 := by
  let s₀ : Unit ⊕ S := Sum.inr j
  let d := hyperplaneSlopeDir net i S (Finset.univ.erase s₀) s₀
  have hx₁ : ∀ u, 0 ≤ hyperplaneAscentPoint net i S s₀ t₁ u :=
    fun u ↦ (hyperplaneAscentPoint_pos net i S s₀ hM ht₁ u).le
  have hx₂ : ∀ u, 0 ≤ hyperplaneAscentPoint net i S s₀ t₂ u :=
    fun u ↦ (hyperplaneAscentPoint_pos net i S s₀ hM (ht₁.trans ht.le) u).le
  have hd_nonneg : ∀ u, 0 ≤ d u :=
    hyperplaneSlopeDir_nonneg net i S hM (Finset.notMem_erase s₀ Finset.univ)
  have hp₀_nonneg : ∀ u, 0 ≤ rbMinPower net i S u :=
    fun u ↦ (rbMinPower_pos_of_isNonsingularMMatrix net i S hM u).le
  have hres : ∀ t : ℝ,
      (rbQoSMatrix net i S *ᵥ hyperplaneAscentPoint net i S s₀ t) s₀ - rbQoSRhs net i S s₀ =
        t * (rbQoSMatrix net i S *ᵥ d) s₀ := fun t ↦ by
    rw [hyperplaneAscentPoint_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, congrFun (rbMinPower_mulVec_eq net i S hM) s₀]
    ring
  have hden_eq : ∀ t : ℝ,
      hyperplaneAscentPoint net i S s₀ t (Sum.inl ()) * net.hCD i j.1 +
          (∑ k ∈ S.erase j.1,
            rbD2dPower S (hyperplaneAscentPoint net i S s₀ t) k * net.hDD k j.1) +
          totalNoise net =
        (rbMinPower net i S (Sum.inl ()) * net.hCD i j.1 +
          (∑ k ∈ S.erase j.1, rbD2dPower S (rbMinPower net i S) k * net.hDD k j.1) +
          totalNoise net) +
        t * (d (Sum.inl ()) * net.hCD i j.1 +
          ∑ k ∈ S.erase j.1, rbD2dPower S d k * net.hDD k j.1) := fun t ↦ by
    have hsum :
        (∑ k ∈ S.erase j.1,
          rbD2dPower S (hyperplaneAscentPoint net i S s₀ t) k * net.hDD k j.1) =
        (∑ k ∈ S.erase j.1, rbD2dPower S (rbMinPower net i S) k * net.hDD k j.1) +
          t * (∑ k ∈ S.erase j.1, rbD2dPower S d k * net.hDD k j.1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      rw [rbD2dPower_of_mem _ hkS, rbD2dPower_of_mem _ hkS, rbD2dPower_of_mem _ hkS,
        hyperplaneAscentPoint_apply]
      ring
    rw [hsum, hyperplaneAscentPoint_apply]
    ring
  have hD_nonneg :
      0 ≤ d (Sum.inl ()) * net.hCD i j.1 +
        ∑ k ∈ S.erase j.1, rbD2dPower S d k * net.hDD k j.1 :=
    add_nonneg (mul_nonneg (hd_nonneg (Sum.inl ())) (IsWellPosed.hCD_nonneg i j.1))
      (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (rbD2dPower_nonneg hd_nonneg k) (IsWellPosed.hDD_nonneg k j.1))
  rw [rbD2dSinr_eq_gammaDMin_add net i S hx₁ j, rbD2dSinr_eq_gammaDMin_add net i S hx₂ j,
    hres t₁, hres t₂, hden_eq t₁, hden_eq t₂, add_lt_add_iff_left]
  exact ratio_strictMono_of_pos_of_nonneg
    (rbQoSMatrix_mulVec_hyperplaneSlopeDir_pos net i S hM (Finset.notMem_erase s₀ Finset.univ))
    (rbD2dSinr_denom_pos net i S (hp₀_nonneg (Sum.inl ()))
      (fun k _ ↦ rbD2dPower_nonneg hp₀_nonneg k) j.1)
    hD_nonneg ht₁ ht

/-- **Section IV-D strict sum-rate monotonicity along the hyperplane-slope ascent ray**:
for any selected user `s : Unit ⊕ S`, advancing along `hyperplaneAscentPoint net i S s t` for
`0 ≤ t₁ < t₂` strictly increases `rbSumRate`. -/
theorem rbSumRate_strictMono_along_hyperplane
    (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    rbSumRate net i S (hyperplaneAscentPoint net i S s t₁ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S s t₁)) <
      rbSumRate net i S (hyperplaneAscentPoint net i S s t₂ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S s t₂)) := by
  have hx₁ : ∀ u, 0 ≤ hyperplaneAscentPoint net i S s t₁ u :=
    fun u ↦ (hyperplaneAscentPoint_pos net i S s hM ht₁ u).le
  have hx₂ : ∀ u, 0 ≤ hyperplaneAscentPoint net i S s t₂ u :=
    fun u ↦ (hyperplaneAscentPoint_pos net i S s hM (ht₁.trans ht.le) u).le
  obtain ⟨hcue_eq₁, hd2d_eq₁⟩ := hyperplaneAscentPoint_other_sinr_eq net i S s hM ht₁
  obtain ⟨hcue_eq₂, hd2d_eq₂⟩ :=
    hyperplaneAscentPoint_other_sinr_eq net i S s hM (ht₁.trans ht.le)
  rw [rbSumRate_apply, rbSumRate_apply]
  rcases s with ⟨⟩ | j₀
  · have hcue_lt := hyperplaneAscentPoint_cue_sinr_strictMono net i S hM ht₁ ht
    have hcue_nonneg : 0 ≤ rbCueSinr net i S
        (hyperplaneAscentPoint net i S (Sum.inl ()) t₁ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) t₁)) :=
      rbCueSinr_nonneg net i S (hx₁ (Sum.inl ())) (fun k _ ↦ rbD2dPower_nonneg hx₁ k)
    have hlog_lt :
        Real.logb 2 (1 + rbCueSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inl ()) t₁ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) t₁))) <
          Real.logb 2 (1 + rbCueSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inl ()) t₂ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) t₂))) :=
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)
    have hsum_eq :
        (∑ j ∈ S, Real.logb 2 (1 + rbD2dSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inl ()) t₁ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) t₁)) j)) =
          ∑ j ∈ S, Real.logb 2 (1 + rbD2dSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inl ()) t₂ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) t₂)) j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hd2d_eq₁ ⟨j, hj⟩ (by simp), hd2d_eq₂ ⟨j, hj⟩ (by simp)]
    linarith
  · have hcue_eq :
        Real.logb 2 (1 + rbCueSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inr j₀) t₁ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j₀) t₁))) =
          Real.logb 2 (1 + rbCueSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inr j₀) t₂ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j₀) t₂))) := by
      rw [hcue_eq₁ (by simp), hcue_eq₂ (by simp)]
    have hd2d_lt := hyperplaneAscentPoint_d2d_sinr_strictMono net i S hM j₀ ht₁ ht
    have hd2d_nonneg : 0 ≤ rbD2dSinr net i S
        (hyperplaneAscentPoint net i S (Sum.inr j₀) t₁ (Sum.inl ()))
        (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j₀) t₁)) j₀.1 :=
      rbD2dSinr_nonneg net i S (hx₁ (Sum.inl ())) (fun k _ ↦ rbD2dPower_nonneg hx₁ k)
        (rbD2dPower_nonneg hx₁ j₀.1)
    have hsum_lt :
        (∑ j ∈ S, Real.logb 2 (1 + rbD2dSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inr j₀) t₁ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j₀) t₁)) j)) <
          ∑ j ∈ S, Real.logb 2 (1 + rbD2dSinr net i S
            (hyperplaneAscentPoint net i S (Sum.inr j₀) t₂ (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j₀) t₂)) j) := by
      refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨j₀.1, j₀.2, ?_⟩
      · by_cases hjj₀ : j = j₀.1
        · have hd2d_lt' := hjj₀ ▸ hd2d_lt
          have hd2d_nonneg' := hjj₀ ▸ hd2d_nonneg
          exact (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
            (by linarith) (by linarith)).le
        · have hne : Sum.inr j₀ ≠ (Sum.inr ⟨j, hj⟩ : Unit ⊕ S) := fun h ↦
            hjj₀ (congrArg Subtype.val (Sum.inr.inj h)).symm
          rw [hd2d_eq₁ ⟨j, hj⟩ hne, hd2d_eq₂ ⟨j, hj⟩ hne]
      · exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)
    linarith

end WellPosedAscent

/-! ### 3. Transmit Power Box Caps and Maximum Feasible Ascent Step -/

section BoxCaps

variable (net : D2DCellularNetwork n m) (S : Finset (Fin m))

/-- Upper transmit power budget for coordinate `u : Unit ⊕ S` (`net.pCMax` for the CUE and
`net.pDMax` for each D2D pair). -/
def rbBoxCap (u : Unit ⊕ S) : ℝ :=
  Sum.elim (fun _ ↦ net.pCMax) (fun _ ↦ net.pDMax) u

/-- Definitional unfolding of `Papers.arxiv_2112_10494.rbBoxCap`. -/
theorem rbBoxCap_def :
    rbBoxCap net S = Sum.elim (fun _ ↦ net.pCMax) (fun _ ↦ net.pDMax) :=
  rfl

/-- Evaluation of `rbBoxCap` on the CUE coordinate `Sum.inl ()`. -/
@[simp, grind =]
theorem rbBoxCap_apply_inl : rbBoxCap net S (Sum.inl ()) = net.pCMax :=
  rfl

/-- Evaluation of `rbBoxCap` on a D2D coordinate `Sum.inr j`. -/
@[simp, grind =]
theorem rbBoxCap_apply_inr (j : S) : rbBoxCap net S (Sum.inr j) = net.pDMax :=
  rfl

/-- Maximum box-feasible step size along a nonnegative ascent direction `d` starting from `p`,
given by the minimum ratio `(rbBoxCap net S u - p u) / d u` over all coordinates with `0 < d u`. -/
noncomputable def rbMaxBoxStep (p d : (Unit ⊕ S) → ℝ) (hs : ∃ u, 0 < d u) : ℝ :=
  ((Finset.univ.filter fun u : Unit ⊕ S ↦ 0 < d u).image
    fun u ↦ (rbBoxCap net S u - p u) / d u).min'
    (Finset.image_nonempty.mpr <| by
      rcases hs with ⟨u, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.rbMaxBoxStep`. -/
theorem rbMaxBoxStep_def (p d : (Unit ⊕ S) → ℝ) (hs : ∃ u, 0 < d u) :
    rbMaxBoxStep net S p d hs =
      ((Finset.univ.filter fun u : Unit ⊕ S ↦ 0 < d u).image
        fun u ↦ (rbBoxCap net S u - p u) / d u).min'
        (Finset.image_nonempty.mpr <| by
          rcases hs with ⟨u, hu⟩
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩) :=
  rfl

/-- `rbMaxBoxStep` is nonnegative whenever `p` lies within the transmit power box caps. -/
theorem rbMaxBoxStep_nonneg {p d : (Unit ⊕ S) → ℝ} (hs : ∃ u, 0 < d u)
    (hcap : ∀ u, p u ≤ rbBoxCap net S u) :
    0 ≤ rbMaxBoxStep net S p d hs := by
  rw [rbMaxBoxStep_def, Finset.le_min'_iff]
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
  have hdu : 0 < d u := (Finset.mem_filter.mp hu).2
  exact div_nonneg (sub_nonneg.mpr (hcap u)) hdu.le

/-- `rbMaxBoxStep` is strictly positive whenever `p` lies strictly below the transmit power box
caps. -/
theorem rbMaxBoxStep_pos {p d : (Unit ⊕ S) → ℝ} (hs : ∃ u, 0 < d u)
    (hcap : ∀ u, p u < rbBoxCap net S u) :
    0 < rbMaxBoxStep net S p d hs := by
  rw [rbMaxBoxStep_def, Finset.lt_min'_iff]
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
  have hdu : 0 < d u := (Finset.mem_filter.mp hu).2
  exact div_pos (sub_pos.mpr (hcap u)) hdu

/-- Every step `t ≤ rbMaxBoxStep net S p d hs` along a nonnegative direction `d` keeps `p + t • d`
within the transmit power box caps. -/
theorem add_smul_le_rbBoxCap_of_le_rbMaxBoxStep {p d : (Unit ⊕ S) → ℝ} (hs : ∃ u, 0 < d u)
    (hcap : ∀ u, p u ≤ rbBoxCap net S u) (hd : ∀ u, 0 ≤ d u) {t : ℝ}
    (ht : t ≤ rbMaxBoxStep net S p d hs) (u : Unit ⊕ S) :
    p u + t * d u ≤ rbBoxCap net S u := by
  by_cases hdu : 0 < d u
  · have hmem : (rbBoxCap net S u - p u) / d u ∈
        (Finset.univ.filter fun v : Unit ⊕ S ↦ 0 < d v).image
          fun v ↦ (rbBoxCap net S v - p v) / d v :=
      Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdu⟩, rfl⟩
    have hle : t ≤ (rbBoxCap net S u - p u) / d u := ht.trans (Finset.min'_le _ _ hmem)
    rw [le_div_iff₀ hdu] at hle
    linarith
  · have hd0 : d u = 0 := le_antisymm (not_lt.mp hdu) (hd u)
    rw [hd0, mul_zero, add_zero]
    exact hcap u

/-- At `t = rbMaxBoxStep net S p d hs`, at least one coordinate with `0 < d u` saturates its power
cap `p u + t * d u = rbBoxCap net S u`. -/
theorem exists_saturating_coord_at_rbMaxBoxStep {p d : (Unit ⊕ S) → ℝ} (hs : ∃ u, 0 < d u) :
    ∃ u : Unit ⊕ S, 0 < d u ∧ p u + rbMaxBoxStep net S p d hs * d u = rbBoxCap net S u := by
  have hmem := Finset.min'_mem
    ((Finset.univ.filter fun u : Unit ⊕ S ↦ 0 < d u).image
      fun u ↦ (rbBoxCap net S u - p u) / d u)
    (Finset.image_nonempty.mpr <| by
      rcases hs with ⟨u, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)
  rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
  have hdu : 0 < d u := (Finset.mem_filter.mp hu).2
  refine ⟨u, hdu, ?_⟩
  rw [← rbMaxBoxStep_def net S p d hs] at heq
  have hmul : rbMaxBoxStep net S p d hs * d u = rbBoxCap net S u - p u := by
    rw [← heq]
    exact div_mul_cancel₀ _ hdu.ne'
  exact add_eq_of_eq_sub' hmul

end BoxCaps

section AdmissibleAscent

variable (net : D2DCellularNetwork n m) [IsWellPosed net] (i : Fin n) (S : Finset (Fin m))
  (s : Unit ⊕ S)

/-- For an admissible D2D set `S` on CUE `i`'s resource block, advancing from `rbMinPower net i S`
by `tMax = rbMaxBoxStep` along `hyperplaneSlopeDir net i S (Finset.univ.erase s) s` yields a
strictly positive, box-bounded, QoS-feasible power vector that saturates at least one user's
transmit power cap. -/
theorem hyperplaneAscentPoint_at_rbMaxBoxStep_feasible_and_saturates
    (hadm : IsRbAdmissible net i S) :
    let d := hyperplaneSlopeDir net i S (Finset.univ.erase s) s
    let tMax := rbMaxBoxStep net S (rbMinPower net i S) d (exists_hyperplaneSlopeDir_pos net i S s)
    let p' := hyperplaneAscentPoint net i S s tMax
    0 ≤ tMax ∧
    (∀ u, 0 < p' u ∧ p' u ≤ rbBoxCap net S u) ∧
    net.gammaCMin i ≤ rbCueSinr net i S (p' (Sum.inl ())) (rbD2dPower S p') ∧
    (∀ j : S, net.gammaDMin j.1 ≤ rbD2dSinr net i S (p' (Sum.inl ())) (rbD2dPower S p') j.1) ∧
    ∃ u : Unit ⊕ S, 0 < d u ∧ p' u = rbBoxCap net S u := by
  dsimp only
  set d := hyperplaneSlopeDir net i S (Finset.univ.erase s) s
  set tMax := rbMaxBoxStep net S (rbMinPower net i S) d (exists_hyperplaneSlopeDir_pos net i S s)
  set p' := hyperplaneAscentPoint net i S s tMax
  have hcap : ∀ u, rbMinPower net i S u ≤ rbBoxCap net S u := by
    rintro (⟨⟩ | j)
    · exact hadm.2.1
    · exact hadm.2.2 j
  have htMax_nonneg : 0 ≤ tMax :=
    rbMaxBoxStep_nonneg net S (exists_hyperplaneSlopeDir_pos net i S s) hcap
  have hd_nonneg : ∀ u, 0 ≤ d u :=
    hyperplaneSlopeDir_nonneg net i S hadm.1 (Finset.notMem_erase s Finset.univ)
  have hpos : ∀ u, 0 < p' u := hyperplaneAscentPoint_pos net i S s hadm.1 htMax_nonneg
  have hle_cap : ∀ u, p' u ≤ rbBoxCap net S u := fun u ↦ by
    dsimp only [p']
    rw [hyperplaneAscentPoint_apply]
    exact add_smul_le_rbBoxCap_of_le_rbMaxBoxStep net S
      (exists_hyperplaneSlopeDir_pos net i S s) hcap hd_nonneg le_rfl u
  obtain ⟨hcue_other, hd2d_other⟩ :=
    hyperplaneAscentPoint_other_sinr_eq net i S s hadm.1 htMax_nonneg
  obtain ⟨hcue_min, hd2d_min⟩ := rbMinPower_sinr_eq net i S hadm.1
  have hcue_qos : net.gammaCMin i ≤ rbCueSinr net i S (p' (Sum.inl ())) (rbD2dPower S p') := by
    rcases eq_or_ne s (Sum.inl ()) with rfl | hne
    · by_cases ht0 : tMax = 0
      · have hp0 : p' = rbMinPower net i S := by
          simp only [p', hyperplaneAscentPoint_def, ht0, zero_smul, add_zero]
        rw [hp0]
        exact hcue_min.ge
      · have hlt := hyperplaneAscentPoint_cue_sinr_strictMono net i S hadm.1 le_rfl
          (lt_of_le_of_ne htMax_nonneg (Ne.symm ht0))
        have h0 : rbCueSinr net i S (hyperplaneAscentPoint net i S (Sum.inl ()) 0 (Sum.inl ()))
            (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inl ()) 0)) = net.gammaCMin i := by
          simp only [hyperplaneAscentPoint_def, zero_smul, add_zero, hcue_min]
        linarith
    · exact (hcue_other hne).ge
  have hd2d_qos :
      ∀ j : S, net.gammaDMin j.1 ≤ rbD2dSinr net i S (p' (Sum.inl ())) (rbD2dPower S p') j.1 := by
    intro j
    rcases eq_or_ne s (Sum.inr j) with rfl | hne
    · by_cases ht0 : tMax = 0
      · have hp0 : p' = rbMinPower net i S := by
          simp only [p', hyperplaneAscentPoint_def, ht0, zero_smul, add_zero]
        rw [hp0]
        exact (hd2d_min j.1 j.2).ge
      · have hlt := hyperplaneAscentPoint_d2d_sinr_strictMono net i S hadm.1 j le_rfl
          (lt_of_le_of_ne htMax_nonneg (Ne.symm ht0))
        have h0 :
            rbD2dSinr net i S (hyperplaneAscentPoint net i S (Sum.inr j) 0 (Sum.inl ()))
              (rbD2dPower S (hyperplaneAscentPoint net i S (Sum.inr j) 0)) j.1 =
              net.gammaDMin j.1 := by
          simp only [hyperplaneAscentPoint_def, zero_smul, add_zero, hd2d_min j.1 j.2]
        linarith
    · exact (hd2d_other j hne).ge
  obtain ⟨u, hdu, hsat⟩ :=
    exists_saturating_coord_at_rbMaxBoxStep net S (exists_hyperplaneSlopeDir_pos net i S s)
  exact ⟨htMax_nonneg, fun u ↦ ⟨hpos u, hle_cap u⟩, hcue_qos, hd2d_qos, u, hdu, hsat⟩

/-- Whenever `rbMinPower net i S` lies strictly below the transmit power box caps, advancing to
`tMax = rbMaxBoxStep` strictly increases `rbSumRate` over `rbMinPower net i S`. -/
theorem rbSumRate_lt_at_rbMaxBoxStep (hM : (rbQoSMatrix net i S).IsNonsingularMMatrix)
    (hstrict : ∀ u, rbMinPower net i S u < rbBoxCap net S u) :
    let d := hyperplaneSlopeDir net i S (Finset.univ.erase s) s
    let tMax := rbMaxBoxStep net S (rbMinPower net i S) d (exists_hyperplaneSlopeDir_pos net i S s)
    let p' := hyperplaneAscentPoint net i S s tMax
    rbSumRate net i S (rbMinPower net i S (Sum.inl ())) (rbD2dPower S (rbMinPower net i S)) <
      rbSumRate net i S (p' (Sum.inl ())) (rbD2dPower S p') := by
  dsimp only
  set d := hyperplaneSlopeDir net i S (Finset.univ.erase s) s
  set tMax := rbMaxBoxStep net S (rbMinPower net i S) d (exists_hyperplaneSlopeDir_pos net i S s)
  have htMax_pos : 0 < tMax :=
    rbMaxBoxStep_pos net S (exists_hyperplaneSlopeDir_pos net i S s) hstrict
  have h0 :
      rbSumRate net i S (rbMinPower net i S (Sum.inl ())) (rbD2dPower S (rbMinPower net i S)) =
        rbSumRate net i S (hyperplaneAscentPoint net i S s 0 (Sum.inl ()))
          (rbD2dPower S (hyperplaneAscentPoint net i S s 0)) := by
    simp only [hyperplaneAscentPoint_def, zero_smul, add_zero]
  rw [h0]
  exact rbSumRate_strictMono_along_hyperplane net i S s hM le_rfl htMax_pos

end AdmissibleAscent

/-! ### 4. Intended-Domain Non-Vacuity Witness (`n = 2, m = 3, S = {0, 1}`) -/

private noncomputable def ascentWitnessNet : D2DCellularNetwork 2 3 where
  bsPos := !₂[0, 0]
  cuePos := ![!₂[100, 0], !₂[0, 150]]
  d2dTxPos := ![!₂[200, 0], !₂[0, 200], !₂[-200, 0]]
  d2dRxPos := ![!₂[210, 0], !₂[0, 210], !₂[-210, 0]]
  gCB := fun _ ↦ 1
  gD := fun _ ↦ 2
  hDB := fun _ ↦ 1 / 4
  hCD := fun _ _ ↦ 1 / 4
  hDD := fun _ _ ↦ 1 / 4
  awgnNoise := 1
  procNoise := 1
  pCMax := 4
  pDMax := 2
  gammaCMin := fun _ ↦ 1
  gammaDMin := fun _ ↦ 1
  bandwidth := 10

private instance : IsWellPosed ascentWitnessNet where
  awgnNoise_pos := by norm_num [ascentWitnessNet]
  procNoise_nonneg := by norm_num [ascentWitnessNet]
  gCB_pos := fun _ ↦ by norm_num [ascentWitnessNet]
  gD_pos := fun _ ↦ by norm_num [ascentWitnessNet]
  hDB_nonneg := fun _ ↦ by norm_num [ascentWitnessNet]
  hCD_nonneg := fun _ _ ↦ by norm_num [ascentWitnessNet]
  hDD_nonneg := fun _ _ ↦ by norm_num [ascentWitnessNet]
  pCMax_pos := by norm_num [ascentWitnessNet]
  pDMax_pos := by norm_num [ascentWitnessNet]
  gammaCMin_pos := fun _ ↦ by norm_num [ascentWitnessNet]
  gammaDMin_pos := fun _ ↦ by norm_num [ascentWitnessNet]
  bandwidth_pos := by norm_num [ascentWitnessNet]

/-- Concrete intended-domain witness (`n = 2, m = 3`, `S = {0, 1}`) showing that `rbMinPower`
lies strictly inside the transmit power budgets, so hyperplane-slope ascent along `Sum.inl ()`
advances by a strictly positive step `tMax > 0`, preserves QoS feasibility, saturates a power cap,
and strictly increases `rbSumRate`. -/
theorem powerMaximization_witness :
    ∃ (net : D2DCellularNetwork 2 3),
      IsWellPosed net ∧
      IsRbAdmissible net 0 {0, 1} ∧
      let S : Finset (Fin 3) := {0, 1}
      let s : Unit ⊕ S := Sum.inl ()
      let d := hyperplaneSlopeDir net 0 S (Finset.univ.erase s) s
      let tMax := rbMaxBoxStep net S (rbMinPower net 0 S) d
        (exists_hyperplaneSlopeDir_pos net 0 S s)
      let p' := hyperplaneAscentPoint net 0 S s tMax
      0 < tMax ∧
      (∀ u, 0 < p' u ∧ p' u ≤ rbBoxCap net S u) ∧
      (∃ u, 0 < d u ∧ p' u = rbBoxCap net S u) ∧
      rbSumRate net 0 S (rbMinPower net 0 S (Sum.inl ())) (rbD2dPower S (rbMinPower net 0 S)) <
        rbSumRate net 0 S (p' (Sum.inl ())) (rbD2dPower S p') := by
  let S : Finset (Fin 3) := {0, 1}
  let s : Unit ⊕ S := Sum.inl ()
  let x₀ : (Unit ⊕ S) → ℝ := Sum.elim (fun _ ↦ 36 / 13) (fun _ ↦ 20 / 13)
  have hfeas :
      0 ≤ (36 / 13 : ℝ) ∧ (36 / 13 : ℝ) ≤ ascentWitnessNet.pCMax ∧
      (∀ j ∈ S, 0 ≤ (20 / 13 : ℝ) ∧ (20 / 13 : ℝ) ≤ ascentWitnessNet.pDMax) ∧
      ascentWitnessNet.gammaCMin 0 ≤ rbCueSinr ascentWitnessNet 0 S (36 / 13) (fun _ ↦ 20 / 13) ∧
      ∀ j ∈ S, ascentWitnessNet.gammaDMin j ≤
        rbD2dSinr ascentWitnessNet 0 S (36 / 13) (fun _ ↦ 20 / 13) j := by
    refine ⟨by norm_num, by norm_num [ascentWitnessNet],
      fun _ _ ↦ by simp only [ascentWitnessNet]; norm_num, ?_, fun j hj ↦ ?_⟩
    · rw [rbCueSinr_apply, totalNoise_apply,
        show ∑ k ∈ S, (20 / 13 : ℝ) * ascentWitnessNet.hDB k = 10 / 13 by
          simp only [S, ascentWitnessNet, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
          norm_num]
      simp only [ascentWitnessNet]; norm_num
    · rw [rbD2dSinr_apply, totalNoise_apply]
      rcases mem_insert.mp hj with rfl | hj1
      · rw [show S.erase 0 = {1} by decide, Finset.sum_singleton]
        simp only [ascentWitnessNet]; norm_num
      · rw [mem_singleton.mp hj1, show S.erase 1 = {0} by decide, Finset.sum_singleton]
        simp only [ascentWitnessNet]; norm_num
  have hadm : IsRbAdmissible ascentWitnessNet 0 S :=
    (exists_feasible_rbPower_iff ascentWitnessNet 0 S).mp
      ⟨36 / 13, fun _ ↦ 20 / 13, hfeas⟩
  have hmul : rbQoSMatrix ascentWitnessNet 0 S *ᵥ x₀ = rbQoSRhs ascentWitnessNet 0 S := by
    rw [rbQoSMatrix_mulVec_eq_iff_sinr ascentWitnessNet 0 S
      (by rintro (⟨⟩ | _); exacts [by simp only [x₀, Sum.elim_inl]; norm_num,
        by simp only [x₀, Sum.elim_inr]; norm_num])]
    have hpD : ∀ k ∈ S, rbD2dPower S x₀ k = 20 / 13 := fun k hk ↦ by
      rw [rbD2dPower_of_mem x₀ hk]; rfl
    refine ⟨?_, fun j ↦ ?_⟩
    · dsimp only [x₀, Sum.elim_inl]
      have h1 := hfeas.2.2.2.1
      have h2 : rbCueSinr ascentWitnessNet 0 S (36 / 13) (rbD2dPower S x₀) ≤
          ascentWitnessNet.gammaCMin 0 := by
        rw [rbCueSinr_apply, totalNoise_apply,
          show ∑ k ∈ S, rbD2dPower S x₀ k * ascentWitnessNet.hDB k = 10 / 13 by
            rw [Finset.sum_congr rfl fun k hk ↦ by rw [hpD k hk]]
            simp only [S, ascentWitnessNet, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
            norm_num]
        simp only [ascentWitnessNet]; norm_num
      exact le_antisymm h2 h1
    · dsimp only [x₀, Sum.elim_inl]
      have hsinr :
          rbD2dSinr ascentWitnessNet 0 S (36 / 13) (rbD2dPower S x₀) j.1 =
            ascentWitnessNet.gammaDMin j.1 := by
        rw [rbD2dSinr_apply, totalNoise_apply, hpD j.1 j.2]
        rcases mem_insert.mp j.2 with hj0 | hj1
        · rw [hj0, show S.erase 0 = {1} by decide, Finset.sum_singleton,
            hpD 1 (by simp [S])]
          simp only [ascentWitnessNet]; norm_num
        · rw [mem_singleton.mp hj1, show S.erase 1 = {0} by decide, Finset.sum_singleton,
            hpD 0 (by simp [S])]
          simp only [ascentWitnessNet]; norm_num
      exact hsinr
  have hdetU := (Matrix.isUnit_iff_isUnit_det _).mp hadm.1.isUnit
  have hmin_eq : rbMinPower ascentWitnessNet 0 S = x₀ := by
    rw [rbMinPower_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetU,
      Matrix.one_mulVec]
  have hstrict : ∀ u, rbMinPower ascentWitnessNet 0 S u < rbBoxCap ascentWitnessNet S u := by
    rw [hmin_eq]
    rintro (⟨⟩ | j) <;> simp [x₀, rbBoxCap, ascentWitnessNet] <;> norm_num
  set d := hyperplaneSlopeDir ascentWitnessNet 0 S (Finset.univ.erase s) s
  set tMax := rbMaxBoxStep ascentWitnessNet S (rbMinPower ascentWitnessNet 0 S) d
    (exists_hyperplaneSlopeDir_pos ascentWitnessNet 0 S s)
  obtain ⟨_, hbox, _, _, u, hdu, hsat⟩ :=
    hyperplaneAscentPoint_at_rbMaxBoxStep_feasible_and_saturates ascentWitnessNet 0 S s hadm
  refine ⟨ascentWitnessNet, inferInstance, hadm,
    rbMaxBoxStep_pos ascentWitnessNet S (exists_hyperplaneSlopeDir_pos ascentWitnessNet 0 S s)
      hstrict,
    hbox, ⟨u, hdu, hsat⟩,
    rbSumRate_lt_at_rbMaxBoxStep ascentWitnessNet 0 S s hadm.1 hstrict⟩

end

end Papers.arxiv_2112_10494
