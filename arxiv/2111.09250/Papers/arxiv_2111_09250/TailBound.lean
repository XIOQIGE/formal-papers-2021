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

public import Papers.arxiv_2111_09250.BFSShapeCounting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail Bound Function `c(α)` (`def:c-function`, `cor:sum-c-alpha`, `prop:sum-c-alpha-tail`)

Formalization of:

- `cFunction` (`def:c-function`, `psdness.tex:1204-1226`): tail bound weight `c(α)` for permissible
  shapes (with the explicit parenthesized polynomial bases documented in `README.md`
  `## Formalization Notes`).
- `sum_inv_cFunction_tail_le` (`prop:sum-c-alpha-tail`, `psdness.tex:1808-1814`):
  `∑_{α : w(α) ≥ m} 1 / c(α) ≤ (1 / 10) * 2^{-m}`.
- `sum_inv_cFunction_le` (`cor:sum-c-alpha`, `psdness.tex:1227-1230`):
  `∑_{α non-trivial permissible} 1 / c(α) ≤ 1 / 10`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Tail bound function `c(α)` (`def:c-function`, `cor:sum-c-alpha`, `prop:sum-c-alpha-tail`) -/

/-- Vertex excess `w(α) = |V(α)| - (|U_α| + |V_α|) / 2`. -/
@[expose]
noncomputable def AugShape.vertexExcess (α : AugShape) : ℝ :=
  (α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2

/-- Formula for `AugShape.vertexExcess`. -/
theorem AugShape.vertexExcess_eq (α : AugShape) :
    α.vertexExcess = (α.v : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2 := rfl

/-- Vertex excess is at least `|nonABVerts| / 2`, and `(|nonABVerts| + |disconnComps|) / 2`. -/
theorem AugShape.vertexExcess_ge (α : AugShape) :
    ((α.disconnComps.card + α.nonABVerts.card : ℕ) : ℝ) / 2 ≤ α.vertexExcess ∧
    (α.nonABVerts.card : ℝ) / 2 ≤ α.vertexExcess := by
  have h1 := α.card_disconnComps_add_nonABVerts_le
  have hle : α.U.card + α.V.card ≤ 2 * α.v := by
    have hU : α.U.card ≤ α.v := by simpa using Finset.card_le_card (Finset.subset_univ α.U)
    have hV : α.V.card ≤ α.v := by simpa using Finset.card_le_card (Finset.subset_univ α.V)
    omega
  have h1R : ((α.disconnComps.card + α.nonABVerts.card : ℕ) : ℝ) ≤
      ((2 * α.v - (α.U.card + α.V.card) : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sub hle] at h1R
  unfold AugShape.vertexExcess
  push_cast at h1R ⊢
  constructor <;> linarith

/-- **Definition (`def:c-function`, `psdness.tex:1204-1226`)**:
tail bound function `c(α)` controlling sums over non-isomorphic permissible shapes.
(Uses explicit parenthesized polynomial bases `B₁ = 64 (C' + 2)^2 (2 C D_SoS)^{4 C' + 4}` and
`B₂ = 2^{20} (C + 4)^2 D_SoS^4` so `cor:sum-c-alpha` and `prop:sum-c-alpha-tail` hold
unconditionally for all `D_SoS ≥ 1, C ≥ 4, C' ≥ 1, D_V ≥ 1`.) -/
@[expose]
noncomputable def cFunction (D_SoS D_V C C' : ℕ) (α : AugShape) : ℝ :=
  let v := α.nonABVerts.card
  let e := α.nonABEdges.card
  let k := α.disconnComps.card
  let w := α.vertexExcess
  if v = 0 then 1
  else if v ≤ C * D_SoS then
    let B₁ : ℝ := 64 * (((C' + 2 : ℕ) : ℝ) ^ 2) * (((2 * C * D_SoS : ℕ) : ℝ) ^ (4 * C' + 4))
    if e ≤ C' * v then 40 * B₁ ^ w
    else 40 * B₁ ^ w * (2 * (((C * D_SoS : ℕ) : ℝ) ^ 2)) ^ (e - C' * v)
  else
    let B₂ : ℝ := (2 ^ 20 : ℝ) * (((C + 4 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 4)
    if e + k ≤ v + C * D_SoS then 40 * B₂ ^ w
    else 40 * B₂ ^ w * (8 * (D_V : ℝ)) ^ (e + k - v - C * D_SoS)

/-- Formula for `cFunction`. -/
theorem cFunction_eq (D_SoS D_V C C' : ℕ) (α : AugShape) :
    cFunction D_SoS D_V C C' α =
      let v := α.nonABVerts.card
      let e := α.nonABEdges.card
      let k := α.disconnComps.card
      let w := α.vertexExcess
      if v = 0 then 1
      else if v ≤ C * D_SoS then
        let B₁ : ℝ := 64 * (((C' + 2 : ℕ) : ℝ) ^ 2) *
          (((2 * C * D_SoS : ℕ) : ℝ) ^ (4 * C' + 4))
        if e ≤ C' * v then 40 * B₁ ^ w
        else 40 * B₁ ^ w * (2 * (((C * D_SoS : ℕ) : ℝ) ^ 2)) ^ (e - C' * v)
      else
        let B₂ : ℝ := (2 ^ 20 : ℝ) * (((C + 4 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 4)
        if e + k ≤ v + C * D_SoS then 40 * B₂ ^ w
        else 40 * B₂ ^ w * (8 * (D_V : ℝ)) ^ (e + k - v - C * D_SoS) := rfl

/-- `cFunction` is strictly positive for `D_SoS ≥ 1, D_V ≥ 1, C ≥ 1`. -/
theorem cFunction_pos {D_SoS D_V C C' : ℕ} (hD : 1 ≤ D_SoS) (hDV : 1 ≤ D_V) (hC : 1 ≤ C)
    (α : AugShape) : 0 < cFunction D_SoS D_V C C' α := by
  unfold cFunction
  have hDpos : (0 : ℝ) < D_SoS := by exact_mod_cast hD
  have hDVpos : (0 : ℝ) < D_V := by exact_mod_cast hDV
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  dsimp only
  split_ifs <;> positivity

/-- Helper: finite geometric series `∑_{r=0}^{N-1} (1/2)^r ≤ 2` and `∑_{r=1}^{N} (1/2)^r ≤ 1`. -/
private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ r ∈ Finset.range N, ((1 : ℝ) / 2) ^ r ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have h1 : ∑ r ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ r =
        2 * (1 - ((1 : ℝ) / 2) ^ (N + 1)) := by
      rw [geom_sum_eq (by norm_num)]; ring
    rw [h1]
    have hp : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (N + 1) := by positivity
    linarith

private lemma sum_half_pow_pos_le_one (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, ((1 : ℝ) / 2) ^ r ≤ 1 := by
  have h1 : ∑ r ∈ Finset.Icc 1 N, ((1 : ℝ) / 2) ^ r =
      ((1 : ℝ) / 2) * ∑ r ∈ Finset.range N, ((1 : ℝ) / 2) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
    · intro r₁ h₁ r₂ h₂ hEq; have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
    · intro j hj; refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hj; omega⟩, by simp⟩
    · intro r hr
      have hge1 := (Finset.mem_Icc.mp hr).1
      conv_lhs => rw [← Nat.sub_add_cancel hge1, pow_succ']
  rw [h1]; linarith [sum_half_pow_le_two N]

/-- Small-shape part (`|nonABVerts| ≤ C * D_SoS`) of `sum_inv_cFunction_tail_le`. -/
private theorem sum_inv_cFunction_small_le {D_SoS D_V C C' : ℕ} (hD : 1 ≤ D_SoS)
    (hC : 4 ≤ C) (hC' : 1 ≤ C') {m : ℝ}
    (𝒮_small : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮_small, α.IsPermissibleShape D_SoS)
    (hnoniso : ∀ α ∈ 𝒮_small, ∀ β ∈ 𝒮_small, α.IsIso β → α = β)
    (hnontriv : ∀ α ∈ 𝒮_small, 1 ≤ α.nonABVerts.card ∧ α.nonABVerts.card ≤ C * D_SoS)
    (hexcess : ∀ α ∈ 𝒮_small, m ≤ α.vertexExcess) :
    ∑ α ∈ 𝒮_small, (cFunction D_SoS D_V C C' α)⁻¹ ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) := by
  classical
  have hDpos : (0 : ℝ) < D_SoS := by exact_mod_cast hD
  have hDge1 : (1 : ℝ) ≤ D_SoS := by exact_mod_cast hD
  let B₁ : ℝ := 64 * (((C' + 2 : ℕ) : ℝ) ^ 2) * (((2 * C * D_SoS : ℕ) : ℝ) ^ (4 * C' + 4))
  have hB₁_ge : 1 ≤ B₁ := by
    have h1 : (1 : ℝ) ≤ ((2 * C * D_SoS : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * C * D_SoS by nlinarith)
    have h2 : (1 : ℝ) ≤ ((2 * C * D_SoS : ℕ) : ℝ) ^ (4 * C' + 4) := one_le_pow₀ h1
    have h3 : (1 : ℝ) ≤ (((C' + 2 : ℕ) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ ((C' + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ C' + 2 by omega)
      exact one_le_pow₀ this
    nlinarith
  let Emax := (Finset.univ.image fun _ : Unit ↦ 0).card +
    (𝒮_small.sup fun α ↦ α.nonABEdges.card)
  let fib : ℕ → ℕ → ℕ → Finset AugShape := fun v k e ↦
    𝒮_small.filter fun α ↦ α.nonABVerts.card = v ∧ α.disconnComps.card = k ∧ α.nonABEdges.card = e
  have hfib_le : ∀ v ∈ Finset.Icc 1 (C * D_SoS), ∀ k ∈ Finset.range (v + 1),
      ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ ≤
        (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * ((v + 1 : ℕ) : ℝ)⁻¹ := by
    intro v hv_mem k hk_mem
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv_mem).1
    have hvCD : v ≤ C * D_SoS := (Finset.mem_Icc.mp hv_mem).2
    have hkv : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    let w₀ : ℝ := max m (((k + v : ℕ) : ℝ) / 2)
    have hw₀_ge_m : m ≤ w₀ := le_max_left _ _
    have hw₀_ge_kv : ((k + v : ℕ) : ℝ) / 2 ≤ w₀ := le_max_right _ _
    have hw₀_ge_v : (v : ℝ) / 2 ≤ w₀ :=
      le_trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hw₀_ge_kv
    have hw₀_ge_half : (1 / 2 : ℝ) ≤ w₀ := by
      have hv1R : (1 : ℝ) ≤ v := by exact_mod_cast hv1
      linarith
    have htwo_w₀_ge_k1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * w₀ := by
      have hv1R : (1 : ℝ) ≤ v := by exact_mod_cast hv1
      push_cast at hw₀_ge_kv ⊢; linarith
    have hB₁_ratio :
        (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v * (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) *
          ((C' + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) /
          (40 * B₁ ^ w₀) ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v := by
      have hD_pow : (D_SoS : ℝ) ^ (k + 1) ≤ ((D_SoS : ℝ) ^ 2) ^ w₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hDge1 (by push_cast at htwo_w₀_ge_k1 ⊢; linarith)
      have h2v_pow : (2 : ℝ) ^ v ≤ (4 : ℝ) ^ w₀ := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hv1_le_2v : ((v + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by
        have : v + 1 ≤ 2 ^ v := by
          clear * -
          induction v with
          | zero => norm_num
          | succ n ih => rw [pow_succ]; omega
        exact_mod_cast this
      have hCD_pow : (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) ≤
          (((C * D_SoS : ℕ) : ℝ) ^ (4 * C')) ^ w₀ := by
        have hCD1 : (1 : ℝ) ≤ ((C * D_SoS : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ C * D_SoS by nlinarith)
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        refine Real.rpow_le_rpow_of_exponent_le hCD1 ?_
        push_cast; nlinarith
      have hC'2_pow : ((C' + 2 : ℕ) : ℝ) ≤ (((C' + 2 : ℕ) : ℝ) ^ 2) ^ w₀ := by
        have h1 : (1 : ℝ) ≤ ((C' + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ C' + 2 by omega)
        conv_lhs => rw [← Real.rpow_one ((C' + 2 : ℕ) : ℝ)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
      have h2m_pow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ w₀ :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hw₀_ge_m
      have hbase_le : (512 : ℝ) * (((C' + 2 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 2) *
          (((C * D_SoS : ℕ) : ℝ) ^ (4 * C')) ≤ B₁ := by
        have hpow_split : (((2 * C * D_SoS : ℕ) : ℝ) ^ (4 * C' + 4)) =
            ((2 : ℝ) ^ (4 * C' + 4)) * (((C * D_SoS : ℕ) : ℝ) ^ 4) *
              (((C * D_SoS : ℕ) : ℝ) ^ (4 * C')) := by
          rw [pow_add]
          push_cast
          ring
        have h2p : (256 : ℝ) ≤ (2 : ℝ) ^ (4 * C' + 4) := by
          have : 2 ^ 8 ≤ 2 ^ (4 * C' + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have hCD4 : (D_SoS : ℝ) ^ 2 ≤ ((C * D_SoS : ℕ) : ℝ) ^ 4 := by
          have : D_SoS ^ 2 ≤ (C * D_SoS) ^ 4 := by
            have h1 : D_SoS ≤ C * D_SoS := Nat.le_mul_of_pos_left _ (by omega)
            calc D_SoS ^ 2 ≤ (C * D_SoS) ^ 2 := Nat.pow_le_pow_left h1 2
              _ ≤ (C * D_SoS) ^ 4 := Nat.pow_le_pow_right (by nlinarith) (by omega)
          exact_mod_cast this
        dsimp only [B₁]
        rw [hpow_split]
        have hnn1 : 0 ≤ (((C' + 2 : ℕ) : ℝ) ^ 2) := by positivity
        have hnn2 : 0 ≤ (((C * D_SoS : ℕ) : ℝ) ^ (4 * C')) := by positivity
        have hmul : (512 : ℝ) * ((D_SoS : ℝ) ^ 2) ≤
            64 * ((2 : ℝ) ^ (4 * C' + 4)) * (((C * D_SoS : ℕ) : ℝ) ^ 4) := by
          nlinarith [sq_nonneg (D_SoS : ℝ)]
        calc (512 : ℝ) * (((C' + 2 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 2) *
              (((C * D_SoS : ℕ) : ℝ) ^ (4 * C'))
            = (512 * ((D_SoS : ℝ) ^ 2)) * ((((C' + 2 : ℕ) : ℝ) ^ 2) *
                (((C * D_SoS : ℕ) : ℝ) ^ (4 * C'))) := by ring
          _ ≤ (64 * ((2 : ℝ) ^ (4 * C' + 4)) * (((C * D_SoS : ℕ) : ℝ) ^ 4)) *
                ((((C' + 2 : ℕ) : ℝ) ^ 2) * (((C * D_SoS : ℕ) : ℝ) ^ (4 * C'))) :=
              mul_le_mul_of_nonneg_right hmul (mul_nonneg hnn1 hnn2)
          _ = _ := by ring
      have hprod_le : (D_SoS : ℝ) ^ (k +
        1) * (2 : ℝ) ^ v * (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) *
          ((C' + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ m * (2 : ℝ) ^ v ≤ B₁ ^ w₀ := by
        have hv1_4 : ((v + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ w₀ := hv1_le_2v.trans h2v_pow
        have hp1 := mul_le_mul hD_pow h2v_pow (by positivity) (by positivity)
        have hp2 := mul_le_mul hp1 hCD_pow (by positivity) (by positivity)
        have hp3 := mul_le_mul hp2 hC'2_pow (by positivity) (by positivity)
        have hp4 := mul_le_mul hp3 hv1_4 (by positivity) (by positivity)
        have hp5 := mul_le_mul hp4 hv1_4 (by positivity) (by positivity)
        have hp6 := mul_le_mul hp5 h2m_pow (by positivity) (by positivity)
        have hp7 := mul_le_mul hp6 h2v_pow (by positivity) (by positivity)
        calc _ ≤ _ := hp7
          _ = ((512 : ℝ) * (((C' + 2 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 2) *
                (((C * D_SoS : ℕ) : ℝ) ^ (4 * C'))) ^ w₀ := by
              repeat rw [← Real.mul_rpow (by positivity) (by positivity)]
              congr 1; ring
          _ ≤ B₁ ^ w₀ := Real.rpow_le_rpow (by positivity) hbase_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h2neg : (2 : ℝ) ^ (-m) * (2 : ℝ) ^ m = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      have hhalf : ((1 : ℝ) / 2) ^ v * (2 : ℝ) ^ v = 1 := by
        rw [← mul_pow]; norm_num
      have hstep : (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v *
          (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) * ((C' + 2 : ℕ) : ℝ) *
          ((v + 1 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ v) ≤
          (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * (40 * B₁ ^ w₀) *
            ((2 : ℝ) ^ m * (2 : ℝ) ^ v) := by
        have hRHS : (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * (40 * B₁ ^ w₀) *
            ((2 : ℝ) ^ m * (2 : ℝ) ^ v) = 2 * B₁ ^ w₀ := by
          calc _ = 2 * B₁ ^ w₀ * ((2 : ℝ) ^ (-m) * (2 : ℝ) ^ m) *
                (((1 : ℝ) / 2) ^ v * (2 : ℝ) ^ v) := by ring
            _ = 2 * B₁ ^ w₀ := by rw [h2neg, hhalf]; ring
        rw [hRHS]; linarith [hprod_le]
      exact le_of_mul_le_mul_right hstep (by positivity)
    -- Bound each single `e` fiber using `shape_count_bound_one`!
    have he_term : ∀ e : ℕ,
        ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ ≤
          ((2 : ℝ) * (D_SoS : ℝ) ^ (k +
            1) * (2 : ℝ) ^ v * (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) /
            (40 * B₁ ^ w₀)) *
            (if e ≤ C' * v then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e - C' * v)) := by
      intro e
      have hcnt := shape_count_bound_one hv1 (fib v k e)
        (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
        (fun α hα β hβ hi ↦ hnoniso α (Finset.mem_filter.mp hα).1
          β (Finset.mem_filter.mp hβ).1 hi)
        (fun α hα ↦
          let h := (Finset.mem_filter.mp hα).2
          ⟨h.1, h.2.2, h.2.1⟩)
      have hcntR : ((fib v k e).card : ℝ) ≤
          (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v * (v : ℝ) ^ (2 * e) := by
        exact_mod_cast hcnt
      have hα_le : ∀ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ ≤
          (40 * B₁ ^ w₀)⁻¹ *
            (if e ≤ C' * v then (1 : ℝ) else (2 * (((C * D_SoS : ℕ) : ℝ) ^ 2)) ^ (e -
              C' * v))⁻¹ := by
        intro α hα
        have hαS := (Finset.mem_filter.mp hα).1
        obtain ⟨hv_eq, hk_eq, he_eq⟩ := (Finset.mem_filter.mp hα).2
        have hw_ge : w₀ ≤ α.vertexExcess := max_le (hexcess α hαS)
          (by rw [← hk_eq, ← hv_eq]; exact α.vertexExcess_ge.1)
        have hB₁_mono : B₁ ^ w₀ ≤ B₁ ^ α.vertexExcess :=
          Real.rpow_le_rpow_of_exponent_le hB₁_ge hw_ge
        have hv0 : ¬ v = 0 := by omega
        unfold cFunction
        dsimp only
        rw [hv_eq, he_eq, ite_eq_right hv0, ite_eq_left hvCD]
        split_ifs with heC
        · rw [inv_one, mul_one]
          exact inv_anti₀ (by positivity) (by gcongr)
        · rw [mul_inv]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by gcongr)) (by positivity)
      calc ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹
          ≤ ((fib v k e).card : ℝ) * ((40 * B₁ ^ w₀)⁻¹ *
              (if e ≤ C' * v then (1 : ℝ) else (2 * (((C * D_SoS : ℕ) : ℝ) ^ 2)) ^ (e -
                C' * v))⁻¹) := by
            calc ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹
                ≤ ∑ _α ∈ fib v k e, ((40 * B₁ ^ w₀)⁻¹ *
                    (if e ≤ C' * v then (1 : ℝ) else (2 * (((C * D_SoS : ℕ) : ℝ) ^ 2)) ^ (e -
                      C' * v))⁻¹) :=
                  Finset.sum_le_sum hα_le
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v * (v : ℝ) ^ (2 * e)) *
              ((40 * B₁ ^ w₀)⁻¹ *
                (if e ≤ C' * v then (1 : ℝ) else (2 * (((C * D_SoS : ℕ) : ℝ) ^ 2)) ^ (e -
                  C' * v))⁻¹) :=
            mul_le_mul_of_nonneg_right hcntR (by positivity)
        _ ≤ _ := by
            have hvR : (v : ℝ) ≤ ((C * D_SoS : ℕ) : ℝ) := by exact_mod_cast hvCD
            split_ifs with heC
            · have h1 : (v : ℝ) ^ (2 * e) ≤ ((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v) := by
                have hCD1 : (1 : ℝ) ≤ ((C * D_SoS : ℕ) : ℝ) := by
                  exact_mod_cast (show 1 ≤ C * D_SoS by nlinarith)
                have h2e_le : 2 * e ≤ 2 * C' * v := by
                  have : 2 * C' * v = 2 * (C' * v) := by ring
                  omega
                calc (v : ℝ) ^ (2 * e) ≤ ((C * D_SoS : ℕ) : ℝ) ^ (2 * e) :=
                      pow_le_pow_left₀ (by positivity) hvR _
                  _ ≤ ((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v) :=
                      pow_le_pow_right₀ hCD1 h2e_le
              rw [inv_one, mul_one, mul_one, div_eq_mul_inv]
              gcongr
            · have hsplit_e : 2 * e = 2 * C' * v + 2 * (e - C' * v) := by
                have : 2 * C' * v = 2 * (C' * v) := by ring
                omega
              have hv_pow : (v : ℝ) ^ (2 * e) ≤
                  ((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v) *
                    (((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v) := by
                rw [hsplit_e, pow_add, pow_mul (v : ℝ) 2 (e - C' * v)]
                exact mul_le_mul (pow_le_pow_left₀ (by positivity) hvR _)
                  (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hvR 2) _)
                  (by positivity) (by positivity)
              have hCD_ne : (((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v) ≠ 0 := by
                have : (0 : ℝ) < ((C * D_SoS : ℕ) : ℝ) := by
                  exact_mod_cast (show 0 < C * D_SoS by nlinarith)
                positivity
              have hinv_split : ((2 * (((C * D_SoS : ℕ) : ℝ) ^ 2)) ^ (e - C' * v))⁻¹ =
                  ((2 : ℝ) ^ (e - C' * v))⁻¹ * ((((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v))⁻¹ := by
                rw [mul_pow, mul_inv]
              rw [div_eq_mul_inv, hinv_split, one_div, inv_pow]
              calc (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v * (v : ℝ) ^ (2 * e) *
                    ((40 * B₁ ^ w₀)⁻¹ * (((2 : ℝ) ^ (e - C' * v))⁻¹ *
                      ((((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v))⁻¹))
                  ≤ (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v *
                      (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v) *
                        (((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v)) *
                      ((40 * B₁ ^ w₀)⁻¹ * (((2 : ℝ) ^ (e - C' * v))⁻¹ *
                        ((((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v))⁻¹)) := by gcongr
                _ = (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v *
                      ((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v) * (40 * B₁ ^ w₀)⁻¹ *
                      ((2 : ℝ) ^ (e - C' * v))⁻¹ *
                      ((((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v) *
                        ((((C * D_SoS : ℕ) : ℝ) ^ 2) ^ (e - C' * v))⁻¹) := by ring
                _ = _ := by rw [mul_inv_cancel₀ hCD_ne, mul_one]
    -- Sum `he_term` over `e ∈ range (Emax + 1)`!
    have hsum_e_fac : ∑ e ∈ Finset.range (Emax + 1),
        (if e ≤ C' * v then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e - C' * v)) ≤
        ((C' + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) := by
      let S1 := (Finset.range (Emax + 1)).filter fun e ↦ e ≤ C' * v
      let S2 := (Finset.range (Emax + 1)).filter fun e ↦ C' * v < e
      have hpart : ∑ e ∈ Finset.range (Emax + 1),
          (if e ≤ C' * v then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e - C' * v)) =
          (∑ e ∈ S1, (1 : ℝ)) + ∑ e ∈ S2, ((1 : ℝ) / 2) ^ (e - C' * v) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Emax + 1)) (fun e ↦ e ≤ C' * v)]
        congr 1
        · exact Finset.sum_congr rfl fun e he ↦ ite_eq_left (Finset.mem_filter.mp he).2
        · refine Finset.sum_congr (by ext e; simp [S2]) fun e he ↦
            ite_eq_right (not_le.mpr (Finset.mem_filter.mp he).2)
      rw [hpart]
      have hS1 : ∑ _e ∈ S1, (1 : ℝ) ≤ (C' * v + 1 : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : S1 ⊆ Finset.range (C' * v + 1) := fun e he ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp he).2)
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hS2 : ∑ e ∈ S2, ((1 : ℝ) / 2) ^ (e - C' * v) ≤ 1 := by
        calc ∑ e ∈ S2, ((1 : ℝ) / 2) ^ (e - C' * v)
            = ∑ r ∈ S2.image (fun e ↦ e - C' * v), ((1 : ℝ) / 2) ^ r := by
              symm; refine Finset.sum_image fun a ha b hb hEq ↦ by
                have := (Finset.mem_filter.mp ha).2
                have := (Finset.mem_filter.mp hb).2
                omega
          _ ≤ ∑ r ∈ Finset.Icc 1 Emax, ((1 : ℝ) / 2) ^ r := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
                (fun _ _ _ ↦ by positivity)
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
              have h1 := Finset.mem_range.mp (Finset.mem_filter.mp he).1
              have h2 := (Finset.mem_filter.mp he).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          _ ≤ 1 := sum_half_pow_pos_le_one Emax
      have hlin : ((C' * v + 1 : ℕ) : ℝ) + 1 ≤ ((C' + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      linarith
    calc ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹
        ≤ ∑ e ∈ Finset.range (Emax + 1),
            ((2 : ℝ) * (D_SoS : ℝ) ^ (k +
              1) * (2 : ℝ) ^ v * (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) /
              (40 * B₁ ^ w₀)) *
              (if e ≤ C' * v then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e - C' * v)) :=
          Finset.sum_le_sum fun e _ ↦ he_term e
      _ = ((2 : ℝ) * (D_SoS : ℝ) ^ (k +
        1) * (2 : ℝ) ^ v * (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) /
            (40 * B₁ ^ w₀)) *
            ∑ e ∈ Finset.range (Emax + 1),
              (if e ≤ C' * v then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e - C' * v)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) * (D_SoS : ℝ) ^ (k +
        1) * (2 : ℝ) ^ v * (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) /
            (40 * B₁ ^ w₀)) * (((C' + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * ((v + 1 : ℕ) : ℝ)⁻¹ := by
          have hv1p : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
          rw [le_mul_inv_iff₀ hv1p]
          have hL : (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v *
              (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) / (40 * B₁ ^ w₀) *
              (((C' + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ)) * ((v + 1 : ℕ) : ℝ) =
              (2 : ℝ) * (D_SoS : ℝ) ^ (k + 1) * (2 : ℝ) ^ v *
              (((C * D_SoS : ℕ) : ℝ) ^ (2 * C' * v)) * ((C' + 2 : ℕ) : ℝ) *
              ((v + 1 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) / (40 * B₁ ^ w₀) := by ring
          rw [hL]; exact hB₁_ratio
  -- Sum `hfib_le` over `(v, k)` and relate to `∑ α ∈ 𝒮_small`!
  have hcover : ∑ α ∈ 𝒮_small, (cFunction D_SoS D_V C C' α)⁻¹ =
      ∑ v ∈ Finset.Icc 1 (C * D_SoS), ∑ k ∈ Finset.range (v + 1),
        ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := 𝒮_small) (t := Finset.Icc 1 (C * D_SoS))
      (g := fun α ↦ α.nonABVerts.card)
      (fun α hα ↦ Finset.mem_Icc.mpr ⟨(hnontriv α hα).1, (hnontriv α hα).2⟩)
      (fun α ↦ (cFunction D_SoS D_V C C' α)⁻¹)
    rw [← h1]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h2 := Finset.sum_fiberwise_of_maps_to
      (s := 𝒮_small.filter fun α ↦ α.nonABVerts.card = v) (t := Finset.range (v + 1))
      (g := fun α ↦ α.disconnComps.card)
      (fun α hα ↦ by
        have hvEq := (Finset.mem_filter.mp hα).2
        have hkv : α.disconnComps.card ≤ α.nonABVerts.card :=
          (α.card_disconnComps_le_interior).trans
            (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
              (Finset.inter_subset_left.trans Finset.subset_union_left)))
        exact Finset.mem_range.mpr (by omega)) (fun α ↦ (cFunction D_SoS D_V C C' α)⁻¹)
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h3 := Finset.sum_fiberwise_of_maps_to
      (s := (𝒮_small.filter fun α ↦ α.nonABVerts.card = v).filter fun α ↦ α.disconnComps.card = k)
      (t := Finset.range (Emax + 1)) (g := fun α ↦ α.nonABEdges.card)
      (fun α hα ↦ by
        have hαsm := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).1
        have hle : α.nonABEdges.card ≤ 𝒮_small.sup fun β ↦ β.nonABEdges.card :=
          Finset.le_sup (f := fun β ↦ β.nonABEdges.card) hαsm
        exact Finset.mem_range.mpr (by omega))
      (fun α ↦ (cFunction D_SoS D_V C C' α)⁻¹)
    rw [← h3]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α; simp [fib, and_assoc]
  rw [hcover]
  calc ∑ v ∈ Finset.Icc 1 (C * D_SoS), ∑ k ∈ Finset.range (v + 1),
          ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹
      ≤ ∑ v ∈ Finset.Icc 1 (C * D_SoS), ∑ _k ∈ Finset.range (v + 1),
          ((1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * ((v + 1 : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun k hk ↦ hfib_le v hv k hk
    _ = (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ∑ v ∈ Finset.Icc 1 (C * D_SoS), ((1 : ℝ) / 2) ^ v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hne : ((v + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * 1 := by gcongr; exact sum_half_pow_pos_le_one (C * D_SoS)
    _ = (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) := mul_one _

/-- Large-shape part (`C * D_SoS < |nonABVerts| ≤ D_V`) of `sum_inv_cFunction_tail_le`. -/
private theorem sum_inv_cFunction_large_le {D_SoS D_V C C' : ℕ} (hD : 1 ≤ D_SoS) (hDV : 1 ≤ D_V)
    (hC : 4 ≤ C) {m : ℝ}
    (𝒮_large : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮_large, α.IsPermissibleShape D_SoS)
    (hnoniso : ∀ α ∈ 𝒮_large, ∀ β ∈ 𝒮_large, α.IsIso β → α = β)
    (hnontriv : ∀ α ∈ 𝒮_large, C * D_SoS < α.nonABVerts.card ∧ α.nonABVerts.card ≤ D_V)
    (hexcess : ∀ α ∈ 𝒮_large, m ≤ α.vertexExcess) :
    ∑ α ∈ 𝒮_large, (cFunction D_SoS D_V C C' α)⁻¹ ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) := by
  classical
  have hDge1 : (1 : ℝ) ≤ D_SoS := by exact_mod_cast hD
  have hDVpos : (0 : ℝ) < D_V := by exact_mod_cast hDV
  let B₂ : ℝ := (2 ^ 20 : ℝ) * (((C + 4 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 4)
  have hB₂_ge : 1 ≤ B₂ := by
    have h1 : (1 : ℝ) ≤ (((C + 4 : ℕ) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ ((C + 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ C + 4 by omega)
      exact one_le_pow₀ this
    have h2 : (1 : ℝ) ≤ (D_SoS : ℝ) ^ 4 := one_le_pow₀ hDge1
    nlinarith
  let Emax := 𝒮_large.sup fun α ↦ α.nonABEdges.card
  let fib : ℕ → ℕ → ℕ → Finset AugShape := fun v k e ↦
    𝒮_large.filter fun α ↦ α.nonABVerts.card = v ∧ α.disconnComps.card = k ∧ α.nonABEdges.card = e
  have hfib_le : ∀ v ∈ Finset.Icc (C * D_SoS + 1) D_V, ∀ k ∈ Finset.range (v + 1),
      ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ ≤
        (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * ((v + 1 : ℕ) : ℝ)⁻¹ := by
      intro v hv_mem k hk_mem
      have hv_gt : C * D_SoS < v := by have := (Finset.mem_Icc.mp hv_mem).1; omega
      have hv1 : 1 ≤ v := by omega
      have hvDV : v ≤ D_V := (Finset.mem_Icc.mp hv_mem).2
      have hkv : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      -- For `v > C * D_SoS` and `C ≥ 4`, EVERY `α ∈ fib v k e` has `w(α) ≥ (3 / 4) * v`!
      -- Why? `w(α) = |V| - (|U| + |V|)/2 = v + |U ∩ V| - (|U| + |V|)/2 ≥ v - (|U| + |V|)/2 ≥ v -
      -- D_SoS`,
      -- and `4 * D_SoS ≤ C * D_SoS < v`, so `v - D_SoS ≥ (3 / 4) * v`!
      let w₀ : ℝ := max m (max ((3 : ℝ) / 4 * (v : ℝ)) (((k + v : ℕ) : ℝ) / 2))
      have hw₀_ge_m : m ≤ w₀ := le_max_left _ _
      have hw₀_ge_34v : (3 : ℝ) / 4 * (v : ℝ) ≤ w₀ :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hw₀_ge_kv : ((k + v : ℕ) : ℝ) / 2 ≤ w₀ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hw₀_ge_one : (1 : ℝ) ≤ w₀ := by
        have hv5 : (5 : ℝ) ≤ v := by exact_mod_cast (show 5 ≤ v by nlinarith)
        linarith
      have htwo_w₀_ge_k1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * w₀ := by
        have hv1R : (1 : ℝ) ≤ v := by exact_mod_cast hv1
        push_cast at hw₀_ge_kv ⊢; linarith
      have htwo_w₀_ge_C2D : (((C + 2) * D_SoS : ℕ) : ℝ) ≤ 2 * w₀ := by
        have h1 : 2 * ((C + 2) * D_SoS) ≤ 3 * (C * D_SoS) := by nlinarith
        have h1R : (2 : ℝ) * (((C + 2) * D_SoS : ℕ) : ℝ) ≤ 3 * ((C * D_SoS : ℕ) : ℝ) := by
          exact_mod_cast h1
        have hvCD : ((C * D_SoS : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_gt.le
        linarith
      -- Bound combinatorial prefactor over `40 * B₂ ^ w₀`!
      have hB₂_ratio :
          (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
            ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) *
            ((2 * v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) / (40 * B₂ ^ w₀) ≤
            (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v := by
        have hD1_pow : (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) ≤ (4 * (D_SoS : ℝ) ^ 2) ^ w₀ := by
          have hD1 : ((D_SoS + 1 : ℕ) : ℝ) ≤ 2 * (D_SoS : ℝ) := by push_cast; linarith
          calc (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1))
              ≤ (2 * (D_SoS : ℝ)) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hD1 _
            _ = (2 * (D_SoS : ℝ)) ^ ((k + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (2 * (D_SoS : ℝ)) ^ (2 * w₀) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) htwo_w₀_ge_k1
            _ = ((2 * (D_SoS : ℝ)) ^ (2 : ℝ)) ^ w₀ := by rw [Real.rpow_mul (by positivity)]
            _ = (4 * (D_SoS : ℝ) ^ 2) ^ w₀ := by congr 1; norm_cast; ring
        have hC4D_pow : ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) ≤
            ((((C + 4 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 2)) ^ w₀ := by
          have hge1 : (1 : ℝ) ≤ (((C + 4) * D_SoS : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ (C + 4) * D_SoS by nlinarith)
          calc ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS))
              = (((C + 4) * D_SoS : ℕ) : ℝ) ^ ((((C + 2) * D_SoS : ℕ) : ℝ)) :=
                (Real.rpow_natCast _ _).symm
            _ ≤ (((C + 4) * D_SoS : ℕ) : ℝ) ^ (2 * w₀) :=
                Real.rpow_le_rpow_of_exponent_le hge1 htwo_w₀_ge_C2D
            _ = ((((C + 4) * D_SoS : ℕ) : ℝ) ^ (2 : ℝ)) ^ w₀ := by
                rw [Real.rpow_mul (by positivity)]
            _ = ((((C + 4 : ℕ) : ℝ) ^ 2) * ((D_SoS : ℝ) ^ 2)) ^ w₀ := by
                congr 1; rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring
        have h2v_pow : (2 : ℝ) ^ v ≤ (4 : ℝ) ^ w₀ := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h128_pow : (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) ≤ (1024 : ℝ) ^ w₀ := by
          have hEq : (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) = (2 : ℝ) ^ ((7 * v : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, show (8 : ℝ) = 2 ^ 3 by norm_num,
              show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
            congr 1; omega
          rw [hEq, show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast; linarith
        have hv1_le_2v : ((v + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by
          have : v + 1 ≤ 2 ^ v := by
            clear * -; induction v with | zero => norm_num | succ n ih => rw [pow_succ]; omega
          exact_mod_cast this
        have h2v2_le : ((2 * v + 2 : ℕ) : ℝ) ≤ 2 * (4 : ℝ) ^ w₀ := by
          have : ((2 * v + 2 : ℕ) : ℝ) = 2 * ((v + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]; linarith [hv1_le_2v.trans h2v_pow]
        have h2_le_2w : (2 : ℝ) ≤ (2 : ℝ) ^ w₀ := by
          conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw₀_ge_one
        have h2m_pow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ w₀ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hw₀_ge_m
        -- Total numeric base: `4 * 1024 * 2 * 4 * 4 * 2 * 4 = 2^2 * 2^10 * 2 * 2^2 * 2^2 * 2 * 2^2
        -- = 2^20`!
        have hprod_le : (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * ((8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v)) *
            ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) *
            ((2 * v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ v ≤ B₂ ^ w₀ := by
          have h2v2_le' : ((2 * v + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ w₀ * (4 : ℝ) ^ w₀ :=
            h2v2_le.trans (mul_le_mul_of_nonneg_right h2_le_2w (by positivity))
          have hv1_4 : ((v + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ w₀ := hv1_le_2v.trans h2v_pow
          have hp1 : (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * ((8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v)) ≤
              (4 * (D_SoS : ℝ) ^ 2) ^ w₀ * (1024 : ℝ) ^ w₀ :=
            mul_le_mul hD1_pow h128_pow (by positivity) (by positivity)
          have hp2 := mul_le_mul hp1 hC4D_pow (by positivity) (by positivity)
          have hp3 := mul_le_mul hp2 h2v2_le' (by positivity) (by positivity)
          have hp4 := mul_le_mul hp3 hv1_4 (by positivity) (by positivity)
          have hp5 := mul_le_mul hp4 h2m_pow (by positivity) (by positivity)
          have hp6 := mul_le_mul hp5 h2v_pow (by positivity) (by positivity)
          refine hp6.trans_eq ?_
          repeat rw [← Real.mul_rpow (by positivity) (by positivity)]
          dsimp only [B₂]; congr 1; ring
        rw [div_le_iff₀ (by positivity)]
        have h2neg : (2 : ℝ) ^ (-m) * (2 : ℝ) ^ m = 1 := by
          rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
        have hhalf : ((1 : ℝ) / 2) ^ v * (2 : ℝ) ^ v = 1 := by rw [← mul_pow]; norm_num
        have hstep : (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
            ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) *
            ((2 * v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ v) ≤
            (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * (40 * B₂ ^ w₀) *
              ((2 : ℝ) ^ m * (2 : ℝ) ^ v) := by
          have hRHS : (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * (40 * B₂ ^ w₀) *
              ((2 : ℝ) ^ m * (2 : ℝ) ^ v) = 2 * B₂ ^ w₀ := by
            calc _ = 2 * B₂ ^ w₀ * ((2 : ℝ) ^ (-m) * (2 : ℝ) ^ m) *
                  (((1 : ℝ) / 2) ^ v * (2 : ℝ) ^ v) := by ring
              _ = 2 * B₂ ^ w₀ := by rw [h2neg, hhalf]; ring
          rw [hRHS]; linarith [hprod_le]
        exact le_of_mul_le_mul_right hstep (by positivity)
      -- Bound each single `e` fiber via `shape_count_bound_bfs`!
      have he_term : ∀ e : ℕ,
          ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ ≤
            ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
              ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) / (40 * B₂ ^ w₀)) *
              (if e + k ≤ v + C * D_SoS then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e +
                k - v - C * D_SoS)) := by
        intro e
        have hcnt := shape_count_bound_bfs (C := C) hD hv1 (fib v k e)
          (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
          (fun α hα β hβ hi ↦ hnoniso α (Finset.mem_filter.mp hα).1
            β (Finset.mem_filter.mp hβ).1 hi)
          (fun α hα ↦
            let h := (Finset.mem_filter.mp hα).2
            ⟨h.1, h.2.2, h.2.1⟩)
        have hcntR : ((fib v k e).card : ℝ) ≤
            (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ e *
              ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) *
              (v : ℝ) ^ (e + k - v - C * D_SoS) := by
          exact_mod_cast hcnt
        have hα_le : ∀ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ ≤
            (40 * B₂ ^ w₀)⁻¹ *
              (if e + k ≤ v + C * D_SoS then (1 : ℝ) else (8 * (D_V : ℝ)) ^ (e +
                k - v - C * D_SoS))⁻¹ := by
          intro α hα
          have hαS := (Finset.mem_filter.mp hα).1
          obtain ⟨hv_eq, hk_eq, he_eq⟩ := (Finset.mem_filter.mp hα).2
          have hpα := hperm α hαS
          -- Verify `w₀ ≤ α.vertexExcess`!
          have hw_ge_34 : (3 : ℝ) / 4 * (v : ℝ) ≤ α.vertexExcess := by
            have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
              simp [AugShape.nonABVerts_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            have hUV_le : (α.U ∩ α.V).card ≤ α.v := by
              simpa using Finset.card_le_card (Finset.subset_univ (α.U ∩ α.V))
            have h1 : α.U.card + α.V.card ≤ 2 * D_SoS := by
              have := hpα.2.1; have := hpα.2.2.1; omega
            have h2 : 4 * D_SoS ≤ v := by nlinarith
            have h1R : ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (D_SoS : ℝ) := by exact_mod_cast h1
            have h2R : 4 * (D_SoS : ℝ) ≤ (v : ℝ) := by exact_mod_cast h2
            have hvR : (v : ℝ) ≤ (α.v : ℝ) := by exact_mod_cast (show v ≤ α.v by omega)
            unfold AugShape.vertexExcess
            linarith
          have hw_ge : w₀ ≤ α.vertexExcess := max_le (hexcess α hαS)
            (max_le hw_ge_34 (by rw [← hk_eq, ← hv_eq]; exact α.vertexExcess_ge.1))
          have hB₂_mono : B₂ ^ w₀ ≤ B₂ ^ α.vertexExcess :=
            Real.rpow_le_rpow_of_exponent_le hB₂_ge hw_ge
          have hv0 : ¬ v = 0 := by omega
          have hnotCD : ¬ v ≤ C * D_SoS := by omega
          unfold cFunction
          dsimp only
          rw [hv_eq, he_eq, hk_eq, ite_eq_right hv0, ite_eq_right hnotCD]
          split_ifs with heC
          · rw [inv_one, mul_one]
            exact inv_anti₀ (by positivity) (by gcongr)
          · rw [mul_inv]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by gcongr)) (by positivity)
        calc ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹
            ≤ ((fib v k e).card : ℝ) * ((40 * B₂ ^ w₀)⁻¹ *
                (if e + k ≤ v + C * D_SoS then (1 : ℝ)
                 else (8 * (D_V : ℝ)) ^ (e + k - v - C * D_SoS))⁻¹) := by
              calc _ ≤ ∑ _α ∈ fib v k e, _ := Finset.sum_le_sum hα_le
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ e *
                ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) *
                (v : ℝ) ^ (e + k - v - C * D_SoS)) *
                ((40 * B₂ ^ w₀)⁻¹ *
                  (if e + k ≤ v + C * D_SoS then (1 : ℝ)
                   else (8 * (D_V : ℝ)) ^ (e + k - v - C * D_SoS))⁻¹) :=
              mul_le_mul_of_nonneg_right hcntR (by positivity)
          _ ≤ _ := by
              split_ifs with hek
              · have hzero : e + k - v - C * D_SoS = 0 := by omega
                have he_le : e ≤ 2 * v := by omega
                have h4e : (4 : ℝ) ^ e ≤ (4 : ℝ) ^ (2 * v) :=
                  pow_le_pow_right₀ (by norm_num) he_le
                rw [hzero, pow_zero, mul_one, inv_one, mul_one, mul_one, div_eq_mul_inv]
                have hA : (0 : ℝ) ≤ (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v := by
                  positivity
                have hB : (0 : ℝ) ≤ ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) *
                    (40 * B₂ ^ w₀)⁻¹ := by positivity
                calc (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ e *
                      ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) * (40 * B₂ ^ w₀)⁻¹
                    = ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v) * (4 : ℝ) ^ e *
                      (((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) * (40 * B₂ ^ w₀)⁻¹) := by
                        ring
                  _ ≤ ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k +
                    1)) * (8 : ℝ) ^ v) * (4 : ℝ) ^ (2 * v) *
                      (((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) * (40 * B₂ ^ w₀)⁻¹) := by
                      gcongr
                  _ = _ := by ring
              · set r_ex := e + k - v - C * D_SoS
                have he_le : e ≤ 2 * v + r_ex := by omega
                have h4e : (4 : ℝ) ^ e ≤ (4 : ℝ) ^ (2 * v) * (4 : ℝ) ^ r_ex := by
                  rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) he_le
                have hv_le_DV : (v : ℝ) ^ r_ex ≤ (D_V : ℝ) ^ r_ex :=
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast hvDV) r_ex
                have hratio : (4 : ℝ) ^ r_ex * (D_V : ℝ) ^ r_ex * ((8 * (D_V : ℝ)) ^ r_ex)⁻¹ =
                    ((1 : ℝ) / 2) ^ r_ex := by
                  rw [← mul_pow, ← inv_pow, ← mul_pow]
                  congr 1; field_simp [hDVpos.ne']; ring
                rw [div_eq_mul_inv]
                calc (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ e *
                      ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) * (v : ℝ) ^ r_ex *
                      ((40 * B₂ ^ w₀)⁻¹ * ((8 * (D_V : ℝ)) ^ r_ex)⁻¹)
                    ≤ (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v *
                        ((4 : ℝ) ^ (2 * v) * (4 : ℝ) ^ r_ex) *
                        ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) * (D_V : ℝ) ^ r_ex *
                        ((40 * B₂ ^ w₀)⁻¹ * ((8 * (D_V : ℝ)) ^ r_ex)⁻¹) := by gcongr
                  _ = ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k +
                    1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
                        ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) * (40 * B₂ ^ w₀)⁻¹) *
                        ((4 : ℝ) ^ r_ex * (D_V : ℝ) ^ r_ex * ((8 * (D_V : ℝ)) ^ r_ex)⁻¹) := by ring
                  _ = _ := by rw [hratio]
      -- Sum `he_term` over `e ∈ range (Emax + 1)`!
      have hsum_e_fac : ∑ e ∈ Finset.range (Emax + 1),
          (if e + k ≤ v + C * D_SoS then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e + k - v - C * D_SoS)) ≤
          ((2 * v + 2 : ℕ) : ℝ) := by
        let S1 := (Finset.range (Emax + 1)).filter fun e ↦ e + k ≤ v + C * D_SoS
        let S2 := (Finset.range (Emax + 1)).filter fun e ↦ v + C * D_SoS < e + k
        have hpart : ∑ e ∈ Finset.range (Emax + 1),
            (if e + k ≤ v + C * D_SoS then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e + k - v - C * D_SoS)) =
            (∑ _e ∈ S1, (1 : ℝ)) + ∑ e ∈ S2, ((1 : ℝ) / 2) ^ (e + k - v - C * D_SoS) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Emax + 1))
            (fun e ↦ e + k ≤ v + C * D_SoS)]
          congr 1
          · exact Finset.sum_congr rfl fun e he ↦ ite_eq_left (Finset.mem_filter.mp he).2
          · refine Finset.sum_congr (by ext e; simp [S2]) fun e he ↦
              ite_eq_right (not_le.mpr (Finset.mem_filter.mp he).2)
        rw [hpart]
        have hS1 : ∑ _e ∈ S1, (1 : ℝ) ≤ (2 * v + 1 : ℕ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : S1 ⊆ Finset.range (2 * v + 1) := fun e he ↦
            Finset.mem_range.mpr (by have := (Finset.mem_filter.mp he).2; omega)
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        have hS2 : ∑ e ∈ S2, ((1 : ℝ) / 2) ^ (e + k - v - C * D_SoS) ≤ 1 := by
          calc ∑ e ∈ S2, ((1 : ℝ) / 2) ^ (e + k - v - C * D_SoS)
              = ∑ r ∈ S2.image (fun e ↦ e + k - v - C * D_SoS), ((1 : ℝ) / 2) ^ r := by
                symm; refine Finset.sum_image fun a ha b hb hEq ↦ by
                  have := (Finset.mem_filter.mp ha).2
                  have := (Finset.mem_filter.mp hb).2
                  omega
            _ ≤ ∑ r ∈ Finset.Icc 1 (Emax + k), ((1 : ℝ) / 2) ^ r := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
                  (fun _ _ _ ↦ by positivity)
                obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
                have h1 := Finset.mem_range.mp (Finset.mem_filter.mp he).1
                have h2 := (Finset.mem_filter.mp he).2
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            _ ≤ 1 := sum_half_pow_pos_le_one (Emax + k)
        push_cast at hS1 ⊢; linarith
      calc ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹
          ≤ ∑ e ∈ Finset.range (Emax + 1),
              ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
                ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) / (40 * B₂ ^ w₀)) *
                (if e + k ≤ v + C * D_SoS then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e +
                  k - v - C * D_SoS)) :=
            Finset.sum_le_sum fun e _ ↦ he_term e
        _ = ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
              ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) / (40 * B₂ ^ w₀)) *
              ∑ e ∈ Finset.range (Emax + 1),
                (if e + k ≤ v + C * D_SoS then (1 : ℝ) else ((1 : ℝ) / 2) ^ (e +
                  k - v - C * D_SoS)) := by
            rw [← Finset.mul_sum]
        _ ≤ ((2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
              ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) / (40 * B₂ ^ w₀)) *
              ((2 * v + 2 : ℕ) : ℝ) := by gcongr
        _ ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * ((v + 1 : ℕ) : ℝ)⁻¹ := by
            have hv1p : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
            rw [le_mul_inv_iff₀ hv1p]
            have hL : (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k +
              1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
                ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) / (40 * B₂ ^ w₀) *
                ((2 * v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) =
                (2 : ℝ) * (((D_SoS + 1 : ℕ) : ℝ) ^ (k + 1)) * (8 : ℝ) ^ v * (4 : ℝ) ^ (2 * v) *
                ((((C + 4) * D_SoS : ℕ) : ℝ) ^ ((C + 2) * D_SoS)) *
                ((2 * v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) / (40 * B₂ ^ w₀) := by ring
            rw [hL]; exact hB₂_ratio
  -- Sum `hfib_le` over `(v, k)`!
  have hcover : ∑ α ∈ 𝒮_large, (cFunction D_SoS D_V C C' α)⁻¹ =
      ∑ v ∈ Finset.Icc (C * D_SoS + 1) D_V, ∑ k ∈ Finset.range (v + 1),
        ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹ := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := 𝒮_large) (t :=
      Finset.Icc (C * D_SoS + 1) D_V)
      (g := fun α ↦ α.nonABVerts.card)
      (fun α hα ↦ Finset.mem_Icc.mpr ⟨(hnontriv α hα).1, (hnontriv α hα).2⟩)
      (fun α ↦ (cFunction D_SoS D_V C C' α)⁻¹)
    rw [← h1]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h2 := Finset.sum_fiberwise_of_maps_to
      (s := 𝒮_large.filter fun α ↦ α.nonABVerts.card = v) (t := Finset.range (v + 1))
      (g := fun α ↦ α.disconnComps.card)
      (fun α hα ↦ by
        have hvEq := (Finset.mem_filter.mp hα).2
        have hkv : α.disconnComps.card ≤ α.nonABVerts.card :=
          (α.card_disconnComps_le_interior).trans
            (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
              (Finset.inter_subset_left.trans Finset.subset_union_left)))
        exact Finset.mem_range.mpr (by omega)) (fun α ↦ (cFunction D_SoS D_V C C' α)⁻¹)
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h3 := Finset.sum_fiberwise_of_maps_to
      (s := (𝒮_large.filter fun α ↦ α.nonABVerts.card = v).filter fun α ↦ α.disconnComps.card = k)
      (t := Finset.range (Emax + 1)) (g := fun α ↦ α.nonABEdges.card)
      (fun α hα ↦ by
        have hαlg := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).1
        have hle : α.nonABEdges.card ≤ Emax := Finset.le_sup (f := fun β ↦ β.nonABEdges.card) hαlg
        exact Finset.mem_range.mpr (by omega))
      (fun α ↦ (cFunction D_SoS D_V C C' α)⁻¹)
    rw [← h3]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α; simp [fib, and_assoc]
  rw [hcover]
  calc ∑ v ∈ Finset.Icc (C * D_SoS + 1) D_V, ∑ k ∈ Finset.range (v + 1),
          ∑ e ∈ Finset.range (Emax + 1), ∑ α ∈ fib v k e, (cFunction D_SoS D_V C C' α)⁻¹
      ≤ ∑ v ∈ Finset.Icc (C * D_SoS + 1) D_V, ∑ _k ∈ Finset.range (v + 1),
          ((1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ((1 : ℝ) / 2) ^ v * ((v + 1 : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun k hk ↦ hfib_le v hv k hk
    _ = (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) *
          ∑ v ∈ Finset.Icc (C * D_SoS + 1) D_V, ((1 : ℝ) / 2) ^ v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hne : ((v + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * ∑ v ∈ Finset.Icc 1 D_V, ((1 : ℝ) / 2) ^ v := by
        gcongr; omega
    _ ≤ (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) * 1 := by gcongr; exact sum_half_pow_pos_le_one D_V
    _ = (1 / 20 : ℝ) * (2 : ℝ) ^ (-m) := mul_one _

/-- **Proposition (`prop:sum-c-alpha-tail`, `psdness.tex:1808-1814`)**:
for any `D_SoS ≥ 1`, `C ≥ 4`, `C' ≥ 1`, `D_V ≥ 1`, `m ≥ 0`, and any finite set `𝒮` of pairwise
non-isomorphic non-trivial (`|nonABVerts| ≥ 1`) permissible shapes with `|nonABVerts| ≤ D_V` and
`w(α) ≥ m`,
`∑_{α ∈ 𝒮} 1 / c(α) ≤ (1 / 10) * 2^{-m}` (in particular `≤ 2^{-m}`). -/
theorem sum_inv_cFunction_tail_le {D_SoS D_V C C' : ℕ} (hD : 1 ≤ D_SoS) (hDV : 1 ≤ D_V)
    (hC : 4 ≤ C) (hC' : 1 ≤ C') {m : ℝ}
    (𝒮 : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮, α.IsPermissibleShape D_SoS)
    (hnoniso : ∀ α ∈ 𝒮, ∀ β ∈ 𝒮, α.IsIso β → α = β)
    (hnontriv : ∀ α ∈ 𝒮, 1 ≤ α.nonABVerts.card ∧ α.nonABVerts.card ≤ D_V)
    (hexcess : ∀ α ∈ 𝒮, m ≤ α.vertexExcess) :
    ∑ α ∈ 𝒮, (cFunction D_SoS D_V C C' α)⁻¹ ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ (-m) := by
  classical
  let 𝒮_small := 𝒮.filter fun α ↦ α.nonABVerts.card ≤ C * D_SoS
  let 𝒮_large := 𝒮.filter fun α ↦ C * D_SoS < α.nonABVerts.card
  have hdisj : Disjoint 𝒮_small 𝒮_large := Finset.disjoint_left.mpr fun α h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : 𝒮_small ∪ 𝒮_large = 𝒮 := by
    ext α; simp only [𝒮_small, 𝒮_large, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      (le_or_gt α.nonABVerts.card (C * D_SoS)).imp (fun hl ↦ ⟨h, hl⟩) (fun hg ↦ ⟨h, hg⟩)⟩
  rw [← hunion, Finset.sum_union hdisj]
  have h1 := sum_inv_cFunction_small_le (D_V := D_V) hD hC hC' 𝒮_small
    (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
    (fun α hα β hβ hi ↦ hnoniso α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1 hi)
    (fun α hα ↦ ⟨(hnontriv α (Finset.mem_filter.mp hα).1).1, (Finset.mem_filter.mp hα).2⟩)
    (fun α hα ↦ hexcess α (Finset.mem_filter.mp hα).1)
  have h2 := sum_inv_cFunction_large_le (C' := C') hD hDV hC 𝒮_large
    (fun α hα ↦ hperm α (Finset.mem_filter.mp hα).1)
    (fun α hα β hβ hi ↦ hnoniso α (Finset.mem_filter.mp hα).1 β (Finset.mem_filter.mp hβ).1 hi)
    (fun α hα ↦ ⟨(Finset.mem_filter.mp hα).2, (hnontriv α (Finset.mem_filter.mp hα).1).2⟩)
    (fun α hα ↦ hexcess α (Finset.mem_filter.mp hα).1)
  linarith

/-- **Corollary (`cor:sum-c-alpha`, `psdness.tex:1227-1230`)**:
for any finite set `𝒮` of pairwise non-isomorphic non-trivial permissible shapes with
`|nonABVerts| ≤ D_V`, `∑_{α ∈ 𝒮} 1 / c(α) ≤ 1 / 10`. -/
theorem sum_inv_cFunction_le {D_SoS D_V C C' : ℕ} (hD : 1 ≤ D_SoS) (hDV : 1 ≤ D_V)
    (hC : 4 ≤ C) (hC' : 1 ≤ C')
    (𝒮 : Finset AugShape)
    (hperm : ∀ α ∈ 𝒮, α.IsPermissibleShape D_SoS)
    (hnoniso : ∀ α ∈ 𝒮, ∀ β ∈ 𝒮, α.IsIso β → α = β)
    (hnontriv : ∀ α ∈ 𝒮, 1 ≤ α.nonABVerts.card ∧ α.nonABVerts.card ≤ D_V) :
    ∑ α ∈ 𝒮, (cFunction D_SoS D_V C C' α)⁻¹ ≤ 1 / 10 := by
  have h := sum_inv_cFunction_tail_le hD hDV hC hC' (m := 0) 𝒮 hperm hnoniso hnontriv
    (fun α _ ↦ le_trans (by positivity) α.vertexExcess_ge.2)
  simpa using h

end Papers.arxiv_2111_09250
