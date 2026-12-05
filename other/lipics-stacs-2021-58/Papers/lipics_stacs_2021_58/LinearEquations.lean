module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Schweitzer and Constantin Seebach,
   "Resolution with Symmetry Rule Applied to Linear Equations", lipics-stacs-2021-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2021.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2021_58.LinearEqEncoding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Length SRC-II Refutations of Linear Equations (Section 4.2)

This module formalizes the main SRC-II divide-and-conquer theorem of Section 4.2 (Theorem 24,
Corollary 25, and Theorem 1) of Pascal Schweitzer and Constantin Seebach,
*Resolution with Symmetry Rule Applied to Linear Equations*
(STACS 2021, `doi:10.4230/LIPIcs.STACS.2021.58`), together with a mod-2 heterogeneous-width
refinement used for multipede graphs in Section 5.

## Main definitions

* `Papers.lipics_stacs_2021_58.srciiExponent`: the exponent `λ(p) = log 2 / log(p / (p - 1))`.
* `Papers.lipics_stacs_2021_58.IsTransSRCII`: structured SRC-II derivations using only
  row-subsystem translation symmetries `Δ_d`.
* `Papers.lipics_stacs_2021_58.TransSRCIIWeakIn`: weak derivability via `IsTransSRCII`.

## Main results

* `Papers.lipics_stacs_2021_58.theorem_24_literal_counterexample`: counterexample showing that
  the literal (non-weak) statement of Theorem 24 fails for `A = I₂`, `b = (1, 0)` over `𝔽₂`.
* `Papers.lipics_stacs_2021_58.theorem_24`: repaired weak SRC-II derivation of any
  `H ⊆ F(ΣA, Σb)` in `⌊3 p^{L+1} m^{λ(p)}⌋ + |H|` steps (Theorem 24).
* `Papers.lipics_stacs_2021_58.theorem_24_mod2_heterogeneous`: linear-in-`∑ 2^{|supp(A_i)|}`
  mod-2 refinement for arbitrary row widths.
* `Papers.lipics_stacs_2021_58.corollary_25`: `⌊3 p^{L+1} m^{λ(p)}⌋ + 1`-step SRC-II refutation
  of inconsistent bounded-width linear systems over `𝔽_p` (Corollary 25).
* `Papers.lipics_stacs_2021_58.theorem_1`: polynomial-length `3 p^{L+1} m^p + 1` SRC-II
  refutation (Theorem 1).
-/

public section

namespace Papers.lipics_stacs_2021_58

open Cslib.Logic.PL Matrix

/-! ### Exponent `λ(p)` and convexity inequality for Theorem 24 -/

/-- The exponent `λ(p) = log 2 / log(p / (p - 1))` from the proof of Theorem 24. -/
noncomputable def srciiExponent (p : ℕ) : ℝ :=
  Real.log 2 / Real.log ((p : ℝ) / ((p : ℝ) - 1))

/-- For `p ≥ 2`, `1 ≤ λ(p)`. -/
theorem one_le_srciiExponent {p : ℕ} (hp : 2 ≤ p) : 1 ≤ srciiExponent p := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hfrac_gt1 : (1 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
    rw [one_lt_div hp1]
    linarith
  have hfrac_le2 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hp1]
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hlog_pos : 0 < Real.log ((p : ℝ) / ((p : ℝ) - 1)) := Real.log_pos hfrac_gt1
  have hlog_le : Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) hfrac_le2
  rw [srciiExponent, one_le_div hlog_pos]
  exact hlog_le

/-- `srciiExponent 2 = 1`. -/
theorem srciiExponent_two : srciiExponent 2 = 1 := by
  rw [srciiExponent]
  norm_num

/-- Upper and lower linear bounds `(p - 1) * log 2 < λ(p) < p * log 2` for `p ≥ 2`
(justifying `λ(p) = Θ(p)` in Theorem 24 and Corollary 25). -/
theorem srciiExponent_bounds {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℝ) - 1) * Real.log 2 < srciiExponent p ∧ srciiExponent p < (p : ℝ) * Real.log 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hfrac_pos : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos hp0 hp1
  have hfrac_gt1 : 1 < (p : ℝ) / ((p : ℝ) - 1) := (one_lt_div hp1).2 (by linarith)
  have hlog_pos : 0 < Real.log ((p : ℝ) / ((p : ℝ) - 1)) := Real.log_pos hfrac_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Real.log ((p : ℝ) / ((p : ℝ) - 1)) < 1 / ((p : ℝ) - 1) := by
    have hlt := Real.log_lt_sub_one_of_pos hfrac_pos (ne_of_gt hfrac_gt1)
    have hsub : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
      field_simp [ne_of_gt hp1]
      ring
    linarith
  have hlower : 1 / (p : ℝ) < Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hinv_pos : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos hp1 hp0
    have hinv_ne1 : ((p : ℝ) - 1) / (p : ℝ) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (ne_of_gt hp0)] at h
      linarith
    have hlt := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne1
    have hneg : Real.log (((p : ℝ) - 1) / (p : ℝ)) = -Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp0),
        Real.log_div (ne_of_gt hp0) (ne_of_gt hp1)]
      ring
    have hsub : ((p : ℝ) - 1) / (p : ℝ) - 1 = -(1 / (p : ℝ)) := by
      field_simp [ne_of_gt hp0]
      ring
    linarith
  constructor
  · rw [srciiExponent, lt_div_iff₀ hlog_pos]
    calc ((p : ℝ) - 1) * Real.log 2 * Real.log ((p : ℝ) / ((p : ℝ) - 1))
        < ((p : ℝ) - 1) * Real.log 2 * (1 / ((p : ℝ) - 1)) := by
          gcongr
      _ = Real.log 2 := by
          field_simp [ne_of_gt hp1]
  · rw [srciiExponent, div_lt_iff₀ hlog_pos]
    calc Real.log 2 = (p : ℝ) * Real.log 2 * (1 / (p : ℝ)) := by
          field_simp [ne_of_gt hp0]
      _ < (p : ℝ) * Real.log 2 * Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
          gcongr

private theorem card_filter_ne_eq {α β : Type*} [DecidableEq β] (I : Finset α)
    (u : α → β) (k : β) :
    (I.filter (fun i => u i ≠ k)).card = I.card - (I.filter (fun i => u i = k)).card := by
  classical
  have heq : I.filter (fun i => u i ≠ k) = I \ I.filter (fun i => u i = k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [heq]
  have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => u i = k) I)
  omega

private theorem floor_add_nat_le {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    Nat.floor x + n ≤ Nat.floor (x + (n : ℝ)) := by
  refine Nat.le_floor ?_
  rw [Nat.cast_add]
  linarith [Nat.floor_le hx]

private theorem floor_add_floor_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Nat.floor x + Nat.floor y ≤ Nat.floor (x + y) := by
  refine Nat.le_floor ?_
  rw [Nat.cast_add]
  exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)

/-- Key convexity inequality in Case 2 of Theorem 24:
for `p ≥ 2`, `m ≥ 1`, `m₁ ≥ m / p`, `m₂ ≥ (m - m₁) / (p - 1)`, `m₁ ≤ m`, `m₂ ≤ m`,
`(m - m₁)^λ + (m - m₂)^λ ≤ m^λ`. -/
private theorem divide_conquer_rpow_le {p m m₁ m₂ : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hm₁_le : m₁ ≤ m) (hm₂_le : m₂ ≤ m)
    (hm₁_ge : m ≤ p * m₁) (hm₂_ge : m - m₁ ≤ (p - 1) * m₂) :
    ((m - m₁ : ℕ) : ℝ) ^ srciiExponent p + ((m - m₂ : ℕ) : ℝ) ^ srciiExponent p ≤
      (m : ℝ) ^ srciiExponent p := by
  set lam := srciiExponent p
  have hlam : 1 ≤ lam := one_le_srciiExponent hp
  have hlam_pos : 0 < lam := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set t : ℝ := (m₁ : ℝ) / (m : ℝ)
  have ht_ge : 1 / (p : ℝ) ≤ t := by
    rw [div_le_div_iff₀ hp0 hm_pos, one_mul, mul_comm]
    exact_mod_cast hm₁_ge
  have ht_le : t ≤ 1 := (div_le_one hm_pos).2 (by exact_mod_cast hm₁_le)
  have hstep1 : ((m - m₂ : ℕ) : ℝ) / (m : ℝ) ≤ 1 - (1 - t) / ((p : ℝ) - 1) := by
    have hcast2 : ((m - m₂ : ℕ) : ℝ) = (m : ℝ) - (m₂ : ℝ) := Nat.cast_sub hm₂_le
    have hcast1 : ((m - m₁ : ℕ) : ℝ) = (m : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm₁_le
    have hge_r : (m : ℝ) - (m₁ : ℝ) ≤ ((p : ℝ) - 1) * (m₂ : ℝ) := by
      rw [← hcast1]
      have hsubp : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
      rw [← hsubp]
      exact_mod_cast hm₂_ge
    rw [hcast2, sub_div, div_self (ne_of_gt hm_pos)]
    have hdiv : (1 - t) / ((p : ℝ) - 1) ≤ (m₂ : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hp1 hm_pos]
      have h1t : (1 - t) * (m : ℝ) = (m : ℝ) - (m₁ : ℝ) := by
        simp only [t]
        field_simp [ne_of_gt hm_pos]
      rw [h1t]
      linarith
    linarith
  have hnorm : (1 - t) ^ lam + (1 - (1 - t) / ((p : ℝ) - 1)) ^ lam ≤ 1 := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ lam) := convexOn_rpow hlam
    set α : ℝ := (1 - t) / (1 - 1 / (p : ℝ))
    have hden_pos : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 := (div_lt_one hp0).2 (by linarith)
      linarith
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hα1 : α ≤ 1 := (div_le_one hden_pos).2 (by linarith)
    have hβ0 : 0 ≤ 1 - α := by linarith
    have hsum : α + (1 - α) = 1 := by ring
    have h1t_comb : 1 - t = α * (((p : ℝ) - 1) / (p : ℝ)) + (1 - α) * 0 := by
      have hden_eq : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [ne_of_gt hp0]
      simp only [α, hden_eq, mul_zero, add_zero]
      exact (div_mul_cancel₀ (1 - t) (ne_of_gt (div_pos hp1 hp0))).symm
    have h2t_comb : 1 - (1 - t) / ((p : ℝ) - 1) =
        α * (((p : ℝ) - 1) / (p : ℝ)) + (1 - α) * 1 := by
      have hden_eq : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [ne_of_gt hp0]
      simp only [α, hden_eq]
      field_simp [ne_of_gt hp0, ne_of_gt hp1]
      ring
    have hbase_nonneg : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := le_of_lt (div_pos hp1 hp0)
    have hc1 := hconv.2 (Set.mem_Ici.2 hbase_nonneg) (Set.mem_Ici.2 (le_refl 0)) hα0 hβ0 hsum
    have hc2 := hconv.2 (Set.mem_Ici.2 hbase_nonneg) (Set.mem_Ici.2 zero_le_one) hα0 hβ0 hsum
    simp only [smul_eq_mul] at hc1 hc2
    rw [← h1t_comb, Real.zero_rpow (ne_of_gt hlam_pos), mul_zero, add_zero] at hc1
    rw [← h2t_comb, Real.one_rpow, mul_one] at hc2
    have hval : (((p : ℝ) - 1) / (p : ℝ)) ^ lam = 1 / 2 := by
      have hpos : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos hp1 hp0
      rw [Real.rpow_def_of_pos hpos]
      have hlog : Real.log (((p : ℝ) - 1) / (p : ℝ)) = -Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
        rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp0),
          Real.log_div (ne_of_gt hp0) (ne_of_gt hp1)]
        ring
      have hlog_ne : Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≠ 0 :=
        ne_of_gt (Real.log_pos ((one_lt_div hp1).2 (by linarith)))
      rw [hlog, show lam = Real.log 2 / Real.log ((p : ℝ) / ((p : ℝ) - 1)) from rfl]
      have hmul : -Real.log ((p : ℝ) / ((p : ℝ) - 1)) *
          (Real.log 2 / Real.log ((p : ℝ) / ((p : ℝ) - 1))) = -Real.log 2 := by
        field_simp [hlog_ne]
      rw [hmul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [hval] at hc1 hc2
    linarith
  have h1t_eq : ((m - m₁ : ℕ) : ℝ) / (m : ℝ) = 1 - t := by
    rw [Nat.cast_sub hm₁_le, sub_div, div_self (ne_of_gt hm_pos)]
  have hnonneg2 : 0 ≤ ((m - m₂ : ℕ) : ℝ) / (m : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
  have hr2 : (((m - m₂ : ℕ) : ℝ) / (m : ℝ)) ^ lam ≤ (1 - (1 - t) / ((p : ℝ) - 1)) ^ lam :=
    Real.rpow_le_rpow hnonneg2 hstep1 (le_of_lt hlam_pos)
  have hsum_div : (((m - m₁ : ℕ) : ℝ) / (m : ℝ)) ^ lam +
      (((m - m₂ : ℕ) : ℝ) / (m : ℝ)) ^ lam ≤ 1 := by
    rw [h1t_eq]
    linarith
  rw [Real.div_rpow (Nat.cast_nonneg _) (le_of_lt hm_pos),
    Real.div_rpow (Nat.cast_nonneg _) (le_of_lt hm_pos), ← add_div,
    div_le_one (Real.rpow_pos_of_pos hm_pos lam)] at hsum_div
  exact hsum_div

/-- Superadditivity helper for Case 1 of Theorem 24: for `m ≥ 1` and `λ ≥ 1`,
`(m - 1)^λ + 1 ≤ m^λ`. -/
private theorem rpow_pred_add_one_le {m : ℕ} {lam : ℝ} (hm : 1 ≤ m) (hlam : 1 ≤ lam) :
    ((m - 1 : ℕ) : ℝ) ^ lam + 1 ≤ (m : ℝ) ^ lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hm
  rw [hcast]
  have h1 : (((m : ℝ) - 1) / (m : ℝ)) ^ lam ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    have h0 : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := div_nonneg (sub_nonneg.2 hm1) (le_of_lt hm_pos)
    have hle1 : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).2 (by linarith)
    exact Real.rpow_le_self_of_le_one h0 hle1 hlam
  have h2 : (1 / (m : ℝ)) ^ lam ≤ 1 / (m : ℝ) := by
    have h0 : 0 ≤ 1 / (m : ℝ) := div_nonneg zero_le_one (le_of_lt hm_pos)
    have hle1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).2 hm1
    exact Real.rpow_le_self_of_le_one h0 hle1 hlam
  have hsum : (((m : ℝ) - 1) / (m : ℝ)) ^ lam + (1 / (m : ℝ)) ^ lam ≤ 1 := by
    have hadd : ((m : ℝ) - 1) / (m : ℝ) + 1 / (m : ℝ) = 1 := by
      field_simp [ne_of_gt hm_pos]
      ring
    linarith
  rw [Real.div_rpow (sub_nonneg.2 hm1) (le_of_lt hm_pos),
    Real.div_rpow zero_le_one (le_of_lt hm_pos), Real.one_rpow, ← add_div,
    div_le_one (Real.rpow_pos_of_pos hm_pos lam)] at hsum
  exact hsum

/-! ### Structured translation-symmetry SRC-II derivations -/

/-- A translation-symmetry SRC-II derivation from rows `I ⊆ Fin m` of `(A, b)` together with `V`.
Every local symmetry step uses a translation `Δ_d` with `A_i · d = 0` for all `i ∈ I'` on a
sub-derivation from `I' ⊆ I`. -/
inductive IsTransSRCII {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p) :
    Finset (Fin m) → List (SetClause (LinVar n p)) → Prop
  /-- Empty derivation. -/
  | nil {I : Finset (Fin m)} : IsTransSRCII A b I []
  /-- Standard resolution step. -/
  | resolvent {I : Finset (Fin m)} {ls : List (SetClause (LinVar n p))}
      {c₁ c₂ : SetClause (LinVar n p)} (l : Literal (LinVar n p))
      (h : IsTransSRCII A b I ls)
      (h₁ : c₁ ∈ subSysFormula A b I ∪ valFormula n p ∨ c₁ ∈ ls)
      (h₂ : c₂ ∈ subSysFormula A b I ∪ valFormula n p ∨ c₂ ∈ ls)
      (hl₁ : l ∈ c₁) (hl₂ : l.negate ∈ c₂) :
      IsTransSRCII A b I (resolvent c₁ c₂ l :: ls)
  /-- Local translation-symmetry step on a row subset `I' ⊆ I`. -/
  | transSymm {I I' : Finset (Fin m)} {ls ls' : List (SetClause (LinVar n p))}
      {c : SetClause (LinVar n p)} (d : Fin n → ZMod p)
      (h : IsTransSRCII A b I ls)
      (hsub : I' ⊆ I)
      (hsubseq : ls'.Sublist ls)
      (h' : IsTransSRCII A b I' ls')
      (hc : c ∈ subSysFormula A b I' ∪ valFormula n p ∨ c ∈ ls')
      (hd : ∀ i ∈ I', A i ⬝ᵥ d = 0) :
      IsTransSRCII A b I ((shiftRenaming d).mapClause c :: ls)

/-- Every `IsTransSRCII` derivation is a valid `IsSRCII` derivation from
`subSysFormula A b I ∪ valFormula n p`. -/
theorem IsTransSRCII.toSRCII {m n p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin m) (Fin n) (ZMod p)} {b : Fin m → ZMod p}
    {I : Finset (Fin m)} {ls : List (SetClause (LinVar n p))}
    (h : IsTransSRCII A b I ls) :
    IsSRCII (subSysFormula A b I ∪ valFormula n p) ls := by
  induction h with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih => exact ih.resolvent l h₁ h₂ hl₁ hl₂
  | @transSymm I I' ls ls' c d _ hsub hsubseq _ hc hd ih ih' =>
    have hFsub : subSysFormula A b I' ∪ valFormula n p ⊆
        subSysFormula A b I ∪ valFormula n p :=
      Finset.union_subset_union_left (subSysFormula_mono A b hsub)
    have hsymV : (shiftRenaming d).mapClauseSet (valFormula n p) ⊆ valFormula n p :=
      (LiteralRenaming.isSymmetry_iff _ _).1 (isSymmetry_shiftRenaming_valFormula d)
    have hsym : (shiftRenaming d).mapClauseSet (subSysFormula A b I' ∪ valFormula n p) ⊆
        subSysFormula A b I ∪ valFormula n p := by
      rw [LiteralRenaming.mapClauseSet_union]
      refine Finset.union_subset ?_ (hsymV.trans Finset.subset_union_right)
      intro cl hcl
      obtain ⟨cl', hcl', rfl⟩ := ((shiftRenaming d).mem_mapClauseSet _ cl).1 hcl
      obtain ⟨i, hiI', hcl_i⟩ := (mem_subSysFormula A b I' cl').1 hcl'
      have hsym_i := (LiteralRenaming.isSymmetry_iff _ _).1 ((lemma_21 (A i) d (b i)).2 (hd i hiI'))
      exact Finset.mem_union_left _ ((mem_subSysFormula A b I _).2 ⟨i, hsub hiI',
        hsym_i (((shiftRenaming d).apply_mem_mapClauseSet _ _).2 hcl_i)⟩)
    exact ih.localSymm (shiftRenaming d) hFsub hsubseq ih' hc hsym

/-- Monotonicity of `IsTransSRCII` in the row subset `I`. -/
theorem IsTransSRCII.mono {m n p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin m) (Fin n) (ZMod p)} {b : Fin m → ZMod p}
    {I J : Finset (Fin m)} {ls : List (SetClause (LinVar n p))}
    (h : IsTransSRCII A b I ls) (hIJ : I ⊆ J) : IsTransSRCII A b J ls := by
  have hsub : subSysFormula A b I ∪ valFormula n p ⊆ subSysFormula A b J ∪ valFormula n p :=
    Finset.union_subset_union_left (subSysFormula_mono A b hIJ)
  induction h generalizing J with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih =>
    exact (ih hIJ hsub).resolvent l (h₁.imp (fun hm => hsub hm) id)
      (h₂.imp (fun hm => hsub hm) id) hl₁ hl₂
  | transSymm d _ hsubI hsubseq h' hc hd ih _ =>
    exact (ih hIJ hsub).transSymm d (hsubI.trans hIJ) hsubseq h' hc hd

/-- Composing a plain resolution derivation on top of an `IsTransSRCII` derivation. -/
theorem IsTransSRCII.comp_res {m n p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin m) (Fin n) (ZMod p)} {b : Fin m → ZMod p}
    {I : Finset (Fin m)} {B : ClauseSet (LinVar n p)}
    {ls₁ ls₂ : List (SetClause (LinVar n p))}
    (h₁ : IsTransSRCII A b I ls₁) (h₂ : IsResDerivation B ls₂)
    (hB : ∀ c ∈ B, c ∈ subSysFormula A b I ∪ valFormula n p ∨ c ∈ ls₁) :
    IsTransSRCII A b I (ls₂ ++ ls₁) := by
  induction h₂ with
  | nil => exact h₁
  | @resolvent ls' c₁ c₂ l _ hc₁ hc₂ hl₁ hl₂ ih =>
    have lift : ∀ c, (c ∈ B ∨ c ∈ ls') →
        (c ∈ subSysFormula A b I ∪ valFormula n p ∨ c ∈ ls' ++ ls₁) := by
      intro c hc
      rcases hc with hc | hc
      · rcases hB c hc with hA | hls
        · exact Or.inl hA
        · exact Or.inr (List.mem_append_right _ hls)
      · exact Or.inr (List.mem_append_left ls₁ hc)
    exact ih.resolvent l (lift c₁ hc₁) (lift c₂ hc₂) hl₁ hl₂

/-- Appending two `IsTransSRCII` derivations on the same row subset `I`. -/
theorem IsTransSRCII.append {m n p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin m) (Fin n) (ZMod p)} {b : Fin m → ZMod p}
    {I : Finset (Fin m)} {ls₁ ls₂ : List (SetClause (LinVar n p))}
    (h₁ : IsTransSRCII A b I ls₁) (h₂ : IsTransSRCII A b I ls₂) :
    IsTransSRCII A b I (ls₂ ++ ls₁) := by
  induction h₂ with
  | nil => exact h₁
  | resolvent l _ hc₁ hc₂ hl₁ hl₂ ih =>
    exact (ih h₁).resolvent l (hc₁.imp id (List.mem_append_left ls₁))
      (hc₂.imp id (List.mem_append_left ls₁)) hl₁ hl₂
  | transSymm d _ hsubI hsubseq h' hc hd ih _ =>
    have hsubseq' := hsubseq.append (List.nil_sublist ls₁)
    rw [List.append_nil] at hsubseq'
    exact (ih h₁).transSymm d hsubI hsubseq' h' hc hd

/-- Weak derivability via `IsTransSRCII` from rows `I` in at most `k` steps. -/
def TransSRCIIWeakIn {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (I : Finset (Fin m)) (k : ℕ) (H : ClauseSet (LinVar n p)) : Prop :=
  ∃ ls, IsTransSRCII A b I ls ∧ ls.length ≤ k ∧
    ∀ c ∈ H, ∃ c', (c' ∈ subSysFormula A b I ∪ valFormula n p ∨ c' ∈ ls) ∧ c' ⊆ c

/-- Characterization of `TransSRCIIWeakIn`. -/
theorem transSRCIIWeakIn_iff {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (I : Finset (Fin m)) (k : ℕ) (H : ClauseSet (LinVar n p)) :
    TransSRCIIWeakIn A b I k H ↔
      ∃ ls, IsTransSRCII A b I ls ∧ ls.length ≤ k ∧
        ∀ c ∈ H, ∃ c', (c' ∈ subSysFormula A b I ∪ valFormula n p ∨ c' ∈ ls) ∧ c' ⊆ c := by
  rfl

/-- `TransSRCIIWeakIn` yields `SRCIIDerivesWeakIn`. -/
theorem TransSRCIIWeakIn.toSRCIIDerivesWeakIn {m n p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin m) (Fin n) (ZMod p)} {b : Fin m → ZMod p}
    {I : Finset (Fin m)} {k : ℕ} {H : ClauseSet (LinVar n p)}
    (h : TransSRCIIWeakIn A b I k H) :
    SRCIIDerivesWeakIn (subSysFormula A b I ∪ valFormula n p) k H := by
  obtain ⟨ls, hls, hlen, hcov⟩ := h
  rw [srciiDerivesWeakIn_iff]
  refine ⟨(subSysFormula A b I ∪ valFormula n p) ∪ ls.toFinset, ?_, ?_⟩
  · rw [isSubsumedBy_iff]
    intro c hc
    obtain ⟨c', hc', hcsub⟩ := hcov c hc
    refine ⟨c', ?_, hcsub⟩
    rcases hc' with hA | hls'
    · exact Finset.mem_union_left _ hA
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 hls')
  · rw [srciiDerivesIn_iff]
    refine ⟨ls, hls.toSRCII, hlen, ?_⟩
    intro c hc
    rcases Finset.mem_union.1 hc with hA | hls'
    · exact Or.inl hA
    · exact Or.inr (List.mem_toFinset.1 hls')

/-! ### Core induction for Theorem 24 (parametrized by row-weight vector `w` and budget `B`) -/

/-- Helper: given a generator set subsumed by `ls` and `IsTransSRCII A b I ls`,
applying one `transSymm` step per clause `c ∈ H` derives clauses subsuming `H` in `|H|` extra
steps. -/
private theorem transSRCII_extend_by_symm {m n p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin m) (Fin n) (ZMod p)} {b : Fin m → ZMod p}
    {I : Finset (Fin m)} {ls : List (SetClause (LinVar n p))}
    (hls : IsTransSRCII A b I ls)
    (H : ClauseSet (LinVar n p))
    (hgen : ∀ c ∈ H, ∃ (g' : SetClause (LinVar n p)) (d' : Fin n → ZMod p),
      (g' ∈ subSysFormula A b I ∪ valFormula n p ∨ g' ∈ ls) ∧
      (∀ i ∈ I, A i ⬝ᵥ d' = 0) ∧
      (shiftRenaming d').mapClause g' ⊆ c) :
    ∃ ls_ext, IsTransSRCII A b I (ls_ext ++ ls) ∧ ls_ext.length ≤ H.card ∧
      ∀ c ∈ H, ∃ c', (c' ∈ subSysFormula A b I ∪ valFormula n p ∨ c' ∈ ls_ext ++ ls) ∧ c' ⊆ c := by
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨[], hls, le_rfl, fun _ hc => (Finset.notMem_empty _ hc).elim⟩
  | @insert c H' hcNot ih =>
    obtain ⟨ls_ext, hder, hlen, hcov⟩ := ih (fun x hx => hgen x (Finset.mem_insert_of_mem hx))
    obtain ⟨g', d', hg', hd', hsub⟩ := hgen c (Finset.mem_insert_self c H')
    have hsubseq : ls.Sublist (ls_ext ++ ls) := by simp
    refine ⟨(shiftRenaming d').mapClause g' :: ls_ext,
      hder.transSymm d' (Finset.Subset.refl I) hsubseq hls hg' hd', ?_, ?_⟩
    · rw [List.length_cons, Finset.card_insert_of_notMem hcNot]
      omega
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact ⟨(shiftRenaming d').mapClause g', Or.inr (List.mem_cons_self ..), hsub⟩
      · obtain ⟨c', hc', hcsub⟩ := hcov x hx'
        exact ⟨c', hc'.imp id (fun hm => List.mem_cons_of_mem _ hm), hcsub⟩

/-- Helper: pigeonhole choice of the two most common values `k₁ ≠ k₂` of a function `u` on a
nonempty finite set `I` taking at least two distinct values. -/
private theorem exists_two_most_common {m p : ℕ} [Fact p.Prime]
    (I : Finset (Fin m)) (u : Fin m → ZMod p)
    (hnonconst : ∀ k : ZMod p, ∃ i ∈ I, u i ≠ k) :
    ∃ k₁ k₂ : ZMod p, k₁ ≠ k₂ ∧
      1 ≤ (I.filter (fun i => u i = k₁)).card ∧
      1 ≤ (I.filter (fun i => u i = k₂)).card ∧
      I.card ≤ p * (I.filter (fun i => u i = k₁)).card ∧
      I.card - (I.filter (fun i => u i = k₁)).card ≤
        (p - 1) * (I.filter (fun i => u i = k₂)).card := by
  let cnt : ZMod p → ℕ := fun k => (I.filter (fun i => u i = k)).card
  have hsum_all : ∑ k : ZMod p, cnt k = I.card := by
    simpa [cnt] using (Finset.card_eq_sum_card_fiberwise (f := u) (s := I)
      (t := (Finset.univ : Finset (ZMod p))) (fun _ _ => Finset.mem_univ _)).symm
  obtain ⟨k₁, -, hk₁max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) cnt
    Finset.univ_nonempty
  have hk₁_bound : I.card ≤ p * cnt k₁ := by
    calc I.card = ∑ k : ZMod p, cnt k := hsum_all.symm
      _ ≤ ∑ _k : ZMod p, cnt k₁ := Finset.sum_le_sum fun k _ => hk₁max k (Finset.mem_univ k)
      _ = p * cnt k₁ := by simp [ZMod.card]
  have hne_rem : (Finset.univ.erase k₁ : Finset (ZMod p)).Nonempty := by
    obtain ⟨i, hi, hui⟩ := hnonconst k₁
    exact ⟨u i, Finset.mem_erase.2 ⟨hui, Finset.mem_univ _⟩⟩
  obtain ⟨k₂, hk₂mem, hk₂max⟩ := Finset.exists_max_image (Finset.univ.erase k₁) cnt hne_rem
  have hne12 : k₁ ≠ k₂ := (Finset.mem_erase.1 hk₂mem).1.symm
  have hsum_rem : ∑ k ∈ Finset.univ.erase k₁, cnt k = I.card - cnt k₁ := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) cnt (Finset.mem_univ k₁)
    omega
  have hk₂_bound : I.card - cnt k₁ ≤ (p - 1) * cnt k₂ := by
    calc I.card - cnt k₁ = ∑ k ∈ Finset.univ.erase k₁, cnt k := hsum_rem.symm
      _ ≤ ∑ _k ∈ Finset.univ.erase k₁, cnt k₂ := Finset.sum_le_sum fun k hk => hk₂max k hk
      _ = (p - 1) * cnt k₂ := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ k₁), ZMod.card]
  have hrem_pos : 0 < I.card - cnt k₁ := by
    obtain ⟨i, hi, hui⟩ := hnonconst k₁
    have hlt : cnt k₁ < I.card := by
      dsimp only [cnt]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
      have hmem : i ∈ I.filter (fun j => u j = k₁) := by rw [heq]; exact hi
      exact hui (Finset.mem_filter.1 hmem).2
    omega
  have hp1 : 0 < p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hk₂_pos : 1 ≤ cnt k₂ := by
    by_contra h0
    have hz : cnt k₂ = 0 := by omega
    rw [hz, mul_zero] at hk₂_bound
    omega
  have hk₁_pos : 1 ≤ cnt k₁ := by
    have hge : cnt k₂ ≤ cnt k₁ := hk₁max k₂ (Finset.mem_univ k₂)
    omega
  exact ⟨k₁, k₂, hne12, hk₁_pos, hk₂_pos, hk₁_bound, hk₂_bound⟩

/-- Unified weighted induction proving Theorem 24 under an abstract row-subset budget `B`:
- Step 1 condition: removing one row `i₀ ∈ I` decreases `B I` by at least
  `max 1 (p - 1) * (3 * p ^ |supp(A i₀)|)`,
- Step 2 condition: splitting `I` into `I₁, I₂` with `|I₁| = |I| - m₁`, `|I₂| = |I| - m₂`
  satisfies `B I₁ + B I₂ ≤ B I`. -/
private theorem transSRCII_weighted_ind {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (B : Finset (Fin m) → ℕ)
    (hB_step : ∀ (I : Finset (Fin m)) (i₀ : Fin m), i₀ ∈ I →
      B (I.erase i₀) + max 1 (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) ≤ B I)
    (hB_split : ∀ (I : Finset (Fin m)) (u : Fin m → ZMod p) (k₁ k₂ : ZMod p),
      k₁ ≠ k₂ →
      1 ≤ (I.filter (fun i => u i = k₁)).card →
      1 ≤ (I.filter (fun i => u i = k₂)).card →
      I.card ≤ p * (I.filter (fun i => u i = k₁)).card →
      I.card - (I.filter (fun i => u i = k₁)).card ≤
        (p - 1) * (I.filter (fun i => u i = k₂)).card →
      B (I.filter (fun i => u i ≠ k₁)) + B (I.filter (fun i => u i ≠ k₂)) ≤ B I) :
    ∀ (k : ℕ) (w : Fin m → ZMod p), (vecSupport w).card = k →
      ∀ H ⊆ rowFormula (w ᵥ* A) (w ⬝ᵥ b),
        TransSRCIIWeakIn A b (vecSupport w) (B (vecSupport w) + H.card) H := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hk H hH
    set I := vecSupport w
    set aSum := w ᵥ* A
    set bSum := w ⬝ᵥ b
    -- Base case `k = 0` (`I = ∅`)
    by_cases hk0 : k = 0
    · have hI0 : I = ∅ := Finset.card_eq_zero.1 (hk.trans hk0)
      have hw0 : w = 0 := by
        ext i
        by_contra hne
        have hi : i ∈ I := (mem_vecSupport w i).2 hne
        rw [hI0] at hi
        exact Finset.notMem_empty i hi
      have hH0 : H = ∅ := by
        have hF0 : rowFormula aSum bSum = ∅ := by simp [aSum, bSum, hw0]
        exact Finset.subset_empty.1 (hH.trans hF0.subset)
      refine ⟨[], .nil, Nat.zero_le _, ?_⟩
      intro c hc
      rw [hH0] at hc
      exact (Finset.notMem_empty c hc).elim
    -- Now `k ≥ 1`, so `I` is nonempty
    have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
    -- Case split: Case 1 (Symmetric sum) vs Case 2 (Composite)
    by_cases hCase1 : ∀ d : Fin n → ZMod p, aSum ⬝ᵥ d = 0 →
        ∃ d' : Fin n → ZMod p, (∀ i ∈ I, A i ⬝ᵥ d' = 0) ∧
          Matrix.diagonal aSum *ᵥ d' = Matrix.diagonal aSum *ᵥ d
    · -- **CASE 1: Symmetric sum**
      obtain ⟨i₀, hi₀⟩ := hIne
      have hwi₀ : w i₀ ≠ 0 := (mem_vecSupport w i₀).1 hi₀
      let w' : Fin m → ZMod p := Function.update w i₀ 0
      have hI' : vecSupport w' = I.erase i₀ := by
        ext i
        simp only [mem_vecSupport, w', Finset.mem_erase, I]
        by_cases hij : i = i₀
        · simp [hij]
        · simp [hij]
      have hk' : (vecSupport w').card = k - 1 := by
        rw [hI', Finset.card_erase_of_mem hi₀, hk]
      have hdecomp_a : aSum = (w' ᵥ* A) + w i₀ • A i₀ := by
        ext j
        simp only [aSum, Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self, zero_mul,
          zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
      have hdecomp_b : bSum = (w' ⬝ᵥ b) + w i₀ * b i₀ := by
        simp only [bSum, dotProduct, w']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self, zero_mul,
          zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
      have hrow_eq : rowFormula (w i₀ • A i₀) (w i₀ * b i₀) = rowFormula (A i₀) (b i₀) :=
        rowFormula_smul hwi₀ (A i₀) (b i₀)
      have hθ_le : (vanishingSet (w' ᵥ* A) (w i₀ • A i₀)).card ≤ (vecSupport (A i₀)).card := by
        have hsub := (vanishingSet_subset_inter (w' ᵥ* A) (w i₀ • A i₀)).trans
          Finset.inter_subset_right
        rw [vecSupport_smul hwi₀] at hsub
        exact Finset.card_le_card hsub
      -- Subcase `aSum = 0` and `bSum = 0`
      by_cases ha0 : aSum = 0
      · by_cases hb0 : bSum = 0
        · have hH0 : H = ∅ := by
            have hF0 : rowFormula aSum bSum = ∅ := by rw [ha0, hb0, rowFormula_zero_zero]
            exact Finset.subset_empty.1 (hH.trans hF0.subset)
          refine ⟨[], .nil, Nat.zero_le _, ?_⟩
          intro c hc
          rw [hH0] at hc
          exact (Finset.notMem_empty c hc).elim
        · -- `aSum = 0`, `bSum ≠ 0`: `F(aSum, bSum) = {∅}`
          have hmem_empty : (∅ : SetClause (LinVar n p)) ∈
              rowFormula ((w' ᵥ* A) + w i₀ • A i₀) ((w' ⬝ᵥ b) + w i₀ * b i₀) := by
            rw [← hdecomp_a, ← hdecomp_b, ha0, rowFormula_zero_ne hb0]
            exact Finset.mem_singleton_self ∅
          obtain ⟨H₁, hH₁sub, hH₁card, hweak2⟩ :=
            theorem_20_subset (w' ᵥ* A) (w i₀ • A i₀) (w' ⬝ᵥ b) (w i₀ * b i₀) hmem_empty
          obtain ⟨B', hB'sub, hB'der⟩ := (resDerivesWeakIn_iff _ _ _).1 hweak2
          obtain ⟨ls₂, hls₂, hlen₂, hcov₂⟩ := (resDerivesIn_iff _ _ _).1 hB'der
          have hemptyB' : (∅ : SetClause (LinVar n p)) ∈ B' :=
            (isSubsumedBy_singleton_empty B').1 hB'sub
          obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := ih (k - 1) (by omega) w' hk' H₁ hH₁sub
          have hsub_all : IsSubsumedBy (H₁ ∪ rowFormula (w i₀ • A i₀) (w i₀ * b i₀) ∪
              valFormula n p) ((subSysFormula A b I ∪ valFormula n p) ∪ ls₁.toFinset) := by
            rw [isSubsumedBy_iff]
            intro c hc
            rcases Finset.mem_union.1 hc with hc12 | hV
            · rcases Finset.mem_union.1 hc12 with hH1 | hrow
              · obtain ⟨c', hc', hcsub⟩ := hcov₁ c hH1
                refine ⟨c', ?_, hcsub⟩
                rcases hc' with hA' | hls'
                · refine Finset.mem_union_left _ ?_
                  rcases Finset.mem_union.1 hA' with hS' | hV'
                  · exact Finset.mem_union_left _ (subSysFormula_mono A b
                      (hI' ▸ Finset.erase_subset i₀ I) hS')
                  · exact Finset.mem_union_right _ hV'
                · exact Finset.mem_union_right _ (List.mem_toFinset.2 hls')
              · rw [hrow_eq] at hrow
                exact ⟨c, Finset.mem_union_left _ (Finset.mem_union_left _
                  ((mem_subSysFormula A b I c).2 ⟨i₀, hi₀, hrow⟩)), Finset.Subset.refl c⟩
            · exact ⟨c, Finset.mem_union_left _ (Finset.mem_union_right _ hV),
                Finset.Subset.refl c⟩
          obtain ⟨ls₂', hls₂', hlen₂', hlift⟩ := isResDerivation_lift_subsumed hls₂ hsub_all
          have hls₁_I : IsTransSRCII A b I ls₁ :=
            hls₁.mono (hI' ▸ Finset.erase_subset i₀ I)
          have hcomb : IsTransSRCII A b I (ls₂' ++ ls₁) :=
            hls₁_I.comp_res hls₂' (fun c hc => by
              rcases Finset.mem_union.1 hc with hA | hls'
              · exact Or.inl hA
              · exact Or.inr (List.mem_toFinset.1 hls'))
          obtain ⟨c₀, hc₀, hc₀sub⟩ := hlift ∅ (hcov₂ ∅ hemptyB')
          have hc₀eq : c₀ = ∅ := Finset.subset_empty.1 hc₀sub
          subst hc₀eq
          have hpow_le : p ^ (vanishingSet (w' ᵥ* A) (w i₀ • A i₀)).card ≤
              p ^ (vecSupport (A i₀)).card :=
            Nat.pow_le_pow_right (Fact.out : p.Prime).pos hθ_le
          have hbudget : B (I.erase i₀) + H₁.card +
              2 * (p ^ (vanishingSet (w' ᵥ* A) (w i₀ • A i₀)).card - 1) ≤ B I := by
            have hstep := hB_step I i₀ hi₀
            have hmax1 : 1 ≤ max 1 (p - 1) := le_max_left _ _
            have h3 : 3 * p ^ (vecSupport (A i₀)).card ≤
                max 1 (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          refine ⟨ls₂' ++ ls₁, hcomb, ?_, ?_⟩
          · rw [List.length_append]
            rw [hI'] at hlen₁
            omega
          · intro c hc
            refine ⟨∅, ?_, Finset.empty_subset c⟩
            rcases hc₀ with hA | hls2
            · rcases Finset.mem_union.1 hA with hA' | hls1
              · exact Or.inl hA'
              · exact Or.inr (List.mem_append_right _ (List.mem_toFinset.1 hls1))
            · exact Or.inr (List.mem_append_left _ hls2)
      · -- Subcase `aSum ≠ 0`: pick generator set of size `p - 1`
        have ha_ex : ∃ j₀ : Fin n, aSum j₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact ha0 (funext hall)
        obtain ⟨j₀, hj₀⟩ := ha_ex
        let z : ZMod p → Fin n → ZMod p := fun r => Pi.single j₀ (r * (aSum j₀)⁻¹)
        have hz_dot : ∀ r : ZMod p, aSum ⬝ᵥ z r = r := by
          intro r
          simp only [z, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [← mul_assoc, mul_comm (aSum j₀), mul_assoc, mul_inv_cancel₀ hj₀, mul_one]
        have hz_supp : ∀ r : ZMod p, vecSupport (z r) ⊆ vecSupport aSum := by
          intro r j hj
          rw [mem_vecSupport] at hj ⊢
          have hjj : j = j₀ := by
            by_contra hne
            exact hj (by simp [z, Pi.single_eq_of_ne hne])
          exact hjj ▸ hj₀
        let Rset : Finset (ZMod p) := Finset.univ.erase bSum
        have hRcard : Rset.card = p - 1 := by
          simp [Rset, ZMod.card]
        -- Derive each generator `rowClause aSum (z r)` for `r ≠ bSum` using Theorem 20
        have hgen_each : ∀ r ∈ Rset,
            ∃ H₁ ⊆ rowFormula (w' ᵥ* A) (w' ⬝ᵥ b),
              H₁.card ≤ p ^ (vecSupport (A i₀)).card ∧
              ResDerivesWeakIn (H₁ ∪ rowFormula (A i₀) (b i₀) ∪ valFormula n p)
                (2 * p ^ (vecSupport (A i₀)).card) {rowClause aSum (z r)} := by
          intro r hr
          have hrne : r ≠ bSum := (Finset.mem_erase.1 hr).1
          have hmem_r : rowClause aSum (z r) ∈
              rowFormula ((w' ᵥ* A) + w i₀ • A i₀) ((w' ⬝ᵥ b) + w i₀ * b i₀) := by
            rw [← hdecomp_a, ← hdecomp_b, mem_rowFormula]
            exact ⟨z r, (mem_unsatVectors _ _ _).2 ⟨by rw [hz_dot r]; exact hrne, hz_supp r⟩, rfl⟩
          obtain ⟨H₁, hH₁sub, hH₁card, hweak_r⟩ :=
            theorem_20_subset (w' ᵥ* A) (w i₀ • A i₀) (w' ⬝ᵥ b) (w i₀ * b i₀) hmem_r
          obtain ⟨B', hB'sub, hB'der⟩ := (resDerivesWeakIn_iff _ _ _).1 hweak_r
          rw [hrow_eq] at hB'der
          have hpow_le : p ^ (vanishingSet (w' ᵥ* A) (w i₀ • A i₀)).card ≤
              p ^ (vecSupport (A i₀)).card :=
            Nat.pow_le_pow_right (Fact.out : p.Prime).pos hθ_le
          refine ⟨H₁, hH₁sub, hH₁card.trans hpow_le, ?_⟩
          rw [resDerivesWeakIn_iff]
          exact ⟨B', hB'sub, hB'der.mono_steps (by omega)⟩
        choose H1_of hH1_sub hH1_card hder_of using hgen_each
        let H_all : ClauseSet (LinVar n p) := Rset.attach.biUnion fun r => H1_of r.1 r.2
        have hH_all_sub : H_all ⊆ rowFormula (w' ᵥ* A) (w' ⬝ᵥ b) := by
          intro c hc
          obtain ⟨⟨r, hr⟩, -, hcr⟩ := Finset.mem_biUnion.1 hc
          exact hH1_sub r hr hcr
        have hH_all_card : H_all.card ≤ (p - 1) * p ^ (vecSupport (A i₀)).card := by
          calc H_all.card ≤ ∑ r ∈ Rset.attach, (H1_of r.1 r.2).card := Finset.card_biUnion_le
            _ ≤ ∑ _r ∈ Rset.attach, p ^ (vecSupport (A i₀)).card :=
              Finset.sum_le_sum fun r _ => hH1_card r.1 r.2
            _ = (p - 1) * p ^ (vecSupport (A i₀)).card := by
              rw [Finset.sum_const, Finset.card_attach, hRcard, smul_eq_mul]
        -- Apply IH to `w'` and `H_all`
        obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := ih (k - 1) (by omega) w' hk' H_all hH_all_sub
        have hls₁_I : IsTransSRCII A b I ls₁ := hls₁.mono (hI' ▸ Finset.erase_subset i₀ I)
        -- Lift each plain resolution derivation for `r ∈ Rset` onto `(subSysFormula A b I ∪ V)`
        have hstep_r : ∀ r ∈ Rset,
            ∃ ls_r, IsResDerivation ((subSysFormula A b I ∪ valFormula n p) ∪ ls₁.toFinset) ls_r ∧
              ls_r.length ≤ 2 * p ^ (vecSupport (A i₀)).card ∧
              ∃ g', (g' ∈ (subSysFormula A b I ∪ valFormula n p) ∪ ls₁.toFinset ∨ g' ∈ ls_r) ∧
                g' ⊆ rowClause aSum (z r) := by
          intro r hr
          obtain ⟨B', hB'sub, hB'der⟩ := (resDerivesWeakIn_iff _ _ _).1 (hder_of r hr)
          obtain ⟨ls_r, hls_r, hlen_r, hcov_r⟩ := (resDerivesIn_iff _ _ _).1 hB'der
          have hsub_r : IsSubsumedBy (H1_of r hr ∪ rowFormula (A i₀) (b i₀) ∪ valFormula n p)
              ((subSysFormula A b I ∪ valFormula n p) ∪ ls₁.toFinset) := by
            rw [isSubsumedBy_iff]
            intro c hc
            rcases Finset.mem_union.1 hc with hc12 | hV
            · rcases Finset.mem_union.1 hc12 with hH1 | hrow
              · have hcAll : c ∈ H_all :=
                  Finset.mem_biUnion.2 ⟨⟨r, hr⟩, Finset.mem_attach Rset ⟨r, hr⟩, hH1⟩
                obtain ⟨c', hc', hcsub⟩ := hcov₁ c hcAll
                refine ⟨c', ?_, hcsub⟩
                rcases hc' with hA' | hls'
                · refine Finset.mem_union_left _ ?_
                  rcases Finset.mem_union.1 hA' with hS' | hV'
                  · exact Finset.mem_union_left _ (subSysFormula_mono A b
                      (hI' ▸ Finset.erase_subset i₀ I) hS')
                  · exact Finset.mem_union_right _ hV'
                · exact Finset.mem_union_right _ (List.mem_toFinset.2 hls')
              · exact ⟨c, Finset.mem_union_left _ (Finset.mem_union_left _
                  ((mem_subSysFormula A b I c).2 ⟨i₀, hi₀, hrow⟩)), Finset.Subset.refl c⟩
            · exact ⟨c, Finset.mem_union_left _ (Finset.mem_union_right _ hV),
                Finset.Subset.refl c⟩
          obtain ⟨ls_r', hls_r', hlen_r', hlift⟩ := isResDerivation_lift_subsumed hls_r hsub_r
          obtain ⟨b₀, hb₀B', hb₀sub⟩ :=
            (isSubsumedBy_iff _ _).1 hB'sub _ (Finset.mem_singleton_self _)
          obtain ⟨g', hg', hg'sub⟩ := hlift b₀ (hcov_r b₀ hb₀B')
          exact ⟨ls_r', hls_r', hlen_r'.trans hlen_r, g', hg', hg'sub.trans hb₀sub⟩
        choose ls_of hls_of hlen_of hg_of using hstep_r
        -- Concatenate `ls_of r` over `r ∈ Rset`
        have hconcat : ∀ (S : Finset (ZMod p)), S ⊆ Rset →
            ∃ lsS, IsResDerivation ((subSysFormula A b I ∪ valFormula n p) ∪ ls₁.toFinset) lsS ∧
              lsS.length ≤ S.card * (2 * p ^ (vecSupport (A i₀)).card) ∧
              ∀ r (hr : r ∈ S), ∃ g',
                (g' ∈ (subSysFormula A b I ∪ valFormula n p) ∪ ls₁.toFinset ∨ g' ∈ lsS) ∧
                g' ⊆ rowClause aSum (z r) := by
          intro S hS
          induction S using Finset.induction_on with
          | empty =>
            exact ⟨[], .nil, by simp, fun _ hr => (Finset.notMem_empty _ hr).elim⟩
          | @insert r S hrNot ihS =>
            have hrR : r ∈ Rset := hS (Finset.mem_insert_self r S)
            obtain ⟨lsS, hlsS, hlenS, hcovS⟩ := ihS ((Finset.subset_insert r S).trans hS)
            refine ⟨ls_of r hrR ++ lsS, hlsS.append (hls_of r hrR), ?_, ?_⟩
            · rw [List.length_append, Finset.card_insert_of_notMem hrNot, add_mul, one_mul]
              have := hlen_of r hrR
              omega
            · intro r' hr'
              rcases Finset.mem_insert.1 hr' with rfl | hrS
              · obtain ⟨g', hg', hgsub⟩ := hg_of r' hrR
                exact ⟨g', hg'.imp id (List.mem_append_left lsS), hgsub⟩
              · obtain ⟨g', hg', hgsub⟩ := hcovS r' hrS
                exact ⟨g', hg'.imp id (List.mem_append_right (ls_of r hrR)), hgsub⟩
        obtain ⟨ls₂, hls₂, hlen₂, hcovG⟩ := hconcat Rset (Finset.Subset.refl Rset)
        have hderG : IsTransSRCII A b I (ls₂ ++ ls₁) :=
          hls₁_I.comp_res hls₂ (fun c hc => by
            rcases Finset.mem_union.1 hc with hA | hls'
            · exact Or.inl hA
            · exact Or.inr (List.mem_toFinset.1 hls'))
        -- Now generate `H` via `transSRCII_extend_by_symm`
        have hgenH : ∀ c ∈ H, ∃ (g' : SetClause (LinVar n p)) (d' : Fin n → ZMod p),
            (g' ∈ subSysFormula A b I ∪ valFormula n p ∨ g' ∈ ls₂ ++ ls₁) ∧
            (∀ i ∈ I, A i ⬝ᵥ d' = 0) ∧
            (shiftRenaming d').mapClause g' ⊆ c := by
          intro c hcH
          obtain ⟨x, hxP, rfl⟩ := (mem_rowFormula _ _ _).1 (hH hcH)
          have hxne : aSum ⬝ᵥ x ≠ bSum := ((mem_unsatVectors _ _ _).1 hxP).1
          set r : ZMod p := aSum ⬝ᵥ x
          have hrR : r ∈ Rset := Finset.mem_erase.2 ⟨hxne, Finset.mem_univ r⟩
          obtain ⟨g', hg', hg'sub⟩ := hcovG r hrR
          let d : Fin n → ZMod p := x - z r
          have had : aSum ⬝ᵥ d = 0 := by
            simp only [d, dotProduct_sub, hz_dot r, r, sub_self]
          obtain ⟨d', hd'I, hdiag⟩ := hCase1 d had
          have hmap_eq : (shiftRenaming d').mapClause (rowClause aSum (z r)) =
              rowClause aSum x := by
            have hagree : ∀ j : Fin n, aSum j ≠ 0 → d' j = d j := by
              intro j hj
              have hmul : aSum j * d' j = aSum j * d j := by
                simpa [Matrix.mulVec_diagonal] using congrFun hdiag j
              exact mul_left_cancel₀ hj hmul
            rw [shiftRenaming_mapClause_rowClause]
            ext l
            simp only [mem_rowClause, mem_vecSupport, Pi.add_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩
              exact ⟨j, hj, by simp [hagree j hj, d]⟩
            · rintro ⟨j, hj, rfl⟩
              exact ⟨j, hj, by simp [hagree j hj, d]⟩
          refine ⟨g', d', ?_, hd'I, ?_⟩
          · rcases hg' with hA | hls2
            · rcases Finset.mem_union.1 hA with hA' | hls1
              · exact Or.inl hA'
              · exact Or.inr (List.mem_append_right _ (List.mem_toFinset.1 hls1))
            · exact Or.inr (List.mem_append_left _ hls2)
          · rw [← hmap_eq]
            exact (shiftRenaming d').mapClause_mono hg'sub
        obtain ⟨ls_ext, hder_final, hlen_ext, hcov_final⟩ :=
          transSRCII_extend_by_symm hderG H hgenH
        refine ⟨ls_ext ++ (ls₂ ++ ls₁), hder_final, ?_, hcov_final⟩
        rw [List.length_append, List.length_append, hI'] at *
        have hstep := hB_step I i₀ hi₀
        have hmaxp : p - 1 ≤ max 1 (p - 1) := le_max_right _ _
        have hmul : (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) ≤
            max 1 (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) :=
          Nat.mul_le_mul_right _ hmaxp
        rw [hRcard] at hlen₂
        have hlin : H_all.card + (p - 1) * (2 * p ^ (vecSupport (A i₀)).card) ≤
            (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) := by
          calc H_all.card + (p - 1) * (2 * p ^ (vecSupport (A i₀)).card)
              ≤ (p - 1) * p ^ (vecSupport (A i₀)).card +
                (p - 1) * (2 * p ^ (vecSupport (A i₀)).card) := Nat.add_le_add_right hH_all_card _
            _ = (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) := by ring
        omega
    · -- **CASE 2: Composite**
      push Not at hCase1
      obtain ⟨d, had, hnosol⟩ := hCase1
      -- Combine `A_I d' = 0` and `diag(aSum) d' = diag(aSum) d` into one linear system
      let idxEquiv : Fin (I.card + n) ≃ ({ i : Fin m // i ∈ I } ⊕ Fin n) :=
        finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm (Equiv.refl (Fin n)))
      let M : Matrix (Fin (I.card + n)) (Fin n) (ZMod p) :=
        Matrix.of fun r =>
          match idxEquiv r with
          | .inl i => A i.1
          | .inr j => Matrix.diagonal aSum j
      let rhs : Fin (I.card + n) → ZMod p :=
        fun r =>
          match idxEquiv r with
          | .inl _ => 0
          | .inr j => (Matrix.diagonal aSum *ᵥ d) j
      have hM_unsat : ¬ ∃ d' : Fin n → ZMod p, M *ᵥ d' = rhs := by
        rintro ⟨d', hd'⟩
        refine hnosol d' ?_ ?_
        · intro i hi
          have heq := congrFun hd' (idxEquiv.symm (.inl ⟨i, hi⟩))
          simpa [M, rhs, Matrix.mulVec] using heq
        · ext j
          have heq := congrFun hd' (idxEquiv.symm (.inr j))
          simpa [M, rhs, Matrix.mulVec] using heq
      obtain ⟨vw, hvwM, hvw_rhs⟩ := lemma_16 M rhs hM_unsat
      let vI : Fin m → ZMod p := fun i =>
        if hi : i ∈ I then vw (idxEquiv.symm (.inl ⟨i, hi⟩)) else 0
      let wDiag : Fin n → ZMod p := fun j => vw (idxEquiv.symm (.inr j))
      have hvA_eq : vI ᵥ* A = -(wDiag ᵥ* Matrix.diagonal aSum) := by
        ext j
        have h0 : (vw ᵥ* M) j = 0 := congrFun hvwM j
        simp only [Matrix.vecMul, dotProduct] at h0
        have hsum : ∑ r : Fin (I.card + n), vw r * M r j =
            (∑ i ∈ I, vI i * A i j) + ∑ j' : Fin n, wDiag j' * Matrix.diagonal aSum j' j := by
          rw [← Equiv.sum_comp idxEquiv.symm, Fintype.sum_sum_type]
          congr 1
          · rw [← Finset.sum_coe_sort I]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [M, vI, i.2]
          · refine Finset.sum_congr rfl fun j' _ => ?_
            simp [M, wDiag]
        have hvI_sum : (vI ᵥ* A) j = ∑ i ∈ I, vI i * A i j := by
          simp only [Matrix.vecMul, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ I)]
          intro i _ hi
          simp [vI, hi]
        rw [hsum] at h0
        rw [hvI_sum]
        simp only [Pi.neg_apply, Matrix.vecMul, dotProduct]
        exact eq_neg_of_add_eq_zero_left h0
      have hvAd_ne : (vI ᵥ* A) ⬝ᵥ d ≠ 0 := by
        have hw_rhs : wDiag ⬝ᵥ (Matrix.diagonal aSum *ᵥ d) = 1 := by
          have h1 : vw ⬝ᵥ rhs = 1 := hvw_rhs
          simp only [dotProduct] at h1 ⊢
          rw [← Equiv.sum_comp idxEquiv.symm, Fintype.sum_sum_type] at h1
          have hleft : ∑ i : { i : Fin m // i ∈ I },
              vw (idxEquiv.symm (.inl i)) * rhs (idxEquiv.symm (.inl i)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [rhs]
          rw [hleft, zero_add] at h1
          simpa [wDiag, rhs] using h1
        have hdiag_dot : (wDiag ᵥ* Matrix.diagonal aSum) ⬝ᵥ d =
            wDiag ⬝ᵥ (Matrix.diagonal aSum *ᵥ d) := by
          simp [Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, dotProduct, mul_assoc]
        rw [hvA_eq, neg_dotProduct, hdiag_dot, hw_rhs]
        exact neg_ne_zero.2 one_ne_zero
      -- Define `u i = vI i * (w i)⁻¹` on `I`
      let u : Fin m → ZMod p := fun i => vI i * (w i)⁻¹
      have hu_nonconst : ∀ r : ZMod p, ∃ i ∈ I, u i ≠ r := by
        intro r
        by_contra hall
        push Not at hall
        have hv_eq : vI = r • w := by
          ext i
          by_cases hi : i ∈ I
          · have hwi : w i ≠ 0 := (mem_vecSupport w i).1 hi
            have hui : vI i * (w i)⁻¹ = r := hall i hi
            calc vI i = vI i * (w i)⁻¹ * w i := by rw [mul_assoc, inv_mul_cancel₀ hwi, mul_one]
              _ = r * w i := by rw [hui]
          · have hwi : w i = 0 := not_not.1 (fun h => hi ((mem_vecSupport w i).2 h))
            simp [vI, hi, hwi]
        apply hvAd_ne
        rw [hv_eq, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul, had, mul_zero]
      obtain ⟨k₁, k₂, hne12, hm₁_pos, hm₂_pos, hm₁_ge, hm₂_ge⟩ :=
        exists_two_most_common I u hu_nonconst
      -- Define `w₁` and `w₂`
      let w₁ : Fin m → ZMod p := fun i => if i ∈ I then (u i - k₁) * w i else 0
      let w₂ : Fin m → ZMod p := fun i => if i ∈ I then (k₂ - u i) * w i else 0
      have hsupp1 : vecSupport w₁ = I.filter (fun i => u i ≠ k₁) := by
        ext i
        simp only [mem_vecSupport, w₁, Finset.mem_filter]
        by_cases hi : i ∈ I
        · have hwi : w i ≠ 0 := (mem_vecSupport w i).1 hi
          simp [hi, hwi, sub_ne_zero]
        · simp [hi]
      have hsupp2 : vecSupport w₂ = I.filter (fun i => u i ≠ k₂) := by
        ext i
        simp only [mem_vecSupport, w₂, Finset.mem_filter]
        by_cases hi : i ∈ I
        · have hwi : w i ≠ 0 := (mem_vecSupport w i).1 hi
          simp only [hi, ↓reduceIte, mul_ne_zero_iff, sub_ne_zero, true_and]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hwi⟩⟩
        · simp [hi]
      have hcard1_lt : (vecSupport w₁).card < k := by
        rw [hsupp1, card_filter_ne_eq, ← hk]
        omega
      have hcard2_lt : (vecSupport w₂).card < k := by
        rw [hsupp2, card_filter_ne_eq, ← hk]
        omega
      have hw12_sum : w₁ + w₂ = (k₂ - k₁) • w := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂]
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceIte]
          ring
        · have hwi : w i = 0 := not_not.1 (fun h => hi ((mem_vecSupport w i).2 h))
          simp [hi, hwi]
      have hw1_vecMul : w₁ ᵥ* A = vI ᵥ* A - k₁ • aSum := by
        have hw1_eq : w₁ = vI - k₁ • w := by
          ext i
          simp only [w₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u]
          by_cases hi : i ∈ I
          · have hwi : w i ≠ 0 := (mem_vecSupport w i).1 hi
            simp only [hi, ↓reduceIte, sub_mul, mul_assoc, inv_mul_cancel₀ hwi, mul_one]
          · have hwi : w i = 0 := not_not.1 (fun h => hi ((mem_vecSupport w i).2 h))
            simp [vI, hi, hwi]
        rw [hw1_eq, Matrix.sub_vecMul, Matrix.smul_vecMul]
      have hvan_empty : vanishingSet (w₁ ᵥ* A) (w₂ ᵥ* A) = ∅ := by
        ext j
        simp only [Finset.notMem_empty, iff_false]
        intro hj
        have hj1 : (w₁ ᵥ* A) j ≠ 0 :=
          (mem_vecSupport _ j).1 (Finset.mem_inter.1 (vanishingSet_subset_inter _ _ hj)).1
        have hsum0 : (w₁ ᵥ* A + w₂ ᵥ* A) j = 0 := ((mem_vanishingSet _ _ j).1 hj).2
        rw [← Matrix.add_vecMul, hw12_sum, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul] at hsum0
        have haSumj : aSum j = 0 := (mul_eq_zero.1 hsum0).resolve_left (sub_ne_zero.2 hne12.symm)
        have hvAj : (vI ᵥ* A) j = 0 := by
          rw [hvA_eq, Pi.neg_apply, Matrix.vecMul_diagonal, haSumj, mul_zero, neg_zero]
        apply hj1
        rw [hw1_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvAj, haSumj, mul_zero, sub_self]
      have hsubsum : IsSubsumedBy (rowFormula aSum bSum)
          (rowFormula (w₁ ᵥ* A) (w₁ ⬝ᵥ b) ∪ rowFormula (w₂ ᵥ* A) (w₂ ⬝ᵥ b)) := by
        have hscale : rowFormula aSum bSum =
            rowFormula ((w₁ ᵥ* A) + (w₂ ᵥ* A)) ((w₁ ⬝ᵥ b) + (w₂ ⬝ᵥ b)) := by
          rw [← Matrix.add_vecMul, ← add_dotProduct, hw12_sum, Matrix.smul_vecMul,
            smul_dotProduct, smul_eq_mul]
          exact (rowFormula_smul (sub_ne_zero.2 hne12.symm) aSum bSum).symm
        rw [hscale]
        exact isSubsumedBy_rowFormula_add_of_vanishingSet_empty _ _ hvan_empty
      -- Partition `H` into `H₁, H₂` and pick subsuming sets in `F(w₁ A, w₁ b)` and `F(w₂ A, w₂ b)`
      let H₁ : ClauseSet (LinVar n p) := H.filter fun c =>
        ∃ c' ∈ rowFormula (w₁ ᵥ* A) (w₁ ⬝ᵥ b), c' ⊆ c
      let H₂ : ClauseSet (LinVar n p) := H \ H₁
      have hH₁_ex : ∀ c ∈ H₁, ∃ c' ∈ rowFormula (w₁ ᵥ* A) (w₁ ⬝ᵥ b), c' ⊆ c :=
        fun c hc => (Finset.mem_filter.1 hc).2
      have hH₂_ex : ∀ c ∈ H₂, ∃ c' ∈ rowFormula (w₂ ᵥ* A) (w₂ ⬝ᵥ b), c' ⊆ c := by
        intro c hc
        have hcH : c ∈ H := (Finset.mem_sdiff.1 hc).1
        have hnot1 : ¬ ∃ c' ∈ rowFormula (w₁ ᵥ* A) (w₁ ⬝ᵥ b), c' ⊆ c :=
          fun h => (Finset.mem_sdiff.1 hc).2 (Finset.mem_filter.2 ⟨hcH, h⟩)
        obtain ⟨c', hc'u, hc'sub⟩ := (isSubsumedBy_iff _ _).1 hsubsum c (hH hcH)
        rcases Finset.mem_union.1 hc'u with h1 | h2
        · exact (hnot1 ⟨c', h1, hc'sub⟩).elim
        · exact ⟨c', h2, hc'sub⟩
      classical
      let pick1 : SetClause (LinVar n p) → SetClause (LinVar n p) :=
        fun c => if h : c ∈ H₁ then Classical.choose (hH₁_ex c h) else ∅
      let pick2 : SetClause (LinVar n p) → SetClause (LinVar n p) :=
        fun c => if h : c ∈ H₂ then Classical.choose (hH₂_ex c h) else ∅
      let H₁' : ClauseSet (LinVar n p) := H₁.image pick1
      let H₂' : ClauseSet (LinVar n p) := H₂.image pick2
      have hH₁'sub : H₁' ⊆ rowFormula (w₁ ᵥ* A) (w₁ ⬝ᵥ b) := by
        intro c' hc'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
        simp only [pick1, dite_eq_left hc]
        exact (Classical.choose_spec (hH₁_ex c hc)).1
      have hH₂'sub : H₂' ⊆ rowFormula (w₂ ᵥ* A) (w₂ ⬝ᵥ b) := by
        intro c' hc'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
        simp only [pick2, dite_eq_left hc]
        exact (Classical.choose_spec (hH₂_ex c hc)).1
      obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := ih (vecSupport w₁).card hcard1_lt w₁ rfl H₁' hH₁'sub
      obtain ⟨ls₂, hls₂, hlen₂, hcov₂⟩ := ih (vecSupport w₂).card hcard2_lt w₂ rfl H₂' hH₂'sub
      have hI1sub : vecSupport w₁ ⊆ I := hsupp1 ▸ Finset.filter_subset _ _
      have hI2sub : vecSupport w₂ ⊆ I := hsupp2 ▸ Finset.filter_subset _ _
      have hcomb : IsTransSRCII A b I (ls₂ ++ ls₁) :=
        (hls₁.mono hI1sub).append (hls₂.mono hI2sub)
      refine ⟨ls₂ ++ ls₁, hcomb, ?_, ?_⟩
      · rw [List.length_append]
        have hBsplit := hB_split I u k₁ k₂ hne12 hm₁_pos hm₂_pos hm₁_ge hm₂_ge
        rw [← hsupp1, ← hsupp2] at hBsplit
        have hcard12 : H₁.card + H₂.card = H.card := by
          have hsubH : H₁ ⊆ H := Finset.filter_subset _ _
          have hsd : H₂.card + H₁.card = H.card := Finset.card_sdiff_add_card_eq_card hsubH
          omega
        have hc1 : H₁'.card ≤ H₁.card := Finset.card_image_le
        have hc2 : H₂'.card ≤ H₂.card := Finset.card_image_le
        omega
      · intro c hcH
        by_cases hc1 : c ∈ H₁
        · have hmem1 : pick1 c ∈ H₁' := Finset.mem_image_of_mem _ hc1
          have hpsub : pick1 c ⊆ c := by
            simp only [pick1, dite_eq_left hc1]
            exact (Classical.choose_spec (hH₁_ex c hc1)).2
          obtain ⟨c', hc', hc'sub⟩ := hcov₁ (pick1 c) hmem1
          refine ⟨c', ?_, hc'sub.trans hpsub⟩
          rcases hc' with hA1 | hls1
          · exact Or.inl (Finset.union_subset_union_left (subSysFormula_mono A b hI1sub) hA1)
          · exact Or.inr (List.mem_append_right ls₂ hls1)
        · have hc2 : c ∈ H₂ := Finset.mem_sdiff.2 ⟨hcH, hc1⟩
          have hmem2 : pick2 c ∈ H₂' := Finset.mem_image_of_mem _ hc2
          have hpsub : pick2 c ⊆ c := by
            simp only [pick2, dite_eq_left hc2]
            exact (Classical.choose_spec (hH₂_ex c hc2)).2
          obtain ⟨c', hc', hc'sub⟩ := hcov₂ (pick2 c) hmem2
          refine ⟨c', ?_, hc'sub.trans hpsub⟩
          rcases hc' with hA2 | hls2
          · exact Or.inl (Finset.union_subset_union_left (subSysFormula_mono A b hI2sub) hA2)
          · exact Or.inr (List.mem_append_left ls₁ hls2)

/-! ### Uniform bounded-width budget helpers -/

private noncomputable def srciiUniformBudget {m : ℕ} (p L : ℕ) (I : Finset (Fin m)) : ℕ :=
  Nat.floor (3 * (p ^ (L + 1) : ℝ) * (I.card : ℝ) ^ srciiExponent p)

private theorem srciiUniformBudget_step {m n p L : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p))
    (hwidth : ∀ i : Fin m, (vecSupport (A i)).card ≤ L)
    (I : Finset (Fin m)) (i₀ : Fin m) (hi₀ : i₀ ∈ I) :
    srciiUniformBudget p L (I.erase i₀) +
        max 1 (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) ≤
      srciiUniformBudget p L I := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlam : 1 ≤ srciiExponent p := one_le_srciiExponent hp2
  have hcard_pos : 1 ≤ I.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  have hmax_le : max 1 (p - 1) ≤ p := max_le (by omega) (by omega)
  have hpow_le : p ^ (vecSupport (A i₀)).card ≤ p ^ L :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hwidth i₀)
  have hterm : max 1 (p - 1) * (3 * p ^ (vecSupport (A i₀)).card) ≤ 3 * p ^ (L + 1) := by
    calc max 1 (p - 1) * (3 * p ^ (vecSupport (A i₀)).card)
        ≤ p * (3 * p ^ L) := Nat.mul_le_mul hmax_le (Nat.mul_le_mul_left 3 hpow_le)
      _ = 3 * p ^ (L + 1) := by rw [pow_succ']; ring
  have hreal : 3 * (p ^ (L + 1) : ℝ) * ((I.erase i₀).card : ℝ) ^ srciiExponent p +
      ((3 * p ^ (L + 1) : ℕ) : ℝ) ≤
      3 * (p ^ (L + 1) : ℝ) * (I.card : ℝ) ^ srciiExponent p := by
    rw [Finset.card_erase_of_mem hi₀, Nat.cast_mul, Nat.cast_pow]
    have hsup := rpow_pred_add_one_le hcard_pos hlam
    have hcoeff : (0 : ℝ) ≤ 3 * (p : ℝ) ^ (L + 1) := by positivity
    calc 3 * (p : ℝ) ^ (L + 1) * ((I.card - 1 : ℕ) : ℝ) ^ srciiExponent p +
          (3 : ℝ) * (p : ℝ) ^ (L + 1)
        = 3 * (p : ℝ) ^ (L + 1) * (((I.card - 1 : ℕ) : ℝ) ^ srciiExponent p + 1) := by ring
      _ ≤ 3 * (p : ℝ) ^ (L + 1) * (I.card : ℝ) ^ srciiExponent p :=
        mul_le_mul_of_nonneg_left hsup hcoeff
  have hfl : srciiUniformBudget p L (I.erase i₀) + 3 * p ^ (L + 1) ≤ srciiUniformBudget p L I := by
    dsimp only [srciiUniformBudget]
    exact (floor_add_nat_le (by positivity)).trans (Nat.floor_mono hreal)
  omega

private theorem srciiUniformBudget_split {m p L : ℕ} [Fact p.Prime]
    (I : Finset (Fin m)) (u : Fin m → ZMod p) (k₁ k₂ : ZMod p)
    (_hne : k₁ ≠ k₂)
    (hm₁_pos : 1 ≤ (I.filter (fun i => u i = k₁)).card)
    (_hm₂_pos : 1 ≤ (I.filter (fun i => u i = k₂)).card)
    (hm₁_ge : I.card ≤ p * (I.filter (fun i => u i = k₁)).card)
    (hm₂_ge : I.card - (I.filter (fun i => u i = k₁)).card ≤
      (p - 1) * (I.filter (fun i => u i = k₂)).card) :
    srciiUniformBudget p L (I.filter (fun i => u i ≠ k₁)) +
        srciiUniformBudget p L (I.filter (fun i => u i ≠ k₂)) ≤
      srciiUniformBudget p L I := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set m₁ := (I.filter (fun i => u i = k₁)).card
  set m₂ := (I.filter (fun i => u i = k₂)).card
  have hm₁_le : m₁ ≤ I.card := Finset.card_filter_le _ _
  have hm₂_le : m₂ ≤ I.card := Finset.card_filter_le _ _
  have hIpos : 0 < I.card := lt_of_lt_of_le Nat.zero_lt_one (hm₁_pos.trans hm₁_le)
  have hc1 : (I.filter (fun i => u i ≠ k₁)).card = I.card - m₁ := card_filter_ne_eq I u k₁
  have hc2 : (I.filter (fun i => u i ≠ k₂)).card = I.card - m₂ := card_filter_ne_eq I u k₂
  have hdc := divide_conquer_rpow_le hp2 hIpos hm₁_le hm₂_le hm₁_ge hm₂_ge
  dsimp only [srciiUniformBudget]
  rw [hc1, hc2]
  refine (floor_add_floor_le_add (by positivity) (by positivity)).trans (Nat.floor_mono ?_)
  have hcoeff : (0 : ℝ) ≤ 3 * (p ^ (L + 1) : ℝ) := by positivity
  calc 3 * (p ^ (L + 1) : ℝ) * ((I.card - m₁ : ℕ) : ℝ) ^ srciiExponent p +
        3 * (p ^ (L + 1) : ℝ) * ((I.card - m₂ : ℕ) : ℝ) ^ srciiExponent p
      = 3 * (p ^ (L + 1) : ℝ) * (((I.card - m₁ : ℕ) : ℝ) ^ srciiExponent p +
          ((I.card - m₂ : ℕ) : ℝ) ^ srciiExponent p) := by ring
    _ ≤ 3 * (p ^ (L + 1) : ℝ) * (I.card : ℝ) ^ srciiExponent p :=
      mul_le_mul_of_nonneg_left hdc hcoeff

/-! ### Theorem 24, literal counterexample, mod-2 refinement, Corollary 25, Theorem 1 -/

/-- Counterexample showing that the literal (non-weak) statement of Theorem 24 fails:
for `A = I₂`, `b = (1, 0)` over `𝔽₂`, the clause `c = {¬ξ_{0,0}, ¬ξ_{1,0}} ∈ F(ΣA, Σb)` is NOT
derivable in SRC-II from `F(A, b) ∪ V` in any finite number of steps (even though its subclause
`{¬ξ_{0,0}}` already lies in `F(A, b)`). -/
theorem theorem_24_literal_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (b : Fin 2 → ZMod 2)
      (c : SetClause (LinVar 2 2)),
      (∀ i, (vecSupport (A i)).card ≤ 1) ∧
      c ∈ rowFormula (rowSum A) (vecSum b) ∧
      ∀ n : ℕ, ¬ SRCIIDerivesIn (sysFormula A b ∪ valFormula 2 2) n {c} := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let b : Fin 2 → ZMod 2 := ![1, 0]
  let c : SetClause (LinVar 2 2) := {(((0, 0), false) : Literal (LinVar 2 2)), ((1, 0), false)}
  have hwidth : ∀ i : Fin 2, (vecSupport (A i)).card ≤ 1 := by
    intro i
    have hsub : vecSupport (A i) ⊆ {i} := by
      intro j hj
      rw [mem_vecSupport] at hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact hj (Matrix.one_apply_ne' hne)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hrowSum : rowSum A = fun _ => (1 : ZMod 2) := by
    rw [rowSum_eq_ones_vecMul]
    ext j
    fin_cases j <;> simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hvecSum : vecSum b = (1 : ZMod 2) := by
    rw [vecSum_eq_ones_dotProduct]
    simp [b, dotProduct, Fin.sum_univ_two]
  have hcmem : c ∈ rowFormula (rowSum A) (vecSum b) := by
    rw [mem_rowFormula]
    refine ⟨0, (mem_unsatVectors _ _ _).2 ⟨?_, by simp⟩, ?_⟩
    · rw [hvecSum, dotProduct_zero]
      exact zero_ne_one
    · ext l
      rw [mem_rowClause, hrowSum]
      simp only [mem_vecSupport, ne_eq, one_ne_zero, not_false_eq_true, true_and, Pi.zero_apply,
        Fin.exists_fin_two, c, Finset.mem_insert, Finset.mem_singleton]
      tauto
  refine ⟨A, b, c, hwidth, hcmem, ?_⟩
  let F := sysFormula A b ∪ valFormula 2 2
  have hF_size : ∀ cl ∈ F, cl.card ≤ 1 ∨ ∀ l ∈ cl, l.2 = true := by
    intro cl hcl
    rcases Finset.mem_union.1 hcl with hS | hV
    · left
      rw [← subSysFormula_univ, mem_subSysFormula] at hS
      obtain ⟨i, -, hci⟩ := hS
      obtain ⟨x, -, rfl⟩ := (mem_rowFormula _ _ _).1 hci
      exact (card_rowClause_le (A i) x).trans (hwidth i)
    · right
      obtain ⟨i, rfl⟩ := (mem_valFormula cl).1 hV
      intro l hl
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
      rfl
  -- Invariant: any clause derivable in SRC-II from `F' ⊆ F` either has `card ≤ 1` or lies in `F'`
  have hinv : ∀ {F' : ClauseSet (LinVar 2 2)} {ls : List (SetClause (LinVar 2 2))},
      IsSRCII F' ls → F' ⊆ F → ∀ cl ∈ ls, cl.card ≤ 1 ∨ cl ∈ F' := by
    intro F' ls hder
    induction hder with
    | nil =>
      intro _ cl hcl
      cases hcl
    | @resolvent F' ls c₁ c₂ l _ h₁ h₂ hl₁ hl₂ ih =>
      intro hF' cl hcl
      rcases List.mem_cons.1 hcl with rfl | htail
      · left
        have hc₁_prop : c₁.card ≤ 1 ∨ ∀ x ∈ c₁, x.2 = true := by
          rcases h₁ with h1 | h1
          · exact hF_size c₁ (hF' h1)
          · rcases ih hF' c₁ h1 with hsz | hmem
            · exact Or.inl hsz
            · exact hF_size c₁ (hF' hmem)
        have hc₂_prop : c₂.card ≤ 1 ∨ ∀ x ∈ c₂, x.2 = true := by
          rcases h₂ with h2 | h2
          · exact hF_size c₂ (hF' h2)
          · rcases ih hF' c₂ h2 with hsz | hmem
            · exact Or.inl hsz
            · exact hF_size c₂ (hF' hmem)
        have hpos_not_both : ¬ ((∀ x ∈ c₁, x.2 = true) ∧ (∀ x ∈ c₂, x.2 = true)) := by
          rintro ⟨hp1, hp2⟩
          have h1 := hp1 l hl₁
          have h2 := hp2 l.negate hl₂
          rcases l with ⟨v, pol⟩
          cases pol <;> simp [Std.Sat.Literal.negate] at h1 h2
        have hc_card_le2 : ∀ cl ∈ F, cl.card ≤ 2 := by
          intro cl hcl
          rcases Finset.mem_union.1 hcl with hS | hV
          · rw [← subSysFormula_univ, mem_subSysFormula] at hS
            obtain ⟨i, -, hci⟩ := hS
            obtain ⟨x, -, rfl⟩ := (mem_rowFormula _ _ _).1 hci
            exact ((card_rowClause_le (A i) x).trans (hwidth i)).trans (by omega)
          · obtain ⟨i, rfl⟩ := (mem_valFormula cl).1 hV
            exact Finset.card_image_le.trans (by simp [ZMod.card])
        have hc₁_le2 : c₁.card ≤ 2 := by
          rcases h₁ with h1 | h1
          · exact hc_card_le2 c₁ (hF' h1)
          · rcases ih hF' c₁ h1 with hsz | hmem
            · omega
            · exact hc_card_le2 c₁ (hF' hmem)
        have hc₂_le2 : c₂.card ≤ 2 := by
          rcases h₂ with h2 | h2
          · exact hc_card_le2 c₂ (hF' h2)
          · rcases ih hF' c₂ h2 with hsz | hmem
            · omega
            · exact hc_card_le2 c₂ (hF' hmem)
        have he1 : (c₁.erase l).card = c₁.card - 1 := Finset.card_erase_of_mem hl₁
        have he2 : (c₂.erase l.negate).card = c₂.card - 1 := Finset.card_erase_of_mem hl₂
        have hu : (resolvent c₁ c₂ l).card ≤ (c₁.erase l).card + (c₂.erase l.negate).card :=
          card_resolvent_le c₁ c₂ l
        rcases hc₁_prop with h1 | h1 <;> rcases hc₂_prop with h2 | h2
        · omega
        · omega
        · omega
        · exact (hpos_not_both ⟨h1, h2⟩).elim
      · exact ih hF' cl htail
    | @localSymm F₁ F₂ ls ls' c₀ σ _ hsub _ _ hc₀ hσ ih ih' =>
      intro hF₁ cl hcl
      rcases List.mem_cons.1 hcl with rfl | htail
      · have hc₀_inv : c₀.card ≤ 1 ∨ c₀ ∈ F₂ := by
          rcases hc₀ with hmem | hls'
          · exact Or.inr hmem
          · exact ih' (hsub.trans hF₁) c₀ hls'
        rcases hc₀_inv with hsz | hmem
        · left
          rw [σ.card_mapClause]
          exact hsz
        · right
          exact hσ ((σ.apply_mem_mapClauseSet F₂ c₀).2 hmem)
      · exact ih hF₁ cl htail
  intro n hder
  obtain ⟨ls, hls, -, hcov⟩ := (srciiDerivesIn_iff _ _ _).1 hder
  have hcinv : c.card ≤ 1 ∨ c ∈ F := by
    rcases hcov c (Finset.mem_singleton_self c) with hFmem | hlsmem
    · exact Or.inr hFmem
    · exact hinv hls (Finset.Subset.refl F) c hlsmem
  have hc_card : c.card = 2 := by decide
  rcases hcinv with hsz | hFmem
  · omega
  · rcases hF_size c hFmem with hsz | hpos
    · omega
    · have hfalse := hpos (((0, 0), false) : Literal (LinVar 2 2)) (Finset.mem_insert_self _ _)
      exact Bool.false_ne_true hfalse

/-- **Theorem 24 (Repaired weak SRC-II form, structured translation-symmetry version)**:
if every row of `A` has support size `≤ L`, then for any `H ⊆ F(ΣA, Σb)`,
`F(A, b) ∪ V ⊢_{⌊3 p^{L+1} m^{λ(p)}⌋ + |H|}^{SRC-II, w} H` via `IsTransSRCII`. -/
theorem theorem_24_trans {m n p L : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (hwidth : ∀ i : Fin m, (vecSupport (A i)).card ≤ L)
    (H : ClauseSet (LinVar n p)) (hH : H ⊆ rowFormula (rowSum A) (vecSum b)) :
    TransSRCIIWeakIn A b Finset.univ
      (Nat.floor (3 * (p ^ (L + 1) : ℝ) * (m : ℝ) ^ srciiExponent p) + H.card) H := by
  have huniv : vecSupport (fun _ : Fin m => (1 : ZMod p)) = Finset.univ := by
    ext i
    simp
  have hres := transSRCII_weighted_ind A b (srciiUniformBudget p L)
    (srciiUniformBudget_step A hwidth) (srciiUniformBudget_split (L := L)) m (fun _ => 1)
    (by rw [huniv, Finset.card_univ, Fintype.card_fin]) H
    (by rw [← rowSum_eq_ones_vecMul, ← vecSum_eq_ones_dotProduct]; exact hH)
  rw [huniv] at hres
  simpa [srciiUniformBudget] using hres

/-- **Theorem 24 (Repaired weak SRC-II form)**: for `A ∈ 𝔽_p^{m × n}` of row width `≤ L`,
`b ∈ 𝔽_p^m`, and `H ⊆ F(ΣA, Σb)`,
`F(A, b) ∪ V ⊢_{⌊3 p^{L+1} m^{λ(p)}⌋ + |H|}^{SRC-II, w} H`. -/
theorem theorem_24 {m n p L : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (hwidth : ∀ i : Fin m, (vecSupport (A i)).card ≤ L)
    (H : ClauseSet (LinVar n p)) (hH : H ⊆ rowFormula (rowSum A) (vecSum b)) :
    SRCIIDerivesWeakIn (sysFormula A b ∪ valFormula n p)
      (Nat.floor (3 * (p ^ (L + 1) : ℝ) * (m : ℝ) ^ srciiExponent p) + H.card) H := by
  simpa [subSysFormula_univ] using (theorem_24_trans A b hwidth H hH).toSRCIIDerivesWeakIn

/-- **Mod-2 heterogeneous-width refinement of Theorem 24** (used in Theorem 26 for arbitrary-degree
multipede graphs): for `p = 2` and any weight vector `w : Fin m → ZMod 2`,
`F(A, b) ∪ V` derives `H ⊆ F(w A, w · b)` weakly via `IsTransSRCII` in at most
`3 * ∑_{i ∈ supp(w)} 2^{|supp(A_i)|} + |H|` steps. -/
theorem theorem_24_mod2_heterogeneous {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (w : Fin m → ZMod 2)
    (H : ClauseSet (LinVar n 2)) (hH : H ⊆ rowFormula (w ᵥ* A) (w ⬝ᵥ b)) :
    TransSRCIIWeakIn A b (vecSupport w)
      (3 * ∑ i ∈ vecSupport w, 2 ^ (vecSupport (A i)).card + H.card) H := by
  let B : Finset (Fin m) → ℕ := fun I => 3 * ∑ i ∈ I, 2 ^ (vecSupport (A i)).card
  have hB_step : ∀ (I : Finset (Fin m)) (i₀ : Fin m), i₀ ∈ I →
      B (I.erase i₀) + max 1 (2 - 1) * (3 * 2 ^ (vecSupport (A i₀)).card) ≤ B I := by
    intro I i₀ hi₀
    dsimp only [B]
    have hsplit := Finset.add_sum_erase I (fun i => 2 ^ (vecSupport (A i)).card) hi₀
    norm_num
    omega
  have hB_split : ∀ (I : Finset (Fin m)) (u : Fin m → ZMod 2) (k₁ k₂ : ZMod 2),
      k₁ ≠ k₂ →
      1 ≤ (I.filter (fun i => u i = k₁)).card →
      1 ≤ (I.filter (fun i => u i = k₂)).card →
      I.card ≤ 2 * (I.filter (fun i => u i = k₁)).card →
      I.card - (I.filter (fun i => u i = k₁)).card ≤
        (2 - 1) * (I.filter (fun i => u i = k₂)).card →
      B (I.filter (fun i => u i ≠ k₁)) + B (I.filter (fun i => u i ≠ k₂)) ≤ B I := by
    intro I u k₁ k₂ hne _ _ _ _
    dsimp only [B]
    have hdisj : Disjoint (I.filter (fun i => u i ≠ k₁)) (I.filter (fun i => u i ≠ k₂)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hne1 := (Finset.mem_filter.1 h1).2
      have hne2 := (Finset.mem_filter.1 h2).2
      generalize u i = z at hne1 hne2
      fin_cases k₁ <;> fin_cases k₂ <;> fin_cases z
      all_goals first | exact hne rfl | exact hne1 rfl | exact hne2 rfl
    have hunion : I.filter (fun i => u i ≠ k₁) ∪ I.filter (fun i => u i ≠ k₂) = I := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        suffices h : u i ≠ k₁ ∨ u i ≠ k₂ by
          rcases h with h1 | h2
          · exact Or.inl ⟨hi, h1⟩
          · exact Or.inr ⟨hi, h2⟩
        generalize u i = z
        fin_cases k₁ <;> fin_cases k₂ <;> fin_cases z
        all_goals first
          | exact (hne rfl).elim
          | exact Or.inl zero_ne_one
          | exact Or.inl one_ne_zero
          | exact Or.inr zero_ne_one
          | exact Or.inr one_ne_zero
    rw [← mul_add, ← Finset.sum_union hdisj, hunion]
  exact transSRCII_weighted_ind A b B hB_step hB_split (vecSupport w).card w rfl H hH

/-- **Corollary 25** (and **Theorem 1**): an inconsistent linear system `A x = b` over `𝔽_p`
(`p` prime) of row width `≤ L` has an SRC-II resolution refutation of length at most
`⌊3 p^{L+1} m^{λ(p)}⌋ + 1` (which is `O(m^{Θ(p)} p^{L+1})`, polynomial in `m` for fixed `p, L`). -/
theorem corollary_25 {m n p L : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (hwidth : ∀ i : Fin m, (vecSupport (A i)).card ≤ L)
    (hunsat : ¬ ∃ x : Fin n → ZMod p, A *ᵥ x = b) :
    SRCIIDerivesIn (sysFormula A b ∪ valFormula n p)
      (Nat.floor (3 * (p ^ (L + 1) : ℝ) * (m : ℝ) ^ srciiExponent p) + 1) {∅} := by
  obtain ⟨v, hvA, hvb⟩ := lemma_16 A b hunsat
  have hmem : ({∅} : ClauseSet (LinVar n p)) ⊆ rowFormula (v ᵥ* A) (v ⬝ᵥ b) := by
    rw [hvA, hvb, rowFormula_zero_ne one_ne_zero]
  have hweak := (transSRCII_weighted_ind A b (srciiUniformBudget p L)
    (srciiUniformBudget_step A hwidth) (srciiUniformBudget_split (L := L))
    (vecSupport v).card v rfl {∅} hmem).toSRCIIDerivesWeakIn
  rw [Finset.card_singleton, srciiDerivesWeakIn_singleton_empty_iff] at hweak
  have hsub : subSysFormula A b (vecSupport v) ∪ valFormula n p ⊆
      sysFormula A b ∪ valFormula n p := by
    rw [← subSysFormula_univ]
    exact Finset.union_subset_union_left (subSysFormula_mono A b (Finset.subset_univ _))
  have hle : srciiUniformBudget p L (vecSupport v) ≤
      Nat.floor (3 * (p ^ (L + 1) : ℝ) * (m : ℝ) ^ srciiExponent p) := by
    dsimp only [srciiUniformBudget]
    refine Nat.floor_mono ?_
    have hlam0 : 0 ≤ srciiExponent p :=
      le_trans zero_le_one (one_le_srciiExponent (Fact.out : p.Prime).two_le)
    have hcard_le : ((vecSupport v).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (vecSupport v)).trans (by simp)
    gcongr
  exact (lemma_5a hweak hsub).mono_steps (Nat.add_le_add_right hle 1)

/-- **Theorem 1** (polynomial-length SRC-II refutation for bounded-width inconsistent linear
systems over a fixed finite field `𝔽_p`): explicit polynomial bound `3 p^{L+1} m^p + 1`. -/
theorem theorem_1 {m n p L : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (hwidth : ∀ i : Fin m, (vecSupport (A i)).card ≤ L)
    (hunsat : ¬ ∃ x : Fin n → ZMod p, A *ᵥ x = b) :
    SRCIIDerivesIn (sysFormula A b ∪ valFormula n p) (3 * p ^ (L + 1) * m ^ p + 1) {∅} := by
  have hcor := corollary_25 A b hwidth hunsat
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlam_lt : srciiExponent p < (p : ℝ) := by
    have hlt := (srciiExponent_bounds hp2).2
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    nlinarith
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hz : m = 0 := by omega
    subst hz
    exact hunsat ⟨0, funext fun i => i.elim0⟩
  have hrpow_le : (m : ℝ) ^ srciiExponent p ≤ (m : ℝ) ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm_pos) (le_of_lt hlam_lt)
  have hfl : Nat.floor (3 * (p ^ (L + 1) : ℝ) * (m : ℝ) ^ srciiExponent p) ≤
      3 * p ^ (L + 1) * m ^ p := by
    refine Nat.floor_le_of_le ?_
    have hcast : ((3 * p ^ (L + 1) * m ^ p : ℕ) : ℝ) =
        3 * (p ^ (L + 1) : ℝ) * (m : ℝ) ^ p := by push_cast; ring
    rw [hcast]
    gcongr
  exact hcor.mono_steps (Nat.add_le_add_right hfl 1)

end Papers.lipics_stacs_2021_58
