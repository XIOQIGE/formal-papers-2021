module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_10610.NiceTreesCounterex
public import Papers.arxiv_2107_10610.NonNiceTreesCover

import Papers.arxiv_2107_10610.NonNiceTreesLower
import Papers.arxiv_2107_10610.NonNiceTreesUpper

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Characterization of $t$-Füredi-Good Trees and Pinned Tree Bounds (`arxiv-2107.10610`)

Establishes complete necessary-and-sufficient characterizations for the positive tree results
(Theorems 1.1 and 2.1) and the sharp repair of Corollary 2.2 in Dániel Gerbner's *Generalized Turán
problems for $K_{2,t}$* (`arXiv:2107.10610v1`) under standard Lean axioms, together with explicit
separation witnesses on `treeCounterex6` showing strict generality beyond
`IsPinnedDegreeTwoReducible`:

* `alpha2_le_of_hasTwoCover`: any 2-cover of `(T, S)` of cost `cost` witnesses `alpha2 T S ≤ cost`.
* `card_add_one_le_alpha2_add_two_card`: universal inequality `|W| + 1 ≤ alpha2 T S + 2 * #S`.
* `eventually_pinnedCopyCount_le_iff_alpha2_eq`: **complete iff characterization of Theorem 2.1**
  (`main.tex:295-303`) — the `(1 + o(1)) (t - 1)^((|W|-1)/2) n^((|W| - 2|S| + 1)/2)` pinned
  bound holds iff `alpha2 T S + 2 * #S = |W| + 1`.
* `isFurediGood_isTree_iff_alpha2_eq`: **complete iff characterization of Theorem 1.1**
  (`main.tex:195-197`) — a finite tree `T` is $t$-Füredi-good (`t ≥ 2`) iff
  `alpha2 T ∅ = |W| + 1`.
* `isFurediGood_glueGraph_of_alpha2`: **sharp repair of Corollary 2.2** (`main.tex:336-338`) —
  identifying a vertex `u₀` of a $t$-Füredi-good graph `H` with `v₀` of a tree `T` satisfying
  `alpha2 T {v₀} + 2 = |W₂| + 1` yields a $t$-Füredi-good graph.
* `alpha2_treeCounterex6_empty`, `isFurediGood_treeCounterex6`, `alpha2_treeCounterex6_four`,
  `not_isPinnedDegreeTwoReducible_treeCounterex6_zero_and_empty`: concrete witnesses separating
  exact `alpha2`-characterization from `IsPinnedDegreeTwoReducible`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. 2-Cover Cost Lower Bounds and Exponent Matching -/

section TreeCharacterization

private lemma le_of_eventually_mul_rpow_le {c D a b : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ D * (n : ℝ) ^ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hle, hgt⟩ := ((eventually_ge_atTop 1).and
    (h.and (hlim.eventually (eventually_gt_atTop (|D| / c + 1))))).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbn_pos : (0 : ℝ) < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn_pos b
  have hdiv : c * ((n : ℝ) ^ a / (n : ℝ) ^ b) ≤ D := by
    rw [mul_div_assoc', div_le_iff₀ hbn_pos]
    exact hle
  rw [← Real.rpow_sub hn_pos] at hdiv
  have hmul : |D| + c < c * (n : ℝ) ^ (a - b) := by
    have h1 := (mul_lt_mul_iff_right₀ hc).mpr hgt
    have h2 : c * (|D| / c + 1) = |D| + c := by field_simp [hc.ne']
    linarith
  linarith [le_abs_self D]

private lemma le_of_rpow_isBigO_rpow_local {a b : ℝ}
    (h : (fun n : ℕ ↦ (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b)) : a ≤ b := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
  refine le_of_eventually_mul_rpow_le (D := C) (by norm_num : (0 : ℝ) < 1) ?_
  filter_upwards [eventually_ge_atTop 1, hC] with n hn hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_mul]
  rwa [Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos a).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos b).le] at hle

private lemma hasTwoCover_empty_of_hasTwoCover {W : Type*} [Fintype W]
    {T : SimpleGraph W} (S : Finset W) :
    ∀ {cost : ℕ}, HasTwoCover T S cost → HasTwoCover T ∅ (cost + 2 * #S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro cost hcov
    simpa using hcov
  | @insert a S ha ih =>
    intro cost hcov
    rw [Finset.card_insert_of_notMem ha]
    have h1 := ih (hasTwoCover_of_insert_vertex hcov)
    rwa [show cost + 2 * (#S + 1) = cost + 2 + 2 * #S by omega]

/-- Any 2-cover of `(T, S)` of cost `cost` witnesses `alpha2 T S ≤ cost`. -/
theorem alpha2_le_of_hasTwoCover {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (S : Finset W) {cost : ℕ} (hcov : HasTwoCover T S cost) :
    alpha2 T S ≤ cost := by
  have _ : Nonempty W := hT.connected.nonempty
  let C : ℝ := ((2 : ℝ) - 1) ^ Fintype.card W * (Real.sqrt ((2 : ℝ) - 1) + 1) ^ cost
  obtain ⟨c, hc, hlow⟩ := exists_pinnedCopyCount_isOmega_alpha2 T hT S (by omega : 2 ≤ 2)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((alpha2 T S : ℝ) / 2) ≤
        C * (n : ℝ) ^ ((cost : ℝ) / 2) := by
    filter_upwards [hlow] with n ⟨G, x, hfree, hcx⟩
    have hup := pinnedCopyCount_le_of_hasTwoCover T S cost hcov G (by omega : 2 ≤ 2) hfree x
    rw [Fintype.card_fin] at hup
    exact hcx.trans hup
  have hdiv : (alpha2 T S : ℝ) / 2 ≤ (cost : ℝ) / 2 :=
    le_of_eventually_mul_rpow_le hc hle_ev
  exact_mod_cast (by linarith : (alpha2 T S : ℝ) ≤ (cost : ℝ))

/-- Any 2-cover of `(T, S)` of cost `cost` satisfies `|W| + 1 ≤ cost + 2 * #S`. -/
theorem card_add_one_le_cost_add_two_card {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (S : Finset W) {cost : ℕ} (hcov : HasTwoCover T S cost) :
    Fintype.card W + 1 ≤ cost + 2 * #S := by
  classical
  have hcov0 := hasTwoCover_empty_of_hasTwoCover S hcov
  exact (card_add_one_le_alpha2_empty T hT.connected).trans
    (alpha2_le_of_hasTwoCover T hT ∅ hcov0)

/-- Universal inequality `|W| + 1 ≤ alpha2 T S + 2 * #S` for every finite tree `T` and pinned set
`S`. -/
theorem card_add_one_le_alpha2_add_two_card {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (S : Finset W) :
    Fintype.card W + 1 ≤ alpha2 T S + 2 * #S :=
  card_add_one_le_cost_add_two_card T hT S (exists_hasTwoCover_alpha2 T hT S)

/-! ### 2. Exact `α₂` Characterizations of Theorems 2.1, 1.1, and Corollary 2.2 -/

/-- Exact `(1 + o(1))` pinned-copy upper bound for `(T, S)` whenever
`alpha2 T S + 2 * #S = |W| + 1` (`t ≥ 2`, sharp Theorem 2.1). -/
theorem eventually_pinnedCopyCount_le_of_alpha2 {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (S : Finset W) {t : ℕ} (ht : 2 ≤ t)
    (heq : alpha2 T S + 2 * #S = Fintype.card W + 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G → ∀ x : W → Fin n,
        (pinnedCopyCount T S G x : ℝ) ≤
          (1 + ε) * (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2)) := by
  classical
  obtain ⟨X, E, hE, hcl, hcost, hcard⟩ :=
    exists_minimal_twoCover_disjoint T S (exists_hasTwoCover_alpha2 T hT S)
  have hcovXE : HasTwoCover T S (2 * #X + 3 * #E) :=
    (hasTwoCover_iff T S (2 * #X + 3 * #E)).mpr ⟨X, E, hE, hcl, le_rfl⟩
  have hlow_cost := card_add_one_le_cost_add_two_card T hT S hcovXE
  have hcost_eq : 2 * #X + 3 * #E + 2 * #S = Fintype.card W + 1 := by omega
  have hcard_le : #S + #X + 2 * #E ≤ Fintype.card W := by
    rw [← hcard]; exact Finset.card_le_univ _
  have hcost_eq_r :
      2 * (#X : ℝ) + 3 * (#E : ℝ) + 2 * (#S : ℝ) = (Fintype.card W : ℝ) + 1 := by
    exact_mod_cast hcost_eq
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have ht1_ge : (1 : ℝ) ≤ (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have hsqrt_t1_ge : 1 ≤ Real.sqrt ((t : ℝ) - 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((t : ℝ) - 1) := Real.sqrt_le_sqrt ht1_ge
  intro ε hε
  have htend_err :
      Tendsto (fun n : ℕ ↦ (1 + (Real.sqrt (n : ℝ))⁻¹) ^ #E) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow #E
  have hev_err := htend_err.eventually (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  filter_upwards [eventually_ge_atTop 1, hev_err] with n hn herr G hfree x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hexact := pinnedCopyCount_le_of_hasTwoCover_exact T hE hcl hcard G ht hfree x
  rw [Fintype.card_fin] at hexact
  have hmid :
      Real.sqrt ((t : ℝ) - 1) * (n : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) ≤
        ((t : ℝ) - 1) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
          (1 + (Real.sqrt (n : ℝ))⁻¹) := by
    have hn_rpow : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
      norm_num
    have hsq_inv : 1 / (Real.sqrt ((t : ℝ) - 1) * Real.sqrt (n : ℝ)) ≤
        (Real.sqrt (n : ℝ))⁻¹ := by
      rw [one_div, mul_inv, mul_comm (Real.sqrt ((t : ℝ) - 1))⁻¹]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hsqrt_n_pos.le)
        (inv_le_one_of_one_le₀ hsqrt_t1_ge)
    have hident : Real.sqrt ((t : ℝ) - 1) * (n : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) =
        ((t : ℝ) - 1) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
          (1 + 1 / (Real.sqrt ((t : ℝ) - 1) * Real.sqrt (n : ℝ))) := by
      rw [Real.sqrt_eq_rpow, mul_assoc (a := ((t : ℝ) - 1) ^ ((1 : ℝ) / 2)), hn_rpow,
        mul_add, mul_one]
      congr 1
      have hne1 : Real.sqrt ((t : ℝ) - 1) ≠ 0 := (by linarith : 0 < Real.sqrt ((t : ℝ) - 1)).ne'
      have hne2 : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_n_pos.ne'
      rw [← Real.sqrt_eq_rpow, ← hn_rpow]
      field_simp [hne1, hne2]
    rw [hident]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmid_pow :
      (Real.sqrt ((t : ℝ) - 1) * (n : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) ^ #E ≤
        ((t : ℝ) - 1) ^ ((#E : ℝ) / 2) * (n : ℝ) ^ (3 * (#E : ℝ) / 2) *
          (1 + (Real.sqrt (n : ℝ))⁻¹) ^ #E := by
    calc (Real.sqrt ((t : ℝ) - 1) * (n : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) ^ #E
        ≤ (((t : ℝ) - 1) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
            (1 + (Real.sqrt (n : ℝ))⁻¹)) ^ #E :=
          pow_le_pow_left₀ (by positivity) hmid #E
      _ = (((t : ℝ) - 1) ^ ((1 : ℝ) / 2)) ^ #E * ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ #E *
            (1 + (Real.sqrt (n : ℝ))⁻¹) ^ #E := by rw [mul_pow, mul_pow]
      _ = ((t : ℝ) - 1) ^ ((#E : ℝ) / 2) * (n : ℝ) ^ (3 * (#E : ℝ) / 2) *
            (1 + (Real.sqrt (n : ℝ))⁻¹) ^ #E := by
          rw [← Real.rpow_natCast (((t : ℝ) - 1) ^ _), ← Real.rpow_mul ht1.le,
            ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
          ring_nf
  have ht_exp :
      ((t : ℝ) - 1) ^ ((#E : ℝ) / 2) *
          ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E)) =
        ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast ((t : ℝ) - 1), ← Real.rpow_add ht1, Nat.cast_sub hcard_le]
    congr 1; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hn_exp :
      (n : ℝ) ^ #X * (n : ℝ) ^ (3 * (#E : ℝ) / 2) =
        (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2) := by
    rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_add hn_pos]
    congr 1; linarith
  calc (pinnedCopyCount T S G x : ℝ)
      ≤ (n : ℝ) ^ #X *
          (Real.sqrt ((t : ℝ) - 1) * (n : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) ^ #E *
          ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E)) := hexact
    _ ≤ (n : ℝ) ^ #X *
          (((t : ℝ) - 1) ^ ((#E : ℝ) / 2) * (n : ℝ) ^ (3 * (#E : ℝ) / 2) *
            (1 + (Real.sqrt (n : ℝ))⁻¹) ^ #E) *
          ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmid_pow (by positivity)) (by positivity)
    _ = (1 + (Real.sqrt (n : ℝ))⁻¹) ^ #E *
          ((((t : ℝ) - 1) ^ ((#E : ℝ) / 2) *
            ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E))) *
          ((n : ℝ) ^ #X * (n : ℝ) ^ (3 * (#E : ℝ) / 2))) := by ring
    _ = (1 + (Real.sqrt (n : ℝ))⁻¹) ^ #E *
          (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2)) := by
        rw [ht_exp, hn_exp]
    _ ≤ (1 + ε) * (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2)) := by
        exact mul_le_mul_of_nonneg_right herr (by positivity)

/-- **Complete characterization of Theorem 2.1 (`main.tex:295-303`)**: for every finite tree `T`,
pinned vertex set `S`, and `t ≥ 2`, the `(1 + o(1)) (t - 1)^((|W|-1)/2) n^((|W| - 2|S| + 1)/2)`
pinned-copy upper bound holds if and only if `alpha2 T S + 2 * #S = |W| + 1`. -/
theorem eventually_pinnedCopyCount_le_iff_alpha2_eq {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (S : Finset W) {t : ℕ} (ht : 2 ≤ t) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G → ∀ x : W → Fin n,
        (pinnedCopyCount T S G x : ℝ) ≤
          (1 + ε) * (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2))) ↔
      alpha2 T S + 2 * #S = Fintype.card W + 1 := by
  refine ⟨fun hup ↦ ?_, fun heq ↦ eventually_pinnedCopyCount_le_of_alpha2 T hT S ht heq⟩
  have hge := card_add_one_le_alpha2_add_two_card T hT S
  by_contra hne
  have hgt : Fintype.card W + 2 ≤ alpha2 T S + 2 * #S := by omega
  have hexp_lt :
      ((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2 < (alpha2 T S : ℝ) / 2 := by
    have : (Fintype.card W : ℝ) + 2 ≤ (alpha2 T S : ℝ) + 2 * (#S : ℝ) := by exact_mod_cast hgt
    linarith
  obtain ⟨c, hc, hlow⟩ := exists_pinnedCopyCount_isOmega_alpha2 T hT S ht
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((alpha2 T S : ℝ) / 2) ≤
        (2 * ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2)) *
          (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2) := by
    filter_upwards [hup 1 (by norm_num), hlow] with n hn ⟨G, x, hfree, hcx⟩
    have h1 := hn G hfree x
    linarith [hcx, show (1 + (1 : ℝ)) *
        (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2)) =
      (2 * ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2)) *
        (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2) by ring]
  have hcontra := le_of_eventually_mul_rpow_le hc hle_ev
  linarith

/-- **Complete characterization of Theorem 1.1 (`main.tex:195-197`)**: for every finite tree `T`
and every `t ≥ 2`, `T` is $t$-Füredi-good if and only if `alpha2 T ∅ = |W| + 1`. -/
theorem isFurediGood_isTree_iff_alpha2_eq {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) {t : ℕ} (ht : 2 ≤ t) :
    IsFurediGood t T ↔ alpha2 T ∅ = Fintype.card W + 1 := by
  constructor
  · intro hgood
    rw [isFurediGood_def] at hgood
    have hbig : (fun n : ℕ ↦
        (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2)) :=
      hgood.isBigO.trans (copyCount_isTree_furediGraph_isTheta ht T hT).isBigO
    have hpow := (generalizedExtremalNumber_isTree_isOmega_alpha2 T hT ht).trans hbig
    have hle_r : (alpha2 T ∅ : ℝ) / 2 ≤ ((Fintype.card W : ℝ) + 1) / 2 :=
      le_of_rpow_isBigO_rpow_local hpow
    have hle : alpha2 T ∅ ≤ Fintype.card W + 1 := by
      exact_mod_cast (by linarith : (alpha2 T ∅ : ℝ) ≤ (Fintype.card W : ℝ) + 1)
    exact le_antisymm hle (card_add_one_le_alpha2_empty T hT.connected)
  · intro heq
    refine isFurediGood_of_isTree_of_eventually_labelledCopyCount_le ht T hT fun ε hε ↦ ?_
    have hup := eventually_pinnedCopyCount_le_of_alpha2 T hT ∅ ht (by simpa using heq) ε hε
    filter_upwards [eventually_ge_atTop 1, hup] with n hn hGn G hfree
    have h0 := hGn G hfree (fun _ ↦ ⟨0, hn⟩)
    simpa using h0

/-- **Sharp repair of Corollary 2.2 (`main.tex:336-338`)**: identifying any vertex `u₀` of a
$t$-Füredi-good graph `H` with a vertex `v₀` of a tree `T` satisfying
`alpha2 T {v₀} + 2 = |W₂| + 1` yields a $t$-Füredi-good graph (`t ≥ 2`). -/
theorem isFurediGood_glueGraph_of_alpha2 {t : ℕ} (ht : 2 ≤ t)
    {W₁ W₂ : Type*} [Finite W₁] [Fintype W₂]
    (H : SimpleGraph W₁) (u₀ : W₁) (hH : IsFurediGood t H)
    (T : SimpleGraph W₂) (v₀ : W₂) (hT : T.IsTree)
    (heq : alpha2 T {v₀} + 2 = Fintype.card W₂ + 1) :
    IsFurediGood t (glueGraph H u₀ T v₀) := by
  refine isFurediGood_glueGraph_of_eventually_pinnedCopyCount_le ht H u₀ hH T v₀ hT ?_
  have heq' : alpha2 T {v₀} + 2 * #({v₀} : Finset W₂) = Fintype.card W₂ + 1 := by
    simpa using heq
  exact eventually_pinnedCopyCount_le_of_alpha2 T hT {v₀} ht heq'

/-! ### 3. Separation Witnesses on `treeCounterex6` -/

private lemma treeCounterex6_adj_iff (i j : Fin 6) :
    treeCounterex6.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) := by
  rw [treeCounterex6_def, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> decide

private lemma treeCounterex6_adj_zero_iff (u : Fin 6) :
    treeCounterex6.Adj u 0 ↔ u = 1 := by
  rw [treeCounterex6_adj_iff]; fin_cases u <;> decide

private lemma treeCounterex6_adj_one_iff (u : Fin 6) :
    treeCounterex6.Adj u 1 ↔ u = 0 ∨ u = 2 := by
  rw [treeCounterex6_adj_iff]; fin_cases u <;> decide

private lemma treeCounterex6_adj_two_iff (u : Fin 6) :
    treeCounterex6.Adj u 2 ↔ u = 1 ∨ u = 3 := by
  rw [treeCounterex6_adj_iff]; fin_cases u <;> decide

private lemma treeCounterex6_adj_four_iff (u : Fin 6) :
    treeCounterex6.Adj u 4 ↔ u = 3 := by
  rw [treeCounterex6_adj_iff]; fin_cases u <;> decide

private lemma treeCounterex6_adj_five_iff (u : Fin 6) :
    treeCounterex6.Adj u 5 ↔ u = 3 := by
  rw [treeCounterex6_adj_iff]; fin_cases u <;> decide

private lemma isTree_treeCounterex6 : treeCounterex6.IsTree := by
  classical
  exact ((isPaperNiceTree_iff treeCounterex6).mp isPaperNiceTree_treeCounterex6).1

/-- `alpha2 treeCounterex6 ∅ = 7` (`= |V(treeCounterex6)| + 1`). -/
theorem alpha2_treeCounterex6_empty : alpha2 treeCounterex6 ∅ = 7 := by
  have htree := isTree_treeCounterex6
  have hge : 7 ≤ alpha2 treeCounterex6 ∅ := by
    simpa using card_add_one_le_alpha2_empty treeCounterex6 htree.connected
  have hcov : HasTwoCover treeCounterex6 ∅ 7 := by
    rw [hasTwoCover_iff]
    refine ⟨{4, 5}, {(0, 1)}, fun e he ↦ ?_, ?_, by decide⟩
    · rw [Finset.mem_singleton.mp he]
      exact (treeCounterex6_adj_iff 0 1).mpr (by decide)
    · apply Finset.eq_univ_iff_forall.mpr
      intro v
      have h0 : (0 : Fin 6) ∈ (∅ ∪ {4, 5} ∪ ({(0, 1)} : Finset (Fin 6 × Fin 6)).biUnion
          fun e ↦ {e.1, e.2}) := by decide
      have h1 : (1 : Fin 6) ∈ (∅ ∪ {4, 5} ∪ ({(0, 1)} : Finset (Fin 6 × Fin 6)).biUnion
          fun e ↦ {e.1, e.2}) := by decide
      have h4 : (4 : Fin 6) ∈ (∅ ∪ {4, 5} ∪ ({(0, 1)} : Finset (Fin 6 × Fin 6)).biUnion
          fun e ↦ {e.1, e.2}) := by decide
      have h5 : (5 : Fin 6) ∈ (∅ ∪ {4, 5} ∪ ({(0, 1)} : Finset (Fin 6 × Fin 6)).biUnion
          fun e ↦ {e.1, e.2}) := by decide
      let S₀ : Finset (Fin 6) :=
        ∅ ∪ {4, 5} ∪ ({(0, 1)} : Finset (Fin 6 × Fin 6)).biUnion fun e ↦ {e.1, e.2}
      have hcl := (isTwoClosed_def treeCounterex6 _).mp (isTwoClosed_twoClosure treeCounterex6 S₀)
      have hsub := subset_twoClosure treeCounterex6 S₀
      have h3 : (3 : Fin 6) ∈ twoClosure treeCounterex6 S₀ := by
        by_contra h3n
        have heq := hcl 3 h3n 4 (hsub h4) 5 (hsub h5)
          ((treeCounterex6_adj_iff 3 4).mpr (by decide))
          ((treeCounterex6_adj_iff 3 5).mpr (by decide))
        exact absurd heq (by decide)
      have h2 : (2 : Fin 6) ∈ twoClosure treeCounterex6 S₀ := by
        by_contra h2n
        have heq := hcl 2 h2n 1 (hsub h1) 3 h3
          ((treeCounterex6_adj_iff 2 1).mpr (by decide))
          ((treeCounterex6_adj_iff 2 3).mpr (by decide))
        exact absurd heq (by decide)
      fin_cases v
      · exact hsub h0
      · exact hsub h1
      · exact h2
      · exact h3
      · exact hsub h4
      · exact hsub h5
  exact le_antisymm (alpha2_le_of_hasTwoCover treeCounterex6 htree ∅ hcov) hge

/-- `treeCounterex6` is $t$-Füredi-good for every `t ≥ 2` (by `isFurediGood_isTree_iff_alpha2_eq`),
even though it is not `IsPinnedDegreeTwoReducible` at `{0}` (or `∅`). -/
theorem isFurediGood_treeCounterex6 {t : ℕ} (ht : 2 ≤ t) : IsFurediGood t treeCounterex6 := by
  rw [isFurediGood_isTree_iff_alpha2_eq treeCounterex6 isTree_treeCounterex6 ht]
  simpa using alpha2_treeCounterex6_empty

/-- Non-vacuity witness: `treeCounterex6` admits a terminating greedy chain `{1, 2} ↦ {1, 2, 3}`
of length `m = 1` (`deg(3) = 3` enters `A` at step `0`). -/
theorem isGreedyChain_treeCounterex6 [DecidableRel treeCounterex6.Adj] :
    IsGreedyChain treeCounterex6 (fun i ↦ if i = 0 then {1, 2} else {1, 2, 3}) 1 := by
  have hnbr0 : treeCounterex6.neighborFinset 0 = {1} := by
    ext u; rw [mem_neighborFinset, adj_comm, treeCounterex6_adj_zero_iff]; simp
  have hnbr1 : treeCounterex6.neighborFinset 1 = {0, 2} := by
    ext u; rw [mem_neighborFinset, adj_comm, treeCounterex6_adj_one_iff]; simp
  have hnbr2 : treeCounterex6.neighborFinset 2 = {1, 3} := by
    ext u; rw [mem_neighborFinset, adj_comm, treeCounterex6_adj_two_iff]; simp
  have hnbr3 : treeCounterex6.neighborFinset 3 = {2, 4, 5} := by
    ext u; rw [mem_neighborFinset, treeCounterex6_adj_iff]
    fin_cases u <;> decide
  have hnbr4 : treeCounterex6.neighborFinset 4 = {3} := by
    ext u; rw [mem_neighborFinset, adj_comm, treeCounterex6_adj_four_iff]; simp
  have hnbr5 : treeCounterex6.neighborFinset 5 = {3} := by
    ext u; rw [mem_neighborFinset, adj_comm, treeCounterex6_adj_five_iff]; simp
  have hd0 : treeCounterex6.degree 0 = 1 := by
    rw [← treeCounterex6.card_neighborFinset_eq_degree, hnbr0]; decide
  have hd1 : treeCounterex6.degree 1 = 2 := by
    rw [← treeCounterex6.card_neighborFinset_eq_degree, hnbr1]; decide
  have hd2 : treeCounterex6.degree 2 = 2 := by
    rw [← treeCounterex6.card_neighborFinset_eq_degree, hnbr2]; decide
  have hd3 : treeCounterex6.degree 3 = 3 := by
    rw [← treeCounterex6.card_neighborFinset_eq_degree, hnbr3]; decide
  have hd4 : treeCounterex6.degree 4 = 1 := by
    rw [← treeCounterex6.card_neighborFinset_eq_degree, hnbr4]; decide
  have hd5 : treeCounterex6.degree 5 = 1 := by
    rw [← treeCounterex6.card_neighborFinset_eq_degree, hnbr5]; decide
  rw [isGreedyChain_def]
  refine ⟨?_, ?_, ?_⟩
  · ext v; fin_cases v <;> simp [hd0, hd1, hd2, hd3, hd4, hd5]
  · intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨3, by decide, by omega, ?_⟩
    simp only [↓reduceIte, hnbr3]
    decide
  · intro v hv hdeg
    fin_cases v <;> simp [hd0, hd4, hd5] at hv hdeg

/-- `alpha2 treeCounterex6 {4} = 5`, so `alpha2 treeCounterex6 {4} + 2 = 7 = |V| + 1`. -/
theorem alpha2_treeCounterex6_four : alpha2 treeCounterex6 {4} = 5 := by
  have htree := isTree_treeCounterex6
  have hge := card_add_one_le_alpha2_add_two_card treeCounterex6 htree {4}
  simp only [Fintype.card_fin, Finset.card_singleton, mul_one] at hge
  have hcov : HasTwoCover treeCounterex6 {4} 5 := by
    rw [hasTwoCover_iff]
    refine ⟨{5}, {(0, 1)}, fun e he ↦ ?_, ?_, by decide⟩
    · rw [Finset.mem_singleton.mp he]
      exact (treeCounterex6_adj_iff 0 1).mpr (by decide)
    · apply Finset.eq_univ_iff_forall.mpr
      intro v
      let S₀ : Finset (Fin 6) :=
        {4} ∪ {5} ∪ ({(0, 1)} : Finset (Fin 6 × Fin 6)).biUnion fun e ↦ {e.1, e.2}
      have h0 : (0 : Fin 6) ∈ S₀ := by decide
      have h1 : (1 : Fin 6) ∈ S₀ := by decide
      have h4 : (4 : Fin 6) ∈ S₀ := by decide
      have h5 : (5 : Fin 6) ∈ S₀ := by decide
      have hcl := (isTwoClosed_def treeCounterex6 _).mp (isTwoClosed_twoClosure treeCounterex6 S₀)
      have hsub := subset_twoClosure treeCounterex6 S₀
      have h3 : (3 : Fin 6) ∈ twoClosure treeCounterex6 S₀ := by
        by_contra h3n
        have heq := hcl 3 h3n 4 (hsub h4) 5 (hsub h5)
          ((treeCounterex6_adj_iff 3 4).mpr (by decide))
          ((treeCounterex6_adj_iff 3 5).mpr (by decide))
        exact absurd heq (by decide)
      have h2 : (2 : Fin 6) ∈ twoClosure treeCounterex6 S₀ := by
        by_contra h2n
        have heq := hcl 2 h2n 1 (hsub h1) 3 h3
          ((treeCounterex6_adj_iff 2 1).mpr (by decide))
          ((treeCounterex6_adj_iff 2 3).mpr (by decide))
        exact absurd heq (by decide)
      fin_cases v
      · exact hsub h0
      · exact hsub h1
      · exact h2
      · exact h3
      · exact hsub h4
      · exact hsub h5
  have hle := alpha2_le_of_hasTwoCover treeCounterex6 htree {4} hcov
  omega

/-- Gluing any $t$-Füredi-good graph `H` to `treeCounterex6` at leaf `4` preserves
$t$-Füredi-goodness for every `t ≥ 2` (in contrast to gluing at leaf `0`, which fails for
`H = pathGraph 3`). -/
theorem isFurediGood_glueGraph_treeCounterex6_four {t : ℕ} (ht : 2 ≤ t)
    {W₁ : Type*} [Finite W₁] (H : SimpleGraph W₁) (u₀ : W₁) (hH : IsFurediGood t H) :
    IsFurediGood t (glueGraph H u₀ treeCounterex6 4) :=
  isFurediGood_glueGraph_of_alpha2 ht H u₀ hH treeCounterex6 4
    isTree_treeCounterex6 (by simp [alpha2_treeCounterex6_four])

/-- `treeCounterex6` is not `IsPinnedDegreeTwoReducible` at `{0}` (nor at `∅`), witnessing that
`isFurediGood_isTree_iff_alpha2_eq` strictly generalizes `IsPinnedDegreeTwoReducible` at `{0}`
and `∅`. -/
theorem not_isPinnedDegreeTwoReducible_treeCounterex6_zero_and_empty :
    ¬ IsPinnedDegreeTwoReducible treeCounterex6 {0} ∧
      ¬ IsPinnedDegreeTwoReducible treeCounterex6 ∅ := by
  have hmain : ∀ {U S : Finset (Fin 6)},
      IsSubtreePinnedReducible treeCounterex6 true U S →
      ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ U → ((1 : Fin 6) ∈ U → (0 : Fin 6) ∈ U) →
      (∀ w ∈ S, w = (0 : Fin 6)) → False := by
    intro U S hred
    induction hred with
    | card_one _ _ hcard =>
      intro h2345 _ _
      have h4le : 4 ≤ #_ :=
        (by decide : #({2, 3, 4, 5} : Finset (Fin 6)) = 4) ▸ Finset.card_le_card h2345
      omega
    | card_two_empty _ _ _ hcard _ _ =>
      intro h2345 _ _
      have h4le : 4 ≤ #_ :=
        (by decide : #({2, 3, 4, 5} : Finset (Fin 6)) = 4) ▸ Finset.card_le_card h2345
      omega
    | peel_leaf U S u v hu hv hne hvS huv hleaf hdeg2 _ ih =>
      intro h2345 h10 hS
      have h2U : (2 : Fin 6) ∈ U := h2345 (by decide)
      have h3U : (3 : Fin 6) ∈ U := h2345 (by decide)
      have h4U : (4 : Fin 6) ∈ U := h2345 (by decide)
      have h5U : (5 : Fin 6) ∈ U := h2345 (by decide)
      rcases hdeg2 with ⟨w, hwU, hwu, hvw, hw_all⟩
      have hu_eq : u = 0 ∧ v = 1 := by
        fin_cases v
        · have hu1 := (treeCounterex6_adj_zero_iff u).mp huv
          have hw1 := (treeCounterex6_adj_zero_iff w).mp hvw.symm
          exact absurd (hw1.trans hu1.symm) hwu
        · rcases (treeCounterex6_adj_one_iff u).mp huv with rfl | rfl
          · exact ⟨rfl, rfl⟩
          · exact absurd (hleaf 3 h3U ((treeCounterex6_adj_iff 2 3).mpr (by decide))) (by decide)
        · rcases (treeCounterex6_adj_two_iff u).mp huv with rfl | rfl
          · exact absurd (hleaf 0 (h10 hu) ((treeCounterex6_adj_iff 1 0).mpr (by decide)))
              (by decide)
          · exact absurd (hleaf 4 h4U ((treeCounterex6_adj_iff 3 4).mpr (by decide))) (by decide)
        · have h2_eq := hw_all 2 h2U ((treeCounterex6_adj_iff 3 2).mpr (by decide))
          have h4_eq := hw_all 4 h4U ((treeCounterex6_adj_iff 3 4).mpr (by decide))
          have h5_eq := hw_all 5 h5U ((treeCounterex6_adj_iff 3 5).mpr (by decide))
          rcases h2_eq with rfl | rfl <;> rcases h4_eq with h4 | h4 <;>
            rcases h5_eq with h5 | h5 <;>
            first
            | exact absurd h4 (by decide)
            | exact absurd h5 (by decide)
            | exact absurd (h4.trans h5.symm) (by decide)
        · have hu3 := (treeCounterex6_adj_four_iff u).mp huv
          have hw3 := (treeCounterex6_adj_four_iff w).mp hvw.symm
          exact absurd (hw3.trans hu3.symm) hwu
        · have hu3 := (treeCounterex6_adj_five_iff u).mp huv
          have hw3 := (treeCounterex6_adj_five_iff w).mp hvw.symm
          exact absurd (hw3.trans hu3.symm) hwu
      rcases hu_eq with ⟨rfl, rfl⟩
      refine ih (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ absurd (h ▸ hx) (by decide),
          Finset.mem_erase.mpr ⟨fun h ↦ absurd (h ▸ hx) (by decide), h2345 hx⟩⟩) ?_ ?_
      · intro h1; exact absurd (Finset.mem_erase.mp h1).1 (by decide)
      · intro x hx; exact hS x (Finset.mem_of_mem_erase hx)
    | branch_split U S v v' hv hv' hvS hv'S hvv' hleaf C₁ hw₁ _ _ ih₁ _ =>
      intro h2345 _ hS
      have hv'0 : v' = 0 := hS v' hv'S
      subst hv'0
      have hv1 : v = 1 := (treeCounterex6_adj_zero_iff v).mp hvv'
      subst hv1
      let U₀ := (U.erase 1).erase 0
      have h2345' : ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ U₀ := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ absurd (h ▸ hx) (by decide),
          Finset.mem_erase.mpr ⟨fun h ↦ absurd (h ▸ hx) (by decide), h2345 hx⟩⟩
      obtain ⟨w₁, hw₁_mem, _⟩ := hw₁
      have hconn : ∀ x ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
          x ∈ compVerts treeCounterex6 U₀ C₁ := by
        intro x hx
        have hw₁_U₀ : w₁ ∈ U₀ := ((mem_compVerts treeCounterex6 U₀ C₁).mp hw₁_mem).1
        have h23 : (treeCounterex6.induce (U₀ : Set (Fin 6))).Adj
            ⟨2, h2345' (by decide)⟩ ⟨3, h2345' (by decide)⟩ :=
          (treeCounterex6_adj_iff 2 3).mpr (by decide)
        have h34 : (treeCounterex6.induce (U₀ : Set (Fin 6))).Adj
            ⟨3, h2345' (by decide)⟩ ⟨4, h2345' (by decide)⟩ :=
          (treeCounterex6_adj_iff 3 4).mpr (by decide)
        have h35 : (treeCounterex6.induce (U₀ : Set (Fin 6))).Adj
            ⟨3, h2345' (by decide)⟩ ⟨5, h2345' (by decide)⟩ :=
          (treeCounterex6_adj_iff 3 5).mpr (by decide)
        have hw₁_reach : (treeCounterex6.induce (U₀ : Set (Fin 6))).Reachable
            ⟨2, h2345' (by decide)⟩ ⟨w₁, hw₁_U₀⟩ := by
          have hw₁_2345 : w₁ = 2 ∨ w₁ = 3 ∨ w₁ = 4 ∨ w₁ = 5 := by
            fin_cases w₁ <;> first | exact absurd (Finset.mem_erase.mp hw₁_U₀).1 (by decide) |
              exact absurd (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁_U₀).2).1 (by decide) |
              tauto
          rcases hw₁_2345 with rfl | rfl | rfl | rfl
          · exact .refl _
          · exact Adj.reachable h23
          · exact (Adj.reachable h23).trans (Adj.reachable h34)
          · exact (Adj.reachable h23).trans (Adj.reachable h35)
        have hx_reach : (treeCounterex6.induce (U₀ : Set (Fin 6))).Reachable
            ⟨2, h2345' (by decide)⟩ ⟨x, h2345' hx⟩ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact .refl _
          · exact Adj.reachable h23
          · exact (Adj.reachable h23).trans (Adj.reachable h34)
          · exact (Adj.reachable h23).trans (Adj.reachable h35)
        rw [mem_compVerts] at hw₁_mem ⊢
        refine ⟨h2345' hx, ?_⟩
        exact (ConnectedComponent.sound (hw₁_reach.symm.trans hx_reach)).symm.trans hw₁_mem.2
      refine ih₁ hconn (fun h1 ↦ ?_) hS
      have h1U₀ := ((mem_compVerts treeCounterex6 U₀ C₁).mp h1).1
      exact absurd (Finset.mem_erase.mp (Finset.mem_erase.mp h1U₀).2).1 (by decide)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isPinnedDegreeTwoReducible_def] at h
    exact hmain h (fun x _ ↦ Finset.mem_univ x) (fun _ ↦ Finset.mem_univ _)
      (fun _ hw ↦ Finset.mem_singleton.mp hw)
  · rw [isPinnedDegreeTwoReducible_def] at h
    exact hmain h (fun x _ ↦ Finset.mem_univ x) (fun _ ↦ Finset.mem_univ _)
      (fun _ hw ↦ absurd hw (Finset.notMem_empty _))

end TreeCharacterization

end Papers.arxiv_2107_10610
