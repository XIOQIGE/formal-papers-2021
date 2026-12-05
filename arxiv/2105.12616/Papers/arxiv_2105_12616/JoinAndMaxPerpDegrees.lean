module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.PerpDegrees
public import Papers.arxiv_2105_12616.ResidueNeighborCount

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Degrees of the Join, Maximal-Perpendicularity, and Hyperplane Graphs

This module formalizes Sections 3.2, 3.3, and 4 of Antonio Pasini, *"Computations regarding certain
graphs associated to finite polar spaces"*, `arXiv:2105.12616v1`, together with the resulting
degree-based graph non-isomorphism theorems under standard Lean axioms:

1. **Section 3.2 (`(\Delta_i, \perp \cup \approx)`)**: `perpOrApproxGraph_isRegularOfDegree`
   (regularity of degree `chiFormula n s t i`), `perpOrApproxGraph_zero_eq_top` and
   `perpOrApproxGraph_zero_isRegularOfDegree`, `kappaFormula_lt_chiFormula`, `chiFormula_succ_lt`,
   and `chiFormula_lt_of_le_sub`.
2. **Section 3.3 (`(\Delta_i, \perp_{\mathrm{max}})`)**: `perpMaxGraph_isRegularOfDegree`
   (regularity of degree `xiFormula n s t i`) and the step-ratio identities
   `xiFormula_step_mul_eq` and `xiFormula_step_ratio`.
3. **Section 4 (`(\Delta_i, \approx)` and `(\Delta_i, \approx \cap \perp)`)**:
   `perpAndApproxGraph_isRegularOfDegree` (regularity of degree `nuFormula n s t i`) and
   `approxGraph_isRegularOfDegree` (regularity of degree `muFormula n s t i`).
4. **Graph non-isomorphism consequences**: `perpGraph_not_isIso_of_le_sub`,
   `perpOrApproxGraph_not_isIso_of_le_sub`, and `perpMaxGraph_not_isIso_of_le_sub` for
   $(n - 2)/2 \le i < j < n$, as well as `approxGraph_not_isIso_of_lt` and
   `perpAndApproxGraph_not_isIso_of_lt` for all $i < j < n$.
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace PolarSpace.SingularSubspace

section JoinGraphDegrees

/-- The join graph `(perpOrApproxGraph P L i)` is regular of degree `chiFormula n s t i` for
every `i < n`. -/
theorem perpOrApproxGraph_isRegularOfDegree {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i : ℕ} (hi : i < n)
    [(perpOrApproxGraph P L i).LocallyFinite] :
    (perpOrApproxGraph P L i).IsRegularOfDegree (chiFormula n s t i) := by
  intro I
  have hdeg_or : (perpOrApproxGraph P L i).degree I =
      Nat.card ((perpOrApproxGraph P L i).neighborSet I) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  classical
  have := finite_singularSubspace (P := P) (L := L)
  let ePart : (perpOrApproxGraph P L i).neighborSet I ≃
      { I' : RankSubspace P L i // (perpGraph P L i).Adj I I' } ⊕
        { I' : RankSubspace P L i //
          (approxGraph P L i).Adj I I' ∧ ¬ (perpGraph P L i).Adj I I' } :=
    { toFun := fun ⟨I', hI'⟩ ↦ by
        rw [SimpleGraph.mem_neighborSet, perpOrApproxGraph_adj_iff] at hI'
        by_cases hp : (perpGraph P L i).Adj I I'
        · exact Sum.inl ⟨I', hp⟩
        · exact Sum.inr ⟨I', hI'.resolve_left hp, hp⟩
      invFun := fun
        | Sum.inl ⟨I', hp⟩ => ⟨I', perpOrApproxGraph_adj_iff.mpr (Or.inl hp)⟩
        | Sum.inr ⟨I', ha, _⟩ => ⟨I', perpOrApproxGraph_adj_iff.mpr (Or.inr ha)⟩
      left_inv := fun ⟨I', hI'⟩ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨I', hp⟩ => by
          dsimp only
          split_ifs
          rfl
        | Sum.inr ⟨I', ha, hnp⟩ => by
          dsimp only
          split_ifs
          rfl }
  have hdeg_perp :
      Nat.card { I' : RankSubspace P L i // (perpGraph P L i).Adj I I' } =
        kappaFormula n s t i := by
    have : Fintype (RankSubspace P L i) := Fintype.ofFinite _
    have hreg := perpGraph_isRegularOfDegree (P := P) (L := L) hi I
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hreg
    exact hreg
  rw [hdeg_or, Nat.card_congr ePart, Nat.card_sum, hdeg_perp,
    natCard_approx_not_perp hi I, chiFormula_def]

/-- On points (`i = 0`), `perpOrApproxGraph P L 0` is the complete graph `⊤`. -/
theorem perpOrApproxGraph_zero_eq_top {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] :
    perpOrApproxGraph P L 0 = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← approxGraph_zero_eq_top (P := P) (L := L), perpOrApproxGraph_def]
  exact le_sup_right

/-- On points (`i = 0`), `perpOrApproxGraph P L 0` is regular of degree `delta n s t 0 - 1`. -/
theorem perpOrApproxGraph_zero_isRegularOfDegree {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t]
    [(perpOrApproxGraph P L 0).LocallyFinite] :
    (perpOrApproxGraph P L 0).IsRegularOfDegree (delta n s t 0 - 1) := by
  have hn : 2 ≤ n := two_le_rank (P := P) (L := L)
  rw [← chiFormula_zero_eq_delta_sub_one hn hFPS.two_le_s]
  exact perpOrApproxGraph_isRegularOfDegree (by omega)

/-- Strict inequality `kappaFormula n s t i < chiFormula n s t i` for `2 ≤ s` and `1 ≤ t`. -/
theorem kappaFormula_lt_chiFormula {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    kappaFormula n s t i < chiFormula n s t i := by
  rw [chiFormula_def]
  exact Nat.lt_add_of_pos_right (lambdaFormula_pos hs ht)

/-- Strict decreasing step for `chiFormula`: `chiFormula n s t (i + 1) < chiFormula n s t i`
whenever `n ≤ 2 * i + 2` and `i + 1 < n`. -/
theorem chiFormula_succ_lt {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hni : n ≤ 2 * i + 2) (hi : i + 1 < n) :
    chiFormula n s t (i + 1) < chiFormula n s t i := by
  rw [chiFormula_def, chiFormula_def]
  exact Nat.add_lt_add (kappaFormula_succ_lt hs ht hni hi) (lambdaFormula_succ_lt hs ht hi)

/-- Strict monotonicity of `chiFormula` on `(n - 2)/2 ≤ i < j < n`. -/
theorem chiFormula_lt_of_le_sub {n s t i j : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hni : n ≤ 2 * i + 2) (hij : i < j) (hj : j < n) :
    chiFormula n s t j < chiFormula n s t i := by
  rw [chiFormula_def, chiFormula_def]
  exact Nat.add_lt_add (kappaFormula_lt_of_le_sub hs ht hni hij hj)
    (lambdaFormula_lt_of_lt hs ht hij hj)

end JoinGraphDegrees

section MaxPerpGraphDegrees

/-- The maximal-span perpendicularity graph `(perpMaxGraph P L i)` is regular of degree
`xiFormula n s t i` for every `i < n`. -/
theorem perpMaxGraph_isRegularOfDegree {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i : ℕ} (hi : i < n)
    [(perpMaxGraph P L i).LocallyFinite] :
    (perpMaxGraph P L i).IsRegularOfDegree (xiFormula n s t i) := by
  intro I
  have hdeg : (perpMaxGraph P L i).degree I =
      Nat.card ((perpMaxGraph P L i).neighborSet I) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  rw [hdeg]
  by_cases hlt_half : 2 * i + 2 < n
  · have hbot : perpMaxGraph P L i = ⊥ := perpMaxGraph_eq_bot_of_two_mul_lt hlt_half
    rw [hbot, xiFormula_eq_zero_of_lt hlt_half]
    simp
  · by_cases htop : i + 1 = n
    · have hle : perpMaxGraph P L i ≤ perpGraph P L i := perpMaxGraph_sub_perpGraph
      have hbot_perp : perpGraph P L i = ⊥ := perpGraph_rank_sub_one_eq_bot htop
      have hbot : perpMaxGraph P L i = ⊥ := le_bot_iff.mp (hle.trans_eq hbot_perp)
      rw [hbot, xiFormula_top (by omega)]
      simp
    · have hni : n ≤ 2 * i + 2 := by omega
      have hi1 : i + 1 < n := by omega
      let e : (perpMaxGraph P L i).neighborSet I ≃
          { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ (I.1 ⊓ I'.1).rank = rkMin n i } :=
        { toFun := fun ⟨I', hI'⟩ ↦
            have hI'' : (perpMaxGraph P L i).Adj I I' := hI'
            have hperp : I.1.IsPerp I'.1 := (perpMaxGraph_adj_iff.mp hI'').choose
            have hrk : (I.1 ⊓ I'.1).rank = rkMin n i := by
              obtain ⟨h, -, hmax⟩ := perpMaxGraph_adj_iff.mp hI''
              have hsup : (supOfIsPerp h).rank = n := isMax_iff_rank_eq.mp hmax
              have hgr := rank_supOfIsPerp_add_rank_inf_eq h
              rw [hsup, I.2, I'.2] at hgr
              rw [rkMin_def]
              omega
            ⟨I', hperp, hrk⟩
          invFun := fun ⟨I', hperp, hrk⟩ ↦ by
            rw [rkMin_def] at hrk
            have hne : I ≠ I' := fun heq ↦ by
              have hrk' : (I.1 ⊓ I'.1).rank = i + 1 := by rw [← heq, inf_idem, I.2]
              omega
            have hgr := rank_supOfIsPerp_add_rank_inf_eq hperp
            rw [I.2, I'.2, hrk] at hgr
            have hmax : IsMax (supOfIsPerp hperp) :=
              isMax_iff_rank_eq.mpr (by omega)
            exact ⟨I', perpMaxGraph_adj_iff.mpr ⟨hperp, hne, hmax⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, natCard_perp_rank_fiber hi1 (by rw [rkMin_def]; omega) I,
        xiFormula_eq_kappaTerm hni hi1, rkMin_def]

private lemma qBinom_succ_left_mul_sub_one {s a b : ℕ} (hs : 1 ≤ s) (hb : b ≤ a) :
    qBinom s (a + 1) b * (s ^ (a + 1 - b) - 1) = qBinom s a b * (s ^ (a + 1) - 1) := by
  cases b with
  | zero => simp
  | succ b' =>
    have h1 : 1 ≤ s ^ (a - b') := Nat.one_le_pow _ s hs
    have h2 : 1 ≤ s ^ (b' + 1) := Nat.one_le_pow _ s hs
    have h3 : 1 ≤ s ^ (a + 1) := Nat.one_le_pow _ s hs
    rw [show a + 1 - (b' + 1) = a - b' by omega, qBinom_succ_succ_dual, add_mul, mul_assoc,
      ← qBinom_mul_pow_sub_one, ← mul_assoc]
    zify [h1, h2, h3]
    have hpow : (s : ℤ) ^ (a + 1) = (s : ℤ) ^ (a - b') * (s : ℤ) ^ (b' + 1) := by
      rw [← pow_add, show a - b' + (b' + 1) = a + 1 by omega]
    rw [hpow]
    ring

/-- Cleared natural-number step identity for `xiFormula` when `n ≤ 2 * i + 2` and `i + 2 < n`. -/
theorem xiFormula_step_mul_eq {n s t i : ℕ} (hs : 2 ≤ s)
    (hni : n ≤ 2 * i + 2) (hi : i + 2 < n) :
    xiFormula n s t (i + 1) *
        (s ^ (2 * n - 2 * i - 3) * (s ^ (n - 2 - i) * t + 1) *
          (s ^ (2 * i + 4 - n) - 1) * (s ^ (2 * i + 3 - n) - 1)) =
      xiFormula n s t i * ((s ^ (n - 1 - i) - 1) * (s ^ (i + 2) - 1)) := by
  let m := n - 1 - i
  let r := 2 * i + 2 - n
  have hm : 2 ≤ m := by omega
  have hx1 : xiFormula n s t i =
      s ^ (m ^ 2) * (∏ u ∈ Finset.range m, (s ^ u * t + 1)) * qBinom s (i + 1) r := by
    rw [xiFormula_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hx2 : xiFormula n s t (i + 1) =
      s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) *
        qBinom s (i + 2) (r + 2) := by
    rw [xiFormula_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      show n - 1 - (i + 1) = m - 1 by omega, show 2 * (i + 1) + 2 - n = r + 2 by omega]
  have hq : qBinom s (i + 2) (r + 2) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1)) =
      qBinom s (i + 1) r * ((s ^ m - 1) * (s ^ (i + 2) - 1)) := by
    have hsym2 : qBinom s (i + 2) (r + 2) = qBinom s (i + 2) (m - 1) := by
      have h := qBinom_symm s (by omega : m - 1 ≤ i + 2)
      rwa [show i + 2 - (m - 1) = r + 2 by omega] at h
    have hsym1 : qBinom s (i + 1) r = qBinom s (i + 1) m := by
      have h := qBinom_symm s (by omega : m ≤ i + 1)
      rwa [show i + 1 - m = r by omega] at h
    have hstep1 :=
      qBinom_succ_left_mul_sub_one (s := s) (a := i + 1) (b := m - 1) (by omega) (by omega)
    rw [show i + 1 + 1 - (m - 1) = r + 2 by omega, show i + 1 + 1 = i + 2 by omega] at hstep1
    have hstep2 := qBinom_mul_pow_sub_one s (i + 1) (m - 1)
    rw [show m - 1 + 1 = m by omega, show i + 1 - (m - 1) = r + 1 by omega] at hstep2
    calc
      qBinom s (i + 2) (r + 2) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1))
          = (qBinom s (i + 2) (m - 1) * (s ^ (r + 2) - 1)) * (s ^ (r + 1) - 1) := by
            rw [hsym2]; ring
      _ = (qBinom s (i + 1) (m - 1) * (s ^ (i + 2) - 1)) * (s ^ (r + 1) - 1) := by rw [hstep1]
      _ = (qBinom s (i + 1) (m - 1) * (s ^ (r + 1) - 1)) * (s ^ (i + 2) - 1) := by ring
      _ = (qBinom s (i + 1) m * (s ^ m - 1)) * (s ^ (i + 2) - 1) := by rw [← hstep2]
      _ = qBinom s (i + 1) r * ((s ^ m - 1) * (s ^ (i + 2) - 1)) := by rw [hsym1]; ring
  have hprod : (∏ u ∈ Finset.range m, (s ^ u * t + 1)) =
      (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) * (s ^ (m - 1) * t + 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, Finset.prod_range_succ]
  have hsq : s ^ (m ^ 2) = s ^ ((m - 1) ^ 2) * s ^ (2 * m - 1) := by
    rw [← pow_add]
    congr 1
    zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]
    ring
  rw [hx2, hx1, show 2 * n - 2 * i - 3 = 2 * m - 1 by omega,
    show n - 2 - i = m - 1 by omega, show 2 * i + 4 - n = r + 2 by omega,
    show 2 * i + 3 - n = r + 1 by omega, show n - 1 - i = m by omega, hprod, hsq]
  calc
    s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) *
        qBinom s (i + 2) (r + 2) *
        (s ^ (2 * m - 1) * (s ^ (m - 1) * t + 1) * (s ^ (r + 2) - 1) * (s ^ (r + 1) - 1))
        = s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) *
            s ^ (2 * m - 1) * (s ^ (m - 1) * t + 1) *
            (qBinom s (i + 2) (r + 2) * ((s ^ (r + 2) - 1) * (s ^ (r + 1) - 1))) := by ring
    _ = s ^ ((m - 1) ^ 2) * (∏ u ∈ Finset.range (m - 1), (s ^ u * t + 1)) *
            s ^ (2 * m - 1) * (s ^ (m - 1) * t + 1) *
            (qBinom s (i + 1) r * ((s ^ m - 1) * (s ^ (i + 2) - 1))) := by rw [hq]
    _ = _ := by ring

/-- Real-valued ratio formula for `xiFormula n s t (i + 1) / xiFormula n s t i` when
`n ≤ 2 * i + 2` and `i + 2 < n`. -/
theorem xiFormula_step_ratio {n s t i : ℕ} (hs : 2 ≤ s)
    (hni : n ≤ 2 * i + 2) (hi : i + 2 < n) :
    (xiFormula n s t (i + 1) : ℝ) / (xiFormula n s t i : ℝ) =
      ((s : ℝ) ^ (n - 1 - i) - 1) * ((s : ℝ) ^ (i + 2) - 1) /
        ((s : ℝ) ^ (2 * n - 2 * i - 3) * ((s : ℝ) ^ (n - 2 - i) * t + 1) *
          ((s : ℝ) ^ (2 * i + 4 - n) - 1) * ((s : ℝ) ^ (2 * i + 3 - n) - 1)) := by
  have hxi_pos : (0 : ℝ) < xiFormula n s t i := by
    exact_mod_cast xiFormula_pos (t := t) hs hni (by omega)
  have hpow_gt : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) < (s : ℝ) ^ k - 1 := fun k hk ↦ by
    have : (1 : ℝ) < (s : ℝ) ^ k :=
      one_lt_pow₀ (by exact_mod_cast (by omega : 1 < s)) (by omega)
    linarith
  have hden_pos : (0 : ℝ) <
      (s : ℝ) ^ (2 * n - 2 * i - 3) * ((s : ℝ) ^ (n - 2 - i) * t + 1) *
        ((s : ℝ) ^ (2 * i + 4 - n) - 1) * ((s : ℝ) ^ (2 * i + 3 - n) - 1) := by
    have hp1 : (0 : ℝ) < (s : ℝ) ^ (2 * n - 2 * i - 3) := by positivity
    have hp2 : (0 : ℝ) < (s : ℝ) ^ (n - 2 - i) * t + 1 := by positivity
    have hp3 := hpow_gt (2 * i + 4 - n) (by omega)
    have hp4 := hpow_gt (2 * i + 3 - n) (by omega)
    positivity
  have hmul : ((xiFormula n s t (i + 1) *
        (s ^ (2 * n - 2 * i - 3) * (s ^ (n - 2 - i) * t + 1) *
          (s ^ (2 * i + 4 - n) - 1) * (s ^ (2 * i + 3 - n) - 1)) : ℕ) : ℝ) =
      ((xiFormula n s t i * ((s ^ (n - 1 - i) - 1) * (s ^ (i + 2) - 1)) : ℕ) : ℝ) := by
    exact_mod_cast xiFormula_step_mul_eq (t := t) hs hni hi
  have h1 : 1 ≤ s ^ (2 * i + 4 - n) := Nat.one_le_pow _ s (by omega)
  have h2 : 1 ≤ s ^ (2 * i + 3 - n) := Nat.one_le_pow _ s (by omega)
  have h3 : 1 ≤ s ^ (n - 1 - i) := Nat.one_le_pow _ s (by omega)
  have h4 : 1 ≤ s ^ (i + 2) := Nat.one_le_pow _ s (by omega)
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4] at hmul
  rw [div_eq_div_iff hxi_pos.ne' hden_pos.ne']
  linarith [hmul]

end MaxPerpGraphDegrees

section HyperplaneAndMeetGraphDegrees

/-- The intersection graph `(perpAndApproxGraph P L i)` (`\approx \cap \perp`) is regular of
degree `nuFormula n s t i` for every `i < n`. -/
theorem perpAndApproxGraph_isRegularOfDegree {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i : ℕ} (hi : i < n)
    [(perpAndApproxGraph P L i).LocallyFinite] :
    (perpAndApproxGraph P L i).IsRegularOfDegree (nuFormula n s t i) := by
  intro I
  have hdeg : (perpAndApproxGraph P L i).degree I =
      Nat.card ((perpAndApproxGraph P L i).neighborSet I) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  rw [hdeg]
  by_cases htop : i + 1 = n
  · have hle : perpAndApproxGraph P L i ≤ perpGraph P L i := by
      rw [perpAndApproxGraph_def]
      exact inf_le_left
    have hbot_perp : perpGraph P L i = ⊥ := perpGraph_rank_sub_one_eq_bot htop
    have hbot : perpAndApproxGraph P L i = ⊥ := le_bot_iff.mp (hle.trans_eq hbot_perp)
    rw [hbot, nuFormula_top (by omega)]
    simp
  · have hi1 : i + 1 < n := by omega
    let e : (perpAndApproxGraph P L i).neighborSet I ≃
        { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ (I.1 ⊓ I'.1).rank = i } :=
      { toFun := fun ⟨I', hI'⟩ ↦ by
          rw [SimpleGraph.mem_neighborSet, perpAndApproxGraph_adj_iff, perpGraph_adj_iff,
            approxGraph_adj_iff] at hI'
          exact ⟨I', hI'.1.2, hI'.2.2⟩
        invFun := fun ⟨I', hperp, hrk⟩ ↦ by
          have hne : I ≠ I' := fun heq ↦ by
            have hrk' : (I.1 ⊓ I'.1).rank = i + 1 := by rw [← heq, inf_idem, I.2]
            omega
          exact ⟨I', perpAndApproxGraph_adj_iff.mpr
            ⟨perpGraph_adj_iff.mpr ⟨hne, hperp⟩, approxGraph_adj_iff.mpr ⟨hne, hrk⟩⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, natCard_perp_rank_fiber hi1 le_rfl I,
      nuFormula_eq_kappaTerm hi1]

/-- The hyperplane-intersection graph `(approxGraph P L i)` (`\approx`) is regular of degree
`muFormula n s t i` for every `i < n`. -/
theorem approxGraph_isRegularOfDegree {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {i : ℕ} (hi : i < n)
    [(approxGraph P L i).LocallyFinite] :
    (approxGraph P L i).IsRegularOfDegree (muFormula n s t i) := by
  intro I
  have hdeg_approx : (approxGraph P L i).degree I =
      Nat.card ((approxGraph P L i).neighborSet I) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  classical
  have := finite_singularSubspace (P := P) (L := L)
  let ePart : (approxGraph P L i).neighborSet I ≃
      { I' : RankSubspace P L i //
          (approxGraph P L i).Adj I I' ∧ ¬ (perpGraph P L i).Adj I I' } ⊕
        { I' : RankSubspace P L i // (perpAndApproxGraph P L i).Adj I I' } :=
    { toFun := fun ⟨I', hI'⟩ ↦ by
        rw [SimpleGraph.mem_neighborSet] at hI'
        by_cases hp : (perpGraph P L i).Adj I I'
        · exact Sum.inr ⟨I', perpAndApproxGraph_adj_iff.mpr ⟨hp, hI'⟩⟩
        · exact Sum.inl ⟨I', hI', hp⟩
      invFun := fun
        | Sum.inl ⟨I', ha, _⟩ => ⟨I', ha⟩
        | Sum.inr ⟨I', ha⟩ => ⟨I', (perpAndApproxGraph_adj_iff.mp ha).2⟩
      left_inv := fun ⟨I', hI'⟩ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun
        | Sum.inl ⟨I', ha, hnp⟩ => by
          dsimp only
          split_ifs
          rfl
        | Sum.inr ⟨I', ha⟩ => by
          have hp := (perpAndApproxGraph_adj_iff.mp ha).1
          dsimp only
          split_ifs
          rfl }
  have hdeg_meet :
      Nat.card { I' : RankSubspace P L i // (perpAndApproxGraph P L i).Adj I I' } =
        nuFormula n s t i := by
    have : Fintype (RankSubspace P L i) := Fintype.ofFinite _
    have hreg := perpAndApproxGraph_isRegularOfDegree (P := P) (L := L) hi I
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hreg
    exact hreg
  rw [hdeg_approx, Nat.card_congr ePart, Nat.card_sum, natCard_approx_not_perp hi I, hdeg_meet,
    muFormula_eq_lambdaFormula_add_nuFormula hFPS.two_le_s hi]

end HyperplaneAndMeetGraphDegrees

section GraphNonIsomorphism

private lemma rankSubspace_not_isIso_of_regular_lt {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i j : ℕ} (hij : i < j) (hj : j < n)
    {Gᵢ : SimpleGraph (RankSubspace P L i)} {Gⱼ : SimpleGraph (RankSubspace P L j)}
    {dᵢ dⱼ : ℕ}
    (hᵢ : ∀ [Gᵢ.LocallyFinite], Gᵢ.IsRegularOfDegree dᵢ)
    (hⱼ : ∀ [Gⱼ.LocallyFinite], Gⱼ.IsRegularOfDegree dⱼ)
    (hlt : dⱼ < dᵢ) :
    IsEmpty (Gᵢ ≃g Gⱼ) := by
  classical
  have := finite_singularSubspace (P := P) (L := L)
  have : Fintype (RankSubspace P L i) := Fintype.ofFinite _
  have : Fintype (RankSubspace P L j) := Fintype.ofFinite _
  have : Nonempty (RankSubspace P L i) := nonempty_rankSubspace (P := P) (L := L) (by omega)
  exact not_isIso_of_regular_ne hᵢ hⱼ (ne_of_gt hlt)

/-- For `(n - 2)/2 ≤ i < j < n`, `(perpGraph P L i)` and `(perpGraph P L j)` are not
isomorphic. -/
theorem perpGraph_not_isIso_of_le_sub {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {i j : ℕ} (hni : n ≤ 2 * i + 2)
    (hij : i < j) (hj : j < n) :
    IsEmpty (perpGraph P L i ≃g perpGraph P L j) :=
  rankSubspace_not_isIso_of_regular_lt hij hj
    (fun {_} ↦ perpGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    (fun {_} ↦ perpGraph_isRegularOfDegree (P := P) (L := L) hj)
    (kappaFormula_lt_of_le_sub hFPS.two_le_s hFPS.one_le_t hni hij hj)

/-- For `(n - 2)/2 ≤ i < j < n`, `(perpOrApproxGraph P L i)` and `(perpOrApproxGraph P L j)`
are not isomorphic. -/
theorem perpOrApproxGraph_not_isIso_of_le_sub {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {i j : ℕ} (hni : n ≤ 2 * i + 2)
    (hij : i < j) (hj : j < n) :
    IsEmpty (perpOrApproxGraph P L i ≃g perpOrApproxGraph P L j) :=
  rankSubspace_not_isIso_of_regular_lt hij hj
    (fun {_} ↦ perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    (fun {_} ↦ perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) hj)
    (chiFormula_lt_of_le_sub hFPS.two_le_s hFPS.one_le_t hni hij hj)

/-- For `3 ≤ n` and `(n - 2)/2 ≤ i < j < n`, `(perpMaxGraph P L i)` and
`(perpMaxGraph P L j)` are not isomorphic. -/
theorem perpMaxGraph_not_isIso_of_le_sub {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] (hn : 3 ≤ n) {i j : ℕ} (hni : n ≤ 2 * i + 2)
    (hij : i < j) (hj : j < n) :
    IsEmpty (perpMaxGraph P L i ≃g perpMaxGraph P L j) :=
  rankSubspace_not_isIso_of_regular_lt hij hj
    (fun {_} ↦ perpMaxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    (fun {_} ↦ perpMaxGraph_isRegularOfDegree (P := P) (L := L) hj)
    (xiFormula_lt_of_lt hn hFPS.two_le_s hFPS.one_le_t hni hij hj)

/-- For all `i < j < n`, `(approxGraph P L i)` and `(approxGraph P L j)` are not isomorphic. -/
theorem approxGraph_not_isIso_of_lt {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {i j : ℕ} (hij : i < j) (hj : j < n) :
    IsEmpty (approxGraph P L i ≃g approxGraph P L j) :=
  rankSubspace_not_isIso_of_regular_lt hij hj
    (fun {_} ↦ approxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    (fun {_} ↦ approxGraph_isRegularOfDegree (P := P) (L := L) hj)
    (muFormula_lt_of_lt hFPS.two_le_s hFPS.one_le_t hij hj)

/-- For all `i < j < n`, `(perpAndApproxGraph P L i)` and `(perpAndApproxGraph P L j)` are
not isomorphic. -/
theorem perpAndApproxGraph_not_isIso_of_lt {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {i j : ℕ} (hij : i < j) (hj : j < n) :
    IsEmpty (perpAndApproxGraph P L i ≃g perpAndApproxGraph P L j) :=
  rankSubspace_not_isIso_of_regular_lt hij hj
    (fun {_} ↦ perpAndApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    (fun {_} ↦ perpAndApproxGraph_isRegularOfDegree (P := P) (L := L) hj)
    (nuFormula_lt_of_lt hFPS.two_le_s hFPS.one_le_t hij hj)

end GraphNonIsomorphism

end Papers.arxiv_2105_12616
