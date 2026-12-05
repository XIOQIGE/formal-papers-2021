module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09716.Theorem1
public import Papers.arxiv_2109_09716.Theorem2

import PaperLib.Topology.Compactness.FeeblyCompact
import Mathlib.Topology.UnitInterval

/-!
# Propositions 2–3 (``, ``) and Main Theorems (``,
  ``, `(b)`)

Formalizes unconditionally under standard Lean axioms the remaining propositions and main theorems
of Evgenii Reznichenko, *Functions on products of pseudocompact spaces* (`arXiv:2109.09716`):

1. **Proposition (``, `scfps.tex` lines 235–238, Reznichenko 1994 Prop. 1.12 /
   Reznichenko–Uspenskij 1998 Thm. 3.27)**: every continuous real-valued function on a product
   $X_1 \times X_2$ of pseudocompact Tychonoff spaces extends to a separately continuous function
   on $\beta X_1 \times \beta X_2$
   (`extendsSeparatelyContinuous₂_of_continuous_of_isPseudocompact`).
2. **Proposition (``, lines 245–248)**: every $2$-separately continuous function on a
   product of pseudocompact Tychonoff spaces is $2$-$\beta$-extendable
   (`isNBetaExtendable_two_of_isNSeparatelyContinuous_two`).
3. **Theorem 3 (``, lines 567–570)**: every $2$-separately continuous function on a
   finite product of pseudocompact Tychonoff spaces extends to a separately continuous function on
   $\prod_{i=1}^n \beta X_i$ (`extendsSeparatelyContinuousPi_of_isNSeparatelyContinuous_two`,
   `theorem_t2`).
4. **Theorem 4 (``, lines 574–577) and Theorem 1(b) (`(b)`, lines 118, 125)**:
   every continuous real-valued function on a finite product of pseudocompact Tychonoff spaces
   extends to a separately continuous function on $\prod_{i=1}^n \beta X_i$
   (`extendsSeparatelyContinuousPi_of_continuous_of_isPseudocompact`, `theorem_t3`,
   `theorem_ti_b`).
5. **Non-degenerate joint-hypothesis witnesses**: concrete nontrivial instantiations of the
   headline theorems on non-empty, non-subsingleton compact Tychonoff spaces (`unitInterval`) and
   non-constant functions (`nonVacuity_mainTheorems_unitInterval`,
   `nonVacuity_proposition_p1_unitInterval`).

## Main declarations

- `Papers.arxiv_2109_09716.extendsSeparatelyContinuous₂_of_continuous_of_isPseudocompact`:
  Section 2 Proposition (``).
- `Papers.arxiv_2109_09716.isNBetaExtendable_two_of_isNSeparatelyContinuous_two`: Section 3
  Proposition (``).
- `Papers.arxiv_2109_09716.extendsSeparatelyContinuousPi_of_isNBetaExtendable_two`: indexed
  finite-product form of Theorem 2 (``).
- `Papers.arxiv_2109_09716.extendsSeparatelyContinuousPi_of_isNSeparatelyContinuous_two`,
  `Papers.arxiv_2109_09716.theorem_t2`: Section 4 Theorem 3 (``).
- `Papers.arxiv_2109_09716.extendsSeparatelyContinuousPi_of_continuous_of_isPseudocompact`,
  `Papers.arxiv_2109_09716.theorem_t3`, `Papers.arxiv_2109_09716.theorem_ti_b`: Section 4
  Theorem 4 (``) and Section 1 Theorem 1(b) (``).
- `Papers.arxiv_2109_09716.nonVacuity_mainTheorems_unitInterval`,
  `Papers.arxiv_2109_09716.nonVacuity_proposition_p1_unitInterval`: non-degenerate
  joint-hypothesis witnesses.

## Source correspondence

- `scfps.tex`:
  - Section 1 Theorem 1 (`(b)`, lines 113–118, 125): `theorem_ti_b`.
  - Section 2 Proposition (``, lines 235–238):
    `extendsSeparatelyContinuous₂_of_continuous_of_isPseudocompact`.
  - Section 3 Proposition (``, lines 245–248):
    `isNBetaExtendable_two_of_isNSeparatelyContinuous_two`.
  - Section 4 Theorem 3 (``, lines 567–570):
    `extendsSeparatelyContinuousPi_of_isNSeparatelyContinuous_two`, `theorem_t2`.
  - Section 4 Theorem 4 (``, lines 574–577):
    `extendsSeparatelyContinuousPi_of_continuous_of_isPseudocompact`, `theorem_t3`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section PropositionEcf2

private structure Ecf2StepData {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (Φ : X₁ × X₂ → ℝ) (tildePhi : X₁ × StoneCech X₂ → ℝ) (x₀ : X₁) (y₂ : StoneCech X₂)
    (c ε : ℝ) where
  U : Set X₁
  U_open : IsOpen U
  x₀_mem : x₀ ∈ U
  a : X₁
  a_mem : a ∈ U
  jump : ε ≤ |tildePhi (a, y₂) - c|
  prev : List X₁
  b : X₂
  close_x₀_b : |Φ (x₀, b) - c| < ε / 8
  close_prev_b : ∀ x ∈ prev, |Φ (x, b) - tildePhi (x, y₂)| < ε / 8
  U' : Set X₁
  V' : Set X₂
  U'_open : IsOpen U'
  V'_open : IsOpen V'
  x₀_U' : x₀ ∈ U'
  b_V' : b ∈ V'
  close_joint : ∀ p ∈ U' ×ˢ V', |Φ p - Φ (x₀, b)| < ε / 8
  U_next : Set X₁
  U_next_open : IsOpen U_next
  x₀_next : x₀ ∈ U_next
  U_next_sub_U : U_next ⊆ U
  U_next_sub_U' : U_next ⊆ U'
  V : Set X₂
  V_open : IsOpen V
  b_V : b ∈ V
  V_sub_V' : V ⊆ V'
  close_prev_V : ∀ x ∈ prev, ∀ y ∈ V, |Φ (x, y) - Φ (x, b)| < ε / 8

private noncomputable def ecf2Step {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : Continuous Φ) {tildePhi : X₁ × StoneCech X₂ → ℝ}
    (htilde_right : ∀ x₁ : X₁, Continuous fun z : StoneCech X₂ ↦ tildePhi (x₁, z))
    (htilde_ext : ∀ (x₁ : X₁) (x₂ : X₂), tildePhi (x₁, stoneCechUnit x₂) = Φ (x₁, x₂))
    {x₀ : X₁} {y₂ : StoneCech X₂} {c ε : ℝ} (hε : 0 < ε) (hc : tildePhi (x₀, y₂) = c)
    (hjump : ∀ U ∈ 𝓝 x₀, ∃ a ∈ U, ε ≤ |tildePhi (a, y₂) - c|)
    (U : Set X₁) (hUo : IsOpen U) (hx₀ : x₀ ∈ U) (prev0 : List X₁) :
    Ecf2StepData Φ tildePhi x₀ y₂ c ε := by
  classical
  have hex_a : ∃ a ∈ U, ε ≤ |tildePhi (a, y₂) - c| := hjump U (hUo.mem_nhds hx₀)
  let a : X₁ := Classical.choose hex_a
  have ha_spec := Classical.choose_spec hex_a
  let prev : List X₁ := a :: prev0
  let W : Set (StoneCech X₂) :=
    {z : StoneCech X₂ | |tildePhi (x₀, z) - c| < ε / 8} ∩
      ⋂ x ∈ prev.toFinset, {z : StoneCech X₂ | |tildePhi (x, z) - tildePhi (x, y₂)| < ε / 8}
  have hWo : IsOpen W := by
    refine (isOpen_Iio.preimage
      (continuous_abs.comp ((htilde_right x₀).sub continuous_const))).inter
      (isOpen_biInter_finset fun x _ ↦ ?_)
    exact isOpen_Iio.preimage (continuous_abs.comp ((htilde_right x).sub continuous_const))
  have hy₂W : y₂ ∈ W := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, hc, sub_self, abs_zero]
      linarith
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro x _
      simpa [sub_self, abs_zero] using show 0 < ε / 8 by positivity
  have hex_b : ∃ b : X₂, stoneCechUnit b ∈ W := by
    obtain ⟨_, hz_bW, b, rfl⟩ := denseRange_stoneCechUnit.inter_open_nonempty W hWo ⟨y₂, hy₂W⟩
    exact ⟨b, hz_bW⟩
  let b : X₂ := Classical.choose hex_b
  have hbW : stoneCechUnit b ∈ W := Classical.choose_spec hex_b
  have hclose_x₀_b : |Φ (x₀, b) - c| < ε / 8 := by
    rw [← htilde_ext x₀ b]
    exact hbW.1
  have hclose_prev_b : ∀ x ∈ prev, |Φ (x, b) - tildePhi (x, y₂)| < ε / 8 := by
    intro x hx
    rw [← htilde_ext x b]
    exact Set.mem_iInter₂.mp hbW.2 x (List.mem_toFinset.mpr hx)
  have hnbhd : Φ ⁻¹' Metric.ball (Φ (x₀, b)) (ε / 8) ∈ 𝓝 (x₀, b) :=
    hΦ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnbhd
  let A : Set X₁ := Classical.choose hnbhd
  let B : Set X₂ := Classical.choose (Classical.choose_spec hnbhd).2
  have hA : A ∈ 𝓝 x₀ := (Classical.choose_spec hnbhd).1
  have hB := Classical.choose_spec (Classical.choose_spec hnbhd).2
  let U' : Set X₁ := interior A
  let V' : Set X₂ := interior B
  let V'' : Set X₂ :=
    ⋂ x ∈ prev.toFinset, {y : X₂ | |Φ (x, y) - Φ (x, b)| < ε / 8}
  have hV''o : IsOpen V'' := isOpen_biInter_finset fun x _ ↦
    isOpen_Iio.preimage
      (continuous_abs.comp
        ((hΦ.comp (continuous_const.prodMk continuous_id)).sub continuous_const))
  have hbV'' : b ∈ V'' := by
    simp only [V'', Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro _ _
    positivity
  refine
    { U := U
      U_open := hUo
      x₀_mem := hx₀
      a := a
      a_mem := ha_spec.1
      jump := ha_spec.2
      prev := prev
      b := b
      close_x₀_b := hclose_x₀_b
      close_prev_b := hclose_prev_b
      U' := U'
      V' := V'
      U'_open := isOpen_interior
      V'_open := isOpen_interior
      x₀_U' := mem_interior_iff_mem_nhds.mpr hA
      b_V' := mem_interior_iff_mem_nhds.mpr hB.1
      close_joint := fun p hp ↦ by
        have hp' : p ∈ A ×ˢ B := ⟨interior_subset hp.1, interior_subset hp.2⟩
        simpa [Metric.mem_ball, Real.dist_eq] using hB.2 hp'
      U_next := U ∩ U'
      U_next_open := hUo.inter isOpen_interior
      x₀_next := ⟨hx₀, mem_interior_iff_mem_nhds.mpr hA⟩
      U_next_sub_U := Set.inter_subset_left
      U_next_sub_U' := Set.inter_subset_right
      V := V' ∩ V''
      V_open := isOpen_interior.inter hV''o
      b_V := ⟨mem_interior_iff_mem_nhds.mpr hB.1, hbV''⟩
      V_sub_V' := Set.inter_subset_left
      close_prev_V := fun x hx y hy ↦
        Set.mem_iInter₂.mp hy.2 x (List.mem_toFinset.mpr hx) }

private lemma continuous_left_of_extends_right {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [T35Space X₁] [T35Space X₂]
    [TopologicalSpace.IsPseudocompact X₁] [TopologicalSpace.IsPseudocompact X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : Continuous Φ) {tildePhi : X₁ × StoneCech X₂ → ℝ}
    (htilde_right : ∀ x₁ : X₁, Continuous fun z : StoneCech X₂ ↦ tildePhi (x₁, z))
    (htilde_ext : ∀ (x₁ : X₁) (x₂ : X₂), tildePhi (x₁, stoneCechUnit x₂) = Φ (x₁, x₂))
    (y₂ : StoneCech X₂) :
    Continuous fun x₁ : X₁ ↦ tildePhi (x₁, y₂) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  by_contra hnot
  rw [ContinuousAt, (Metric.nhds_basis_ball (x := tildePhi (x₀, y₂))).tendsto_right_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hdisc⟩ := hnot
  let c : ℝ := tildePhi (x₀, y₂)
  have hjump : ∀ U ∈ 𝓝 x₀, ∃ a ∈ U, ε ≤ |tildePhi (a, y₂) - c| := fun U hU ↦ by
    obtain ⟨a, haU, hdist⟩ := Filter.frequently_iff.mp hdisc hU
    exact ⟨a, haU, not_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq, c] using hdist)⟩
  let st : ℕ → Ecf2StepData Φ tildePhi x₀ y₂ c ε :=
    Nat.rec (ecf2Step hΦ htilde_right htilde_ext hε rfl hjump Set.univ isOpen_univ trivial [])
      fun _ s ↦ ecf2Step hΦ htilde_right htilde_ext hε rfl hjump s.U_next s.U_next_open s.x₀_next
        s.prev
  have hst_U_succ : ∀ m : ℕ, (st (m + 1)).U = (st m).U_next := fun _ ↦ rfl
  have hst_prev_succ : ∀ m : ℕ, (st (m + 1)).prev = (st (m + 1)).a :: (st m).prev :=
    fun _ ↦ rfl
  have ha_mem_prev : ∀ {k n : ℕ}, k ≤ n → (st k).a ∈ (st n).prev := by
    intro k n hkn
    induction hkn with
    | refl =>
      cases k with
      | zero => exact List.mem_cons_self
      | succ m =>
        rw [hst_prev_succ]
        exact List.mem_cons_self
    | @step m _ ih =>
      rw [hst_prev_succ]
      exact List.mem_cons_of_mem _ ih
  have hU_antitone : ∀ {m n : ℕ}, m ≤ n → (st n).U ⊆ (st m).U := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      rw [hst_U_succ]
      exact (st k).U_next_sub_U.trans ih
  have hU_sub_U' : ∀ {n k : ℕ}, n < k → (st k).U ⊆ (st n).U' := by
    intro n k hnk
    have h1 : (st k).U ⊆ (st (n + 1)).U := hU_antitone (Nat.succ_le_of_lt hnk)
    rw [hst_U_succ] at h1
    exact h1.trans (st n).U_next_sub_U'
  have hP1 : ∀ {n k : ℕ}, n < k → ∀ x ∈ (st k).U, ∀ y ∈ (st n).V,
      |Φ (x, y) - c| < ε / 4 := by
    intro n k hnk x hx y hy
    have hjoint : |Φ (x, y) - Φ (x₀, (st n).b)| < ε / 8 :=
      (st n).close_joint (x, y) ⟨hU_sub_U' hnk hx, (st n).V_sub_V' hy⟩
    have hxb : |Φ (x₀, (st n).b) - c| < ε / 8 := (st n).close_x₀_b
    have htri := abs_sub_le (Φ (x, y)) (Φ (x₀, (st n).b)) c
    linarith
  have hP2 : ∀ {k n : ℕ}, k ≤ n → ∀ y ∈ (st n).V,
      3 * ε / 4 < |Φ ((st k).a, y) - c| := by
    intro k n hkn y hy
    have hmem : (st k).a ∈ (st n).prev := ha_mem_prev hkn
    have h1 : |Φ ((st k).a, y) - Φ ((st k).a, (st n).b)| < ε / 8 :=
      (st n).close_prev_V (st k).a hmem y hy
    have h2 : |Φ ((st k).a, (st n).b) - tildePhi ((st k).a, y₂)| < ε / 8 :=
      (st n).close_prev_b (st k).a hmem
    have hgap : ε ≤ |tildePhi ((st k).a, y₂) - c| := (st k).jump
    have htri := abs_sub_le (tildePhi ((st k).a, y₂)) (Φ ((st k).a, (st n).b)) c
    have htri2 := abs_sub_le (Φ ((st k).a, (st n).b)) (Φ ((st k).a, y)) c
    rw [abs_sub_comm (tildePhi ((st k).a, y₂)) (Φ ((st k).a, (st n).b))] at htri
    rw [abs_sub_comm (Φ ((st k).a, (st n).b)) (Φ ((st k).a, y))] at htri2
    linarith
  have hfc₂ : FeeblyCompactSpace X₂ := FeeblyCompactSpace.of_isPseudocompact
  obtain ⟨bstar, hbstar⟩ := (feeblyCompactSpace_iff_exists_clusterPt_open.mp hfc₂)
    (fun n ↦ (st n).V) (fun n ↦ (st n).V_open) (fun n ↦ ⟨(st n).b, (st n).b_V⟩)
  have hbstar_lower : ∀ k : ℕ, 5 * ε / 8 < |Φ ((st k).a, bstar) - c| := by
    intro k
    let Wk : Set X₂ := {y : X₂ | |Φ ((st k).a, y) - Φ ((st k).a, bstar)| < ε / 8}
    have hWko : IsOpen Wk := isOpen_Iio.preimage
      (continuous_abs.comp
        ((hΦ.comp (continuous_const.prodMk continuous_id)).sub continuous_const))
    have hbWk : bstar ∈ Wk := by
      simp only [Wk, Set.mem_ofPred_eq, sub_self, abs_zero]
      positivity
    obtain ⟨n, ⟨y, hyWk, hyVn⟩, hn_not⟩ :=
      ((hbstar Wk hWko hbWk).sdiff (Set.finite_lt_nat k)).nonempty
    have hkn : k ≤ n := Nat.le_of_not_lt fun hlt ↦ hn_not hlt
    have hy_lower : 3 * ε / 4 < |Φ ((st k).a, y) - c| := hP2 hkn y hyVn
    have hy_close : |Φ ((st k).a, y) - Φ ((st k).a, bstar)| < ε / 8 := hyWk
    have htri := abs_sub_le (Φ ((st k).a, y)) (Φ ((st k).a, bstar)) c
    linarith
  let A : ℕ → Set X₁ := fun k ↦
    (st k).U ∩ {x : X₁ | |Φ (x, bstar) - Φ ((st k).a, bstar)| < ε / 8}
  have hAo : ∀ k : ℕ, IsOpen (A k) := fun k ↦
    (st k).U_open.inter (isOpen_Iio.preimage
      (continuous_abs.comp
        ((hΦ.comp (continuous_id.prodMk continuous_const)).sub continuous_const)))
  have hAne : ∀ k : ℕ, (A k).Nonempty := fun k ↦ ⟨(st k).a, (st k).a_mem, by
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero]
    positivity⟩
  have hfc₁ : FeeblyCompactSpace X₁ := FeeblyCompactSpace.of_isPseudocompact
  obtain ⟨astar, hastar⟩ := feeblyCompactSpace_iff_exists_clusterPt_open.mp hfc₁ A hAo hAne
  have hlower_star : 3 * ε / 8 < |Φ (astar, bstar) - c| := by
    let G₀ : Set X₁ := {x : X₁ | |Φ (x, bstar) - Φ (astar, bstar)| < ε / 8}
    have hG₀o : IsOpen G₀ := isOpen_Iio.preimage
      (continuous_abs.comp
        ((hΦ.comp (continuous_id.prodMk continuous_const)).sub continuous_const))
    have haG₀ : astar ∈ G₀ := by
      simp only [G₀, Set.mem_ofPred_eq, sub_self, abs_zero]
      positivity
    obtain ⟨k, x, hxG₀, hxAk⟩ := (hastar G₀ hG₀o haG₀).nonempty
    have h1 : 5 * ε / 8 < |Φ ((st k).a, bstar) - c| := hbstar_lower k
    have h2 : |Φ (x, bstar) - Φ ((st k).a, bstar)| < ε / 8 := hxAk.2
    have h3 : |Φ (x, bstar) - Φ (astar, bstar)| < ε / 8 := hxG₀
    have htri1 := abs_sub_le (Φ ((st k).a, bstar)) (Φ (x, bstar)) c
    rw [abs_sub_comm (Φ ((st k).a, bstar)) (Φ (x, bstar))] at htri1
    have htri2 := abs_sub_le (Φ (x, bstar)) (Φ (astar, bstar)) c
    linarith
  have hupper_V : ∀ (n : ℕ), ∀ y ∈ (st n).V, |Φ (astar, y) - c| < 5 * ε / 16 := by
    intro n y hyVn
    let Gy : Set X₁ := {x : X₁ | |Φ (x, y) - Φ (astar, y)| < ε / 16}
    have hGyo : IsOpen Gy := isOpen_Iio.preimage
      (continuous_abs.comp
        ((hΦ.comp (continuous_id.prodMk continuous_const)).sub continuous_const))
    have haGy : astar ∈ Gy := by
      simp only [Gy, Set.mem_ofPred_eq, sub_self, abs_zero]
      positivity
    obtain ⟨k, ⟨x, hxGy, hxAk⟩, hk_not⟩ :=
      ((hastar Gy hGyo haGy).sdiff (Set.finite_le_nat n)).nonempty
    have hnk : n < k := Nat.lt_of_not_ge fun hle ↦ hk_not hle
    have h1 : |Φ (x, y) - c| < ε / 4 := hP1 hnk x hxAk.1 y hyVn
    have h2 : |Φ (x, y) - Φ (astar, y)| < ε / 16 := hxGy
    have htri := abs_sub_le (Φ (astar, y)) (Φ (x, y)) c
    rw [abs_sub_comm (Φ (astar, y)) (Φ (x, y))] at htri
    linarith
  have hupper_star : |Φ (astar, bstar) - c| < 3 * ε / 8 := by
    let H₀ : Set X₂ := {y : X₂ | |Φ (astar, y) - Φ (astar, bstar)| < ε / 16}
    have hH₀o : IsOpen H₀ := isOpen_Iio.preimage
      (continuous_abs.comp
        ((hΦ.comp (continuous_const.prodMk continuous_id)).sub continuous_const))
    have hbH₀ : bstar ∈ H₀ := by
      simp only [H₀, Set.mem_ofPred_eq, sub_self, abs_zero]
      positivity
    obtain ⟨n, y, hyH₀, hyVn⟩ := (hbstar H₀ hH₀o hbH₀).nonempty
    have h1 : |Φ (astar, y) - c| < 5 * ε / 16 := hupper_V n y hyVn
    have h2 : |Φ (astar, y) - Φ (astar, bstar)| < ε / 16 := hyH₀
    have htri := abs_sub_le (Φ (astar, bstar)) (Φ (astar, y)) c
    rw [abs_sub_comm (Φ (astar, bstar)) (Φ (astar, y))] at htri
    linarith
  linarith

/-- **Proposition (``, `scfps.tex` lines 235–238; Reznichenko 1994 Proposition 1.12,
Reznichenko–Uspenskij 1998 Theorem 3.27)**: if $X_1$ and $X_2$ are pseudocompact Tychonoff spaces,
then every continuous function $\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately
continuous function on $\beta X_1 \times \beta X_2$. -/
theorem extendsSeparatelyContinuous₂_of_continuous_of_isPseudocompact
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [T35Space X₁] [T35Space X₂]
    [hps₁ : TopologicalSpace.IsPseudocompact X₁] [hps₂ : TopologicalSpace.IsPseudocompact X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : Continuous Φ) :
    ExtendsSeparatelyContinuous₂ Φ := by
  by_cases hne₁ : Nonempty X₁
  · by_cases hne₂ : Nonempty X₂
    · have : Nonempty X₁ := hne₁
      have : Nonempty X₂ := hne₂
      have hM : ∀ x₁ : X₁, ∃ M : ℝ, 0 ≤ M ∧ ∀ x₂ : X₂, Φ (x₁, x₂) ∈ Set.Icc (-M) M := by
        intro x₁
        obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
          (hps₂.isBounded_range
            ⟨fun x₂ ↦ Φ (x₁, x₂), hΦ.comp (continuous_const.prodMk continuous_id)⟩)
        refine ⟨max M 0, le_max_right M 0, fun x₂ ↦ ?_⟩
        have hx : |Φ (x₁, x₂)| ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ⟨x₂, rfl⟩
        exact abs_le.mp (hx.trans (le_max_left M 0))
      choose M _ hMx using hM
      let φ₀ : ∀ x₁ : X₁, X₂ → Set.Icc (-M x₁) (M x₁) := fun x₁ x₂ ↦
        ⟨Φ (x₁, x₂), hMx x₁ x₂⟩
      have hφ₀_cont : ∀ x₁ : X₁, Continuous (φ₀ x₁) := fun x₁ ↦
        (hΦ.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      let hat_row : ∀ x₁ : X₁, StoneCech X₂ → Set.Icc (-M x₁) (M x₁) := fun x₁ ↦
        stoneCechExtend (hφ₀_cont x₁)
      let tildePhi : X₁ × StoneCech X₂ → ℝ := fun p ↦ (hat_row p.1 p.2).1
      have htilde_right : ∀ x₁ : X₁, Continuous fun z : StoneCech X₂ ↦ tildePhi (x₁, z) :=
        fun x₁ ↦ continuous_subtype_val.comp (continuous_stoneCechExtend (hφ₀_cont x₁))
      have htilde_ext : ∀ (x₁ : X₁) (x₂ : X₂), tildePhi (x₁, stoneCechUnit x₂) = Φ (x₁, x₂) := by
        intro x₁ x₂
        have hext : hat_row x₁ (stoneCechUnit x₂) = φ₀ x₁ x₂ :=
          stoneCechExtend_stoneCechUnit (hφ₀_cont x₁) x₂
        change (hat_row x₁ (stoneCechUnit x₂)).1 = Φ (x₁, x₂)
        rw [hext]
      have htilde_left : ∀ y₂ : StoneCech X₂, Continuous fun x₁ : X₁ ↦ tildePhi (x₁, y₂) :=
        continuous_left_of_extends_right hΦ htilde_right htilde_ext
      exact extends_both_of_extends_right ⟨tildePhi, ⟨htilde_left, htilde_right⟩, htilde_ext⟩
    · have : IsEmpty X₂ := not_nonempty_iff.mp hne₂
      have : IsEmpty (StoneCech X₂) := isEmpty_stoneCech
      refine ⟨fun p ↦ isEmptyElim p.2, ⟨fun y₂ ↦ isEmptyElim y₂, fun _ ↦ ?_⟩,
        fun _ x₂ ↦ isEmptyElim x₂⟩
      exact continuous_iff_continuousAt.mpr fun y₂ ↦ isEmptyElim y₂
  · have : IsEmpty X₁ := not_nonempty_iff.mp hne₁
    have : IsEmpty (StoneCech X₁) := isEmpty_stoneCech
    refine ⟨fun p ↦ isEmptyElim p.1, ⟨fun _ ↦ ?_, fun y₁ ↦ isEmptyElim y₁⟩,
      fun x₁ _ ↦ isEmptyElim x₁⟩
    exact continuous_iff_continuousAt.mpr fun y₁ ↦ isEmptyElim y₁

end PropositionEcf2

section PropositionEcf3AndMainTheorems

private lemma eqRec_congrArg_eval {α β : Type*} (f : α → β) {Z : β → Type*}
    (g : ∀ a, Z (f a)) {a₁ a₂ : α} (h : a₁ = a₂) (h' : f a₁ = f a₂) :
    Eq.rec (motive := fun y _ ↦ Z y) (g a₁) h' = g a₂ := by
  subst h
  rfl

private lemma continuous_eqRec {α : Type*} {Z : α → Type*} [∀ a, TopologicalSpace (Z a)]
    {a b : α} (h : a = b) :
    Continuous (fun x : Z a ↦ Eq.rec (motive := fun y _ ↦ Z y) x h) := by
  subst h
  exact continuous_id

private noncomputable def pairEquivSubset {A : Type*} (Y : A → Type*) [∀ α, TopologicalSpace (Y α)]
    {a b : A} (hab : a ≠ b) :
    Y a × Y b ≃ₜ (∀ u : ({a, b} : Set A), Y u.1) where
  toFun p u := by
    classical
    exact if hau : u.1 = a then hau.symm ▸ p.1
      else
        have hub : u.1 = b := Set.mem_singleton_iff.mp (Or.resolve_left u.2 hau)
        hub.symm ▸ p.2
  invFun f := (f ⟨a, Set.mem_insert a _⟩, f ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩)
  left_inv p := by
    classical
    ext
    · simp
    · simp [hab.symm]
  right_inv f := by
    classical
    ext ⟨u, hu⟩
    by_cases hau : u = a
    · subst hau
      simp
    · have hub : u = b := Set.mem_singleton_iff.mp (Or.resolve_left hu hau)
      subst hub
      simp [hab.symm]
  continuous_toFun := by
    classical
    refine continuous_pi fun ⟨u, hu⟩ ↦ ?_
    by_cases hau : u = a
    · subst hau
      simpa using continuous_fst
    · have hub : u = b := Set.mem_singleton_iff.mp (Or.resolve_left hu hau)
      subst hub
      simpa [hab.symm] using continuous_snd
  continuous_invFun := (continuous_apply _).prodMk (continuous_apply _)

private lemma pairEquivSubset_stoneCechUnit {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] {a b : A} (hab : a ≠ b) (xa : X a) (xb : X b) :
    pairEquivSubset (fun α ↦ StoneCech (X α)) hab (stoneCechUnit xa, stoneCechUnit xb) =
      fun u : ({a, b} : Set A) ↦ stoneCechUnit (pairEquivSubset X hab (xa, xb) u) := by
  classical
  ext ⟨u, hu⟩
  by_cases hau : u = a
  · subst hau
    simp [pairEquivSubset]
  · have hub : u = b := Set.mem_singleton_iff.mp (Or.resolve_left hu hau)
    subst hub
    simp [pairEquivSubset, hab.symm]

/-- **Proposition (``, `scfps.tex` lines 245–248)**: for pseudocompact Tychonoff spaces
$X_\alpha$ ($\alpha \in A$), every $2$-separately continuous function
$\Phi : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ is $2$-$\beta$-extendable. -/
theorem isNBetaExtendable_two_of_isNSeparatelyContinuous_two
    {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)] [∀ α, T35Space (X α)]
    [∀ α, TopologicalSpace.IsPseudocompact (X α)] {Φ : (∀ α, X α) → ℝ}
    (hΦ : IsNSeparatelyContinuous 2 Φ) :
    IsNBetaExtendable 2 Φ := by
  classical
  intro B hBfin hBcard y
  have hf_cont : Continuous (fiberRestrict B Φ y) := hΦ B hBfin hBcard y
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hBcard) with hlt2 | hcard2
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with hlt1 | hcard1
    · have hcard0 : B.ncard = 0 := by omega
      rw [Set.ncard_eq_zero hBfin] at hcard0
      subst hcard0
      refine ⟨fun _ ↦ fiberRestrict ∅ Φ y isEmptyElim, fun b ↦ isEmptyElim b, fun x ↦ ?_⟩
      exact congrArg (fiberRestrict ∅ Φ y) (Subsingleton.elim _ _)
    · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hcard1
      by_cases hne : Nonempty (X a)
      · have : Nonempty (X a) := hne
        let inj : X a → ∀ b : ({a} : Set A), X b.1 := fun x b ↦
          (Set.mem_singleton_iff.mp b.2).symm ▸ x
        have hinj_cont : Continuous inj := by
          refine continuous_pi fun ⟨b, hb⟩ ↦ ?_
          have hba : b = a := Set.mem_singleton_iff.mp hb
          subst hba
          simpa [inj] using continuous_id'
        let g₁ : X a → ℝ := fiberRestrict {a} Φ y ∘ inj
        have hg₁_cont : Continuous g₁ := hf_cont.comp hinj_cont
        have hps_a : TopologicalSpace.IsPseudocompact (X a) := inferInstance
        obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
          (hps_a.isBounded_range ⟨g₁, hg₁_cont⟩)
        let M' : ℝ := max M 0
        have hM' : ∀ x : X a, g₁ x ∈ Set.Icc (-M') M' := fun x ↦ by
          have hx : |g₁ x| ≤ M := by
            simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ⟨x, rfl⟩
          exact abs_le.mp (hx.trans (le_max_left M 0))
        let g₀ : X a → Set.Icc (-M') M' := fun x ↦ ⟨g₁ x, hM' x⟩
        have hg₀_cont : Continuous g₀ := hg₁_cont.subtype_mk _
        let hat_g : StoneCech (X a) → Set.Icc (-M') M' := stoneCechExtend hg₀_cont
        let hat_f : (∀ b : ({a} : Set A), StoneCech (X b.1)) → ℝ := fun z ↦
          (hat_g (z ⟨a, Set.mem_singleton a⟩)).1
        refine ⟨hat_f, fun b z ↦ ?_, fun x ↦ ?_⟩
        · have hb : b = ⟨a, Set.mem_singleton a⟩ :=
            Subtype.ext (Set.mem_singleton_iff.mp b.2)
          subst hb
          have heq : (fun u : StoneCech (X a) ↦
                hat_f (singleUpdate z ⟨a, Set.mem_singleton a⟩ u)) =
              fun u ↦ (hat_g u).1 := by
            ext u
            simp [hat_f, singleUpdate_self]
          change Continuous fun u ↦ hat_f (singleUpdate z ⟨a, Set.mem_singleton a⟩ u)
          rw [heq]
          exact continuous_subtype_val.comp (continuous_stoneCechExtend hg₀_cont)
        have hext : hat_g (stoneCechUnit (x ⟨a, Set.mem_singleton a⟩)) =
            g₀ (x ⟨a, Set.mem_singleton a⟩) :=
          stoneCechExtend_stoneCechUnit hg₀_cont (x ⟨a, Set.mem_singleton a⟩)
        change (hat_g (stoneCechUnit (x ⟨a, Set.mem_singleton a⟩))).1 = fiberRestrict {a} Φ y x
        rw [hext]
        dsimp only [g₀, g₁, Function.comp_apply]
        congr 1
        ext ⟨b, hb⟩
        have hba : b = a := Set.mem_singleton_iff.mp hb
        subst hba
        rfl
      · have : IsEmpty (X a) := not_nonempty_iff.mp hne
        have : IsEmpty (StoneCech (X a)) := isEmpty_stoneCech
        refine ⟨fun z ↦ isEmptyElim (z ⟨a, Set.mem_singleton a⟩),
          fun _ z ↦ isEmptyElim (z ⟨a, Set.mem_singleton a⟩),
          fun x ↦ isEmptyElim (x ⟨a, Set.mem_singleton a⟩)⟩
  · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard2
    let e := pairEquivSubset X hab
    let eBeta := pairEquivSubset (fun α ↦ StoneCech (X α)) hab
    let f₂ : X a × X b → ℝ := fiberRestrict {a, b} Φ y ∘ e
    have hf₂_cont : Continuous f₂ := hf_cont.comp e.continuous
    obtain ⟨g, hg_sc, hg_ext⟩ :=
      extendsSeparatelyContinuous₂_of_continuous_of_isPseudocompact hf₂_cont
    refine ⟨fun z ↦ g (eBeta.symm z), fun u z ↦ ?_, fun x ↦ ?_⟩
    · by_cases hne : ∀ v : ({a, b} : Set A), Nonempty (X v.1)
      · have : ∀ v : ({a, b} : Set A), Nonempty (X v.1) := hne
        have hu_cases : u.1 = a ∨ u.1 = b := u.2
        rcases hu_cases with hua | hub
        · have hu_eq : u = ⟨a, Set.mem_insert a _⟩ := Subtype.ext hua
          subst hu_eq
          have heq : (fun w : StoneCech (X a) ↦
                g (eBeta.symm (singleUpdate z ⟨a, Set.mem_insert a _⟩ w))) =
              fun w ↦ g (w, (eBeta.symm z).2) := by
            ext w
            congr 1
            ext
            · simp [eBeta, pairEquivSubset]
            · simp [eBeta, pairEquivSubset, hab.symm]
          change Continuous fun w ↦ g (eBeta.symm (singleUpdate z ⟨a, Set.mem_insert a _⟩ w))
          rw [heq]
          exact hg_sc.1 (eBeta.symm z).2
        · have hu_eq : u = ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩ := Subtype.ext hub
          subst hu_eq
          have heq : (fun w : StoneCech (X b) ↦
                g (eBeta.symm (singleUpdate z
                  ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩ w))) =
              fun w ↦ g ((eBeta.symm z).1, w) := by
            ext w
            congr 1
            ext
            · simp [eBeta, pairEquivSubset, hab]
            · simp [eBeta, pairEquivSubset]
          change Continuous fun w ↦
            g (eBeta.symm (singleUpdate z ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩ w))
          rw [heq]
          exact hg_sc.2 (eBeta.symm z).1
      · push Not at hne
        obtain ⟨v, hv⟩ := hne
        have : IsEmpty (X v.1) := hv
        have : IsEmpty (StoneCech (X v.1)) := isEmpty_stoneCech
        exact continuous_iff_continuousAt.mpr fun _ ↦ isEmptyElim (z v)
    · have hpair : eBeta.symm (fun u ↦ stoneCechUnit (x u)) =
          (stoneCechUnit (e.symm x).1, stoneCechUnit (e.symm x).2) := by
        apply eBeta.injective
        rw [eBeta.apply_symm_apply]
        have hunit := pairEquivSubset_stoneCechUnit X hab (e.symm x).1 (e.symm x).2
        have hsymm : e (e.symm x) = x := e.apply_symm_apply x
        simpa [eBeta, e, hsymm] using hunit.symm
      dsimp only
      rw [hpair, hg_ext (e.symm x).1 (e.symm x).2]
      dsimp only [f₂, Function.comp_apply]
      rw [e.apply_symm_apply]

/-- Indexed finite-product form of Theorem 2 (``): for any finite index type $\iota$
and pseudocompact spaces $X_i$ ($i \in \iota$), any $2$-$\beta$-extendable function
$\Phi : \prod_{i \in \iota} X_i \to \mathbb{R}$ extends to a separately continuous function on
$\prod_{i \in \iota} \beta X_i$. -/
theorem extendsSeparatelyContinuousPi_of_isNBetaExtendable_two {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace.IsPseudocompact (X i)]
    {Φ : (∀ i, X i) → ℝ} (hΦ : IsNBetaExtendable 2 Φ) :
    ExtendsSeparatelyContinuousPi Φ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let n : ℕ := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let Y : Fin n → Type _ := fun k ↦ X (e k)
  let Φ' : (∀ k, Y k) → ℝ := fun y ↦ Φ (fun i ↦ e.apply_symm_apply i ▸ y (e.symm i))
  have hΦ'_ext2 : IsNBetaExtendable 2 Φ' := by
    intro B hBfin hBcard y
    let B' : Set ι := e '' B
    have hB'fin : B'.Finite := hBfin.image e
    have hB'card : B'.ncard ≤ 2 := by
      rw [Set.ncard_image_of_injective B e.injective]
      exact hBcard
    let eB : B ≃ B' :=
      { toFun := fun k ↦ ⟨e k.1, ⟨k.1, k.2, rfl⟩⟩
        invFun := fun i ↦ ⟨e.symm i.1, by
          obtain ⟨k, hk, hki⟩ := i.2
          rw [← hki, e.symm_apply_apply]
          exact hk⟩
        left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
    let y' : ∀ c : (B'ᶜ : Set ι), X c.1 := fun c ↦
      have hcB : e.symm c.1 ∉ B := fun hmem ↦ c.2 ⟨e.symm c.1, hmem, e.apply_symm_apply c.1⟩
      Eq.rec (motive := fun j _ ↦ X j) (y ⟨e.symm c.1, hcB⟩) (e.apply_symm_apply c.1)
    obtain ⟨g, hg_sc, hg_ext⟩ := hΦ B' hB'fin hB'card y'
    let toB' : (∀ k : B, StoneCech (Y k.1)) → ∀ i : B', StoneCech (X i.1) := fun z i ↦
      Eq.rec (motive := fun j _ ↦ StoneCech (X j)) (z (eB.symm i)) (e.apply_symm_apply i.1)
    refine ⟨fun z ↦ g (toB' z), fun k z ↦ ?_, fun x ↦ ?_⟩
    · have heq : (fun u : StoneCech (Y k.1) ↦ g (toB' (singleUpdate z k u))) =
          fun u ↦ g (singleUpdate (toB' z) (eB k) u) := by
        ext u
        congr 1
        ext i
        by_cases hik : i = eB k
        · subst hik
          rw [singleUpdate_self]
          dsimp only [toB']
          have h1 : Eq.rec (motive := fun j _ ↦ StoneCech (X j))
                (singleUpdate z k u (eB.symm (eB k))) (e.apply_symm_apply (eB k).1) =
              singleUpdate z k u k :=
            eqRec_congrArg_eval (Z := fun j ↦ StoneCech (X j)) (fun b : B ↦ e b.1)
              (singleUpdate z k u) (eB.symm_apply_apply k) _
          rw [h1, singleUpdate_self]
        · have hne : eB.symm i ≠ k := fun h ↦ hik (eB.symm_apply_eq.mp h)
          dsimp only [toB']
          rw [singleUpdate_of_ne z hne, singleUpdate_of_ne (toB' z) hik]
      change Continuous fun u ↦ g (toB' (singleUpdate z k u))
      rw [heq]
      exact hg_sc (eB k) (toB' z)
    · let x' : ∀ i : B', X i.1 := fun i ↦
        Eq.rec (motive := fun j _ ↦ X j) (x (eB.symm i)) (e.apply_symm_apply i.1)
      have htoB' : toB' (fun k ↦ stoneCechUnit (x k)) = fun i ↦ stoneCechUnit (x' i) := by
        ext i
        dsimp only [toB', x']
        have hsc : ∀ {a b : ι} (h : a = b) (v : X a),
            Eq.rec (motive := fun j _ ↦ StoneCech (X j)) (stoneCechUnit v) h =
              stoneCechUnit (Eq.rec (motive := fun j _ ↦ X j) v h) := by
          intro a b h v
          subst h
          rfl
        exact hsc (e.apply_symm_apply i.1) (x (eB.symm i))
      dsimp only
      rw [htoB', hg_ext x']
      dsimp only [Φ', fiberRestrict_apply]
      congr 1
      ext i
      by_cases hiB' : i ∈ B'
      · have heB : e.symm i ∈ B := (eB.symm ⟨i, hiB'⟩).2
        rw [spliceSet_apply_of_mem hiB', spliceSet_apply_of_mem heB]
        rfl
      · have heB : e.symm i ∉ B := fun hmem ↦ hiB' ⟨e.symm i, hmem, e.apply_symm_apply i⟩
        rw [spliceSet_apply_of_notMem hiB', spliceSet_apply_of_notMem heB]
  obtain ⟨hatΦ', hhatΦ'_sc, hhatΦ'_ext⟩ := theorem_t1 hΦ'_ext2
  refine ⟨fun z ↦ hatΦ' (fun k ↦ z (e k)), fun i z ↦ ?_, fun x ↦ ?_⟩
  · let k : Fin n := e.symm i
    have heq : (fun u : StoneCech (X i) ↦ hatΦ' (fun m ↦ singleUpdate z i u (e m))) =
        fun u ↦ hatΦ' (singleUpdate (fun m ↦ z (e m)) k
          (Eq.rec (motive := fun j _ ↦ StoneCech (X j)) u (e.apply_symm_apply i).symm)) := by
      ext u
      congr 1
      ext m
      by_cases hmk : m = k
      · subst hmk
        rw [singleUpdate_self]
        dsimp only [k]
        exact (eqRec_congrArg_eval (Z := fun j ↦ StoneCech (X j)) id
          (singleUpdate z i u) (e.apply_symm_apply i).symm _).symm.trans
          (by rw [singleUpdate_self])
      · have hne : e m ≠ i := fun h ↦ hmk (e.eq_symm_apply.mpr h)
        rw [singleUpdate_of_ne z hne, singleUpdate_of_ne (fun m ↦ z (e m)) hmk]
    change Continuous fun u ↦ hatΦ' (fun m ↦ singleUpdate z i u (e m))
    rw [heq]
    exact (hhatΦ'_sc k (fun m ↦ z (e m))).comp
      (continuous_eqRec (Z := fun j ↦ StoneCech (X j)) (e.apply_symm_apply i).symm)
  · dsimp only
    rw [hhatΦ'_ext (fun k ↦ x (e k))]
    dsimp only [Φ']
    congr 1
    ext i
    exact eqRec_congrArg_eval (Z := X) id x (e.apply_symm_apply i) _

/-- Indexed finite-product form of **Theorem 3 (``, `scfps.tex` lines 567–570)**: for
any finite family of pseudocompact Tychonoff spaces $X_i$ ($i \in \iota$), every $2$-separately
continuous function $\Phi : \prod_{i \in \iota} X_i \to \mathbb{R}$ extends to a separately
continuous function on $\prod_{i \in \iota} \beta X_i$. -/
theorem extendsSeparatelyContinuousPi_of_isNSeparatelyContinuous_two {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)]
    [∀ i, TopologicalSpace.IsPseudocompact (X i)] {Φ : (∀ i, X i) → ℝ}
    (hΦ : IsNSeparatelyContinuous 2 Φ) :
    ExtendsSeparatelyContinuousPi Φ :=
  extendsSeparatelyContinuousPi_of_isNBetaExtendable_two
    (isNBetaExtendable_two_of_isNSeparatelyContinuous_two hΦ)

/-- **Theorem 3 (``, `scfps.tex` lines 567–570)**: let $X_1, \dots, X_n$ be
pseudocompact Tychonoff spaces and let $\Phi : \prod_{i=1}^n X_i \to \mathbb{R}$ be a
$2$-separately continuous function. Then $\Phi$ extends to a separately continuous function
$\hat{\Phi} : \prod_{i=1}^n \beta X_i \to \mathbb{R}$. -/
theorem theorem_t2 {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T35Space (X i)] [∀ i, TopologicalSpace.IsPseudocompact (X i)]
    {Φ : (∀ i, X i) → ℝ} (hΦ : IsNSeparatelyContinuous 2 Φ) :
    ExtendsSeparatelyContinuousPi Φ :=
  theorem_t1 (isNBetaExtendable_two_of_isNSeparatelyContinuous_two hΦ)

/-- Indexed finite-product form of **Theorem 4 (``, `scfps.tex` lines 574–577)**: for
any finite family of pseudocompact Tychonoff spaces $X_i$ ($i \in \iota$), every continuous
function $\Phi : \prod_{i \in \iota} X_i \to \mathbb{R}$ extends to a separately continuous
function on $\prod_{i \in \iota} \beta X_i$. -/
theorem extendsSeparatelyContinuousPi_of_continuous_of_isPseudocompact {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)]
    [∀ i, TopologicalSpace.IsPseudocompact (X i)] {Φ : (∀ i, X i) → ℝ} (hΦ : Continuous Φ) :
    ExtendsSeparatelyContinuousPi Φ :=
  extendsSeparatelyContinuousPi_of_isNSeparatelyContinuous_two
    (Continuous.isNSeparatelyContinuous hΦ 2)

/-- **Theorem 4 (``, `scfps.tex` lines 574–577)**: let $X_1, \dots, X_n$ be
pseudocompact Tychonoff spaces and let $\Phi : \prod_{i=1}^n X_i \to \mathbb{R}$ be continuous.
Then $\Phi$ extends to a separately continuous function
$\hat{\Phi} : \prod_{i=1}^n \beta X_i \to \mathbb{R}$. -/
theorem theorem_t3 {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T35Space (X i)] [∀ i, TopologicalSpace.IsPseudocompact (X i)]
    {Φ : (∀ i, X i) → ℝ} (hΦ : Continuous Φ) :
    ExtendsSeparatelyContinuousPi Φ :=
  theorem_t2 (Continuous.isNSeparatelyContinuous hΦ 2)

/-- **Theorem 1(b) (``, lines 118 & 125)**: if the Tychonoff spaces $X_1, \dots, X_n$
are pseudocompact and $\Phi : \prod_{i=1}^n X_i \to \mathbb{R}$ is continuous, then $\Phi$ extends
to a separately continuous function $\hat{\Phi} : \prod_{i=1}^n \beta X_i \to \mathbb{R}$. -/
theorem theorem_ti_b {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T35Space (X i)] [∀ i, TopologicalSpace.IsPseudocompact (X i)]
    {Φ : (∀ i, X i) → ℝ} (hΦ : Continuous Φ) :
    ExtendsSeparatelyContinuousPi Φ :=
  theorem_t3 hΦ

end PropositionEcf3AndMainTheorems

/-! ### Non-degenerate joint-hypothesis witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate joint-hypothesis witness for the $n$-factor extension theorems (`theorem_t1`,
`theorem_t2`, `theorem_t3`, `theorem_ti_a`, `theorem_ti_b`, `theorem_ti_c`, `assertion_a2`,
`assertion_a3`, `assertion_a4`, `corollary_c2`, `unlabelled_proposition_p2`) on $n = 4$ copies of
the unit interval $[0, 1]$ with the non-constant continuous sum function
$\Phi(x) = \sum_{i=0}^3 x_i$. -/
theorem nonVacuity_mainTheorems_unitInterval :
    let X : Fin 4 → Type := fun _ ↦ unitInterval
    let Φ : (∀ i, X i) → ℝ := fun x ↦ ∑ i : Fin 4, (x i : ℝ)
    (∀ i, Nonempty (X i)) ∧ (∀ i, Nontrivial (X i)) ∧
      (∀ i, T35Space (X i)) ∧ (∀ i, TopologicalSpace.IsPseudocompact (X i)) ∧
      (∀ i, CountablyCompactSpace (X i)) ∧ TopologicalSpace.IsPseudocompact (∀ i, X i) ∧
      Continuous Φ ∧ IsNSeparatelyContinuous 2 Φ ∧ IsNBetaExtendable 2 Φ ∧
      (∃ x y : ∀ i, X i, Φ x ≠ Φ y) ∧
      ExtendsSeparatelyContinuousPi Φ := by
  dsimp only
  let X : Fin 4 → Type := fun _ ↦ unitInterval
  let Φ : (∀ i, X i) → ℝ := fun x ↦ ∑ i : Fin 4, (x i : ℝ)
  have hps : ∀ i, TopologicalSpace.IsPseudocompact (X i) := fun _ ↦
    TopologicalSpace.isPseudocompact_iff.mpr fun f ↦ (isCompact_range f.continuous).isBounded
  have hps_prod : TopologicalSpace.IsPseudocompact (∀ i, X i) :=
    TopologicalSpace.isPseudocompact_iff.mpr fun f ↦ (isCompact_range f.continuous).isBounded
  have hcont : Continuous Φ := by
    dsimp only [Φ, X]
    fun_prop
  have h2sc : IsNSeparatelyContinuous 2 Φ :=
    Papers.arxiv_2109_09716.Continuous.isNSeparatelyContinuous hcont 2
  have h2be : IsNBetaExtendable 2 Φ := isNBetaExtendable_two_of_isNSeparatelyContinuous_two h2sc
  have hnonconst : ∃ x y : ∀ i, X i, Φ x ≠ Φ y := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩
    simp [Φ]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, hps,
    fun _ ↦ inferInstance, hps_prod, hcont, h2sc, h2be, hnonconst, theorem_t3 hcont⟩

/-- Non-degenerate joint-hypothesis witness for binary Proposition 1 (`proposition_p1_tfae` and
`proposition_p1_isEberleinCompact_iff`) on $X_1 = X_2 = [0, 1]$ with the non-constant product
function $\Phi(x_1, x_2) = x_1 x_2$. -/
theorem nonVacuity_proposition_p1_unitInterval :
    let Φ : unitInterval × unitInterval → ℝ := fun p ↦ (p.1 : ℝ) * (p.2 : ℝ)
    Nonempty unitInterval ∧ Nontrivial unitInterval ∧
      TopologicalSpace.IsPseudocompact unitInterval ∧
      (∃ p q : unitInterval × unitInterval, Φ p ≠ Φ q) ∧
      ExtendsSeparatelyContinuous₂ Φ ∧
      ∃ hΦ : TopologicalSpace.SeparatelyContinuous Φ,
        TopologicalSpace.IsEberleinCompact (Set.range (curryPointwise₂ hΦ)) := by
  dsimp only
  let Φ : unitInterval × unitInterval → ℝ := fun p ↦ (p.1 : ℝ) * (p.2 : ℝ)
  have hps : TopologicalSpace.IsPseudocompact unitInterval :=
    TopologicalSpace.isPseudocompact_iff.mpr fun f ↦ (isCompact_range f.continuous).isBounded
  have hcont : Continuous Φ :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hsc : TopologicalSpace.SeparatelyContinuous Φ :=
    TopologicalSpace.Continuous.separatelyContinuous hcont
  have hext : ExtendsSeparatelyContinuous₂ Φ :=
    extendsSeparatelyContinuous₂_of_continuous_of_isPseudocompact hcont
  have hnonconst : ∃ p q : unitInterval × unitInterval, Φ p ≠ Φ q := by
    refine ⟨(0, 0), (1, 1), ?_⟩
    simp [Φ]
  exact ⟨inferInstance, inferInstance, hps, hnonconst, hext, hsc,
    (proposition_p1_isEberleinCompact_iff hsc).mp hext⟩

end NonVacuityWitnesses

end Papers.arxiv_2109_09716
