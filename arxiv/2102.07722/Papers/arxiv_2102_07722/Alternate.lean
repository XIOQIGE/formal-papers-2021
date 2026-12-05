module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.BShift
public import Mathlib.Computability.MyhillNerode

/-!
# Alternate Bases: Greedy, Quasi-Greedy, Admissible, and Subshift Properties

Properties specific to periodic Cantor bases (alternate bases of length `p ≥ 1`):
non-pure-periodicity of `d_β(1)` (`pro:PurelyPeriodic`), characterization of ultimate periodicity
of `d_β^*(1)` within `p` recursive steps (`pro:NeverReach`), Parry's alternate-base admissibility
test (`prop:Parry2`), the `Y_{β,h}` decomposition (`prop:DY` and its corollary), the finite-union
prefix language formula `eq:UnionPref`, and the Myhill–Nerode bridge between sofic subshifts and
regular prefix languages, following Sections 7.1–7.3 of Émilie Charlier and Célia Cisternino,
*Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.IsAlternate.not_periodic_greedy_one`: Proposition
  `pro:PurelyPeriodic`.
* `CantorRealBase.finiteStepShift`, `CantorRealBase.allFiniteWithin`,
  `CantorRealBase.IsAlternate.isEventuallyPeriodic_quasiGreedyOne_iff`:
  Proposition `pro:NeverReach`.
* `CantorRealBase.IsAlternate.greedy_one_eq_iff`: Proposition `prop:Parry2`.
* `CantorRealBase.YWords`, `CantorRealBase.iUnion_YWords_eq_iUnion_XWords`,
  `CantorRealBase.IsAlternate.mem_greedyExpansions_iff_YWords_decomp`,
  `CantorRealBase.IsAlternate.mem_greedyExpansions_iff_YWords_cons`: `Y_{β,h}`, Proposition
  `prop:DY`, and Corollary (L1050–1052).
* `CantorRealBase.IsAlternate.prefixLanguage_betaSubshift_eq`,
  `CantorRealBase.subshift_isSofic_iff_isRegular_prefixLanguage`: Equation `eq:UnionPref` and
  regularity/soficity equivalence.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Sections 7.1–7.3:
* Proposition ``: `IsAlternate.not_periodic_greedy_one`.
* Proposition ``: `IsAlternate.isEventuallyPeriodic_quasiGreedyOne_iff`.
* Proposition ``: `IsAlternate.greedy_one_eq_iff`.
* Eq. L1015–1023, Proposition ``, Corollary (L1050–1052): `YWords`,
  `iUnion_YWords_eq_iUnion_XWords`, `IsAlternate.mem_greedyExpansions_iff_YWords_decomp`,
  `IsAlternate.mem_greedyExpansions_iff_YWords_cons`.
* Eq. `` and `Fac(Σ_β)` automaton setup:
  `IsAlternate.prefixLanguage_betaSubshift_eq`, `subshift_isSofic_iff_isRegular_prefixLanguage`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Shift periodicity helpers for alternate bases -/

theorem IsAlternate.shift_eq_self_of_dvd {β : CantorRealBase} {p k : ℕ}
    (hβ : β.IsAlternate p) (hk : p ∣ k) : β.shift k = β := by
  rw [hβ.shift_mod k, Nat.dvd_iff_mod_eq_zero.1 hk, shift_zero]

theorem IsAlternate.shift_eq_of_mod_eq {β : CantorRealBase} {p k m : ℕ}
    (hβ : β.IsAlternate p) (h : k % p = m % p) : β.shift k = β.shift m := by
  rw [hβ.shift_mod k, h, ← hβ.shift_mod m]

/-! ### Proposition `pro:PurelyPeriodic`: `d_β(1)` is never purely periodic -/

private lemma periodic_of_dvd {α : Type*} {f : ℕ → α} {q ℓ : ℕ}
    (hf : Function.Periodic f q) (hdvd : q ∣ ℓ) : Function.Periodic f ℓ := by
  obtain ⟨k, rfl⟩ := hdvd
  intro n
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]

/-- Proposition `pro:PurelyPeriodic`: for an alternate base `β` of length `p`, `d_β(1)` is not
purely periodic. -/
theorem IsAlternate.not_periodic_greedy_one {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) : ∀ q ≥ 1, ¬ Function.Periodic (β.greedy 1) q := by
  intro q hq hper
  let a := β.greedy 1
  let ℓ := Nat.lcm p q
  have hℓ_pos : 0 < ℓ := Nat.lcm_pos hβ.pos hq
  have hpℓ : p ∣ ℓ := Nat.dvd_lcm_left p q
  have hqℓ : q ∣ ℓ := Nat.dvd_lcm_right p q
  have hβℓ : β.shift ℓ = β := hβ.shift_eq_self_of_dvd hpℓ
  have hperℓ : Function.Periodic a ℓ := periodic_of_dvd hper hqℓ
  have hsh_a : SymbolicDynamics.FullShift.shift ℓ a = a := by
    ext n
    simpa [SymbolicDynamics.FullShift.shift_apply, Nat.add_comm] using hperℓ n
  have ha_rep : β.IsRep a 1 := β.isRep_greedy zero_le_one
  have hval_split := β.val_eq_fin_add_shift ha_rep.summable ℓ
  have hpre : (List.ofFn fun i : Fin ℓ ↦ a i) = InfiniteWord.infSlice a 0 ℓ := by
    simp [InfiniteWord.infSlice_def]
  rw [ha_rep.val_eq, hpre, hβℓ, hsh_a, ha_rep.val_eq] at hval_split
  let w : List ℕ := InfiniteWord.infSlice a 0 (ℓ - 1) ++ [a (ℓ - 1) + 1]
  have hw_val : β.finVal w = 1 := by
    have hfv_succ := β.finVal_infSlice_succ_right a 0 (ℓ - 1)
    rw [shift_zero, Nat.zero_add, Nat.sub_add_cancel hℓ_pos] at hfv_succ
    have hw_app := β.finVal_append (InfiniteWord.infSlice a 0 (ℓ - 1)) [a (ℓ - 1) + 1]
    simp only [InfiniteWord.length_infSlice, finVal_singleton, shift_apply,
      Nat.add_zero] at hw_app
    have hprod : β.partialProd ℓ = β (ℓ - 1) * β.partialProd (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ_pos, β.partialProd_succ]
      ring
    have hdiv : ((a (ℓ - 1) + 1 : ℕ) : ℝ) / β (ℓ - 1) / β.partialProd (ℓ - 1) =
        (a (ℓ - 1) : ℝ) / β.partialProd ℓ + 1 / β.partialProd ℓ := by
      push_cast
      rw [div_div, ← hprod, add_div]
    have hfv_eq : β.finVal w = β.finVal (InfiniteWord.infSlice a 0 ℓ) + 1 / β.partialProd ℓ := by
      dsimp only [w]
      rw [hw_app, hdiv, hfv_succ]
      ring
    linarith
  have hb_rep : β.IsRep (padZero w) 1 := by
    rw [← hw_val]
    exact β.isRep_padZero w
  have hb_lex : toLex (padZero w) ≤ toLex a :=
    β.toLex_le_greedy_one_of_isRep le_rfl hb_rep
  have ha_lt_b : toLex a < toLex (padZero w) := by
    refine toLex_lt_iff.2 ⟨ℓ - 1, fun j hj ↦ ?_, ?_⟩
    · have hjw : j < w.length := by
        simp [w]
        omega
      rw [padZero_apply_of_lt hjw, List.getElem_append_left (by simp [hj]),
        InfiniteWord.getElem_infSlice, Nat.zero_add]
    · have hℓw : ℓ - 1 < w.length := by simp [w]
      rw [padZero_apply_of_lt hℓw, List.getElem_append_right (by simp)]
      simp
  exact not_lt_of_ge hb_lex ha_lt_b

/-! ### Proposition `pro:NeverReach`: ultimate periodicity of `d_β^*(1)` -/

/-- Recursive shift position after `k` finite-word expansions in the definition of `d_β^*(1)`. -/
noncomputable def finiteStepShift (β : CantorRealBase) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let s := finiteStepShift β k
    let _ : Decidable (IsFiniteWord ((β.shift s).greedy 1)) := Classical.propDecidable _
    if IsFiniteWord ((β.shift s).greedy 1) then
      s + finiteLen ((β.shift s).greedy 1)
    else s

/-- Predicate asserting that the first `k` expansions `d_{β^{(s_j)}}(1)` (`j < k`) encountered in
the recursive definition of `d_β^*(1)` are finite. -/
def allFiniteWithin (β : CantorRealBase) : ℕ → Prop
  | 0 => True
  | k + 1 =>
    allFiniteWithin β k ∧ IsFiniteWord ((β.shift (finiteStepShift β k)).greedy 1)

theorem finiteStepShift_zero (β : CantorRealBase) : finiteStepShift β 0 = 0 := by
  rw [finiteStepShift]

theorem allFiniteWithin_zero (β : CantorRealBase) : allFiniteWithin β 0 ↔ True := Iff.rfl

theorem allFiniteWithin_succ (β : CantorRealBase) (k : ℕ) :
    allFiniteWithin β (k + 1) ↔
      allFiniteWithin β k ∧ IsFiniteWord ((β.shift (finiteStepShift β k)).greedy 1) := Iff.rfl

theorem allFiniteWithin_of_le {β : CantorRealBase} {j k : ℕ} (hjk : j ≤ k)
    (hk : allFiniteWithin β k) : allFiniteWithin β j := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    trivial
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact hk
    · exact ih (Nat.le_of_lt_succ hlt) hk.1

theorem finiteStepShift_lt_succ {β : CantorRealBase} {k : ℕ}
    (hk : IsFiniteWord ((β.shift (finiteStepShift β k)).greedy 1)) :
    finiteStepShift β k < finiteStepShift β (k + 1) := by
  rw [finiteStepShift]
  split_ifs
  have hpos := finiteLen_greedy_one_pos (β.shift (finiteStepShift β k)) hk
  omega

theorem finiteStepShift_strictMonoOn {β : CantorRealBase} {n : ℕ}
    (hn : allFiniteWithin β n) {j k : ℕ} (hjk : j < k) (hkn : k ≤ n) :
    finiteStepShift β j < finiteStepShift β k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk_fin : IsFiniteWord ((β.shift (finiteStepShift β k)).greedy 1) :=
      (allFiniteWithin_of_le hkn hn).2
    have hstep := finiteStepShift_lt_succ hk_fin
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hj_lt | rfl
    · exact (ih hj_lt (Nat.le_of_lt hkn)).trans hstep
    · exact hstep

theorem shift_finiteStepShift_quasiGreedyOne {β : CantorRealBase} {k : ℕ}
    (hk : allFiniteWithin β k) :
    SymbolicDynamics.FullShift.shift (finiteStepShift β k) β.quasiGreedyOne =
      (β.shift (finiteStepShift β k)).quasiGreedyOne := by
  induction k with
  | zero => simp [finiteStepShift_zero]
  | succ k ih =>
    have hk_prev : allFiniteWithin β k := hk.1
    have hk_fin : IsFiniteWord ((β.shift (finiteStepShift β k)).greedy 1) := hk.2
    have hsucc : finiteStepShift β (k + 1) =
        finiteStepShift β k + finiteLen ((β.shift (finiteStepShift β k)).greedy 1) := by
      rw [finiteStepShift]
      split_ifs
      rfl
    rw [hsucc, SymbolicDynamics.FullShift.shift_add, ih hk_prev,
      shift_finiteLen_quasiGreedyOne hk_fin, shift_shift]

private lemma exists_first_infinite_of_not_allFiniteWithin {β : CantorRealBase} {p : ℕ}
    (hnot : ¬ allFiniteWithin β p) :
    ∃ k < p, allFiniteWithin β k ∧
      IsInfiniteWord ((β.shift (finiteStepShift β k)).greedy 1) := by
  induction p with
  | zero => exact absurd trivial hnot
  | succ p ih =>
    by_cases hp : allFiniteWithin β p
    · refine ⟨p, Nat.lt_succ_self p, hp, ?_⟩
      rw [isInfiniteWord_iff]
      intro hfin
      exact hnot ⟨hp, hfin⟩
    · obtain ⟨k, hkp, hk1, hk2⟩ := ih hp
      exact ⟨k, hkp.trans (Nat.lt_succ_self p), hk1, hk2⟩

/-- Proposition `pro:NeverReach`: for an alternate base `β` of length `p`, `d_β^*(1)` is
ultimately periodic iff either an infinite `d_{β^{(s_k)}}(1)` with ultimately periodic
`d_{β^{(s_k)}}^*(1)` is reached within `< p` steps, or only finite expansions occur in the first
`p` steps. -/
theorem IsAlternate.isEventuallyPeriodic_quasiGreedyOne_iff {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) :
    SymbolicDynamics.FullShift.IsEventuallyPeriodic β.quasiGreedyOne ↔
      (∃ k < p, allFiniteWithin β k ∧
        IsInfiniteWord ((β.shift (finiteStepShift β k)).greedy 1) ∧
        SymbolicDynamics.FullShift.IsEventuallyPeriodic
          ((β.shift (finiteStepShift β k)).quasiGreedyOne)) ∨
      allFiniteWithin β p := by
  constructor
  · intro hper
    by_cases hp : allFiniteWithin β p
    · exact Or.inr hp
    · obtain ⟨k, hkp, hk_fin, hk_inf⟩ := exists_first_infinite_of_not_allFiniteWithin hp
      refine Or.inl ⟨k, hkp, hk_fin, hk_inf, ?_⟩
      rw [← shift_finiteStepShift_quasiGreedyOne hk_fin]
      exact (SymbolicDynamics.FullShift.isEventuallyPeriodic_shift_iff
        β.quasiGreedyOne (finiteStepShift β k)).2 hper
  · rintro (⟨k, _, hk_fin, _, hk_per⟩ | hp)
    · rw [← shift_finiteStepShift_quasiGreedyOne hk_fin] at hk_per
      exact (SymbolicDynamics.FullShift.isEventuallyPeriodic_shift_iff
        β.quasiGreedyOne (finiteStepShift β k)).1 hk_per
    · have hmaps : ∀ j ∈ Finset.range (p + 1), finiteStepShift β j % p ∈ Finset.range p :=
        fun j _ ↦ Finset.mem_range.2 (Nat.mod_lt _ hβ.pos)
      have hcard : (Finset.range p).card < (Finset.range (p + 1)).card := by
        simp [Finset.card_range]
      obtain ⟨j, hj, k, hk, hne, hmod⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      have hj_le : j ≤ p := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      have hk_le : k ≤ p := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      wlog hjk : j < k generalizing j k
      · exact this k hk j hj hne.symm hmod.symm hk_le hj_le (lt_of_le_of_ne (not_lt.1 hjk) hne.symm)
      have hs_lt : finiteStepShift β j < finiteStepShift β k :=
        finiteStepShift_strictMonoOn hp hjk hk_le
      let L := finiteStepShift β k - finiteStepShift β j
      have hL_pos : 1 ≤ L := by omega
      have hsk_eq : finiteStepShift β k = finiteStepShift β j + L := by omega
      have hpL : p ∣ L := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h1 : (finiteStepShift β j + L) % p = finiteStepShift β j % p := by
          rw [← hsk_eq, hmod]
        have h2 : (finiteStepShift β j % p + L % p) % p = finiteStepShift β j % p := by
          simpa [Nat.add_mod] using h1
        have hltp : L % p < p := Nat.mod_lt _ hβ.pos
        have hjlt : finiteStepShift β j % p < p := Nat.mod_lt _ hβ.pos
        rcases lt_or_ge (finiteStepShift β j % p + L % p) p with hsum | hsum
        · rw [Nat.mod_eq_of_lt hsum] at h2
          omega
        · rw [Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt (by omega)] at h2
          omega
      have hβ_eq : β.shift (finiteStepShift β k) = β.shift (finiteStepShift β j) := by
        rw [hsk_eq, ← shift_shift]
        exact (hβ.shift_isAlternate (finiteStepShift β j)).shift_eq_self_of_dvd hpL
      have hj_fin : allFiniteWithin β j := allFiniteWithin_of_le hj_le hp
      have hk_fin : allFiniteWithin β k := allFiniteWithin_of_le hk_le hp
      have hsh_per :
          SymbolicDynamics.FullShift.shift L ((β.shift (finiteStepShift β j)).quasiGreedyOne) =
            (β.shift (finiteStepShift β j)).quasiGreedyOne := by
        nth_rw 1 [← shift_finiteStepShift_quasiGreedyOne hj_fin]
        rw [← SymbolicDynamics.FullShift.shift_add, ← hsk_eq,
          shift_finiteStepShift_quasiGreedyOne hk_fin, hβ_eq]
      have hper_j : SymbolicDynamics.FullShift.IsEventuallyPeriodic
          ((β.shift (finiteStepShift β j)).quasiGreedyOne) := by
        refine SymbolicDynamics.FullShift.isEventuallyPeriodic_iff.2 ⟨L, hL_pos, 0, fun n _ ↦ ?_⟩
        have h0 := congrFun hsh_per n
        simpa [SymbolicDynamics.FullShift.shift_apply, Nat.add_comm] using h0
      rw [← shift_finiteStepShift_quasiGreedyOne hj_fin] at hper_j
      exact (SymbolicDynamics.FullShift.isEventuallyPeriodic_shift_iff
        β.quasiGreedyOne (finiteStepShift β j)).1 hper_j

/-! ### Proposition `prop:Parry2`: alternate-base Parry characterization for `d_β(1)` -/

/-- Proposition `prop:Parry2`: for an alternate base `β` of length `p`, a `β`-representation `a`
of `1` equals `d_β(1)` iff `σ^{p m}(a) <_{lex} a` for all `m ≥ 1` and
`σ^{p m + i}(a) <_{lex} d_{β^(i)}^*(1)` for all `m` and `1 ≤ i < p`. -/
theorem IsAlternate.greedy_one_eq_iff {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) {a : ℕ → ℕ} (ha : β.IsRep a 1) :
    a = β.greedy 1 ↔
      (∀ m ≥ 1, toLex (SymbolicDynamics.FullShift.shift (p * m) a) < toLex a) ∧
      (∀ m i : ℕ, 1 ≤ i → i < p →
        toLex (SymbolicDynamics.FullShift.shift (p * m + i) a) <
          toLex ((β.shift i).quasiGreedyOne)) := by
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro rfl
    have hcor := (β.greedy_eq_iff_forall_shift_lt_quasiGreedyOne hx1 ha).1 rfl
    refine ⟨fun m hm ↦ ?_, fun m i hi1 hip ↦ ?_⟩
    · have hpm : 1 ≤ p * m := Nat.mul_pos hβ.pos hm
      have hlt := hcor (p * m) hpm
      rw [hβ.shift_eq_self_of_dvd (dvd_mul_right p m)] at hlt
      exact hlt.trans_le β.toLex_quasiGreedyOne_le_greedy_one
    · have hpmi : 1 ≤ p * m + i := by omega
      have hlt := hcor (p * m + i) hpmi
      have hmod : (p * m + i) % p = i % p := by simp [Nat.add_mod]
      rw [hβ.shift_eq_of_mod_eq hmod] at hlt
      exact hlt
  · rintro ⟨h0, hi⟩
    have hle_greedy : toLex a ≤ toLex (β.greedy 1) :=
      β.toLex_le_greedy_one_of_isRep le_rfl ha
    have hnot_lt_qg : ¬ toLex a < toLex β.quasiGreedyOne := by
      intro hlt_a
      have hall_n : ∀ n : ℕ,
          toLex (SymbolicDynamics.FullShift.shift n a) < toLex ((β.shift n).quasiGreedyOne) := by
        intro n
        have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        rw [hdiv, hβ.shift_eq_of_mod_eq (m := n % p) (by simp [Nat.add_mod])]
        rcases Nat.eq_zero_or_pos (n % p) with hmod0 | hmodpos
        · rw [hmod0, Nat.add_zero, shift_zero]
          rcases Nat.eq_zero_or_pos (n / p) with hdiv0 | hdivpos
          · simpa [hdiv0] using hlt_a
          · exact (h0 (n / p) hdivpos).trans hlt_a
        · exact hi (n / p) (n % p) hmodpos (Nat.mod_lt n hβ.pos)
      have ha_exp : a ∈ β.greedyExpansions :=
        β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.2 hall_n
      obtain ⟨x, hx, rfl⟩ := mem_greedyExpansions_iff_exists.1 ha_exp
      have ha_val := ha.val_eq
      rw [β.val_greedy hx.1] at ha_val
      exact hx.2.ne ha_val
    have hqg_le : toLex β.quasiGreedyOne ≤ toLex a := not_lt.1 hnot_lt_qg
    by_cases hinf : IsInfiniteWord (β.greedy 1)
    · rw [β.quasiGreedyOne_eq_greedy_of_isInfiniteWord hinf] at hqg_le
      exact toLex_inj.1 (le_antisymm hle_greedy hqg_le)
    · have hfin : IsFiniteWord (β.greedy 1) := by rwa [isInfiniteWord_iff, not_not] at hinf
      let ℓ := finiteLen (β.greedy 1)
      have hℓ_pos : 0 < ℓ := finiteLen_greedy_one_pos β hfin
      have hsub_one_pos : 0 < β.greedy 1 (ℓ - 1) := greedy_one_finiteLen_sub_one_pos β hfin
      have hlex_Icc : ∀ {u v w : ℕ → ℕ} {n : ℕ},
          toLex u ≤ toLex v → toLex v ≤ toLex w → (∀ j < n, u j = w j) →
          (∀ j < n, v j = u j) ∧ u n ≤ v n ∧ v n ≤ w n := by
        intro u v w n huv hvw hpre
        have hlt_eq : ∀ j < n, v j = u j := by
          intro j hj
          induction j using Nat.strong_induction_on with
          | ind j ih =>
            have hpre_j : ∀ s < j, v s = u s := fun s hs ↦ ih s hs (hs.trans hj)
            have hvu : u j ≤ v j := by
              by_contra hlt_j
              exact not_lt_of_ge huv (toLex_lt_iff.2 ⟨j, hpre_j, Nat.lt_of_not_ge hlt_j⟩)
            have hvwj : v j ≤ w j := by
              by_contra hlt_j
              refine not_lt_of_ge hvw (toLex_lt_iff.2 ⟨j, fun s hs ↦ ?_, Nat.lt_of_not_ge hlt_j⟩)
              rw [← hpre s (hs.trans hj), hpre_j s hs]
            have huw : u j = w j := hpre j hj
            omega
        refine ⟨hlt_eq, ?_, ?_⟩
        · by_contra hlt_n
          exact not_lt_of_ge huv (toLex_lt_iff.2 ⟨n, hlt_eq, Nat.lt_of_not_ge hlt_n⟩)
        · by_contra hlt_n
          refine not_lt_of_ge hvw (toLex_lt_iff.2 ⟨n, fun s hs ↦ ?_, Nat.lt_of_not_ge hlt_n⟩)
          rw [← hpre s hs, hlt_eq s hs]
      have hqg_pre : ∀ j < ℓ - 1, β.quasiGreedyOne j = β.greedy 1 j :=
        fun j hj ↦ quasiGreedyOne_apply_lt_sub_one hfin hj
      have ha_pre := hlex_Icc hqg_le hle_greedy hqg_pre
      have hqg_last : β.quasiGreedyOne (ℓ - 1) = β.greedy 1 (ℓ - 1) - 1 :=
        quasiGreedyOne_apply_sub_one hfin
      have ha_last_cases : a (ℓ - 1) = β.greedy 1 (ℓ - 1) ∨
          a (ℓ - 1) = β.greedy 1 (ℓ - 1) - 1 := by
        have := ha_pre.2
        omega
      rcases ha_last_cases with h_eq_last | h_sub_last
      · ext n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          rcases lt_or_ge n ℓ with hn | hn
          · rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : n < ℓ - 1 + 1)) with h1 | h1
            · rw [ha_pre.1 n h1, hqg_pre n h1]
            · rw [h1, h_eq_last]
          · have hzero : β.greedy 1 n = 0 := apply_eq_zero_of_finiteLen_le hfin hn
            rw [hzero]
            by_contra hne
            have hpos : 0 < a n := Nat.pos_of_ne_zero hne
            have hgt : toLex (β.greedy 1) < toLex a :=
              toLex_lt_iff.2 ⟨n, fun s hs ↦ (ih s hs).symm, hzero.symm ▸ hpos⟩
            exact not_lt_of_ge hle_greedy hgt
      · exfalso
        have ha_eq_qg_lt : ∀ j < ℓ, a j = β.quasiGreedyOne j := by
          intro j hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < ℓ - 1 + 1)) with h1 | h1
          · exact (ha_pre.1 j h1)
          · rw [h1, h_sub_last, hqg_last]
        have hsh_ℓ : toLex ((β.shift ℓ).quasiGreedyOne) ≤
            toLex (SymbolicDynamics.FullShift.shift ℓ a) := by
          rw [← shift_finiteLen_quasiGreedyOne hfin]
          exact (toLex_shift_le_of_prefix_eq (fun j hj ↦ (ha_eq_qg_lt j hj).symm)).2 hqg_le
        have hp_dvd : p ∣ ℓ := by
          rw [Nat.dvd_iff_mod_eq_zero]
          by_contra hmod_ne
          have hmod_pos : 1 ≤ ℓ % p := Nat.pos_of_ne_zero hmod_ne
          have hlt_i := hi (ℓ / p) (ℓ % p) hmod_pos (Nat.mod_lt ℓ hβ.pos)
          have hdiv : p * (ℓ / p) + ℓ % p = ℓ := Nat.div_add_mod ℓ p
          rw [hdiv, ← hβ.shift_mod ℓ] at hlt_i
          exact not_lt_of_ge hsh_ℓ hlt_i
        have hβℓ : β.shift ℓ = β := hβ.shift_eq_self_of_dvd hp_dvd
        have hqg_ℓ : SymbolicDynamics.FullShift.shift ℓ β.quasiGreedyOne = β.quasiGreedyOne := by
          rw [shift_finiteLen_quasiGreedyOne hfin, hβℓ]
        have hqg_mul : ∀ k : ℕ,
            SymbolicDynamics.FullShift.shift (k * ℓ) β.quasiGreedyOne = β.quasiGreedyOne := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.succ_mul, SymbolicDynamics.FullShift.shift_add, ih, hqg_ℓ]
        have hdiv_pos : 1 ≤ ℓ / p :=
          Nat.div_pos (Nat.le_of_dvd hℓ_pos hp_dvd) hβ.pos
        have hm_eq : p * (ℓ / p) = ℓ := Nat.mul_div_cancel' hp_dvd
        have hclaim : ∀ k : ℕ,
            toLex β.quasiGreedyOne ≤ toLex (SymbolicDynamics.FullShift.shift (k * ℓ) a) ∧
              ∀ j < ℓ, SymbolicDynamics.FullShift.shift (k * ℓ) a j = β.quasiGreedyOne j := by
          intro k
          induction k with
          | zero =>
            simpa using ⟨hqg_le, ha_eq_qg_lt⟩
          | succ k ih =>
            have hle_next : toLex β.quasiGreedyOne ≤
                toLex (SymbolicDynamics.FullShift.shift ((k + 1) * ℓ) a) := by
              rw [Nat.succ_mul, SymbolicDynamics.FullShift.shift_add]
              have h1 := (toLex_shift_le_of_prefix_eq (fun j hj ↦ (ih.2 j hj).symm)).2 ih.1
              rwa [hqg_ℓ] at h1
            have hk1_pos : 1 ≤ (k + 1) * (ℓ / p) := Nat.mul_pos (Nat.succ_pos k) hdiv_pos
            have hk_lt_a :
                toLex (SymbolicDynamics.FullShift.shift ((k + 1) * ℓ) a) < toLex a := by
              have hk_eq : (k + 1) * ℓ = p * ((k + 1) * (ℓ / p)) := by
                rw [Nat.mul_left_comm, hm_eq]
              rw [hk_eq]
              exact h0 ((k + 1) * (ℓ / p)) hk1_pos
            have hpre_next := hlex_Icc hle_next (hk_lt_a.le.trans hle_greedy) hqg_pre
            have hlast_le :
                SymbolicDynamics.FullShift.shift ((k + 1) * ℓ) a (ℓ - 1) ≤ a (ℓ - 1) := by
              by_contra hlt_last
              refine lt_asymm hk_lt_a (toLex_lt_iff.2 ⟨ℓ - 1, fun s hs ↦ ?_,
                Nat.lt_of_not_ge hlt_last⟩)
              rw [ha_pre.1 s hs, hpre_next.1 s hs]
            refine ⟨hle_next, fun j hj ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < ℓ - 1 + 1)) with h1 | h1
            · exact hpre_next.1 j h1
            · rw [h1]
              have h2 := hpre_next.2.1
              have h3 : a (ℓ - 1) = β.quasiGreedyOne (ℓ - 1) := by rw [h_sub_last, hqg_last]
              omega
        have ha_eq_qg : a = β.quasiGreedyOne := by
          ext n
          have hdiv : (n / ℓ) * ℓ + n % ℓ = n := Nat.div_add_mod' n ℓ
          have hlt := Nat.mod_lt n hℓ_pos
          have h1 := (hclaim (n / ℓ)).2 (n % ℓ) hlt
          have h2 := congrFun (hqg_mul (n / ℓ)) (n % ℓ)
          rw [SymbolicDynamics.FullShift.shift_apply] at h1 h2
          rw [← hdiv, h1, h2]
        have hlt_ℓ := h0 (ℓ / p) hdiv_pos
        rw [hm_eq, ha_eq_qg, hqg_ℓ] at hlt_ℓ
        exact lt_irrefl _ hlt_ℓ

/-! ### The `Y_{β,h}` decomposition (`prop:DY` and Corollary L1050–1052) -/

/-- The finite-word block set
`Y_{β,h} = {t_0 ⋯ t_{ℓ-2} s | ℓ ≥ 1, ℓ % p = h, s < t_{ℓ-1}}` where `t = d_β^*(1)`. -/
def YWords (β : CantorRealBase) (p h : ℕ) : Set (List ℕ) :=
  {u : List ℕ | ∃ ℓ s : ℕ, 1 ≤ ℓ ∧ ℓ % p = h ∧ s < β.quasiGreedyOne (ℓ - 1) ∧
    u = InfiniteWord.infSlice β.quasiGreedyOne 0 (ℓ - 1) ++ [s]}

theorem mem_YWords_iff {β : CantorRealBase} {p h : ℕ} {u : List ℕ} :
    u ∈ β.YWords p h ↔ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ % p = h ∧ u ∈ β.XWords ℓ := by
  simp only [YWords, mem_XWords_iff]
  constructor
  · rintro ⟨ℓ, s, hℓ, hmod, hs, rfl⟩
    exact ⟨ℓ, hℓ, hmod, s, hℓ, hs, rfl⟩
  · rintro ⟨ℓ, hℓ, hmod, s, _, hs, rfl⟩
    exact ⟨ℓ, s, hℓ, hmod, hs, rfl⟩

theorem length_pos_of_mem_YWords {β : CantorRealBase} {p h : ℕ} {u : List ℕ}
    (hu : u ∈ β.YWords p h) : 1 ≤ u.length := by
  obtain ⟨ℓ, hℓ, _, huX⟩ := mem_YWords_iff.1 hu
  rwa [length_eq_of_mem_XWords huX]

theorem length_mod_of_mem_YWords {β : CantorRealBase} {p h : ℕ} {u : List ℕ}
    (hu : u ∈ β.YWords p h) : u.length % p = h := by
  obtain ⟨ℓ, _, hmod, huX⟩ := mem_YWords_iff.1 hu
  rwa [length_eq_of_mem_XWords huX]

theorem YWords_eq_empty_iff {β : CantorRealBase} {p h : ℕ} :
    β.YWords p h = ∅ ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ % p = h → β.quasiGreedyOne (ℓ - 1) = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro he ℓ hℓ hmod
    by_contra hne
    exact he _ (mem_YWords_iff.2 ⟨ℓ, hℓ, hmod,
      mem_XWords_iff.2 ⟨0, hℓ, Nat.pos_of_ne_zero hne, rfl⟩⟩)
  · intro h0 u hu
    obtain ⟨ℓ, s, hℓ, hmod, hs, _⟩ := hu
    have := h0 ℓ hℓ hmod
    omega

/-- Partition equality `⋃ h < p, Y_{β,h} = ⋃ ℓ ≥ 1, X_{β,ℓ}`. -/
theorem iUnion_YWords_eq_iUnion_XWords (β : CantorRealBase) {p : ℕ} (hp : 0 < p) :
    (⋃ h ∈ Finset.range p, β.YWords p h) = ⋃ ℓ ≥ 1, β.XWords ℓ := by
  ext u
  simp only [Set.mem_iUnion, Finset.mem_range, mem_YWords_iff, exists_prop]
  constructor
  · rintro ⟨h, _, ℓ, hℓ, _, hu⟩
    exact ⟨ℓ, hℓ, hu⟩
  · rintro ⟨ℓ, hℓ, hu⟩
    exact ⟨ℓ % p, Nat.mod_lt ℓ hp, ℓ, hℓ, rfl, hu⟩

/-- Proposition `prop:DY`: for an alternate base `β` of length `p`, `D_β` is the set of infinite
concatenations `u_0 u_1 u_2 ⋯` with `h_k < p` and `u_k ∈ Y_{β^{(h_0 + ⋯ + h_{k-1})}, h_k}`. -/
theorem IsAlternate.mem_greedyExpansions_iff_YWords_decomp {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔
      ∃ (h : ℕ → ℕ) (u : ℕ → List ℕ),
        (∀ k : ℕ, h k < p ∧
          u k ∈ (β.shift (∑ j ∈ Finset.range k, h j)).YWords p (h k)) ∧
        a = concatWords u := by
  rw [β.mem_greedyExpansions_iff_XWords_decomp]
  constructor
  · rintro ⟨ℓ, u, hu, rfl⟩
    let h : ℕ → ℕ := fun k ↦ ℓ k % p
    have hsum_mod : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, ℓ j) % p = (∑ j ∈ Finset.range k, h j) % p := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [Finset.sum_range_succ, Nat.add_mod, ih, h, Nat.mod_mod]
    refine ⟨h, u, fun k ↦ ⟨Nat.mod_lt _ hβ.pos, ?_⟩, rfl⟩
    have hβ_eq := hβ.shift_eq_of_mod_eq (hsum_mod k)
    rw [← hβ_eq]
    exact mem_YWords_iff.2 ⟨ℓ k, (hu k).1, rfl, (hu k).2⟩
  · rintro ⟨h, u, hu, rfl⟩
    let ℓ : ℕ → ℕ := fun k ↦ (u k).length
    have hsum_mod : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, h j) % p = (∑ j ∈ Finset.range k, ℓ j) % p := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih,
          ← length_mod_of_mem_YWords (hu k).2, Nat.mod_mod]
        dsimp only [ℓ]
        rw [← Nat.add_mod]
    refine ⟨ℓ, u, fun k ↦ ⟨length_pos_of_mem_YWords (hu k).2, ?_⟩, rfl⟩
    obtain ⟨ℓk, _, _, huk⟩ := mem_YWords_iff.1 (hu k).2
    have hlen_k : ℓ k = ℓk := length_eq_of_mem_XWords huk
    rw [hlen_k, ← hβ.shift_eq_of_mod_eq (hsum_mod k)]
    exact huk

/-- Corollary (L1050–1052): `D_β = ⋃_{h = 0}^{p - 1} Y_{β,h} D_{β^{(h)}}`. -/
theorem IsAlternate.mem_greedyExpansions_iff_YWords_cons {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔
      ∃ h : ℕ, h < p ∧ ∃ u ∈ β.YWords p h,
        ∃ b ∈ (β.shift h).greedyExpansions, a = PiNat.prependWord u b := by
  rw [β.mem_greedyExpansions_iff_XWords_cons]
  constructor
  · rintro ⟨ℓ, hℓ, u, hu, b, hb, rfl⟩
    refine ⟨ℓ % p, Nat.mod_lt ℓ hβ.pos, u, mem_YWords_iff.2 ⟨ℓ, hℓ, rfl, hu⟩, b, ?_, rfl⟩
    rwa [← hβ.shift_mod ℓ]
  · rintro ⟨h, _, u, hu, b, hb, rfl⟩
    obtain ⟨ℓ, hℓ, hmod, huX⟩ := mem_YWords_iff.1 hu
    refine ⟨ℓ, hℓ, u, huX, b, ?_, rfl⟩
    rwa [hβ.shift_mod ℓ, hmod]

/-! ### Equation `eq:UnionPref` and Myhill–Nerode bridge to sofic subshifts -/

theorem IsAlternate.prefixLanguage_unionShiftGreedy_eq {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) :
    SymbolicDynamics.FullShift.prefixLanguage β.unionShiftGreedy =
      ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions) := by
  ext w
  simp only [SymbolicDynamics.FullShift.mem_prefixLanguage_iff, mem_unionShiftGreedy_iff,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ⟨n, hn⟩, haw⟩
    refine ⟨n % p, Nat.mod_lt n hβ.pos, a, ?_, haw⟩
    rwa [← hβ.shift_mod n]
  · rintro ⟨i, _, a, ha, haw⟩
    exact ⟨a, ⟨i, ha⟩, haw⟩

/-- Equation `eq:UnionPref`: for an alternate base `β` of length `p`,
`Fac(Σ_β) = ⋃_{i < p} Pref(D_{β^{(i)}})`. -/
theorem IsAlternate.prefixLanguage_betaSubshift_eq {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) :
    SymbolicDynamics.FullShift.prefixLanguage (β.betaSubshift : Set (ℕ → β.Alphabet)) =
      {u : List β.Alphabet |
        u.map Subtype.val ∈
          ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions)} := by
  ext u
  change u ∈ SymbolicDynamics.FullShift.prefixLanguage (β.betaSubshift : Set (ℕ → β.Alphabet)) ↔
    u.map Subtype.val ∈
      ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions)
  rw [β.mem_prefixLanguage_betaSubshift_iff, hβ.prefixLanguage_unionShiftGreedy_eq]

/-- A subshift `Y ⊆ A^ℕ` over a finite discrete alphabet is sofic iff its prefix/factor language
`prefixLanguage (Y : Set (ℕ → A))` is regular. -/
theorem subshift_isSofic_iff_isRegular_prefixLanguage {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (Y : SymbolicDynamics.FullShift.Subshift A ℕ) :
    Y.IsSofic ↔
      Language.IsRegular (SymbolicDynamics.FullShift.prefixLanguage (Y : Set (ℕ → A))) := by
  let L : Language A := SymbolicDynamics.FullShift.prefixLanguage (Y : Set (ℕ → A))
  have hleft_eq : ∀ u : List A,
      (L.leftQuotient u : Set (List A)) =
        SymbolicDynamics.FullShift.followerSet (Y : Set (ℕ → A)) u := by
    intro u
    ext v
    change v ∈ L.leftQuotient u ↔ v ∈ SymbolicDynamics.FullShift.followerSet (Y : Set (ℕ → A)) u
    rw [Language.mem_leftQuotient, SymbolicDynamics.FullShift.mem_followerSet_iff]
    rfl
  rw [SymbolicDynamics.FullShift.Subshift.isSofic_iff_finite_followerSetFamily]
  change (SymbolicDynamics.FullShift.followerSetFamily (Y : Set (ℕ → A))).Finite ↔ L.IsRegular
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  constructor
  · intro hfin
    have hsub : (fun x : Language A ↦ (x : Set (List A))) '' Set.range L.leftQuotient ⊆
        insert (∅ : Set (List A))
          (SymbolicDynamics.FullShift.followerSetFamily (Y : Set (ℕ → A))) := by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hleft_eq u]
      by_cases hu : u ∈ L
      · exact Set.mem_insert_of_mem _
          (SymbolicDynamics.FullShift.followerSet_mem_followerSetFamily hu)
      · left
        ext v
        change v ∈ SymbolicDynamics.FullShift.followerSet (Y : Set (ℕ → A)) u ↔
          v ∈ (∅ : Set (List A))
        rw [SymbolicDynamics.FullShift.mem_followerSet_iff, Set.mem_empty_iff_false, iff_false]
        intro huv
        exact hu (SymbolicDynamics.FullShift.mem_prefixLanguage_of_isPrefix
          (List.prefix_append u v) huv)
    exact ((hfin.insert ∅).subset hsub).of_finite_image (fun x _ y _ h ↦ h)
  · intro hfin
    have hsub : SymbolicDynamics.FullShift.followerSetFamily (Y : Set (ℕ → A)) ⊆
        (fun x : Language A ↦ (x : Set (List A))) '' Set.range L.leftQuotient := by
      rintro F hF
      obtain ⟨u, _, rfl⟩ :=
        SymbolicDynamics.FullShift.mem_followerSetFamily_iff.1 hF
      exact ⟨L.leftQuotient u, ⟨u, rfl⟩, hleft_eq u⟩
    exact (hfin.image _).subset hsub

theorem IsAlternate.isSofic_betaSubshift_iff_isRegular_prefixLanguage {β : CantorRealBase}
    {p : ℕ} (hβ : β.IsAlternate p) :
    β.betaSubshift.IsSofic ↔
      Language.IsRegular (SymbolicDynamics.FullShift.prefixLanguage
        (β.betaSubshift : Set (ℕ → β.Alphabet))) :=
  @subshift_isSofic_iff_isRegular_prefixLanguage β.Alphabet _ _ hβ.finite_alphabet_type
    β.betaSubshift

end CantorRealBase

end Papers.arxiv_2102_07722
