module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12431.StrategyChain

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strategy Reconstruction and Reduced-Order Nash Equilibrium Characterization

Formalization of the second half of Section 4.2 (`\label{ReductionSubsec}`, lines 433–483) and
Appendix `\ref{Reduced_proof}` (lines 832–843) of Kordonis, Lagos, and Papavassilopoulos
(`arXiv:2105.12431v1`) under standard Lean axioms:

- Augmented threshold grid `augmentedRho` ($0 = \rho_{k_0} \le \dots \le \rho_{k_{N+1}} = 1$),
  type-layer overlap mass `layerMass` ($\mu([\bar{i}_j, \bar{i}_{j+1}) \cap
  [\rho_{k_{n-1}}, \rho_{k_n}))$), and strategy reconstruction operator `reconstructDist`
  ($\tilde{\pi}(\rho)$, Corollary 2 `\label{Corollary_1}`, `\eqref{compute_pi}`), together with
  simplex membership `reconstructDist_mem_distSet`, the support bound
  `card_support_reconstructDist_le` ($\le M + N + 1$), and continuity
  `continuousOn_reconstructDist` across sorting ties.
- Five-step, three-type illustration (`example1_canonicalActions` and `example1_layerMass`,
  Example 1 at `dynamicGame_.tex:454-466` and Figure 2).
- Reduced-order merit function `reducedMerit` ($H(\rho)$, `\eqref{Redu_Eq}`) and Proposition 5
  (`\label{Reduced}`): inner-product identity `reducedMerit_eq_inner_excessCost`, nonnegativity
  `reducedMerit_nonneg`, continuity `continuousOn_reducedMerit`, equivalence
  `isNashEquilibrium_reconstructDist_iff_reducedMerit_eq_zero`, and global existence
  `exists_reducedMerit_eq_zero`.

## Main declarations

- `Papers.«arxiv-2105.12431».augmentedRho`, `Papers.«arxiv-2105.12431».layerMass`,
  `Papers.«arxiv-2105.12431».sum_layerMass_eq_typeMass`,
  `Papers.«arxiv-2105.12431».canonicalIdx`,
  `Papers.«arxiv-2105.12431».canonicalAction_injective_of_strictMono`,
  `Papers.«arxiv-2105.12431».type_action_measure_eq`,
  `Papers.«arxiv-2105.12431».type_canonicalAction_measure_eq`,
  `Papers.«arxiv-2105.12431».reconstructDist`,
  `Papers.«arxiv-2105.12431».reconstructDist_mem_distSet`,
  `Papers.«arxiv-2105.12431».reconstructDist_eq_of_isMonotoneExtremeProfile`,
  `Papers.«arxiv-2105.12431».card_support_reconstructDist_le`,
  `Papers.«arxiv-2105.12431».continuousOn_reconstructDist`.
- `Papers.«arxiv-2105.12431».example1_canonicalActions`,
  `Papers.«arxiv-2105.12431».example1_layerMass`.
- `Papers.«arxiv-2105.12431».reducedMerit`,
  `Papers.«arxiv-2105.12431».reducedMerit_eq_inner_excessCost`,
  `Papers.«arxiv-2105.12431».reducedMerit_nonneg`,
  `Papers.«arxiv-2105.12431».continuousOn_reducedMerit`,
  `Papers.«arxiv-2105.12431».isNashEquilibrium_reconstructDist_iff_reducedMerit_eq_zero`,
  `Papers.«arxiv-2105.12431».exists_reducedMerit_eq_zero`.

## Source correspondence

- `\label{ReductionSubsec}` (`dynamicGame_.tex:433-483`) and Appendix `\ref{Reduced_proof}`
  (`dynamicGame_.tex:832-843`).

## Formalization notes

None.
-/

open MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2105_12431

private lemma ibar_castSucc_le_succ_ro (P : GameParams) (j : Fin P.M) :
    P.ibar j.castSucc ≤ P.ibar j.succ := (P.hibar_strictMono Fin.castSucc_lt_succ).le

private lemma find_fin_step {N : ℕ} (P : Fin (N + 1) → Prop) (h0 : ¬ P 0)
    (hlast : P (Fin.last N)) : ∃ m : Fin N, ¬ P m.castSucc ∧ P m.succ := by
  classical
  let hex : ∃ k, ∃ hk : k < N + 1, P ⟨k, hk⟩ := ⟨N, Nat.lt_succ_self _, hlast⟩
  let m₀ := Nat.find hex; obtain ⟨hm₀_lt, hP_m₀⟩ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0'
    exact h0 ((Fin.ext (Nat.eq_zero_of_not_pos h0') : (⟨m₀, hm₀_lt⟩ : Fin (N + 1)) = 0) ▸ hP_m₀)
  refine ⟨⟨m₀ - 1, by omega⟩, fun h ↦ Nat.find_min hex (m := m₀ - 1) (by omega) ⟨by omega, h⟩,
    (Fin.ext (by simp; omega) :
      (⟨m₀ - 1, by omega⟩ : Fin N).succ = (⟨m₀, hm₀_lt⟩ : Fin (N + 1))) ▸ hP_m₀⟩

public section

/-! ### 1. Strategy Reconstruction $\tilde{\pi}(\rho)$ and Support Bound (`\label{Corollary_1}`) -/

/-- Augmented threshold sequence $0 = \rho_{k_0} \le \dots \le \rho_{k_{N+1}} = 1$
(`\label{Corollary_1}`). -/
noncomputable def augmentedRho (P : GameParams) (ρ : Fin P.N → ℝ) (r : Fin (P.N + 2)) : ℝ :=
  if h0 : r.val = 0 then 0
  else if hN : r.val ≤ P.N then ρ (rhoPerm P ρ ⟨r.val - 1, by omega⟩) else 1

@[simp] lemma augmentedRho_zero (P : GameParams) (ρ : Fin P.N → ℝ) :
    augmentedRho P ρ 0 = 0 := by simp [augmentedRho]

@[simp] lemma augmentedRho_last (P : GameParams) (ρ : Fin P.N → ℝ) :
    augmentedRho P ρ (Fin.last (P.N + 1)) = 1 := by simp [augmentedRho]

@[simp] lemma augmentedRho_castSucc_succ (P : GameParams) (ρ : Fin P.N → ℝ) (m : Fin P.N) :
    augmentedRho P ρ m.castSucc.succ = ρ (rhoPerm P ρ m) := by simp [augmentedRho]

/-- Non-decreasing property of `augmentedRho P ρ` when $\rho_k \in [0, 1]$ for all $k$. -/
lemma monotone_augmentedRho (P : GameParams) {ρ : Fin P.N → ℝ}
    (hρ : ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) : Monotone (augmentedRho P ρ) := by
  intro r₁ r₂ hr; have hr1_lt := r₁.isLt; have hr2_lt := r₂.isLt
  dsimp only [augmentedRho]; split_ifs with h10 h1N h20 h2N h20 h2N
  exacts [le_rfl, (hρ _).1, zero_le_one, by omega,
    monotone_rhoPerm P ρ (Fin.le_def.mpr (by dsimp; omega)), (hρ _).2, by omega, by omega, le_rfl]

/-- Type-layer overlap mass $\mu([\bar{i}_j, \bar{i}_{j+1}) \cap [\rho_{k_n}, \rho_{k_{n+1}}))$
(`\eqref{compute_pi}`). -/
noncomputable def layerMass (P : GameParams) (ρ : Fin P.N → ℝ)
    (j : Fin P.M) (n : Fin (P.N + 1)) : ℝ :=
  volume.real (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩
    Ico (augmentedRho P ρ n.castSucc) (augmentedRho P ρ n.succ))

lemma layerMass_def (P : GameParams) (ρ : Fin P.N → ℝ) (j : Fin P.M) (n : Fin (P.N + 1)) :
    layerMass P ρ j n = volume.real (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩
      Ico (augmentedRho P ρ n.castSucc) (augmentedRho P ρ n.succ)) := by delta layerMass; rfl

lemma layerMass_eq_max_min (P : GameParams) (ρ : Fin P.N → ℝ) (j : Fin P.M) (n : Fin (P.N + 1)) :
    layerMass P ρ j n = max (min (P.ibar j.succ) (augmentedRho P ρ n.succ) -
      max (P.ibar j.castSucc) (augmentedRho P ρ n.castSucc)) 0 := by
  rw [layerMass_def, Set.Ico_inter_Ico, Real.volume_real_Ico]

lemma layerMass_nonneg (P : GameParams) (ρ : Fin P.N → ℝ) (j : Fin P.M) (n : Fin (P.N + 1)) :
    0 ≤ layerMass P ρ j n := measureReal_nonneg

private lemma Ico_partition_augmentedRho (P : GameParams) {ρ : Fin P.N → ℝ}
    (hρ : ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) :
    (⋃ n : Fin (P.N + 1), Ico (augmentedRho P ρ n.castSucc) (augmentedRho P ρ n.succ)) =
      Ico (0 : ℝ) 1 := by
  ext x; simp only [mem_iUnion, mem_Ico]; constructor
  · rintro ⟨n, hx1, hx2⟩
    exact ⟨le_trans (augmentedRho_zero P ρ ▸ monotone_augmentedRho P hρ (Fin.zero_le _)) hx1,
      lt_of_lt_of_le hx2 (augmentedRho_last P ρ ▸ monotone_augmentedRho P hρ (Fin.le_last _))⟩
  · intro hx; obtain ⟨n, hn1, hn2⟩ := find_fin_step (fun r ↦ x < augmentedRho P ρ r)
      (by rw [augmentedRho_zero]; exact not_lt_of_ge hx.1)
      (by rw [augmentedRho_last]; exact hx.2)
    exact ⟨n, not_lt.mp hn1, hn2⟩

private lemma pairwiseDisjoint_Ico_augmentedRho (P : GameParams) {ρ : Fin P.N → ℝ}
    (hρ : ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (P.N + 1)))
      (fun n ↦ Ico (augmentedRho P ρ n.castSucc) (augmentedRho P ρ n.succ)) := by
  intro n₁ _ n₂ _ (hne : n₁ ≠ n₂); change Disjoint _ _; rw [Set.disjoint_left]; intro x hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hx1.2, hx2.1, monotone_augmentedRho P hρ
      (show n₁.succ ≤ n₂.castSucc from Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))]
  · linarith [hx2.2, hx1.1, monotone_augmentedRho P hρ
      (show n₂.succ ≤ n₁.castSucc from Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))]

/-- For each type $j$, the layer masses sum to the type mass $m_j$. -/
lemma sum_layerMass_eq_typeMass (P : GameParams) {ρ : Fin P.N → ℝ}
    (hρ : ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) (j : Fin P.M) :
    ∑ n : Fin (P.N + 1), layerMass P ρ j n = P.typeMass j := by
  have hfin : volume (Ico (P.ibar j.castSucc) (P.ibar j.succ)) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hsum := measureReal_biUnion_finset (s := Finset.univ)
    (fun n₁ _ n₂ _ hne ↦ (pairwiseDisjoint_Ico_augmentedRho P hρ trivial trivial hne).mono
      Set.inter_subset_right Set.inter_subset_right)
    (fun _ _ ↦ measurableSet_Ico.inter measurableSet_Ico)
    (fun _ _ ↦ (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hfin).ne)
  simp only [Finset.mem_univ, Set.iUnion_true] at hsum
  rw [← Set.inter_iUnion, Ico_partition_augmentedRho P hρ,
    Set.inter_eq_left.mpr (P.Ico_ibar_subset_Ico_zero_one j), Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr (ibar_castSucc_le_succ_ro P j)), ← P.typeMass_def] at hsum
  exact hsum.symm

/-- Binary index `l : Fin (2 ^ P.N)` of $\bar{v}^n$ under `extremeVec P`. -/
noncomputable def canonicalIdx (P : GameParams) (ρ : Fin P.N → ℝ) (n : Fin (P.N + 1)) :
    Fin (2 ^ P.N) :=
  (Function.bijective_iff_has_inverse.mp (bijective_extremeVec P)).choose
    ⟨canonicalAction P ρ n, canonicalAction_mem_extremeActionSpace P ρ n⟩

@[simp] lemma extremeVec_canonicalIdx (P : GameParams) (ρ : Fin P.N → ℝ) (n : Fin (P.N + 1)) :
    extremeVec P (canonicalIdx P ρ n) = canonicalAction P ρ n :=
  congrArg Subtype.val
    ((Function.bijective_iff_has_inverse.mp (bijective_extremeVec P)).choose_spec.2 _)

/-- When $\rho_{k_0} < \dots < \rho_{k_{N-1}}$ are strictly increasing, all $N + 1$ canonical
actions $\bar{v}^0, \dots, \bar{v}^N$ are pairwise distinct. -/
lemma canonicalAction_injective_of_strictMono (P : GameParams) {ρ : Fin P.N → ℝ}
    (hstrict : StrictMono (fun m : Fin P.N ↦ ρ (rhoPerm P ρ m))) :
    Function.Injective (canonicalAction P ρ) := by
  intro n₁ n₂ heq
  suffices hle : ∀ a b : Fin (P.N + 1), canonicalAction P ρ a = canonicalAction P ρ b → a ≤ b from
    le_antisymm (hle n₁ n₂ heq) (hle n₂ n₁ heq.symm)
  intro a b hab; by_contra hnot; push Not at hnot
  let mb : Fin P.N := ⟨b.val, lt_of_lt_of_le hnot (Nat.lt_succ_iff.mp a.isLt)⟩
  have h1 := congr_fun hab (rhoPerm P ρ mb)
  rw [(Fin.ext rfl : b = mb.castSucc), canonicalAction_castSucc_apply,
    ite_eq_left_iff.mpr (by simp)] at h1
  by_cases haN : a.val < P.N
  · let ma : Fin P.N := ⟨a.val, haN⟩
    rw [(Fin.ext rfl : a = ma.castSucc), canonicalAction_castSucc_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (hstrict hnot).not_ge] at h1; linarith [P.hu_lt]
  · rw [(Fin.ext (by have := a.isLt; simp; omega) : a = Fin.last P.N),
      canonicalAction_last_apply] at h1; linarith [P.hu_lt]

private lemma sum_ibar_lt_eq (P : GameParams) (j : Fin P.M) :
    ∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j' < j), P.typeMass j' = P.ibar j.castSucc := by
  classical
  have hnat : ∀ (k : ℕ) (hk : k < P.M),
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j'.val < k), P.typeMass j' =
        P.ibar ⟨k, Nat.lt_succ_of_lt hk⟩ := fun k ↦ by
    induction k with
    | zero => intro hk; have hemp : (Finset.univ.filter fun j' : Fin P.M ↦ j'.val < 0) = ∅ := by
                ext j'; simp
              rw [hemp, Finset.sum_empty]
              exact (Fin.ext rfl : (⟨0, Nat.lt_succ_of_lt hk⟩ : Fin (P.M + 1)) = 0) ▸ P.hibar0.symm
    | succ k ih =>
        intro hk; let jk : Fin P.M := ⟨k, Nat.lt_of_succ_lt hk⟩
        have hfilt : (Finset.univ.filter fun j' : Fin P.M ↦ j'.val < k + 1) =
            insert jk (Finset.univ.filter fun j' : Fin P.M ↦ j'.val < k) := by
          ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jk]; omega
        rw [hfilt, Finset.sum_insert (by simp [jk]), ih (Nat.lt_of_succ_lt hk), P.typeMass_def]
        exact (by rw [show (⟨k + 1, _⟩ : Fin (P.M + 1)) = jk.succ from Fin.ext rfl,
          show (⟨k, _⟩ : Fin (P.M + 1)) = jk.castSucc from Fin.ext rfl]; ring)
  exact hnat j.val j.isLt

private lemma volume_ibar_inter_upperActionSet (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) (j : Fin P.M) (k : Fin P.N) :
    volume.real (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ upperActionSet P u k) =
      volume.real (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩
        Ico (0 : ℝ) (upperFraction P u k)) := by
  classical
  obtain ⟨hu_ext, hu_meas, hu_mon⟩ := isMonotoneExtremeProfile_iff.mp hu
  set I_k := upperActionSet P u k; set ρ_k := upperFraction P u k
  let a : Fin P.M → ℝ := fun j' ↦ volume.real (Ico (P.ibar j'.castSucc) (P.ibar j'.succ) ∩ I_k)
  have hsum_all : ∑ j' : Fin P.M, a j' = ρ_k := by
    have hunion : (⋃ j' : Fin P.M, Ico (P.ibar j'.castSucc) (P.ibar j'.succ) ∩ I_k) = I_k := by
      rw [← Set.iUnion_inter]
      have hpart : (⋃ j' : Fin P.M, Ico (P.ibar j'.castSucc) (P.ibar j'.succ)) = Ico (0 : ℝ) 1 := by
        ext i; simp only [mem_iUnion, mem_Ico]
        exact ⟨fun ⟨j', h1, h2⟩ ↦ P.Ico_ibar_subset_Ico_zero_one j' ⟨h1, h2⟩, P.exists_mem_Ico_ibar⟩
      rw [hpart, Set.inter_eq_right.mpr fun _ hi ↦ (mem_upperActionSet_iff.mp hi).1]
    have hsum := measureReal_biUnion_finset (s := Finset.univ)
      (fun (j₁ : Fin P.M) _ (j₂ : Fin P.M) _ hne ↦ by
        have hdisj : Disjoint (Ico (P.ibar j₁.castSucc) (P.ibar j₁.succ))
            (Ico (P.ibar j₂.castSucc) (P.ibar j₂.succ)) := by
          rw [Set.disjoint_left]; intro i hi1 hi2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [hi1.2, hi2.1, P.hibar_strictMono.monotone (show j₁.succ ≤ j₂.castSucc from
              Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))]
          · linarith [hi2.2, hi1.1, P.hibar_strictMono.monotone (show j₂.succ ≤ j₁.castSucc from
              Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))]
        exact hdisj.mono Set.inter_subset_left Set.inter_subset_left)
      (fun _ _ ↦ measurableSet_Ico.inter (measurableSet_upperActionSet P hu_meas k))
      (fun _ _ ↦ (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
        (volume_upperActionSet_lt_top P u k)).ne)
    simp only [Finset.mem_univ, Set.iUnion_true] at hsum
    rw [hunion] at hsum
    dsimp only [a, I_k, ρ_k]; rw [upperFraction_def]; exact hsum.symm
  have ha_le : ∀ j' : Fin P.M, a j' ≤ P.typeMass j' := fun j' ↦
    (measureReal_mono Set.inter_subset_left
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans_eq
      (by rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr (ibar_castSucc_le_succ_ro P j')),
        P.typeMass_def])
  have hmon_type : ∀ {j₁ j₂ : Fin P.M}, j₁ < j₂ →
      (Ico (P.ibar j₂.castSucc) (P.ibar j₂.succ) ∩ I_k).Nonempty → a j₁ = P.typeMass j₁ := by
    intro j₁ j₂ hlt ⟨i₂, hi₂_j, hi₂_k⟩
    have hi₂_k' := mem_upperActionSet_iff.mp hi₂_k
    have hsub : Ico (P.ibar j₁.castSucc) (P.ibar j₁.succ) ⊆ I_k := fun i₁ hi₁_j ↦ by
      have hi₁_01 := P.Ico_ibar_subset_Ico_zero_one j₁ hi₁_j
      have hb_lt : P.bParam (P.typeOf i₁) < P.bParam (P.typeOf i₂) := by
        rw [P.typeOf_eq_of_mem_Ico j₁ hi₁_j, P.typeOf_eq_of_mem_Ico j₂ hi₂_j]
        exact P.bParam_strictMono hlt
      have hle := (hu_mon i₁ hi₁_01 i₂ hi₂_k'.1).1 hb_lt k; rw [hi₂_k'.2] at hle
      exact mem_upperActionSet_iff.mpr
        ⟨hi₁_01, le_antisymm (extremeActionSpace_subset_actionSpace P (hu_ext i₁ hi₁_01) k).2 hle⟩
    dsimp only [a]; rw [Set.inter_eq_left.mpr hsub, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr (ibar_castSucc_le_succ_ro P j₁)), P.typeMass_def]
  have hlt_sum_eq : 0 < a j →
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j' < j), a j' = P.ibar j.castSucc := by
    intro hpos; have hne : (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ I_k).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro hempty
      dsimp only [a] at hpos; rw [hempty, measureReal_empty] at hpos; exact lt_irrefl 0 hpos
    rw [← sum_ibar_lt_eq P j]
    exact Finset.sum_congr rfl fun j' hj' ↦ hmon_type (Finset.mem_filter.mp hj').2 hne
  have hgt_sum_eq : a j < P.typeMass j →
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j < j'), a j' = 0 := fun hlt ↦
    Finset.sum_eq_zero fun j' hj' ↦ by
      have hempty : Ico (P.ibar j'.castSucc) (P.ibar j'.succ) ∩ I_k = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; intro i₂ hi₂
        linarith [hmon_type (Finset.mem_filter.mp hj').2 ⟨i₂, hi₂⟩]
      dsimp only [a]; rw [hempty, measureReal_empty]
  have hsplit : ρ_k = (∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j' < j), a j') + a j +
      (∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j < j'), a j') := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j' : Fin P.M ↦ j' ≤ j) a
    have hle_eq : (Finset.univ.filter fun j' : Fin P.M ↦ j' ≤ j) =
        insert j (Finset.univ.filter fun j' : Fin P.M ↦ j' < j) := by
      ext j'; simp [le_iff_lt_or_eq, or_comm]
    have hgt_eq : (Finset.univ.filter fun j' : Fin P.M ↦ ¬ j' ≤ j) =
        Finset.univ.filter (fun j' : Fin P.M ↦ j < j') := by ext j'; simp
    rw [hle_eq, Finset.sum_insert (by simp), hgt_eq] at h1; linarith [hsum_all]
  have h0_le_j : 0 ≤ P.ibar j.castSucc := P.hibar0 ▸ P.hibar_strictMono.monotone (Fin.zero_le _)
  change a j = _; rw [Set.Ico_inter_Ico, Real.volume_real_Ico, max_eq_left h0_le_j]
  rcases lt_or_eq_of_le (measureReal_nonneg : 0 ≤ a j) with hapos | ha0
  · rcases eq_or_lt_of_le (ha_le j) with ham | halt
    · rw [ham] at hsplit ⊢
      have hgt_nn : 0 ≤ ∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j < j'), a j' :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      rw [min_eq_left (by rw [P.typeMass_def] at hsplit; linarith [hlt_sum_eq hapos]),
        max_eq_left (sub_nonneg.mpr (ibar_castSucc_le_succ_ro P j)), P.typeMass_def]
    · have hrho_eq : ρ_k = P.ibar j.castSucc + a j := by
        linarith [hlt_sum_eq hapos, hgt_sum_eq halt]
      rw [P.typeMass_def] at halt
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  · have ha0' : a j = 0 := ha0.symm; rw [ha0'] at hsplit ⊢
    have hlt_le : ∑ j' ∈ Finset.univ.filter (fun j' : Fin P.M ↦ j' < j), a j' ≤
        P.ibar j.castSucc := (sum_ibar_lt_eq P j) ▸ Finset.sum_le_sum fun j' _ ↦ ha_le j'
    have hrho_le : ρ_k ≤ P.ibar j.castSucc := by
      linarith [hgt_sum_eq (by rw [ha0']; exact P.typeMass_pos j)]
    rw [min_eq_right (le_trans hrho_le (ibar_castSucc_le_succ_ro P j)),
      max_eq_right (sub_nonpos.mpr hrho_le)]

private lemma measureReal_set_eq_of_symmDiff_null {A B : Set ℝ}
    (h1 : volume (A \ B) = 0) (h2 : volume (B \ A) = 0) : volume.real A = volume.real B := by
  have hunion1 : A ∪ B = (B \ A) ∪ A := by ext x; simp only [mem_union, mem_sdiff]; tauto
  have hunion2 : A ∪ B = (A \ B) ∪ B := by ext x; simp only [mem_union, mem_sdiff]; tauto
  have hAB1 : volume (A ∪ B) = volume A := le_antisymm
    (hunion1 ▸ (measure_union_le _ _).trans (by rw [h2, zero_add]))
    (measure_mono Set.subset_union_left)
  have hAB2 : volume (A ∪ B) = volume B := le_antisymm
    (hunion2 ▸ (measure_union_le _ _).trans (by rw [h1, zero_add]))
    (measure_mono Set.subset_union_right)
  rw [measureReal_def, measureReal_def, ← hAB1, hAB2]

/-- General form of Corollary 2 (`\label{Corollary_1}`): for any monotone bang-bang profile $u$
inducing $\rho_k = \mu(\mathbb{I}_k)$, the measure of type-$j$ players choosing any action $v$
equals the sum of layer masses over all layers $n$ with $\bar{v}^n = v$. -/
theorem type_action_measure_eq (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) (j : Fin P.M) (v : Fin P.N → ℝ) :
    let ρ := upperFraction P u
    volume.real {i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) | u i = v} =
      ∑ n : Fin (P.N + 1), if v = canonicalAction P ρ n then layerMass P ρ j n else 0 := by
  classical
  have hu_meas := (isMonotoneExtremeProfile_iff.mp hu).2.1
  dsimp only; set ρ := upperFraction P u; set σ := rhoPerm P ρ
  let C_pref : Fin (P.N + 2) → Set ℝ := fun r ↦
    if r.val ≤ P.N then ⋃ (m : Fin P.N) (_ : m.val < r.val), upperActionSet P u (σ m)
    else Ico (0 : ℝ) 1
  let L : Fin (P.N + 1) → Set ℝ := fun n ↦ C_pref n.succ \ C_pref n.castSucc
  have hC_sub01 : ∀ r : Fin (P.N + 2), C_pref r ⊆ Ico (0 : ℝ) 1 := fun r x hx ↦ by
    dsimp only [C_pref] at hx; split_ifs at hx
    · simp only [mem_iUnion] at hx; obtain ⟨m, _, hm⟩ := hx
      exact (mem_upperActionSet_iff.mp hm).1
    · exact hx
  have hC_meas : ∀ r : Fin (P.N + 2), MeasurableSet (C_pref r) := fun r ↦ by
    dsimp only [C_pref]; split_ifs
    · exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_upperActionSet P hu_meas (σ m)
    · exact measurableSet_Ico
  have hC_zero : C_pref 0 = ∅ := by ext x; simp [C_pref]
  have hC_last : C_pref (Fin.last (P.N + 1)) = Ico (0 : ℝ) 1 := by ext x; simp [C_pref]
  have hC_mono : Monotone C_pref := fun r₁ r₂ hr x hx ↦ by
    by_cases hr2 : r₂.val ≤ P.N
    · have hr1 : r₁.val ≤ P.N := le_trans hr hr2
      dsimp only [C_pref] at hx ⊢
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h] at hx
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr2 h]
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨m, hm, hxm⟩ := hx; exact ⟨m, lt_of_lt_of_le hm hr, hxm⟩
    · dsimp only [C_pref]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr2]; exact hC_sub01 r₁ hx
  have hL_meas : ∀ n : Fin (P.N + 1), MeasurableSet (L n) := fun n ↦
    (hC_meas n.succ).diff (hC_meas n.castSucc)
  have hL_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin (P.N + 1))) L := fun a _ b _ hne ↦ by
    suffices hlt : ∀ x y : Fin (P.N + 1), x < y → Disjoint (L x) (L y) by
      rcases lt_or_gt_of_ne hne with h1 | h2; exacts [hlt a b h1, (hlt b a h2).symm]
    exact fun x y hxy ↦ Set.disjoint_left.mpr fun i hix hiy ↦
      hiy.2 (hC_mono (Nat.succ_le_of_lt hxy) hix.1)
  have hC_eq_upper_ae : ∀ m : Fin P.N, upperActionSet P u (σ m) ⊆ C_pref m.castSucc.succ ∧
      volume (C_pref m.castSucc.succ \ upperActionSet P u (σ m)) = 0 := fun m ↦ by
    have hm_le : m.castSucc.succ.val ≤ P.N := Nat.succ_le_of_lt m.isLt
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · dsimp only [C_pref]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_le h]
      simp only [mem_iUnion]; exact ⟨m, Nat.lt_succ_self m.val, hx⟩
    · refine measure_mono_null (fun x hx ↦ by
        have hx1 := hx.1; dsimp only [C_pref] at hx1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_le h] at hx1
        simp only [mem_iUnion] at hx1 ⊢
        obtain ⟨m', hm', hxm'⟩ := hx1; exact ⟨m', hm', hxm', hx.2⟩ :
        C_pref m.castSucc.succ \ upperActionSet P u (σ m) ⊆
          ⋃ (m' : Fin P.N) (_ : m'.val < m.val + 1),
            (upperActionSet P u (σ m') \ upperActionSet P u (σ m))) ?_
      rw [measure_iUnion_null_iff]; intro m'; rw [measure_iUnion_null_iff]; intro hm'
      exact volume_upperActionSet_diff_eq_zero P hu (Fin.le_def.mpr (by omega))
  have hL_ae : ∀ n : Fin (P.N + 1), ∀ᵐ i ∂volume.restrict (L n), u i = canonicalAction P ρ n := by
    obtain ⟨h0_ae, hmid_ae, hlast_ae⟩ := canonicalAction_ae_on_layer P hu
    intro n; by_cases h0 : n.val = 0
    · have hn0 : n = 0 := Fin.ext h0; subst hn0; let m0 : Fin P.N := ⟨0, P.hN⟩
      have hae0 := (ae_restrict_iff' (measurableSet_upperActionSet P hu_meas _)).mp h0_ae
      rw [ae_restrict_iff' (hL_meas 0)]
      filter_upwards [hae0, compl_mem_ae_iff.mpr (hC_eq_upper_ae m0).2] with i hi1 hi2 hiL
      by_cases hxm : i ∈ upperActionSet P u (σ m0)
      exacts [hi1 hxm,
        absurd ⟨(Fin.ext rfl : (0 : Fin (P.N + 1)).succ = m0.castSucc.succ) ▸ hiL.1, hxm⟩ hi2]
    · by_cases hN : n.val < P.N
      · let m : Fin P.N := ⟨n.val - 1, by omega⟩; let m' : Fin P.N := ⟨n.val, hN⟩
        have hm : m.val + 1 < P.N := by simp [m]; omega
        have hm_eq : (⟨m.val + 1, hm⟩ : Fin P.N) = m' := Fin.ext (by simp [m, m']; omega)
        have hae_m := (ae_restrict_iff' ((measurableSet_upperActionSet P hu_meas _).diff
          (measurableSet_upperActionSet P hu_meas _))).mp (hmid_ae m hm)
        rw [ae_restrict_iff' (hL_meas n)]
        filter_upwards [hae_m, compl_mem_ae_iff.mpr (hC_eq_upper_ae m').2] with i hi1 hi2 hiL
        by_cases hxm' : i ∈ upperActionSet P u (σ m')
        · have hres := hi1 (hm_eq ▸ ⟨hxm', fun hxm ↦ ((Fin.ext (by simp [m]; omega) :
            n.castSucc = m.castSucc.succ) ▸ hiL.2) ((hC_eq_upper_ae m).1 hxm)⟩)
          rwa [hm_eq, (Fin.ext rfl : m'.castSucc = n)] at hres
        · exact absurd ⟨(Fin.ext rfl : n.succ = m'.castSucc.succ) ▸ hiL.1, hxm'⟩ hi2
      · have hn_last : n = Fin.last P.N := Fin.ext (by have := n.isLt; simp; omega)
        subst hn_last; let mL : Fin P.N := ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩
        have hae_L := (ae_restrict_iff'
          (measurableSet_Ico.diff (measurableSet_upperActionSet P hu_meas _))).mp hlast_ae
        rw [ae_restrict_iff' (hL_meas (Fin.last P.N))]
        filter_upwards [hae_L] with i hi1 hiL
        exact hi1 ⟨by have := hiL.1; rwa [Fin.succ_last, hC_last] at this,
          fun hxm ↦ ((Fin.ext (by simp [mL]; omega) : (Fin.last P.N).castSucc =
            mL.castSucc.succ) ▸ hiL.2) ((hC_eq_upper_ae mL).1 hxm)⟩
  have hC_layer : ∀ r : Fin (P.N + 2),
      volume.real (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ C_pref r) = volume.real
        (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ Ico (0 : ℝ) (augmentedRho P ρ r)) := by
    intro r; by_cases hr0 : r.val = 0
    · have hr_eq : r = 0 := Fin.ext hr0; subst hr_eq; rw [hC_zero, augmentedRho_zero]; simp
    · by_cases hrN : r.val ≤ P.N
      · let m : Fin P.N := ⟨r.val - 1, by omega⟩
        rw [(Fin.ext (by simp [m]; omega) : r = m.castSucc.succ), augmentedRho_castSucc_succ,
          ← volume_ibar_inter_upperActionSet P hu j (σ m)]
        refine measureReal_set_eq_of_symmDiff_null
          (measure_mono_null (fun x hx ↦ (⟨hx.1.2, fun h ↦ hx.2 ⟨hx.1.1, h⟩⟩ :
            x ∈ C_pref m.castSucc.succ \ upperActionSet P u (σ m))) (hC_eq_upper_ae m).2) ?_
        have hempty : (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ upperActionSet P u (σ m)) \
              (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ C_pref m.castSucc.succ) = ∅ := by
          ext x; simp only [mem_sdiff, mem_inter_iff, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, hnot⟩; exact hnot ⟨h1, (hC_eq_upper_ae m).1 h2⟩
        rw [hempty]; simp
      · have hr_last : r = Fin.last (P.N + 1) := Fin.ext (by have := r.isLt; simp; omega)
        subst hr_last; rw [hC_last, augmentedRho_last]
  have hfin_j : volume (Ico (P.ibar j.castSucc) (P.ibar j.succ)) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hL_layerMass : ∀ n : Fin (P.N + 1),
      volume.real (Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ L n) = layerMass P ρ j n := by
    intro n; let J := Ico (P.ibar j.castSucc) (P.ibar j.succ)
    have hset_sdiff : J ∩ L n = (J ∩ C_pref n.succ) \ (J ∩ C_pref n.castSucc) := by
      ext x; simp only [J, L, mem_inter_iff, mem_sdiff]; tauto
    have hsub_sdiff : J ∩ C_pref n.castSucc ⊆ J ∩ C_pref n.succ :=
      Set.inter_subset_inter_right J (hC_mono (Fin.castSucc_le_succ n))
    have hsub_aug : J ∩ Ico (0 : ℝ) (augmentedRho P ρ n.castSucc) ⊆
        J ∩ Ico (0 : ℝ) (augmentedRho P ρ n.succ) := Set.inter_subset_inter_right J
      (Set.Ico_subset_Ico_right (monotone_augmentedRho P (upperFraction_mem_Icc P u)
        (Fin.castSucc_le_succ n)))
    have hset_aug : J ∩ Ico (augmentedRho P ρ n.castSucc) (augmentedRho P ρ n.succ) =
        (J ∩ Ico (0 : ℝ) (augmentedRho P ρ n.succ)) \
          (J ∩ Ico (0 : ℝ) (augmentedRho P ρ n.castSucc)) := by
      have h0_nn : 0 ≤ augmentedRho P ρ n.castSucc := augmentedRho_zero P ρ ▸
        monotone_augmentedRho P (upperFraction_mem_Icc P u) (Fin.zero_le _)
      ext x; simp only [J, mem_inter_iff, mem_Ico, mem_sdiff]; constructor
      · rintro ⟨hj, h1, h2⟩
        exact ⟨⟨hj, le_trans h0_nn h1, h2⟩, fun ⟨_, _, hlt⟩ ↦ not_lt_of_ge h1 hlt⟩
      · rintro ⟨⟨hj, _, h2⟩, hnot⟩; refine ⟨hj, ?_, h2⟩; by_contra hlt; push Not at hlt
        exact hnot ⟨hj, (P.Ico_ibar_subset_Ico_zero_one j hj).1, hlt⟩
    have hfn : ∀ {S : Set ℝ}, volume (J ∩ S) ≠ ⊤ := fun {S} ↦
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hfin_j).ne
    change volume.real (J ∩ L n) = layerMass P ρ j n
    rw [hset_sdiff, measureReal_def,
      measure_sdiff hsub_sdiff (measurableSet_Ico.inter (hC_meas n.castSucc)).nullMeasurableSet hfn,
      ENNReal.toReal_sub_of_le (measure_mono hsub_sdiff) hfn, ← measureReal_def, ← measureReal_def]
    dsimp only [J]; rw [hC_layer n.succ, hC_layer n.castSucc]
    change volume.real (J ∩ Ico (0 : ℝ) (augmentedRho P ρ n.succ)) -
      volume.real (J ∩ Ico (0 : ℝ) (augmentedRho P ρ n.castSucc)) = layerMass P ρ j n
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_sub_of_le (measure_mono hsub_aug) hfn,
      ← measure_sdiff hsub_aug (measurableSet_Ico.inter measurableSet_Ico).nullMeasurableSet hfn,
      ← hset_aug, ← measureReal_def, layerMass_def]
  have hunion_eq : (⋃ n : Fin (P.N + 1), L n) = Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_iUnion, L, mem_sdiff]; constructor
    · rintro ⟨n, hx1, _⟩; exact hC_sub01 n.succ hx1
    · intro hx01; obtain ⟨n, hn1, hn2⟩ := find_fin_step (fun r ↦ x ∈ C_pref r)
        (by rw [hC_zero]; exact notMem_empty x) (by rw [hC_last]; exact hx01)
      exact ⟨n, hn2, hn1⟩
  let P_n : Fin (P.N + 1) → Set ℝ := fun n ↦
    Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ L n ∩ {i | u i = v}
  have hmeas_uv : MeasurableSet {i : ℝ | u i = v} := by
    rw [(by ext i; simp [funext_iff] : {i : ℝ | u i = v} = ⋂ k : Fin P.N, {i : ℝ | u i k = v k})]
    exact MeasurableSet.iInter fun k ↦ (hu_meas k) (measurableSet_singleton (v k))
  have hE_eq : {i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) | u i = v} =
      ⋃ n : Fin (P.N + 1), P_n n := by
    ext i; constructor
    · rintro ⟨hi_j, hi_v⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hunion_eq.symm ▸ P.Ico_ibar_subset_Ico_zero_one j hi_j)
      exact mem_iUnion.mpr ⟨n, ⟨hi_j, hn⟩, hi_v⟩
    · intro hi; obtain ⟨_, ⟨hi_j, _⟩, hi_v⟩ := mem_iUnion.mp hi; exact ⟨hi_j, hi_v⟩
  rw [hE_eq]
  have hsum_Pn := measureReal_biUnion_finset (s := Finset.univ)
    (fun n₁ _ n₂ _ hne ↦ (hL_disj trivial trivial hne).mono
      (Set.inter_subset_left.trans Set.inter_subset_right)
      (Set.inter_subset_left.trans Set.inter_subset_right))
    (fun n _ ↦ (measurableSet_Ico.inter (hL_meas n)).inter hmeas_uv)
    (fun n _ ↦ (lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left))
      hfin_j).ne)
  simp only [Finset.mem_univ, Set.iUnion_true] at hsum_Pn
  rw [hsum_Pn]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hae_n := (ae_restrict_iff' (hL_meas n)).mp (hL_ae n)
  split_ifs with hv_eq
  · have hdiff_n : volume ((Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩ L n) \ P_n n) = 0 := by
      refine measure_mono_null (fun i hi ↦ ?_) hae_n
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_imp]
      exact ⟨hi.1.2, fun h ↦ hi.2 ⟨hi.1, h.trans hv_eq.symm⟩⟩
    rw [measureReal_set_eq_of_symmDiff_null
      (by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left]; simp) hdiff_n, hL_layerMass n]
  · have hzero_n : volume (P_n n) = 0 := by
      refine measure_mono_null (fun i hi ↦ ?_) hae_n
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_imp]
      exact ⟨hi.1.2, fun h ↦ hv_eq (hi.2.symm.trans h)⟩
    rw [measureReal_def, hzero_n]; simp

/-- Corollary 2 (`\label{Corollary_1}`, `\eqref{compute_pi}`): when $\bar{v}^0, \dots, \bar{v}^N$
are distinct, the mass of type-$j$ players choosing $\bar{v}^n$ equals
$\mu([\bar{i}_j, \bar{i}_{j+1}) \cap [\rho_{k_{n-1}}, \rho_{k_n}))$. -/
theorem type_canonicalAction_measure_eq (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) (j : Fin P.M) (n : Fin (P.N + 1))
    (huniq : ∀ n' : Fin (P.N + 1), n' ≠ n →
      canonicalAction P (upperFraction P u) n' ≠ canonicalAction P (upperFraction P u) n) :
    volume.real {i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) |
      u i = canonicalAction P (upperFraction P u) n} =
      layerMass P (upperFraction P u) j n := by
  rw [type_action_measure_eq P hu j (canonicalAction P (upperFraction P u) n),
    Finset.sum_eq_single n]
  · simp
  · intro n' _ hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (huniq n' hne)]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Reconstruction operator $\tilde{\pi}(\rho) \in \mathbb{R}^{M \times 2^N}$
(`\eqref{compute_pi}`). -/
noncomputable def reconstructDist (P : GameParams) (ρ : Fin P.N → ℝ) :
    EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) := by
  classical
  exact WithLp.toLp 2 fun p : Fin P.M × Fin (2 ^ P.N) ↦
    ∑ n : Fin (P.N + 1),
      if extremeVec P p.2 = canonicalAction P ρ n then layerMass P ρ p.1 n else 0

@[simp] lemma reconstructDist_apply (P : GameParams) (ρ : Fin P.N → ℝ)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    reconstructDist P ρ (j, l) = ∑ n : Fin (P.N + 1),
      if extremeVec P l = canonicalAction P ρ n then layerMass P ρ j n else 0 := by
  classical
  simp [reconstructDist]

/-- For every $\rho \in [0, 1]^N$, $\tilde{\pi}(\rho) \in \mathrm{DistSet}\ P$
(`\label{Corollary_1}`). -/
theorem reconstructDist_mem_distSet (P : GameParams) {ρ : Fin P.N → ℝ}
    (hρ : ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) : reconstructDist P ρ ∈ DistSet P := by
  classical
  rw [mem_distSet_iff]; refine ⟨fun j l ↦ ?_, fun j ↦ ?_⟩
  · rw [reconstructDist_apply]; refine Finset.sum_nonneg fun n _ ↦ ?_
    split_ifs; exacts [layerMass_nonneg P ρ j n, le_rfl]
  · simp_rw [reconstructDist_apply]; rw [Finset.sum_comm]
    calc ∑ n : Fin (P.N + 1), ∑ l : Fin (2 ^ P.N),
          (if extremeVec P l = canonicalAction P ρ n then layerMass P ρ j n else 0)
        = ∑ n : Fin (P.N + 1), layerMass P ρ j n := Finset.sum_congr rfl fun n _ ↦ by
            rw [Finset.sum_eq_single (canonicalIdx P ρ n)]
            · simp
            · intro l _ hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd
                (injective_extremeVec P (h.trans (extremeVec_canonicalIdx P ρ n).symm)) hne]
            · intro hn; exact absurd (Finset.mem_univ _) hn
      _ = P.typeMass j := sum_layerMass_eq_typeMass P hρ j

/-- When $u$ is a monotone bang-bang profile with $\rho_k = \mu(\mathbb{I}_k)$,
$\tilde{\pi}(\rho)_{j, l}$ equals the mass of type-$j$ players choosing $v^l$
(`\eqref{compute_pi}`). -/
theorem reconstructDist_eq_of_isMonotoneExtremeProfile (P : GameParams) {u : ℝ → Fin P.N → ℝ}
    (hu : IsMonotoneExtremeProfile P u) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    reconstructDist P (upperFraction P u) (j, l) =
      volume.real {i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) | u i = extremeVec P l} := by
  classical
  rw [reconstructDist_apply, type_action_measure_eq P hu j (extremeVec P l)]

/-- Support cardinality bound (Remark at line 447): for any $\rho \in \mathbb{R}^N$, at most
$M + N + 1$ pairs $(j, l)$ satisfy $\tilde{\pi}(\rho)_{j, l} > 0$. -/
theorem card_support_reconstructDist_le (P : GameParams) (ρ : Fin P.N → ℝ) :
    (Finset.univ.filter fun p : Fin P.M × Fin (2 ^ P.N) ↦
      0 < reconstructDist P ρ p).card ≤ P.M + P.N + 1 := by
  classical
  let activePairs : Finset (Fin P.M × Fin (P.N + 1)) :=
    Finset.univ.filter fun q : Fin P.M × Fin (P.N + 1) ↦ 0 < layerMass P ρ q.1 q.2
  have hsub : (Finset.univ.filter fun p : Fin P.M × Fin (2 ^ P.N) ↦
      0 < reconstructDist P ρ p) ⊆
      activePairs.image (fun q : Fin P.M × Fin (P.N + 1) ↦ (q.1, canonicalIdx P ρ q.2)) := by
    intro p hp; rw [Finset.mem_filter, reconstructDist_apply] at hp
    have hex : ∃ n ∈ (Finset.univ : Finset (Fin (P.N + 1))),
        0 < (if extremeVec P p.2 = canonicalAction P ρ n then layerMass P ρ p.1 n else 0) := by
      by_contra hno; push Not at hno
      linarith [hp.2, Finset.sum_nonpos (s := Finset.univ) fun n _ ↦ hno n (Finset.mem_univ n)]
    obtain ⟨n, _, hn_pos⟩ := hex; split_ifs at hn_pos with heq
    · exact Finset.mem_image.mpr ⟨(p.1, n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_pos⟩,
        Prod.ext rfl (injective_extremeVec P ((extremeVec_canonicalIdx P ρ n).trans heq.symm))⟩
    · linarith
  have hinj : Set.InjOn (fun q : Fin P.M × Fin (P.N + 1) ↦ q.1.val + q.2.val)
      (activePairs : Set (Fin P.M × Fin (P.N + 1))) := by
    intro q₁ hq₁ q₂ hq₂ hsum; rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    let clamp01 : ℝ → ℝ := fun x ↦ max (0 : ℝ) (min (1 : ℝ) x)
    have hclamp_mono : Monotone (fun r : Fin (P.N + 2) ↦ clamp01 (augmentedRho P ρ r)) := by
      intro r₁ r₂ hr; have hr1 := r₁.isLt; have hr2 := r₂.isLt
      dsimp only [clamp01, augmentedRho]; split_ifs with h10 h1N h20 h2N h20 h2N
      exacts [le_rfl, le_trans (by norm_num) (le_max_left (0 : ℝ) _), by norm_num, by omega,
        max_le_max_left (0 : ℝ) (min_le_min_left (1 : ℝ)
          (monotone_rhoPerm P ρ (Fin.le_def.mpr (by dsimp; omega)))),
        le_trans (max_le zero_le_one (min_le_left (1 : ℝ) _)) (by norm_num),
        by omega, by omega, le_rfl]
    have hcl : ∀ {q : Fin P.M × Fin (P.N + 1)}, 0 < layerMass P ρ q.1 q.2 →
        P.ibar q.1.castSucc < clamp01 (augmentedRho P ρ q.2.succ) ∧
          clamp01 (augmentedRho P ρ q.2.castSucc) < P.ibar q.1.succ := fun {q} hm ↦ by
      rw [layerMass_eq_max_min, lt_max_iff] at hm
      rcases hm with hlt | hlt
      · have h0j : 0 ≤ P.ibar q.1.castSucc :=
          P.hibar0 ▸ P.hibar_strictMono.monotone (Fin.zero_le _)
        have hj1 : P.ibar q.1.succ ≤ 1 := P.hibarM ▸ P.hibar_strictMono.monotone (Fin.le_last _)
        exact ⟨lt_max_of_lt_right (lt_min (lt_of_lt_of_le (P.hibar_strictMono Fin.castSucc_lt_succ)
            hj1) (lt_of_le_of_lt (le_max_left _ _)
              (lt_of_lt_of_le (sub_pos.mp hlt) (min_le_right _ _)))),
          max_lt (lt_of_le_of_lt h0j (P.hibar_strictMono Fin.castSucc_lt_succ))
            (min_lt_of_right_lt (lt_of_le_of_lt (le_max_right _ _)
              (lt_of_lt_of_le (sub_pos.mp hlt) (min_le_left _ _))))⟩
      · linarith
    have hcl1 := hcl hq₁.2; have hcl2 := hcl hq₂.2
    suffices hle_pair : ∀ (a b : Fin P.M × Fin (P.N + 1)),
        P.ibar a.1.castSucc < clamp01 (augmentedRho P ρ a.2.succ) →
        clamp01 (augmentedRho P ρ b.2.castSucc) < P.ibar b.1.succ →
        a.1.val + a.2.val = b.1.val + b.2.val → a.1 ≤ b.1 by
      have hj_eq := le_antisymm (hle_pair q₁ q₂ hcl1.1 hcl2.2 hsum)
        (hle_pair q₂ q₁ hcl2.1 hcl1.2 hsum.symm)
      have hj_val : q₁.1.val = q₂.1.val := congrArg Fin.val hj_eq
      have hsum' : q₁.1.val + q₁.2.val = q₂.1.val + q₂.2.val := hsum
      exact Prod.ext hj_eq (Fin.ext (by omega))
    intro a b ha1 hb2 hab; by_contra hnot; push Not at hnot
    have hb_lt_a : b.1.succ ≤ a.1.castSucc := Nat.succ_le_of_lt hnot
    have ha_lt_b : a.2.succ ≤ b.2.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hb_lt_a ⊢; omega
    linarith [ha1, hb2, P.hibar_strictMono.monotone hb_lt_a, hclamp_mono ha_lt_b]
  calc (Finset.univ.filter fun p : Fin P.M × Fin (2 ^ P.N) ↦ 0 < reconstructDist P ρ p).card
      ≤ (activePairs.image (fun q : Fin P.M × Fin (P.N + 1) ↦ (q.1, canonicalIdx P ρ q.2))).card :=
        Finset.card_le_card hsub
    _ ≤ activePairs.card := Finset.card_image_le
    _ = (activePairs.image (fun q : Fin P.M × Fin (P.N + 1) ↦ q.1.val + q.2.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (P.M + P.N + 1)).card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range]; have h1 := q.1.isLt; have h2 := q.2.isLt; omega
    _ = P.M + P.N + 1 := Finset.card_range _

private noncomputable def loThreshold (P : GameParams) (ρ v : Fin P.N → ℝ) : ℝ := by
  classical
  exact Finset.univ.fold max 0 (fun k : Fin P.N ↦ if v k = P.u_m then ρ k else 0)

private noncomputable def hiThreshold (P : GameParams) (ρ v : Fin P.N → ℝ) : ℝ := by
  classical
  exact Finset.univ.fold min 1 (fun k : Fin P.N ↦ if v k = P.u_M then ρ k else 1)

private lemma fold_max_le_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    s.fold max 0 f ≤ x ↔ 0 ≤ x ∧ ∀ k ∈ s, f k ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.fold_insert ha, max_le_iff, ih, and_left_comm]

private lemma lt_fold_min_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    x < s.fold min 1 f ↔ x < 1 ∧ ∀ k ∈ s, x < f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.fold_insert ha, lt_min_iff, ih, and_left_comm]

private lemma continuous_fold_op {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (op : ℝ → ℝ → ℝ)
    (hop : ∀ f g : X → ℝ, Continuous f → Continuous g → Continuous (fun x ↦ op (f x) (g x)))
    (hcomm : Std.Commutative op) (hassoc : Std.Associative op) (z : ℝ)
    (f : ι → X → ℝ) (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ s.fold op z (fun k ↦ f k x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [(funext fun _ ↦ Finset.fold_insert ha :
      (fun x ↦ (insert a s).fold op z (fun k ↦ f k x)) =
        fun x ↦ op (f a x) (s.fold op z (fun k ↦ f k x)))]
    exact hop _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma mem_Ico_lo_hi_iff (P : GameParams) {v : Fin P.N → ℝ} (hv : v ∈ ExtremeActionSpace P)
    (ρ : Fin P.N → ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x ∈ Ico (loThreshold P ρ v) (hiThreshold P ρ v) ↔
      (fun k : Fin P.N ↦ if ρ k ≤ x then P.u_m else P.u_M) = v := by
  classical
  simp only [mem_Ico, loThreshold, hiThreshold, fold_max_le_iff, lt_fold_min_iff, Finset.mem_univ,
    true_implies, funext_iff]; constructor
  · rintro ⟨⟨_, hlo⟩, ⟨_, hhi⟩⟩ k; rcases hv k with hvm | hvM
    · have hle : ρ k ≤ x := by simpa [hvm] using hlo k
      simp [hle, hvm]
    · have hlt : x < ρ k := by simpa [hvM] using hhi k
      simp [not_le_of_gt hlt, hvM]
  · intro heq; refine ⟨⟨hx.1, fun k ↦ ?_⟩, ⟨hx.2, fun k ↦ ?_⟩⟩
    · split_ifs with hvm
      · have hk := heq k; split_ifs at hk with hle; exacts [hle, by linarith [P.hu_lt, hvm]]
      · exact hx.1
    · split_ifs with hvM
      · have hk := heq k; split_ifs at hk with hle
        exacts [by linarith [P.hu_lt, hvM], not_le.mp hle]
      · exact hx.2

private lemma stepAction_eq_canonicalAction_on_Ico (P : GameParams) (ρ : Fin P.N → ℝ)
    (n : Fin (P.N + 1)) {x : ℝ}
    (hx : x ∈ Ico (augmentedRho P ρ n.castSucc) (augmentedRho P ρ n.succ)) :
    (fun k : Fin P.N ↦ if ρ k ≤ x then P.u_m else P.u_M) = canonicalAction P ρ n := by
  set σ := rhoPerm P ρ; ext k; let m : Fin P.N := σ.symm k
  have hk_eq : ρ k = ρ (σ m) := by simp [m, σ]
  rw [hk_eq]; by_cases hn0 : n.val = 0
  · have hn_eq : n = 0 := Fin.ext hn0; subst hn_eq
    have hx_lt : x < ρ (σ ⟨0, P.hN⟩) := by
      have h2 := hx.2; rwa [(Fin.ext rfl : (0 : Fin (P.N + 1)).succ =
        (⟨0, P.hN⟩ : Fin P.N).castSucc.succ), augmentedRho_castSucc_succ] at h2
    have hle_m := monotone_rhoPerm P ρ (show (⟨0, P.hN⟩ : Fin P.N) ≤ m from Nat.zero_le m.val)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hx_lt hle_m).not_ge]
    change P.u_M = canonicalAction P ρ (⟨0, P.hN⟩ : Fin P.N).castSucc k
    rw [canonicalAction_castSucc_apply, hk_eq, ite_eq_left_iff.mpr fun h ↦ absurd hle_m h]
  · by_cases hnN : n.val < P.N
    · let mP : Fin P.N := ⟨n.val - 1, by omega⟩; let mC : Fin P.N := ⟨n.val, hnN⟩
      have h_le_x : ρ (σ mP) ≤ x := by
        have h1 := hx.1; rwa [(Fin.ext (by simp [mP]; omega) : n.castSucc = mP.castSucc.succ),
          augmentedRho_castSucc_succ] at h1
      have hx_lt : x < ρ (σ mC) := by
        have h2 := hx.2; rwa [(Fin.ext (by simp [mC]) : n.succ = mC.castSucc.succ),
          augmentedRho_castSucc_succ] at h2
      rw [(Fin.ext rfl : n = mC.castSucc), canonicalAction_castSucc_apply, hk_eq]
      rcases le_or_gt m mP with hm_le | hm_gt
      · have h1 := le_trans (monotone_rhoPerm P ρ hm_le) h_le_x
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_le_of_lt h1 hx_lt).not_ge]
      · have hm_ge : mC ≤ m := Fin.le_def.mpr (by
          have : mP.val < m.val := hm_gt; simp [mC, mP] at *; omega)
        have h1 := monotone_rhoPerm P ρ hm_ge
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_of_lt_of_le hx_lt h1).not_ge,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    · have hn_last : n = Fin.last P.N := Fin.ext (by have := n.isLt; simp; omega)
      subst hn_last; let mL : Fin P.N := ⟨P.N - 1, Nat.sub_lt P.hN zero_lt_one⟩
      have h_le_x : ρ (σ mL) ≤ x := by
        have h1 := hx.1; rwa [(Fin.ext (by simp [mL]; omega) :
          (Fin.last P.N).castSucc = mL.castSucc.succ), augmentedRho_castSucc_succ] at h1
      have hm_le : m ≤ mL := Fin.le_def.mpr (by have := m.isLt; simp [mL]; omega)
      have h1 := le_trans (monotone_rhoPerm P ρ hm_le) h_le_x
      rw [canonicalAction_last_apply, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]

private lemma reconstructDist_apply_eq_max_min (P : GameParams) {ρ : Fin P.N → ℝ}
    (hρ : ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    reconstructDist P ρ (j, l) =
      max (min (P.ibar j.succ) (hiThreshold P ρ (extremeVec P l)) -
        max (P.ibar j.castSucc) (loThreshold P ρ (extremeVec P l))) 0 := by
  classical
  rw [reconstructDist_apply]; simp_rw [layerMass_def]
  conv_rhs => rw [← Real.volume_real_Ico, ← Set.Ico_inter_Ico]
  let J := Ico (P.ibar j.castSucc) (P.ibar j.succ)
  let B : Fin (P.N + 1) → Set ℝ := fun n ↦
    if extremeVec P l = canonicalAction P ρ n then
      J ∩ Ico (augmentedRho P ρ n.castSucc) (augmentedRho P ρ n.succ) else ∅
  have hunion_eq : J ∩ Ico (loThreshold P ρ (extremeVec P l)) (hiThreshold P ρ (extremeVec P l)) =
      ⋃ n : Fin (P.N + 1), B n := by
    ext x; simp only [B, mem_inter_iff, mem_iUnion]; constructor
    · rintro ⟨hx_j, hx_lh⟩; have hx01 := P.Ico_ibar_subset_Ico_zero_one j hx_j
      have hact := (mem_Ico_lo_hi_iff P (extremeVec_mem_extremeActionSpace P l) ρ hx01).mp hx_lh
      obtain ⟨n, hx_n⟩ := mem_iUnion.mp (Ico_partition_augmentedRho P hρ ▸ hx01)
      refine ⟨n, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦
        absurd (hact.symm.trans (stepAction_eq_canonicalAction_on_Ico P ρ n hx_n)) h]
      exact ⟨hx_j, hx_n⟩
    · rintro ⟨n, hx_n⟩; split_ifs at hx_n with heq
      · refine ⟨hx_n.1, ?_⟩
        rw [mem_Ico_lo_hi_iff P (extremeVec_mem_extremeActionSpace P l) ρ
          (P.Ico_ibar_subset_Ico_zero_one j hx_n.1),
          stepAction_eq_canonicalAction_on_Ico P ρ n hx_n.2, heq]
      · exact False.elim hx_n
  have hsum := measureReal_biUnion_finset (s := Finset.univ)
    (fun n₁ _ n₂ _ hne ↦ by
      change Disjoint (B n₁) (B n₂); dsimp only [B]; split_ifs
      exacts [(pairwiseDisjoint_Ico_augmentedRho P hρ trivial trivial hne).mono
        Set.inter_subset_right Set.inter_subset_right,
        disjoint_bot_right, disjoint_bot_left, disjoint_bot_left])
    (fun n _ ↦ by
      dsimp only [B]; split_ifs
      exacts [measurableSet_Ico.inter measurableSet_Ico, MeasurableSet.empty])
    (fun n _ ↦ by
      dsimp only [B]; split_ifs
      · exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
      · simp)
  simp only [Finset.mem_univ, Set.iUnion_true] at hsum; rw [← hunion_eq] at hsum; rw [hsum]
  exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [B]; split_ifs; exacts [rfl, by simp]

/-- Continuity of the reconstruction operator $\tilde{\pi}(\rho)$ on the unit hypercube
$[0, 1]^N$, including across sorting ties (`\label{Reduced_proof}`). -/
theorem continuousOn_reconstructDist (P : GameParams) :
    ContinuousOn (reconstructDist P) {ρ : Fin P.N → ℝ | ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1} := by
  classical
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun p ↦ ?_)
  have hlo : Continuous (fun ρ : Fin P.N → ℝ ↦ loThreshold P ρ (extremeVec P p.2)) :=
    continuous_fold_op Finset.univ max (fun _ _ hf hg ↦ hf.max hg) ⟨max_comm⟩ ⟨max_assoc⟩ 0
      (fun k (ρ : Fin P.N → ℝ) ↦ if extremeVec P p.2 k = P.u_m then ρ k else 0)
      fun k _ ↦ by split_ifs; exacts [continuous_apply k, continuous_const]
  have hhi : Continuous (fun ρ : Fin P.N → ℝ ↦ hiThreshold P ρ (extremeVec P p.2)) :=
    continuous_fold_op Finset.univ min (fun _ _ hf hg ↦ hf.min hg) ⟨min_comm⟩ ⟨min_assoc⟩ 1
      (fun k (ρ : Fin P.N → ℝ) ↦ if extremeVec P p.2 k = P.u_M then ρ k else 1)
      fun k _ ↦ by split_ifs; exacts [continuous_apply k, continuous_const]
  exact (((continuous_const.min hhi).sub (continuous_const.max hlo)).max
    continuous_const).continuousOn.congr fun ρ hρ ↦ reconstructDist_apply_eq_max_min P hρ p.1 p.2

/-! ### 2. Five-Step, Three-Type Illustration (Example 1 & Figure 2) -/

private lemma monotone_eq_of_equiv {N : ℕ} {f g : Fin N → ℝ} (hf : Monotone f) (hg : Monotone g)
    (e : Fin N ≃ Fin N) (he : ∀ m, f (e m) = g m) (r : Fin N) : f r = g r := by
  classical
  have hstep : ∀ {f' g' : Fin N → ℝ}, Monotone f' → Monotone g' →
      ∀ (e' : Fin N ≃ Fin N), (∀ m, f' (e' m) = g' m) → g' r ≤ f' r :=
    fun {f' g'} hf' hg' e' he' ↦ by
    by_contra hlt; push Not at hlt
    have hsub1 : (Finset.univ.filter fun m : Fin N ↦ m ≤ r) ⊆
        Finset.univ.filter fun m : Fin N ↦ f' m < g' r := fun m hm ↦ by
      rw [Finset.mem_filter] at hm ⊢; exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hf' hm.2) hlt⟩
    have hsub2 : (Finset.univ.filter fun m : Fin N ↦ g' m < g' r) ⊆
        Finset.univ.filter fun m : Fin N ↦ m < r := fun m hm ↦ by
      rw [Finset.mem_filter] at hm ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; exact not_lt_of_ge (hg' (not_lt.mp hge)) hm.2
    have hbij : (Finset.univ.filter fun m : Fin N ↦ f' m < g' r).card =
        (Finset.univ.filter fun m : Fin N ↦ g' m < g' r).card :=
      Finset.card_bij (fun m _ ↦ e'.symm m)
        (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← he', e'.apply_symm_apply]; exact (Finset.mem_filter.mp hm).2⟩)
        (fun _ _ _ _ h ↦ e'.symm.injective h)
        (fun b hb ↦ ⟨e' b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [he']; exact (Finset.mem_filter.mp hb).2⟩, e'.symm_apply_apply b⟩)
    have hcard_le : (Finset.univ.filter fun m : Fin N ↦ m ≤ r).card = r.val + 1 := by
      have himg : (Finset.univ.filter fun m : Fin N ↦ m ≤ r).image Fin.val =
          Finset.range (r.val + 1) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Fin.le_def]
        exact ⟨by rintro ⟨m, hm, rfl⟩; omega,
          fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx (Nat.succ_le_of_lt r.isLt)⟩, by simp; omega, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hcard_lt : (Finset.univ.filter fun m : Fin N ↦ m < r).card = r.val := by
      have himg : (Finset.univ.filter fun m : Fin N ↦ m < r).image Fin.val =
          Finset.range r.val := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Fin.lt_def]
        exact ⟨by rintro ⟨m, hm, rfl⟩; exact hm, fun hx ↦ ⟨⟨x, lt_trans hx r.isLt⟩, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hc1 := Finset.card_le_card hsub1; have hc2 := Finset.card_le_card hsub2; omega
  exact le_antisymm
    (hstep hg hf e.symm (fun m ↦ by rw [← he (e.symm m), e.apply_symm_apply])) (hstep hf hg e he)

private lemma example1_sorted_vals (P : GameParams) (hN : P.N = 5) (ρ : Fin P.N → ℝ)
    (h23 : ρ ⟨2, by omega⟩ ≤ ρ ⟨3, by omega⟩) (h31 : ρ ⟨3, by omega⟩ ≤ ρ ⟨1, by omega⟩)
    (h14 : ρ ⟨1, by omega⟩ ≤ ρ ⟨4, by omega⟩) (h40 : ρ ⟨4, by omega⟩ ≤ ρ ⟨0, by omega⟩) :
    let σ := rhoPerm P ρ
    ρ (σ ⟨0, by omega⟩) = ρ ⟨2, by omega⟩ ∧ ρ (σ ⟨1, by omega⟩) = ρ ⟨3, by omega⟩ ∧
    ρ (σ ⟨2, by omega⟩) = ρ ⟨1, by omega⟩ ∧ ρ (σ ⟨3, by omega⟩) = ρ ⟨4, by omega⟩ ∧
    ρ (σ ⟨4, by omega⟩) = ρ ⟨0, by omega⟩ := by
  let idxOfRank : Fin P.N → Fin P.N := fun r ↦ match r.val with
    | 0 => ⟨2, by omega⟩ | 1 => ⟨3, by omega⟩ | 2 => ⟨1, by omega⟩
    | 3 => ⟨4, by omega⟩ | _ => ⟨0, by omega⟩
  have hinj : Function.Injective idxOfRank := fun a b hab ↦ by
    rcases a with ⟨_ | _ | _ | _ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | _ | _ | _ | b, hb⟩ <;>
      simp only [idxOfRank, Fin.mk.injEq] at hab <;> first | rfl | omega
  let eRank : Fin P.N ≃ Fin P.N :=
    Equiv.ofBijective idxOfRank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  let g : Fin P.N → ℝ := fun r ↦ ρ (eRank r)
  have hg : Monotone g := fun a b hab ↦ by
    rcases a with ⟨_ | _ | _ | _ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | _ | _ | _ | b, hb⟩ <;>
      simp only [Fin.le_def] at hab <;>
      simp only [g, eRank, Equiv.ofBijective_apply, idxOfRank] <;> first | exact le_rfl | linarith
  have heq : ∀ r : Fin P.N, ρ (rhoPerm P ρ r) = g r := fun r ↦
    monotone_eq_of_equiv (monotone_rhoPerm P ρ) hg (eRank.trans (rhoPerm P ρ).symm)
      (fun m ↦ by simp [g]) r
  exact ⟨by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl⟩

/-- Example 1 (`dynamicGame_.tex:454-466` & Figure 2): for $N = 5$ and strictly ordered fractions
$\rho_2 < \rho_3 < \rho_1 < \rho_4 < \rho_0$, the six canonical actions $\bar{v}^0, \dots,
\bar{v}^5$ match the bang-bang vectors from Example 1. -/
theorem example1_canonicalActions (P : GameParams) (hN : P.N = 5) (ρ : Fin P.N → ℝ)
    (h23 : ρ ⟨2, by omega⟩ < ρ ⟨3, by omega⟩) (h31 : ρ ⟨3, by omega⟩ < ρ ⟨1, by omega⟩)
    (h14 : ρ ⟨1, by omega⟩ < ρ ⟨4, by omega⟩) (h40 : ρ ⟨4, by omega⟩ < ρ ⟨0, by omega⟩) :
    let idx5 : ℕ → Fin P.N := fun a ↦ ⟨a % 5, by have := Nat.mod_lt a (by decide : 0 < 5); omega⟩
    let idx6 : ℕ → Fin (P.N + 1) :=
      fun a ↦ ⟨a % 6, by have := Nat.mod_lt a (by decide : 0 < 6); omega⟩
    (∀ k : Fin P.N, canonicalAction P ρ (idx6 0) k = P.u_M) ∧
    (canonicalAction P ρ (idx6 1) (idx5 0) = P.u_M ∧ canonicalAction P ρ (idx6 1) (idx5 1) = P.u_M ∧
     canonicalAction P ρ (idx6 1) (idx5 2) = P.u_m ∧ canonicalAction P ρ (idx6 1) (idx5 3) = P.u_M ∧
     canonicalAction P ρ (idx6 1) (idx5 4) = P.u_M) ∧
    (canonicalAction P ρ (idx6 2) (idx5 0) = P.u_M ∧ canonicalAction P ρ (idx6 2) (idx5 1) = P.u_M ∧
     canonicalAction P ρ (idx6 2) (idx5 2) = P.u_m ∧ canonicalAction P ρ (idx6 2) (idx5 3) = P.u_m ∧
     canonicalAction P ρ (idx6 2) (idx5 4) = P.u_M) ∧
    (canonicalAction P ρ (idx6 3) (idx5 0) = P.u_M ∧ canonicalAction P ρ (idx6 3) (idx5 1) = P.u_m ∧
     canonicalAction P ρ (idx6 3) (idx5 2) = P.u_m ∧ canonicalAction P ρ (idx6 3) (idx5 3) = P.u_m ∧
     canonicalAction P ρ (idx6 3) (idx5 4) = P.u_M) ∧
    (canonicalAction P ρ (idx6 4) (idx5 0) = P.u_M ∧ canonicalAction P ρ (idx6 4) (idx5 1) = P.u_m ∧
     canonicalAction P ρ (idx6 4) (idx5 2) = P.u_m ∧ canonicalAction P ρ (idx6 4) (idx5 3) = P.u_m ∧
     canonicalAction P ρ (idx6 4) (idx5 4) = P.u_m) ∧
    (∀ k : Fin P.N, canonicalAction P ρ (idx6 5) k = P.u_m) := by
  dsimp only; obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ :=
    example1_sorted_vals P hN ρ h23.le h31.le h14.le h40.le
  have hc : ∀ (m : ℕ) (hm : m < P.N + 1) (hm' : m < P.N),
      (⟨m, hm⟩ : Fin (P.N + 1)) = (⟨m, hm'⟩ : Fin P.N).castSucc := fun _ _ _ ↦ Fin.ext rfl
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k; rw [hc 0 _ (by omega), canonicalAction_castSucc_apply, hs0]
    have hle : ρ ⟨2, by omega⟩ ≤ ρ k := by
      rcases k with ⟨_ | _ | _ | _ | _ | x, hx⟩ <;> first | exact le_rfl | linarith
    simp [hle]
  all_goals
    first
    | (intro k; rw [(Fin.ext (by simp [hN]) : (⟨5 % 6, by omega⟩ : Fin (P.N + 1)) = Fin.last P.N),
        canonicalAction_last_apply])
    | (rw [hc _ _ (by omega), canonicalAction_castSucc_apply]
       simp only [Nat.mod_eq_of_lt (by decide : 1 < 6), Nat.mod_eq_of_lt (by decide : 2 < 6),
         Nat.mod_eq_of_lt (by decide : 3 < 6), Nat.mod_eq_of_lt (by decide : 4 < 6),
         Nat.mod_eq_of_lt (by decide : 0 < 5), hs1, hs2, hs3, hs4]
       split_ifs with hle <;> first | rfl | linarith)

/-- Example 1 (`dynamicGame_.tex:454-466` & Figure 2): for $M = 3$, $N = 5$, and $0 \le \rho_2
\le \bar{i}_1 \le \rho_3 \le \rho_1 \le \rho_4 \le \bar{i}_2 \le \rho_0 \le 1$, the eight
nonzero interval masses from Corollary 2 match the table of Example 1. -/
theorem example1_layerMass (P : GameParams) (hM : P.M = 3) (hN : P.N = 5) (ρ : Fin P.N → ℝ)
    (h0_le : 0 ≤ ρ ⟨2, by omega⟩) (h2_i1 : ρ ⟨2, by omega⟩ ≤ P.ibar ⟨1, by omega⟩)
    (hi1_3 : P.ibar ⟨1, by omega⟩ ≤ ρ ⟨3, by omega⟩) (h3_1 : ρ ⟨3, by omega⟩ ≤ ρ ⟨1, by omega⟩)
    (h1_4 : ρ ⟨1, by omega⟩ ≤ ρ ⟨4, by omega⟩) (h4_i2 : ρ ⟨4, by omega⟩ ≤ P.ibar ⟨2, by omega⟩)
    (hi2_0 : P.ibar ⟨2, by omega⟩ ≤ ρ ⟨0, by omega⟩) (h0_1 : ρ ⟨0, by omega⟩ ≤ 1) :
    let t3 : ℕ → Fin P.M := fun a ↦ ⟨a % 3, by have := Nat.mod_lt a (by decide : 0 < 3); omega⟩
    let l6 : ℕ → Fin (P.N + 1) :=
      fun a ↦ ⟨a % 6, by have := Nat.mod_lt a (by decide : 0 < 6); omega⟩
    layerMass P ρ (t3 0) (l6 0) = ρ ⟨2, by omega⟩ ∧
    layerMass P ρ (t3 0) (l6 1) = P.ibar ⟨1, by omega⟩ - ρ ⟨2, by omega⟩ ∧
    layerMass P ρ (t3 1) (l6 1) = ρ ⟨3, by omega⟩ - P.typeMass (t3 0) ∧
    layerMass P ρ (t3 1) (l6 2) = ρ ⟨1, by omega⟩ - ρ ⟨3, by omega⟩ ∧
    layerMass P ρ (t3 1) (l6 3) = ρ ⟨4, by omega⟩ - ρ ⟨1, by omega⟩ ∧
    layerMass P ρ (t3 1) (l6 4) = P.ibar ⟨2, by omega⟩ - ρ ⟨4, by omega⟩ ∧
    layerMass P ρ (t3 2) (l6 4) = ρ ⟨0, by omega⟩ - P.ibar ⟨2, by omega⟩ ∧
    layerMass P ρ (t3 2) (l6 5) = 1 - ρ ⟨0, by omega⟩ := by
  dsimp only; obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ :=
    example1_sorted_vals P hN ρ (by linarith) h3_1 h1_4 (by linarith)
  have hibar0 : P.ibar (⟨0, by omega⟩ : Fin P.M).castSucc = 0 := P.hibar0
  have hibar1s : P.ibar (⟨0, by omega⟩ : Fin P.M).succ = P.ibar ⟨1, by omega⟩ := rfl
  have hibar1c : P.ibar (⟨1, by omega⟩ : Fin P.M).castSucc = P.ibar ⟨1, by omega⟩ := rfl
  have hibar2s : P.ibar (⟨1, by omega⟩ : Fin P.M).succ = P.ibar ⟨2, by omega⟩ := rfl
  have hibar2c : P.ibar (⟨2, by omega⟩ : Fin P.M).castSucc = P.ibar ⟨2, by omega⟩ := rfl
  have hibar3s : P.ibar (⟨2, by omega⟩ : Fin P.M).succ = 1 :=
    (Fin.ext (by simp [hM]) : (⟨2, by omega⟩ : Fin P.M).succ = Fin.last P.M) ▸ P.hibarM
  have hm0_eq : P.typeMass ⟨0 % 3, by omega⟩ = P.ibar ⟨1, by omega⟩ := by
    rw [P.typeMass_def, hibar1s, hibar0, sub_zero]
  simp only [Nat.mod_eq_of_lt (by decide : 0 < 3), Nat.mod_eq_of_lt (by decide : 1 < 3),
    Nat.mod_eq_of_lt (by decide : 2 < 3), Nat.mod_eq_of_lt (by decide : 3 < 6),
    Nat.mod_eq_of_lt (by decide : 4 < 6), Nat.mod_eq_of_lt (by decide : 5 < 6),
    layerMass_eq_max_min, hm0_eq]
  have hc : ∀ (m : ℕ) (hm : m < P.N + 1) (hm' : m < P.N),
      (⟨m, hm⟩ : Fin (P.N + 1)).succ = (⟨m, hm'⟩ : Fin P.N).castSucc.succ :=
    fun _ _ _ ↦ Fin.ext rfl
  have hs : ∀ (m : ℕ) (hm : m + 1 < P.N + 1) (hm' : m < P.N),
      (⟨m + 1, hm⟩ : Fin (P.N + 1)).castSucc = (⟨m, hm'⟩ : Fin P.N).castSucc.succ :=
    fun _ _ _ ↦ Fin.ext rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(Fin.ext rfl : (⟨0, by omega⟩ : Fin (P.N + 1)).castSucc = 0), hc 0 _ (by omega),
      augmentedRho_zero, augmentedRho_castSucc_succ, hs0, hibar0, hibar1s, max_self,
      min_eq_right h2_i1, sub_zero, max_eq_left h0_le]
  · rw [hs 0 _ (by omega), hc 1 _ (by omega), augmentedRho_castSucc_succ,
      augmentedRho_castSucc_succ, hs0, hs1, hibar0, hibar1s, max_eq_right h0_le,
      min_eq_left hi1_3, max_eq_left (sub_nonneg.mpr h2_i1)]
  · rw [hs 0 _ (by omega), hc 1 _ (by omega), augmentedRho_castSucc_succ,
      augmentedRho_castSucc_succ, hs0, hs1, hibar1c, hibar2s, max_eq_left h2_i1,
      min_eq_right (le_trans (le_trans h3_1 h1_4) h4_i2), max_eq_left (sub_nonneg.mpr hi1_3)]
  · rw [hs 1 _ (by omega), hc 2 _ (by omega), augmentedRho_castSucc_succ,
      augmentedRho_castSucc_succ, hs1, hs2, hibar1c, hibar2s, max_eq_right hi1_3,
      min_eq_right (le_trans h1_4 h4_i2), max_eq_left (sub_nonneg.mpr h3_1)]
  · rw [hs 2 _ (by omega), hc 3 _ (by omega), augmentedRho_castSucc_succ,
      augmentedRho_castSucc_succ, hs2, hs3, hibar1c, hibar2s,
      max_eq_right (le_trans hi1_3 h3_1), min_eq_right h4_i2, max_eq_left (sub_nonneg.mpr h1_4)]
  · rw [hs 3 _ (by omega), hc 4 _ (by omega), augmentedRho_castSucc_succ,
      augmentedRho_castSucc_succ, hs3, hs4, hibar1c, hibar2s,
      max_eq_right (le_trans (le_trans hi1_3 h3_1) h1_4), min_eq_left hi2_0,
      max_eq_left (sub_nonneg.mpr h4_i2)]
  · rw [hs 3 _ (by omega), hc 4 _ (by omega), augmentedRho_castSucc_succ,
      augmentedRho_castSucc_succ, hs3, hs4, hibar2c, hibar3s, max_eq_left h4_i2,
      min_eq_right h0_1, max_eq_left (sub_nonneg.mpr hi2_0)]
  · rw [hs 4 _ (by omega), (Fin.ext (by simp [hN]) : (⟨5, by omega⟩ : Fin (P.N + 1)).succ =
      Fin.last (P.N + 1)), augmentedRho_castSucc_succ, augmentedRho_last, hs4, hibar2c, hibar3s,
      max_eq_right hi2_0, min_self, max_eq_left (sub_nonneg.mpr h0_1)]

/-! ### 3. Reduced-Order Merit Function and Equilibrium Characterization (`\label{Reduced}`) -/

/-- Reduced-order merit function $H(\rho)$ (`\eqref{Redu_Eq}`). -/
noncomputable def reducedMerit (P : GameParams) (ρ : Fin P.N → ℝ) : ℝ :=
  ∑ j : Fin P.M, ∑ n : Fin (P.N + 1), layerMass P ρ j n *
    (costVec P (reconstructDist P ρ) (j, canonicalIdx P ρ n) -
      minTypeCost P (reconstructDist P ρ) j)

lemma reducedMerit_def (P : GameParams) (ρ : Fin P.N → ℝ) :
    reducedMerit P ρ = ∑ j : Fin P.M, ∑ n : Fin (P.N + 1), layerMass P ρ j n *
      (costVec P (reconstructDist P ρ) (j, canonicalIdx P ρ n) -
        minTypeCost P (reconstructDist P ρ) j) := by delta reducedMerit; rfl

/-- Inner-product identity $H(\rho) = \langle \tilde{\pi}(\rho), \Phi(\tilde{\pi}(\rho)) \rangle$
(`\label{Reduced_proof}`). -/
theorem reducedMerit_eq_inner_excessCost (P : GameParams) (ρ : Fin P.N → ℝ) :
    reducedMerit P ρ = inner ℝ (reconstructDist P ρ) (excessCost P (reconstructDist P ρ)) := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, excessCost_apply, reconstructDist_apply,
    reducedMerit_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.sum_eq_single (canonicalIdx P ρ n)]
  · simp [mul_comm]
  · intro l _ hne; rw [ite_eq_right_iff.mpr fun h ↦ absurd
      (injective_extremeVec P (h.trans (extremeVec_canonicalIdx P ρ n).symm)) hne, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Non-negativity $H(\rho) \ge 0$ for every $\rho \in \mathbb{R}^N$ (`\label{Reduced}`). -/
theorem reducedMerit_nonneg (P : GameParams) (ρ : Fin P.N → ℝ) : 0 ≤ reducedMerit P ρ :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun n _ ↦ mul_nonneg (layerMass_nonneg P ρ j n)
    (sub_nonneg.mpr (minTypeCost_le P (reconstructDist P ρ) j (canonicalIdx P ρ n)))

private lemma continuousOn_minTypeCost (P : GameParams) (j : Fin P.M) :
    ContinuousOn (fun π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) ↦ minTypeCost P π j)
      (DistSet P) := by
  classical
  rw [(funext fun π ↦ minTypeCost_def P π j : (fun π ↦ minTypeCost P π j) =
    fun π ↦ Finset.univ.inf' Finset.univ_nonempty (fun l ↦ costVec P π (j, l)))]
  have hrec : ∀ (s : Finset (Fin (2 ^ P.N))) (hs : s.Nonempty),
      ContinuousOn (fun π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) ↦
        s.inf' hs (fun l ↦ costVec P π (j, l))) (DistSet P) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | insert a s _ ih =>
      intro _; rcases s.eq_empty_or_nonempty with rfl | hs
      · rw [(by ext π; simp : (fun π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) ↦
            (insert a (∅ : Finset _)).inf' (Finset.insert_nonempty a _)
              (fun l ↦ costVec P π (j, l))) = fun π ↦ costVec P π (j, a))]
        exact (PiLp.continuous_apply 2 _ (j, a)).comp_continuousOn (continuousOn_costVec P)
      · rw [(funext fun _ ↦ Finset.inf'_insert hs _ :
          (fun π ↦ (insert a s).inf' (Finset.insert_nonempty a s) (fun l ↦ costVec P π (j, l))) =
            fun π ↦ min (costVec P π (j, a)) (s.inf' hs (fun l ↦ costVec P π (j, l))))]
        exact fun π hπ ↦ ((PiLp.continuous_apply 2 _ (j, a)).comp_continuousOn
          (continuousOn_costVec P) π hπ).min (ih hs π hπ)
  exact hrec Finset.univ Finset.univ_nonempty

private lemma continuousOn_excessCost (P : GameParams) :
    ContinuousOn (excessCost P) (DistSet P) := by
  rw [(funext (excessCost_def P) :
    excessCost P = fun π ↦ WithLp.toLp 2 (fun p ↦ costVec P π p - minTypeCost P π p.1))]
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun p ↦
    ((PiLp.continuous_apply 2 _ p).comp_continuousOn (continuousOn_costVec P)).sub
      (continuousOn_minTypeCost P p.1))

/-- Continuity of the reduced-order merit function $H(\rho)$ on $[0, 1]^N$ (`\label{Reduced}`). -/
theorem continuousOn_reducedMerit (P : GameParams) :
    ContinuousOn (reducedMerit P) {ρ : Fin P.N → ℝ | ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1} := by
  rw [(funext (reducedMerit_eq_inner_excessCost P) :
    reducedMerit P = fun ρ ↦ inner ℝ (reconstructDist P ρ) (excessCost P (reconstructDist P ρ)))]
  exact continuous_inner.comp_continuousOn ((continuousOn_reconstructDist P).prodMk
    ((continuousOn_excessCost P).comp (continuousOn_reconstructDist P)
      fun _ hρ ↦ reconstructDist_mem_distSet P hρ))

/-- Proposition 5 (`\label{Reduced}`, `\eqref{Redu_Eq}`): for $\rho \in [0, 1]^N$, the
reconstructed strategy distribution $\tilde{\pi}(\rho)$ is a Nash equilibrium if and only if
$H(\rho) = 0$. -/
theorem isNashEquilibrium_reconstructDist_iff_reducedMerit_eq_zero (P : GameParams)
    {ρ : Fin P.N → ℝ} (hρ : ∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) :
    IsNashEquilibrium P (reconstructDist P ρ) ↔ reducedMerit P ρ = 0 := by
  have hmem := reconstructDist_mem_distSet P hρ
  rw [isNashEquilibrium_iff_ncp_inner P hmem, reducedMerit_eq_inner_excessCost]
  exact ⟨fun ⟨_, _, h0⟩ ↦ h0, fun h0 ↦ ⟨(mem_distSet_iff.mp hmem).1, excessCost_nonneg P _, h0⟩⟩

private noncomputable def cumMass (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) (r : Fin (2 ^ P.N + 1)) :
    ℝ := by
  classical
  exact P.ibar j.castSucc +
    ∑ l ∈ Finset.univ.filter (fun l : Fin (2 ^ P.N) ↦ l.val < r.val), π (j, l)

private lemma cumMass_zero (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (j : Fin P.M) : cumMass P π j 0 = P.ibar j.castSucc := by
  classical
  simp [cumMass]

private lemma cumMass_last (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (hπ : π ∈ DistSet P) (j : Fin P.M) : cumMass P π j (Fin.last (2 ^ P.N)) = P.ibar j.succ := by
  classical
  have hfilt : (Finset.univ.filter fun l : Fin (2 ^ P.N) ↦ l.val < (Fin.last (2 ^ P.N)).val) =
      Finset.univ := by ext l; simp
  simp only [cumMass, hfilt, (mem_distSet_iff.mp hπ).2 j, P.typeMass_def]; ring

private lemma cumMass_succ_sub (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    cumMass P π j l.succ - cumMass P π j l.castSucc = π (j, l) := by
  classical
  have hfilt : (Finset.univ.filter fun l' : Fin (2 ^ P.N) ↦ l'.val < l.succ.val) =
      insert l (Finset.univ.filter fun l' : Fin (2 ^ P.N) ↦ l'.val < l.castSucc.val) := by
    ext l'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  dsimp only [cumMass]; rw [hfilt, Finset.sum_insert (by simp)]; ring

private lemma monotone_cumMass (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (hπ : π ∈ DistSet P) (j : Fin P.M) : Monotone (cumMass P π j) := fun r₁ r₂ hr ↦ by
  classical
  dsimp only [cumMass]
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ ↦
    (mem_distSet_iff.mp hπ).1 j l) _
  intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact lt_of_lt_of_le hl hr

/-- Existence of a reduced-order equilibrium vector $\rho \in [0, 1]^N$ satisfying $H(\rho) = 0$
for any standing parameter set `P : GameParams` (`\label{Reduced}`). -/
theorem exists_reducedMerit_eq_zero (P : GameParams) :
    ∃ ρ : Fin P.N → ℝ, (∀ k : Fin P.N, ρ k ∈ Icc (0 : ℝ) 1) ∧ reducedMerit P ρ = 0 := by
  classical
  obtain ⟨π, hNE⟩ := exists_isNashEquilibrium P
  obtain ⟨hπ, hNE_opt⟩ := isNashEquilibrium_iff.mp hNE
  have h_in_ibar : ∀ {j : Fin P.M} {l : Fin (2 ^ P.N)} {i : ℝ},
      i ∈ Ico (cumMass P π j l.castSucc) (cumMass P π j l.succ) →
      i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) := fun {j _ _} hi ↦
    ⟨le_trans ((cumMass_zero P π j) ▸ monotone_cumMass P hπ j (Fin.zero_le _)) hi.1,
     lt_of_lt_of_le hi.2 ((cumMass_last P hπ j) ▸ monotone_cumMass P hπ j (Fin.le_last _))⟩
  have hex_slice : ∀ {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1), ∃ l : Fin (2 ^ P.N),
      cumMass P π (P.typeOf i) l.castSucc ≤ i ∧ i < cumMass P π (P.typeOf i) l.succ := by
    intro i hi; let j := P.typeOf i; have hij := P.mem_Ico_ibar_typeOf hi
    obtain ⟨l, hl1, hl2⟩ := find_fin_step (fun r ↦ i < cumMass P π j r)
      (by rw [cumMass_zero]; exact not_lt_of_ge hij.1) (by rw [cumMass_last P hπ j]; exact hij.2)
    exact ⟨l, not_lt.mp hl1, hl2⟩
  let idxOf : ℝ → Fin (2 ^ P.N) := fun i ↦
    if hi : i ∈ Ico (0 : ℝ) 1 then (hex_slice hi).choose else ⟨0, Nat.two_pow_pos P.N⟩
  let u : ℝ → Fin P.N → ℝ := fun i ↦ extremeVec P (idxOf i)
  have hidx_spec : ∀ {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1), i ∈ Ico (cumMass P π (P.typeOf i)
      (idxOf i).castSucc) (cumMass P π (P.typeOf i) (idxOf i).succ) := fun {i} hi ↦ by
    dsimp only [idxOf]; rw [dite_eq_left hi]; exact (hex_slice hi).choose_spec
  have hidx_eq : ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)) {i : ℝ},
      i ∈ Ico (cumMass P π j l.castSucc) (cumMass P π j l.succ) →
      i ∈ Ico (0 : ℝ) 1 ∧ idxOf i = l := by
    intro j l i hi_jl; have hi_ibar := h_in_ibar hi_jl
    have hi01 := P.Ico_ibar_subset_Ico_zero_one j hi_ibar; refine ⟨hi01, ?_⟩
    have hsp := hidx_spec hi01; rw [P.typeOf_eq_of_mem_Ico j hi_ibar] at hsp
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hsp.2, hi_jl.1, monotone_cumMass P hπ j (show (idxOf i).succ ≤ l.castSucc by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]
    · linarith [hi_jl.2, hsp.1, monotone_cumMass P hπ j (show l.succ ≤ (idxOf i).castSucc by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]
  have hslice_eq : ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)),
      {i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) | u i = extremeVec P l} =
        Ico (cumMass P π j l.castSucc) (cumMass P π j l.succ) := fun j l ↦ by
    ext i; simp only [Set.mem_ofPred_eq, u]; constructor
    · rintro ⟨hi_j, heq_u⟩; have hsp := hidx_spec (P.Ico_ibar_subset_Ico_zero_one j hi_j)
      rwa [P.typeOf_eq_of_mem_Ico j hi_j, injective_extremeVec P heq_u] at hsp
    · intro hi_jl; obtain ⟨_, rfl⟩ := hidx_eq j l hi_jl; exact ⟨h_in_ibar hi_jl, rfl⟩
  have hu_mon : IsMonotoneExtremeProfile P u := by
    refine isMonotoneExtremeProfile_iff.mpr
      ⟨fun i _ ↦ extremeVec_mem_extremeActionSpace P (idxOf i), ?_, ?_⟩
    · intro k S _
      let l0 : Fin (2 ^ P.N) := ⟨0, Nat.two_pow_pos P.N⟩
      have hpre : (fun i ↦ u i k) ⁻¹' S =
          (if extremeVec P l0 k ∈ S then (Ico (0 : ℝ) 1)ᶜ else ∅) ∪
            ⋃ (p : Fin P.M × Fin (2 ^ P.N)), if extremeVec P p.2 k ∈ S then
              Ico (cumMass P π p.1 p.2.castSucc) (cumMass P π p.1 p.2.succ) else ∅ := by
        ext i; simp only [mem_preimage, mem_union, mem_iUnion]
        by_cases hi01 : i ∈ Ico (0 : ℝ) 1
        · have hnot_c :
              i ∉ (if extremeVec P l0 k ∈ S then (Ico (0 : ℝ) 1)ᶜ else (∅ : Set ℝ)) := by
            split_ifs <;> simp [hi01]
          simp only [hnot_c, false_or]; constructor
          · intro hux; refine ⟨(P.typeOf i, idxOf i), ?_⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hux h]; exact hidx_spec hi01
          · rintro ⟨⟨j, l⟩, hi_jl⟩; split_ifs at hi_jl with hlx
            · obtain ⟨_, hidx_l⟩ := hidx_eq j l hi_jl; dsimp only [u]; rw [hidx_l]; exact hlx
            · exact False.elim hi_jl
        · have hnot_u : ¬ ∃ p : Fin P.M × Fin (2 ^ P.N), i ∈ (if extremeVec P p.2 k ∈ S then
              Ico (cumMass P π p.1 p.2.castSucc) (cumMass P π p.1 p.2.succ) else ∅) := by
            rintro ⟨⟨j, l⟩, hi_jl⟩; split_ifs at hi_jl
            exacts [hi01 (hidx_eq j l hi_jl).1, hi_jl]
          have hidx0 : idxOf i = l0 := by dsimp only [idxOf]; rw [dite_eq_right hi01]
          simp only [hnot_u, or_false, u, hidx0]
          by_cases h0x : extremeVec P l0 k ∈ S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0x h]; simp [hi01, h0x]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0x]; simp [h0x]
      rw [hpre]; refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun _ ↦ ?_)
      · split_ifs; exacts [measurableSet_Ico.compl, MeasurableSet.empty]
      · split_ifs; exacts [measurableSet_Ico, MeasurableSet.empty]
    · intro i₁ hi₁ i₂ hi₂
      have hpos_π : ∀ {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1), 0 < π (P.typeOf i, idxOf i) :=
        fun {i} hi ↦ by
          have hsp := hidx_spec hi; rw [← cumMass_succ_sub P π (P.typeOf i) (idxOf i)]
          linarith [hsp.1, hsp.2]
      have hopt₁ := hNE_opt (P.typeOf i₁) (idxOf i₁) (hpos_π hi₁)
      have hopt₂ := hNE_opt (P.typeOf i₂) (idxOf i₂) (hpos_π hi₂)
      by_cases hI0 : ∃ j₀ : Fin P.M, 0 < P.I0 j₀
      · have hIf := IfStepDist_pos P hπ hI0
        have hm₁ := isMinOn_auxCost_of_costVec_eq_minTypeCost_pos P hIf hopt₁
        have hm₂ := isMinOn_auxCost_of_costVec_eq_minTypeCost_pos P hIf hopt₂
        exact ⟨fun hlt ↦ optimal_action_antitone_in_b P (P.bParam_pos _) hlt (ubarStepDist P π)
            hIf (extremeVec_mem_actionSpace P _) hm₁ (extremeVec_mem_actionSpace P _) hm₂,
          fun heq ↦ optimal_action_comparable_of_eq_b P (P.bParam_pos (P.typeOf i₁))
            (ubarStepDist P π) hIf (extremeVec_mem_actionSpace P (idxOf i₁)) hm₁
            (extremeVec_mem_actionSpace P (idxOf i₂)) (heq ▸ hm₂)⟩
      · push Not at hI0
        have hall0 : ∀ j : Fin P.M, P.I0 j = 0 := fun j ↦ le_antisymm (hI0 j) (P.hI0_nonneg j)
        have hu₁ := extremeVec_eq_u_M_of_I0_eq_zero P hπ hall0 hopt₁
        have hu₂ := extremeVec_eq_u_M_of_I0_eq_zero P hπ hall0 hopt₂
        exact ⟨fun _ k ↦ by dsimp only [u]; rw [hu₁, hu₂],
          fun _ ↦ Or.inl fun k ↦ by dsimp only [u]; rw [hu₁, hu₂]⟩
  let ρ := upperFraction P u; refine ⟨ρ, fun k ↦ upperFraction_mem_Icc P u k, ?_⟩
  have hpi_eq : reconstructDist P ρ = π := by
    ext ⟨j, l⟩
    rw [reconstructDist_eq_of_isMonotoneExtremeProfile P hu_mon j l, hslice_eq j l,
      Real.volume_real_Ico, cumMass_succ_sub, max_eq_left ((mem_distSet_iff.mp hπ).1 j l)]
  rw [← isNashEquilibrium_reconstructDist_iff_reducedMerit_eq_zero P
    (fun k ↦ upperFraction_mem_Icc P u k), hpi_eq]; exact hNE

end

end Papers.arxiv_2105_12431
