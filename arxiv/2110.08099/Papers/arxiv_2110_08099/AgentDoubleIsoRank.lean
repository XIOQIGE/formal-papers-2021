module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v2, 2021-11-30), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.AgentSingularNullity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.Hausdorff

/-!
# Section 3: Codimension-Two Double-Switching Locus & Transverse Single-Hypersurface Structure

This module establishes two key structural results needed for the multi-crossing flow Jacobian and
global a.e. well-posedness in Section 3 (`main.tex:860-882`) of Benedetto–Caglioti–Rossi
(`arXiv:2110.08099v2`):

1. **Pullback nullity of the codimension-two double-switching locus `isDoubleIsoRankState`
   (`volume_locallyLipschitz_pullback_doubleIsoRankState_eq_zero`)**:
   the set $Z_{\mathrm{double}}$ where two independent distance-switching conditions hold
   simultaneously (or a spatial collision occurs in dimension $d \ge 2$) satisfies
   $\dim_H(\mathbb{R} \times Z_{\mathrm{double}}) \le 2 N d - 1 < 2 N d$, so its space-time
   pullback under any locally Lipschitz flow map has Lebesgue measure zero.
2. **Transverse single-hypersurface decomposition on $\mathcal{S}_r^* \setminus Z_{\mathrm{double}}$
   (`single_hypersurface_of_isoRankRegularExt_not_double`)**:
   near every point $z_c \in \mathcal{S}_r^* \setminus Z_{\mathrm{double}}$ (in every dimension
   $d \ge 1$, including $d = 1$ two-particle crossings), $\mathcal{S}$ coincides locally with the
   zero locus $\{h = 0\}$ of a single smooth purely spatial function $h$ with nonzero normal
   velocity $dh(A_w z_c) = dh(z_c.2, 0) \ne 0$, and the two half-balls $\{h < 0\}$ and $\{h > 0\}$
   lie in $\mathcal{R}$ with constant linear generators of trace $-d N \gamma_N$.

## Main declarations

* `isDoubleIsoRankState`
* `volume_locallyLipschitz_pullback_doubleIsoRankState_eq_zero`
* `agentLinearFieldCLM_congr_offDiag`
* `single_hypersurface_of_isoRankRegularExt_not_double`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

section DoubleIsoRankNullity

private local instance instIsAddHaarMeasureAgentPos (N d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d))) :=
  Measure.pi.isAddHaarMeasure _

private local instance instIsAddHaarMeasureAgentState (N d : ℕ) :
    Measure.IsAddHaarMeasure
      (volume : Measure
        ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))) :=
  Measure.prod.instIsAddHaarMeasure volume volume

/-- Codimension-two locus $Z_{\mathrm{double}}$ where two independent distance-switching conditions
hold simultaneously (or a spatial collision occurs in dimension $d \ge 2$). -/
@[expose] def isDoubleIsoRankState {N d : ℕ}
    (z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) : Prop :=
  (2 ≤ d ∧ ∃ a b : Fin N, a ≠ b ∧ z.1 a = z.1 b) ∨
  (∃ a b c m : Fin N, a ≠ b ∧ c ≠ m ∧ ¬ ((a = c ∧ b = m) ∨ (a = m ∧ b = c)) ∧
    z.1 a = z.1 b ∧ z.1 c = z.1 m) ∨
  (∃ a b i j k : Fin N, a ≠ b ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    z.1 a = z.1 b ∧ z.1 i ≠ z.1 j ∧ z.1 i ≠ z.1 k ∧ z.1 j ≠ z.1 k ∧
    dist (z.1 i) (z.1 k) = dist (z.1 j) (z.1 k)) ∨
  (∃ i j k i' j' k' : Fin N,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i' ≠ j' ∧ i' ≠ k' ∧ j' ≠ k' ∧
    ¬ (k = k' ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) ∧
    z.1 i ≠ z.1 j ∧ z.1 i ≠ z.1 k ∧ z.1 j ≠ z.1 k ∧
    z.1 i' ≠ z.1 j' ∧ z.1 i' ≠ z.1 k' ∧ z.1 j' ≠ z.1 k' ∧
    dist (z.1 i) (z.1 k) = dist (z.1 j) (z.1 k) ∧
    dist (z.1 i') (z.1 k') = dist (z.1 j') (z.1 k'))

private lemma surjective_fderiv_two_sqDistDiff {N d : ℕ}
    {i j k i' j' k' : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (hne_tie : ¬ (k = k' ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))))
    {z : AgentState N d}
    (hxij : z.1 i ≠ z.1 j) (hxik : z.1 i ≠ z.1 k) (hxjk : z.1 j ≠ z.1 k)
    (hxij' : z.1 i' ≠ z.1 j') (hxik' : z.1 i' ≠ z.1 k') (hxjk' : z.1 j' ≠ z.1 k')
    (h0_1 : sqDistDiff i j k z = 0) (h0_2 : sqDistDiff i' j' k' z = 0) :
    Function.Surjective
      (fderiv ℝ (fun w : AgentState N d ↦ (sqDistDiff i j k w, sqDistDiff i' j' k' w)) z) := by
  classical
  let G (w : AgentState N d) : ℝ × ℝ := (sqDistDiff i j k w, sqDistDiff i' j' k' w)
  have hd1 : DifferentiableAt ℝ (sqDistDiff i j k) z :=
    (contDiff_sqDistDiff i j k).contDiffAt.differentiableAt (by decide)
  have hd2 : DifferentiableAt ℝ (sqDistDiff i' j' k') z :=
    (contDiff_sqDistDiff i' j' k').contDiffAt.differentiableAt (by decide)
  have hfderiv (δ : AgentState N d) :
      fderiv ℝ G z δ = (fderiv ℝ (sqDistDiff i j k) z δ, fderiv ℝ (sqDistDiff i' j' k') z δ) :=
    (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt).fderiv ▸ rfl
  have hgrad_single {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (m : Fin N) (v : Space d) :
      fderiv ℝ (sqDistDiff a b c) z (Pi.single m v, 0) =
        2 * inner ℝ (if m = a then z.1 a - z.1 c
          else if m = b then -(z.1 b - z.1 c)
          else if m = c then z.1 b - z.1 a else 0) v := by
    rw [fderiv_sqDistDiff_apply]
    dsimp only
    by_cases hma : m = a
    · subst hma
      simp only [↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hac.symm,
        Pi.single_eq_of_ne hab.symm, sub_zero, inner_zero_right, mul_zero]
    · by_cases hmb : m = b
      · subst hmb
        simp only [hma, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hma),
          Pi.single_eq_of_ne hbc.symm, sub_zero, inner_zero_right, mul_zero, zero_sub,
          inner_neg_left]
        ring
      · by_cases hmc : m = c
        · subst hmc
          simp only [hma, hmb, ↓reduceIte, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm hma), Pi.single_eq_of_ne (Ne.symm hmb), zero_sub,
            inner_neg_right, inner_sub_left]
          ring
        · simp only [hma, hmb, hmc, ↓reduceIte,
            Pi.single_eq_of_ne (Ne.symm hma), Pi.single_eq_of_ne (Ne.symm hmb),
            Pi.single_eq_of_ne (Ne.symm hmc), sub_zero, inner_zero_right, inner_zero_left,
            mul_zero]
  let S₁ : Finset (Fin N) := {i, j, k}
  let S₂ : Finset (Fin N) := {i', j', k'}
  by_cases hS_eq : S₁ = S₂
  · have hkk' : k ≠ k' := fun hkk ↦ hne_tie ⟨hkk, by
      subst hkk
      have hi'_mem : i' ∈ S₁ := hS_eq ▸ Finset.mem_insert_self i' {j', k}
      have hj'_mem : j' ∈ S₁ :=
        hS_eq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self j' {k}))
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hi'_mem hj'_mem
      rcases hi'_mem with rfl | rfl | rfl
      · rcases hj'_mem with rfl | rfl | rfl
        · exact absurd rfl hij'
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd rfl hjk'
      · rcases hj'_mem with rfl | rfl | rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hij'
        · exact absurd rfl hjk'
      · exact absurd rfl hik'⟩
    have hk'_in : k' ∈ S₁ := hS_eq ▸
      Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self k'))))
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hk'_in
    have hdist1 : dist (z.1 i) (z.1 k) = dist (z.1 j) (z.1 k) :=
      (sqDistDiff_eq_zero_iff i j k z).mp h0_1
    have hdist2 : dist (z.1 i') (z.1 k') = dist (z.1 j') (z.1 k') :=
      (sqDistDiff_eq_zero_iff i' j' k' z).mp h0_2
    let g₁ (m : Fin N) : Space d :=
      if m = i then z.1 i - z.1 k
      else if m = j then -(z.1 j - z.1 k)
      else if m = k then z.1 j - z.1 i else 0
    let g₂ (m : Fin N) : Space d :=
      if m = i' then z.1 i' - z.1 k'
      else if m = j' then -(z.1 j' - z.1 k')
      else if m = k' then z.1 j' - z.1 i' else 0
    let u_vec : Space d × Space d := (g₁ i, g₁ j)
    let w_vec : Space d × Space d := (g₂ i, g₂ j)
    have hnot_eq_col {a_v b_v : Space d} (ha_ne : a_v ≠ 0) (hab_ne : a_v ≠ b_v)
        (hnorm : ‖a_v‖ = ‖b_v‖) (c : ℝ) :
        ¬ (-b_v = c • a_v ∧ b_v - a_v = -(c • b_v)) := by
      rintro ⟨h1, h2⟩
      have hn : ‖b_v‖ = |c| * ‖a_v‖ := by
        simpa [norm_neg, norm_smul] using congrArg norm h1
      have ha_pos : 0 < ‖a_v‖ := norm_pos_iff.mpr ha_ne
      have habs_c : |c| = 1 := by
        rw [← hnorm] at hn
        exact mul_right_cancel₀ ha_pos.ne' (hn.symm.trans (one_mul _).symm)
      rcases abs_eq (zero_le_one' ℝ) |>.mp habs_c with rfl | rfl
      · exact ha_ne (by
          ext m
          have hm1 := congrArg (fun v : Space d ↦ v m) h1
          have hm2 := congrArg (fun v : Space d ↦ v m) h2
          simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.zero_apply] at hm1 hm2 ⊢
          linarith)
      · exact hab_ne (by
          ext m
          have hm1 := congrArg (fun v : Space d ↦ v m) h1
          simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hm1
          linarith)
    have hnot_col : ¬ ∃ c : ℝ, w_vec = c • u_vec := by
      rintro ⟨c, hc_eq⟩
      have hci : g₂ i = c • g₁ i := congrArg Prod.fst hc_eq
      have hcj : g₂ j = c • g₁ j := congrArg Prod.snd hc_eq
      let a_v : Space d := z.1 i - z.1 k
      let b_v : Space d := z.1 j - z.1 k
      have ha_ne : a_v ≠ 0 := sub_ne_zero.mpr hxik
      have hb_ne : b_v ≠ 0 := sub_ne_zero.mpr hxjk
      have hab_ne : a_v ≠ b_v := fun heq ↦ hxij (by
        ext m
        have hm := congrArg (fun v : Space d ↦ v m) heq
        simp only [PiLp.sub_apply, a_v, b_v] at hm
        linarith)
      have hnorm : ‖a_v‖ = ‖b_v‖ := by simpa [dist_eq_norm, a_v, b_v] using hdist1
      have hg₁_i : g₁ i = a_v := by simp [g₁, a_v]
      have hg₁_j : g₁ j = -b_v := by simp [g₁, hij.symm, b_v]
      rw [hg₁_i] at hci
      rw [hg₁_j] at hcj
      rcases hk'_in with hki | hkj | hkk_abs
      · have hj_in2 : j ∈ S₂ := hS_eq.symm ▸
          Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self j {k}))
        have hk_in2 : k ∈ S₂ := hS_eq.symm ▸
          Finset.mem_insert.mpr
            (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self k))))
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hj_in2 hk_in2
        have hg₂_i : g₂ i = z.1 j' - z.1 i' := by
          rw [← hki]; simp [g₂, hik'.symm, hjk'.symm]
        rw [hg₂_i] at hci
        rcases hj_in2 with hji' | hjj' | hjk_abs
        · have hkj' : k = j' := by
            rcases hk_in2 with h1 | h2 | h3
            · exact absurd (h1.trans hji'.symm) hjk.symm
            · exact h2
            · exact absurd (h3.trans hki) hik.symm
          have hg₂_j : g₂ j = b_v - a_v := by
            rw [hji']
            simp only [g₂, ↓reduceIte, ← hji', hki]
            ext m; simp [a_v, b_v]
          rw [← hkj', ← hji'] at hci
          have hci' : -b_v = c • a_v := by
            refine ( ?_ : -b_v = z.1 k - z.1 j).trans hci
            ext m; simp [b_v]
          have hcj' : b_v - a_v = -(c • b_v) := by
            rw [← hg₂_j, hcj, smul_neg]
          exact hnot_eq_col ha_ne hab_ne hnorm c ⟨hci', hcj'⟩
        · have hki' : k = i' := by
            rcases hk_in2 with h1 | h2 | h3
            · exact h1
            · exact absurd (h2.trans hjj'.symm) hjk.symm
            · exact absurd (h3.trans hki) hik.symm
          have hg₂_j : g₂ j = -(b_v - a_v) := by
            dsimp only [g₂]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (hjj'.symm.trans h) hij'.symm,
              ite_eq_left_iff.mpr fun h ↦ absurd hjj' h, ← hjj', hki]
            ext m; simp [a_v, b_v]
          rw [← hjj', ← hki'] at hci
          have hci' : -b_v = (-c) • a_v := by
            ext m
            have hm := congrArg (fun v : Space d ↦ v m) hci
            simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b_v] at hm ⊢
            linarith
          have hcj' : b_v - a_v = -((-c) • b_v) := by
            rw [hg₂_j] at hcj
            ext m
            have hm := congrArg (fun v : Space d ↦ v m) hcj
            simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
            linarith
          exact hnot_eq_col ha_ne hab_ne hnorm (-c) ⟨hci', hcj'⟩
        · exact absurd (hjk_abs.trans hki) hij.symm
      · have hi_in2 : i ∈ S₂ := hS_eq.symm ▸ Finset.mem_insert_self i {j, k}
        have hk_in2 : k ∈ S₂ := hS_eq.symm ▸
          Finset.mem_insert.mpr
            (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self k))))
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hi_in2 hk_in2
        have hg₂_j : g₂ j = z.1 j' - z.1 i' := by
          rw [← hkj]; simp [g₂, hik'.symm, hjk'.symm]
        rw [hg₂_j] at hcj
        have hba_ne : -b_v ≠ -a_v := neg_inj.ne.mpr hab_ne.symm
        have hba_norm : ‖-b_v‖ = ‖-a_v‖ := by simp [hnorm]
        rcases hi_in2 with hii' | hij_eq | hik_abs
        · have hkj' : k = j' := by
            rcases hk_in2 with h1 | h2 | h3
            · exact absurd (h1.trans hii'.symm) hik.symm
            · exact h2
            · exact absurd (h3.trans hkj) hjk.symm
          have hg₂_i : g₂ i = a_v - b_v := by
            rw [hii']
            simp only [g₂, ↓reduceIte, ← hii', hkj]
            ext m; simp [a_v, b_v]
          rw [hg₂_i] at hci
          rw [← hkj', ← hii'] at hcj
          have h1 : -(-a_v) = (-c) • (-b_v) := by
            ext m
            have hm := congrArg (fun v : Space d ↦ v m) hcj
            simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a_v] at hm ⊢
            linarith
          have h2 : (-a_v) - (-b_v) = -((-c) • (-a_v)) := by
            ext m
            have hm := congrArg (fun v : Space d ↦ v m) hci
            simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
            linarith
          exact hnot_eq_col (neg_ne_zero.mpr hb_ne) hba_ne hba_norm (-c) ⟨h1, h2⟩
        · have hki' : k = i' := by
            rcases hk_in2 with h1 | h2 | h3
            · exact h1
            · exact absurd (h2.trans hij_eq.symm) hik.symm
            · exact absurd (h3.trans hkj) hjk.symm
          have hg₂_i : g₂ i = -(a_v - b_v) := by
            dsimp only [g₂]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (hij_eq.symm.trans h) hij'.symm,
              ite_eq_left_iff.mpr fun h ↦ absurd hij_eq h, ← hij_eq, hkj]
            ext m; simp [a_v, b_v]
          rw [hg₂_i] at hci
          rw [← hij_eq, ← hki'] at hcj
          have h1 : -(-a_v) = c • (-b_v) := by
            ext m
            have hm := congrArg (fun v : Space d ↦ v m) hcj
            simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a_v] at hm ⊢
            linarith
          have h2 : (-a_v) - (-b_v) = -(c • (-a_v)) := by
            ext m
            have hm := congrArg (fun v : Space d ↦ v m) hci
            simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
            linarith
          exact hnot_eq_col (neg_ne_zero.mpr hb_ne) hba_ne hba_norm c ⟨h1, h2⟩
        · exact absurd (hik_abs.trans hkj) hij
      · exact absurd hkk_abs.symm hkk'
    let δ₁ : AgentState N d := (Pi.single i u_vec.1 + Pi.single j u_vec.2, 0)
    let δ₂ : AgentState N d := (Pi.single i w_vec.1 + Pi.single j w_vec.2, 0)
    let uu : ℝ := inner ℝ u_vec.1 u_vec.1 + inner ℝ u_vec.2 u_vec.2
    let uw : ℝ := inner ℝ u_vec.1 w_vec.1 + inner ℝ u_vec.2 w_vec.2
    let ww : ℝ := inner ℝ w_vec.1 w_vec.1 + inner ℝ w_vec.2 w_vec.2
    have huu_pos : 0 < uu := by
      have h1 : 0 < ‖u_vec.1‖ ^ 2 := by
        simpa [u_vec, g₁] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxik))
      have h2 : 0 ≤ ‖u_vec.2‖ ^ 2 := sq_nonneg _
      dsimp only [uu]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith
    have hgram_pos : 0 < uu * ww - uw ^ 2 := by
      let r_vec : Space d × Space d := w_vec - (uw / uu) • u_vec
      have hr_ne0 : r_vec ≠ 0 := fun hr0 ↦ hnot_col ⟨uw / uu, sub_eq_zero.mp hr0⟩
      have hr_sq : 0 < ‖r_vec.1‖ ^ 2 + ‖r_vec.2‖ ^ 2 := by
        rcases ne_or_eq r_vec.1 0 with h1 | h1
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1)) (sq_nonneg _)
        · have h2 : r_vec.2 ≠ 0 := fun h2 ↦ hr_ne0 (Prod.ext h1 h2)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h2))
      have hexp_r : ‖r_vec.1‖ ^ 2 + ‖r_vec.2‖ ^ 2 = (uu * ww - uw ^ 2) / uu := by
        simp only [← real_inner_self_eq_norm_sq, r_vec, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, conj_trivial]
        simp_rw [real_inner_comm u_vec.1 w_vec.1, real_inner_comm u_vec.2 w_vec.2]
        field_simp [huu_pos.ne']
        dsimp only [uu, uw, ww]
        ring
      exact (div_pos_iff_of_pos_right huu_pos).mp (hexp_r ▸ hr_sq)
    have hL1 : fderiv ℝ G z δ₁ = (2 * uu, 2 * uw) := by
      have hsplit : δ₁ = (Pi.single i u_vec.1, 0) + (Pi.single j u_vec.2, 0) := by
        ext <;> simp [δ₁]
      rw [hsplit, map_add, hfderiv, hfderiv,
        hgrad_single hij hik hjk i, hgrad_single hij hik hjk j,
        hgrad_single hij' hik' hjk' i, hgrad_single hij' hik' hjk' j]
      change (2 * inner ℝ u_vec.1 u_vec.1 + 2 * inner ℝ u_vec.2 u_vec.2,
        2 * inner ℝ w_vec.1 u_vec.1 + 2 * inner ℝ w_vec.2 u_vec.2) = (2 * uu, 2 * uw)
      rw [real_inner_comm u_vec.1 w_vec.1, real_inner_comm u_vec.2 w_vec.2]
      dsimp only [uu, uw]
      ext <;> ring
    have hL2 : fderiv ℝ G z δ₂ = (2 * uw, 2 * ww) := by
      have hsplit : δ₂ = (Pi.single i w_vec.1, 0) + (Pi.single j w_vec.2, 0) := by
        ext <;> simp [δ₂]
      rw [hsplit, map_add, hfderiv, hfderiv,
        hgrad_single hij hik hjk i, hgrad_single hij hik hjk j,
        hgrad_single hij' hik' hjk' i, hgrad_single hij' hik' hjk' j]
      change (2 * inner ℝ u_vec.1 w_vec.1 + 2 * inner ℝ u_vec.2 w_vec.2,
        2 * inner ℝ w_vec.1 w_vec.1 + 2 * inner ℝ w_vec.2 w_vec.2) = (2 * uw, 2 * ww)
      dsimp only [uw, ww]
      ext <;> ring
    exact surjective_pair_of_det_ne_zero (fderiv ℝ G z).toLinearMap hL1 hL2
      (by nlinarith [hgram_pos])
  · have hcard1 : S₁.card = 3 := by simp [S₁, hij, hik, hjk]
    have hcard2 : S₂.card = 3 := by simp [S₂, hij', hik', hjk']
    have hnot_sub1 : ¬ S₁ ⊆ S₂ := fun hsub ↦
      hS_eq (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hnot_sub2 : ¬ S₂ ⊆ S₁ := fun hsub ↦
      hS_eq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨m₁, hm₁_1, hm₁_2⟩ := Finset.not_subset.mp hnot_sub1
    obtain ⟨m₂, hm₂_2, hm₂_1⟩ := Finset.not_subset.mp hnot_sub2
    let g₁ : Space d :=
      if m₁ = i then z.1 i - z.1 k
      else if m₁ = j then -(z.1 j - z.1 k)
      else if m₁ = k then z.1 j - z.1 i else 0
    let g₂ : Space d :=
      if m₂ = i' then z.1 i' - z.1 k'
      else if m₂ = j' then -(z.1 j' - z.1 k')
      else if m₂ = k' then z.1 j' - z.1 i' else 0
    have hg₁_ne : g₁ ≠ 0 := by
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hm₁_1
      rcases hm₁_1 with rfl | rfl | rfl
      · simp [g₁, sub_ne_zero.mpr hxik]
      · simp [g₁, hij.symm, sub_ne_zero.mpr hxjk.symm]
      · simp [g₁, hik.symm, hjk.symm, sub_ne_zero.mpr hxij.symm]
    have hg₂_ne : g₂ ≠ 0 := by
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hm₂_2
      rcases hm₂_2 with rfl | rfl | rfl
      · simp [g₂, sub_ne_zero.mpr hxik']
      · simp [g₂, hij'.symm, sub_ne_zero.mpr hxjk'.symm]
      · simp [g₂, hik'.symm, hjk'.symm, sub_ne_zero.mpr hxij'.symm]
    have hm₁_not2 : m₁ ≠ i' ∧ m₁ ≠ j' ∧ m₁ ≠ k' := by
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hm₁_2; exact hm₁_2
    have hm₂_not1 : m₂ ≠ i ∧ m₂ ≠ j ∧ m₂ ≠ k := by
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hm₂_1; exact hm₂_1
    have hv1 : fderiv ℝ G z (Pi.single m₁ g₁, 0) = (2 * ‖g₁‖ ^ 2, 0) := by
      rw [hfderiv, hgrad_single hij hik hjk m₁ g₁, hgrad_single hij' hik' hjk' m₁ g₁]
      change (2 * inner ℝ g₁ g₁,
        2 * inner ℝ (if m₁ = i' then z.1 i' - z.1 k'
          else if m₁ = j' then -(z.1 j' - z.1 k')
          else if m₁ = k' then z.1 j' - z.1 i' else 0) g₁) = _
      simp only [hm₁_not2.1, hm₁_not2.2.1, hm₁_not2.2.2, ↓reduceIte, inner_zero_left, mul_zero,
        real_inner_self_eq_norm_sq]
    have hv2 : fderiv ℝ G z (Pi.single m₂ g₂, 0) = (0, 2 * ‖g₂‖ ^ 2) := by
      rw [hfderiv, hgrad_single hij hik hjk m₂ g₂, hgrad_single hij' hik' hjk' m₂ g₂]
      change (2 * inner ℝ (if m₂ = i then z.1 i - z.1 k
          else if m₂ = j then -(z.1 j - z.1 k)
          else if m₂ = k then z.1 j - z.1 i else 0) g₂,
        2 * inner ℝ g₂ g₂) = _
      simp only [hm₂_not1.1, hm₂_not1.2.1, hm₂_not1.2.2, ↓reduceIte, inner_zero_left, mul_zero,
        real_inner_self_eq_norm_sq]
    exact surjective_pair_of_triangular (fderiv ℝ G z).toLinearMap
      ⟨(Pi.single m₁ g₁, 0), 2 * ‖g₁‖ ^ 2, 0,
        (mul_pos zero_lt_two (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg₁_ne))).ne', hv1⟩
      ⟨(Pi.single m₂ g₂, 0), 2 * ‖g₂‖ ^ 2,
        (mul_pos zero_lt_two (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg₂_ne))).ne', hv2⟩

private lemma iSup_lt_of_finite {α : Type*} [Finite α] {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hc0 : 0 < c) (hall : ∀ x, f x < c) : (⨆ x, f x) < c := by
  cases nonempty_fintype α
  rcases isEmpty_or_nonempty α with _ | _
  · simpa
  · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    have heq : (⨆ x, f x) = Finset.univ.sup' Finset.univ_nonempty f :=
      le_antisymm (iSup_le fun x ↦ Finset.le_sup' f (Finset.mem_univ x))
        ((Finset.sup'_le_iff _ _).mpr fun x _ ↦ le_iSup f x)
    rw [heq, hx₀]
    exact hall x₀

/-- **Pullback nullity of `isDoubleIsoRankState` under any locally Lipschitz space-time map**: for
every locally Lipschitz map $\Psi : \mathbb{R} \times E \to E$ on a subset $\mathcal{D}$, the
image of $\{p \in \mathcal{D} \mid p.2 \in Z_{\mathrm{double}}\}$ has Lebesgue measure zero. -/
theorem volume_locallyLipschitz_pullback_doubleIsoRankState_eq_zero {N d : ℕ}
    [NeZero N] [NeZero d]
    {𝒟 : Set (ℝ × ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))))}
    {Ψ : ℝ × ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (hlip : ∀ p ∈ 𝒟, ∃ C : ℝ≥0, ∃ W ∈ 𝓝[𝒟] p, LipschitzOnWith C Ψ W) :
    volume (Ψ '' {p ∈ 𝒟 | isDoubleIsoRankState p.2}) = 0 := by
  classical
  have hN : 1 ≤ N := NeZero.one_le
  have hd : 1 ≤ d := NeZero.one_le
  have h2Nd : 2 ≤ 2 * N * d := by nlinarith
  have hdim_sub {V : Submodule ℝ (AgentState N d)}
      (hV : Module.finrank ℝ V + 2 ≤ 2 * N * d) :
      dimH ((univ : Set ℝ) ×ˢ (V : Set (AgentState N d))) <
        (Module.finrank ℝ (AgentState N d) : ℝ≥0∞) := by
    let incl : ℝ × V →L[ℝ] ℝ × AgentState N d :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap V.subtypeL
    have himg : (univ : Set ℝ) ×ˢ (V : Set (AgentState N d)) = incl '' univ := by
      ext ⟨t, z⟩; simp [incl]
    rw [himg, finrank_agentState]
    calc dimH (incl '' univ) ≤ dimH (univ : Set (ℝ × V)) := incl.lipschitzWith.dimH_image_le univ
      _ = (Module.finrank ℝ (ℝ × V) : ℝ≥0∞) := Real.dimH_univ_eq_finrank (ℝ × V)
      _ < ((2 * N * d : ℕ) : ℝ≥0∞) := by
          rw [Module.finrank_prod, Module.finrank_self ℝ]
          exact_mod_cast (by omega : 1 + Module.finrank ℝ V < 2 * N * d)
  have hdim_zero {U : Set (AgentState N d)} (hU : IsOpen U) {G : AgentState N d → ℝ × ℝ}
      (hG : ContDiffOn ℝ 1 G U)
      (hreg : ∀ z ∈ U, G z = 0 → Function.Surjective (fderiv ℝ G z)) :
      dimH ((univ : Set ℝ) ×ˢ {z ∈ U | G z = 0}) <
        (Module.finrank ℝ (AgentState N d) : ℝ≥0∞) := by
    obtain ⟨ι, hι, K_ch, φ, s, hdim, hdiff, hZ⟩ :=
      addHaar_codimTwo_zeroSet_countable_charts hU hG hreg
    have himg : (univ : Set ℝ) ×ˢ {z ∈ U | G z = 0} =
        ⋃ i : ι, (fun p : ℝ × K_ch i ↦ (p.1, φ i p.2)) '' ((univ : Set ℝ) ×ˢ s i) := by
      rw [hZ]
      ext ⟨t, z⟩
      simp only [mem_prod, mem_univ, true_and, mem_iUnion, mem_image]
      constructor
      · rintro ⟨i, w, hw, rfl⟩; exact ⟨i, (t, w), hw, rfl⟩
      · rintro ⟨i, ⟨_, w⟩, hw, hpair⟩
        obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
        exact ⟨i, w, hw, rfl⟩
    rw [himg, dimH_iUnion, finrank_agentState]
    calc (⨆ i : ι, dimH ((fun p : ℝ × K_ch i ↦ (p.1, φ i p.2)) '' ((univ : Set ℝ) ×ˢ s i)))
        ≤ ((2 * N * d - 1 : ℕ) : ℝ≥0∞) := by
          refine iSup_le fun i ↦ ?_
          have hp_diff : DifferentiableOn ℝ (fun p : ℝ × K_ch i ↦ (p.1, φ i p.2))
              ((univ : Set ℝ) ×ˢ s i) :=
            differentiable_fst.differentiableOn.prodMk
              ((hdiff i).comp differentiable_snd.differentiableOn fun _ hp ↦ hp.2)
          calc dimH ((fun p : ℝ × K_ch i ↦ (p.1, φ i p.2)) '' ((univ : Set ℝ) ×ˢ s i))
              ≤ dimH ((univ : Set ℝ) ×ˢ s i) := hp_diff.dimH_image_le
            _ ≤ dimH (univ : Set (ℝ × K_ch i)) := dimH_mono (subset_univ _)
            _ = (Module.finrank ℝ (ℝ × K_ch i) : ℝ≥0∞) := Real.dimH_univ_eq_finrank (ℝ × K_ch i)
            _ ≤ ((2 * N * d - 1 : ℕ) : ℝ≥0∞) := by
                rw [Module.finrank_prod, Module.finrank_self ℝ]
                have hi := hdim i
                rw [finrank_agentState] at hi
                exact_mod_cast (by omega : 1 + Module.finrank ℝ (K_ch i) ≤ 2 * N * d - 1)
      _ < ((2 * N * d : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega : 2 * N * d - 1 < 2 * N * d)
  let midSubspace (a b i j k : Fin N) : Submodule ℝ (AgentState N d) :=
    LinearMap.ker
      ({ toFun := fun z ↦ (z.1 a - z.1 b, z.1 i + z.1 j - (2 : ℝ) • z.1 k)
         map_add' := fun x y ↦ by
           ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply,
             PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
         map_smul' := fun r x ↦ by
           ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply,
             PiLp.sub_apply, PiLp.add_apply, RingHom.id_apply, smul_eq_mul] <;> ring } :
        AgentState N d →ₗ[ℝ] Space d × Space d)
  have hmid_codim {a b i j k : Fin N} (hab : a ≠ b) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      Module.finrank ℝ (midSubspace a b i j k) + 2 ≤ 2 * N * d := by
    let L : AgentState N d →ₗ[ℝ] Space d × Space d :=
      { toFun := fun z ↦ (z.1 a - z.1 b, z.1 i + z.1 j - (2 : ℝ) • z.1 k)
        map_add' := fun x y ↦ by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
        map_smul' := fun r x ↦ by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply,
            PiLp.sub_apply, PiLp.add_apply, RingHom.id_apply, smul_eq_mul] <;> ring }
    have hex_c : ∃ c ∈ ({i, j, k} : Finset (Fin N)), c ∉ ({a, b} : Finset (Fin N)) := by
      by_contra hsub
      push Not at hsub
      have hc3 : ({i, j, k} : Finset (Fin N)).card = 3 := by simp [hij, hik, hjk]
      have hc2 : ({a, b} : Finset (Fin N)).card = 2 := by simp [hab]
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨c, hc_ijk, hc_ab⟩ := hex_c
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_ijk hc_ab
    have hsurj : Function.Surjective L := by
      rintro ⟨y₁, y₂⟩
      let x₀ : AgentPos N d := Pi.single a y₁
      let r₀ : Space d := x₀ i + x₀ j - (2 : ℝ) • x₀ k
      rcases hc_ijk with rfl | rfl | rfl
      · refine ⟨(x₀ + Pi.single c (y₂ - r₀), 0), Prod.ext ?_ ?_⟩
        · simp [L, x₀, Pi.single_eq_of_ne hab.symm,
            Pi.single_eq_of_ne (Ne.symm hc_ab.1), Pi.single_eq_of_ne (Ne.symm hc_ab.2)]
        · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm]
          dsimp only [r₀]
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_eq_mul]; ring
      · refine ⟨(x₀ + Pi.single c (y₂ - r₀), 0), Prod.ext ?_ ?_⟩
        · simp [L, x₀, Pi.single_eq_of_ne hab.symm,
            Pi.single_eq_of_ne (Ne.symm hc_ab.1), Pi.single_eq_of_ne (Ne.symm hc_ab.2)]
        · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hjk.symm]
          dsimp only [r₀]
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_eq_mul]; ring
      · refine ⟨(x₀ + Pi.single c ((-1 / 2 : ℝ) • (y₂ - r₀)), 0), Prod.ext ?_ ?_⟩
        · simp [L, x₀, Pi.single_eq_of_ne hab.symm,
            Pi.single_eq_of_ne (Ne.symm hc_ab.1), Pi.single_eq_of_ne (Ne.symm hc_ab.2)]
        · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk]
          ext m
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_eq_mul, r₀]
          ring
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hker : LinearMap.ker L = midSubspace a b i j k := rfl
    rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_agentState] at hrk
    change (d + d) + Module.finrank ℝ (midSubspace a b i j k) = 2 * N * d at hrk
    omega
  have hdim_tot : dimH ((univ : Set ℝ) ×ˢ {z : AgentState N d | isDoubleIsoRankState z}) <
      (Module.finrank ℝ (AgentState N d) : ℝ≥0∞) := by
    let U₆ (i j k i' j' k' : Fin N) : Set (AgentState N d) :=
      {z | z.1 i ≠ z.1 j ∧ z.1 i ≠ z.1 k ∧ z.1 j ≠ z.1 k ∧
        z.1 i' ≠ z.1 j' ∧ z.1 i' ≠ z.1 k' ∧ z.1 j' ≠ z.1 k'}
    have hU₆_open (i j k i' j' k' : Fin N) : IsOpen (U₆ i j k i' j' k') := by
      have hne_open (p q : Fin N) : IsOpen {z : AgentState N d | z.1 p ≠ z.1 q} :=
        isOpen_ne_fun ((continuous_apply p).comp continuous_fst)
          ((continuous_apply q).comp continuous_fst)
      exact (hne_open i j).inter ((hne_open i k).inter ((hne_open j k).inter
        ((hne_open i' j').inter ((hne_open i' k').inter (hne_open j' k')))))
    have hcover : (univ : Set ℝ) ×ˢ {z : AgentState N d | isDoubleIsoRankState z} ⊆
        (if 2 ≤ d then
          ⋃ (a : Fin N) (b : Fin N),
            if a ≠ b then
              (univ : Set ℝ) ×ˢ (pairCollisionSubspace (N := N) (d := d) a b : Set (AgentState N d))
            else ∅
        else ∅) ∪
        (⋃ (a : Fin N) (b : Fin N) (c : Fin N) (m : Fin N),
          if a ≠ b ∧ c ≠ m ∧ ¬ ((a = c ∧ b = m) ∨ (a = m ∧ b = c)) then
            (univ : Set ℝ) ×ˢ
              (doubleCollisionSubspace (N := N) (d := d) a b c m : Set (AgentState N d))
          else ∅) ∪
        (if d = 1 then
          ⋃ (a : Fin N) (b : Fin N) (i : Fin N) (j : Fin N) (k : Fin N),
            if a ≠ b ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k then
              (univ : Set ℝ) ×ˢ (midSubspace a b i j k : Set (AgentState N d))
            else ∅
        else ∅) ∪
        (⋃ (i : Fin N) (j : Fin N) (k : Fin N) (i' : Fin N) (j' : Fin N) (k' : Fin N),
          if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i' ≠ j' ∧ i' ≠ k' ∧ j' ≠ k' ∧
              ¬ (k = k' ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) then
            (univ : Set ℝ) ×ˢ {z ∈ U₆ i j k i' j' k' |
              (sqDistDiff i j k z, sqDistDiff i' j' k' z) = 0}
          else ∅) := by
      rintro ⟨t, z⟩ ⟨_, hdouble⟩
      rcases hdouble with ⟨h2d, a, b, hab, heq⟩ |
          ⟨a, b, c, m, hab, hcm, hne_p, heq1, heq2⟩ |
          ⟨a, b, i, j, k, hab, hij, hik, hjk, heq_ab, hxij, _, _, hd_ijk⟩ |
          ⟨i, j, k, i', j', k', hij, hik, hjk, hij', hik', hjk', hne_t,
            hxij, hxik, hxjk, hxij', hxik', hxjk', hd1, hd2⟩
      · left; left; left
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2d h]
        refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, ?_⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]
        exact ⟨trivial, (mem_pairCollisionSubspace_iff a b z).mpr heq⟩
      · left; left; right
        refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨m, ?_⟩⟩⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hcm, hne_p⟩ h]
        exact ⟨trivial, (mem_doubleCollisionSubspace_iff a b c m z).mpr ⟨heq1, heq2⟩⟩
      · rcases eq_or_lt_of_le hd with hd1_eq | hd_gt1
        · left; right
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hd1_eq.symm h]
          refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr
            ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, ?_⟩⟩⟩⟩⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hij, hik, hjk⟩ h]
          refine ⟨trivial, ?_⟩
          have hd_eq : d = 1 := hd1_eq.symm
          subst hd_eq
          have hsq : ((z.1 i) 0 - (z.1 k) 0) ^ 2 = ((z.1 j) 0 - (z.1 k) 0) ^ 2 := by
            have h0 := (sqDistDiff_eq_zero_iff i j k z).mpr hd_ijk
            rw [sqDistDiff_eq_norm_sq, sub_eq_zero] at h0
            have hn (v : Space 1) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sq_sqrt (sq_nonneg _),
                Real.norm_eq_abs, sq_abs]
            simpa [hn] using h0
          have hne0 : (z.1 i) 0 ≠ (z.1 j) 0 := fun heq0 ↦ hxij (by
            ext r; rw [Subsingleton.elim r 0]; exact heq0)
          have hmid0 : (z.1 i) 0 + (z.1 j) 0 - 2 * (z.1 k) 0 = 0 := by
            have hfac : (((z.1 i) 0 - (z.1 j) 0) *
                ((z.1 i) 0 + (z.1 j) 0 - 2 * (z.1 k) 0)) = 0 := by linear_combination hsq
            exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne0)
          change (z.1 a - z.1 b, z.1 i + z.1 j - (2 : ℝ) • z.1 k) = 0
          refine Prod.ext (sub_eq_zero.mpr heq_ab) ?_
          ext r; rw [Subsingleton.elim r 0]
          simpa using hmid0
        · left; left; left
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hd_gt1) h]
          refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, ?_⟩⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]
          exact ⟨trivial, (mem_pairCollisionSubspace_iff a b z).mpr heq_ab⟩
      · right
        refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, mem_iUnion.mpr
          ⟨i', mem_iUnion.mpr ⟨j', mem_iUnion.mpr ⟨k', ?_⟩⟩⟩⟩⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦
          absurd ⟨hij, hik, hjk, hij', hik', hjk', hne_t⟩ h]
        exact ⟨trivial, ⟨hxij, hxik, hxjk, hxij', hxik', hxjk'⟩,
          Prod.ext ((sqDistDiff_eq_zero_iff i j k z).mpr hd1)
            ((sqDistDiff_eq_zero_iff i' j' k' z).mpr hd2)⟩
    refine (dimH_mono hcover).trans_lt ?_
    have hpos_dim : (0 : ℝ≥0∞) < (Module.finrank ℝ (AgentState N d) : ℝ≥0∞) := by
      rw [finrank_agentState]; exact_mod_cast (by positivity : 0 < 2 * N * d)
    simp only [dimH_union]
    refine max_lt (max_lt (max_lt ?_ ?_) ?_) ?_
    · split_ifs with h2d
      · simp only [dimH_iUnion]
        refine iSup_lt_of_finite hpos_dim fun a ↦ iSup_lt_of_finite hpos_dim fun b ↦ ?_
        split_ifs with hab
        · have hfr := finrank_pairCollisionSubspace (N := N) (d := d) hab
          exact hdim_sub (by linarith [hfr, h2d])
        · simpa using hpos_dim
      · simpa using hpos_dim
    · simp only [dimH_iUnion]
      refine iSup_lt_of_finite hpos_dim fun a ↦ iSup_lt_of_finite hpos_dim fun b ↦
        iSup_lt_of_finite hpos_dim fun c ↦ iSup_lt_of_finite hpos_dim fun m ↦ ?_
      split_ifs with hp
      · have hfr := finrank_doubleCollisionSubspace (N := N) (d := d) hp.1 hp.2.1 hp.2.2
        exact hdim_sub (by linarith [hfr, hd])
      · simpa using hpos_dim
    · split_ifs with hd1_eq
      · simp only [dimH_iUnion]
        refine iSup_lt_of_finite hpos_dim fun a ↦ iSup_lt_of_finite hpos_dim fun b ↦
          iSup_lt_of_finite hpos_dim fun i ↦ iSup_lt_of_finite hpos_dim fun j ↦
          iSup_lt_of_finite hpos_dim fun k ↦ ?_
        split_ifs with hp
        · exact hdim_sub (hmid_codim hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
        · simpa using hpos_dim
      · simpa using hpos_dim
    · simp only [dimH_iUnion]
      refine iSup_lt_of_finite hpos_dim fun i ↦ iSup_lt_of_finite hpos_dim fun j ↦
        iSup_lt_of_finite hpos_dim fun k ↦ iSup_lt_of_finite hpos_dim fun i' ↦
        iSup_lt_of_finite hpos_dim fun j' ↦ iSup_lt_of_finite hpos_dim fun k' ↦ ?_
      split_ifs with hp
      · obtain ⟨hij, hik, hjk, hij', hik', hjk', hne_t⟩ := hp
        have hcd : ContDiffOn ℝ 1
            (fun w : AgentState N d ↦ (sqDistDiff i j k w, sqDistDiff i' j' k' w))
            (U₆ i j k i' j' k') :=
          (((contDiff_sqDistDiff i j k).prodMk
            (contDiff_sqDistDiff i' j' k')).of_le le_top).contDiffOn
        exact hdim_zero (hU₆_open i j k i' j' k') hcd fun z hz hGz ↦
          surjective_fderiv_two_sqDistDiff hij hik hjk hij' hik' hjk' hne_t
            hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2
            (congrArg Prod.fst hGz) (congrArg Prod.snd hGz)
      · simpa using hpos_dim
  let S_𝒟 : Set (ℝ × AgentState N d) := {p | p ∈ 𝒟 ∧ isDoubleIsoRankState p.2}
  have himg_le : dimH (Ψ '' S_𝒟) ≤ dimH S_𝒟 :=
    dimH_image_le_of_locally_lipschitzOn fun p (hp : p ∈ S_𝒟) ↦ by
      obtain ⟨C, W, hW, hlipW⟩ := hlip p hp.1
      exact ⟨C, W, nhdsWithin_mono p (fun q (hq : q ∈ S_𝒟) ↦ hq.1) hW, hlipW⟩
  have hsub_tot : S_𝒟 ⊆ (univ : Set ℝ) ×ˢ {z : AgentState N d | isDoubleIsoRankState z} :=
    fun _ hp ↦ ⟨trivial, hp.2⟩
  have hlt : dimH (Ψ '' S_𝒟) < (Module.finrank ℝ (AgentState N d) : ℝ≥0∞) :=
    (himg_le.trans (dimH_mono hsub_tot)).trans_lt hdim_tot
  exact Measure.addHaar_eq_zero_of_dimH_lt_finrank volume hlt

end DoubleIsoRankNullity

section SingleHypersurfaceTransversality

/-- Two weight matrices that agree on all off-diagonal pairs $(i, j)$ ($j \ne i$) define the exact
same continuous linear phase-space generator `agentLinearFieldCLM`. -/
theorem agentLinearFieldCLM_congr_offDiag {N d : ℕ} {w₁ w₂ : Fin N → Fin N → ℝ}
    (h : ∀ i j : Fin N, j ≠ i → w₁ i j = w₂ i j) :
    agentLinearFieldCLM (d := d) w₁ = agentLinearFieldCLM (d := d) w₂ := by
  refine ContinuousLinearMap.ext fun z ↦ Prod.ext rfl (funext fun m ↦ ?_)
  simp only [agentLinearFieldCLM_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjm : j = m
  · subst hjm; simp
  · rw [h m j hjm]

private lemma resolvedWeightMatrix_offDiag_eq_of_same_strict_order {N d : ℕ} [NeZero N]
    (K : ℝ → ℝ) {z₁ z₂ : AgentState N d}
    (hreg₁ : isRegularAgentState z₁.1 z₁.2) (hreg₂ : isRegularAgentState z₂.1 z₂.2)
    (hord : ∀ m j i : Fin N, m ≠ j → m ≠ i → j ≠ i →
      (dist (z₁.1 m) (z₁.1 i) < dist (z₁.1 j) (z₁.1 i) ↔
        dist (z₂.1 m) (z₂.1 i) < dist (z₂.1 j) (z₂.1 i))) :
    ∀ i j : Fin N, j ≠ i →
      resolvedWeightMatrix K z₁.1 z₁.2 1 i j = resolvedWeightMatrix K z₂.1 z₂.2 1 i j := by
  intro i j hji
  rw [resolvedWeightMatrix_def, resolvedWeightMatrix_def]
  dsimp only
  rw [resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg₁,
    resolvedRankMass_eq_rankMass_of_isRegularAgentState hreg₂,
    rankMass_empiricalMeasureOfFintype, rankMass_empiricalMeasureOfFintype,
    dist_comm (z₁.1 i) (z₁.1 j), dist_comm (z₂.1 i) (z₂.1 j)]
  congr 4; ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hmi : m = i
  · subst hmi; simp [dist_nonneg]
  · by_cases hmj : m = j
    · subst hmj; simp
    · exact ⟨fun hle ↦
          ((hord m j i hmj hmi hji).mp (lt_of_le_of_ne hle (hreg₁ m j i hmj hmi hji))).le,
        fun hle ↦
          ((hord m j i hmj hmi hji).mpr (lt_of_le_of_ne hle (hreg₂ m j i hmj hmi hji))).le⟩

private lemma dist_agentPos_apply_le {N d : ℕ} (z w : AgentState N d) (m : Fin N) :
    dist (z.1 m) (w.1 m) ≤ dist z w :=
  calc dist (z.1 m) (w.1 m) = ‖(z.1 - w.1) m‖ := dist_eq_norm _ _
    _ ≤ ‖z.1 - w.1‖ := norm_le_pi_norm (z.1 - w.1) m
    _ ≤ ‖z - w‖ := le_max_left _ _
    _ = dist z w := (dist_eq_norm _ _).symm

private lemma exists_ball_preserving_strict_order {N d : ℕ} (z_c : AgentState N d)
    (P : Fin N → Fin N → Fin N → Prop)
    (hP : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → P i j k →
      dist (z_c.1 i) (z_c.1 k) ≠ dist (z_c.1 j) (z_c.1 k)) :
    ∃ r₁ > 0, ∀ z ∈ Metric.ball z_c r₁, ∀ i j k : Fin N,
      i ≠ j → i ≠ k → j ≠ k → P i j k →
      dist (z.1 i) (z.1 k) ≠ dist (z.1 j) (z.1 k) ∧
      (dist (z.1 i) (z.1 k) < dist (z.1 j) (z.1 k) ↔
        dist (z_c.1 i) (z_c.1 k) < dist (z_c.1 j) (z_c.1 k)) := by
  classical
  let T : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ P p.1 p.2.1 p.2.2
  let gap (p : Fin N × Fin N × Fin N) : ℝ :=
    |dist (z_c.1 p.1) (z_c.1 p.2.2) - dist (z_c.1 p.2.1) (z_c.1 p.2.2)|
  let g : ℝ := if hT : T.Nonempty then T.inf' hT gap else 1
  have hg_pos : 0 < g := by
    dsimp only [g]
    split_ifs with hT
    · rw [Finset.lt_inf'_iff]
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hp).2
      exact abs_pos.mpr (sub_ne_zero.mpr (hP p.1 p.2.1 p.2.2 h1 h2 h3 h4))
    · exact zero_lt_one
  refine ⟨g / 5, by positivity, fun z hz i j k hij hik hjk hp ↦ ?_⟩
  have hz_lt : dist z z_c < g / 5 := Metric.mem_ball.mp hz
  have hT_mem : (i, j, k) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk, hp⟩
  have hg_le : g ≤ |dist (z_c.1 i) (z_c.1 k) - dist (z_c.1 j) (z_c.1 k)| := by
    dsimp only [g]
    split_ifs with hT
    · exact Finset.inf'_le gap hT_mem
    · exact absurd ⟨(i, j, k), hT_mem⟩ hT
  have hd_ik : |dist (z.1 i) (z.1 k) - dist (z_c.1 i) (z_c.1 k)| ≤ 2 * dist z z_c := by
    have h1 := dist_agentPos_apply_le z z_c i
    have h2 := dist_agentPos_apply_le z z_c k
    have h3 := dist_triangle4 (z.1 i) (z_c.1 i) (z_c.1 k) (z.1 k)
    have h4 := dist_triangle4 (z_c.1 i) (z.1 i) (z.1 k) (z_c.1 k)
    rw [dist_comm (z_c.1 k) (z.1 k)] at h3
    rw [dist_comm (z_c.1 i) (z.1 i)] at h4
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd_jk : |dist (z.1 j) (z.1 k) - dist (z_c.1 j) (z_c.1 k)| ≤ 2 * dist z z_c := by
    have h1 := dist_agentPos_apply_le z z_c j
    have h2 := dist_agentPos_apply_le z z_c k
    have h3 := dist_triangle4 (z.1 j) (z_c.1 j) (z_c.1 k) (z.1 k)
    have h4 := dist_triangle4 (z_c.1 j) (z.1 j) (z.1 k) (z_c.1 k)
    rw [dist_comm (z_c.1 k) (z.1 k)] at h3
    rw [dist_comm (z_c.1 j) (z.1 j)] at h4
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_lt : |(dist (z.1 i) (z.1 k) - dist (z.1 j) (z.1 k)) -
      (dist (z_c.1 i) (z_c.1 k) - dist (z_c.1 j) (z_c.1 k))| < g := by
    obtain ⟨l1, u1⟩ := abs_le.mp hd_ik
    obtain ⟨l2, u2⟩ := abs_le.mp hd_jk
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hl_diff, hu_diff⟩ := abs_lt.mp hdiff_lt
  rcases lt_or_gt_of_ne (hP i j k hij hik hjk hp) with hlt_c | hgt_c
  · have hc_gap : dist (z_c.1 j) (z_c.1 k) - dist (z_c.1 i) (z_c.1 k) ≥ g := by
      rw [abs_of_neg (sub_neg.mpr hlt_c)] at hg_le; linarith
    have hz_lt' : dist (z.1 i) (z.1 k) < dist (z.1 j) (z.1 k) := by linarith
    exact ⟨hz_lt'.ne, ⟨fun _ ↦ hlt_c, fun _ ↦ hz_lt'⟩⟩
  · have hc_gap : dist (z_c.1 i) (z_c.1 k) - dist (z_c.1 j) (z_c.1 k) ≥ g := by
      rw [abs_of_pos (sub_pos.mpr hgt_c)] at hg_le; linarith
    have hz_gt' : dist (z.1 j) (z.1 k) < dist (z.1 i) (z.1 k) := by linarith
    exact ⟨hz_gt'.ne', ⟨fun h ↦ absurd h (not_lt_of_gt hz_gt'),
      fun h ↦ absurd h (not_lt_of_gt hgt_c)⟩⟩

private lemma exists_sign_points_in_ball_of_hasStrictFDerivAt {N d : ℕ}
    {h : AgentState N d → ℝ} {dh : AgentState N d →L[ℝ] ℝ} {z_c δ₀ : AgentState N d} {r_c : ℝ}
    (hr_pos : 0 < r_c) (hz0 : h z_c = 0) (hh : HasStrictFDerivAt h dh z_c)
    (hdh_pos : 0 < dh δ₀) :
    (∃ z_neg ∈ Metric.ball z_c r_c, h z_neg < 0) ∧
    (∃ z_pos ∈ Metric.ball z_c r_c, 0 < h z_pos) := by
  have hline : HasDerivAt (fun t : ℝ ↦ z_c + t • δ₀) δ₀ 0 := by
    simpa [zero_smul, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δ₀).const_add z_c
  have hfd : HasFDerivAt h dh (z_c + (0 : ℝ) • δ₀) := by simpa using hh.hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ ↦ h (z_c + t • δ₀)) (dh δ₀) 0 := by
    simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt 0 hfd hline
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg
  have hev := Metric.tendsto_nhds.mp hg (dh δ₀ / 2) (half_pos hdh_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let η : ℝ := min (ε / 2) (r_c / (2 * (‖δ₀‖ + 1)))
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (div_pos hr_pos (by positivity))
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hη_norm : η * ‖δ₀‖ < r_c := by
    calc η * ‖δ₀‖ ≤ (r_c / (2 * (‖δ₀‖ + 1))) * (‖δ₀‖ + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
      _ = r_c / 2 := by field_simp
      _ < r_c := half_lt_self hr_pos
  refine ⟨⟨z_c + (-η) • δ₀, ?_, ?_⟩, ⟨z_c + η • δ₀, ?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hη_pos]
    exact hη_norm
  · have h1 := hε (y := -η)
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]; exact hη_lt_ε)
      (neg_ne_zero.mpr hη_pos.ne')
    rw [Real.dist_eq, abs_lt] at h1
    simp only [zero_add, zero_smul, add_zero, hz0, sub_zero, smul_eq_mul] at h1
    have hslope_pos : 0 < (-η)⁻¹ * h (z_c + (-η) • δ₀) := by linarith [h1.1]
    have hneg_inv : (-η)⁻¹ < 0 := inv_lt_zero.mpr (neg_neg_of_pos hη_pos)
    by_contra hge
    push Not at hge
    have hle0 : (-η)⁻¹ * h (z_c + (-η) • δ₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg_inv.le hge
    linarith
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη_pos]
    exact hη_norm
  · have h1 := hε (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact hη_lt_ε)
      hη_pos.ne'
    rw [Real.dist_eq, abs_lt] at h1
    simp only [zero_add, zero_smul, add_zero, hz0, sub_zero, smul_eq_mul] at h1
    have hslope_pos : 0 < η⁻¹ * h (z_c + η • δ₀) := by linarith [h1.1]
    have hmul := mul_lt_mul_of_pos_left hslope_pos hη_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul

/-- **Single-hypersurface transverse decomposition on
$\mathcal{S}_r^* \setminus Z_{\mathrm{double}}$**:
at every configuration $z_c \in \mathcal{S}_r^* \setminus Z_{\mathrm{double}}$ (in any dimension
$d \ge 1$), there exist a smooth purely spatial function $h$, its derivative $dh = Dh(z_c)$, an
open ball $B(z_c, r_c)$, and regular weight matrices $w_-, w_+$ of trace $-d N \gamma_N$ such that
$\mathcal{R} \cap B(z_c, r_c) = \{z \in B(z_c, r_c) \mid h(z) \ne 0\}$,
$dh(A_w z_c) = dh(z_c.2, 0) \ne 0$, and the linear generator equals $A_{w_-}$ on $\{h < 0\}$ and
$A_{w_+}$ on $\{h > 0\}$. -/
theorem single_hypersurface_of_isoRankRegularExt_not_double {N d : ℕ} [NeZero N] [NeZero d]
    (K : ℝ → ℝ)
    {z_c : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))}
    (h_ext : isIsoRankRegularStateExt z_c.1 z_c.2)
    (h_not_double : ¬ isDoubleIsoRankState z_c) :
    ∃ (h : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
      (dh : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
      (r_c : ℝ) (w_neg w_pos : Fin N → Fin N → ℝ),
      0 < r_c ∧
      h z_c = 0 ∧
      Continuous h ∧
      HasStrictFDerivAt h dh z_c ∧
      (∀ w : Fin N → Fin N → ℝ,
        dh (agentLinearFieldCLM w z_c) ≠ 0 ∧
        dh (agentLinearFieldCLM w z_c) = dh (z_c.2, 0)) ∧
      LinearMap.trace ℝ
        ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
        (agentLinearFieldCLM (d := d) w_neg).toLinearMap =
        -(d : ℝ) * (N : ℝ) * gammaN K N ∧
      LinearMap.trace ℝ
        ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
        (agentLinearFieldCLM (d := d) w_pos).toLinearMap =
        -(d : ℝ) * (N : ℝ) * gammaN K N ∧
      (∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ h z ≠ 0) ∧
      (∀ z ∈ Metric.ball z_c r_c, h z < 0 →
        agentLinearFieldCLM (d := d) (resolvedWeightMatrix K z.1 z.2 1) =
          agentLinearFieldCLM (d := d) w_neg) ∧
      (∀ z ∈ Metric.ball z_c r_c, 0 < h z →
        agentLinearFieldCLM (d := d) (resolvedWeightMatrix K z.1 z.2 1) =
          agentLinearFieldCLM (d := d) w_pos) := by
  classical
  rw [isIsoRankRegularStateExt_iff] at h_ext
  obtain ⟨h_iso, h_trans_all⟩ := h_ext
  obtain ⟨i₀, j₀, k₀, hij₀, hik₀, hjk₀, hd₀⟩ := h_iso
  by_cases h_has_col : ∃ a b : Fin N, a ≠ b ∧ z_c.1 a = z_c.1 b
  · -- Branch 1: `d = 1` single two-agent spatial crossing `z_c.1 a₀ = z_c.1 b₀`
    obtain ⟨a₀, b₀, hab₀, heq_ab₀⟩ := h_has_col
    have hd1 : d = 1 := by
      have hnot2 : ¬ 2 ≤ d := fun h2 ↦ h_not_double (Or.inl ⟨h2, a₀, b₀, hab₀, heq_ab₀⟩)
      have hd_pos : 1 ≤ d := NeZero.one_le
      omega
    subst hd1
    have huniq_col : ∀ c m : Fin N, c ≠ m → z_c.1 c = z_c.1 m →
        (c = a₀ ∧ m = b₀) ∨ (c = b₀ ∧ m = a₀) := by
      intro c m hcm heq_cm
      by_contra hne_p
      exact h_not_double (Or.inr (Or.inl ⟨a₀, b₀, c, m, hab₀, hcm,
        fun h ↦ hne_p (h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
          fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩), heq_ab₀, heq_cm⟩))
    have hall_ties_ab : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        dist (z_c.1 i) (z_c.1 k) = dist (z_c.1 j) (z_c.1 k) →
        (i = a₀ ∧ j = b₀) ∨ (i = b₀ ∧ j = a₀) := by
      intro i j k hij hik hjk hd_ijk
      obtain ⟨hxik, hxjk, _⟩ := h_trans_all i j k hij hik hjk hd_ijk
      have hxij_eq : z_c.1 i = z_c.1 j := by
        by_contra hxij_ne
        exact h_not_double (Or.inr (Or.inr (Or.inl
          ⟨a₀, b₀, i, j, k, hab₀, hij, hik, hjk, heq_ab₀, hxij_ne, hxik, hxjk, hd_ijk⟩)))
      exact huniq_col i j hij hxij_eq
    have hab_k₀ : a₀ ≠ k₀ ∧ b₀ ≠ k₀ := by
      rcases hall_ties_ab i₀ j₀ k₀ hij₀ hik₀ hjk₀ hd₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hik₀, hjk₀⟩
      · exact ⟨hjk₀, hik₀⟩
    have hdist_fin1 (u v : Space 1) : dist u v = |u 0 - v 0| := by
      have heq (x : Space 1) : x = EuclideanSpace.single 0 (x 0) := by
        ext r; rw [Subsingleton.elim r 0]; simp
      conv_lhs => rw [heq u, heq v]
      rw [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
    let e₀ : Space 1 := EuclideanSpace.single 0 1
    let dh : AgentState N 1 →L[ℝ] ℝ :=
      (innerSL ℝ e₀).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space 1) a₀ -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Space 1) b₀)).comp
          (ContinuousLinearMap.fst ℝ (AgentPos N 1) (AgentPos N 1)))
    have hdh_apply (z : AgentState N 1) : dh z = (z.1 a₀) 0 - (z.1 b₀) 0 := by
      change inner ℝ e₀ (z.1 a₀ - z.1 b₀) = _
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [e₀]
    have hzc0 : dh z_c = 0 := by rw [hdh_apply, heq_ab₀, sub_self]
    have hvel_ne : (z_c.2 a₀) 0 - (z_c.2 b₀) 0 ≠ 0 := by
      intro hsub0
      have hv_eq : z_c.2 a₀ = z_c.2 b₀ := by
        ext r; rw [Subsingleton.elim r 0]; exact sub_eq_zero.mp hsub0
      obtain ⟨_, _, htr_ne⟩ := h_trans_all a₀ b₀ k₀ hab₀ hab_k₀.1 hab_k₀.2 (by rw [heq_ab₀])
      rw [heq_ab₀, hv_eq] at htr_ne
      exact htr_ne rfl
    obtain ⟨r₁, hr₁_pos, hr₁_ord⟩ := exists_ball_preserving_strict_order z_c
      (fun i j _ ↦ ¬ ((i = a₀ ∧ j = b₀) ∨ (i = b₀ ∧ j = a₀)))
      fun i j k hij hik hjk hnot_ab hd_eq ↦
        hnot_ab (hall_ties_ab i j k hij hik hjk hd_eq)
    let K_other : Finset (Fin N) := Finset.univ.filter fun k ↦ k ≠ a₀ ∧ k ≠ b₀
    have hK_ne : K_other.Nonempty :=
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_k₀.1.symm, hab_k₀.2.symm⟩⟩
    let sep_min : ℝ := K_other.inf' hK_ne fun k ↦ |(z_c.1 a₀) 0 - (z_c.1 k) 0|
    have hsep_pos : 0 < sep_min := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      obtain ⟨hka, _⟩ := (Finset.mem_filter.mp hk).2
      refine abs_pos.mpr (sub_ne_zero.mpr fun heq0 ↦ ?_)
      have heq_ak : z_c.1 a₀ = z_c.1 k := by ext r; rw [Subsingleton.elim r 0]; exact heq0
      rcases huniq_col a₀ k hka.symm heq_ak with ⟨_, rfl⟩ | ⟨hab_abs, _⟩
      · exact (Finset.mem_filter.mp hk).2.2 rfl
      · exact hab₀ hab_abs
    let r_c : ℝ := min r₁ (sep_min / 3)
    have hrc_pos : 0 < r_c := lt_min hr₁_pos (by positivity)
    have hcoord_le (z : AgentState N 1) (m : Fin N) :
        |(z.1 m) 0 - (z_c.1 m) 0| ≤ dist z z_c := by
      rw [← hdist_fin1]
      exact dist_agentPos_apply_le z z_c m
    have hab_diff_on_ball : ∀ z ∈ Metric.ball z_c r_c, ∀ k : Fin N, k ≠ a₀ → k ≠ b₀ →
        ((z_c.1 k) 0 < (z_c.1 a₀) 0 →
          dist (z.1 a₀) (z.1 k) - dist (z.1 b₀) (z.1 k) = dh z) ∧
        ((z_c.1 a₀) 0 < (z_c.1 k) 0 →
          dist (z.1 a₀) (z.1 k) - dist (z.1 b₀) (z.1 k) = -dh z) := by
      intro z hz k hka hkb
      have hz_lt : dist z z_c < sep_min / 3 :=
        (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
      have hsep_k : sep_min ≤ |(z_c.1 a₀) 0 - (z_c.1 k) 0| :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, hkb⟩)
      have ha_close := abs_le.mp (hcoord_le z a₀)
      have hb_close := abs_le.mp (hcoord_le z b₀)
      have hk_close := abs_le.mp (hcoord_le z k)
      have hbc0 : (z_c.1 b₀) 0 = (z_c.1 a₀) 0 := by rw [heq_ab₀]
      rw [hdist_fin1, hdist_fin1, hdh_apply]
      refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hsep_k
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hsep_k
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
    have hreg_iff : ∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ dh z ≠ 0 := by
      intro z hz
      have hz_r₁ : z ∈ Metric.ball z_c r₁ :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
      constructor
      · intro hreg hz0
        have hne_k₀ := hreg a₀ b₀ k₀ hab₀ hab_k₀.1 hab_k₀.2
        have hka_ne : (z_c.1 a₀) 0 ≠ (z_c.1 k₀) 0 := fun heq0 ↦
          (h_trans_all a₀ b₀ k₀ hab₀ hab_k₀.1 hab_k₀.2 (by rw [heq_ab₀])).1
            (by ext r; rw [Subsingleton.elim r 0]; exact heq0)
        obtain ⟨h1, h2⟩ := hab_diff_on_ball z hz k₀ hab_k₀.1.symm hab_k₀.2.symm
        rcases lt_or_gt_of_ne hka_ne with hlt | hgt
        · exact hne_k₀ (sub_eq_zero.mp ((h2 hlt).trans (by rw [hz0, neg_zero])))
        · exact hne_k₀ (sub_eq_zero.mp ((h1 hgt).trans hz0))
      · intro hdh_ne i j k hij hik hjk
        by_cases hab_ij : (i = a₀ ∧ j = b₀) ∨ (i = b₀ ∧ j = a₀)
        · rcases hab_ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨h1, h2⟩ := hab_diff_on_ball z hz k hik.symm hjk.symm
            have hka_ne : (z_c.1 i) 0 ≠ (z_c.1 k) 0 := fun heq0 ↦ by
              have heq_ik : z_c.1 i = z_c.1 k := by ext r; rw [Subsingleton.elim r 0]; exact heq0
              rcases huniq_col i k hik heq_ik with ⟨_, rfl⟩ | ⟨hab_abs, _⟩
              · exact hjk rfl
              · exact hij hab_abs
            rcases lt_or_gt_of_ne hka_ne with hlt | hgt
            · exact sub_ne_zero.mp ((h2 hlt).trans_ne (neg_ne_zero.mpr hdh_ne))
            · exact sub_ne_zero.mp ((h1 hgt).trans_ne hdh_ne)
          · intro hd_eq
            obtain ⟨h1, h2⟩ := hab_diff_on_ball z hz k hjk.symm hik.symm
            have hka_ne : (z_c.1 j) 0 ≠ (z_c.1 k) 0 := fun heq0 ↦ by
              have heq_jk : z_c.1 j = z_c.1 k := by ext r; rw [Subsingleton.elim r 0]; exact heq0
              rcases huniq_col j k hjk heq_jk with ⟨_, rfl⟩ | ⟨hab_abs, _⟩
              · exact hik rfl
              · exact hij.symm hab_abs
            rcases lt_or_gt_of_ne hka_ne with hlt | hgt
            · exact (neg_ne_zero.mpr hdh_ne) ((h2 hlt).symm.trans (sub_eq_zero.mpr hd_eq.symm))
            · exact hdh_ne ((h1 hgt).symm.trans (sub_eq_zero.mpr hd_eq.symm))
        · exact (hr₁_ord z hz_r₁ i j k hij hik hjk hab_ij).1
    let δ₀ : AgentState N 1 := (Pi.single a₀ e₀, 0)
    have hdh_δ₀ : 0 < dh δ₀ := by
      rw [hdh_apply]
      simp [δ₀, e₀, Pi.single_eq_of_ne hab₀.symm]
    obtain ⟨⟨z_neg, hz_neg_b, hz_neg_lt⟩, ⟨z_pos, hz_pos_b, hz_pos_gt⟩⟩ :=
      exists_sign_points_in_ball_of_hasStrictFDerivAt hrc_pos hzc0 dh.hasStrictFDerivAt hdh_δ₀
    have hreg_neg : isRegularAgentState z_neg.1 z_neg.2 :=
      (hreg_iff z_neg hz_neg_b).mpr hz_neg_lt.ne
    have hreg_pos : isRegularAgentState z_pos.1 z_pos.2 :=
      (hreg_iff z_pos hz_pos_b).mpr hz_pos_gt.ne'
    let w_neg := resolvedWeightMatrix K z_neg.1 z_neg.2 1
    let w_pos := resolvedWeightMatrix K z_pos.1 z_pos.2 1
    have hsame_side : ∀ z₁ ∈ Metric.ball z_c r_c, ∀ z₂ ∈ Metric.ball z_c r_c,
        0 < dh z₁ * dh z₂ →
        ∀ m j i : Fin N, m ≠ j → m ≠ i → j ≠ i →
          (dist (z₁.1 m) (z₁.1 i) < dist (z₁.1 j) (z₁.1 i) ↔
            dist (z₂.1 m) (z₂.1 i) < dist (z₂.1 j) (z₂.1 i)) := by
      intro z₁ hz₁ z₂ hz₂ hprod m j i hmj hmi hji
      have hz₁_r₁ : z₁ ∈ Metric.ball z_c r₁ :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hz₁).trans_le (min_le_left _ _))
      have hz₂_r₁ : z₂ ∈ Metric.ball z_c r₁ :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hz₂).trans_le (min_le_left _ _))
      by_cases hab_mj : (m = a₀ ∧ j = b₀) ∨ (m = b₀ ∧ j = a₀)
      · rcases hab_mj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨h1₁, h2₁⟩ := hab_diff_on_ball z₁ hz₁ i hmi.symm hji.symm
          obtain ⟨h1₂, h2₂⟩ := hab_diff_on_ball z₂ hz₂ i hmi.symm hji.symm
          have hka_ne : (z_c.1 m) 0 ≠ (z_c.1 i) 0 := fun heq0 ↦ by
            have heq_mi : z_c.1 m = z_c.1 i := by ext r; rw [Subsingleton.elim r 0]; exact heq0
            rcases huniq_col m i hmi heq_mi with ⟨_, rfl⟩ | ⟨hab_abs, _⟩
            · exact hji rfl
            · exact hmj hab_abs
          have hsub_lt (z : AgentState N 1) :
              dist (z.1 m) (z.1 i) < dist (z.1 j) (z.1 i) ↔
                dist (z.1 m) (z.1 i) - dist (z.1 j) (z.1 i) < 0 := sub_neg.symm
          rw [hsub_lt z₁, hsub_lt z₂]
          rcases lt_or_gt_of_ne hka_ne with hlt | hgt
          · rw [h2₁ hlt, h2₂ hlt]
            exact ⟨fun hn1 ↦ by nlinarith, fun hn2 ↦ by nlinarith⟩
          · rw [h1₁ hgt, h1₂ hgt]
            exact ⟨fun hn1 ↦ by nlinarith, fun hn2 ↦ by nlinarith⟩
        · obtain ⟨h1₁, h2₁⟩ := hab_diff_on_ball z₁ hz₁ i hji.symm hmi.symm
          obtain ⟨h1₂, h2₂⟩ := hab_diff_on_ball z₂ hz₂ i hji.symm hmi.symm
          have hka_ne : (z_c.1 j) 0 ≠ (z_c.1 i) 0 := fun heq0 ↦ by
            have heq_ji : z_c.1 j = z_c.1 i := by ext r; rw [Subsingleton.elim r 0]; exact heq0
            rcases huniq_col j i hji heq_ji with ⟨_, rfl⟩ | ⟨hab_abs, _⟩
            · exact hmi rfl
            · exact hmj.symm hab_abs
          have hsub_rev (z : AgentState N 1) :
              dist (z.1 m) (z.1 i) < dist (z.1 j) (z.1 i) ↔
                0 < dist (z.1 j) (z.1 i) - dist (z.1 m) (z.1 i) := sub_pos.symm
          rw [hsub_rev z₁, hsub_rev z₂]
          rcases lt_or_gt_of_ne hka_ne with hlt | hgt
          · rw [h2₁ hlt, h2₂ hlt]
            exact ⟨fun hp1 ↦ by nlinarith, fun hp2 ↦ by nlinarith⟩
          · rw [h1₁ hgt, h1₂ hgt]
            exact ⟨fun hp1 ↦ by nlinarith, fun hp2 ↦ by nlinarith⟩
      · exact (hr₁_ord z₁ hz₁_r₁ m j i hmj hmi hji hab_mj).2.trans
          (hr₁_ord z₂ hz₂_r₁ m j i hmj hmi hji hab_mj).2.symm
    refine ⟨dh, dh, r_c, w_neg, w_pos, hrc_pos, hzc0, dh.continuous, dh.hasStrictFDerivAt,
      fun w ↦ ?_,
      trace_agentLinearFieldCLM_eq_of_isRegularAgentState K hreg_neg 1,
      trace_agentLinearFieldCLM_eq_of_isRegularAgentState K hreg_pos 1,
      hreg_iff, fun z hz hneg ↦ ?_, fun z hz hpos ↦ ?_⟩
    · have heq_v : dh (agentLinearFieldCLM w z_c) = dh (z_c.2, 0) := by
        rw [hdh_apply, hdh_apply]; rfl
      rw [heq_v]
      exact ⟨by rwa [hdh_apply], rfl⟩
    · exact agentLinearFieldCLM_congr_offDiag
        (resolvedWeightMatrix_offDiag_eq_of_same_strict_order K
          ((hreg_iff z hz).mpr hneg.ne) hreg_neg
          (hsame_side z hz z_neg hz_neg_b (mul_pos_of_neg_of_neg hneg hz_neg_lt)))
    · exact agentLinearFieldCLM_congr_offDiag
        (resolvedWeightMatrix_offDiag_eq_of_same_strict_order K
          ((hreg_iff z hz).mpr hpos.ne') hreg_pos
          (hsame_side z hz z_pos hz_pos_b (mul_pos hpos hz_pos_gt)))
  · -- Branch 2: all `N` agents are spatially separated at `z_c`
    push Not at h_has_col
    have huniq_tie : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        dist (z_c.1 i) (z_c.1 k) = dist (z_c.1 j) (z_c.1 k) →
        k = k₀ ∧ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) := by
      intro i j k hij hik hjk hd_ijk
      by_contra hne_t
      exact h_not_double (Or.inr (Or.inr (Or.inr
        ⟨i₀, j₀, k₀, i, j, k, hij₀, hik₀, hjk₀, hij, hik, hjk,
          fun ⟨hk_eq, hp_eq⟩ ↦ hne_t ⟨hk_eq.symm,
            hp_eq.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
              fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩⟩,
          h_has_col i₀ j₀ hij₀, h_has_col i₀ k₀ hik₀, h_has_col j₀ k₀ hjk₀,
          h_has_col i j hij, h_has_col i k hik, h_has_col j k hjk, hd₀, hd_ijk⟩)))
    let h : AgentState N d → ℝ := sqDistDiff i₀ j₀ k₀
    let dh : AgentState N d →L[ℝ] ℝ := fderiv ℝ h z_c
    have hh_strict : HasStrictFDerivAt h dh z_c :=
      (contDiff_sqDistDiff i₀ j₀ k₀).hasStrictFDerivAt (by decide)
    have hzc0 : h z_c = 0 := (sqDistDiff_eq_zero_iff i₀ j₀ k₀ z_c).mpr hd₀
    have hdh_vel_ne : dh (z_c.2, 0) ≠ 0 := by
      obtain ⟨hxik₀, _, hv_ne⟩ := h_trans_all i₀ j₀ k₀ hij₀ hik₀ hjk₀ hd₀
      have hd_pos : 0 < dist (z_c.1 j₀) (z_c.1 k₀) :=
        dist_pos.mpr (h_has_col j₀ k₀ hjk₀)
      rw [hd₀, inner_smul_right, inner_smul_right] at hv_ne
      have hinner_ne : inner ℝ (z_c.2 i₀ - z_c.2 k₀) (z_c.1 i₀ - z_c.1 k₀) ≠
          inner ℝ (z_c.2 j₀ - z_c.2 k₀) (z_c.1 j₀ - z_c.1 k₀) :=
        fun heq_in ↦ hv_ne (by rw [heq_in])
      change fderiv ℝ (sqDistDiff i₀ j₀ k₀) z_c (z_c.2, 0) ≠ 0
      rw [fderiv_sqDistDiff_apply]
      dsimp only
      rw [real_inner_comm (z_c.2 i₀ - z_c.2 k₀), real_inner_comm (z_c.2 j₀ - z_c.2 k₀)]
      intro h0
      exact hinner_ne (by linarith)
    obtain ⟨r_c, hrc_pos, hrc_ord⟩ := exists_ball_preserving_strict_order z_c
      (fun i j k ↦ ¬ (k = k₀ ∧ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))))
      fun i j k hij hik hjk hnot_t hd_eq ↦ hnot_t (huniq_tie i j k hij hik hjk hd_eq)
    have hh_sign_iff (z : AgentState N d) :
        (h z < 0 ↔ dist (z.1 i₀) (z.1 k₀) < dist (z.1 j₀) (z.1 k₀)) ∧
        (0 < h z ↔ dist (z.1 j₀) (z.1 k₀) < dist (z.1 i₀) (z.1 k₀)) := by
      dsimp only [h]
      rw [sqDistDiff_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm]
      have h1 : 0 ≤ dist (z.1 i₀) (z.1 k₀) := dist_nonneg
      have h2 : 0 ≤ dist (z.1 j₀) (z.1 k₀) := dist_nonneg
      exact ⟨⟨fun hn ↦ by nlinarith, fun hlt ↦ by nlinarith⟩,
        ⟨fun hp ↦ by nlinarith, fun hgt ↦ by nlinarith⟩⟩
    have hreg_iff : ∀ z ∈ Metric.ball z_c r_c, isRegularAgentState z.1 z.2 ↔ h z ≠ 0 := by
      intro z hz
      constructor
      · intro hreg hz0
        exact hreg i₀ j₀ k₀ hij₀ hik₀ hjk₀ ((sqDistDiff_eq_zero_iff i₀ j₀ k₀ z).mp hz0)
      · intro h_ne i j k hij hik hjk
        by_cases ht : k = k₀ ∧ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
        · rcases ht with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact fun hd_eq ↦ h_ne ((sqDistDiff_eq_zero_iff i j k z).mpr hd_eq)
          · exact fun hd_eq ↦ h_ne ((sqDistDiff_eq_zero_iff j i k z).mpr hd_eq.symm)
        · exact (hrc_ord z hz i j k hij hik hjk ht).1
    let u₀ : Space d := z_c.1 i₀ - z_c.1 k₀
    let δ₀ : AgentState N d := (Pi.single i₀ u₀, 0)
    have hdh_δ₀ : 0 < dh δ₀ := by
      change 0 < fderiv ℝ (sqDistDiff i₀ j₀ k₀) z_c δ₀
      rw [fderiv_sqDistDiff_apply]
      dsimp only [δ₀]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hik₀.symm, Pi.single_eq_of_ne hij₀.symm,
        sub_zero, inner_zero_right, mul_zero]
      change 0 < 2 * inner ℝ u₀ u₀
      rw [real_inner_self_eq_norm_sq]
      exact mul_pos zero_lt_two
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h_has_col i₀ k₀ hik₀))))
    obtain ⟨⟨z_neg, hz_neg_b, hz_neg_lt⟩, ⟨z_pos, hz_pos_b, hz_pos_gt⟩⟩ :=
      exists_sign_points_in_ball_of_hasStrictFDerivAt hrc_pos hzc0 hh_strict hdh_δ₀
    have hreg_neg : isRegularAgentState z_neg.1 z_neg.2 :=
      (hreg_iff z_neg hz_neg_b).mpr hz_neg_lt.ne
    have hreg_pos : isRegularAgentState z_pos.1 z_pos.2 :=
      (hreg_iff z_pos hz_pos_b).mpr hz_pos_gt.ne'
    let w_neg := resolvedWeightMatrix K z_neg.1 z_neg.2 1
    let w_pos := resolvedWeightMatrix K z_pos.1 z_pos.2 1
    have hsame_side : ∀ z₁ ∈ Metric.ball z_c r_c, ∀ z₂ ∈ Metric.ball z_c r_c,
        0 < h z₁ * h z₂ →
        ∀ m j i : Fin N, m ≠ j → m ≠ i → j ≠ i →
          (dist (z₁.1 m) (z₁.1 i) < dist (z₁.1 j) (z₁.1 i) ↔
            dist (z₂.1 m) (z₂.1 i) < dist (z₂.1 j) (z₂.1 i)) := by
      intro z₁ hz₁ z₂ hz₂ hprod m j i hmj hmi hji
      by_cases ht : i = k₀ ∧ ((m = i₀ ∧ j = j₀) ∨ (m = j₀ ∧ j = i₀))
      · rcases ht with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rw [← (hh_sign_iff z₁).1, ← (hh_sign_iff z₂).1]
          exact ⟨fun hn1 ↦ by nlinarith, fun hn2 ↦ by nlinarith⟩
        · rw [← (hh_sign_iff z₁).2, ← (hh_sign_iff z₂).2]
          exact ⟨fun hp1 ↦ by nlinarith, fun hp2 ↦ by nlinarith⟩
      · exact (hrc_ord z₁ hz₁ m j i hmj hmi hji ht).2.trans
          (hrc_ord z₂ hz₂ m j i hmj hmi hji ht).2.symm
    refine ⟨h, dh, r_c, w_neg, w_pos, hrc_pos, hzc0,
      (contDiff_sqDistDiff i₀ j₀ k₀).continuous, hh_strict, fun w ↦ ?_,
      trace_agentLinearFieldCLM_eq_of_isRegularAgentState K hreg_neg 1,
      trace_agentLinearFieldCLM_eq_of_isRegularAgentState K hreg_pos 1,
      hreg_iff, fun z hz hneg ↦ ?_, fun z hz hpos ↦ ?_⟩
    · have heq_v : dh (agentLinearFieldCLM w z_c) = dh (z_c.2, 0) := by
        change fderiv ℝ (sqDistDiff i₀ j₀ k₀) z_c (agentLinearFieldCLM w z_c) =
          fderiv ℝ (sqDistDiff i₀ j₀ k₀) z_c (z_c.2, 0)
        rw [fderiv_sqDistDiff_apply, fderiv_sqDistDiff_apply]; rfl
      rw [heq_v]
      exact ⟨hdh_vel_ne, rfl⟩
    · exact agentLinearFieldCLM_congr_offDiag
        (resolvedWeightMatrix_offDiag_eq_of_same_strict_order K
          ((hreg_iff z hz).mpr hneg.ne) hreg_neg
          (hsame_side z hz z_neg hz_neg_b (mul_pos_of_neg_of_neg hneg hz_neg_lt)))
    · exact agentLinearFieldCLM_congr_offDiag
        (resolvedWeightMatrix_offDiag_eq_of_same_strict_order K
          ((hreg_iff z hz).mpr hpos.ne') hreg_pos
          (hsame_side z hz z_pos hz_pos_b (mul_pos hpos hz_pos_gt)))

end SingleHypersurfaceTransversality

end Papers.arxiv_2110_08099
end
