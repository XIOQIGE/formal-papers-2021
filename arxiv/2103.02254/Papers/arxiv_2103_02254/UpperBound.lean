/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02254.Setup

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Upper Bound on Hausdorff Dimension (`Proposition 3.4` and `Theorem 6.1` Upper Half)

Formalization of Section 3.2 (`Proposition 3.4`) and the upper-bound half of Section 6
(`Theorem 6.1`) of Mayer–Urbański (*The exact value of Hausdorff dimension of escaping sets of
class $\mathcal{B}$ meromorphic functions*, `main.tex`), built on
`Papers.arxiv-2103.02254.Setup` (see `Papers.arxiv-2103.02254.Remark35Erratum` for the sharp
repairs and off-diagonal counterexample to `Remark 3.5`):

1. **Covering upper bound (`Proposition 3.4`, `\label{prop upper bd}`)**:
   - `dimH_poleTractEscapingCore_le`: for any `S ⊆ meromorphicPoles f` with cofinitely
     bounded multiplicities (`{a ∈ S | μ < poleMultiplicity f a}.Finite`), and any
     `t > poleSeriesCriticalExponentOn f S μ`, choosing `R` large enough yields
     `dimH (poleTractEscapingCore f S R (4 * R)) ≤ ENNReal.ofReal t`.
   - `dimH_escapingThroughPoles_le`: localized Section 6 upper bound
     `dimH (escapingThroughPoles f M R) ≤ ENNReal.ofReal (poleSeriesCriticalExponentLE f M)` for
     every `f ∈ B` (without requiring `¬ IsMeromorphicAsymptoticValue f ∞`).
   - `proposition3_4` (and `proposition3_4_uniform`):
     $\dim_{\mathrm{H}}(\mathcal{I}(f)) \le \lim_{R\to\infty} \dim_{\mathrm{H}}(\mathcal{I}_R(f))
     \le \delta(f)$, together with the Bergweiler–Kotus order bounds
     `dimH_meromorphicEscapingSet_le_bergweilerKotus` and
     `bergweilerKotus_upper_bound`.

## Main declarations

* `dimH_poleTractEscapingCore_le`, `dimH_escapingThroughPoles_le`
* `tendsto_dimH_meromorphicEventuallyLargeSet`,
  `dimH_meromorphicEscapingSet_le_iInf_eventuallyLargeSet`,
  `iInf_dimH_meromorphicEventuallyLargeSet_le_criticalExponent`,
  `proposition3_4`, `proposition3_4_uniform`,
  `bergweilerKotus_upper_bound`, `dimH_meromorphicEscapingSet_le_bergweilerKotus`

## Source correspondence

Corresponds to `main.tex`:
* Section 1, `\label{BK theo}` (`Theorem 1.1`, `(1.5)–(1.6)`):
  `bergweilerKotus_upper_bound`, `dimH_meromorphicEscapingSet_le_bergweilerKotus`.
* Section 3.2, `(3.14)–(3.15)` ($\mathcal{I}_R^0(f)$): `poleTractEscapingCore`
  (in `Setup.lean`).
* Section 3.2, `\label{prop upper bd}` (`Proposition 3.4`): `proposition3_4`,
  `proposition3_4_uniform`.
* Section 6, `\label{thm main extension}` (`Theorem 6.1`, upper-bound half):
  `dimH_escapingThroughPoles_le`.
-/

public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter MeasureTheory Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal NNReal Topology

/-! ### Section 1: `ENNReal` Product Sums and Covering Helpers -/

section CoveringBound

private lemma ennreal_tsum_pi_fin_prod {α : Type*} (g : α → ℝ≥0∞) :
    ∀ n : ℕ, (∑' seq : Fin n → α, ∏ i : Fin n, g (seq i)) = (∑' a : α, g a) ^ n
  | 0 => by simp [tsum_fintype]
  | n + 1 => by
    let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun s ↦ (s 0, fun i ↦ s i.succ)
        left_inv := fun ⟨a, s⟩ ↦ by ext i <;> simp
        right_inv := fun s ↦ by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← e.tsum_eq]
    have hterm : ∀ p : α × (Fin n → α),
        (∏ i : Fin (n + 1), g (e p i)) = g p.1 * ∏ i : Fin n, g (p.2 i) := fun p ↦ by
      simp [e, Fin.prod_univ_succ]
    simp_rw [hterm, tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ennreal_tsum_pi_fin_prod g n, pow_succ']

private lemma ennreal_tsum_prod_fin_const {α : Type*} {μ n : ℕ} (G : α → ℝ≥0∞) :
    (∑' c : α × (Fin n → Fin μ), G c.1) = ((μ : ℝ≥0∞) ^ n) * ∑' a : α, G a := by
  rw [tsum_prod']
  have hinner : ∀ a : α, (∑' (_ : Fin n → Fin μ), G a) = ((μ : ℝ≥0∞) ^ n) * G a := fun a ↦ by
    simp [tsum_fintype, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ENNReal.tsum_mul_left]

private lemma exists_finset_tail_poleSeries_le {f : ℂ → ℂ} {S : Set ℂ} {μ : ℕ} {t ε : ℝ}
    (hsum : Summable fun a : ↥(S \ {0}) ↦
      (poleScale f a.1 / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t)
    (hε : 0 < ε) :
    ∃ s₀ : Finset ↥(S \ {0}),
      ∀ {T : Set ↥(S \ {0})}, (∀ a ∈ T, a ∉ s₀) →
        (∑' a : ↥T, ENNReal.ofReal
          ((poleScale f a.1.1 / ‖(a.1 : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t)) ≤
          ENNReal.ofReal ε := by
  let u : ↥(S \ {0}) → ℝ := fun a ↦ (poleScale f a.1 / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t
  have hu_nn : ∀ a, 0 ≤ u a := fun a ↦
    Real.rpow_nonneg (div_nonneg (poleScale_nonneg f _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum.hasSum ε hε)
  refine ⟨s₀, fun {T} hT ↦ ?_⟩
  let g_off : ↥(S \ {0}) → ℝ := fun a ↦ if a ∈ s₀ then 0 else u a
  have hg_sum : Summable g_off :=
    hsum.of_nonneg_of_le
      (fun a ↦ by dsimp [g_off]; split_ifs <;> [exact le_rfl; exact hu_nn a])
      (fun a ↦ by dsimp [g_off]; split_ifs <;> [exact hu_nn a; exact le_rfl])
  have hsum_eq : (∑ a ∈ s₀, u a) + ∑' a, g_off a = ∑' a, u a := by
    have h1 : (fun a ↦ (if a ∈ s₀ then u a else 0) + g_off a) = u := by
      ext a; simp only [g_off]; split_ifs <;> ring
    have h2 : Summable (fun a ↦ if a ∈ s₀ then u a else 0) :=
      summable_of_ne_finset_zero (s := s₀) fun a ha ↦ by simp [ha]
    have h2_sum : (∑' a, if a ∈ s₀ then u a else 0) = ∑ a ∈ s₀, u a := by
      rw [tsum_eq_sum (s := s₀) fun a ha ↦ by simp [ha]]
      exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]
    rw [← h2_sum, ← h2.tsum_add hg_sum, h1]
  have hdiff_lt : ∑' a, g_off a < ε := by
    have hs₀_self := hs₀ s₀ Subset.rfl
    rw [Real.dist_eq, abs_sub_lt_iff] at hs₀_self
    linarith
  have hT_le : (∑' a : ↥T, ENNReal.ofReal (u a.1)) ≤
      ENNReal.ofReal (∑' a : ↥(S \ {0}), g_off a) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ by dsimp [g_off]; split_ifs <;> [exact le_rfl; exact hu_nn a]) hg_sum]
    calc (∑' a : ↥T, ENNReal.ofReal (u a.1))
        = ∑' a : ↥T, ENNReal.ofReal (g_off a.1) := by
          congr 1; ext ⟨a, haT⟩; simp [g_off, hT a haT]
      _ ≤ ∑' a : ↥(S \ {0}), ENNReal.ofReal (g_off a) :=
          tsum_comp_le_tsum_of_injective Subtype.coe_injective (fun a ↦ ENNReal.ofReal (g_off a))
  exact hT_le.trans (ENNReal.ofReal_le_ofReal hdiff_lt.le)

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {t : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ t = ∏ i ∈ s, f i ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow hf.1 (Finset.prod_nonneg hf.2), ih hf.2]

private noncomputable def upperCompMap {P : Type*} {μ : ℕ}
    (step : P → P → Fin μ → ℂ → ℂ) :
    ∀ l : ℕ, (Fin (l + 2) → P) → (Fin (l + 1) → Fin μ) → ℂ → ℂ
  | 0, pseq, br => step (pseq 0) (pseq 1) (br 0)
  | l + 1, pseq, br =>
      step (pseq 0) (pseq 1) (br 0) ∘
        upperCompMap step l (fun i ↦ pseq i.succ) (fun i ↦ br i.succ)

private lemma upperCompMap_props {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ} (hμ : 1 ≤ μ)
    {R' : ℝ} (h32 : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R')
    {P : Type*} (val : P → ℂ) (hP_le : ∀ a : P, val a ∈ meromorphicPolesLE f μ)
    (hP_ne0 : ∀ a : P, val a ≠ 0) (hP_ge2 : ∀ a : P, 2 ≤ ‖val a‖)
    (hP_ext : ∀ b : P, poleTract f (val b) R' ⊆ {w : ℂ | R' < ‖w‖})
    {step : P → P → Fin μ → ℂ → ℂ}
    (hstep_an : ∀ a b : P, ∀ r, AnalyticOnNhd ℂ (step a b r) (poleTract f (val b) R'))
    (hstep_maps : ∀ a b : P,
      ∀ r, MapsTo (step a b r) (poleTract f (val b) R') (poleTract f (val a) R'))
    (hstep_inv : ∀ a b : P,
      ∀ r, ∀ w ∈ poleTract f (val b) R', meroEval f (step a b r w) = w) :
    ∀ (l : ℕ) (pseq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ),
      AnalyticOnNhd ℂ (upperCompMap step l pseq br)
        (poleTract f (val (pseq (Fin.last (l + 1)))) R') ∧
      MapsTo (upperCompMap step l pseq br)
        (poleTract f (val (pseq (Fin.last (l + 1)))) R') (poleTract f (val (pseq 0)) R') ∧
      ∀ w ∈ poleTract f (val (pseq (Fin.last (l + 1)))) R',
        ‖deriv (upperCompMap step l pseq br) w‖ ≤
          ∏ i : Fin (l + 1),
            (48 * poleScale f (val (pseq i.castSucc)) /
              ‖val (pseq i.succ)‖ ^ (1 + 1 / (μ : ℝ))) := by
  intro l
  induction l with
  | zero =>
    intro pseq br
    change AnalyticOnNhd ℂ (step (pseq 0) (pseq 1) (br 0)) (poleTract f (val (pseq 1)) R') ∧
      MapsTo (step (pseq 0) (pseq 1) (br 0)) (poleTract f (val (pseq 1)) R')
        (poleTract f (val (pseq 0)) R') ∧
      ∀ w ∈ poleTract f (val (pseq 1)) R',
        ‖deriv (step (pseq 0) (pseq 1) (br 0)) w‖ ≤
          ∏ i : Fin 1,
            (48 * poleScale f (val (pseq i.castSucc)) /
              ‖val (pseq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))
    refine ⟨hstep_an (pseq 0) (pseq 1) (br 0), hstep_maps (pseq 0) (pseq 1) (br 0),
      fun w hw ↦ ?_⟩
    have hb := norm_deriv_inverse_branch_on_poleTract_le hfB hR₀ hS_cl hμ h32
      (hP_le (pseq 0)) (hP_le (pseq 1)) (hP_ne0 (pseq 1)) (hP_ge2 (pseq 1))
      (fun w hw ↦ mem_exteriorDisk_iff.mpr (hP_ext (pseq 1) hw))
      (hstep_an (pseq 0) (pseq 1) (br 0)) (hstep_maps (pseq 0) (pseq 1) (br 0))
      (hstep_inv (pseq 0) (pseq 1) (br 0)) hw
    rw [Fin.prod_univ_one]
    exact hb
  | succ l ih =>
    intro pseq br
    let pseq' : Fin (l + 2) → P := fun i ↦ pseq i.succ
    let br' : Fin (l + 1) → Fin μ := fun i ↦ br i.succ
    obtain ⟨h_an', h_maps', h_deriv'⟩ := ih pseq' br'
    have hstep_an0 := hstep_an (pseq 0) (pseq 1) (br 0)
    have hstep_maps0 := hstep_maps (pseq 0) (pseq 1) (br 0)
    have hcomp_eq : upperCompMap step (l + 1) pseq br =
        step (pseq 0) (pseq 1) (br 0) ∘ upperCompMap step l pseq' br' := by
      funext w; rfl
    refine ⟨?_, ?_, fun w hw ↦ ?_⟩
    · intro w hw
      rw [hcomp_eq]
      exact (hstep_an0 _ (h_maps' hw)).comp (h_an' w hw)
    · intro w hw
      rw [hcomp_eq]
      exact hstep_maps0 (h_maps' hw)
    · have hcm := h_maps' hw
      have hd1 := (hstep_an0 (upperCompMap step l pseq' br' w) hcm).differentiableAt
      have hd2 := (h_an' w hw).differentiableAt
      have hchain : deriv (upperCompMap step (l + 1) pseq br) w =
          deriv (step (pseq 0) (pseq 1) (br 0)) (upperCompMap step l pseq' br' w) *
            deriv (upperCompMap step l pseq' br') w := by
        rw [hcomp_eq]; exact deriv_comp w hd1 hd2
      rw [hchain, norm_mul]
      have hstep_bound := norm_deriv_inverse_branch_on_poleTract_le hfB hR₀ hS_cl hμ h32
        (hP_le (pseq 0)) (hP_le (pseq 1)) (hP_ne0 (pseq 1)) (hP_ge2 (pseq 1))
        (fun w hw ↦ mem_exteriorDisk_iff.mpr (hP_ext (pseq 1) hw))
        hstep_an0 hstep_maps0 (hstep_inv (pseq 0) (pseq 1) (br 0)) hcm
      have hstep_nn : 0 ≤ 48 * poleScale f (val (pseq 0)) /
          ‖val (pseq 1)‖ ^ (1 + 1 / (μ : ℝ)) :=
        div_nonneg (mul_nonneg (by norm_num) (poleScale_nonneg f _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      calc ‖deriv (step (pseq 0) (pseq 1) (br 0)) (upperCompMap step l pseq' br' w)‖ *
            ‖deriv (upperCompMap step l pseq' br') w‖
          ≤ (48 * poleScale f (val (pseq 0)) / ‖val (pseq 1)‖ ^ (1 + 1 / (μ : ℝ))) *
              ∏ i : Fin (l + 1),
                (48 * poleScale f (val (pseq' i.castSucc)) /
                  ‖val (pseq' i.succ)‖ ^ (1 + 1 / (μ : ℝ))) :=
            mul_le_mul hstep_bound (h_deriv' w hw) (norm_nonneg _) hstep_nn
        _ = ∏ i : Fin (l + 2),
              (48 * poleScale f (val (pseq i.castSucc)) /
                ‖val (pseq i.succ)‖ ^ (1 + 1 / (μ : ℝ))) := by
            conv_rhs => rw [Fin.prod_univ_succ]
            congr 1

private lemma upperCompMap_cover {f : ℂ → ℂ} {P : Type*} {μ : ℕ} {R' R : ℝ} (hR'R : R' ≤ R)
    (val : P → ℂ) {step : P → P → Fin μ → ℂ → ℂ}
    (hstep_surj : ∀ a b : P,
      ∀ z ∈ poleTract f (val a) R' ∩ meroEval f ⁻¹' (poleTract f (val b) R'),
        ∃ r, step a b r (meroEval f z) = z) :
    ∀ (l : ℕ) (z : ℂ) (pseq : Fin (l + 2) → P),
      (∀ i : Fin (l + 2), (meroEval f)^[i.1] z ∈ poleTract f (val (pseq i)) R) →
      ∃ br : Fin (l + 1) → Fin μ,
        z = upperCompMap step l pseq br ((meroEval f)^[l + 1] z) := by
  intro l
  induction l with
  | zero =>
    intro z pseq hpseq
    have h0 : z ∈ poleTract f (val (pseq 0)) R' := antitone_poleTract f _ hR'R (hpseq 0)
    have h1 : meroEval f z ∈ poleTract f (val (pseq 1)) R' :=
      antitone_poleTract f _ hR'R (by simpa using hpseq 1)
    obtain ⟨r₀, hr₀⟩ := hstep_surj (pseq 0) (pseq 1) z ⟨h0, h1⟩
    exact ⟨fun _ ↦ r₀, by simpa [upperCompMap] using hr₀.symm⟩
  | succ l ih =>
    intro z pseq hpseq
    let z₁ := meroEval f z
    let pseq' : Fin (l + 2) → P := fun i ↦ pseq i.succ
    have hpseq' : ∀ i : Fin (l + 2), (meroEval f)^[i.1] z₁ ∈ poleTract f (val (pseq' i)) R :=
      fun i ↦ by
        dsimp [z₁, pseq']; rw [← Function.iterate_succ_apply]; exact hpseq i.succ
    obtain ⟨br', hbr'_eq⟩ := ih z₁ pseq' hpseq'
    have h0 : z ∈ poleTract f (val (pseq 0)) R' := antitone_poleTract f _ hR'R (hpseq 0)
    have h1 : z₁ ∈ poleTract f (val (pseq 1)) R' :=
      antitone_poleTract f _ hR'R (by simpa [z₁] using hpseq 1)
    obtain ⟨r₀, hr₀⟩ := hstep_surj (pseq 0) (pseq 1) z ⟨h0, h1⟩
    let brNew : Fin (l + 2) → Fin μ := Fin.cons r₀ br'
    refine ⟨brNew, ?_⟩
    change z = step (pseq 0) (pseq 1) (brNew 0)
      (upperCompMap step l (fun i ↦ pseq i.succ) (fun i ↦ brNew i.succ)
        ((meroEval f)^[l + 2] z))
    have hcons_succ : (fun i : Fin (l + 1) ↦ brNew i.succ) = br' := by ext i; simp [brNew]
    have hcons0 : brNew 0 = r₀ := by simp [brNew]
    rw [hcons0, hcons_succ, Function.iterate_succ_apply (meroEval f) (l + 1) z]
    change z = step (pseq 0) (pseq 1) r₀ (upperCompMap step l pseq' br' ((meroEval f)^[l + 1] z₁))
    rw [← hbr'_eq, hr₀]

private lemma poleTract_ball_sandwich {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ}
    {R' : ℝ} (hR'_pos : 0 < R') (hR₀_le_R' : R₀ ≤ R') {a : ℂ} (ha : a ∈ meromorphicPolesLE f μ)
    (h2mR₀ : (2 : ℝ) ^ poleMultiplicity f a * R₀ ≤ R') :
    let R := (16 : ℝ) ^ μ * R'
    poleTract f a R ⊆
        Metric.ball a (4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) ∧
      Metric.ball a (4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) ⊆
        poleTract f a R' := by
  intro R
  obtain ⟨hm_pos, hm_le⟩ := mem_meromorphicPolesLE_iff.mp ha
  have ha_pole : a ∈ meromorphicPoles f := mem_meromorphicPoles_iff.mpr hm_pos
  have h16_ge1 : (1 : ℝ) ≤ (16 : ℝ) ^ μ := one_le_pow₀ (by norm_num)
  have hR'_le_R : R' ≤ R := le_mul_of_one_le_left hR'_pos.le h16_ge1
  have hR_pos : 0 < R := hR'_pos.trans_le hR'_le_R
  refine ⟨poleTract_subset_ball hfB hR₀ hS_cl ha_pole (h2mR₀.trans hR'_le_R), ?_⟩
  refine Subset.trans (Metric.ball_subset_ball ?_)
    (ball_subset_poleTract hfB hR₀ hS_cl ha_pole hR₀_le_R')
  have hm_r : 0 < (poleMultiplicity f a : ℝ) := Nat.cast_pos.mpr hm_pos
  have hexp_pos : 0 < (1 : ℝ) / (poleMultiplicity f a : ℝ) := one_div_pos.mpr hm_r
  have h16_le : (16 : ℝ) ^ poleMultiplicity f a ≤ (16 : ℝ) ^ μ :=
    pow_le_pow_right₀ (by norm_num) hm_le
  have hR'_le_div : R' ≤ R / (16 : ℝ) ^ poleMultiplicity f a := by
    rw [le_div_iff₀ (pow_pos (by norm_num) _)]
    calc R' * (16 : ℝ) ^ poleMultiplicity f a ≤ R' * (16 : ℝ) ^ μ :=
          mul_le_mul_of_nonneg_left h16_le hR'_pos.le
      _ = R := by simp [R, mul_comm]
  have hpow_le : (R / (16 : ℝ) ^ poleMultiplicity f a) ^
        (-1 / (poleMultiplicity f a : ℝ)) ≤
      R' ^ (-1 / (poleMultiplicity f a : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hR'_pos hR'_le_div
      (by simp only [neg_div, neg_nonpos]; exact hexp_pos.le)
  have hr_div : (R / (16 : ℝ) ^ poleMultiplicity f a) ^ (-1 / (poleMultiplicity f a : ℝ)) =
      16 * R ^ (-1 / (poleMultiplicity f a : ℝ)) := by
    have h16_pos : (0 : ℝ) < (16 : ℝ) ^ poleMultiplicity f a := by positivity
    rw [Real.div_rpow hR_pos.le h16_pos.le, ← Real.rpow_natCast (16 : ℝ),
      ← Real.rpow_mul (by norm_num)]
    have hexp : (poleMultiplicity f a : ℝ) * (-1 / (poleMultiplicity f a : ℝ)) = -1 := by
      field_simp [hm_r.ne']
    rw [hexp, Real.rpow_neg_one, div_eq_mul_inv, inv_inv, mul_comm]
  rw [hr_div] at hpow_le
  have hps_nn := poleScale_nonneg f a
  calc 4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a
      = 1 / 4 * (16 * R ^ (-1 / (poleMultiplicity f a : ℝ))) * poleScale f a := by ring
    _ ≤ 1 / 4 * R' ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a := by gcongr

private lemma diam_poleBall_le {f : ℂ → ℂ} {μ : ℕ} {R : ℝ} (hR₁ : 1 ≤ R)
    {a : ℂ} (ha : a ∈ meromorphicPolesLE f μ) :
    Metric.diam (Metric.ball a (4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a)) ≤
      8 * R ^ (-1 / (μ : ℝ)) * poleScale f a := by
  obtain ⟨hm_pos, hm_le⟩ := mem_meromorphicPolesLE_iff.mp ha
  have hR_pos : 0 < R := zero_lt_one.trans_le hR₁
  have hrad_nn : 0 ≤ 4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hR_pos.le _)) (poleScale_nonneg f _)
  have hexp : -1 / (poleMultiplicity f a : ℝ) ≤ -1 / (μ : ℝ) := by
    have hm_r : 0 < (poleMultiplicity f a : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_le_r : (poleMultiplicity f a : ℝ) ≤ (μ : ℝ) := Nat.cast_le.mpr hm_le
    have hdiv := one_div_le_one_div_of_le hm_r hm_le_r
    simp only [neg_div]; linarith
  have hrpow : R ^ (-1 / (poleMultiplicity f a : ℝ)) ≤ R ^ (-1 / (μ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR₁ hexp
  calc Metric.diam (Metric.ball a (4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a))
      ≤ 2 * (4 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a) :=
        Metric.diam_ball hrad_nn
    _ = 8 * R ^ (-1 / (poleMultiplicity f a : ℝ)) * poleScale f a := by ring
    _ ≤ 8 * R ^ (-1 / (μ : ℝ)) * poleScale f a := by gcongr; exact poleScale_nonneg f _

private lemma poleScale_contraction_half {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ} (hμ : 1 ≤ μ)
    {R' : ℝ} (h1_le_R' : 1 ≤ R')
    (h384_le_R' : (384 * max 1 (zeroAvoidanceThreshold f R₀)) ^ μ ≤ R')
    {a : ℂ} (ha : a ∈ meromorphicPolesLE f μ) (ha0 : a ≠ 0) (hRa : R' < ‖a‖) :
    48 * (poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))) ≤ 1 / 2 := by
  set Rz := zeroAvoidanceThreshold f R₀
  have hRz_pos : 0 < Rz := zeroAvoidanceThreshold_pos f hR₀
  have hμ_pos : 0 < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have h1 := poleScale_div_norm_rpow_le_self_contraction hfB hR₀ hS_cl hμ ha ha0 h1_le_R' hRa
  have hR'_pow : 384 * max 1 Rz ≤ R' ^ (1 / (μ : ℝ)) := by
    have hpow : (384 * max 1 Rz : ℝ) = ((384 * max 1 Rz) ^ μ) ^ (1 / (μ : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : (μ : ℝ) * (1 / (μ : ℝ)) = 1 := by field_simp [hμ_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) h384_le_R' (by positivity)
  have hdiv_le : 4 * max 1 Rz / R' ^ (1 / (μ : ℝ)) ≤ 4 * max 1 Rz / (384 * max 1 Rz) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hR'_pow
  have h4_eq : 48 * (4 * max 1 Rz / (384 * max 1 Rz)) = 1 / 2 := by
    have hm_ne : max 1 Rz ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 Rz)).ne'
    field_simp [hm_ne]; norm_num
  linarith [mul_le_mul_of_nonneg_left (h1.trans hdiv_le) (by norm_num : (0 : ℝ) ≤ 48)]

private lemma ediam_cover_telescope {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ} (hμ : 1 ≤ μ)
    {R' R : ℝ} (h1_le_R' : 1 ≤ R')
    (h384 : (384 * max 1 (zeroAvoidanceThreshold f R₀)) ^ μ ≤ R') (hR_pos : 0 < R)
    {P : Type*} (val : P → ℂ) (hP_le : ∀ a : P, val a ∈ meromorphicPolesLE f μ)
    (hP_ne0 : ∀ a : P, val a ≠ 0) (hP_R' : ∀ a : P, R' < ‖val a‖)
    {N l : ℕ} (seq : Fin (l + 2) → P) (hseq0_le_2N : ‖val (seq 0)‖ ≤ 2 * (N : ℝ)) :
    let D_c : ℝ := ∏ i : Fin (l + 1),
      (48 * poleScale f (val (seq i.castSucc)) / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))
    let Rz := zeroAvoidanceThreshold f R₀
    let C_N : ℝ := 8 * R ^ (-1 / (μ : ℝ)) * (8 * max 1 Rz * (N : ℝ))
    let K_N : ℝ := 8 * R ^ (-1 / (μ : ℝ)) * (2 * (N : ℝ)) ^ (1 + 1 / (μ : ℝ))
    D_c * (8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq (Fin.last (l + 1))))) ≤
        C_N * (1 / 2 : ℝ) ^ (l + 1) ∧
      D_c * (8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq (Fin.last (l + 1))))) ≤
        K_N * (48 : ℝ) ^ (l + 1) * ∏ i : Fin (l + 2),
          (poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ))) := by
  intro D_c Rz C_N K_N
  have htele1 : D_c * (8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq (Fin.last (l + 1))))) =
      8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq 0)) *
        ∏ i : Fin (l + 1),
          (48 * (poleScale f (val (seq i.succ)) / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))) := by
    have hD_split : D_c = (∏ i : Fin (l + 1), poleScale f (val (seq i.castSucc))) *
        ∏ i : Fin (l + 1), (48 / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ))) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by ring
    have hps_prod : (∏ i : Fin (l + 1), poleScale f (val (seq i.castSucc))) *
        poleScale f (val (seq (Fin.last (l + 1)))) =
        poleScale f (val (seq 0)) * ∏ i : Fin (l + 1), poleScale f (val (seq i.succ)) := by
      rw [← Fin.prod_univ_castSucc (n := l + 1) (f := fun i ↦ poleScale f (val (seq i))),
        Fin.prod_univ_succ (n := l + 1) (f := fun i ↦ poleScale f (val (seq i)))]
    rw [hD_split]
    calc ((∏ i : Fin (l + 1), poleScale f (val (seq i.castSucc))) *
            ∏ i : Fin (l + 1), (48 / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))) *
          (8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq (Fin.last (l + 1)))))
        = 8 * R ^ (-1 / (μ : ℝ)) * (poleScale f (val (seq 0)) *
            ∏ i : Fin (l + 1), poleScale f (val (seq i.succ))) *
            ∏ i : Fin (l + 1), (48 / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ))) := by
            rw [← hps_prod]; ring
      _ = 8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq 0)) *
            ∏ i : Fin (l + 1), (48 * (poleScale f (val (seq i.succ)) /
              ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))) := by
            rw [← mul_assoc (8 * R ^ (-1 / (μ : ℝ))),
              mul_assoc (8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq 0))),
              ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [htele1]
  refine ⟨?_, ?_⟩
  · have h0_pole : val (seq 0) ∈ meromorphicPoles f :=
      mem_meromorphicPoles_iff.mpr (mem_meromorphicPolesLE_iff.mp (hP_le (seq 0))).1
    have hps0 : poleScale f (val (seq 0)) ≤ 8 * max 1 Rz * (N : ℝ) := by
      have h1 := poleScale_le_four_max_mul_norm hfB hR₀ hS_cl h0_pole (hP_ne0 (seq 0))
      have h2 := mul_le_mul_of_nonneg_left hseq0_le_2N (by positivity : 0 ≤ 4 * max 1 Rz)
      linarith
    have hprod_half : ∏ i : Fin (l + 1), (48 * (poleScale f (val (seq i.succ)) /
        ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))) ≤ (1 / 2 : ℝ) ^ (l + 1) := by
      calc ∏ i : Fin (l + 1), (48 * (poleScale f (val (seq i.succ)) /
              ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ))))
          ≤ ∏ _i : Fin (l + 1), (1 / 2 : ℝ) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ mul_nonneg (by norm_num) (div_nonneg (poleScale_nonneg f _)
                (Real.rpow_nonneg (norm_nonneg _) _)))
              (fun i _ ↦ poleScale_contraction_half hfB hR₀ hS_cl hμ h1_le_R' h384
                (hP_le (seq i.succ)) (hP_ne0 (seq i.succ)) (hP_R' (seq i.succ)))
        _ = (1 / 2 : ℝ) ^ (l + 1) := by simp
    exact mul_le_mul (mul_le_mul_of_nonneg_left hps0 (by positivity)) hprod_half
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by norm_num)
        (div_nonneg (poleScale_nonneg f _) (Real.rpow_nonneg (norm_nonneg _) _))) (by positivity)
  · have ha0_pos : 0 < ‖val (seq 0)‖ := norm_pos_iff.mpr (hP_ne0 (seq 0))
    have ha0_pow_le : ‖val (seq 0)‖ ^ (1 + 1 / (μ : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 + 1 / (μ : ℝ)) :=
      Real.rpow_le_rpow ha0_pos.le hseq0_le_2N (by positivity)
    have hden0_pos : 0 < ‖val (seq 0)‖ ^ (1 + 1 / (μ : ℝ)) := Real.rpow_pos_of_pos ha0_pos _
    have hsplit0 : poleScale f (val (seq 0)) = ‖val (seq 0)‖ ^ (1 + 1 / (μ : ℝ)) *
        (poleScale f (val (seq 0)) / ‖val (seq 0)‖ ^ (1 + 1 / (μ : ℝ))) := by
      field_simp [hden0_pos.ne']
    rw [hsplit0, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [show 8 * R ^ (-1 / (μ : ℝ)) * (‖val (seq 0)‖ ^ (1 + 1 / (μ : ℝ)) *
          (poleScale f (val (seq 0)) / ‖val (seq 0)‖ ^ (1 + 1 / (μ : ℝ)))) *
          ((48 : ℝ) ^ (l + 1) * ∏ i : Fin (l + 1), (poleScale f (val (seq i.succ)) /
            ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))) =
        (8 * R ^ (-1 / (μ : ℝ)) * ‖val (seq 0)‖ ^ (1 + 1 / (μ : ℝ))) *
          (48 : ℝ) ^ (l + 1) * ∏ i : Fin (l + 2),
          (poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ))) by
        rw [Fin.prod_univ_succ (n := l + 1)
          (f := fun i ↦ poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ)))]
        ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha0_pow_le (by positivity)) (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ div_nonneg (poleScale_nonneg f _)
        (Real.rpow_nonneg (norm_nonneg _) _))

private lemma ediam_cover_upper_bound {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {μ : ℕ} (hμ : 1 ≤ μ)
    {R' R : ℝ} (hR₁ : 1 ≤ R)
    (h32 : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R')
    (h1_le_R' : 1 ≤ R')
    (h384 : (384 * max 1 (zeroAvoidanceThreshold f R₀)) ^ μ ≤ R')
    {P : Type*} (val : P → ℂ) (hP_le : ∀ a : P, val a ∈ meromorphicPolesLE f μ)
    (hP_ne0 : ∀ a : P, val a ≠ 0) (hP_R' : ∀ a : P, R' < ‖val a‖)
    {compMap : ∀ l : ℕ, (Fin (l + 2) → P) → (Fin (l + 1) → Fin μ) → ℂ → ℂ}
    {Bball : P → Set ℂ}
    (hBball_sub : ∀ a : P, Bball a ⊆ poleTract f (val a) R')
    (hBball_conv : ∀ a : P, Convex ℝ (Bball a))
    (hdiam_Bball : ∀ a : P, Metric.diam (Bball a) ≤ 8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val a))
    (hBball_bdd : ∀ a : P, Bornology.IsBounded (Bball a))
    (hcomp_an : ∀ (l : ℕ) (seq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ),
      AnalyticOnNhd ℂ (compMap l seq br) (poleTract f (val (seq (Fin.last (l + 1)))) R'))
    (hcomp_maps : ∀ (l : ℕ) (seq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ),
      MapsTo (compMap l seq br) (poleTract f (val (seq (Fin.last (l + 1)))) R')
        (poleTract f (val (seq 0)) R'))
    (hcomp_deriv : ∀ (l : ℕ) (seq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ)
      {w : ℂ}, w ∈ poleTract f (val (seq (Fin.last (l + 1)))) R' →
        ‖deriv (compMap l seq br) w‖ ≤
          ∏ i : Fin (l + 1),
            (48 * poleScale f (val (seq i.castSucc)) / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ))))
    {t : ℝ} (ht_pos : 0 < t) {N : ℕ} (l : ℕ)
    (seq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ) :
    let cover := (compMap l seq br '' Bball (seq (Fin.last (l + 1)))) ∩ Metric.closedBall (0 : ℂ) N
    let Rz := zeroAvoidanceThreshold f R₀
    let C_N : ℝ := 8 * R ^ (-1 / (μ : ℝ)) * (8 * max 1 Rz * (N : ℝ))
    let K_N : ℝ := 8 * R ^ (-1 / (μ : ℝ)) * (2 * (N : ℝ)) ^ (1 + 1 / (μ : ℝ))
    let u : P → ℝ := fun a ↦ (poleScale f (val a) / ‖val a‖ ^ (1 + 1 / (μ : ℝ))) ^ t
    Metric.ediam cover ≤ ENNReal.ofReal (C_N * (1 / 2 : ℝ) ^ (l + 1)) ∧
      Metric.ediam cover ^ t ≤
        ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
          ∏ i : Fin (l + 2), ENNReal.ofReal (u (seq i)) := by
  intro cover Rz C_N K_N u
  have hu_nn : ∀ a : P, 0 ≤ u a := fun a ↦
    Real.rpow_nonneg (div_nonneg (poleScale_nonneg f _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR₁
  have hK_N_nn : 0 ≤ K_N := by positivity
  by_cases hne : cover.Nonempty
  · obtain ⟨z₀, hz₀_img, hz₀_ball⟩ := hne
    have hseq0_le_2N : ‖val (seq 0)‖ ≤ 2 * (N : ℝ) := by
      rcases hz₀_img with ⟨w₀, hw₀_B, rfl⟩
      have hz₀_tract := hcomp_maps l seq br (hBball_sub _ hw₀_B)
      have hhalf := half_norm_le_of_mem_poleTract hfB hR₀ hS_cl hμ h32
        (hP_le (seq 0)) (hP_ne0 (seq 0)) hz₀_tract
      have hz₀_le_N : ‖compMap l seq br w₀‖ ≤ (N : ℝ) := mem_closedBall_zero_iff.mp hz₀_ball
      linarith
    let D_c : ℝ := ∏ i : Fin (l + 1),
      (48 * poleScale f (val (seq i.castSucc)) / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ)))
    have hD_c_nn : 0 ≤ D_c := Finset.prod_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (by norm_num) (poleScale_nonneg f _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hdist_all : ∀ x ∈ cover, ∀ y ∈ cover,
        dist x y ≤ D_c * (8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq (Fin.last (l + 1))))) := by
      intro x hx y hy
      rcases hx.1 with ⟨u₀, hu₀_B, rfl⟩
      rcases hy.1 with ⟨v₀, hv₀_B, rfl⟩
      have hmvt : ‖compMap l seq br u₀ - compMap l seq br v₀‖ ≤ D_c * ‖u₀ - v₀‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le
          (fun w hw ↦ (hcomp_an l seq br w (hBball_sub _ hw)).differentiableAt)
          (fun w hw ↦ hcomp_deriv l seq br (hBball_sub _ hw))
          (hBball_conv _) hv₀_B hu₀_B
      have huv_diam : ‖u₀ - v₀‖ ≤
          8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val (seq (Fin.last (l + 1)))) := by
        rw [← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem (hBball_bdd _) hu₀_B hv₀_B).trans (hdiam_Bball _)
      rw [dist_eq_norm]
      exact hmvt.trans (mul_le_mul_of_nonneg_left huv_diam hD_c_nn)
    obtain ⟨hbound_rSeq, hbound_series⟩ := ediam_cover_telescope hfB hR₀ hS_cl hμ h1_le_R' h384
      hR_pos val hP_le hP_ne0 hP_R' seq hseq0_le_2N
    refine ⟨Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦
        (hdist_all x hx y hy).trans hbound_rSeq, ?_⟩
    have hediam_real : Metric.ediam cover ≤ ENNReal.ofReal (K_N * (48 : ℝ) ^ (l + 1) *
        ∏ i : Fin (l + 2), (poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ)))) :=
      Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦
        (hdist_all x hx y hy).trans hbound_series
    have hq_nn : ∀ i : Fin (l + 2),
        0 ≤ poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ)) := fun i ↦
      div_nonneg (poleScale_nonneg f _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hprod_nn : 0 ≤ ∏ i : Fin (l + 2),
        (poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ))) :=
      Finset.prod_nonneg fun i _ ↦ hq_nn i
    have hrhs_nn : 0 ≤ K_N * (48 : ℝ) ^ (l + 1) * ∏ i : Fin (l + 2),
        (poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ))) :=
      mul_nonneg (mul_nonneg hK_N_nn (by positivity)) hprod_nn
    calc Metric.ediam cover ^ t
        ≤ (ENNReal.ofReal (K_N * (48 : ℝ) ^ (l + 1) * ∏ i : Fin (l + 2),
            (poleScale f (val (seq i)) / ‖val (seq i)‖ ^ (1 + 1 / (μ : ℝ))))) ^ t :=
          ENNReal.rpow_le_rpow hediam_real ht_pos.le
      _ = ENNReal.ofReal (K_N ^ t * ((48 : ℝ) ^ t) ^ (l + 1) *
            ∏ i : Fin (l + 2), u (seq i)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hrhs_nn ht_pos.le]
          congr 1
          rw [Real.mul_rpow (mul_nonneg hK_N_nn (by positivity)) hprod_nn,
            Real.mul_rpow hK_N_nn (by positivity), real_prod_rpow _ _ (fun i _ ↦ hq_nn i)]
          have h48 : ((48 : ℝ) ^ (l + 1)) ^ t = ((48 : ℝ) ^ t) ^ (l + 1) := by
            rw [← Real.rpow_natCast (48 : ℝ) (l + 1), ← Real.rpow_mul (by norm_num),
              mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [h48]
      _ = ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
            ∏ i : Fin (l + 2), ENNReal.ofReal (u (seq i)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hK_N_nn _) (by positivity)),
            ENNReal.ofReal_mul (Real.rpow_nonneg hK_N_nn _),
            ← ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hu_nn (seq i))]
  · have hempty : cover = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hempty, ht_pos]

private lemma tsum_cover_upper_bound {μ : ℕ} {P : Type*} (u : P → ℝ)
    (cover : ∀ l : ℕ, ((Fin (l + 2) → P) × (Fin (l + 1) → Fin μ)) → Set ℂ)
    {t ε K_N : ℝ} (hK_N_nn : 0 ≤ K_N) (hε_def : ε = 1 / (2 * ((48 : ℝ) ^ t * (μ : ℝ) + 1)))
    (hsum_P : (∑' a : P, ENNReal.ofReal (u a)) ≤ ENNReal.ofReal ε)
    (hediam_le : ∀ (l : ℕ) (c : (Fin (l + 2) → P) × (Fin (l + 1) → Fin μ)),
      Metric.ediam (cover l c) ^ t ≤
        ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
          ∏ i : Fin (l + 2), ENNReal.ofReal (u (c.1 i)))
    (l : ℕ) :
    (∑' c : (Fin (l + 2) → P) × (Fin (l + 1) → Fin μ), Metric.ediam (cover l c) ^ t) ≤
      ENNReal.ofReal (K_N ^ t * ε) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
  let Code := (Fin (l + 2) → P) × (Fin (l + 1) → Fin μ)
  calc ∑' c : Code, Metric.ediam (cover l c) ^ t
      ≤ ∑' c : Code,
          (ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
            ∏ i : Fin (l + 2), ENNReal.ofReal (u (c.1 i))) :=
        tsum_le_tsum (hediam_le l)
    _ = ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
          ∑' c : Code, ∏ i : Fin (l + 2), ENNReal.ofReal (u (c.1 i)) := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
          ((μ : ℝ≥0∞) ^ (l + 1) * (∑' a : P, ENNReal.ofReal (u a)) ^ (l + 2)) := by
        congr 1
        dsimp [Code]
        rw [ennreal_tsum_prod_fin_const (G := fun seq : Fin (l + 2) → P ↦
          ∏ i : Fin (l + 2), ENNReal.ofReal (u (seq i))),
          ennreal_tsum_pi_fin_prod (fun a : P ↦ ENNReal.ofReal (u a)) (l + 2)]
    _ ≤ ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
          ((μ : ℝ≥0∞) ^ (l + 1) * ENNReal.ofReal ε ^ (l + 2)) := by gcongr
    _ = ENNReal.ofReal (K_N ^ t * ε) *
          (ENNReal.ofReal ((48 : ℝ) ^ t * (μ : ℝ) * ε)) ^ (l + 1) := by
        have hpow : ENNReal.ofReal ε ^ (l + 2) = ENNReal.ofReal ε * ENNReal.ofReal ε ^ (l + 1) :=
          pow_succ' _ (l + 1)
        have hμ_coe : (μ : ℝ≥0∞) = ENNReal.ofReal (μ : ℝ) := (ENNReal.ofReal_natCast μ).symm
        rw [hpow, hμ_coe, ENNReal.ofReal_mul (Real.rpow_nonneg hK_N_nn _),
          ENNReal.ofReal_mul (mul_nonneg (by positivity) (Nat.cast_nonneg μ)),
          ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow]
        ring
    _ ≤ ENNReal.ofReal (K_N ^ t * ε) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := by
        have hle_half : (48 : ℝ) ^ t * (μ : ℝ) * ε ≤ 1 / 2 := by
          have hden_pos : 0 < (48 : ℝ) ^ t * (μ : ℝ) + 1 := by positivity
          calc (48 : ℝ) ^ t * (μ : ℝ) * ε
              = ((48 : ℝ) ^ t * (μ : ℝ)) / (2 * ((48 : ℝ) ^ t * (μ : ℝ) + 1)) := by
                rw [hε_def]; ring
            _ ≤ ((48 : ℝ) ^ t * (μ : ℝ) + 1) / (2 * ((48 : ℝ) ^ t * (μ : ℝ) + 1)) := by
                gcongr; linarith
            _ = 1 / 2 := by field_simp [hden_pos.ne']
        have hhalf_coe : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
        gcongr
        exact (ENNReal.ofReal_le_ofReal hle_half).trans_eq hhalf_coe

private lemma dimH_poleTractEscapingCore_inter_ball_le {f : ℂ → ℂ} (hfB : InClassB f)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀)
    {S : Set ℂ} {μ : ℕ} (hμ : 1 ≤ μ)
    {R' R R_bad : ℝ} (h1_le_R : 1 ≤ R) (h1_le_R' : 1 ≤ R') (hR'R : R' ≤ R)
    (hRbad_le_R : R_bad ≤ R)
    (h32 : (32 : ℝ) ^ μ * zeroAvoidanceThreshold f R₀ ≤ R')
    (h384 : (384 * max 1 (zeroAvoidanceThreshold f R₀)) ^ μ ≤ R')
    (hbad : ∀ {R₁ : ℝ}, R_bad ≤ R₁ → ∀ {a z : ℂ}, a ∈ S → z ∈ poleTract f a R₁ →
      R_bad ≤ ‖z‖ → a ∈ meromorphicPolesLE f μ ∧ a ≠ 0)
    {P : Type*} [Countable P] (val : P → ℂ)
    (hP_le : ∀ a : P, val a ∈ meromorphicPolesLE f μ) (hP_ne0 : ∀ a : P, val a ≠ 0)
    (hP_R' : ∀ a : P, R' < ‖val a‖)
    (hP_ex : ∀ a : ℂ, a ∈ S → a ∈ meromorphicPolesLE f μ → a ≠ 0 → 2 * R < ‖a‖ →
      ∃ p : P, val p = a)
    {compMap : ∀ l : ℕ, (Fin (l + 2) → P) → (Fin (l + 1) → Fin μ) → ℂ → ℂ}
    {Bball : P → Set ℂ}
    (hBball_in : ∀ a : P, poleTract f (val a) R ⊆ Bball a)
    (hBball_sub : ∀ a : P, Bball a ⊆ poleTract f (val a) R')
    (hBball_conv : ∀ a : P, Convex ℝ (Bball a))
    (hdiam_Bball : ∀ a : P, Metric.diam (Bball a) ≤ 8 * R ^ (-1 / (μ : ℝ)) * poleScale f (val a))
    (hBball_bdd : ∀ a : P, Bornology.IsBounded (Bball a))
    (hcomp_an : ∀ (l : ℕ) (seq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ),
      AnalyticOnNhd ℂ (compMap l seq br) (poleTract f (val (seq (Fin.last (l + 1)))) R'))
    (hcomp_maps : ∀ (l : ℕ) (seq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ),
      MapsTo (compMap l seq br) (poleTract f (val (seq (Fin.last (l + 1)))) R')
        (poleTract f (val (seq 0)) R'))
    (hcomp_deriv : ∀ (l : ℕ) (seq : Fin (l + 2) → P) (br : Fin (l + 1) → Fin μ)
      {w : ℂ}, w ∈ poleTract f (val (seq (Fin.last (l + 1)))) R' →
        ‖deriv (compMap l seq br) w‖ ≤
          ∏ i : Fin (l + 1),
            (48 * poleScale f (val (seq i.castSucc)) / ‖val (seq i.succ)‖ ^ (1 + 1 / (μ : ℝ))))
    (hcomp_cov : ∀ (l : ℕ) (z : ℂ) (seq : Fin (l + 2) → P),
      (∀ i : Fin (l + 2), (meroEval f)^[i.1] z ∈ poleTract f (val (seq i)) R) →
      ∃ br : Fin (l + 1) → Fin μ, z = compMap l seq br ((meroEval f)^[l + 1] z))
    {t ε : ℝ} (ht_pos : 0 < t)
    (hε_def : ε = 1 / (2 * ((48 : ℝ) ^ t * (μ : ℝ) + 1)))
    (hsum_P : (∑' a : P, ENNReal.ofReal
      ((poleScale f (val a) / ‖val a‖ ^ (1 + 1 / (μ : ℝ))) ^ t)) ≤ ENNReal.ofReal ε)
    (N : ℕ) :
    dimH (poleTractEscapingCore f S R (4 * R) ∩ Metric.closedBall 0 N) ≤ ENNReal.ofReal t := by
  let Code (l : ℕ) := (Fin (l + 2) → P) × (Fin (l + 1) → Fin μ)
  let cover (l : ℕ) (c : Code l) : Set ℂ :=
    (compMap l c.1 c.2 '' Bball (c.1 (Fin.last (l + 1)))) ∩ Metric.closedBall 0 N
  let Rz := zeroAvoidanceThreshold f R₀
  let C_N : ℝ := 8 * R ^ (-1 / (μ : ℝ)) * (8 * max 1 Rz * (N : ℝ))
  let K_N : ℝ := 8 * R ^ (-1 / (μ : ℝ)) * (2 * (N : ℝ)) ^ (1 + 1 / (μ : ℝ))
  let u : P → ℝ := fun a ↦ (poleScale f (val a) / ‖val a‖ ^ (1 + 1 / (μ : ℝ))) ^ t
  have hK_N_nn : 0 ≤ K_N := by positivity
  let rSeq : ℕ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (C_N * (1 / 2 : ℝ) ^ (l + 1))
  have hrSeq_tend : Tendsto rSeq atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [rSeq, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (h0.comp (tendsto_add_atTop_nat 1)))
  have hcov_ball : ∀ l : ℕ,
      poleTractEscapingCore f S R (4 * R) ∩ Metric.closedBall 0 N ⊆ ⋃ c : Code l, cover l c := by
    intro l z ⟨hz_core, hz_ball⟩
    obtain ⟨_, hz_orb⟩ := mem_poleTractEscapingCore_iff.mp hz_core
    have hseq_ex : ∀ k : Fin (l + 2), ∃ p : P, (meroEval f)^[k.1] z ∈ poleTract f (val p) R := by
      intro k
      obtain ⟨hk_U, hk_norm⟩ := hz_orb k.1
      obtain ⟨a, haS, hka⟩ := mem_poleTractUnion_iff.mp hk_U
      obtain ⟨ha_le, ha0⟩ := hbad hRbad_le_R haS hka (by linarith)
      have h2R := (poleTract_subset_exteriorDisk_of_not_disjoint hfB hR₀ hS_cl hμ h32
        hR'R ha_le ha0 ⟨_, hka, mem_exteriorDisk_iff.mpr hk_norm⟩).1
      obtain ⟨p, rfl⟩ := hP_ex a haS ha_le ha0 h2R
      exact ⟨p, hka⟩
    choose seq hseq using hseq_ex
    obtain ⟨br, hbr_eq⟩ := hcomp_cov l z seq hseq
    refine mem_iUnion.mpr ⟨(seq, br), ⟨⟨(meroEval f)^[l + 1] z, ?_, hbr_eq.symm⟩, hz_ball⟩⟩
    exact hBball_in _ (hseq (Fin.last (l + 1)))
  have hediam_cov : ∀ (l : ℕ) (c : Code l),
      Metric.ediam (cover l c) ≤ rSeq l ∧
      Metric.ediam (cover l c) ^ t ≤
        ENNReal.ofReal (K_N ^ t) * ENNReal.ofReal ((48 : ℝ) ^ t) ^ (l + 1) *
          ∏ i : Fin (l + 2), ENNReal.ofReal (u (c.1 i)) := fun l c ↦
    ediam_cover_upper_bound hfB hR₀ hS_cl hμ h1_le_R h32 h1_le_R' h384 val hP_le hP_ne0
      hP_R' hBball_sub hBball_conv hdiam_Bball hBball_bdd hcomp_an hcomp_maps hcomp_deriv
      ht_pos l c.1 c.2
  have hsum_bound : ∀ l : ℕ, (∑' c : Code l, Metric.ediam (cover l c) ^ t) ≤
      ENNReal.ofReal (K_N ^ t * ε) * (1 / 2 : ℝ≥0∞) ^ (l + 1) := fun l ↦
    tsum_cover_upper_bound u cover hK_N_nn hε_def hsum_P (fun l' c ↦ (hediam_cov l' c).2) l
  let d : ℝ≥0 := ⟨t, ht_pos.le⟩
  have hlim_zero :
      Tendsto (fun l : ℕ ↦ ENNReal.ofReal (K_N ^ t * ε) * (1 / 2 : ℝ≥0∞) ^ (l + 1))
        atTop (𝓝 0) := by
    have hhalf : Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (l + 1)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using ENNReal.Tendsto.const_mul hhalf (Or.inr ENNReal.ofReal_ne_top)
  have hμ_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ)
    (poleTractEscapingCore f S R (4 * R) ∩ Metric.closedBall 0 N) rSeq hrSeq_tend cover
    (Eventually.of_forall fun l c ↦ (hediam_cov l c).1) (Eventually.of_forall hcov_ball)
  have hliminf_zero :
      liminf (fun l : ℕ ↦ ∑' c : Code l, Metric.ediam (cover l c) ^ (d : ℝ)) atTop = 0 := by
    refine le_antisymm ?_ zero_le
    calc liminf (fun l : ℕ ↦ ∑' c : Code l, Metric.ediam (cover l c) ^ (d : ℝ)) atTop
        ≤ liminf (fun l : ℕ ↦ ENNReal.ofReal (K_N ^ t * ε) * (1 / 2 : ℝ≥0∞) ^ (l + 1)) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum_bound)
      _ = 0 := hlim_zero.liminf_eq
  have hμ_zero : μH[(d : ℝ)] (poleTractEscapingCore f S R (4 * R) ∩ Metric.closedBall 0 N) = 0 :=
    le_antisymm (hμ_le.trans_eq hliminf_zero) zero_le
  have hdim_d : dimH (poleTractEscapingCore f S R (4 * R) ∩ Metric.closedBall 0 N) ≤ d :=
    dimH_le_of_hausdorffMeasure_ne_top (by rw [hμ_zero]; exact ENNReal.zero_ne_top)
  have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal t := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  exact hd_eq ▸ hdim_d

/-- **Core covering upper bound.** Let `f ∈ B`, `closure (finiteSingularValues f) ⊆
Metric.ball 0 R₀` (`R₀ > 0`), `S ⊆ meromorphicPoles f` infinite, `1 ≤ μ`,
`{a ∈ S | μ < poleMultiplicity f a}.Finite`, and `poleSeriesCriticalExponentOn f S μ < t`.
Then there exists `R ≥ max 1 R₀` such that
`dimH (poleTractEscapingCore f S R (4 * R)) ≤ ENNReal.ofReal t`. -/
theorem dimH_poleTractEscapingCore_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {μ : ℕ} (hμ : 1 ≤ μ)
    (hfin : {a ∈ S | μ < poleMultiplicity f a}.Finite) {t : ℝ}
    (ht : poleSeriesCriticalExponentOn f S μ < t) :
    ∃ R : ℝ, max 1 R₀ ≤ R ∧
      dimH (poleTractEscapingCore f S R (4 * R)) ≤ ENNReal.ofReal t := by
  have hcrit_mem := poleSeriesCriticalExponentOn_mem_Icc hfB hS_sub hS_inf hμ
  have ht_pos : 0 < t := hcrit_mem.1.trans_lt ht
  have hsum_t : poleSeriesSummable f S μ t :=
    poleSeriesSummable_of_gt_criticalExponentOn hfB hS_sub hS_inf hμ ht
  rw [poleSeriesSummable_iff] at hsum_t
  obtain ⟨R_bad, hR₀_bad, hbad⟩ := exists_radius_avoiding_bad_poles hfB hR₀ hS_cl hS_sub hfin
  set Rz := zeroAvoidanceThreshold f R₀
  let ε : ℝ := 1 / (2 * ((48 : ℝ) ^ t * (μ : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨s₀, htail_lt⟩ := exists_finset_tail_poleSeries_le hsum_t hε_pos
  let R_tail : ℝ := ∑ a ∈ s₀, ‖(a : ℂ)‖
  let R' : ℝ :=
    max (max 1 R_bad) (max ((32 : ℝ) ^ μ * Rz) (max ((384 * max 1 Rz) ^ μ) R_tail))
  let R : ℝ := (16 : ℝ) ^ μ * R'
  have h1_le_R' : 1 ≤ R' := (le_max_left 1 R_bad).trans (le_max_left _ _)
  have hRbad_le_R' : R_bad ≤ R' := (le_max_right 1 R_bad).trans (le_max_left _ _)
  have hR₀_le_R' : R₀ ≤ R' := hR₀_bad.trans hRbad_le_R'
  have h32_le_R' : (32 : ℝ) ^ μ * Rz ≤ R' := (le_max_left _ _).trans (le_max_right _ _)
  have h384_le_R' : (384 * max 1 Rz) ^ μ ≤ R' :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRtail_le_R' : R_tail ≤ R' :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR'_le_R : R' ≤ R :=
    le_mul_of_one_le_left (zero_le_one.trans h1_le_R') (one_le_pow₀ (by norm_num))
  have h1_le_R : 1 ≤ R := h1_le_R'.trans hR'_le_R
  have hR₀_le_R : R₀ ≤ R := hR₀_le_R'.trans hR'_le_R
  have hRbad_le_R : R_bad ≤ R := hRbad_le_R'.trans hR'_le_R
  have hR'_pos : 0 < R' := zero_lt_one.trans_le h1_le_R'
  refine ⟨R, max_le h1_le_R hR₀_le_R, ?_⟩
  let P := {a : ↥(S \ {0}) // a.1 ∈ meromorphicPolesLE f μ ∧ 2 * R < ‖(a : ℂ)‖}
  have : Countable P := by
    have : Countable ↥(S \ {0}) :=
      ((countable_meromorphicPoles f).mono hS_sub |>.mono sdiff_subset).to_subtype
    exact Subtype.countable
  let val : P → ℂ := fun p ↦ p.1.1
  have hP_le : ∀ p : P, val p ∈ meromorphicPolesLE f μ := fun p ↦ p.2.1
  have hP_ne0 : ∀ p : P, val p ≠ 0 := fun p ↦ p.1.2.2
  have hP_R' : ∀ p : P, R' < ‖val p‖ := fun p ↦ by
    have hp2 : 2 * R < ‖val p‖ := p.2.2
    linarith
  have hP_ge2 : ∀ p : P, 2 ≤ ‖val p‖ := fun p ↦ by
    have hp2 : 2 * R < ‖val p‖ := p.2.2
    linarith
  have hP_ext' : ∀ b : P, poleTract f (val b) R' ⊆ {w : ℂ | R' < ‖w‖} := fun b w hw ↦ by
    have hhalf :=
      half_norm_le_of_mem_poleTract hfB hR₀ hS_cl hμ h32_le_R' (hP_le b) (hP_ne0 b) hw
    have hb2 : 2 * R < ‖val b‖ := b.2.2
    calc R' ≤ R := hR'_le_R
      _ < 1 / 2 * ‖val b‖ := by linarith
      _ ≤ ‖w‖ := hhalf
  have hP_ex : ∀ a : ℂ, a ∈ S → a ∈ meromorphicPolesLE f μ → a ≠ 0 → 2 * R < ‖a‖ →
      ∃ p : P, val p = a := fun a haS ha_le ha0 h2R ↦ ⟨⟨⟨a, haS, ha0⟩, ha_le, h2R⟩, rfl⟩
  have hP_2mR₀ : ∀ p : P, (2 : ℝ) ^ poleMultiplicity f (val p) * R₀ ≤ R' := fun p ↦ by
    have hpow : (2 : ℝ) ^ poleMultiplicity f (val p) ≤ (32 : ℝ) ^ μ :=
      (pow_le_pow_right₀ (by norm_num) (mem_meromorphicPolesLE_iff.mp p.2.1).2).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) μ)
    exact (mul_le_mul hpow (le_zeroAvoidanceThreshold f R₀) hR₀.le (by positivity)).trans h32_le_R'
  have hbranches : ∀ a b : P, ∃ g : Fin (poleMultiplicity f (val a)) → ℂ → ℂ,
      (∀ r, AnalyticOnNhd ℂ (g r) (poleTract f (val b) R')) ∧
      (∀ r, MapsTo (g r) (poleTract f (val b) R') (poleTract f (val a) R')) ∧
      (∀ r, ∀ w ∈ poleTract f (val b) R', meroEval f (g r w) = w) ∧
      (poleTract f (val a) R' ∩ meroEval f ⁻¹' (poleTract f (val b) R') =
        ⋃ r, g r '' poleTract f (val b) R') := fun a b ↦ by
    have ha_pole : val a ∈ meromorphicPoles f :=
      mem_meromorphicPoles_iff.mpr (mem_meromorphicPolesLE_iff.mp a.2.1).1
    have hb_pole : val b ∈ meromorphicPoles f :=
      mem_meromorphicPoles_iff.mpr (mem_meromorphicPolesLE_iff.mp b.2.1).1
    obtain ⟨gs, hgs, -, hcov, -⟩ :=
      exists_poleTract_inverse_branches hfB hR₀ hS_cl ha_pole hR₀_le_R'
        (isOpen_poleTract hfB.meromorphicOn (val b) R')
        (isSimplyConnected_poleTract hfB hR₀ hS_cl hb_pole hR₀_le_R') (hP_ext' b)
    exact ⟨gs, fun r ↦ (hgs r).1, fun r ↦ (hgs r).2.2.1.mono_right sdiff_subset,
      fun r ↦ (hgs r).2.2.2, hcov⟩
  choose branch hbr_an hbr_maps hbr_inv hbr_cov using hbranches
  let idx : ∀ a : P, Fin μ → Fin (poleMultiplicity f (val a)) := fun a r ↦
    ⟨min r.1 (poleMultiplicity f (val a) - 1),
      (min_le_right _ _).trans_lt
        (Nat.sub_lt (mem_meromorphicPolesLE_iff.mp a.2.1).1 zero_lt_one)⟩
  have hidx_surj : ∀ a : P, Function.Surjective (idx a) := fun a k ↦ by
    have hk_lt : (k : ℕ) < poleMultiplicity f (val a) := k.isLt
    refine ⟨⟨k.1, hk_lt.trans_le (mem_meromorphicPolesLE_iff.mp a.2.1).2⟩, Fin.ext ?_⟩
    simp [idx]; omega
  let step : P → P → Fin μ → ℂ → ℂ := fun a b r ↦ branch a b (idx a r)
  have hstep_surj : ∀ a b : P,
      ∀ z ∈ poleTract f (val a) R' ∩ meroEval f ⁻¹' (poleTract f (val b) R'),
        ∃ r, step a b r (meroEval f z) = z := fun a b z hz ↦ by
    rw [hbr_cov a b] at hz
    obtain ⟨k, w, hw, hweq⟩ := mem_iUnion.mp hz
    obtain ⟨r, hr⟩ := hidx_surj a k
    refine ⟨r, ?_⟩
    have hw_eq : w = meroEval f z := by rw [← hweq, hbr_inv a b k w hw]
    dsimp [step]; rw [hr, ← hw_eq, hweq]
  have hcomp_props := upperCompMap_props hfB hR₀ hS_cl hμ h32_le_R' val hP_le hP_ne0 hP_ge2
    hP_ext' (fun a b r ↦ hbr_an a b (idx a r)) (fun a b r ↦ hbr_maps a b (idx a r))
    (fun a b r ↦ hbr_inv a b (idx a r))
  have hcomp_cov := upperCompMap_cover hR'_le_R val hstep_surj
  let Bball : P → Set ℂ := fun a ↦
    Metric.ball (val a) (4 * R ^ (-1 / (poleMultiplicity f (val a) : ℝ)) * poleScale f (val a))
  have hBball_sandwich : ∀ a : P,
      poleTract f (val a) R ⊆ Bball a ∧ Bball a ⊆ poleTract f (val a) R' := fun a ↦
    poleTract_ball_sandwich hfB hR₀ hS_cl hR'_pos hR₀_le_R' (hP_le a) (hP_2mR₀ a)
  have hsum_P : (∑' a : P, ENNReal.ofReal
      ((poleScale f (val a) / ‖val a‖ ^ (1 + 1 / (μ : ℝ))) ^ t)) ≤ ENNReal.ofReal ε := by
    let T : Set ↥(S \ {0}) := {a | a.1 ∈ meromorphicPolesLE f μ ∧ 2 * R < ‖(a : ℂ)‖}
    refine htail_lt (T := T) fun a haT ha_s₀ ↦ ?_
    have ha_sup : ‖(a : ℂ)‖ ≤ R_tail :=
      Finset.single_le_sum (f := fun x : ↥(S \ {0}) ↦ ‖(x : ℂ)‖)
        (fun x _ ↦ norm_nonneg (x : ℂ)) ha_s₀
    have ha_gt : R_tail < ‖(a : ℂ)‖ := by linarith [haT.2, hRtail_le_R', hR'_le_R]
    exact ha_gt.not_ge ha_sup
  have hball_dim : ∀ N : ℕ,
      dimH (poleTractEscapingCore f S R (4 * R) ∩ Metric.closedBall 0 N) ≤ ENNReal.ofReal t :=
    dimH_poleTractEscapingCore_inter_ball_le hfB hR₀ hS_cl hμ h1_le_R h1_le_R' hR'_le_R
      hRbad_le_R h32_le_R' h384_le_R' hbad val hP_le hP_ne0 hP_R' hP_ex
      (compMap := upperCompMap step) (Bball := Bball)
      (fun a ↦ (hBball_sandwich a).1) (fun a ↦ (hBball_sandwich a).2)
      (fun _ ↦ convex_ball _ _) (fun a ↦ diam_poleBall_le h1_le_R (hP_le a))
      (fun _ ↦ isBounded_ball) (fun l seq br ↦ (hcomp_props l seq br).1)
      (fun l seq br ↦ (hcomp_props l seq br).2.1)
      (fun l seq br _ hw ↦ (hcomp_props l seq br).2.2 _ hw)
      hcomp_cov ht_pos rfl hsum_P
  have hcore_eq : poleTractEscapingCore f S R (4 * R) =
      ⋃ N : ℕ, poleTractEscapingCore f S R (4 * R) ∩ Metric.closedBall 0 N := by
    ext z
    simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
    have hz_univ : z ∈ ⋃ N : ℕ, Metric.closedBall (0 : ℂ) N := by
      rw [Metric.iUnion_closedBall_nat]; exact mem_univ z
    obtain ⟨N, hN⟩ := mem_iUnion.mp hz_univ
    exact ⟨N, hz, hN⟩
  rw [hcore_eq, dimH_iUnion]
  exact iSup_le hball_dim

end CoveringBound

/-! ### Section 3: Localized Section 6 Upper Bound -/

section LocalizedUpperBound

/-- **Localized pole-tract upper bound (`main.tex`, Section 6).** Let `f ∈ B`,
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), `S ⊆ meromorphicPoles f`,
`1 ≤ μ`, `{a ∈ S | μ < poleMultiplicity f a}.Finite`, and `R ≥ R₀`. Then
`dimH (meromorphicOrbitInSet f (poleTractUnion f S R)) ≤
ENNReal.ofReal (poleSeriesCriticalExponentOn f S μ)`. -/
theorem dimH_meromorphicOrbitInSet_poleTractUnion_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) {S : Set ℂ}
    (hS_sub : S ⊆ meromorphicPoles f) {μ : ℕ} (hμ : 1 ≤ μ)
    (hfin : {a ∈ S | μ < poleMultiplicity f a}.Finite) {R : ℝ} (hR : R₀ ≤ R) :
    dimH (meromorphicOrbitInSet f (poleTractUnion f S R)) ≤
      ENNReal.ofReal (poleSeriesCriticalExponentOn f S μ) := by
  by_cases hS_inf : S.Infinite
  · have hS_ne : (meromorphicPoles f).Nonempty :=
      let ⟨a, ha⟩ := hS_inf.nonempty
      ⟨a, hS_sub ha⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
    have hcrit_nn : 0 ≤ poleSeriesCriticalExponentOn f S μ :=
      (poleSeriesCriticalExponentOn_mem_Icc hfB hS_sub hS_inf hμ).1
    let t : ℝ := poleSeriesCriticalExponentOn f S μ + (ε : ℝ)
    have ht_gt : poleSeriesCriticalExponentOn f S μ < t := by
      dsimp [t]
      linarith [NNReal.coe_pos.mpr hε]
    obtain ⟨R₁, hR₁_le, hcore_dim⟩ :=
      dimH_poleTractEscapingCore_le hfB hR₀ hS_cl hS_sub hS_inf hμ hfin ht_gt
    have hR₀_le_R₁ : R₀ ≤ R₁ := (le_max_right 1 R₀).trans hR₁_le
    rw [meromorphicOrbitInSet_poleTractUnion_eq hfB hR₀ hS_cl hS_sub hR,
      ← meromorphicOrbitInSet_poleTractUnion_eq hfB hR₀ hS_cl hS_sub hR₀_le_R₁]
    have hcov : meromorphicOrbitInSet f (poleTractUnion f S R₁) ⊆
        ⋃ k : ℕ, {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
          (meroEval f)^[k] z ∈ poleTractEscapingCore f S R₁ (4 * R₁)} := by
      intro z hz
      obtain ⟨hesc, N, _, hN⟩ := mem_meromorphicOrbitInSet_iff.mp hz
      obtain ⟨horb, htend⟩ := mem_meromorphicEscapingSet_iff.mp hesc
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend (Filter.Ioi_mem_atTop (4 * R₁)))
      let k : ℕ := max N N₁
      refine mem_iUnion.mpr ⟨k, horb, ?_⟩
      refine mem_poleTractEscapingCore_iff.mpr
        ⟨hasInfiniteMeromorphicOrbit_iterate horb k, fun m ↦ ?_⟩
      rw [← Function.iterate_add_apply]
      refine ⟨hN (m + k) (by omega), ?_⟩
      exact Set.mem_Ioi.mp (hN₁ (m + k) (by omega))
    have hdim_le_t :
        dimH (meromorphicOrbitInSet f (poleTractUnion f S R₁)) ≤ ENNReal.ofReal t := by
      calc dimH (meromorphicOrbitInSet f (poleTractUnion f S R₁))
          ≤ dimH (⋃ k : ℕ, {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
              (meroEval f)^[k] z ∈ poleTractEscapingCore f S R₁ (4 * R₁)}) :=
            dimH_mono hcov
        _ = ⨆ k : ℕ, dimH {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
              (meroEval f)^[k] z ∈ poleTractEscapingCore f S R₁ (4 * R₁)} := dimH_iUnion _
        _ ≤ dimH (poleTractEscapingCore f S R₁ (4 * R₁)) :=
            iSup_le fun k ↦ dimH_preimage_iterate_meroEval_le hfB.meromorphicOn hS_ne _ k
        _ ≤ ENNReal.ofReal t := hcore_dim
    have ht_eq : ENNReal.ofReal t =
        ENNReal.ofReal (poleSeriesCriticalExponentOn f S μ) + (ε : ℝ≥0∞) := by
      dsimp [t]
      rw [ENNReal.ofReal_add hcrit_nn (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
    exact ht_eq ▸ hdim_le_t
  · have hfinS : S.Finite := Set.not_infinite.mp hS_inf
    have hbdd : Bornology.IsBounded (poleTractUnion f S R) := by
      rw [poleTractUnion_def]
      exact (Bornology.isBounded_biUnion hfinS).mpr fun a ha ↦
        isBounded_poleTract hfB hR₀ hS_cl (hS_sub ha) hR
    obtain ⟨B, hB⟩ := hbdd.subset_ball (0 : ℂ)
    have hempty : meromorphicOrbitInSet f (poleTractUnion f S R) = ∅ := by
      ext z
      simp only [mem_meromorphicOrbitInSet_iff, mem_empty_iff_false, iff_false, not_and,
        not_exists]
      intro hesc N _ hN
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
        ((mem_meromorphicEscapingSet_iff.mp hesc).2 (Filter.Ici_mem_atTop B))
      let k := max N n
      have hmem := hB (hN k (le_max_left N n))
      rw [mem_ball_zero_iff] at hmem
      exact hmem.not_ge (hn k (le_max_right N n))
    simp [hempty]

/-- **Localized upper bound for `escapingThroughPoles` (`main.tex`, Theorem 6.1 upper half).**
For every `f ∈ B`, `closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀` (`R₀ > 0`), `M : ℕ`,
and `R ≥ R₀`,
`dimH (escapingThroughPoles f M R) ≤ ENNReal.ofReal (poleSeriesCriticalExponentLE f M)`. -/
theorem dimH_escapingThroughPoles_le {f : ℂ → ℂ} (hfB : InClassB f) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hS_cl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀) (M : ℕ) {R : ℝ}
    (hR : R₀ ≤ R) :
    dimH (escapingThroughPoles f M R) ≤
      ENNReal.ofReal (poleSeriesCriticalExponentLE f M) := by
  by_cases hinf : (meromorphicPolesLE f M).Infinite
  · obtain ⟨hμ_pos, _, hfin, _⟩ := poleMultiplicityLimsupLE_spec hinf
    rw [escapingThroughPoles_def, poleSeriesCriticalExponentLE_def]
    exact dimH_meromorphicOrbitInSet_poleTractUnion_le hfB hR₀ hS_cl
      (meromorphicPolesLE_subset f M) hμ_pos hfin hR
  · have hfin : (meromorphicPolesLE f M).Finite := Set.not_infinite.mp hinf
    rw [escapingThroughPoles_eq_empty_of_finite hfB hR₀ hS_cl hfin hR, dimH_empty]
    exact zero_le

end LocalizedUpperBound

/-! ### Section 4: Proposition 3.4 and Bergweiler–Kotus Corollary -/

section Proposition34

/-- As `R → ∞`, `dimH (meromorphicEventuallyLargeSet f R)` converges to its infimum
`⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R)`. -/
theorem tendsto_dimH_meromorphicEventuallyLargeSet (f : ℂ → ℂ) :
    Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop
      (𝓝 (⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R))) :=
  tendsto_atTop_iInf fun _ _ hR ↦ dimH_mono (antitone_meromorphicEventuallyLargeSet f hR)

/-- The Hausdorff dimension of `meromorphicEscapingSet f` is at most
`⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R)`. -/
theorem dimH_meromorphicEscapingSet_le_iInf_eventuallyLargeSet (f : ℂ → ℂ) :
    dimH (meromorphicEscapingSet f) ≤ ⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R) :=
  le_iInf fun R ↦ dimH_mono (meromorphicEscapingSet_subset_meromorphicEventuallyLargeSet f R)

/-- **Upper-bound inequality of Proposition 3.4 (`\label{prop upper bd}`).** Let `f ∈ B` such that
`∞` is not a meromorphic asymptotic value and `{a ∈ meromorphicPoles f | B < poleMultiplicity f a}`
is finite. Then
`⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R) ≤
ENNReal.ofReal (poleSeriesCriticalExponent f)`. -/
theorem iInf_dimH_meromorphicEventuallyLargeSet_le_criticalExponent {f : ℂ → ℂ} (hfB : InClassB f)
    (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    ⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R) ≤
      ENNReal.ofReal (poleSeriesCriticalExponent f) := by
  obtain ⟨R₀, hR₀, _, hS_cl⟩ := hfB.exists_radius_finiteSingularValues_subset_ball
  by_cases hinf : (meromorphicPoles f).Infinite
  · have hne : (meromorphicPoles f).Nonempty := hinf.nonempty
    have hfin_gt := finite_gt_maxPoleMultiplicityLimsup hinf hB
    have hμ_pos : 1 ≤ maxPoleMultiplicityLimsup f :=
      (one_le_maxPoleMultiplicityLimsup hinf hB).1
    have hcrit_nn : 0 ≤ poleSeriesCriticalExponent f :=
      (poleSeriesCriticalExponent_mem_Icc hfB hinf hB).1
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let t : ℝ := poleSeriesCriticalExponent f + (ε : ℝ)
    have ht_gt : poleSeriesCriticalExponentOn f (meromorphicPoles f)
        (maxPoleMultiplicityLimsup f) < t := by
      dsimp [t]
      rw [← poleSeriesCriticalExponent_def]
      linarith [NNReal.coe_pos.mpr hε]
    obtain ⟨R, hR_le, hcore_dim⟩ := dimH_poleTractEscapingCore_le hfB hR₀ hS_cl Subset.rfl hinf
      hμ_pos hfin_gt ht_gt
    have hR₀_le : R₀ ≤ R := (le_max_right 1 R₀).trans hR_le
    have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left 1 R₀).trans hR_le)
    have hW_eq : meroExteriorPreimage f R = poleTractUnion f (meromorphicPoles f) R := by
      rw [poleTractUnion_def]
      exact meroExteriorPreimage_eq_biUnion_poleTract hfB hno_av hR₀ hS_cl hR₀_le
    have hcov : meromorphicEventuallyLargeSet f (5 * R) ⊆
        ⋃ k : ℕ, {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
          (meroEval f)^[k] z ∈ poleTractEscapingCore f (meromorphicPoles f) R (4 * R)} := by
      intro z hz
      obtain ⟨horb, hliminf⟩ := mem_meromorphicEventuallyLargeSet_iff.mp hz
      have h4_lt_5 : ENNReal.ofReal (4 * R) < ENNReal.ofReal (5 * R) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
      have hev : ∀ᶠ n in atTop, ENNReal.ofReal (4 * R) < (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞) :=
        Filter.eventually_lt_of_lt_liminf (h4_lt_5.trans_le hliminf)
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
      refine mem_iUnion.mpr ⟨k, horb, ?_⟩
      refine mem_poleTractEscapingCore_iff.mpr
        ⟨hasInfiniteMeromorphicOrbit_iterate horb k, fun m ↦ ?_⟩
      rw [← Function.iterate_add_apply]
      have hnorm_gt : ∀ j ≥ k, 4 * R < ‖(meroEval f)^[j] z‖ := fun j hj ↦ by
        have hlt := hk j hj
        have hne_z : (meroEval f)^[j] z ≠ 0 := fun h0 ↦ by
          rw [h0, nnNorm_zero, ENNReal.coe_zero] at hlt
          exact not_lt_zero hlt
        rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hne_z)] at hlt
      have hW_mem : (meroEval f)^[k + m] z ∈ meroExteriorPreimage f R := by
        rw [mem_meroExteriorPreimage_iff]
        right
        have hsucc := hnorm_gt (k + m + 1) (by omega)
        rw [Function.iterate_succ_apply'] at hsucc
        linarith
      rw [← hW_eq]
      exact ⟨by simpa [Nat.add_comm] using hW_mem,
        by simpa [Nat.add_comm] using hnorm_gt (k + m) (by omega)⟩
    have hdim_5R : dimH (meromorphicEventuallyLargeSet f (5 * R)) ≤ ENNReal.ofReal t := by
      calc dimH (meromorphicEventuallyLargeSet f (5 * R))
          ≤ dimH (⋃ k : ℕ, {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
              (meroEval f)^[k] z ∈ poleTractEscapingCore f (meromorphicPoles f) R (4 * R)}) :=
            dimH_mono hcov
        _ = ⨆ k : ℕ, dimH {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
              (meroEval f)^[k] z ∈ poleTractEscapingCore f (meromorphicPoles f) R (4 * R)} :=
            dimH_iUnion _
        _ ≤ dimH (poleTractEscapingCore f (meromorphicPoles f) R (4 * R)) :=
            iSup_le fun k ↦ dimH_preimage_iterate_meroEval_le hfB.meromorphicOn hne _ k
        _ ≤ ENNReal.ofReal t := hcore_dim
    have ht_eq : ENNReal.ofReal t =
        ENNReal.ofReal (poleSeriesCriticalExponent f) + (ε : ℝ≥0∞) := by
      dsimp [t]
      rw [ENNReal.ofReal_add hcrit_nn (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
    exact (iInf_le _ (5 * R)).trans (hdim_5R.trans_eq ht_eq)
  · have hfin : (meromorphicPoles f).Finite := Set.not_infinite.mp hinf
    have hW_eq : meroExteriorPreimage f R₀ = ⋃ a ∈ meromorphicPoles f, poleTract f a R₀ :=
      meroExteriorPreimage_eq_biUnion_poleTract hfB hno_av hR₀ hS_cl le_rfl
    have hW_bdd : Bornology.IsBounded (meroExteriorPreimage f R₀) := by
      rw [hW_eq]
      exact (Bornology.isBounded_biUnion hfin).mpr fun a ha ↦
        isBounded_poleTract hfB hR₀ hS_cl ha le_rfl
    obtain ⟨B₀, hB₀⟩ := hW_bdd.subset_ball (0 : ℂ)
    let R₁ : ℝ := max R₀ B₀ + 1
    have hempty : meromorphicEventuallyLargeSet f R₁ = ∅ := by
      ext z
      simp only [mem_meromorphicEventuallyLargeSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ hliminf
      have hlt : ENNReal.ofReal (max R₀ B₀) < ENNReal.ofReal R₁ :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp [R₁]; linarith)
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
        (Filter.eventually_lt_of_lt_liminf (hlt.trans_le hliminf))
      have hnorm_gt : ∀ j ≥ n, max R₀ B₀ < ‖(meroEval f)^[j] z‖ := fun j hj ↦ by
        have h1 := hn j hj
        have hne_z : (meroEval f)^[j] z ≠ 0 := fun h0 ↦ by
          rw [h0, nnNorm_zero, ENNReal.coe_zero] at h1
          exact not_lt_zero h1
        rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hne_z)] at h1
      have hW_mem : (meroEval f)^[n] z ∈ meroExteriorPreimage f R₀ := by
        rw [mem_meroExteriorPreimage_iff]
        right
        have hsucc := hnorm_gt (n + 1) (Nat.le_succ n)
        rw [Function.iterate_succ_apply'] at hsucc
        linarith [le_max_left R₀ B₀]
      have hball := hB₀ hW_mem
      rw [mem_ball_zero_iff] at hball
      exact hball.not_ge (le_trans (le_max_right R₀ B₀) (hnorm_gt n le_rfl).le)
    exact (iInf_le _ R₁).trans (by rw [hempty, dimH_empty]; exact zero_le)

/-- **Mayer–Urbański Proposition 3.4 (`\label{prop upper bd}`), cofinite multiplicity form.**
If `f ∈ B`, `∞` is not an asymptotic value of `f`, and
`{a ∈ meromorphicPoles f | B < poleMultiplicity f a}` is finite, then
`dimH (meromorphicEventuallyLargeSet f R)` converges as `R → ∞` to a limit `L` satisfying
`dimH (meromorphicEscapingSet f) ≤ L ≤ ENNReal.ofReal (poleSeriesCriticalExponent f)`. -/
theorem proposition3_4 {f : ℂ → ℂ} (hfB : InClassB f)
    (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    ∃ L : ℝ≥0∞,
      Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop (𝓝 L) ∧
      dimH (meromorphicEscapingSet f) ≤ L ∧
      L ≤ ENNReal.ofReal (poleSeriesCriticalExponent f) :=
  ⟨⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R),
    tendsto_dimH_meromorphicEventuallyLargeSet f,
    dimH_meromorphicEscapingSet_le_iInf_eventuallyLargeSet f,
    iInf_dimH_meromorphicEventuallyLargeSet_le_criticalExponent hfB hno_av hB⟩

/-- **Mayer–Urbański Proposition 3.4 (`\label{prop upper bd}`), uniform multiplicity form.** -/
theorem proposition3_4_uniform {f : ℂ → ℂ} (hfB : InClassB f)
    (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B) :
    ∃ L : ℝ≥0∞,
      Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop (𝓝 L) ∧
      dimH (meromorphicEscapingSet f) ≤ L ∧
      L ≤ ENNReal.ofReal (poleSeriesCriticalExponent f) :=
  proposition3_4 hfB hno_av (finite_gt_of_forall_poleMultiplicity_le hB)

/-- **Bergweiler–Kotus theorem (`Theorem 1.1`, `(1.5)–(1.6)` in `\label{BK theo}`).** If `f ∈ B` is
transcendental of finite Nevanlinna order with `∞` not an asymptotic value and cofinitely bounded
pole multiplicities, then `dimH (meromorphicEventuallyLargeSet f R)` tends as `R → ∞` to a limit
`L` satisfying both `dimH (meromorphicEscapingSet f) ≤ L` and
`L ≤ ENNReal.ofReal (2 * M * ρ / (2 + M * ρ))` where `M = maxPoleMultiplicityLimsup f` and
`ρ = (ValueDistribution.nevanlinnaOrder f).toReal`. -/
theorem bergweilerKotus_upper_bound {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f) (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ))
    {B : ℕ} (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    ∃ L : ℝ≥0∞,
      Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop (𝓝 L) ∧
      dimH (meromorphicEscapingSet f) ≤ L ∧
      L ≤ ENNReal.ofReal
        (2 * (maxPoleMultiplicityLimsup f : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal /
          (2 + (maxPoleMultiplicityLimsup f : ℝ) *
            (ValueDistribution.nevanlinnaOrder f).toReal)) :=
  ⟨⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R),
    tendsto_dimH_meromorphicEventuallyLargeSet f,
    dimH_meromorphicEscapingSet_le_iInf_eventuallyLargeSet f,
    (iInf_dimH_meromorphicEventuallyLargeSet_le_criticalExponent hfB hno_av hB).trans
      (ENNReal.ofReal_le_ofReal
        (poleSeriesCriticalExponent_le_of_not_asymptoticValue_infty_finiteOrder
          hf_tr hfB hno_av hB hf_ord))⟩

/-- **Bergweiler–Kotus upper bound (`Theorem 1.1`, `(1.5)`).** If `f ∈ B` is transcendental of
finite Nevanlinna order with `∞` not an asymptotic value and cofinitely bounded pole
multiplicities, then
`dimH (meromorphicEscapingSet f) ≤ ENNReal.ofReal (2 * M * ρ / (2 + M * ρ))` where
`M = maxPoleMultiplicityLimsup f` and `ρ = (ValueDistribution.nevanlinnaOrder f).toReal`. -/
theorem dimH_meromorphicEscapingSet_le_bergweilerKotus {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f) (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ))
    {B : ℕ} (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    dimH (meromorphicEscapingSet f) ≤
      ENNReal.ofReal
        (2 * (maxPoleMultiplicityLimsup f : ℝ) * (ValueDistribution.nevanlinnaOrder f).toReal /
          (2 + (maxPoleMultiplicityLimsup f : ℝ) *
            (ValueDistribution.nevanlinnaOrder f).toReal)) := by
  obtain ⟨_, _, hI, hL⟩ := bergweilerKotus_upper_bound hf_tr hf_ord hfB hno_av hB
  exact hI.trans hL

end Proposition34

end Papers.arxiv_2103_02254
