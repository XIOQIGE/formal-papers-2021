module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.Distances
public import «Papers».arxiv_2110_15539.EpidemicRelaxation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Calculus.MeanValue
import «Papers».arxiv_2110_15539.ClusterEstimates

/-!
# Positive Uniform Lower Bounds for Pairwise Relative Distances

Formalizes Section 5.1 (`\label{sec:5.1}`, Lemmas `\ref{L5.2}` and `\ref{L5.3}`, and Part 1 of
Theorem `\ref{T5.1}`) of Ha, Park, and Yang (`arXiv:2110.15539v1`), together with sharpness when
`κ₃ = 0` in Lemma 5.2 (`counterexample_lemma_5_2_zero_kappa3`).

## Main declarations

- `Papers.arxiv_2110_15539.maxDistLowerBound`, `Papers.arxiv_2110_15539.maxDistLowerBound_def`,
  `Papers.arxiv_2110_15539.maxDistLowerBound_of_pos`,
  `Papers.arxiv_2110_15539.maxDistLowerBound_pos`
- `Papers.arxiv_2110_15539.hasDerivAt_pairDistSq_maxDist`,
  `Papers.arxiv_2110_15539.lemma_5_1_maxDist_deriv`
- `Papers.arxiv_2110_15539.lemma_5_2_maxDist_lower_uniform`,
  `Papers.arxiv_2110_15539.lemma_5_2_maxDist_lower`,
  `Papers.arxiv_2110_15539.counterexample_lemma_5_2_zero_kappa3`
- `Papers.arxiv_2110_15539.lemma_5_3_backward_prop_uniform`,
  `Papers.arxiv_2110_15539.lemma_5_3_backward_prop`
- `Papers.arxiv_2110_15539.theorem_5_1_lower_uniform`,
  `Papers.arxiv_2110_15539.theorem_5_1_lower`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

private abbrev Cfg (N d : ℕ) := Fin N → EuclideanSpace ℝ (Fin d)

private lemma exists_freq_mem {α β : Type*} {l : Filter β} (S : Finset α)
    {P : α → β → Prop} (h : ∃ᶠ x in l, ∃ a ∈ S, P a x) : ∃ a ∈ S, ∃ᶠ x in l, P a x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, false_and, exists_false, frequently_false] at h
  | insert a S _ ih =>
      have hor : (∃ᶠ x in l, P a x) ∨ ∃ᶠ x in l, ∃ b ∈ S, P b x := by
        rw [← Filter.frequently_or_distrib]; exact h.mono fun x ⟨b, hb, hbx⟩ ↦
          (Finset.mem_insert.mp hb).elim (fun e ↦ Or.inl (e ▸ hbx)) (fun m ↦ Or.inr ⟨b, m, hbx⟩)
      exact hor.elim (⟨a, Finset.mem_insert_self a S, ·⟩) fun hex ↦
        let ⟨b, hbS, hpb⟩ := ih hex; ⟨b, Finset.mem_insert_of_mem hbS, hpb⟩

private lemma exists_lt_Ioo {f : ℝ → ℝ} {T B t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (ht₀_pos : 0 < t₀)
    (hf : ContinuousOn f (Icc 0 T)) (hlt : f t₀ < B) : ∃ t₂ ∈ Ioo 0 T, f t₂ < B := by
  rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt
  · obtain ⟨t₂, h1, h2⟩ := (((hf t₀ ht₀).mono_of_mem_nhdsWithin (mem_of_superset
      (Ioo_mem_nhdsLT ht₀_pos) Ioo_subset_Icc_self)).eventually (Iio_mem_nhds hlt) |>.and
      (Ioo_mem_nhdsLT ht₀_pos)).exists; exact ⟨t₂, h2, h1⟩
  · exact ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, hlt⟩

private lemma le_finset_sup'_of_deriv_nonneg {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f f' : ι → ℝ → ℝ} {T B : ℝ} (hf_cont : ∀ α ∈ S, ContinuousOn (f α) (Icc 0 T))
    (hG_cont : ContinuousOn (fun s ↦ S.sup' hS (fun α ↦ f α s)) (Icc 0 T))
    (hB0 : B ≤ S.sup' hS (fun α ↦ f α 0))
    (hf_deriv : ∀ s ∈ Ioo 0 T, ∀ α ∈ S, f α s = S.sup' hS (fun β ↦ f β s) → f α s < B →
      HasDerivAt (f α) (f' α s) s ∧ 0 ≤ f' α s) :
    ∀ t ∈ Icc 0 T, B ≤ S.sup' hS (fun α ↦ f α t) := by
  let G : ℝ → ℝ := fun s ↦ S.sup' hS (fun α ↦ f α s)
  intro t₀ ht₀; by_contra hlt₀; have hGt₀ : G t₀ < B := not_le.mp hlt₀
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by subst h0; linarith
  obtain ⟨t₂, ht₂_ioo, hGt₂⟩ := exists_lt_Ioo ht₀ ht₀_pos hG_cont hGt₀
  let t₁ := sSup {s ∈ Icc 0 t₂ | B ≤ G s}
  have ht₁_mem : t₁ ∈ {s ∈ Icc 0 t₂ | B ≤ G s} := ((hG_cont.mono (Icc_subset_Icc_right
    ht₂_ioo.2.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
    ⟨0, ⟨le_rfl, ht₂_ioo.1.le⟩, hB0⟩ ⟨t₂, fun _ hs ↦ hs.1.2⟩
  have ht₁_lt : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun h ↦ by
    have := ht₁_mem.2; rw [h] at this; linarith
  let η : ℝ := (B - G t₂) / (2 * (t₂ - t₁))
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hGt₂) (mul_pos two_pos (sub_pos.mpr ht₁_lt))
  let g : ℝ → ℝ := fun s ↦ G s + η * (s - t₁)
  obtain ⟨s_star, hs_icc, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨t₁, le_rfl, ht₁_lt.le⟩
    ((hG_cont.mono (Icc_subset_Icc ht₁_mem.1.1 ht₂_ioo.2.le)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hgt₂_lt : g t₂ < B := by
    have hne : t₂ - t₁ ≠ 0 := (sub_pos.mpr ht₁_lt).ne'
    have heq : g t₂ = (B + G t₂) / 2 := by dsimp only [g, η]; field_simp [hne]; ring
    linarith
  have hgs_lt : g s_star < B := (hs_min ⟨ht₁_lt.le, le_rfl⟩).trans_lt hgt₂_lt
  have ht₁_lt_s : t₁ < s_star := lt_of_le_of_ne hs_icc.1 fun heq ↦ by
    have hgt₁ : B ≤ g t₁ := by dsimp only [g]; simp [ht₁_mem.2]
    rw [← heq] at hgs_lt; linarith
  have hs_ioo : s_star ∈ Ioo 0 T := ⟨ht₁_mem.1.1.trans_lt ht₁_lt_s, hs_icc.2.trans_lt ht₂_ioo.2⟩
  have hGs_lt : G s_star < B := by
    dsimp only [g] at hgs_lt; linarith [mul_nonneg hη_pos.le (sub_nonneg.mpr hs_icc.1)]
  obtain ⟨α, hα, hfreq⟩ := exists_freq_mem (l := 𝓝[<] s_star) S
    (Eventually.of_forall fun s ↦ Finset.exists_mem_eq_sup' hS (fun β ↦ f β s)).frequently
  have hsub_icc : Icc 0 T ∈ 𝓝[<] s_star := mem_of_superset (Ioo_mem_nhdsLT hs_ioo.1)
    fun s (hs : s ∈ Ioo 0 s_star) ↦ ⟨hs.1.le, hs.2.le.trans hs_ioo.2.le⟩
  have hf_eq_G : f α s_star = G s_star := (tendsto_nhds_unique_of_frequently_eq
    ((hG_cont s_star ⟨hs_ioo.1.le, hs_ioo.2.le⟩).mono_of_mem_nhdsWithin hsub_icc)
    ((hf_cont α hα s_star ⟨hs_ioo.1.le, hs_ioo.2.le⟩).mono_of_mem_nhdsWithin hsub_icc) hfreq).symm
  obtain ⟨hd_α, hf'_nn⟩ := hf_deriv s_star hs_ioo α hα hf_eq_G (hf_eq_G ▸ hGs_lt)
  let h : ℝ → ℝ := fun s ↦ f α s + η * (s - t₁)
  have hd_h : HasDerivAt h (f' α s_star + η) s_star :=
    (hd_α.add (((hasDerivAt_id s_star).sub_const t₁).const_mul η)).congr_deriv (by ring)
  have hev_pos : ∀ᶠ s in 𝓝[<] s_star, 0 < slope h s_star s := ((hasDerivAt_iff_tendsto_slope.mp
    hd_h).mono_left (nhdsWithin_mono s_star fun _ (hs : _ ∈ Iio s_star) ↦
    ne_of_lt hs)).eventually (Ioi_mem_nhds (by linarith))
  have hfreq_np : ∃ᶠ s in 𝓝[<] s_star, slope h s_star s ≤ 0 :=
    (hfreq.and_eventually (Ioo_mem_nhdsLT ht₁_lt_s)).mono fun s ⟨hGs_eq, hs_mem⟩ ↦ by
      have hhs_ge : h s_star ≤ h s := by
        dsimp only [h]; rw [hf_eq_G, ← hGs_eq]
        exact hs_min ⟨hs_mem.1.le, hs_mem.2.le.trans hs_icc.2⟩
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhs_ge) (sub_nonpos.mpr hs_mem.2.le)
  obtain ⟨_, hle, hgt⟩ := (hfreq_np.and_eventually hev_pos).exists; linarith

private lemma rpow_one_div_pow {a q : ℝ} (ha : 0 ≤ a) (hq : q ≠ 0) : (a ^ (1 / q)) ^ q = a := by
  rw [← Real.rpow_mul ha, one_div_mul_cancel hq, Real.rpow_one]

private lemma rpow_neg_mul_R_le {d_ik M R q : ℝ} (hR : 0 < R) (hM : 0 < M) (hq : 1 ≤ q)
    (hd : M * R ≤ d_ik) : d_ik ^ (-q) * (R * d_ik) ≤ M ^ (1 - q) * R ^ (2 - q) := by
  have hd_pos : 0 < d_ik := (mul_pos hM hR).trans_le hd
  have h1 : d_ik ^ (-q) * (R * d_ik) = R * d_ik ^ (1 - q) := by
    rw [show d_ik ^ (-q) * (R * d_ik) = R * (d_ik ^ (-q) * d_ik ^ (1 : ℝ)) by
      rw [Real.rpow_one]; ring, ← Real.rpow_add hd_pos]; congr 2; ring
  have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hM hR) hd (sub_nonpos.mpr hq)
  rw [Real.mul_rpow hM.le hR.le] at h2; rw [h1]
  refine (mul_le_mul_of_nonneg_left h2 hR.le).trans_eq ?_
  rw [show R * (M ^ (1 - q) * R ^ (1 - q)) = M ^ (1 - q) * (R ^ (1 : ℝ) * R ^ (1 - q)) by
    rw [Real.rpow_one]; ring, ← Real.rpow_add hR]; congr 2; ring

private lemma norm_sub_pos_of_nc {N d : ℕ} {x : Cfg N d} (hx : IsNoncollisional x)
    {i j : Fin N} (hij : i ≠ j) : 0 < ‖x i - x j‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (isNoncollisional_iff.mp hx i j hij))

/-! ### Lemma 5.1 (`\label{L5.2}` #1): Differential Inequality for Maximal Distance -/

private lemma inner_le_zero_of_maxDist {N d : ℕ} {x : Cfg N d} {i j : Fin N} (k : Fin N)
    (hmax : ‖x i - x j‖ = maxDist x) : ⟪x i - x j, x k - x i⟫ ≤ 0 := by
  rw [show x k - x i = (x k - x j) - (x i - x j) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq, hmax]
  have hcs : ⟪x i - x j, x k - x j⟫ ≤ maxDist x * maxDist x := (real_inner_le_norm _ _).trans <|
    by rw [hmax]; exact mul_le_mul_of_nonneg_left (norm_le_maxDist x k j) (maxDist_nonneg x)
  linarith [show maxDist x * maxDist x = maxDist x ^ 2 by ring]

private noncomputable def maxDistCrossSum {N d : ℕ} (P : FlockInteraction N) (x : Cfg N d)
    (i j : Fin N) : ℝ :=
  ∑ k ∈ (Finset.univ.erase i).erase j, (⟪x i - x j, x k - x i⟫ / ‖x k - x i‖ ^ P.α) *
    (P.κ₂ * P.Ma - P.κ₃ * P.ε_r / ‖x k - x i‖ ^ (P.β - P.α))

private lemma maxDistCrossSum_swap {N d : ℕ} (P : FlockInteraction N) (x : Cfg N d) (i j : Fin N) :
    maxDistCrossSum P x j i = ∑ k ∈ (Finset.univ.erase i).erase j,
      (⟪x i - x j, x j - x k⟫ / ‖x k - x j‖ ^ P.α) *
        (P.κ₂ * P.Ma - P.κ₃ * P.ε_r / ‖x k - x j‖ ^ (P.β - P.α)) := by
  dsimp only [maxDistCrossSum]; rw [Finset.erase_right_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show x j - x i = -(x i - x j) by abel, show x j - x k = -(x k - x j) by abel,
      inner_neg_left, inner_neg_right]

private noncomputable def pairWeight {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Cfg N d) (i k : Fin N) : ℝ :=
  if i = k then 0 else (P.κ₂ / (N : ℝ)) * attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α) -
    (P.κ₃ / (N : ℝ)) * repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β)

private lemma pairWeight_symm {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Cfg N d) (i k : Fin N) : pairWeight P W x i k = pairWeight P W x k i := by
  by_cases hik : i = k
  · subst hik; rfl
  · simp only [pairWeight, hik, Ne.symm hik, ↓reduceIte, attrWeight_comm, repWeight_comm,
      norm_sub_rev]

private lemma posDeriv_eq_sum_pairWeight {N d : ℕ} (P : FlockInteraction N)
    (W : Fin N → SIRCompartment) (x : Cfg N d) (i : Fin N) :
    posDeriv P W x i = ∑ k : Fin N, pairWeight P W x i k • (x k - x i) := by
  rw [posDeriv_eq_sub, ← Finset.add_sum_erase Finset.univ
    (fun k ↦ pairWeight P W x i k • (x k - x i)) (Finset.mem_univ i)]
  simp only [pairWeight, ↓reduceIte, zero_smul, zero_add, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte, sub_smul, smul_smul]; congr 2 <;> ring

private lemma pairWeight_le {N d : ℕ} (P : FlockInteraction N) {W : Fin N → SIRCompartment}
    {x : Cfg N d} (hW : ∀ m, W m ∈ epidemicSimplex) {i k : Fin N} (hik : i ≠ k) :
    pairWeight P W x i k ≤ (P.κ₂ * P.Ma * ‖x k - x i‖ ^ (-P.α) -
      P.κ₃ * P.ε_r * ‖x k - x i‖ ^ (-P.β)) / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (P.Ma_def ▸ (attrWeight_mem_Icc (hW i) (hW k)).2) P.hκ₂)
    (Real.rpow_nonneg (norm_nonneg (x k - x i)) (-P.α))
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (repWeight_mem_Icc (ε_r := P.ε_r) (hW i) (hW k)).1 P.hκ₃)
    (Real.rpow_nonneg (norm_nonneg (x k - x i)) (-P.β))
  simp only [pairWeight, hik, ↓reduceIte]
  rw [show (P.κ₂ / ↑N) * attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α) -
      (P.κ₃ / ↑N) * repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β) =
      (P.κ₂ * attrWeight P.ε_a (W i) (W k) * ‖x k - x i‖ ^ (-P.α) -
        P.κ₃ * repWeight P.ε_r (W i) (W k) * ‖x k - x i‖ ^ (-P.β)) / ↑N by ring]
  exact div_le_div_of_nonneg_right (sub_le_sub ha hr) hN_pos.le

private lemma inner_posDeriv_maxDist_ge {N d : ℕ} (P : FlockInteraction N)
    {W : Fin N → SIRCompartment} {x : Cfg N d} (hW : ∀ k, W k ∈ epidemicSimplex)
    (hx : IsNoncollisional x) {i j : Fin N} (hij : i ≠ j) (hmax : ‖x i - x j‖ = maxDist x) :
    -(2 * P.κ₂ * P.Ma / ((N : ℝ) * maxDist x ^ (P.α - 2))) +
      2 * P.κ₃ * P.ε_r / ((N : ℝ) * maxDist x ^ (P.β - 2)) +
      (2 / (N : ℝ)) * maxDistCrossSum P x i j ≤ 2 * ⟪x i - x j, posDeriv P W x i⟫ := by
  have hD_pos : 0 < maxDist x := hmax ▸ norm_sub_pos_of_nc hx hij; set D := maxDist x
  rw [posDeriv_eq_sum_pairWeight, inner_sum]; simp_rw [inner_smul_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hii : pairWeight P W x i i * ⟪x i - x j, x i - x i⟫ = 0 := by simp [pairWeight]
  rw [hii, zero_add, mul_add]
  have hI21 : -(2 * P.κ₂ * P.Ma / ((N : ℝ) * D ^ (P.α - 2))) +
      2 * P.κ₃ * P.ε_r / ((N : ℝ) * D ^ (P.β - 2)) ≤
      2 * (pairWeight P W x i j * ⟪x i - x j, x j - x i⟫) := by
    have hpw := pairWeight_le P hW hij (x := x); rw [norm_sub_rev, hmax] at hpw
    have hrp : ∀ p : ℝ, D ^ (-p) * D ^ 2 = (D ^ (p - 2))⁻¹ := fun p ↦ by
      rw [← Real.rpow_natCast D 2, ← Real.rpow_add hD_pos, ← Real.rpow_neg hD_pos.le]; congr 1; ring
    have hij_ip : ⟪x i - x j, x j - x i⟫ = -(D ^ 2) := by
      rw [show x j - x i = -(x i - x j) by abel, inner_neg_right, real_inner_self_eq_norm_sq, hmax]
    rw [hij_ip, show 2 * (pairWeight P W x i j * -(D ^ 2)) =
      -(2 * (pairWeight P W x i j * D ^ 2)) by ring]
    refine (le_of_eq ?_).trans (neg_le_neg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpw (sq_nonneg D)) zero_le_two))
    rw [show -((2 : ℝ) * ((P.κ₂ * P.Ma * D ^ (-P.α) - P.κ₃ * P.ε_r * D ^ (-P.β)) / ↑N * D ^ 2)) =
        -(2 * P.κ₂ * P.Ma * (D ^ (-P.α) * D ^ 2) / ↑N) +
        2 * P.κ₃ * P.ε_r * (D ^ (-P.β) * D ^ 2) / ↑N by ring, hrp P.α, hrp P.β]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hI22 : (2 / (N : ℝ)) * maxDistCrossSum P x i j ≤
      2 * ∑ k ∈ (Finset.univ.erase i).erase j, pairWeight P W x i k * ⟪x i - x j, x k - x i⟫ := by
    dsimp only [maxDistCrossSum]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hik := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    set r := ‖x k - x i‖; have hr_pos := norm_sub_pos_of_nc hx hik.symm
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right
      (pairWeight_le P hW hik (x := x)) (inner_le_zero_of_maxDist k hmax)) zero_le_two)
    rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hr_pos.le,
      show r ^ P.β = r ^ P.α * r ^ (P.β - P.α) by rw [← Real.rpow_add hr_pos]; congr 1; ring,
      mul_inv]; simp only [div_eq_mul_inv]; ring
  linarith

/-- Pointwise derivative and differential inequality lower bound (`\label{L5.2}` #1) for
`‖x s i - x s j‖ ^ 2` at any time `t` where `(i, j)` (`i ≠ j`) attains `maxDist (x t)`. -/
theorem hasDerivAt_pairDistSq_maxDist {N d : ℕ} {P : FlockInteraction N}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hW : ∀ k, W t k ∈ epidemicSimplex) (hx : IsNoncollisional (x t))
    (hd : ∀ k, HasDerivAt (fun s ↦ x s k) (posDeriv P (W t) (x t) k) t)
    {i j : Fin N} (hij : i ≠ j) (hmax : ‖x t i - x t j‖ = maxDist (x t)) :
    HasDerivAt (fun s ↦ ‖x s i - x s j‖ ^ 2)
      (2 * ⟪x t i - x t j, posDeriv P (W t) (x t) i - posDeriv P (W t) (x t) j⟫) t ∧
      -(4 * P.κ₂ * P.Ma / ((N : ℝ) * maxDist (x t) ^ (P.α - 2))) +
        4 * P.κ₃ * P.ε_r / ((N : ℝ) * maxDist (x t) ^ (P.β - 2)) +
        (2 / (N : ℝ)) * ∑ k ∈ (Finset.univ.erase i).erase j,
          (⟪x t i - x t j, x t k - x t i⟫ / ‖x t k - x t i‖ ^ P.α) *
            (P.κ₂ * P.Ma - P.κ₃ * P.ε_r / ‖x t k - x t i‖ ^ (P.β - P.α)) +
        (2 / (N : ℝ)) * ∑ k ∈ (Finset.univ.erase i).erase j,
          (⟪x t i - x t j, x t j - x t k⟫ / ‖x t k - x t j‖ ^ P.α) *
            (P.κ₂ * P.Ma - P.κ₃ * P.ε_r / ‖x t k - x t j‖ ^ (P.β - P.α)) ≤
        2 * ⟪x t i - x t j, posDeriv P (W t) (x t) i - posDeriv P (W t) (x t) j⟫ := by
  refine ⟨?_, ?_⟩
  · have hinn := ((hd i).sub (hd j)).inner ℝ ((hd i).sub (hd j))
    simp only [real_inner_self_eq_norm_sq, Pi.sub_apply] at hinn
    exact hinn.congr_deriv (by rw [real_inner_comm (posDeriv P (W t) (x t) i -
      posDeriv P (W t) (x t) j) (x t i - x t j), two_mul])
  have h1 := inner_posDeriv_maxDist_ge P hW hx hij hmax
  have h2 := inner_posDeriv_maxDist_ge P hW hx hij.symm (by rw [norm_sub_rev]; exact hmax)
  rw [maxDistCrossSum_swap, show 2 * ⟪x t j - x t i, posDeriv P (W t) (x t) j⟫ =
    -(2 * ⟪x t i - x t j, posDeriv P (W t) (x t) j⟫) by
      rw [show x t j - x t i = -(x t i - x t j) by abel, inner_neg_left]; ring] at h2
  dsimp only [maxDistCrossSum] at h1; rw [inner_sub_right]
  linarith [show 4 * P.κ₂ * P.Ma / ((N : ℝ) * maxDist (x t) ^ (P.α - 2)) =
      2 * (2 * P.κ₂ * P.Ma / ((N : ℝ) * maxDist (x t) ^ (P.α - 2))) by ring,
    show 4 * P.κ₃ * P.ε_r / ((N : ℝ) * maxDist (x t) ^ (P.β - 2)) =
      2 * (2 * P.κ₃ * P.ε_r / ((N : ℝ) * maxDist (x t) ^ (P.β - 2))) by ring]

/-- **Lemma 5.1 (first `\label{L5.2}`, `SIR.tex` lines 884–951)**: Differential inequality lower
bound for `‖x · i - x · j‖ ^ 2` at any `t > 0` attaining `maxDist (x t)`. -/
theorem lemma_5_1_maxDist_deriv {N d : ℕ} {P : FlockInteraction N}
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 < t)
    {i j : Fin N} (hij : i ≠ j) (hmax : ‖x t i - x t j‖ = maxDist (x t)) :
    ∃ d_ij : ℝ, HasDerivAt (fun s ↦ ‖x s i - x s j‖ ^ 2) d_ij t ∧
      -(4 * P.κ₂ * P.Ma / ((N : ℝ) * maxDist (x t) ^ (P.α - 2))) +
        4 * P.κ₃ * P.ε_r / ((N : ℝ) * maxDist (x t) ^ (P.β - 2)) +
        (2 / (N : ℝ)) * ∑ k ∈ (Finset.univ.erase i).erase j,
          (⟪x t i - x t j, x t k - x t i⟫ / ‖x t k - x t i‖ ^ P.α) *
            (P.κ₂ * P.Ma - P.κ₃ * P.ε_r / ‖x t k - x t i‖ ^ (P.β - P.α)) +
        (2 / (N : ℝ)) * ∑ k ∈ (Finset.univ.erase i).erase j,
          (⟪x t i - x t j, x t j - x t k⟫ / ‖x t k - x t j‖ ^ P.α) *
            (P.κ₂ * P.Ma - P.κ₃ * P.ε_r / ‖x t k - x t j‖ ^ (P.β - P.α)) ≤ d_ij := by
  have h := hasDerivAt_pairDistSq_maxDist (fun k ↦ hSol.mem_simplex ht.le k)
    (hSol.noncollisional ht.le) (fun k ↦ hSol.hasDerivAt_x ht k) hij hmax; exact ⟨_, h.1, h.2⟩

/-! ### Lemma 5.2 (`\label{L5.2}` #2): Uniform Positive Lower Bound for `maxDist` -/

/-- Explicit lower bound `δ_𝒬` on `maxDist (x t)` (`\label{L5.2}` #2, `SIR.tex` line 960). -/
noncomputable def maxDistLowerBound {N d : ℕ} (P : FlockInteraction N)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if P.κ₂ = 0 then maxDist x₀
  else min (maxDist x₀) ((P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α)))

lemma maxDistLowerBound_def {N d : ℕ} (P : FlockInteraction N)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : maxDistLowerBound P x₀ = if P.κ₂ = 0 then maxDist x₀
      else min (maxDist x₀) ((P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α))) := by rfl

lemma maxDistLowerBound_of_pos {N d : ℕ} {P : FlockInteraction N} (hκ₂ : 0 < P.κ₂)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : maxDistLowerBound P x₀ =
      min (maxDist x₀) ((P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α))) := by
  simp only [maxDistLowerBound, hκ₂.ne', ↓reduceIte]

lemma maxDistLowerBound_pos {N d : ℕ} {P : FlockInteraction N} (hκ₃ : 0 < P.κ₃)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀) :
    0 < maxDistLowerBound P x₀ := by
  have hmax_pos : 0 < maxDist x₀ := hx₀.trans_le (minDist_le_maxDist x₀)
  by_cases hκ₂ : P.κ₂ = 0
  · simp only [maxDistLowerBound, hκ₂, ↓reduceIte]; exact hmax_pos
  · have hκ₂_pos : 0 < P.κ₂ := lt_of_le_of_ne P.hκ₂ (Ne.symm hκ₂)
    simp only [maxDistLowerBound, hκ₂, ↓reduceIte]; exact lt_min hmax_pos
      (Real.rpow_pos_of_pos (div_pos (mul_pos hκ₃ P.hε_r) (mul_pos hκ₂_pos P.Ma_pos)) _)

/-- Uniform compact-interval version of Lemma 5.2 (`\label{L5.2}` #2) on `[0, T]`. -/
theorem lemma_5_2_maxDist_lower_uniform {N d : ℕ} (P : FlockInteraction N) (hκ₃ : 0 < P.κ₃)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀) {T : ℝ} (_hT : 0 ≤ T)
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx_zero : x 0 = x₀)
    (hW_sim : ∀ t ∈ Icc 0 T, ∀ i, W t i ∈ epidemicSimplex)
    (hx_nc : ∀ t ∈ Icc 0 T, IsNoncollisional (x t)) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) :
    ∀ t ∈ Icc 0 T, maxDistLowerBound P x₀ ≤ maxDist (x t) := by
  have hS : (upperPairs N).Nonempty := upperPairs_nonempty P.hN
  let δ := maxDistLowerBound P x₀; have hδ_pos : 0 < δ := maxDistLowerBound_pos hκ₃ hx₀
  have hδ_le_init : δ ≤ maxDist x₀ := by
    by_cases hκ₂ : P.κ₂ = 0 <;> simp [δ, maxDistLowerBound, hκ₂]
  have hsup_sq : ∀ y : Cfg N d,
      (upperPairs N).sup' hS (fun e ↦ ‖y e.1 - y e.2‖ ^ 2) = maxDist y ^ 2 := fun y ↦ by
    rw [maxDist_eq_sup' P.hN y]
    obtain ⟨e₀, he₀, hmax_eq⟩ := Finset.exists_mem_eq_sup' hS (fun e ↦ ‖y e.1 - y e.2‖)
    exact le_antisymm ((Finset.sup'_le_iff hS _).mpr fun e he ↦ pow_le_pow_left₀ (norm_nonneg _)
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖y q.1 - y q.2‖) he) 2)
      (hmax_eq ▸ Finset.le_sup' (fun e : Fin N × Fin N ↦ ‖y e.1 - y e.2‖ ^ 2) he₀)
  have hG_cont : ContinuousOn (fun s ↦ (upperPairs N).sup' hS (fun e ↦ ‖x s e.1 - x s e.2‖ ^ 2))
      (Icc 0 T) := by simp_rw [hsup_sq]; exact (continuous_maxDist.comp_continuousOn hx_cont).pow 2
  have hmain := le_finset_sup'_of_deriv_nonneg hS (f := fun e s ↦ ‖x s e.1 - x s e.2‖ ^ 2)
    (f' := fun e s ↦ 2 * ⟪x s e.1 - x s e.2,
      posDeriv P (W s) (x s) e.1 - posDeriv P (W s) (x s) e.2⟫) (B := δ ^ 2)
    (fun e _ ↦ ((((continuous_apply e.1).comp_continuousOn hx_cont).sub
      ((continuous_apply e.2).comp_continuousOn hx_cont)).norm).pow 2) hG_cont
    (by rw [hsup_sq, hx_zero]; exact pow_le_pow_left₀ hδ_pos.le hδ_le_init 2)
    (fun s hs e he heq hlt_B ↦ ?_)
  · intro t ht; have hsq := hmain t ht; rw [hsup_sq] at hsq
    nlinarith [maxDist_nonneg (x t), hδ_pos]
  · have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    have hij : e.1 ≠ e.2 := (mem_upperPairs.mp he).ne; rw [hsup_sq] at heq
    have hmax_s : ‖x s e.1 - x s e.2‖ = maxDist (x s) := by
      nlinarith [norm_nonneg (x s e.1 - x s e.2), maxDist_nonneg (x s)]
    have hDs_lt : maxDist (x s) < δ := by
      rw [hmax_s] at hlt_B; nlinarith [maxDist_nonneg (x s), hδ_pos]
    obtain ⟨hd, hlb⟩ := hasDerivAt_pairDistSq_maxDist (hW_sim s hs_icc) (hx_nc s hs_icc)
      (hx_deriv s hs) hij hmax_s
    refine ⟨hd, le_trans ?_ hlb⟩
    have hD_pos : 0 < maxDist (x s) := hmax_s ▸ norm_sub_pos_of_nc (hx_nc s hs_icc) hij
    set D := maxDist (x s)
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
    have hcoef : ∀ {r : ℝ}, 0 < r → r ≤ D →
        P.κ₂ * P.Ma - P.κ₃ * P.ε_r / r ^ (P.β - P.α) ≤ 0 := fun {r} hr_pos hr_le ↦ by
      by_cases hκ₂ : P.κ₂ = 0
      · rw [hκ₂, zero_mul, zero_sub, neg_nonpos]
        exact div_nonneg (mul_nonneg P.hκ₃ P.hε_r.le) (Real.rpow_pos_of_pos hr_pos _).le
      · have hκ₂_pos : 0 < P.κ₂ := lt_of_le_of_ne P.hκ₂ (Ne.symm hκ₂)
        have hδ_le : δ ≤ (P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α)) := by
          simp only [δ, maxDistLowerBound, hκ₂, ↓reduceIte, min_le_right]
        have hpow := Real.rpow_lt_rpow hr_pos.le ((hr_le.trans_lt hDs_lt).trans_le hδ_le)
          P.β_sub_α_pos
        rw [rpow_one_div_pow (div_pos (mul_pos hκ₃ P.hε_r) (mul_pos hκ₂_pos P.Ma_pos)).le
          P.β_sub_α_pos.ne'] at hpow
        linarith [(lt_div_iff₀ (Real.rpow_pos_of_pos hr_pos _)).mpr
          ((lt_div_iff₀' (mul_pos hκ₂_pos P.Ma_pos)).mp hpow)]
    have hlead : 0 ≤ -(4 * P.κ₂ * P.Ma / ((N : ℝ) * D ^ (P.α - 2))) +
        4 * P.κ₃ * P.ε_r / ((N : ℝ) * D ^ (P.β - 2)) := by
      rw [show -(4 * P.κ₂ * P.Ma / ((N : ℝ) * D ^ (P.α - 2))) +
          4 * P.κ₃ * P.ε_r / ((N : ℝ) * D ^ (P.β - 2)) = (4 / ((N : ℝ) * D ^ (P.α - 2))) *
            (-(P.κ₂ * P.Ma - P.κ₃ * P.ε_r / D ^ (P.β - P.α))) by
        rw [show D ^ (P.β - 2) = D ^ (P.α - 2) * D ^ (P.β - P.α) by
          rw [← Real.rpow_add hD_pos]; congr 1; ring]; simp only [div_eq_mul_inv, mul_inv]; ring]
      exact mul_nonneg (by positivity) (neg_nonneg.mpr (hcoef hD_pos le_rfl))
    have hsum_nn : ∀ {a b : Fin N}, ‖x s a - x s b‖ = D →
        0 ≤ (2 / (N : ℝ)) * maxDistCrossSum P (x s) a b := fun {a b} hab_max ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (inner_le_zero_of_maxDist k hab_max)
          (Real.rpow_nonneg (norm_nonneg _) _))
        (hcoef (norm_sub_pos_of_nc (hx_nc s hs_icc)
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))) (norm_le_maxDist (x s) k a)))
    have hs1 := hsum_nn hmax_s; dsimp only [maxDistCrossSum] at hs1
    have hs2 := hsum_nn (by rw [norm_sub_rev]; exact hmax_s : ‖x s e.2 - x s e.1‖ = D)
    rw [maxDistCrossSum_swap] at hs2; linarith

/-- **Lemma 5.2 (second `\label{L5.2}`, `SIR.tex` lines 954–1008)**: Uniform positive lower bound
on `maxDist (x t)` for all `t ≥ 0`. -/
theorem lemma_5_2_maxDist_lower {N d : ℕ} {P : FlockInteraction N} (hκ₃ : 0 < P.κ₃)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀)
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    0 < maxDistLowerBound P x₀ ∧ (∀ t ≥ 0, maxDistLowerBound P x₀ ≤ maxDist (x t)) ∧
      (0 < P.κ₂ → ∀ t ≥ 0,
        min (maxDist x₀) ((P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α))) ≤ maxDist (x t)) := by
  have hunif : ∀ t ≥ 0, maxDistLowerBound P x₀ ≤ maxDist (x t) := fun t ht ↦
    lemma_5_2_maxDist_lower_uniform P hκ₃ hx₀ ht hSol.x_zero
      (fun s hs i ↦ hSol.mem_simplex hs.1 i) (fun s hs ↦ hSol.noncollisional hs.1)
      (hSol.continuousOn_x.mono Icc_subset_Ici_self)
      (fun s hs i ↦ hSol.hasDerivAt_x hs.1 i) t ⟨ht, le_rfl⟩
  exact ⟨maxDistLowerBound_pos hκ₃ hx₀, hunif, fun hκ₂ t ht ↦ by
    rw [← maxDistLowerBound_of_pos hκ₂ x₀]; exact hunif t ht⟩

/-- **Necessity of `0 < P.κ₃` in Lemmas 5.2 and 5.3 (`SIR.tex` lines 954–1028, 1036)**: for
`N = 2`, `d = 1`, `P.κ₃ = 0`, `P.κ₂ = 2`, `P.α = 2`, `P.β = 3`, `W₀ = ((1, 0, 0), (1, 0, 0))`,
and unit-separated `x₀`, the literal `\label{L5.2}` threshold
`min (maxDist x₀) ((P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α)))` equals `0` (not `> 0`),
and for every `δ > 0` there is a compact time interval `[0, T]` (`T > 0`) supporting a genuine
non-collisional classical solution `(W, x)` to `\eqref{A-1}` on `[0, T]` with `minDist x₀ = 1`
such that `maxDist (x T) < δ` and `orderedDist (x T) 0 < δ`. -/
theorem counterexample_lemma_5_2_zero_kappa3 :
    ∃ (P : FlockInteraction 2) (W₀ : Fin 2 → SIRCompartment)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      P.κ₃ = 0 ∧ 0 < P.κ₂ ∧ (∀ i, W₀ i ∈ epidemicSimplex) ∧
      IsNoncollisional x₀ ∧ 0 < minDist x₀ ∧
      min (maxDist x₀) ((P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α))) = 0 ∧
      ∀ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ (W : ℝ → Fin 2 → SIRCompartment)
        (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
        W 0 = W₀ ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, ∀ i, W t i ∈ epidemicSimplex) ∧
        (∀ t ∈ Icc 0 T, IsNoncollisional (x t)) ∧
        ContinuousOn W (Icc 0 T) ∧ ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) t) ∧
        (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) ∧
        maxDist (x T) < δ ∧ orderedDist (x T) 0 < δ := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl, α := 2, β := 3, hα := one_le_two, hαβ := by norm_num,
      L := 1, hL := one_pos, γ := 1, hγ := zero_le_one,
      ε_a := 1, hε_a := one_pos, ε_r := 1, hε_r := one_pos,
      κ₁ := 1, hκ₁ := zero_le_one, κ₂ := 2, hκ₂ := zero_le_two, κ₃ := 0, hκ₃ := le_rfl,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu₀ : ‖u₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let W₀ : Fin 2 → SIRCompartment := fun _ ↦ (1, 0, 0)
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ if i = 0 then (-(1 / 2 : ℝ)) • u₀ else (1 / 2 : ℝ) • u₀
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hx₀_diff : x₀ 1 - x₀ 0 = u₀ := by
    simp only [x₀, h10, ↓reduceIte, neg_smul, sub_neg_eq_add]
    rw [← add_smul, add_halves, one_smul]
  have hx₀_norm10 : ‖x₀ 1 - x₀ 0‖ = 1 := by rw [hx₀_diff, hu₀]
  have hx₀_norm01 : ‖x₀ 0 - x₀ 1‖ = 1 := by rw [norm_sub_rev, hx₀_norm10]
  have hx₀_nc : IsNoncollisional x₀ := isNoncollisional_iff.mpr fun i j hij heq ↦ by
    have hn : ‖x₀ i - x₀ j‖ = 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hx₀_norm01
      · exact hx₀_norm10
      · exact absurd rfl hij
    rw [heq, sub_self, norm_zero] at hn; norm_num at hn
  have hup2 : upperPairs 2 = {(0, 1)} := by
    ext ⟨a, b⟩; rw [mem_upperPairs, Finset.mem_singleton, Prod.ext_iff]
    fin_cases a <;> fin_cases b <;> decide
  have hmax0 : maxDist x₀ = 1 := by
    rw [maxDist_eq_sup' P.hN]; simp only [hup2, Finset.sup'_singleton, hx₀_norm01]
  have hδQ_zero :
      min (maxDist x₀) ((P.κ₃ * P.ε_r / (P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α))) = 0 := by
    have hbase : P.κ₃ * P.ε_r / (P.κ₂ * P.Ma) = 0 := by dsimp only [P]; norm_num
    have hexp : 1 / (P.β - P.α) ≠ 0 := by dsimp only [P]; norm_num
    rw [hbase, Real.zero_rpow hexp, min_eq_right (le_of_lt (by rw [hmax0]; exact one_pos))]
  refine ⟨P, W₀, x₀, rfl, zero_lt_two,
    fun _ ↦ by rw [mem_epidemicSimplex_iff]; norm_num [W₀],
    hx₀_nc, (minDist_pos_iff P.hN).mpr hx₀_nc, hδQ_zero, fun δ hδ ↦ ?_⟩
  let c : ℝ := min δ 1
  have hc_pos : 0 < c := lt_min hδ one_pos
  have hc_le : c ≤ 1 := min_le_right _ _
  let T : ℝ := (1 - (c / 2) ^ 2) / 8
  have hc2_pos : 0 < (c / 2) ^ 2 := sq_pos_of_pos (half_pos hc_pos)
  have hc2_le : (c / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have hT_pos : 0 < T := by dsimp only [T]; linarith
  have hT_eq : 1 - 8 * T = (c / 2) ^ 2 := by dsimp only [T]; ring
  let r : ℝ → ℝ := fun t ↦ (1 - 8 * t) ^ ((1 : ℝ) / 2)
  let W : ℝ → Fin 2 → SIRCompartment := fun _ ↦ W₀
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t i ↦ if i = 0 then (-(r t / 2)) • u₀ else (r t / 2) • u₀
  have hbase_pos : ∀ t ∈ Icc 0 T, 0 < 1 - 8 * t := fun t ht ↦ by nlinarith [ht.2, hT_eq, hc2_pos]
  have hr_pos : ∀ t ∈ Icc 0 T, 0 < r t := fun t ht ↦ Real.rpow_pos_of_pos (hbase_pos t ht) _
  have hr0 : r 0 = 1 := by simp [r]
  have hx_zero : x 0 = x₀ := funext fun i ↦ by fin_cases i <;> simp [x, x₀, hr0]
  have hxt_diff (t : ℝ) : x t 1 - x t 0 = r t • u₀ := by
    simp only [x, h10, ↓reduceIte, neg_smul, sub_neg_eq_add]
    rw [← add_smul, add_halves]
  have hxt_norm10 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖x t 1 - x t 0‖ = r t := by
    rw [hxt_diff t, norm_smul, hu₀, mul_one, Real.norm_of_nonneg (hr_pos t ht).le]
  have hxt_norm01 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖x t 0 - x t 1‖ = r t := by
    rw [norm_sub_rev, hxt_norm10 t ht]
  have hnc_icc : ∀ t ∈ Icc 0 T, IsNoncollisional (x t) := fun t ht ↦
    isNoncollisional_iff.mpr fun i j hij heq ↦ by
      have hn : ‖x t i - x t j‖ = r t := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hxt_norm01 t ht
        · exact hxt_norm10 t ht
        · exact absurd rfl hij
      rw [heq, sub_self, norm_zero] at hn; linarith [hr_pos t ht]
  have hr_cont : ContinuousOn r (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
      fun t ht ↦ Or.inl (hbase_pos t ht).ne'
  have hx_cont : ContinuousOn x (Icc 0 T) := continuousOn_pi.mpr fun i ↦ by
    by_cases hi : i = 0 <;> simp only [x, hi, ↓reduceIte]
    · exact (hr_cont.div_const 2).neg.smul continuousOn_const
    · exact (hr_cont.div_const 2).smul continuousOn_const
  have ha_eq : ∀ i j : Fin 2, attrWeight P.ε_a (W₀ i) (W₀ j) = 2 := fun i j ↦ by
    simp [W₀, P, attrWeight_def, similarityKernel_def]; norm_num
  have hr_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt r (-4 / r t) t := fun t ht ↦ by
    have ht_icc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have h18_pos : 0 < 1 - 8 * t := hbase_pos t ht_icc
    have hr_t_pos : 0 < r t := hr_pos t ht_icc
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 8 * s) (-8) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (8 : ℝ))).congr_deriv
        (by norm_num)
    refine (hlin.rpow_const (p := (1 : ℝ) / 2) (Or.inl h18_pos.ne')).congr_deriv ?_
    have hinv : (1 - 8 * t) ^ ((1 : ℝ) / 2 - 1) = (r t)⁻¹ := by
      rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg h18_pos.le]
    rw [hinv]; field_simp [hr_t_pos.ne']; norm_num
  have hepid_t : ∀ t : ℝ, ∀ i : Fin 2, epidemicDeriv P (W t) (x t) i = 0 := fun t i ↦ by
    rw [SIRCompartment.ext_iff, epidemicDeriv_S, epidemicDeriv_I, epidemicDeriv_R]
    simp [W, W₀, SIRCompartment.S_def, SIRCompartment.I_def, SIRCompartment.R_def]
  have h_e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h_e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h_rpow_neg2 (t : ℝ) (ht : t ∈ Icc 0 T) : 2 * r t ^ (-P.α) * r t = 2 / r t := by
    have hα2 : P.α = 2 := rfl
    have hr_t_pos : 0 < r t := hr_pos t ht
    rw [hα2, Real.rpow_neg hr_t_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [hr_t_pos.ne']
  have hpos0 (t : ℝ) (ht : t ∈ Icc 0 T) : posDeriv P (W t) (x t) 0 = (2 / r t) • u₀ := by
    rw [posDeriv_eq_sub]
    have hκ2 : P.κ₂ / ((2 : ℕ) : ℝ) = 1 := by dsimp only [P]; norm_num
    have hκ3 : P.κ₃ / ((2 : ℕ) : ℝ) = 0 := by dsimp only [P]; norm_num
    change (P.κ₂ / ((2 : ℕ) : ℝ)) • ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        (attrWeight P.ε_a (W t 0) (W t j) * ‖x t j - x t 0‖ ^ (-P.α)) • (x t j - x t 0) -
      (P.κ₃ / ((2 : ℕ) : ℝ)) • ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        (repWeight P.ε_r (W t 0) (W t j) * ‖x t j - x t 0‖ ^ (-P.β)) • (x t j - x t 0) = _
    rw [hκ2, hκ3, one_smul, zero_smul, sub_zero, h_e0, Finset.sum_singleton]
    dsimp only [W]
    rw [ha_eq 0 1, hxt_norm10 t ht, hxt_diff t, smul_smul, h_rpow_neg2 t ht]
  have hpos1 (t : ℝ) (ht : t ∈ Icc 0 T) : posDeriv P (W t) (x t) 1 = (-(2 / r t)) • u₀ := by
    rw [posDeriv_eq_sub]
    have hκ2 : P.κ₂ / ((2 : ℕ) : ℝ) = 1 := by dsimp only [P]; norm_num
    have hκ3 : P.κ₃ / ((2 : ℕ) : ℝ) = 0 := by dsimp only [P]; norm_num
    change (P.κ₂ / ((2 : ℕ) : ℝ)) • ∑ j ∈ Finset.univ.erase (1 : Fin 2),
        (attrWeight P.ε_a (W t 1) (W t j) * ‖x t j - x t 1‖ ^ (-P.α)) • (x t j - x t 1) -
      (P.κ₃ / ((2 : ℕ) : ℝ)) • ∑ j ∈ Finset.univ.erase (1 : Fin 2),
        (repWeight P.ε_r (W t 1) (W t j) * ‖x t j - x t 1‖ ^ (-P.β)) • (x t j - x t 1) = _
    have hdiff01 : x t 0 - x t 1 = -(r t • u₀) := by rw [← hxt_diff t]; abel
    rw [hκ2, hκ3, one_smul, zero_smul, sub_zero, h_e1, Finset.sum_singleton]
    dsimp only [W]
    rw [ha_eq 1 0, hxt_norm01 t ht, hdiff01, smul_neg, smul_smul, neg_smul, h_rpow_neg2 t ht]
  have hrT : r T = c / 2 := by
    dsimp only [r]; rw [hT_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (half_pos hc_pos).le]
  have hT_icc : T ∈ Icc 0 T := ⟨hT_pos.le, le_rfl⟩
  have hmaxT : maxDist (x T) < δ := by
    rw [maxDist_eq_sup' P.hN]; simp only [hup2, Finset.sup'_singleton, hxt_norm01 T hT_icc, hrT]
    linarith [min_le_left δ 1]
  have hordT : orderedDist (x T) 0 < δ := by
    rw [orderedDist_zero P.hN, minDist_eq_inf' P.hN]
    simp only [hup2, Finset.inf'_singleton, hxt_norm01 T hT_icc, hrT]
    linarith [min_le_left δ 1]
  refine ⟨T, hT_pos, W, x, rfl, hx_zero,
    fun _ _ _ ↦ by rw [mem_epidemicSimplex_iff]; norm_num [W, W₀],
    hnc_icc, continuousOn_const, hx_cont,
    fun t _ i ↦ by rw [hepid_t t i]; exact hasDerivAt_const t (W₀ i),
    fun t ht i ↦ ?_, hmaxT, hordT⟩
  have ht_icc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hr_t_pos : 0 < r t := hr_pos t ht_icc
  have hd_half : HasDerivAt (fun s ↦ r s / 2) (-2 / r t) t := by
    refine ((hr_deriv t ht).div_const 2).congr_deriv ?_; field_simp [hr_t_pos.ne']; ring
  have hd0 : HasDerivAt (fun s ↦ x s 0) (posDeriv P (W t) (x t) 0) t := by
    rw [hpos0 t ht_icc]
    have hfun : (fun s ↦ x s 0) = (fun s ↦ (-(r s / 2)) • u₀) := rfl
    rw [hfun]
    exact ((hd_half.neg.smul (hasDerivAt_const t u₀)).congr_deriv (by
      change (-(r t / 2)) • (0 : EuclideanSpace ℝ (Fin 1)) + (-(-2 / r t)) • u₀ = (2 / r t) • u₀
      rw [smul_zero, zero_add]; congr 1; ring))
  have hd1 : HasDerivAt (fun s ↦ x s 1) (posDeriv P (W t) (x t) 1) t := by
    rw [hpos1 t ht_icc]
    have hfun : (fun s ↦ x s 1) = (fun s ↦ (r s / 2) • u₀) := by
      funext s; simp [x, h10]
    rw [hfun]
    exact ((hd_half.smul (hasDerivAt_const t u₀)).congr_deriv (by
      change (r t / 2) • (0 : EuclideanSpace ℝ (Fin 1)) + (-2 / r t) • u₀ = (-(2 / r t)) • u₀
      rw [smul_zero, zero_add]; congr 1; ring))
  fin_cases i
  · exact hd0
  · exact hd1

/-! ### Lemma 5.3 and Theorem 5.1 Part 1: Backward Propagation to `minDist` -/

private noncomputable def pairRel {N : ℕ} (E : Finset (Fin N × Fin N)) (i j : Fin N) : Prop :=
  i = j ∨ (i, j) ∈ E ∨ (j, i) ∈ E

private noncomputable def clusterPairEnergy {N d : ℕ} (E : Finset (Fin N × Fin N))
    (x : Cfg N d) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, by classical exact if pairRel E i j then ‖x i - x j‖ ^ 2 else 0

private noncomputable def clusterGap {N : ℕ} (P : FlockInteraction N) : ℝ :=
  max 3 (((16 * (N : ℝ) ^ 4 * P.Mr) / P.ε_r) ^ (1 / (P.β - 1)) + 1)

private noncomputable def clusterScale {N : ℕ} (P : FlockInteraction N) : ℝ :=
  if P.κ₂ = 0 then 1 else (P.κ₃ * P.ε_r / (20 * (N : ℝ) ^ 4 * P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α))

private lemma pairRel_symm {N : ℕ} (E : Finset (Fin N × Fin N)) (i j : Fin N) :
    pairRel E i j ↔ pairRel E j i := by simp only [pairRel, eq_comm, or_comm]

private lemma norm_sq_le_clusterPairEnergy {N d : ℕ} {E : Finset (Fin N × Fin N)} {x : Cfg N d}
    {i j : Fin N} (h : pairRel E i j) : ‖x i - x j‖ ^ 2 ≤ clusterPairEnergy E x := by
  classical
  refine (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity)
    (Finset.mem_univ j))).trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity) (Finset.mem_univ i))
  simp only [h, ↓reduceIte, le_rfl]

private lemma pairRel_le_sqrt {N d : ℕ} {E : Finset (Fin N × Fin N)} {x : Cfg N d} {i j : Fin N}
    (h : pairRel E i j) : ‖x i - x j‖ ≤ Real.sqrt (clusterPairEnergy E x) :=
  (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (norm_sq_le_clusterPairEnergy h))

private lemma not_pairRel_ge {N d : ℕ} {E : Finset (Fin N × Fin N)} {x : Cfg N d} {M : ℝ}
    (hgap : ∀ e' ∈ upperPairs N \ E, M ≤ ‖x e'.1 - x e'.2‖)
    {i j : Fin N} (hn : ¬ pairRel E i j) : M ≤ ‖x i - x j‖ := by
  rcases lt_or_gt_of_ne (fun h ↦ hn (Or.inl h)) with hlt | hgt
  · exact hgap (i, j)
      (Finset.mem_sdiff.mpr ⟨mem_upperPairs.mpr hlt, fun h ↦ hn (Or.inr (.inl h))⟩)
  · rw [norm_sub_rev]
    exact hgap (j, i)
      (Finset.mem_sdiff.mpr ⟨mem_upperPairs.mpr hgt, fun h ↦ hn (Or.inr (.inr h))⟩)

private lemma clusterPairEnergy_le_mul_sq {N d : ℕ} {E : Finset (Fin N × Fin N)} {x : Cfg N d}
    {B : ℝ} (hB : 0 ≤ B) (hle : ∀ e ∈ E, ‖x e.1 - x e.2‖ ≤ B) :
    clusterPairEnergy E x ≤ (N : ℝ) ^ 2 * B ^ 2 := by
  classical
  calc clusterPairEnergy E x ≤ ∑ _ : Fin N, ∑ _ : Fin N, B ^ 2 := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          split_ifs with h
          · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rcases h with rfl | h1 | h1
            · simp [hB]
            · exact hle (i, j) h1
            · rw [norm_sub_rev]; exact hle (j, i) h1
          · exact sq_nonneg B
    _ = (N : ℝ) ^ 2 * B ^ 2 := by simp [sq]; ring

private lemma clusterPairEnergy_pos {N d : ℕ} {E : Finset (Fin N × Fin N)}
    (hE_sub : E ⊆ upperPairs N) (hE_ne : E.Nonempty) {x : Cfg N d} (hx : IsNoncollisional x) :
    0 < clusterPairEnergy E x := by
  obtain ⟨e₀, he₀⟩ := hE_ne
  exact (sq_pos_of_pos (norm_sub_pos_of_nc hx (mem_upperPairs.mp (hE_sub he₀)).ne)).trans_le
    (norm_sq_le_clusterPairEnergy (Or.inr (Or.inl he₀)))

private lemma hasDerivAt_clusterPairEnergy_pos {N d : ℕ} {P : FlockInteraction N} (hκ₃ : 0 < P.κ₃)
    {E : Finset (Fin N × Fin N)} (hE_sub : E ⊆ upperPairs N) (hE_ne : E.Nonempty)
    {W : Fin N → SIRCompartment} {x : Cfg N d} (hW : ∀ i, W i ∈ epidemicSimplex)
    (hx : IsNoncollisional x) {X : ℝ → Cfg N d} {t : ℝ} (hXt : X t = x)
    (hd : ∀ i, HasDerivAt (fun s ↦ X s i) (posDeriv P W x i) t)
    (hR_θ : Real.sqrt (clusterPairEnergy E x) ≤ clusterScale P)
    (hgap : ∀ e' ∈ upperPairs N \ E,
      clusterGap P * Real.sqrt (clusterPairEnergy E x) ≤ ‖x e'.1 - x e'.2‖) :
    ∃ d_E : ℝ, HasDerivAt (fun s ↦ clusterPairEnergy E (X s)) d_E t ∧ 0 < d_E := by
  classical
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast P.hN
  have hMa := P.Ma_pos; have hMr := P.Mr_pos; have hεr := P.hε_r
  set R := Real.sqrt (clusterPairEnergy E x); set M_gap := clusterGap P
  have hΦ_pos : 0 < clusterPairEnergy E x := clusterPairEnergy_pos hE_sub hE_ne hx
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hΦ_pos
  have hM_pos : 0 < M_gap := lt_of_lt_of_le (by norm_num) (le_max_left 3 _)
  have hθ_ineq : P.κ₂ * P.Ma * R ^ (P.β - P.α) ≤ P.κ₃ * P.ε_r / (20 * (N : ℝ) ^ 4) := by
    by_cases hκ₂ : P.κ₂ = 0
    · rw [hκ₂, zero_mul, zero_mul]; positivity
    · have hκ₂_pos : 0 < P.κ₂ := lt_of_le_of_ne P.hκ₂ (Ne.symm hκ₂)
      have hθ : clusterScale P =
          (P.κ₃ * P.ε_r / (20 * (N : ℝ) ^ 4 * P.κ₂ * P.Ma)) ^ (1 / (P.β - P.α)) := by
        simp only [clusterScale, hκ₂, ↓reduceIte]
      have hpow := Real.rpow_le_rpow hR_pos.le (hR_θ.trans_eq hθ) P.β_sub_α_pos.le
      rw [rpow_one_div_pow (by positivity) P.β_sub_α_pos.ne'] at hpow
      exact (mul_le_mul_of_nonneg_left hpow (mul_pos hκ₂_pos hMa).le).trans_eq
        (by field_simp [hκ₂_pos.ne', hMa.ne', hN_pos.ne'])
  have hrel_trans : ∀ {i j k}, pairRel E i j → pairRel E j k → pairRel E i k :=
    fun {i j k} hij hjk ↦ by
      by_contra hn; have hlb := not_pairRel_ge hgap hn
      have hM_ge3 : 3 ≤ M_gap := le_max_left _ _
      have hub : ‖x i - x k‖ ≤ R + R := by
        rw [show x i - x k = (x i - x j) + (x j - x k) by abel]
        exact (norm_add_le _ _).trans (add_le_add (pairRel_le_sqrt hij) (pairRel_le_sqrt hjk))
      nlinarith
  let d_E : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    if pairRel E i j then 2 * ⟪x i - x j, posDeriv P W x i - posDeriv P W x j⟫ else 0
  refine ⟨d_E, ?_, ?_⟩
  · dsimp only [clusterPairEnergy, d_E]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hij : pairRel E i j
    · simp only [hij, ↓reduceIte]
      have hd_ij := ((hd i).sub (hd j)).inner ℝ ((hd i).sub (hd j))
      simp only [real_inner_self_eq_norm_sq, Pi.sub_apply] at hd_ij
      have h' := hd_ij.congr_deriv (by
        rw [real_inner_comm (X t i - X t j) (posDeriv P W x i - posDeriv P W x j), ← two_mul])
      rwa [hXt] at h'
    · simp only [hij, ↓reduceIte]; exact hasDerivAt_const t 0
  let S_int : ℝ := 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    if pairRel E i j ∧ pairRel E i k then -(pairWeight P W x i k * ‖x k - x i‖ ^ 2) else 0
  let S_ext : ℝ := 4 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    if pairRel E i j ∧ ¬ pairRel E i k then pairWeight P W x i k * ⟪x i - x j, x k - x i⟫ else 0
  have hd_decomp : d_E = S_int + S_ext := by
    have hswap : (∑ i, ∑ j, if pairRel E i j then ⟪x j - x i, posDeriv P W x j⟫ else 0) =
        ∑ i, ∑ j, if pairRel E i j then ⟪x i - x j, posDeriv P W x i⟫ else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [pairRel_symm E j i]
    have hd_rel : d_E =
        4 * ∑ i, ∑ j, if pairRel E i j then ⟪x i - x j, posDeriv P W x i⟫ else 0 := by
      have hsp : d_E = 2 * (∑ i, ∑ j, if pairRel E i j then ⟪x i - x j, posDeriv P W x i⟫ else 0)
          + 2 * ∑ i, ∑ j, if pairRel E i j then ⟪x j - x i, posDeriv P W x j⟫ else 0 := by
        dsimp only [d_E]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : pairRel E i j <;> simp only [hij, ↓reduceIte, inner_sub_right,
          show x j - x i = -(x i - x j) by abel, inner_neg_left] <;> ring
      rw [hsp, hswap]; ring
    have h1 : ∀ i j : Fin N, (if pairRel E i j then ⟪x i - x j, posDeriv P W x i⟫ else 0) =
        (∑ k, if pairRel E i j ∧ pairRel E i k then pairWeight P W x i k * ⟪x i - x j, x k - x i⟫
          else 0) + ∑ k, if pairRel E i j ∧ ¬ pairRel E i k then
          pairWeight P W x i k * ⟪x i - x j, x k - x i⟫ else 0 := fun i j ↦ by
      rw [posDeriv_eq_sum_pairWeight, inner_sum]; simp_rw [inner_smul_right]
      rw [← Finset.sum_add_distrib]; by_cases hij : pairRel E i j
      · simp only [hij, true_and, ↓reduceIte]
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hik : pairRel E i k <;> simp [hik]
      · simp [hij]
    have hsw : (∑ i, ∑ j, ∑ k, if pairRel E i j ∧ pairRel E i k then
          pairWeight P W x i k * ⟪x i - x j, x k - x i⟫ else 0) = ∑ i, ∑ j, ∑ k,
        if pairRel E i j ∧ pairRel E i k then
          pairWeight P W x i k * ⟪x k - x j, x i - x k⟫ else 0 := by
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : (pairRel E k j ∧ pairRel E k i) ↔ (pairRel E i j ∧ pairRel E i k) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨hrel_trans ((pairRel_symm E k i).mp b) a, (pairRel_symm E k i).mp b⟩,
         fun ⟨a, b⟩ ↦ ⟨hrel_trans ((pairRel_symm E i k).mp b) a, (pairRel_symm E i k).mp b⟩⟩
      simp only [heq, pairWeight_symm P W x k i]
    rw [hd_rel]; simp_rw [h1, Finset.sum_add_distrib, mul_add]; congr 1
    rw [show (4 : ℝ) = 2 + 2 by norm_num, add_mul]; conv_lhs => rhs; rw [hsw]
    dsimp only [S_int]; rw [← mul_add]; congr 1; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : pairRel E i j ∧ pairRel E i k
    · simp only [h, and_self, ↓reduceIte]; rw [← mul_add, show x i - x k = -(x k - x i) by abel,
        inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
        show (x i - x j) - (x k - x j) = -(x k - x i) by abel,
        inner_neg_left, real_inner_self_eq_norm_sq]; ring
    · simp [h]
  have hSint_lb : P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β) ≤ S_int := by
    have hterm : ∀ i k : Fin N, i ≠ k → pairRel E i k →
        (P.κ₃ * P.ε_r / (2 * (N : ℝ))) * ‖x k - x i‖ ^ (2 - P.β) ≤
          -(pairWeight P W x i k * ‖x k - x i‖ ^ 2) := fun i k hik hrik ↦ by
      set r := ‖x k - x i‖; have hr_pos := norm_sub_pos_of_nc hx hik.symm
      have hr_le : r ≤ R := by dsimp only [r]; rw [norm_sub_rev]; exact pairRel_le_sqrt hrik
      refine le_trans ?_ (neg_le_neg (mul_le_mul_of_nonneg_right
        (pairWeight_le P hW hik (x := x)) (sq_nonneg r)))
      rw [show -((P.κ₂ * P.Ma * r ^ (-P.α) - P.κ₃ * P.ε_r * r ^ (-P.β)) / ↑N * r ^ 2) =
          (1 / ↑N) * (P.κ₃ * P.ε_r * (r ^ (-P.β) * r ^ 2) -
            P.κ₂ * P.Ma * (r ^ (-P.α) * r ^ 2)) by ring,
        show r ^ (-P.β) * r ^ 2 = r ^ (2 - P.β) by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; congr 1; ring,
        show r ^ (-P.α) * r ^ 2 = r ^ (P.β - P.α) * r ^ (2 - P.β) by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos];
            congr 1; ring]
      have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith)
      have ha : P.κ₂ * P.Ma * (r ^ (P.β - P.α) * r ^ (2 - P.β)) ≤
          (P.κ₃ * P.ε_r / 2) * r ^ (2 - P.β) := by
        have h1 := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le hr_le P.β_sub_α_pos.le)
          (mul_nonneg P.hκ₂ hMa.le)).trans hθ_ineq
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h1.trans (div_le_div_of_nonneg_left
          (mul_pos hκ₃ hεr).le two_pos (by linarith : (2 : ℝ) ≤ 20 * (N : ℝ) ^ 4)))
          (Real.rpow_pos_of_pos hr_pos _).le
      rw [show (P.κ₃ * P.ε_r / (2 * ↑N)) * r ^ (2 - P.β) =
        (1 / ↑N) * (P.κ₃ * P.ε_r * r ^ (2 - P.β) - (P.κ₃ * P.ε_r / 2) * r ^ (2 - P.β)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hN_pos.le)
    obtain ⟨e₀, he₀, hmax_E⟩ := Finset.exists_mem_eq_sup' hE_ne (fun e ↦ ‖x e.1 - x e.2‖)
    set r₀ := ‖x e₀.1 - x e₀.2‖; have hne_e₀ := (mem_upperPairs.mp (hE_sub he₀)).ne
    have hr₀_pos : 0 < r₀ := norm_sub_pos_of_nc hx hne_e₀
    have hr₀_rpow : (N : ℝ)⁻¹ * R ^ (2 - P.β) ≤ r₀ ^ (2 - P.β) := by
      rcases le_or_gt (2 - P.β) 0 with hle0 | hgt0
      · exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos hR_pos _).le
          (inv_le_one_of_one_le₀ (by linarith))).trans
          (Real.rpow_le_rpow_of_nonpos hr₀_pos (pairRel_le_sqrt (Or.inr (Or.inl he₀))) hle0)
      · have hr₀_lb : R / (N : ℝ) ≤ r₀ := (div_le_iff₀ hN_pos).mpr (le_of_sq_le_sq (by
          rw [Real.sq_sqrt hΦ_pos.le, mul_pow, mul_comm]
          exact clusterPairEnergy_le_mul_sq hr₀_pos.le fun e he ↦
            hmax_E ▸ Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖x q.1 - x q.2‖) he) (by positivity))
        have h1 := Real.rpow_le_rpow (div_pos hR_pos hN_pos).le hr₀_lb hgt0.le
        rw [Real.div_rpow hR_pos.le hN_pos.le] at h1
        have hNp : (N : ℝ) ^ (2 - P.β) ≤ (N : ℝ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by linarith : (1 : ℝ) ≤ N) (by linarith [P.one_lt_β] : 2 - P.β ≤ 1)
        simpa only [div_eq_inv_mul, mul_comm] using (div_le_div_of_nonneg_left
          (Real.rpow_pos_of_pos hR_pos _).le (Real.rpow_pos_of_pos hN_pos _) hNp).trans h1
    have hnn : ∀ i j k : Fin N, 0 ≤ if pairRel E i j ∧ pairRel E i k then
        -(pairWeight P W x i k * ‖x k - x i‖ ^ 2) else 0 := fun i j k ↦ by
      by_cases hik : i = k
      · subst hik; simp
      · split_ifs with h
        · exact (mul_nonneg (div_nonneg (mul_nonneg hκ₃.le hεr.le) (by positivity))
            (Real.rpow_nonneg (norm_nonneg _) _)).trans (hterm i k hik h.2)
        · rfl
    have hrel_e₀ : pairRel E e₀.1 e₀.1 ∧ pairRel E e₀.1 e₀.2 := ⟨Or.inl rfl, Or.inr (Or.inl he₀)⟩
    have hsingle : (P.κ₃ * P.ε_r / (2 * (N : ℝ))) * r₀ ^ (2 - P.β) ≤
        ∑ i, ∑ j, ∑ k, if pairRel E i j ∧ pairRel E i k then
          -(pairWeight P W x i k * ‖x k - x i‖ ^ 2) else 0 := by
      refine ((le_trans ?_ (Finset.single_le_sum (fun k _ ↦ hnn e₀.1 e₀.1 k)
        (Finset.mem_univ e₀.2))).trans (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg
        fun k _ ↦ hnn e₀.1 j k) (Finset.mem_univ e₀.1))).trans (Finset.single_le_sum (fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hnn i j k) (Finset.mem_univ e₀.1))
      simp only [hrel_e₀, and_self, ↓reduceIte]; have h := hterm e₀.1 e₀.2 hne_e₀ hrel_e₀.2
      rw [norm_sub_rev (x e₀.2) (x e₀.1)] at h ⊢; exact h
    calc P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β)
        = 2 * ((P.κ₃ * P.ε_r / (2 * (N : ℝ))) * ((N : ℝ)⁻¹ * R ^ (2 - P.β))) := by
          field_simp [hN_pos.ne']
      _ ≤ 2 * ((P.κ₃ * P.ε_r / (2 * (N : ℝ))) * r₀ ^ (2 - P.β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₀_rpow (by positivity)) zero_le_two
      _ ≤ S_int := mul_le_mul_of_nonneg_left hsingle zero_le_two
  have hSext_ub : |S_ext| ≤ (1 / 2) * (P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β)) := by
    let U : ℝ := (P.κ₂ * P.Ma / (N : ℝ)) * R ^ (2 - P.α) +
      (P.κ₃ * P.Mr / (N : ℝ)) * M_gap ^ (1 - P.β) * R ^ (2 - P.β)
    have hterm_ext : ∀ i j k : Fin N, |if pairRel E i j ∧ ¬ pairRel E i k then
        pairWeight P W x i k * ⟪x i - x j, x k - x i⟫ else 0| ≤ U := fun i j k ↦ by
      split_ifs with hcond
      · rcases hcond with ⟨hrij, hnrik⟩; have hik : i ≠ k := fun heq ↦ hnrik (Or.inl heq)
        let d_ik := ‖x k - x i‖
        have hd_ge : M_gap * R ≤ d_ik := by
          dsimp only [d_ik]; rw [norm_sub_rev]; exact not_pairRel_ge hgap hnrik
        have hd_pos : 0 < d_ik := (mul_pos hM_pos hR_pos).trans_le hd_ge
        have hcs : |⟪x i - x j, x k - x i⟫| ≤ R * d_ik := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (pairRel_le_sqrt hrij) hd_pos.le)
        have hκ₂ := P.hκ₂; have ha_m := attrWeight_mem_Icc (ε_a := P.ε_a) (hW i) (hW k)
        have hr_m := repWeight_mem_Icc (ε_r := P.ε_r) (hW i) (hW k)
        have ha_nn : 0 ≤ (P.κ₂ / ↑N) * attrWeight P.ε_a (W i) (W k) * d_ik ^ (-P.α) :=
          mul_nonneg (mul_nonneg (div_nonneg hκ₂ hN_pos.le) (P.hε_a.le.trans ha_m.1))
            (Real.rpow_pos_of_pos hd_pos _).le
        have hr_nn : 0 ≤ (P.κ₃ / ↑N) * repWeight P.ε_r (W i) (W k) * d_ik ^ (-P.β) :=
          mul_nonneg (mul_nonneg (div_nonneg P.hκ₃ hN_pos.le) (hεr.le.trans hr_m.1))
            (Real.rpow_pos_of_pos hd_pos _).le
        have hw_abs : |pairWeight P W x i k| ≤ (P.κ₂ * P.Ma / ↑N) * d_ik ^ (-P.α) +
            (P.κ₃ * P.Mr / ↑N) * d_ik ^ (-P.β) := by
          have ha_ub : (P.κ₂ / ↑N) * attrWeight P.ε_a (W i) (W k) * d_ik ^ (-P.α) ≤
              (P.κ₂ * P.Ma / ↑N) * d_ik ^ (-P.α) := (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (P.Ma_def ▸ ha_m.2) (div_nonneg hκ₂ hN_pos.le))
            (Real.rpow_pos_of_pos hd_pos (-P.α)).le).trans_eq (by ring)
          have hr_ub : (P.κ₃ / ↑N) * repWeight P.ε_r (W i) (W k) * d_ik ^ (-P.β) ≤
              (P.κ₃ * P.Mr / ↑N) * d_ik ^ (-P.β) := (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (P.Mr_def ▸ hr_m.2) (div_nonneg P.hκ₃ hN_pos.le))
            (Real.rpow_pos_of_pos hd_pos (-P.β)).le).trans_eq (by ring)
          simp only [pairWeight, hik, ↓reduceIte]
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha_nn, abs_of_nonneg hr_nn]; linarith)
        have hr1 : d_ik ^ (-P.α) * (R * d_ik) ≤ R ^ (2 - P.α) := by
          have hM_ge3 : 3 ≤ M_gap := le_max_left _ _
          simpa using rpow_neg_mul_R_le hR_pos one_pos P.hα (by nlinarith)
        have hr2 := rpow_neg_mul_R_le hR_pos hM_pos P.one_lt_β.le hd_ge
        calc |pairWeight P W x i k * ⟪x i - x j, x k - x i⟫|
            = |pairWeight P W x i k| * |⟪x i - x j, x k - x i⟫| := abs_mul _ _
          _ ≤ ((P.κ₂ * P.Ma / ↑N) * d_ik ^ (-P.α) + (P.κ₃ * P.Mr / ↑N) * d_ik ^ (-P.β)) *
                (R * d_ik) := mul_le_mul hw_abs hcs (abs_nonneg _) (by positivity)
          _ = (P.κ₂ * P.Ma / ↑N) * (d_ik ^ (-P.α) * (R * d_ik)) +
                (P.κ₃ * P.Mr / ↑N) * (d_ik ^ (-P.β) * (R * d_ik)) := by ring
          _ ≤ U := add_le_add (mul_le_mul_of_nonneg_left hr1 (by positivity))
                ((mul_le_mul_of_nonneg_left hr2 (by positivity)).trans_eq (by ring))
      · simp only [abs_zero]; have hκ₂ := P.hκ₂; positivity
    have hsum_abs : |S_ext| ≤ 4 * (N : ℝ) ^ 3 * U := by
      dsimp only [S_ext]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <| Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <| Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <|
            Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_ext i j k
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by simp; ring)
    have hU1 : 4 * (N : ℝ) ^ 3 * ((P.κ₂ * P.Ma / (N : ℝ)) * R ^ (2 - P.α)) ≤
        (1 / 4) * (P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β)) := calc
      4 * (N : ℝ) ^ 3 * ((P.κ₂ * P.Ma / (N : ℝ)) * R ^ (2 - P.α))
          = (4 * (N : ℝ) ^ 2 * (P.κ₂ * P.Ma * R ^ (P.β - P.α))) * R ^ (2 - P.β) := by
            rw [show R ^ (2 - P.α) = R ^ (P.β - P.α) * R ^ (2 - P.β) by
              rw [← Real.rpow_add hR_pos]; congr 1; ring]; field_simp [hN_pos.ne']
      _ ≤ (4 * (N : ℝ) ^ 2 * (P.κ₃ * P.ε_r / (20 * (N : ℝ) ^ 4))) * R ^ (2 - P.β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_ineq (by positivity))
            (Real.rpow_pos_of_pos hR_pos _).le
      _ = (1 / 5) * (P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β)) := by field_simp [hN_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hU2 : 4 * (N : ℝ) ^ 3 * ((P.κ₃ * P.Mr / (N : ℝ)) * M_gap ^ (1 - P.β) * R ^ (2 - P.β)) ≤
        (1 / 4) * (P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β)) := by
      have hβ1 : 0 < P.β - 1 := sub_pos.mpr P.one_lt_β
      have hb : 0 < (16 * (N : ℝ) ^ 4 * P.Mr) / P.ε_r := by positivity
      have hM_gt : ((16 * (N : ℝ) ^ 4 * P.Mr) / P.ε_r) ^ (1 / (P.β - 1)) ≤ M_gap :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
      have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hb _).le hM_gt hβ1.le
      rw [rpow_one_div_pow hb.le hβ1.ne'] at hpow
      have hinv : M_gap ^ (1 - P.β) ≤ P.ε_r / (16 * (N : ℝ) ^ 4 * P.Mr) := by
        rw [show (1 : ℝ) - P.β = -(P.β - 1) by ring, Real.rpow_neg hM_pos.le]
        exact (inv_anti₀ hb hpow).trans_eq (inv_div _ _)
      calc 4 * (N : ℝ) ^ 3 * ((P.κ₃ * P.Mr / (N : ℝ)) * M_gap ^ (1 - P.β) * R ^ (2 - P.β))
          = ((4 * (N : ℝ) ^ 2 * P.κ₃ * P.Mr) * M_gap ^ (1 - P.β)) * R ^ (2 - P.β) := by
            field_simp [hN_pos.ne']
        _ ≤ ((4 * (N : ℝ) ^ 2 * P.κ₃ * P.Mr) * (P.ε_r / (16 * (N : ℝ) ^ 4 * P.Mr))) *
              R ^ (2 - P.β) := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv (by positivity)) (Real.rpow_pos_of_pos hR_pos _).le
        _ = (1 / 4) * (P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β)) := by
            field_simp [hN_pos.ne', hMr.ne']; ring
    exact hsum_abs.trans (by dsimp only [U]; rw [mul_add]; linarith)
  have hpos_unit : 0 < P.κ₃ * P.ε_r / (N : ℝ) ^ 2 * R ^ (2 - P.β) := by positivity
  linarith [(abs_le.mp hSext_ub).1]

/-- Uniform compact-interval backward propagation of positive lower bounds:
the lower bound `δ_p > 0` depends only on `(P, x₀, p, δ_next)`, independent of `T`. -/
theorem lemma_5_3_backward_prop_uniform {N d : ℕ} (P : FlockInteraction N) (hκ₃ : 0 < P.κ₃)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀)
    {p : ℕ} (hp : p + 1 < numPairs N) {δ_next : ℝ} (hδ_next : 0 < δ_next) :
    ∃ δ_p > 0, ∀ {T : ℝ}, 0 ≤ T → ∀ {W : ℝ → Fin N → SIRCompartment}
      {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}, x 0 = x₀ →
      (∀ t ∈ Icc 0 T, ∀ i, W t i ∈ epidemicSimplex) →
      (∀ t ∈ Icc 0 T, IsNoncollisional (x t)) → ContinuousOn x (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) →
      (∀ t ∈ Icc 0 T, δ_next ≤ orderedDist (x t) (p + 1)) →
      ∀ t ∈ Icc 0 T, δ_p ≤ orderedDist (x t) p := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) P.hN)
  set M_gap := clusterGap P; set θ := clusterScale P
  have hM_pos : 0 < M_gap := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left _ _)
  have hM_ge1 : 1 ≤ M_gap := le_trans (by norm_num : (1 : ℝ) ≤ 3) (le_max_left _ _)
  have hθ_pos : 0 < θ := by
    by_cases hκ₂ : P.κ₂ = 0
    · simp only [θ, clusterScale, hκ₂, ↓reduceIte, zero_lt_one]
    · have hκ₂_pos : 0 < P.κ₂ := lt_of_le_of_ne P.hκ₂ (Ne.symm hκ₂)
      have hMa := P.Ma_pos; have hεr := P.hε_r
      simp only [θ, clusterScale, hκ₂, ↓reduceIte]; exact Real.rpow_pos_of_pos (by positivity) _
  let c_min : ℝ := min (minDist x₀) (min (δ_next / M_gap) θ)
  have hc_pos : 0 < c_min := lt_min hx₀ (lt_min (div_pos hδ_next hM_pos) hθ_pos)
  let r_mid : ℝ := c_min / 2
  have hM_rm : M_gap * r_mid < δ_next := (mul_lt_mul_of_pos_left ((half_lt_self hc_pos).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))) hM_pos).trans_eq (mul_div_cancel₀ _ hM_pos.ne')
  let δ_p : ℝ := c_min / (4 * (N : ℝ)); have hδp_pos : 0 < δ_p := div_pos hc_pos (by positivity)
  refine ⟨δ_p, hδp_pos, ?_⟩; intro T _hT W x hx_zero hW_sim hx_nc hx_cont hx_deriv hnext t₀ ht₀
  by_contra hlt₀; have hord_t₀ : orderedDist (x t₀) p < δ_p := not_le.mp hlt₀
  have hp_lt_Q : p < numPairs N := (Nat.lt_succ_self p).trans hp
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by
    subst h0; rw [hx_zero] at hord_t₀; have h1 : δ_p < c_min := div_lt_self hc_pos (by linarith)
    have h2 : minDist x₀ ≤ orderedDist x₀ p := by
      rw [← orderedDist_zero P.hN x₀]; exact orderedDist_monotone x₀ (Nat.zero_le p) hp_lt_Q
    linarith [min_le_left (minDist x₀) (min (δ_next / M_gap) θ)]
  obtain ⟨t₂, ht₂_ioo, hord_t₂⟩ := exists_lt_Ioo ht₀ ht₀_pos
    ((continuous_orderedDist p).comp_continuousOn hx_cont) hord_t₀
  have ht₂_icc : t₂ ∈ Icc 0 T := ⟨ht₂_ioo.1.le, ht₂_ioo.2.le⟩
  let E := (upperPairs N).filter fun e ↦ ‖x t₂ e.1 - x t₂ e.2‖ ≤ δ_p
  have hE_sub : E ⊆ upperPairs N := Finset.filter_subset _ _
  have hE_card : p + 1 ≤ E.card :=
    (orderedDist_le_card_filter_le (x t₂) hp_lt_Q).trans (Finset.card_le_card fun e he ↦ by
      rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.trans hord_t₂.le⟩)
  obtain ⟨e₀, he₀⟩ : E.Nonempty := Finset.card_pos.mp ((Nat.succ_pos p).trans_le hE_card)
  let Φ : ℝ → ℝ := fun s ↦ clusterPairEnergy E (x s)
  have hΦ_t₂_lt : Φ t₂ < r_mid ^ 2 := by
    have hle := clusterPairEnergy_le_mul_sq hδp_pos.le (x := x t₂) (E := E)
      fun e he ↦ (Finset.mem_filter.mp he).2
    dsimp only [Φ, δ_p, r_mid] at hle ⊢
    have heq : (N : ℝ) ^ 2 * (c_min / (4 * (N : ℝ))) ^ 2 = c_min ^ 2 / 16 := by
      field_simp [hN_pos.ne']; ring
    nlinarith [sq_pos_of_pos hc_pos]
  let F : Finset (Fin N × Fin N) := upperPairs N \ E
  have hcard_contra : ∀ {s : ℝ}, s ∈ Icc 0 T → Φ s < r_mid ^ 2 →
      ∀ e' ∈ F, M_gap * Real.sqrt (Φ s) < ‖x s e'.1 - x s e'.2‖ := fun {s} hs hΦs e' he' ↦ by
    have hsqrt_lt : Real.sqrt (Φ s) < r_mid :=
      (Real.sqrt_lt_sqrt (clusterPairEnergy_pos hE_sub ⟨e₀, he₀⟩ (hx_nc s hs)).le hΦs).trans_eq
        (Real.sqrt_sq (half_pos hc_pos).le)
    by_contra hle_gap
    have h1 := (not_lt.mp hle_gap).trans_lt ((mul_lt_mul_of_pos_left hsqrt_lt hM_pos).trans hM_rm)
    have hsub_ins : insert e' E ⊆
        (upperPairs N).filter (fun e ↦ ‖x s e.1 - x s e.2‖ < orderedDist (x s) (p + 1)) := by
      intro e he_ins; rcases Finset.mem_insert.mp he_ins with rfl | heE
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he').1, h1.trans_le (hnext s hs)⟩
      · exact Finset.mem_filter.mpr ⟨hE_sub heE, (((pairRel_le_sqrt
          (Or.inr (Or.inl heE))).trans_lt hsqrt_lt).trans_le
          (le_mul_of_one_le_left (half_pos hc_pos).le hM_ge1) |>.trans hM_rm).trans_le
          (hnext s hs)⟩
    have hcard_ins := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he').2
    have hub := (Finset.card_le_card hsub_ins).trans (card_filter_lt_orderedDist_le (x s) hp); omega
  have hx_t₂ : ContinuousOn x (Icc 0 t₂) := hx_cont.mono (Icc_subset_Icc_right ht₂_ioo.2.le)
  have hΦ_cont : ContinuousOn Φ (Icc 0 t₂) := by
    classical
    have hcsum : ∀ {ι : Type} (S : Finset ι) {f : ι → ℝ → ℝ},
        (∀ a ∈ S, ContinuousOn (f a) (Icc 0 t₂)) →
        ContinuousOn (fun s ↦ ∑ a ∈ S, f a s) (Icc 0 t₂) := fun S f hf ↦ by
      induction S using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a S)).add
            (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    refine hcsum Finset.univ fun i _ ↦ hcsum Finset.univ fun j _ ↦ ?_
    by_cases h : pairRel E i j <;> simp only [h, ↓reduceIte]
    · exact ((((continuous_apply i).comp_continuousOn hx_t₂).sub
        ((continuous_apply j).comp_continuousOn hx_t₂)).norm).pow 2
    · exact continuousOn_const
  let K : Set ℝ := {s ∈ Icc 0 t₂ | r_mid ^ 2 ≤ Φ s ∨
    ∃ e' ∈ F, ‖x s e'.1 - x s e'.2‖ ≤ M_gap * Real.sqrt (Φ s)}
  have hK_closed : IsClosed K := by
    rw [show K = {s ∈ Icc 0 t₂ | r_mid ^ 2 ≤ Φ s} ∪ ⋃ e' ∈ (F : Set (Fin N × Fin N)),
        {s ∈ Icc 0 t₂ | ‖x s e'.1 - x s e'.2‖ - M_gap * Real.sqrt (Φ s) ≤ 0} by
      ext s; simp only [K, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe,
        sub_nonpos, exists_prop]; tauto]
    refine IsClosed.union (hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      (F.finite_toSet.isClosed_biUnion fun e' _ ↦ (((((continuous_apply e'.1).comp_continuousOn
        hx_t₂).sub ((continuous_apply e'.2).comp_continuousOn hx_t₂)).norm).sub
        (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
          hΦ_cont))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have h0_mem : (0 : ℝ) ∈ K := by
    refine ⟨⟨le_rfl, ht₂_ioo.1.le⟩, Or.inl ?_⟩
    have h2 : c_min ≤ ‖x₀ e₀.1 - x₀ e₀.2‖ :=
      (min_le_left _ _).trans (minDist_le_norm x₀ (mem_upperPairs.mp (hE_sub he₀)).ne)
    refine (pow_le_pow_left₀ (half_pos hc_pos).le ((half_lt_self hc_pos).le.trans h2) 2).trans ?_
    dsimp only [Φ]; rw [hx_zero]; exact norm_sq_le_clusterPairEnergy (Or.inr (Or.inl he₀))
  let t₁ := sSup K; have hb_K : BddAbove K := ⟨t₂, fun _ (hu : _ ∈ K) ↦ hu.1.2⟩
  have ht₁_mem : t₁ ∈ K := hK_closed.csSup_mem ⟨0, h0_mem⟩ hb_K
  have ht₂_not_K : t₂ ∉ K := by
    rintro ⟨_, h1 | ⟨e', he', h2⟩⟩ <;> [linarith; linarith [hcard_contra ht₂_icc hΦ_t₂_lt e' he']]
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ ht₂_not_K (heq ▸ ht₁_mem)
  have hmono : StrictMonoOn Φ (Icc t₁ t₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂)
      (hΦ_cont.mono (Icc_subset_Icc_left ht₁_mem.1.1)) fun s hs_int ↦ ?_
    rw [interior_Icc] at hs_int; rcases mem_Ioo.mp hs_int with ⟨hs_lt1, hs_lt2⟩
    have hs_ioo : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht₁_mem.1.1 hs_lt1, lt_trans hs_lt2 ht₂_ioo.2⟩
    have hs_icc : s ∈ Icc 0 T := ⟨hs_ioo.1.le, hs_ioo.2.le⟩
    have hs_not_K : s ∉ K := fun hsK ↦ not_lt.mpr (le_csSup hb_K hsK) hs_lt1
    have hs_t₂ : s ∈ Icc 0 t₂ := ⟨hs_ioo.1.le, le_of_lt hs_lt2⟩
    have hΦs_lt : Φ s < r_mid ^ 2 := not_le.mp fun hge ↦ hs_not_K ⟨hs_t₂, Or.inl hge⟩
    have hgap_s : ∀ e' ∈ F, M_gap * Real.sqrt (Φ s) ≤ ‖x s e'.1 - x s e'.2‖ :=
      fun e' he' ↦ (not_le.mp fun hle ↦ hs_not_K ⟨hs_t₂, Or.inr ⟨e', he', hle⟩⟩).le
    have hR_le_θ : Real.sqrt (Φ s) ≤ θ := by
      have h1 : Real.sqrt (Φ s) < r_mid :=
        (Real.sqrt_lt_sqrt (clusterPairEnergy_pos hE_sub ⟨e₀, he₀⟩ (hx_nc s hs_icc)).le
          hΦs_lt).trans_eq (Real.sqrt_sq (half_pos hc_pos).le)
      exact (h1.le.trans (half_lt_self hc_pos).le).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨_, hd_E, hd_pos⟩ := hasDerivAt_clusterPairEnergy_pos hκ₃ hE_sub ⟨e₀, he₀⟩
      (hW_sim s hs_icc) (hx_nc s hs_icc) rfl (hx_deriv s hs_ioo) hR_le_θ hgap_s
    rwa [hd_E.deriv]
  have hΦ_t₁_lt : Φ t₁ < r_mid ^ 2 :=
    (hmono ⟨le_rfl, ht₁_lt_t₂.le⟩ ⟨ht₁_lt_t₂.le, le_rfl⟩ ht₁_lt_t₂).trans hΦ_t₂_lt
  have ht₁_icc : t₁ ∈ Icc 0 T := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₂_ioo.2.le⟩
  rcases ht₁_mem.2 with hge | ⟨e', he', _⟩ <;>
    [linarith; linarith [hcard_contra ht₁_icc hΦ_t₁_lt e' he']]

/-- **Lemma 5.3 (`\label{L5.3}`, `SIR.tex` lines 1013–1028)**: Backward propagation of positive
lower bounds for ordered relative distances along a global classical solution `(W, x)`. -/
theorem lemma_5_3_backward_prop {N d : ℕ} {P : FlockInteraction N} (hκ₃ : 0 < P.κ₃)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx₀ : 0 < minDist x₀) {W : ℝ → Fin N → SIRCompartment}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    {p : ℕ} (hp : p + 1 < numPairs N) {δ_next : ℝ} (hδ_next : 0 < δ_next)
    (hnext : ∀ t ≥ 0, δ_next ≤ orderedDist (x t) (p + 1)) :
    ∃ δ_p > 0, ∀ t ≥ 0, δ_p ≤ orderedDist (x t) p := by
  obtain ⟨δ_p, hδ_p, hunif⟩ := lemma_5_3_backward_prop_uniform P hκ₃ hx₀ hp hδ_next
  exact ⟨δ_p, hδ_p, fun t ht ↦ hunif ht hSol.x_zero (fun s hs i ↦ hSol.mem_simplex hs.1 i)
    (fun s hs ↦ hSol.noncollisional hs.1) (hSol.continuousOn_x.mono Icc_subset_Ici_self)
    (fun s hs i ↦ hSol.hasDerivAt_x hs.1 i) (fun s hs ↦ hnext s hs.1) t ⟨ht, le_rfl⟩⟩

private lemma orderedDist_lower_uniform_aux {N d : ℕ} (P : FlockInteraction N) (hκ₃ : 0 < P.κ₃)
    {x₀ : Cfg N d} (hx₀ : 0 < minDist x₀) :
    ∀ k ≤ numPairs N - 1, ∃ δ > 0, ∀ {T : ℝ}, 0 ≤ T → ∀ {W : ℝ → Fin N → SIRCompartment}
      {x : ℝ → Cfg N d}, x 0 = x₀ → (∀ t ∈ Icc 0 T, ∀ i, W t i ∈ epidemicSimplex) →
      (∀ t ∈ Icc 0 T, IsNoncollisional (x t)) → ContinuousOn x (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) →
      ∀ t ∈ Icc 0 T, δ ≤ orderedDist (x t) (numPairs N - 1 - k)
  | 0, _ => by
      refine ⟨maxDistLowerBound P x₀, maxDistLowerBound_pos hκ₃ hx₀, ?_⟩
      intro T hT W x hx0 hW hnc hcont hder t ht; rw [Nat.sub_zero, orderedDist_last P.hN]
      exact lemma_5_2_maxDist_lower_uniform P hκ₃ hx₀ hT hx0 hW hnc hcont hder t ht
  | k + 1, hk => by
      have hQ : 0 < numPairs N := numPairs_pos P.hN
      obtain ⟨δ_next, hδ_next, hih⟩ :=
        orderedDist_lower_uniform_aux P hκ₃ hx₀ k (Nat.le_of_succ_le hk)
      have hp : (numPairs N - 1 - (k + 1)) + 1 < numPairs N := by omega
      obtain ⟨δ_p, hδ_p, hback⟩ := lemma_5_3_backward_prop_uniform P hκ₃ hx₀ hp hδ_next
      refine ⟨δ_p, hδ_p, ?_⟩; intro T hT W x hx0 hW hnc hcont hder t ht
      refine hback hT hx0 hW hnc hcont hder (fun s hs ↦ ?_) t ht
      rw [show (numPairs N - 1 - (k + 1)) + 1 = numPairs N - 1 - k by omega]
      exact hih hT hx0 hW hnc hcont hder s hs

/-- Uniform compact-interval version of Theorem 5.1 Part 1: `δ₁ > 0` depends only on `(P, x₀)`. -/
theorem theorem_5_1_lower_uniform {N d : ℕ} (P : FlockInteraction N) (hκ₃ : 0 < P.κ₃)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : 0 < minDist x₀) :
    ∃ δ₁ > 0, ∀ {T : ℝ} (_hT : 0 ≤ T) {W : ℝ → Fin N → SIRCompartment}
      {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)},
      x 0 = x₀ →
      (∀ t ∈ Icc 0 T, ∀ i, W t i ∈ epidemicSimplex) →
      (∀ t ∈ Icc 0 T, IsNoncollisional (x t)) →
      ContinuousOn x (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t) →
      ∀ t ∈ Icc 0 T, δ₁ ≤ minDist (x t) := by
  obtain ⟨δ₁, hδ₁, h0⟩ := orderedDist_lower_uniform_aux P hκ₃ hx₀ (numPairs N - 1) le_rfl
  refine ⟨δ₁, hδ₁, ?_⟩; intro T hT W x hx0 hW hnc hcont hder t ht
  simpa only [Nat.sub_self, orderedDist_zero P.hN] using h0 hT hx0 hW hnc hcont hder t ht

/-- **Theorem 5.1 Part 1 (`\label{T5.1}`, `SIR.tex` lines 848–853, 1034–1040)**: If
`0 < minDist x₀` along a global classical solution `(W, x)`, there exists a uniform positive
constant `δ₁ > 0` such that `δ₁ ≤ minDist (x t)` for all `t ≥ 0`. -/
theorem theorem_5_1_lower {N d : ℕ} {P : FlockInteraction N}
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx₀ : 0 < minDist x₀) {W : ℝ → Fin N → SIRCompartment}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    ∃ δ₁ > 0, ∀ t ≥ 0, δ₁ ≤ minDist (x t) := by
  by_cases hκ₃ : 0 < P.κ₃
  · obtain ⟨δ₁, hδ₁, hunif⟩ := theorem_5_1_lower_uniform P hκ₃ hx₀
    exact ⟨δ₁, hδ₁, fun t ht ↦ hunif ht hSol.x_zero (fun s hs i ↦ hSol.mem_simplex hs.1 i)
      (fun s hs ↦ hSol.noncollisional hs.1) (hSol.continuousOn_x.mono Icc_subset_Ici_self)
      (fun s hs i ↦ hSol.hasDerivAt_x hs.1 i) t ⟨ht, le_rfl⟩⟩
  · have hκ₃_eq : P.κ₃ = 0 := le_antisymm (not_lt.mp hκ₃) P.hκ₃
    by_cases hκ₂ : 0 < P.κ₂
    · exact False.elim (not_isSIRFlockSolution_of_kappa3_zero_kappa2_pos hκ₃_eq hκ₂ hSol)
    · have hκ₂_eq : P.κ₂ = 0 := le_antisymm (not_lt.mp hκ₂) P.hκ₂
      refine ⟨minDist x₀, hx₀, fun t ht ↦ ?_⟩
      have hx_eq : x t = x₀ := by
        refine funext fun i ↦ ?_
        have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u ↦ x u i) 0 (Icc 0 t) s :=
          fun s hs ↦ by
            have h0 : posDeriv P (W s) (x s) i = 0 := by simp [posDeriv_def, hκ₂_eq, hκ₃_eq]
            exact h0 ▸ (hSol.hasDerivWithinAt_x hs.1 i).mono Icc_subset_Ici_self
        have heq := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hd ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
        simpa only [hSol.x_zero] using heq
      rw [hx_eq]

end Papers.arxiv_2110_15539
