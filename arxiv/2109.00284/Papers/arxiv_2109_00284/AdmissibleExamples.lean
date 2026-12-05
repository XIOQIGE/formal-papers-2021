module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.AdmissibleDomains

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Examples of Upper/Lower Maps and Admissible Domains (`Section 3.2`)

Taylor-theorem criteria for upper and lower maps, first-derivative criteria (`Example (1)`),
power-type
maps $h(x) \sim a x^r$ for $r > 1$, $r = 1$, and $0 < r < 1$ (`Example (2)`), admissibility of
standard quadratic domains $\mathcal{R}_C$ (`Example (3)`),
and logarithmic maps $h(x) = (\log x)^\delta$ (`Example (4)`) for
*Linearization of complex hyperbolic Dulac germs* (`arXiv:2109.00284`), proved under standard Lean
axioms.

## Source correspondence

* Section 3.2 (`main.tex`, lines 546–692).
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Threshold Validity and General Taylor-Theorem Criteria -/

private lemma isValidThreshold_of_le {β : ℂ} {ε : ℝ} {k : ℕ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hv : IsValidThreshold β ε k t₁) : IsValidThreshold β ε k t₂ := by
  rw [isValidThreshold_iff] at hv ⊢
  exact ⟨hv.1.trans_le hle, fun x hx ↦ hv.2.1 x (hle.trans hx),
    fun him x hx ↦ hv.2.2.1 him x (hle.trans hx),
    fun him x hx ↦ hv.2.2.2 him x (hle.trans hx)⟩

private lemma isValidThreshold_conj_iff {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} :
    IsValidThreshold (starRingEnd ℂ β) ε k t ↔ IsValidThreshold β ε k t := by
  simp only [isValidThreshold_iff, driftLower_def, Complex.conj_re, Complex.conj_im]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h1, h2, fun him x hx ↦ by simpa using h4 (by linarith only [him]) x hx,
      fun him x hx ↦ by simpa using h3 (by linarith only [him]) x hx⟩

private lemma isUpperMap_of_le {β : ℂ} {ε : ℝ} {k : ℕ} {t₁ t₂ : ℝ} {h : ℝ → ℝ} (hle : t₁ ≤ t₂)
    (hu : IsUpperMap β ε k t₁ h) : IsUpperMap β ε k t₂ h := by
  have hsub : Set.Ici t₂ ⊆ Set.Ici t₁ := fun _ hx ↦ hle.trans hx
  rw [isUpperMap_iff] at hu ⊢
  refine ⟨isValidThreshold_of_le hle hu.1, ?_⟩
  split_ifs with hneg <;> simp only [hneg, ↓reduceIte] at hu
  · exact hu.2.elim (fun hm ↦ .inl (hm.mono hsub))
      (fun ⟨ha, hi⟩ ↦ .inr ⟨ha.mono hsub, fun x hx ↦ hi x (hle.trans hx)⟩)
  · exact ⟨hu.2.1.mono hsub, fun x hx ↦ hu.2.2 x (hle.trans hx)⟩

private lemma isLowerMap_of_le {β : ℂ} {ε : ℝ} {k : ℕ} {t₁ t₂ : ℝ} {h : ℝ → ℝ} (hle : t₁ ≤ t₂)
    (hl : IsLowerMap β ε k t₁ h) : IsLowerMap β ε k t₂ h := by
  have hsub : Set.Ici t₂ ⊆ Set.Ici t₁ := fun _ hx ↦ hle.trans hx
  rw [isLowerMap_iff] at hl ⊢
  refine ⟨isValidThreshold_of_le hle hl.1, ?_⟩
  split_ifs with hpos <;> simp only [hpos, ↓reduceIte] at hl
  · exact hl.2.elim (fun ha ↦ .inl (ha.mono hsub))
      (fun ⟨hm, hi⟩ ↦ .inr ⟨hm.mono hsub, fun x hx ↦ hi x (hle.trans hx)⟩)
  · exact ⟨hl.2.1.mono hsub, fun x hx ↦ hl.2.2 x (hle.trans hx)⟩

private lemma iteratedDerivWithin_subset' {n : ℕ} {f : ℝ → ℝ} {s u : Set ℝ} {x : ℝ}
    (hsu : s ⊆ u) (hs : UniqueDiffOn ℝ s) (hu : UniqueDiffOn ℝ u)
    (hf : ContDiffOn ℝ n f u) (hx : x ∈ s) :
    iteratedDerivWithin n f s x = iteratedDerivWithin n f u x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsu hs hu hf hx]

private lemma isLowerMap_conj_neg {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} {h : ℝ → ℝ}
    (hu : IsUpperMap (starRingEnd ℂ β) ε k t (-h)) : IsLowerMap β ε k t h := by
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, neg_neg] using
    isLowerMap_conj_neg_of_isUpperMap hu

/-- For every $\beta \in \mathbb{C}^+$, $\varepsilon > 0$, and $k \in \mathbb{N}$, every
sufficiently large threshold $t > \exp^{\circ k}(0)$ satisfies `IsValidThreshold β ε k t`. -/
theorem eventually_isValidThreshold {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ t₀ > Real.iteratedExp k 0, ∀ t ≥ t₀, IsValidThreshold β ε k t := by
  let c : ℝ := if β.im = 0 then β.re else min β.re |β.im|
  have hc : 0 < c := by dsimp [c]; split_ifs with h0; exacts [hβ, lt_min hβ (abs_pos.mpr h0)]
  rcases Metric.tendsto_atTop.mp (tendsto_decayBound_atTop hε k) c hc with ⟨R, hR⟩
  refine ⟨max (Real.iteratedExp k 0 + 1) R,
    by linarith [le_max_left (Real.iteratedExp k 0 + 1) R], fun t ht ↦ ?_⟩
  have hexp_t : Real.iteratedExp k 0 < t := by
    linarith [le_max_left (Real.iteratedExp k 0 + 1) R, ht]
  have hM_lt : ∀ x ≥ t, decayBound ε k x < c := fun x hx ↦ by
    have hdist := hR x (((le_max_right (Real.iteratedExp k 0 + 1) R).trans ht).trans hx)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (decayBound_pos ε (hexp_t.trans_le hx))] at hdist
  rw [isValidThreshold_iff]
  refine ⟨hexp_t, fun x hx ↦ ?_, fun him x hx ↦ ?_, fun him x hx ↦ ?_⟩
  · rw [driftLower_def]
    have hcb : c ≤ β.re := by dsimp [c]; split_ifs <;> simp
    linarith only [hM_lt x hx, hcb]
  · have hc_im : c ≤ β.im := by
      dsimp [c]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 him.ne']
      exact (min_le_right _ _).trans_eq (abs_of_pos him)
    linarith only [hM_lt x hx, hc_im]
  · have hc_im : c ≤ -β.im := by
      dsimp [c]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 him.ne]
      exact (min_le_right _ _).trans_eq (abs_of_neg him)
    linarith only [hM_lt x hx, hc_im]

private lemma sum_taylor_le_sub {h : ℝ → ℝ} {t x ρ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hρ : 0 < ρ) (htx : t ≤ x) (hcd : ContDiffOn ℝ n h (Set.Ici t))
    (hmono_n : MonotoneOn (iteratedDerivWithin n h (Set.Ici t)) (Set.Ici t)) :
    ∑ i ∈ Finset.Icc 1 n, (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i ≤
      h (x + ρ) - h x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hx_ne : x ≠ x + ρ := by linarith only [hρ]
  have hsub : Set.uIcc x (x + ρ) ⊆ Set.Ici t := by
    rw [Set.uIcc_of_le (by linarith only [hρ])]; exact fun y hy ↦ htx.trans hy.1
  have hcd_uIcc : ContDiffOn ℝ (m + 1) h (Set.uIcc x (x + ρ)) := by
    rw [← Nat.cast_add_one]; exact hcd.mono hsub
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx_ne hcd_uIcc
  rw [Set.uIoo_of_le (by linarith only [hρ])] at hx'
  have htaylor_eq : taylorWithinEval h m (Set.uIcc x (x + ρ)) x (x + ρ) =
      h x + ∑ i ∈ Finset.Icc 1 m,
        (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i := by
    rw [taylor_within_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
      Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hid := iteratedDerivWithin_subset' hsub (uniqueDiffOn_uIcc hx_ne) (uniqueDiffOn_Ici t)
      (hcd.of_le (mod_cast (by omega : i ≤ m + 1))) Set.left_mem_uIcc
    rw [hid, smul_eq_mul, add_sub_cancel_left, div_eq_inv_mul]; ring
  have hcd_at : ContDiffAt ℝ (m + 1 : ℕ) h x' :=
    (hcd.mono Set.Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds (htx.trans_lt hx'.1))
  have hderiv_eq : iteratedDerivWithin (m + 1) h (Set.Ici t) x' = iteratedDeriv (m + 1) h x' :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici t) hcd_at
      (Set.mem_Ici.mpr (htx.trans hx'.1.le))
  have hle_deriv : iteratedDerivWithin (m + 1) h (Set.Ici t) x ≤ iteratedDeriv (m + 1) h x' := by
    rw [← hderiv_eq]
    exact hmono_n (Set.mem_Ici.mpr htx) (Set.mem_Ici.mpr (htx.trans hx'.1.le)) hx'.1.le
  have hrem_ge :
      (iteratedDerivWithin (m + 1) h (Set.Ici t) x / ((m + 1).factorial : ℝ)) * ρ ^ (m + 1) ≤
        h (x + ρ) - taylorWithinEval h m (Set.uIcc x (x + ρ)) x (x + ρ) := by
    rw [hrem, add_sub_cancel_left]
    have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    simpa [Nat.factorial, div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_deriv (pow_nonneg hρ.le (m + 1)))
        hfac.le
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  linarith only [htaylor_eq, hrem_ge]

/-- Sufficient Taylor-polynomial condition (`\label{eq:Condition4}`, `main.tex:560-575`) for an
upper map when $\Im(\beta) \ge 0$. -/
theorem upperMap_of_taylor_im_nonneg {β : ℂ} (hβ : 0 ≤ β.im) {ε : ℝ} (hε : 0 < ε)
    {k n : ℕ} (hn : 1 ≤ n) {t ρ : ℝ} (hvalid : IsValidThreshold β ε k t)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < driftLower β ε k t) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ n h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (hmono_n : MonotoneOn (iteratedDerivWithin n h (Set.Ici t)) (Set.Ici t))
    (htaylor : ∀ x ≥ t, β.im + decayBound ε k x ≤
      ∑ i ∈ Finset.Icc 1 n, (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i) :
    IsUpperMap β ε k t h := by
  rw [isUpperMap_iff, ite_eq_right_iff.mpr fun hneg ↦ absurd hneg (not_lt.mpr hβ)]
  refine ⟨hvalid, hmono, fun x hx ↦ ?_⟩
  have hvt := isValidThreshold_iff.mp hvalid
  have hρ_le_x : ρ ≤ driftLower β ε k x :=
    hρ_lt.le.trans ((driftLower_strictMonoOn β hε k).monotoneOn hvt.1 (hvt.1.trans_le hx) hx)
  have hle_h : h (x + ρ) ≤ h (x + driftLower β ε k x) :=
    hmono (Set.mem_Ici.mpr (by linarith only [hx, hρ_pos]))
      (Set.mem_Ici.mpr (by linarith only [hx, hvt.2.1 x hx])) (by linarith only [hρ_le_x])
  linarith only [htaylor x hx, sum_taylor_le_sub hn hρ_pos hx hcd hmono_n, hle_h]

/-- Sufficient Taylor-polynomial condition (`\label{eq:Condition9}`, `main.tex:577-581`) for a
decreasing upper map when $\Im(\beta) < 0$. -/
theorem upperMap_of_taylor_im_neg {β : ℂ} (hβ : β.im < 0) {ε : ℝ} (hε : 0 < ε)
    {k n : ℕ} (hn : 1 ≤ n) {t ρ : ℝ} (hvalid : IsValidThreshold β ε k t)
    (hρ : driftUpper β ε k t < ρ) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ n h (Set.Ici t)) (hanti : AntitoneOn h (Set.Ici t))
    (hmono_n : MonotoneOn (iteratedDerivWithin n h (Set.Ici t)) (Set.Ici t))
    (htaylor : ∀ x ≥ t, β.im + decayBound ε k x ≤
      ∑ i ∈ Finset.Icc 1 n, (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i) :
    IsUpperMap β ε k t h := by
  rw [isUpperMap_iff, ite_eq_left_iff.mpr fun hnot ↦ absurd hβ hnot]
  refine ⟨hvalid, .inr ⟨hanti, fun x hx ↦ ?_⟩⟩
  have hvt := isValidThreshold_iff.mp hvalid
  have hdu_pos : 0 < driftUpper β ε k t :=
    (hvt.2.1 t le_rfl).trans_le (driftLower_le_driftUpper β ε hvt.1)
  have hρ_pos : 0 < ρ := hdu_pos.trans hρ
  have hdu_le : driftUpper β ε k x ≤ ρ :=
    ((driftUpper_strictAntiOn β hε k).antitoneOn hvt.1 (hvt.1.trans_le hx) hx).trans hρ.le
  have hdu_x_pos : 0 < driftUpper β ε k x :=
    (hvt.2.1 x hx).trans_le (driftLower_le_driftUpper β ε (hvt.1.trans_le hx))
  have hle_h : h (x + ρ) ≤ h (x + driftUpper β ε k x) :=
    hanti (Set.mem_Ici.mpr (by linarith only [hx, hdu_x_pos]))
      (Set.mem_Ici.mpr (by linarith only [hx, hρ_pos])) (by linarith only [hdu_le])
  linarith only [htaylor x hx, sum_taylor_le_sub hn hρ_pos hx hcd hmono_n, hle_h]

private lemma sum_taylor_neg_ge {β : ℂ} {ε : ℝ} {k n : ℕ} {t ρ : ℝ} {h : ℝ → ℝ}
    (htaylor : ∀ x ≥ t,
      ∑ i ∈ Finset.Icc 1 n, (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i ≤
        β.im - decayBound ε k x) :
    ∀ x ≥ t, (starRingEnd ℂ β).im + decayBound ε k x ≤
      ∑ i ∈ Finset.Icc 1 n,
        (iteratedDerivWithin i (-h) (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i := by
  intro x hx
  have hsum_neg : ∑ i ∈ Finset.Icc 1 n,
      (iteratedDerivWithin i (-h) (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i =
      -(∑ i ∈ Finset.Icc 1 n,
        (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDerivWithin_neg]; ring
  rw [hsum_neg, Complex.conj_im]; linarith only [htaylor x hx]

/-- Sufficient Taylor-polynomial condition (`main.tex:583-588`) for an increasing lower map when
$\Im(\beta) > 0$, deduced by conjugation and negation from `upperMap_of_taylor_im_neg`. -/
theorem lowerMap_of_taylor_im_pos {β : ℂ} (hβ : 0 < β.im) {ε : ℝ} (hε : 0 < ε)
    {k n : ℕ} (hn : 1 ≤ n) {t ρ : ℝ} (hvalid : IsValidThreshold β ε k t)
    (hρ : driftUpper β ε k t < ρ) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ n h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (hanti_n : AntitoneOn (iteratedDerivWithin n h (Set.Ici t)) (Set.Ici t))
    (htaylor : ∀ x ≥ t,
      ∑ i ∈ Finset.Icc 1 n, (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i ≤
        β.im - decayBound ε k x) :
    IsLowerMap β ε k t h :=
  isLowerMap_conj_neg <| upperMap_of_taylor_im_neg (by simp [hβ]) hε hn
    (isValidThreshold_conj_iff.mpr hvalid) (by simpa [driftUpper_def] using hρ)
    (h := -h) hcd.neg hmono.neg (fun x hx y hy hxy ↦ by
      simp only [iteratedDerivWithin_neg]; exact neg_le_neg (hanti_n hx hy hxy))
    (sum_taylor_neg_ge htaylor)

/-- Sufficient Taylor-polynomial condition (`\label{eq:cond5}`, `main.tex:590-595`) for a lower
map when $\Im(\beta) \le 0$, deduced by conjugation and negation from
`upperMap_of_taylor_im_nonneg`. -/
theorem lowerMap_of_taylor_im_nonpos {β : ℂ} (hβ : β.im ≤ 0) {ε : ℝ} (hε : 0 < ε)
    {k n : ℕ} (hn : 1 ≤ n) {t ρ : ℝ} (hvalid : IsValidThreshold β ε k t)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < driftLower β ε k t) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ n h (Set.Ici t)) (hanti : AntitoneOn h (Set.Ici t))
    (hanti_n : AntitoneOn (iteratedDerivWithin n h (Set.Ici t)) (Set.Ici t))
    (htaylor : ∀ x ≥ t,
      ∑ i ∈ Finset.Icc 1 n, (iteratedDerivWithin i h (Set.Ici t) x / (i.factorial : ℝ)) * ρ ^ i ≤
        β.im - decayBound ε k x) :
    IsLowerMap β ε k t h :=
  isLowerMap_conj_neg <| upperMap_of_taylor_im_nonneg (by simp [hβ]) hε hn
    (isValidThreshold_conj_iff.mpr hvalid) hρ_pos (by simpa [driftLower_def] using hρ_lt)
    (h := -h) hcd.neg hanti.neg (fun x hx y hy hxy ↦ by
      simp only [iteratedDerivWithin_neg]; exact neg_le_neg (hanti_n hx hy hxy))
    (sum_taylor_neg_ge htaylor)

/-! ### 2. Example (1): First-Derivative Criteria -/

private lemma upperMap_of_eventually_deriv_ge {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : 0 ≤ β.im)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t m : ℝ} {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (hm : β.im / β.re < m) (hge : ∀ᶠ y in atTop, m ≤ derivWithin h (Set.Ici t) y) :
    ∃ t' ≥ t, IsUpperMap β ε k t' h := by
  obtain ⟨t₀, _, ht₀⟩ := eventually_isValidThreshold hβ_re hε k
  have hev_ineq : ∀ᶠ x in atTop, β.im + decayBound ε k x ≤ m * driftLower β ε k x := by
    have h1 : Tendsto (fun x : ℝ ↦ β.im + decayBound ε k x) atTop (𝓝 β.im) := by
      simpa using tendsto_const_nhds.add (tendsto_decayBound_atTop hε k)
    have h2 : Tendsto (fun x : ℝ ↦ m * driftLower β ε k x) atTop (𝓝 (m * β.re)) :=
      (tendsto_driftLower_atTop β hε k).const_mul m
    filter_upwards
      [(h2.sub h1).eventually (Ioi_mem_nhds (sub_pos.mpr ((div_lt_iff₀ hβ_re).mp hm)))]
      with x hx
    linarith only [Set.mem_Ioi.mp hx]
  rw [eventually_atTop] at hge hev_ineq
  rcases hge with ⟨R₁, hR₁⟩; rcases hev_ineq with ⟨R₂, hR₂⟩
  let t' : ℝ := max (max t t₀) (max R₁ R₂)
  have htt' : t ≤ t' := (le_max_left t t₀).trans (le_max_left _ _)
  have hvalid : IsValidThreshold β ε k t' := ht₀ t' ((le_max_right t t₀).trans (le_max_left _ _))
  have hvt := isValidThreshold_iff.mp hvalid
  have hdiff : DifferentiableOn ℝ h (Set.Ici t) := hcd.differentiableOn (by simp)
  refine ⟨t', htt', isUpperMap_iff.mpr ⟨hvalid, ?_⟩⟩
  rw [ite_eq_right_iff.mpr fun hneg ↦ absurd hneg (not_lt.mpr hβ_im)]
  refine ⟨hmono.mono fun _ hx ↦ htt'.trans hx, fun x hx ↦ ?_⟩
  have hxt : t ≤ x := htt'.trans hx
  have hd_pos : 0 < driftLower β ε k x := hvt.2.1 x hx
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (derivWithin h (Set.Ici t))
    (by linarith only [hd_pos] : x < x + driftLower β ε k x)
    (hcd.continuousOn.mono fun y hy ↦ hxt.trans hy.1)
    fun y hy ↦ ((hdiff y (hxt.trans_lt hy.1).le).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds (hxt.trans_lt hy.1))
  rw [add_sub_cancel_left] at hslope
  have hcm : m ≤ derivWithin h (Set.Ici t) c :=
    hR₁ c (((le_max_left R₁ R₂).trans (le_max_right _ _)).trans (hx.trans hc.1.le))
  have hm_eq : h (x + driftLower β ε k x) - h x =
      derivWithin h (Set.Ici t) c * driftLower β ε k x :=
    (div_eq_iff hd_pos.ne').mp hslope.symm
  have hmul := mul_le_mul_of_nonneg_right hcm hd_pos.le
  linarith only [hR₂ x (((le_max_right R₁ R₂).trans (le_max_right _ _)).trans hx), hmul, hm_eq]

/-- Example (1.1) (`\label{eq:hprime_frac}`, `main.tex:604-612`): if $\Im(\beta) \ge 0$ and
$h'(x) \to L > \Im(\beta)/\Re(\beta)$ as $x \to +\infty$, then `h` is eventually an upper map
of type $(\beta, \varepsilon, k)$. -/
theorem upperMap_of_tendsto_deriv_gt {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : 0 ≤ β.im)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t L : ℝ} {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (htend : Tendsto (derivWithin h (Set.Ici t)) atTop (𝓝 L))
    (hL : β.im / β.re < L) : ∃ t' ≥ t, IsUpperMap β ε k t' h :=
  upperMap_of_eventually_deriv_ge hβ_re hβ_im hε k hcd hmono (m := (β.im / β.re + L) / 2)
    (by linarith only [hL]) (htend.eventually (Ici_mem_nhds (by linarith only [hL])))

/-- Example (1.2) (`main.tex:614-616`): if $\Im(\beta) \ge 0$ and $h'(x) \to +\infty$ as
$x \to +\infty$, then `h` is eventually an upper map of type $(\beta, \varepsilon, k)$. -/
theorem upperMap_of_tendsto_deriv_atTop {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : 0 ≤ β.im)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t : ℝ} {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (htend : Tendsto (derivWithin h (Set.Ici t)) atTop atTop) :
    ∃ t' ≥ t, IsUpperMap β ε k t' h :=
  upperMap_of_eventually_deriv_ge hβ_re hβ_im hε k hcd hmono (lt_add_one (β.im / β.re))
    (htend.eventually (eventually_ge_atTop (β.im / β.re + 1)))

/-- Example (1), $\Im(\beta) < 0$ (`main.tex:619`): any increasing map on `[t, +∞)` restricts to
an upper map of type $(\beta, \varepsilon, k)$. -/
theorem upperMap_of_monotone_im_neg {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im < 0)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t : ℝ} {h : ℝ → ℝ} (hmono : MonotoneOn h (Set.Ici t)) :
    ∃ t' ≥ t, IsUpperMap β ε k t' h := by
  obtain ⟨t₀, _, ht₀⟩ := eventually_isValidThreshold hβ_re hε k
  refine ⟨max t t₀, le_max_left t t₀, isUpperMap_iff.mpr ⟨ht₀ _ (le_max_right t t₀), ?_⟩⟩
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hβ_im hnot]
  exact .inl (hmono.mono fun _ hx ↦ (le_max_left t t₀).trans hx)

/-- Symmetric Example (1.1) for lower maps (`main.tex:623`): if $\Im(\beta) \le 0$ and
$h'(x) \to L < \Im(\beta)/\Re(\beta)$ as $x \to +\infty$, then `h` is eventually a lower map
of type $(\beta, \varepsilon, k)$. -/
theorem lowerMap_of_tendsto_deriv_lt {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im ≤ 0)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t L : ℝ} {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hanti : AntitoneOn h (Set.Ici t))
    (htend : Tendsto (derivWithin h (Set.Ici t)) atTop (𝓝 L))
    (hL : L < β.im / β.re) : ∃ t' ≥ t, IsLowerMap β ε k t' h := by
  have htend' : Tendsto (derivWithin (-h) (Set.Ici t)) atTop (𝓝 (-L)) :=
    htend.neg.congr fun x ↦ by rw [derivWithin.neg]
  obtain ⟨t', htt', hu⟩ := upperMap_of_tendsto_deriv_gt (β := starRingEnd ℂ β) (by simpa)
    (by simpa using hβ_im) hε k (h := -h) hcd.neg hanti.neg htend' (by
      rw [Complex.conj_im, Complex.conj_re, neg_div]; exact neg_lt_neg hL)
  exact ⟨t', htt', isLowerMap_conj_neg hu⟩

/-- Symmetric Example (1.2) for lower maps (`main.tex:623`): if $\Im(\beta) \le 0$ and
$h'(x) \to -\infty$ as $x \to +\infty$, then `h` is eventually a lower map of type
$(\beta, \varepsilon, k)$. -/
theorem lowerMap_of_tendsto_deriv_atBot {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im ≤ 0)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t : ℝ} {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hanti : AntitoneOn h (Set.Ici t))
    (htend : Tendsto (derivWithin h (Set.Ici t)) atTop atBot) :
    ∃ t' ≥ t, IsLowerMap β ε k t' h := by
  have htend' : Tendsto (derivWithin (-h) (Set.Ici t)) atTop atTop :=
    (tendsto_neg_atBot_atTop.comp htend).congr fun x ↦ by rw [derivWithin.neg]; rfl
  obtain ⟨t', htt', hu⟩ := upperMap_of_tendsto_deriv_atTop (β := starRingEnd ℂ β) (by simpa)
    (by simpa using hβ_im) hε k (h := -h) hcd.neg hanti.neg htend'
  exact ⟨t', htt', isLowerMap_conj_neg hu⟩

/-- Symmetric Example (1) when $\Im(\beta) > 0$ (`main.tex:623`): any decreasing map on
`[t, +∞)` restricts to a lower map of type $(\beta, \varepsilon, k)$. -/
theorem lowerMap_of_antitone_im_pos {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : 0 < β.im)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t : ℝ} {h : ℝ → ℝ} (hanti : AntitoneOn h (Set.Ici t)) :
    ∃ t' ≥ t, IsLowerMap β ε k t' h := by
  obtain ⟨t', htt', hu⟩ := upperMap_of_monotone_im_neg (β := starRingEnd ℂ β) (by simpa)
    (by simpa using hβ_im) hε k (h := -h) hanti.neg
  exact ⟨t', htt', isLowerMap_conj_neg hu⟩

/-! ### 3. Example (2): Maps of Power Type `h(x) ~ ± a x^r` (`r > 0`) -/

/-- Example (2.1) (`\label{eq:hii}`, `main.tex:628-631`): if $a > 0$, $r > 1$, and $h$ is
$\mathcal{C}^1$ and increasing on $[t, \infty)$ with $h'(x) \sim a r x^{r-1}$ as $x \to +\infty$,
then `h` is eventually an upper map of type $(\beta, \varepsilon, k)$. (The derivative asymptotic
`h'(x) ~ a r x^{r-1}` from `\eqref{eq:hii}` suffices directly without assuming
`h(x) ~ a x^r`.) -/
theorem upperMap_of_asymptotic_rpow_gt_one {β : ℂ} (hβ_re : 0 < β.re) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {t a r : ℝ} (ha : 0 < a) (hr : 1 < r) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (hderiv : Tendsto (fun x ↦ derivWithin h (Set.Ici t) x / (a * r * x ^ (r - 1)))
      atTop (𝓝 1)) :
    ∃ t' ≥ t, IsUpperMap β ε k t' h := by
  by_cases hneg : β.im < 0
  · exact upperMap_of_monotone_im_neg hβ_re hneg hε k hmono
  · have hpow : Tendsto (fun x : ℝ ↦ a * r * x ^ (r - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hr)).const_mul_atTop (mul_pos ha (by linarith only [hr]))
    have htend : Tendsto (derivWithin h (Set.Ici t)) atTop atTop := by
      refine (Tendsto.pos_mul_atTop zero_lt_one hderiv hpow).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_mul_cancel₀ _
        (mul_pos (mul_pos ha (by linarith only [hr])) (Real.rpow_pos_of_pos hx _)).ne'
    exact upperMap_of_tendsto_deriv_atTop hβ_re (not_lt.mp hneg) hε k hcd hmono htend

/-- Symmetric Example (2.1) (`\label{eq:hiii}`, `main.tex:633-636`): if $a > 0$, $r > 1$, and $h$
is $\mathcal{C}^1$ and decreasing on $[t, \infty)$ with $h'(x) \sim -a r x^{r-1}$ as
$x \to +\infty$, then `h` is eventually a lower map of type $(\beta, \varepsilon, k)$. -/
theorem lowerMap_of_asymptotic_neg_rpow_gt_one {β : ℂ} (hβ_re : 0 < β.re) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {t a r : ℝ} (ha : 0 < a) (hr : 1 < r) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hanti : AntitoneOn h (Set.Ici t))
    (hderiv : Tendsto (fun x ↦ derivWithin h (Set.Ici t) x / (-a * r * x ^ (r - 1)))
      atTop (𝓝 1)) :
    ∃ t' ≥ t, IsLowerMap β ε k t' h := by
  have hderiv' : Tendsto (fun x ↦ derivWithin (-h) (Set.Ici t) x / (a * r * x ^ (r - 1)))
      atTop (𝓝 1) :=
    hderiv.congr fun x ↦ by rw [derivWithin.neg]; ring
  obtain ⟨t', htt', hu⟩ := upperMap_of_asymptotic_rpow_gt_one (β := starRingEnd ℂ β) (by simpa)
    hε k ha hr (h := -h) hcd.neg hanti.neg hderiv'
  exact ⟨t', htt', isLowerMap_conj_neg hu⟩

/-- Example (2.2), upper-map case (`r = 1`, `main.tex:640-641`): if $a > 0$, $h$ is
$\mathcal{C}^1$ and increasing on $[t, \infty)$ with $h'(x) \sim a$, and either $\Im(\beta) < 0$
or $\Im(\beta)/\Re(\beta) < a$, then `h` is eventually an upper map of type
$(\beta, \varepsilon, k)$. -/
theorem upperMap_of_asymptotic_linear {β : ℂ} (hβ_re : 0 < β.re) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {t a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (hderiv : Tendsto (fun x ↦ derivWithin h (Set.Ici t) x / a) atTop (𝓝 1))
    (hslope : β.im < 0 ∨ β.im / β.re < a) : ∃ t' ≥ t, IsUpperMap β ε k t' h := by
  by_cases hneg : β.im < 0
  · exact upperMap_of_monotone_im_neg hβ_re hneg hε k hmono
  · have htend : Tendsto (derivWithin h (Set.Ici t)) atTop (𝓝 a) := by
      simpa [div_mul_cancel₀ _ ha.ne'] using hderiv.mul_const a
    exact upperMap_of_tendsto_deriv_gt hβ_re (not_lt.mp hneg) hε k hcd hmono htend
      (hslope.resolve_left hneg)

/-- Example (2.2), lower-map case (`r = 1`, `main.tex:641`): if $a > 0$, $h$ is $\mathcal{C}^1$
and decreasing on $[t, \infty)$ with $h'(x) \sim -a$, and either $\Im(\beta) > 0$ or
$\Im(\beta)/\Re(\beta) > -a$, then `h` is eventually a lower map of type
$(\beta, \varepsilon, k)$. -/
theorem lowerMap_of_asymptotic_neg_linear {β : ℂ} (hβ_re : 0 < β.re) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {t a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.Ici t)) (hanti : AntitoneOn h (Set.Ici t))
    (hderiv : Tendsto (fun x ↦ derivWithin h (Set.Ici t) x / (-a)) atTop (𝓝 1))
    (hslope : 0 < β.im ∨ -a < β.im / β.re) : ∃ t' ≥ t, IsLowerMap β ε k t' h := by
  have hderiv' : Tendsto (fun x ↦ derivWithin (-h) (Set.Ici t) x / a) atTop (𝓝 1) :=
    hderiv.congr fun x ↦ by rw [derivWithin.neg]; ring
  have hslope' : (starRingEnd ℂ β).im < 0 ∨ (starRingEnd ℂ β).im / (starRingEnd ℂ β).re < a := by
    rw [Complex.conj_im, Complex.conj_re, neg_div]
    exact hslope.elim (fun h ↦ .inl (by linarith only [h])) (fun h ↦ .inr (by linarith only [h]))
  obtain ⟨t', htt', hu⟩ := upperMap_of_asymptotic_linear (β := starRingEnd ℂ β) (by simpa)
    hε k ha (h := -h) hcd.neg hanti.neg hderiv' hslope'
  exact ⟨t', htt', isLowerMap_conj_neg hu⟩

/-- Example (2.3), upper-map case ($0 < r < 1$, `main.tex:644`): if $\Im(\beta) = 0$, $0 < r < 1$,
$a > 0$, $h$ is $\mathcal{C}^2$ and increasing on $[t, \infty)$ with $h''$ increasing on
$[t, \infty)$, $h'(x) \sim a r x^{r-1}$, and $h''(x) \sim a r (r-1) x^{r-2}$, then `h` is
eventually an upper map of type $(\beta, \varepsilon, k)$. -/
theorem upperMap_of_asymptotic_rpow_lt_one {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im = 0)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t a r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha : 0 < a)
    {h : ℝ → ℝ} (hcd : ContDiffOn ℝ 2 h (Set.Ici t)) (hmono : MonotoneOn h (Set.Ici t))
    (hmono2 : MonotoneOn (iteratedDerivWithin 2 h (Set.Ici t)) (Set.Ici t))
    (hderiv1 : Tendsto (fun x ↦ derivWithin h (Set.Ici t) x / (a * r * x ^ (r - 1)))
      atTop (𝓝 1))
    (hderiv2 : Tendsto
      (fun x ↦ iteratedDerivWithin 2 h (Set.Ici t) x / (a * r * (r - 1) * x ^ (r - 2)))
      atTop (𝓝 1)) :
    ∃ t' ≥ t, IsUpperMap β ε k t' h := by
  let ρ : ℝ := β.re / 2
  have hρ_pos : 0 < ρ := half_pos hβ_re
  obtain ⟨t₀, _, ht₀⟩ := eventually_isValidThreshold hβ_re hε k
  have hdl_ev : ∀ᶠ x in atTop, ρ < driftLower β ε k x :=
    (tendsto_driftLower_atTop β hε k).eventually (Ioi_mem_nhds (half_lt_self hβ_re))
  let g : ℝ → ℝ := fun x ↦
    a * r * ρ * (derivWithin h (Set.Ici t) x / (a * r * x ^ (r - 1))) +
      (1 / 2) * a * r * (r - 1) * ρ ^ 2 * x⁻¹ *
        (iteratedDerivWithin 2 h (Set.Ici t) x / (a * r * (r - 1) * x ^ (r - 2)))
  have hg_tend : Tendsto g atTop (𝓝 (a * r * ρ)) := by
    have h1 := hderiv1.const_mul (a * r * ρ)
    have h2 := (tendsto_inv_atTop_zero.const_mul ((1 / 2) * a * r * (r - 1) * ρ ^ 2)).mul hderiv2
    simpa [g] using h1.add h2
  have hg_ev : ∀ᶠ x in atTop, (a * r * ρ) / 2 ≤ g x :=
    hg_tend.eventually (Ici_mem_nhds (half_lt_self (mul_pos (mul_pos ha hr0) hρ_pos)))
  have hpow_ev : ∀ᶠ x : ℝ in atTop, 1 ≤ (a * r * ρ / 2) * x ^ r :=
    ((tendsto_rpow_atTop hr0).const_mul_atTop
      (half_pos (mul_pos (mul_pos ha hr0) hρ_pos))).eventually (eventually_ge_atTop 1)
  rw [eventually_atTop] at hdl_ev hg_ev hpow_ev
  rcases hdl_ev with ⟨R₁, hR₁⟩; rcases hg_ev with ⟨R₂, hR₂⟩; rcases hpow_ev with ⟨R₃, hR₃⟩
  let R : ℝ := max R₁ (max R₂ R₃)
  let t' : ℝ := max (max t t₀) (max (Real.iteratedExp k 1) R)
  have htt' : t ≤ t' := (le_max_left t t₀).trans (le_max_left _ _)
  have hsub : Set.Ici t' ⊆ Set.Ici t := fun _ hx ↦ htt'.trans hx
  have hRt' : R ≤ t' := (le_max_right _ _).trans (le_max_right _ _)
  have hid1 : ∀ x ≥ t', iteratedDerivWithin 1 h (Set.Ici t') x = derivWithin h (Set.Ici t) x :=
    fun x hx ↦ by
      rw [← iteratedDerivWithin_one]
      exact iteratedDerivWithin_subset' hsub (uniqueDiffOn_Ici t') (uniqueDiffOn_Ici t)
        (hcd.of_le (by norm_num)) hx
  have hid2 : ∀ x ≥ t', iteratedDerivWithin 2 h (Set.Ici t') x =
      iteratedDerivWithin 2 h (Set.Ici t) x := fun x hx ↦
    iteratedDerivWithin_subset' hsub (uniqueDiffOn_Ici t') (uniqueDiffOn_Ici t) hcd hx
  have hexp1_t' : Real.iteratedExp k 1 ≤ t' := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨t', htt', upperMap_of_taylor_im_nonneg hβ_im.ge hε (n := 2) (by norm_num)
    (ht₀ t' ((le_max_right t t₀).trans (le_max_left _ _))) hρ_pos
    (hR₁ t' ((le_max_left _ _).trans hRt')) (hcd.mono hsub) (hmono.mono hsub)
    (fun x hx y hy hxy ↦ by rw [hid2 x hx, hid2 y hy]; exact hmono2 (hsub hx) (hsub hy) hxy)
    fun x hx ↦ ?_⟩
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    hid1 x hx, hid2 x hx, hβ_im, zero_add]
  have hx_exp1 : Real.iteratedExp k 1 ≤ x := hexp1_t'.trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le ((Real.one_le_iteratedExp_one k).trans hx_exp1)
  have h_sum_eq : (derivWithin h (Set.Ici t) x / ((1 : ℕ).factorial : ℝ)) * ρ ^ 1 +
      (iteratedDerivWithin 2 h (Set.Ici t) x / ((2 : ℕ).factorial : ℝ)) * ρ ^ 2 =
      x ^ (r - 1) * g x := by
    have hrpow_rel : x ^ (r - 2) = x⁻¹ * x ^ (r - 1) := by
      rw [show r - 2 = -1 + (r - 1) by ring, Real.rpow_add hx0, Real.rpow_neg_one]
    dsimp only [g]; rw [hrpow_rel]; norm_num [Nat.factorial]
    field_simp [(mul_pos ha hr0).ne', sub_ne_zero.mpr hr1.ne,
      (Real.rpow_pos_of_pos hx0 _).ne', hx0.ne']
  have hpow_le : x⁻¹ ≤ (a * r * ρ / 2) * x ^ (r - 1) := by
    have h1 := mul_le_mul_of_nonneg_right
      (hR₃ x (((le_max_right _ _).trans ((le_max_right _ _).trans hRt')).trans hx))
      (inv_nonneg.mpr hx0.le)
    rwa [one_mul, mul_assoc, ← Real.rpow_neg_one x, ← Real.rpow_add hx0,
      show r + -1 = r - 1 by ring, Real.rpow_neg_one] at h1
  have hg_le : (a * r * ρ / 2) * x ^ (r - 1) ≤ x ^ (r - 1) * g x := by
    rw [mul_comm (x ^ (r - 1)) (g x)]
    exact mul_le_mul_of_nonneg_right
      (hR₂ x (((le_max_left _ _).trans ((le_max_right _ _).trans hRt')).trans hx))
      (Real.rpow_pos_of_pos hx0 _).le
  rw [h_sum_eq]
  exact (decayBound_le_inv hε.le hx_exp1).trans (hpow_le.trans hg_le)

/-- Symmetric Example (2.3) for lower maps ($0 < r < 1$, `main.tex:644`): if $\Im(\beta) = 0$,
$0 < r < 1$, $a > 0$, $h$ is $\mathcal{C}^2$ and decreasing on $[t, \infty)$ with $h''$
decreasing on $[t, \infty)$, $h'(x) \sim -a r x^{r-1}$, and $h''(x) \sim -a r (r-1) x^{r-2}$,
then `h` is eventually a lower map of type $(\beta, \varepsilon, k)$. -/
theorem lowerMap_of_asymptotic_neg_rpow_lt_one {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im = 0)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {t a r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha : 0 < a)
    {h : ℝ → ℝ} (hcd : ContDiffOn ℝ 2 h (Set.Ici t)) (hanti : AntitoneOn h (Set.Ici t))
    (hanti2 : AntitoneOn (iteratedDerivWithin 2 h (Set.Ici t)) (Set.Ici t))
    (hderiv1 : Tendsto (fun x ↦ derivWithin h (Set.Ici t) x / (-a * r * x ^ (r - 1)))
      atTop (𝓝 1))
    (hderiv2 : Tendsto
      (fun x ↦ iteratedDerivWithin 2 h (Set.Ici t) x / (-a * r * (r - 1) * x ^ (r - 2)))
      atTop (𝓝 1)) :
    ∃ t' ≥ t, IsLowerMap β ε k t' h := by
  have hderiv1' : Tendsto (fun x ↦ derivWithin (-h) (Set.Ici t) x / (a * r * x ^ (r - 1)))
      atTop (𝓝 1) :=
    hderiv1.congr fun x ↦ by rw [derivWithin.neg]; ring
  have hderiv2' : Tendsto
      (fun x ↦ iteratedDerivWithin 2 (-h) (Set.Ici t) x / (a * r * (r - 1) * x ^ (r - 2)))
      atTop (𝓝 1) :=
    hderiv2.congr fun x ↦ by
      rw [iteratedDerivWithin_neg, neg_div,
        show -a * r * (r - 1) * x ^ (r - 2) = -(a * r * (r - 1) * x ^ (r - 2)) by ring, div_neg]
  obtain ⟨t', htt', hu⟩ := upperMap_of_asymptotic_rpow_lt_one hβ_re hβ_im hε k hr0 hr1 ha
    (h := -h) hcd.neg hanti.neg (fun x hx y hy hxy ↦ by
      simp only [iteratedDerivWithin_neg]; exact neg_le_neg (hanti2 hx hy hxy)) hderiv1' hderiv2'
  exact ⟨t', htt', by
    simpa only [neg_neg] using isLowerMap_neg_of_isUpperMap_im_nonneg hβ_im.ge hu⟩

/-! ### 4. Example (3): Standard Quadratic Domains `R_C` -/

/-- Real coordinate $x(r) = C (r^2 + 1)^{1/4} \cos(\frac{1}{2} \arctan r)$ of the upper
boundary parametrization $\kappa_C(i r)$ of $\mathcal{R}_C$ (`main.tex:662`). -/
def stdQuadBoundaryX (C r : ℝ) : ℝ :=
  C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2)

/-- Definitional formula for `stdQuadBoundaryX`. -/
theorem stdQuadBoundaryX_def (C r : ℝ) :
    stdQuadBoundaryX C r = C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2) := by
  unfold stdQuadBoundaryX; rfl

/-- Imaginary coordinate $y(r) = r + C (r^2 + 1)^{1/4} \sin(\frac{1}{2} \arctan r)$ of the upper
boundary parametrization $\kappa_C(i r)$ of $\mathcal{R}_C$ (`main.tex:663`). -/
def stdQuadBoundaryY (C r : ℝ) : ℝ :=
  r + C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2)

/-- Definitional formula for `stdQuadBoundaryY`. -/
theorem stdQuadBoundaryY_def (C r : ℝ) :
    stdQuadBoundaryY C r =
      r + C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2) := by
  unfold stdQuadBoundaryY; rfl

/-- Compatibility of `stdQuadBoundaryX C r` with `(stdQuadMap C (i r)).re`. -/
theorem stdQuadBoundaryX_eq_stdQuadMap_re (C r : ℝ) :
    stdQuadBoundaryX C r = (stdQuadMap C ((r : ℂ) * Complex.I)).re := by
  rw [stdQuadBoundaryX_def, stdQuadMap_I_mul_re]

/-- Compatibility of `stdQuadBoundaryY C r` with `(stdQuadMap C (i r)).im`. -/
theorem stdQuadBoundaryY_eq_stdQuadMap_im (C r : ℝ) :
    stdQuadBoundaryY C r = (stdQuadMap C ((r : ℂ) * Complex.I)).im := by
  rw [stdQuadBoundaryY_def, stdQuadMap_I_mul_im]

/-- On the upper boundary $\kappa_C(i r)$ ($r \ge 0$), `stdQuadHalfWidth C` recovers `y(r)` from
`x(r)`. -/
theorem stdQuadHalfWidth_stdQuadBoundaryX {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    stdQuadHalfWidth C (stdQuadBoundaryX C r) = stdQuadBoundaryY C r := by
  rw [stdQuadBoundaryX_def, stdQuadBoundaryY_def]
  exact stdQuadHalfWidth_eq_boundary hC hr

private lemma hasDerivAt_stdQuad_rpow (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) ^ (1 / 4 : ℝ))
      ((r / 2) * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * (r ^ 2 + 1)⁻¹) r := by
  have hpos : 0 < r ^ 2 + 1 := by positivity
  have hrpow_rel :
      (r ^ 2 + 1) ^ ((1 / 4 : ℝ) - 1) = (r ^ 2 + 1) ^ (1 / 4 : ℝ) * (r ^ 2 + 1)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
  refine (HasDerivAt.rpow_const (p := (1 / 4 : ℝ)) ((hasDerivAt_pow 2 r).add_const 1)
    (Or.inl hpos.ne')).congr_deriv ?_
  rw [hrpow_rel]; ring

private lemma hasDerivAt_stdQuadBoundary_cos (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan x / 2))
      ((1 / 2 : ℝ) * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * (r ^ 2 + 1)⁻¹ * √(1 + r ^ 2) *
        Real.sin (Real.arctan r / 2)) r := by
  have hpos : 0 < r ^ 2 + 1 := by positivity
  have hsqrt_pos : 0 < √(1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have htrig : √(1 + r ^ 2) * Real.sin (Real.arctan r / 2) =
      r * Real.cos (Real.arctan r / 2) - Real.sin (Real.arctan r / 2) := by
    have hsub := Real.sin_sub (Real.arctan r) (Real.arctan r / 2)
    rw [show Real.arctan r - Real.arctan r / 2 = Real.arctan r / 2 by ring,
      Real.sin_arctan, Real.cos_arctan] at hsub
    calc √(1 + r ^ 2) * Real.sin (Real.arctan r / 2)
        = √(1 + r ^ 2) * (r / √(1 + r ^ 2) * Real.cos (Real.arctan r / 2) -
            1 / √(1 + r ^ 2) * Real.sin (Real.arctan r / 2)) := by nth_rw 1 [hsub]
      _ = r * Real.cos (Real.arctan r / 2) - Real.sin (Real.arctan r / 2) := by
          field_simp [hsqrt_pos.ne']
  refine ((hasDerivAt_stdQuad_rpow r).mul
    ((Real.hasDerivAt_arctan r).div_const 2).cos).congr_deriv ?_
  rw [mul_assoc _ (√(1 + r ^ 2)), htrig]; field_simp [hpos.ne']; ring

private lemma hasDerivAt_stdQuadBoundary_sin (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan x / 2))
      ((1 / 2 : ℝ) * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * (r ^ 2 + 1)⁻¹ * √(1 + r ^ 2) *
        Real.cos (Real.arctan r / 2)) r := by
  have hpos : 0 < r ^ 2 + 1 := by positivity
  have hsqrt_pos : 0 < √(1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have htrig : √(1 + r ^ 2) * Real.cos (Real.arctan r / 2) =
      r * Real.sin (Real.arctan r / 2) + Real.cos (Real.arctan r / 2) := by
    have hsub := Real.cos_sub (Real.arctan r) (Real.arctan r / 2)
    rw [show Real.arctan r - Real.arctan r / 2 = Real.arctan r / 2 by ring,
      Real.sin_arctan, Real.cos_arctan] at hsub
    calc √(1 + r ^ 2) * Real.cos (Real.arctan r / 2)
        = √(1 + r ^ 2) * (1 / √(1 + r ^ 2) * Real.cos (Real.arctan r / 2) +
            r / √(1 + r ^ 2) * Real.sin (Real.arctan r / 2)) := by nth_rw 1 [hsub]
      _ = r * Real.sin (Real.arctan r / 2) + Real.cos (Real.arctan r / 2) := by
          field_simp [hsqrt_pos.ne']; ring
  refine ((hasDerivAt_stdQuad_rpow r).mul
    ((Real.hasDerivAt_arctan r).div_const 2).sin).congr_deriv ?_
  rw [mul_assoc _ (√(1 + r ^ 2)), htrig]; field_simp [hpos.ne']; ring

/-- `stdQuadBoundaryY C` is strictly increasing on `[0, +∞)` for every `C ≥ 0`
(`main.tex:665-666`). -/
theorem strictMonoOn_stdQuadBoundaryY {C : ℝ} (hC : 0 ≤ C) :
    StrictMonoOn (stdQuadBoundaryY C) (Set.Ici 0) := by
  rw [show stdQuadBoundaryY C =
      fun r ↦ r + C * ((r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.sin (Real.arctan r / 2)) from
    funext fun r ↦ by rw [stdQuadBoundaryY_def, mul_assoc]]
  refine (strictMono_of_hasDerivAt_pos
    (f' := fun r ↦ 1 + C * ((1 / 2 : ℝ) * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * (r ^ 2 + 1)⁻¹ *
      √(1 + r ^ 2) * Real.cos (Real.arctan r / 2)))
    (fun r ↦ (hasDerivAt_id r).add ((hasDerivAt_stdQuadBoundary_sin r).const_mul C))
    fun r ↦ ?_).strictMonoOn (Set.Ici 0)
  have hcos_pos : 0 < Real.cos (Real.arctan r / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.neg_pi_div_two_lt_arctan r, Real.pi_pos],
     by linarith only [Real.arctan_lt_pi_div_two r, Real.pi_pos]⟩
  have hterm : 0 ≤ C * ((1 / 2 : ℝ) * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * (r ^ 2 + 1)⁻¹ *
      √(1 + r ^ 2) * Real.cos (Real.arctan r / 2)) := by positivity
  linarith only [hterm]

/-- `stdQuadBoundaryX C` is strictly increasing on `[0, +∞)` for every `C > 0`
(`main.tex:666-667`). -/
theorem strictMonoOn_stdQuadBoundaryX {C : ℝ} (hC : 0 < C) :
    StrictMonoOn (stdQuadBoundaryX C) (Set.Ici 0) := by
  rw [show stdQuadBoundaryX C =
      fun r ↦ C * ((r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2)) from
    funext fun r ↦ by rw [stdQuadBoundaryX_def, mul_assoc]]
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (f' := fun r ↦ C * ((1 / 2 : ℝ) * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * (r ^ 2 + 1)⁻¹ * √(1 + r ^ 2) *
      Real.sin (Real.arctan r / 2))) ?_
    (fun r _ ↦ ((hasDerivAt_stdQuadBoundary_cos r).const_mul C).hasDerivWithinAt) fun r hr ↦ ?_
  · exact Continuous.continuousOn (continuous_const.mul
      ((((continuous_pow 2).add continuous_const).rpow_const fun x ↦
        .inl (by positivity : x ^ 2 + 1 ≠ 0)).mul
        (Real.continuous_cos.comp (Real.continuous_arctan.div_const 2))))
  · rw [interior_Ici, Set.mem_Ioi] at hr
    have hsin_pos : 0 < Real.sin (Real.arctan r / 2) := Real.sin_pos_of_pos_of_lt_pi
      (half_pos (Real.arctan_pos.mpr hr))
      (by linarith only [Real.arctan_lt_pi_div_two r, Real.pi_pos])
    have h1 : 0 < (r ^ 2 + 1) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    positivity

/-- `stdQuadBoundaryX C r → +∞` as `r → +∞` for every `C > 0`. -/
theorem tendsto_stdQuadBoundaryX_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (stdQuadBoundaryX C) atTop atTop := by
  have hcos : ∀ r ≥ (0 : ℝ), Real.cos (Real.pi / 4) ≤ Real.cos (Real.arctan r / 2) := fun r hr ↦
    Real.strictAntiOn_cos.antitoneOn
      ⟨div_nonneg (Real.arctan_nonneg.mpr hr) (by norm_num),
       by linarith only [Real.arctan_lt_pi_div_two r, Real.pi_pos]⟩
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      (by linarith only [Real.arctan_lt_pi_div_two r])
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop (mul_pos hC hcos_pos))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [stdQuadBoundaryX_def]
  have hrpow_le : r ^ (1 / 2 : ℝ) ≤ (r ^ 2 + 1) ^ (1 / 4 : ℝ) := by
    rw [show r ^ (1 / 2 : ℝ) = (r ^ 2) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_num]
    exact Real.rpow_le_rpow (sq_nonneg r) (by linarith only [sq_nonneg r]) (by norm_num)
  calc C * Real.cos (Real.pi / 4) * r ^ (1 / 2 : ℝ)
      ≤ C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.pi / 4) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left hrpow_le (mul_pos hC hcos_pos).le
    _ ≤ C * (r ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.cos (Real.arctan r / 2) :=
        mul_le_mul_of_nonneg_left (hcos r hr)
          (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))

/-- `stdQuadHalfWidth C` is $\mathcal{C}^1$ on `(C, +∞)` for every `C > 0`. -/
theorem contDiffOn_stdQuadHalfWidth {C : ℝ} (hC : 0 < C) :
    ContDiffOn ℝ 1 (stdQuadHalfWidth C) (Set.Ioi C) := by
  rw [show stdQuadHalfWidth C = fun x ↦ (2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2) from
    funext (stdQuadHalfWidth_def C)]
  refine (((contDiffOn_const.mul contDiffOn_id).div_const (C ^ 2)).add contDiffOn_const).mul ?_
  exact ContDiffOn.sqrt ((contDiffOn_id.pow 2).sub contDiffOn_const) fun x hx ↦
    (by nlinarith only [hC, Set.mem_Ioi.mp hx] : x ^ 2 - C ^ 2 ≠ 0)

/-- `stdQuadHalfWidth C` is strictly increasing on `[C, +∞)` for every `C > 0`. -/
theorem strictMonoOn_stdQuadHalfWidth {C : ℝ} (hC : 0 < C) :
    StrictMonoOn (stdQuadHalfWidth C) (Set.Ici C) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy; rw [stdQuadHalfWidth_def, stdQuadHalfWidth_def]
  have hx0 : 0 ≤ x := hC.le.trans hx
  have h1 : 2 * x / C ^ 2 + 1 < 2 * y / C ^ 2 + 1 := by
    linarith only [div_lt_div_of_pos_right (by linarith only [hxy] : 2 * x < 2 * y)
      (sq_pos_of_pos hC)]
  have h2 : Real.sqrt (x ^ 2 - C ^ 2) < Real.sqrt (y ^ 2 - C ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith only [hC, hx]) (by nlinarith only [hC, hx, hxy])
  exact (mul_le_mul_of_nonneg_left h2.le (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right h1 ((Real.sqrt_nonneg _).trans_lt h2))

/-- The derivative of `stdQuadHalfWidth C` tends to `+∞` as `x → +∞` (`main.tex:668-669`). -/
theorem tendsto_deriv_stdQuadHalfWidth_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (deriv (stdQuadHalfWidth C)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (sq_pos_of_pos (inv_pos.mpr hC)))
  filter_upwards [eventually_ge_atTop (2 * C)] with x hx
  have hxC : C < x := by linarith only [hC, hx]
  have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y / C ^ 2 + 1) (2 / C ^ 2) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).div_const (C ^ 2)).add_const 1
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 - C ^ 2))
      (x / Real.sqrt (x ^ 2 - C ^ 2)) x :=
    (HasDerivAt.sqrt ((hasDerivAt_pow 2 x).sub_const (C ^ 2))
      (by nlinarith only [hC, hxC])).congr_deriv (by ring)
  have hd : HasDerivAt (stdQuadHalfWidth C)
      ((2 / C ^ 2) * Real.sqrt (x ^ 2 - C ^ 2) +
        (2 * x / C ^ 2 + 1) * (x / Real.sqrt (x ^ 2 - C ^ 2))) x := by
    rw [show stdQuadHalfWidth C = fun y ↦ (2 * y / C ^ 2 + 1) * Real.sqrt (y ^ 2 - C ^ 2) from
      funext (stdQuadHalfWidth_def C)]
    exact hd1.mul hd2
  rw [hd.deriv]
  have hx0 : 0 ≤ x := by linarith only [hC, hx]
  have hterm1 : C⁻¹ ^ 2 * x ≤ (2 / C ^ 2) * Real.sqrt (x ^ 2 - C ^ 2) :=
    (show C⁻¹ ^ 2 * x = (2 / C ^ 2) * (x / 2) by ring) ▸
      mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith only [hC, hx]))
        (by positivity)
  have hterm2 : 0 ≤ (2 * x / C ^ 2 + 1) * (x / Real.sqrt (x ^ 2 - C ^ 2)) := by positivity
  dsimp; linarith only [hterm1, hterm2]

/-- Example (3) (`main.tex:668-670`): for any $C > 0$, $\beta \in \mathbb{C}^+$,
$\varepsilon > 0$, and $k \in \mathbb{N}$, there exists
$R_0 > \max(C, \exp^{\circ k}(0))$ such that
`(-stdQuadHalfWidth C, stdQuadHalfWidth C)` is a lower-upper pair of type
$(\beta, \varepsilon, k)$ on `[R, +∞)` for every $R \ge R_0$. -/
theorem exists_isLowerUpperPair_stdQuadHalfWidth {C : ℝ} (hC : 0 < C) {β : ℂ}
    (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ R₀ > max C (Real.iteratedExp k 0),
      ∀ R ≥ R₀, IsLowerUpperPair β ε k R (-stdQuadHalfWidth C) (stdQuadHalfWidth C) := by
  have hcd : ContDiffOn ℝ 1 (stdQuadHalfWidth C) (Set.Ici (C + 1)) :=
    (contDiffOn_stdQuadHalfWidth hC).mono fun _ hx ↦
      Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])
  have hmono : MonotoneOn (stdQuadHalfWidth C) (Set.Ici (C + 1)) :=
    (strictMonoOn_stdQuadHalfWidth hC).monotoneOn.mono fun _ hx ↦
      Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx])
  have htend_within :
      Tendsto (derivWithin (stdQuadHalfWidth C) (Set.Ici (C + 1))) atTop atTop := by
    refine (tendsto_deriv_stdQuadHalfWidth_atTop hC).congr' ?_
    filter_upwards [eventually_gt_atTop (C + 1)] with x hx
    exact ((hcd.differentiableOn (by simp) x hx.le).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds hx)).deriv
  have h_upper : ∀ γ : ℂ, 0 < γ.re → ∃ t ≥ C + 1, IsUpperMap γ ε k t (stdQuadHalfWidth C) :=
    fun γ hγ ↦ by
      by_cases hneg : γ.im < 0
      · exact upperMap_of_monotone_im_neg hγ hneg hε k hmono
      · exact upperMap_of_tendsto_deriv_atTop hγ (not_lt.mp hneg) hε k hcd hmono htend_within
  obtain ⟨t₁, ht₁_ge, hu⟩ := h_upper β hβ
  obtain ⟨t₂, _, hu_conj⟩ := h_upper (starRingEnd ℂ β) (by simpa using hβ)
  have hl : IsLowerMap β ε k t₂ (-stdQuadHalfWidth C) := by
    simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using
      isLowerMap_conj_neg_of_isUpperMap hu_conj
  let t := max t₁ t₂
  have hp_t : IsLowerUpperPair β ε k t (-stdQuadHalfWidth C) (stdQuadHalfWidth C) := by
    rw [isLowerUpperPair_iff]
    refine ⟨isLowerMap_of_le (le_max_right t₁ t₂) hl,
      isUpperMap_of_le (le_max_left t₁ t₂) hu, fun x hx ↦ ?_⟩
    have hxC : C < x := by linarith only [ht₁_ge, le_max_left t₁ t₂, hx]
    have hx0 : 0 < x := hC.trans hxC
    have hpos : 0 < stdQuadHalfWidth C x := by
      rw [stdQuadHalfWidth_def]
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith only [hC, hxC]))
    dsimp only [Pi.neg_apply]; linarith only [hpos]
  have hvt := isValidThreshold_iff.mp (isUpperMap_iff.mp hu).1
  refine ⟨t + 1, max_lt (by linarith only [ht₁_ge, le_max_left t₁ t₂])
    (by linarith only [hvt.1, le_max_left t₁ t₂]),
    fun R hR ↦ isLowerUpperPair_of_le (by linarith only [hR]) hp_t⟩

/-- For $C > 0$ and $C < R$, the strip domain between `-stdQuadHalfWidth C` and
`stdQuadHalfWidth C` on `[R, +∞)` equals the standard quadratic germ `stdQuadGerm C R`. -/
theorem stripDomain_stdQuadHalfWidth_eq {C R : ℝ} (hC : 0 < C) (hCR : C < R) :
    stripDomain R (-stdQuadHalfWidth C) (stdQuadHalfWidth C) = stdQuadGerm C R := by
  ext ζ
  simp only [mem_stripDomain_iff, mem_stdQuadGerm_iff, mem_stdQuadDomain_iff hC, Pi.neg_apply]
  constructor
  · rintro ⟨_, hR, hlo, hhi⟩; exact ⟨⟨hCR.trans_le hR, abs_lt.mpr ⟨hlo, hhi⟩⟩, hR⟩
  · rintro ⟨⟨hC_re, him⟩, hR⟩; rw [abs_lt] at him; exact ⟨hC.trans hC_re, hR, him.1, him.2⟩

/-- Every tail germ `stdQuadGerm C R` with `R ≥ R₀` is a domain of type $(\beta, \varepsilon, k)$.
-/
theorem isTypeDomain_stdQuadGerm {C : ℝ} (hC : 0 < C) {β : ℂ} (hβ : 0 < β.re) {ε : ℝ}
    (hε : 0 < ε) (k : ℕ) :
    ∃ R₀ > max C (Real.iteratedExp k 0), ∀ R ≥ R₀, IsTypeDomain β ε k (stdQuadGerm C R) := by
  obtain ⟨R₀, hR₀, hp⟩ := exists_isLowerUpperPair_stdQuadHalfWidth hC hβ hε k
  refine ⟨R₀, hR₀, fun R hR ↦ ?_⟩
  have hCR : C < R := (le_max_left C (Real.iteratedExp k 0)).trans_lt (hR₀.trans_le hR)
  rw [isTypeDomain_iff]
  refine ⟨{stdQuadGerm C R}, ⟨stdQuadGerm C R, rfl⟩, ?_, (Set.sUnion_singleton _).symm⟩
  rintro S hS; rw [Set.mem_singleton_iff] at hS; subst hS
  exact ⟨R, -stdQuadHalfWidth C, stdQuadHalfWidth C, hp R hR,
    (stripDomain_stdQuadHalfWidth_eq hC hCR).symm⟩

/-- Example (3) (`main.tex:649-670`): every standard quadratic domain `stdQuadDomain C` ($C > 0$)
is $(\beta, \varepsilon, k)$-admissible for all $\beta \in \mathbb{C}^+$, $\varepsilon > 0$,
and $k \in \mathbb{N}$. -/
theorem isAdmissibleDomain_stdQuadDomain {C : ℝ} (hC : 0 < C) {β : ℂ} (hβ : 0 < β.re)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    IsAdmissibleDomain β ε k (stdQuadDomain C) := by
  obtain ⟨R₀, _, htype⟩ := isTypeDomain_stdQuadGerm hC hβ hε k
  rw [isAdmissibleDomain_iff]
  exact ⟨stdQuadGerm C R₀, fun _ hζ ↦ (mem_stdQuadGerm_iff.mp hζ).1, htype R₀ le_rfl⟩

/-! ### 5. Example (4): Logarithmic Upper and Lower Maps `± (log x)^δ` -/

private def logRpowDeriv1 (δ x : ℝ) : ℝ :=
  δ * x⁻¹ * (Real.log x) ^ (δ - 1)

private def logRpowDeriv2 (δ x : ℝ) : ℝ :=
  δ * (x ^ 2)⁻¹ * ((δ - 1) * (Real.log x) ^ (δ - 2) - (Real.log x) ^ (δ - 1))

private def logRpowDeriv3 (δ x : ℝ) : ℝ :=
  δ * (x ^ 3)⁻¹ * (Real.log x) ^ (δ - 3) *
    (2 * (Real.log x) ^ 2 - 3 * (δ - 1) * Real.log x + (δ - 1) * (δ - 2))

private lemma hasDerivAt_logRpow (δ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ δ) (logRpowDeriv1 δ x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  refine (HasDerivAt.rpow_const (p := δ) (Real.hasDerivAt_log hx0) (Or.inl hlog)).congr_deriv ?_
  dsimp [logRpowDeriv1]; ring

private lemma hasDerivAt_logRpowDeriv1 (δ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logRpowDeriv1 δ) (logRpowDeriv2 δ x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hd1 : HasDerivAt (fun y : ℝ ↦ δ * y⁻¹) (-(δ * (x ^ 2)⁻¹)) x :=
    ((hasDerivAt_inv hx0).const_mul δ).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (δ - 1))
      (x⁻¹ * (δ - 1) * (Real.log x) ^ (δ - 2)) x := by
    have h := HasDerivAt.rpow_const (p := δ - 1) (Real.hasDerivAt_log hx0) (Or.inl hlog)
    simpa only [show δ - 1 - 1 = δ - 2 by ring] using h
  refine (hd1.mul hd2).congr_deriv ?_
  dsimp [logRpowDeriv2]; field_simp [hx0]; ring

private lemma hasDerivAt_logRpowDeriv2 (δ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logRpowDeriv2 δ) (logRpowDeriv3 δ x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hd1 : HasDerivAt (fun y : ℝ ↦ δ * (y ^ 2)⁻¹) (-2 * δ * (x ^ 3)⁻¹) x := by
    refine (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0.ne')).const_mul δ).congr_deriv ?_
    field_simp [hx0.ne']; ring
  have hd2a : HasDerivAt (fun y : ℝ ↦ (δ - 1) * (Real.log y) ^ (δ - 2))
      ((δ - 1) * (x⁻¹ * (δ - 2) * (Real.log x) ^ (δ - 3))) x := by
    simpa only [show δ - 2 - 1 = δ - 3 by ring] using
      (HasDerivAt.rpow_const (p := δ - 2) (Real.hasDerivAt_log hx0.ne')
        (Or.inl hlog_pos.ne')).const_mul (δ - 1)
  have hd2b : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (δ - 1))
      (x⁻¹ * (δ - 1) * (Real.log x) ^ (δ - 2)) x := by
    simpa only [show δ - 1 - 1 = δ - 2 by ring] using
      HasDerivAt.rpow_const (p := δ - 1) (Real.hasDerivAt_log hx0.ne') (Or.inl hlog_pos.ne')
  refine (hd1.mul (hd2a.sub hd2b)).congr_deriv ?_
  have hrel1 : (Real.log x) ^ (δ - 2) = (Real.log x) ^ (δ - 3) * Real.log x := by
    rw [show δ - 2 = (δ - 3) + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_one]
  have hrel2 : (Real.log x) ^ (δ - 1) = (Real.log x) ^ (δ - 3) * (Real.log x) ^ 2 := by
    rw [show δ - 1 = (δ - 3) + (2 : ℕ) by ring, Real.rpow_add hlog_pos, Real.rpow_natCast]
  dsimp [logRpowDeriv3]; rw [hrel1, hrel2]; field_simp [hx0.ne']; ring

private lemma decayBound_le_inv_mul_log {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : Real.iteratedExp k 1 ≤ x) : decayBound ε k x ≤ (x * Real.log x)⁻¹ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le ((Real.one_le_iteratedExp_one k).trans hx)
  have hlog_ge : 1 ≤ Real.log x := by
    simpa only [Real.iteratedLog_one] using Real.one_le_iteratedLog hk hx
  have hprod_ge : Real.log x ≤ Real.iteratedLogProduct k x := by
    rw [Real.iteratedLogProduct_def, ← Finset.mul_prod_erase (Finset.Icc 1 k)
      (Real.iteratedLog · x) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)]
    exact le_mul_of_one_le_right (by linarith only [hlog_ge]) (Finset.one_le_prod₀ fun j hj ↦
      Real.one_le_iteratedLog (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2 hx)
  have hrpow_ge : 1 ≤ (Real.iteratedLog k x) ^ ε :=
    Real.one_le_rpow (Real.one_le_iteratedLog le_rfl hx) hε.le
  rw [decayBound_def]
  refine inv_anti₀ (mul_pos hx_pos (by linarith only [hlog_ge])) ?_
  calc x * Real.log x = x * Real.log x * 1 := (mul_one _).symm
    _ ≤ x * Real.iteratedLogProduct k x * (Real.iteratedLog k x) ^ ε :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_ge hx_pos.le) hrpow_ge zero_le_one
          (mul_nonneg hx_pos.le (by linarith only [hlog_ge, hprod_ge]))

/-- Example (4), upper-map case (`main.tex:678-689`): for $\beta \in \mathbb{C}^+$ with
$\Im(\beta) = 0$, $\varepsilon > 0$, any $k \in \mathbb{N}$ (including $k = 0$ and $k = 1$), and
$\delta > 0$, $h(x) = (\log x)^\delta$ is an upper map of type $(\beta, \varepsilon, k)$ on
$[t, \infty)$ for sufficiently large $t > \max(1, \exp^{\circ k}(0))$. -/
theorem upperMap_log_rpow {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im = 0) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t > max 1 (Real.iteratedExp k 0), IsUpperMap β ε k t (fun x ↦ (Real.log x) ^ δ) := by
  let h : ℝ → ℝ := fun x ↦ (Real.log x) ^ δ
  let ρ : ℝ := β.re / 2
  have hρ_pos : 0 < ρ := half_pos hβ_re
  obtain ⟨t₀, _, ht₀⟩ := eventually_isValidThreshold hβ_re hε k
  have hdl_ev : ∀ᶠ x in atTop, ρ < driftLower β ε k x :=
    (tendsto_driftLower_atTop β hε k).eventually (Ioi_mem_nhds (half_lt_self hβ_re))
  have hpoly_ev : ∀ᶠ x : ℝ in atTop,
      0 ≤ 2 * (Real.log x) ^ 2 - 3 * (δ - 1) * Real.log x + (δ - 1) * (δ - 2) := by
    let B : ℝ := max 1 (3 * |δ - 1| + |(δ - 1) * (δ - 2)| + 1)
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop B)] with x hx
    have hB1 : 1 ≤ Real.log x := (le_max_left _ _).trans hx
    have hB2 : 3 * |δ - 1| + |(δ - 1) * (δ - 2)| + 1 ≤ Real.log x := (le_max_right _ _).trans hx
    nlinarith only [hB1, hB2, le_abs_self (δ - 1), neg_le_abs ((δ - 1) * (δ - 2)),
      abs_nonneg (δ - 1), abs_nonneg ((δ - 1) * (δ - 2))]
  have hcorr_ev : ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) ≤ 1 + ρ * (δ - 1) / (2 * x * Real.log x) - ρ / (2 * x) := by
    have h1 : Tendsto (fun x : ℝ ↦ ρ * (δ - 1) / (2 * x * Real.log x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
          Real.tendsto_log_atTop)
    have h2 : Tendsto (fun x : ℝ ↦ ρ / (2 * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact (by simpa using (tendsto_const_nhds.add h1).sub h2 :
      Tendsto (fun x : ℝ ↦ 1 + ρ * (δ - 1) / (2 * x * Real.log x) - ρ / (2 * x))
        atTop (𝓝 1)).eventually (Ici_mem_nhds (by norm_num))
  have hcmp_ev : ∀ᶠ x : ℝ in atTop,
      decayBound ε k x ≤ (δ * ρ / 2) * x⁻¹ * (Real.log x) ^ (δ - 1) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hlo := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop (1 - δ) hε))
        (by positivity : 0 < δ * ρ / 2)
      filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with x hxbd hx1
      have hx0 : 0 < x := zero_lt_one.trans hx1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hxε_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hlog_pos _).le,
        Real.norm_of_nonneg hxε_pos.le] at hxbd
      have hinv : (x ^ ε)⁻¹ ≤ (δ * ρ / 2) * (Real.log x) ^ (δ - 1) := by
        rw [inv_le_iff_one_le_mul₀ hxε_pos]
        have hrel : (Real.log x) ^ (δ - 1) * (Real.log x) ^ (1 - δ) = 1 := by
          rw [← Real.rpow_add hlog_pos]; norm_num
        calc 1 = (Real.log x) ^ (δ - 1) * (Real.log x) ^ (1 - δ) := hrel.symm
          _ ≤ (Real.log x) ^ (δ - 1) * (δ * ρ / 2 * x ^ ε) :=
              mul_le_mul_of_nonneg_left hxbd (Real.rpow_pos_of_pos hlog_pos _).le
          _ = (δ * ρ / 2) * (Real.log x) ^ (δ - 1) * x ^ ε := by ring
      rw [decayBound_zero, mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hx0.le)).trans_eq (by ring)
    · have hlog_ev : ∀ᶠ x : ℝ in atTop, 1 ≤ (δ * ρ / 2) * (Real.log x) ^ δ :=
        (((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).const_mul_atTop
          (by positivity : 0 < δ * ρ / 2)).eventually (eventually_ge_atTop 1)
      filter_upwards [hlog_ev, eventually_ge_atTop (Real.iteratedExp k 1),
        eventually_gt_atTop (1 : ℝ)] with x hxlog hxexp hx1
      have hx0 : 0 < x := zero_lt_one.trans hx1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hrel : (Real.log x) ^ δ * (Real.log x)⁻¹ = (Real.log x) ^ (δ - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hlog_pos, sub_eq_add_neg]
      calc decayBound ε k x ≤ (x * Real.log x)⁻¹ :=
            decayBound_le_inv_mul_log hε (Nat.pos_of_ne_zero hk0) hxexp
        _ ≤ (δ * ρ / 2 * (Real.log x) ^ δ) * (x⁻¹ * (Real.log x)⁻¹) := by
            rw [mul_inv]
            simpa using mul_le_mul_of_nonneg_right hxlog
              (mul_nonneg (inv_nonneg.mpr hx0.le) (inv_nonneg.mpr hlog_pos.le))
        _ = (δ * ρ / 2) * x⁻¹ * (Real.log x) ^ (δ - 1) := by
            rw [← hrel]; ring
  rw [eventually_atTop] at hdl_ev hpoly_ev hcorr_ev hcmp_ev
  rcases hdl_ev with ⟨R₁, hR₁⟩; rcases hpoly_ev with ⟨R₂, hR₂⟩
  rcases hcorr_ev with ⟨R₃, hR₃⟩; rcases hcmp_ev with ⟨R₄, hR₄⟩
  let R : ℝ := max R₁ (max R₂ (max R₃ R₄))
  let t : ℝ := max (max (Real.iteratedExp k 1 + 1) t₀) R
  have ht_exp1 : Real.iteratedExp k 1 + 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht1 : 1 < t := by linarith only [Real.one_le_iteratedExp_one k, ht_exp1]
  have hRt : R ≤ t := le_max_right _ _
  have hR₂_t : R₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans hRt)
  have hcd_oi : ContDiffOn ℝ 3 h (Set.Ioi 1) :=
    (Real.contDiffOn_log.mono fun _ hy ↦
      (zero_lt_one.trans (Set.mem_Ioi.mp hy)).ne').rpow_const_of_ne
      fun _ hy ↦ (Real.log_pos (Set.mem_Ioi.mp hy)).ne'
  have heq1 : Set.EqOn (deriv h) (logRpowDeriv1 δ) (Set.Ioi 1) := fun y hy ↦
    (hasDerivAt_logRpow δ hy).deriv
  have heq2 : Set.EqOn (iteratedDeriv 2 h) (logRpowDeriv2 δ) (Set.Ioi 1) := fun y hy ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun _ hz ↦ heq1 hz).deriv_eq,
      (hasDerivAt_logRpowDeriv1 δ hy).deriv]
  have hid1 : ∀ x ≥ t, iteratedDerivWithin 1 h (Set.Ici t) x = logRpowDeriv1 δ x := fun x hx ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici t)
      ((hcd_oi.of_le (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds (ht1.trans_le hx))) hx,
      iteratedDeriv_one]
    exact heq1 (ht1.trans_le hx)
  have hid2 : ∀ x ≥ t, iteratedDerivWithin 2 h (Set.Ici t) x = logRpowDeriv2 δ x := fun x hx ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici t)
      ((hcd_oi.of_le (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds (ht1.trans_le hx))) hx]
    exact heq2 (ht1.trans_le hx)
  have hmono_h : MonotoneOn h (Set.Ici t) := fun x hx y hy hxy ↦
    Real.rpow_le_rpow (Real.log_pos (ht1.trans_le hx)).le
      (Real.log_le_log (zero_lt_one.trans (ht1.trans_le hx))
        (by linarith only [ht1.trans_le hx, hxy])) hδ.le
  have hmono_2 : MonotoneOn (iteratedDerivWithin 2 h (Set.Ici t)) (Set.Ici t) := by
    have hmono_log2 : MonotoneOn (logRpowDeriv2 δ) (Set.Ici t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t)
        (fun x hx ↦
          (hasDerivAt_logRpowDeriv2 δ (ht1.trans_le hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦
          (hasDerivAt_logRpowDeriv2 δ (ht1.trans_le (interior_subset hx))).hasDerivWithinAt)
        fun x hx ↦ by
          have hx_t : t ≤ x := interior_subset hx
          have hx0 : 0 < x := zero_lt_one.trans (ht1.trans_le hx_t)
          have hlog_pos : 0 < Real.log x := Real.log_pos (ht1.trans_le hx_t)
          have hpoly := hR₂ x (hR₂_t.trans hx_t)
          dsimp [logRpowDeriv3]; positivity
    intro x hx y hy hxy; rw [hid2 x hx, hid2 y hy]; exact hmono_log2 hx hy hxy
  refine ⟨t, max_lt ht1 (by linarith only [Real.iteratedExp_zero_lt_one k, ht_exp1]),
    upperMap_of_taylor_im_nonneg hβ_im.ge hε (n := 2) (by norm_num)
      (ht₀ t ((le_max_right _ _).trans (le_max_left _ _))) hρ_pos
      (hR₁ t ((le_max_left _ _).trans hRt))
      ((hcd_oi.of_le (by norm_num)).mono fun _ hx ↦ ht1.trans_le hx) hmono_h hmono_2
      fun x hx ↦ ?_⟩
  rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    hid1 x hx, hid2 x hx, hβ_im, zero_add]
  have hx1 : 1 < x := ht1.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hrel : (Real.log x) ^ (δ - 2) = (Real.log x) ^ (δ - 1) * (Real.log x)⁻¹ := by
    rw [show δ - 2 = (δ - 1) + -1 by ring, Real.rpow_add hlog_pos, Real.rpow_neg_one]
  have hsum_eq : (logRpowDeriv1 δ x / ((1 : ℕ).factorial : ℝ)) * ρ ^ 1 +
      (logRpowDeriv2 δ x / ((2 : ℕ).factorial : ℝ)) * ρ ^ 2 =
      δ * x⁻¹ * (Real.log x) ^ (δ - 1) * ρ *
        (1 + ρ * (δ - 1) / (2 * x * Real.log x) - ρ / (2 * x)) := by
    dsimp only [logRpowDeriv1, logRpowDeriv2]; rw [hrel]; norm_num [Nat.factorial]
    field_simp [hx0.ne', hlog_pos.ne']; ring
  have hge_corr : (δ * ρ / 2) * x⁻¹ * (Real.log x) ^ (δ - 1) ≤
      δ * x⁻¹ * (Real.log x) ^ (δ - 1) * ρ *
        (1 + ρ * (δ - 1) / (2 * x * Real.log x) - ρ / (2 * x)) := by
    calc (δ * ρ / 2) * x⁻¹ * (Real.log x) ^ (δ - 1)
        = (δ * x⁻¹ * (Real.log x) ^ (δ - 1) * ρ) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hR₃ x (((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hRt))).trans hx)) (by positivity)
  rw [hsum_eq]
  exact (hR₄ x (((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hRt))).trans hx)).trans hge_corr

/-- Example (4), lower-map case (`main.tex:690-691`): for $\beta \in \mathbb{C}^+$ with
$\Im(\beta) = 0$, $\varepsilon > 0$, any $k \in \mathbb{N}$, and $\delta > 0$,
$g(x) = -(\log x)^\delta$ is a lower map of type $(\beta, \varepsilon, k)$ on $[t, \infty)$ for
sufficiently large $t > \max(1, \exp^{\circ k}(0))$. -/
theorem lowerMap_neg_log_rpow {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im = 0) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t > max 1 (Real.iteratedExp k 0), IsLowerMap β ε k t (fun x ↦ -(Real.log x) ^ δ) := by
  obtain ⟨t, ht, hu⟩ := upperMap_log_rpow hβ_re hβ_im hε k hδ
  exact ⟨t, ht, isLowerMap_neg_of_isUpperMap_im_nonneg hβ_im.ge hu⟩

/-- Example (4) combined (`main.tex:676-691`): for $\beta \in \mathbb{C}^+$ with
$\Im(\beta) = 0$, $\varepsilon > 0$, any $k \in \mathbb{N}$, and $\delta > 0$, there exists
$t > \max(1, \exp^{\circ k}(0))$ such that $h(x) = (\log x)^\delta$ is an upper map and $-h$ is
a lower map of type $(\beta, \varepsilon, k)$ on $[t, \infty)$. -/
theorem exists_upperMap_lowerMap_log_rpow {β : ℂ} (hβ_re : 0 < β.re) (hβ_im : β.im = 0)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let h : ℝ → ℝ := fun x ↦ (Real.log x) ^ δ
    ∃ t > max 1 (Real.iteratedExp k 0), IsUpperMap β ε k t h ∧ IsLowerMap β ε k t (-h) := by
  obtain ⟨t, ht, hu⟩ := upperMap_log_rpow hβ_re hβ_im hε k hδ
  exact ⟨t, ht, hu, isLowerMap_neg_of_isUpperMap_im_nonneg hβ_im.ge hu⟩

end Papers.arxiv_2109_00284
