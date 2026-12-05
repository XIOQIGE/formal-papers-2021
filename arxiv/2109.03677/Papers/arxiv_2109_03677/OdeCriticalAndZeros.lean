module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2109_03677.OdeSystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Critical Points and Zeros of Self-Similar ODE Solutions (Lemmas `ln1`–`ln4`)

Formalization of Lemmas `ln1`–`ln4` analyzing critical points of $\alpha, \eta, \tau$, zero-count
bounds for $\tau$ ($c \ge 0$) and $c + a\tau$, and the equivalence between infinitely many zeros of
$\tau$ and infinitely many critical points of $\alpha, \tau, \eta$ ($c < 0$).

## Main declarations

- Non-triviality non-degeneracy: `deriv_tau_ne_zero_of_tau_eq_zero`,
  `eta_ne_zero_of_add_mul_tau_eq_zero`.
- Calculus helpers: `strictLocalMin_of_hasDerivAt2_pos`, `strictLocalMax_of_hasDerivAt2_neg`,
  `finite_zeros_of_compact`.
- Critical points: `lem_ln1`, `strictAntiOn_eta_of_c_eq_zero`, `lem_ln2`, `lem_ln3`.
- Zeros and critical points count: `lem_ln4_i`, `lem_ln4_ii`, `lem_ln4_iii`, `lem_ln4`.

## Source correspondence

- `Self_similar_cone2021.tex` Section 2 (`Lemma 2.8`, `Lemma 2.9`, `Lemma 2.10`, `Lemma 2.11`,
  lines 535–621; relies on the repaired lightlike region `setC` with $\eta \ge 0$ from
  `OdeSystem.lean`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_03677

/-! ### 1. Non-Triviality Non-Degeneracy and Calculus Helpers -/

/-- Along a non-trivial solution of `\eqref{s2}`, $\tau$ and $\tau'$ cannot vanish together. -/
lemma deriv_tau_ne_zero_of_tau_eq_zero {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hτ : (ψ s₀).2.1 = 0) :
    deriv (fun t ↦ (ψ t).2.1) s₀ ≠ 0 := by
  intro hτ'
  have hη : (ψ s₀).2.2 = c * (ψ s₀).1 := by
    have := deriv_tau_eq hψ hs₀; rw [hτ, hτ'] at this; linarith
  have hsing := (isMaximalSsSol_singular a c (ψ s₀).1).isSsSolOn
  have heq := eqOn_of_isSsSolOn hψ hsing ⟨hs₀, mem_univ s₀⟩ (by ext <;> simp [hτ, hη])
  exact hnontriv (isTrivialSsSol_iff.mpr ⟨0, fun s hs ↦ by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (heq ⟨hs, mem_univ s⟩)⟩)

/-- Along a non-trivial solution of `\eqref{s2}`, $c + a\tau$ and $\eta$ cannot vanish together. -/
lemma eta_ne_zero_of_add_mul_tau_eq_zero {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcab : c + a * (ψ s₀).2.1 = 0) :
    (ψ s₀).2.2 ≠ 0 := by
  intro hη
  set b := (ψ s₀).2.1
  set α₀ := (ψ s₀).1 - b * s₀
  have hlin := (isMaximalSsSol_linear (α₀ := α₀) hcab).isSsSolOn
  have heq := eqOn_of_isSsSolOn hψ hlin ⟨hs₀, mem_univ s₀⟩ (by ext <;> simp [b, α₀, hη])
  exact hnontriv (isTrivialSsSol_iff.mpr ⟨b, fun s hs ↦ by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (heq ⟨hs, mem_univ s⟩)⟩)

private lemma exists_mem_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ᶠ x in 𝓝[>] a, P x) : ∃ t ∈ Ioo a b, P t :=
  let ⟨c, _, hc⟩ := (nhdsGT_basis a).eventually_iff.mp h
  ⟨min ((a + c) / 2) ((a + b) / 2), ⟨lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith)⟩,
    hc ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩⟩

private lemma exists_mem_Ioo_of_eventually_nhdsLT {P : ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ᶠ x in 𝓝[<] b, P x) : ∃ t ∈ Ioo a b, P t :=
  let ⟨c, _, hc⟩ := (nhdsLT_basis b).eventually_iff.mp h
  ⟨max ((c + b) / 2) ((a + b) / 2), ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
    max_lt (by linarith) (by linarith)⟩,
    hc ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩⟩

private lemma nhdsGT_pos_of_deriv_pos {f : ℝ → ℝ} {s₀ : ℝ}
    (h0 : f s₀ = 0) (hd : 0 < deriv f s₀) : ∀ᶠ x in 𝓝[>] s₀, 0 < f x := by
  filter_upwards [(nhdsGT_le_nhdsNE s₀) (nhdsWithin_le_nhds
    (eventually_nhdsWithin_sign_eq_of_deriv_pos hd h0)), self_mem_nhdsWithin] with x hx h
  rw [sign_pos (sub_pos.mpr h)] at hx; exact sign_eq_one_iff.mp hx

private lemma nhdsLT_neg_of_deriv_pos {f : ℝ → ℝ} {s₀ : ℝ}
    (h0 : f s₀ = 0) (hd : 0 < deriv f s₀) : ∀ᶠ x in 𝓝[<] s₀, f x < 0 := by
  filter_upwards [(nhdsLT_le_nhdsNE s₀) (nhdsWithin_le_nhds
    (eventually_nhdsWithin_sign_eq_of_deriv_pos hd h0)), self_mem_nhdsWithin] with x hx h
  rw [sign_neg (sub_neg.mpr h)] at hx; exact sign_eq_neg_one_iff.mp hx

private lemma nhdsGT_neg_of_deriv_neg {f : ℝ → ℝ} {s₀ : ℝ}
    (h0 : f s₀ = 0) (hd : deriv f s₀ < 0) : ∀ᶠ x in 𝓝[>] s₀, f x < 0 := by
  simpa using nhdsGT_pos_of_deriv_pos (f := fun t ↦ -f t) (neg_eq_zero.mpr h0)
    (by rw [deriv.fun_neg]; linarith)

private lemma nhdsLT_pos_of_deriv_neg {f : ℝ → ℝ} {s₀ : ℝ}
    (h0 : f s₀ = 0) (hd : deriv f s₀ < 0) : ∀ᶠ x in 𝓝[<] s₀, 0 < f x := by
  simpa using nhdsLT_neg_of_deriv_pos (f := fun t ↦ -f t) (neg_eq_zero.mpr h0)
    (by rw [deriv.fun_neg]; linarith)

/-- A critical point with positive second derivative is a strict local minimum. -/
lemma strictLocalMin_of_hasDerivAt2_pos {f : ℝ → ℝ} {d s₀ : ℝ}
    (hc : ContinuousAt f s₀) (hd₁ : deriv f s₀ = 0)
    (hd₂ : HasDerivAt (deriv f) d s₀) (hd : 0 < d) : ∀ᶠ x in 𝓝[≠] s₀, f s₀ < f x := by
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd₂.deriv.symm ▸ hd) hd₁
  obtain ⟨a, ha, hlt⟩ :=
    (nhdsLT_basis s₀).eventually_iff.mp (deriv_neg_left_of_sign_deriv (nhdsWithin_le_nhds hsign))
  obtain ⟨b, hb, hgt⟩ :=
    (nhdsGT_basis s₀).eventually_iff.mp (deriv_pos_right_of_sign_deriv (nhdsWithin_le_nhds hsign))
  have hanti : StrictAntiOn f (Ioc a s₀) := strictAntiOn_of_deriv_neg (convex_Ioc a s₀)
    (fun x hx ↦ (eq_or_lt_of_le hx.2).elim (fun h ↦ by subst h; exact hc.continuousWithinAt)
      fun hxs ↦ (differentiableAt_of_deriv_ne_zero (hlt ⟨hx.1, hxs⟩).ne).continuousAt
        |>.continuousWithinAt) fun x hx ↦ by rw [interior_Ioc] at hx; exact hlt hx
  have hmono : StrictMonoOn f (Ico s₀ b) := strictMonoOn_of_deriv_pos (convex_Ico s₀ b)
    (fun x hx ↦ (eq_or_lt_of_le hx.1).elim (fun h ↦ by subst h; exact hc.continuousWithinAt)
      fun hsx ↦ (differentiableAt_of_deriv_ne_zero (hgt ⟨hsx, hx.2⟩).ne').continuousAt
        |>.continuousWithinAt) fun x hx ↦ by rw [interior_Ico] at hx; exact hgt hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb), self_mem_nhdsWithin]
    with x hx hne
  rcases lt_or_gt_of_ne hne with hxs | hsx
  · exact hanti ⟨hx.1, hxs.le⟩ ⟨ha, le_rfl⟩ hxs
  · exact hmono ⟨le_rfl, hb⟩ ⟨hsx.le, hx.2⟩ hsx

/-- A critical point with negative second derivative is a strict local maximum. -/
lemma strictLocalMax_of_hasDerivAt2_neg {f : ℝ → ℝ} {d s₀ : ℝ}
    (hc : ContinuousAt f s₀) (hd₁ : deriv f s₀ = 0)
    (hd₂ : HasDerivAt (deriv f) d s₀) (hd : d < 0) : ∀ᶠ x in 𝓝[≠] s₀, f x < f s₀ := by
  have hd₁' : deriv (fun t ↦ -f t) s₀ = 0 := by rw [deriv.fun_neg, hd₁, neg_zero]
  have hd₂' : HasDerivAt (deriv (fun t ↦ -f t)) (-d) s₀ :=
    hd₂.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ deriv.fun_neg)
  filter_upwards [strictLocalMin_of_hasDerivAt2_pos hc.neg hd₁' hd₂' (neg_pos.mpr hd)] with x hx
  change -f s₀ < -f x at hx; linarith

private lemma isLocalMin_iff_pos_of_hasDerivAt2_ne_zero {f : ℝ → ℝ} {d s₀ : ℝ}
    (hc : ContinuousAt f s₀) (hd₁ : deriv f s₀ = 0)
    (hd₂ : HasDerivAt (deriv f) d s₀) (hd : d ≠ 0) : IsLocalMin f s₀ ↔ 0 < d := by
  refine ⟨fun hmin ↦ ?_, fun hpos ↦ isLocalMin_of_deriv_deriv_pos (hd₂.deriv.symm ▸ hpos) hd₁ hc⟩
  by_contra hle
  obtain ⟨_, h1, h2⟩ := ((strictLocalMax_of_hasDerivAt2_neg hc hd₁ hd₂
    (lt_of_le_of_ne (not_lt.mp hle) hd)).and (nhdsWithin_le_nhds hmin)).exists
  linarith

private lemma isLocalMax_iff_neg_of_hasDerivAt2_ne_zero {f : ℝ → ℝ} {d s₀ : ℝ}
    (hc : ContinuousAt f s₀) (hd₁ : deriv f s₀ = 0)
    (hd₂ : HasDerivAt (deriv f) d s₀) (hd : d ≠ 0) : IsLocalMax f s₀ ↔ d < 0 := by
  refine ⟨fun hmax ↦ ?_, fun hneg ↦ isLocalMax_of_deriv_deriv_neg (hd₂.deriv.symm ▸ hneg) hd₁ hc⟩
  by_contra hge
  obtain ⟨_, h1, h2⟩ := ((strictLocalMin_of_hasDerivAt2_pos hc hd₁ hd₂
    (lt_of_le_of_ne (not_lt.mp hge) hd.symm)).and (nhdsWithin_le_nhds hmax)).exists
  linarith

private lemma interior_max_of_gt_endpoints {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) (ha : f a < f t) (hb : f b < f t) :
    ∃ m ∈ Ioo a b, f t ≤ f m ∧ IsLocalMax f m := by
  obtain ⟨m, hm, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hcont
  have hftm : f t ≤ f m := hm_max ⟨ht.1.le, ht.2.le⟩
  have hm_oo : m ∈ Ioo a b := ⟨lt_of_le_of_ne hm.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hm.2 (fun h ↦ by subst h; linarith)⟩
  exact ⟨m, hm_oo, hftm, hm_max.isLocalMax
    (mem_of_superset (Ioo_mem_nhds hm_oo.1 hm_oo.2) Ioo_subset_Icc_self)⟩

private lemma interior_min_of_lt_endpoints {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) (ha : f t < f a) (hb : f t < f b) :
    ∃ m ∈ Ioo a b, IsLocalMin f m := by
  obtain ⟨m, hm, _, hloc⟩ := interior_max_of_gt_endpoints hab hcont.neg ht
    (by simp only [Pi.neg_apply]; linarith) (by simp only [Pi.neg_apply]; linarith)
  exact ⟨m, hm, by simpa using hloc.neg⟩

private lemma isMaxOn_of_no_localMin {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hcont : ContinuousOn f I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hstrict : ∀ᶠ x in 𝓝[≠] s₀, f x < f s₀)
    (hno : ∀ m ∈ I, deriv f m = 0 → ¬ IsLocalMin f m) : IsMaxOn f I s₀ := by
  intro s₁ hs₁; by_contra hnot; have hlt : f s₀ < f s₁ := not_le.mp hnot
  rcases lt_trichotomy s₀ s₁ with h01 | rfl | h10
  · obtain ⟨t, ht, hft⟩ := exists_mem_Ioo_of_eventually_nhdsGT h01 ((nhdsGT_le_nhdsNE s₀) hstrict)
    obtain ⟨m, hm, hm_loc⟩ :=
      interior_min_of_lt_endpoints h01 (hcont.mono (hI.out hs₀ hs₁)) ht hft (hft.trans hlt)
    exact hno m (hI.out hs₀ hs₁ ⟨hm.1.le, hm.2.le⟩) hm_loc.deriv_eq_zero hm_loc
  · exact lt_irrefl _ hlt
  · obtain ⟨t, ht, hft⟩ := exists_mem_Ioo_of_eventually_nhdsLT h10 ((nhdsLT_le_nhdsNE s₀) hstrict)
    obtain ⟨m, hm, hm_loc⟩ :=
      interior_min_of_lt_endpoints h10 (hcont.mono (hI.out hs₁ hs₀)) ht (hft.trans hlt) hft
    exact hno m (hI.out hs₁ hs₀ ⟨hm.1.le, hm.2.le⟩) hm_loc.deriv_eq_zero hm_loc

private lemma isMinOn_of_no_localMax {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hcont : ContinuousOn f I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hstrict : ∀ᶠ x in 𝓝[≠] s₀, f s₀ < f x)
    (hno : ∀ m ∈ I, deriv f m = 0 → ¬ IsLocalMax f m) : IsMinOn f I s₀ := fun _ hs₁ ↦ by
  have hmax : IsMaxOn (fun t ↦ -f t) I s₀ := isMaxOn_of_no_localMin hI hcont.neg hs₀
    (by filter_upwards [hstrict] with x hx; change -f x < -f s₀; linarith)
    fun m hm hm' hmin ↦ hno m hm (by
      rw [show (-f) = fun t ↦ -f t from rfl, deriv.fun_neg, neg_eq_zero] at hm'; exact hm')
      (by simpa using hmin.neg)
  exact neg_le_neg_iff.mp (hmax hs₁)

private lemma finite_ncard_le_two_of_no_three {S : Set ℝ}
    (hno : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → False) : S.Finite ∧ S.ncard ≤ 2 := by
  have hsub : ∃ p q : ℝ, S ⊆ ({p, q} : Set ℝ) := by
    by_cases hS : S.Subsingleton
    · exact S.eq_empty_or_nonempty.elim (fun h ↦ ⟨0, 0, by simp [h]⟩)
        fun ⟨p, hp⟩ ↦ ⟨p, p, fun z hz ↦ by simp [hS hz hp]⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hS
      wlog hlt : x < y generalizing x y
      · exact this y hy x hx hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
      refine ⟨x, y, fun z hz ↦ ?_⟩; by_contra hz'
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz'
      rcases lt_or_gt_of_ne hz'.1 with hzx | hxz
      · exact hno z hz x hx y hy hzx hlt
      · exact (lt_or_gt_of_ne hz'.2).elim (hno x hx z hz y hy hxz) (hno x hx y hy z hz hlt)
  obtain ⟨p, q, hsub⟩ := hsub; have hfin := (finite_singleton q).insert p
  exact ⟨hfin.subset hsub,
    (ncard_le_ncard hsub hfin).trans ((ncard_insert_le p {q}).trans (by simp))⟩

private lemma atMostTwo_zeros_of_no_pos_max {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hcont : ContinuousOn f I) (hzero : ∀ s ∈ I, f s = 0 → deriv f s ≠ 0)
    (hno : ∀ m ∈ I, 0 < f m → deriv f m = 0 → ¬ IsLocalMax f m) :
    (I ∩ {s | f s = 0}).Finite ∧ (I ∩ {s | f s = 0}).ncard ≤ 2 := by
  refine finite_ncard_le_two_of_no_three fun s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h23 ↦ ?_
  have hit : ∀ {p q t : ℝ}, p ∈ I → q ∈ I → p < q → f p = 0 → f q = 0 →
      t ∈ Ioo p q → 0 < f t → False := fun {p q t} hp hq hpq hp0 hq0 ht hft ↦ by
    obtain ⟨m, hm, htm, hm_loc⟩ := interior_max_of_gt_endpoints hpq (hcont.mono (hI.out hp hq)) ht
      (hp0 ▸ hft) (hq0 ▸ hft)
    exact hno m (hI.out hp hq ⟨hm.1.le, hm.2.le⟩) (hft.trans_le htm) hm_loc.deriv_eq_zero hm_loc
  rcases lt_or_gt_of_ne (hzero s₂ hs₂.1 hs₂.2) with hneg | hpos
  · obtain ⟨t, ht, hft⟩ :=
      exists_mem_Ioo_of_eventually_nhdsLT h12 (nhdsLT_pos_of_deriv_neg hs₂.2 hneg)
    exact hit hs₁.1 hs₂.1 h12 hs₁.2 hs₂.2 ht hft
  · obtain ⟨t, ht, hft⟩ :=
      exists_mem_Ioo_of_eventually_nhdsGT h23 (nhdsGT_pos_of_deriv_pos hs₂.2 hpos)
    exact hit hs₂.1 hs₃.1 h23 hs₂.2 hs₃.2 ht hft

private lemma atMostTwo_zeros_of_crit_subsingleton {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hcont : ContinuousOn f I)
    (hcrit : ∀ x ∈ I, ∀ y ∈ I, deriv f x = 0 → deriv f y = 0 → x = y) :
    (I ∩ {s | f s = 0}).Finite ∧ (I ∩ {s | f s = 0}).ncard ≤ 2 := by
  refine finite_ncard_le_two_of_no_three fun s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h23 ↦ ?_
  obtain ⟨r₁, hr₁, hdr₁⟩ := exists_deriv_eq_zero h12 (hcont.mono (hI.out hs₁.1 hs₂.1))
    (hs₁.2.trans hs₂.2.symm)
  obtain ⟨r₂, hr₂, hdr₂⟩ := exists_deriv_eq_zero h23 (hcont.mono (hI.out hs₂.1 hs₃.1))
    (hs₂.2.trans hs₃.2.symm)
  have heq := hcrit r₁ (hI.out hs₁.1 hs₂.1 ⟨hr₁.1.le, hr₁.2.le⟩)
    r₂ (hI.out hs₂.1 hs₃.1 ⟨hr₂.1.le, hr₂.2.le⟩) hdr₁ hdr₂
  linarith [hr₁.2, hr₂.1]

/-- A differentiable function on a compact interval whose zeros all have nonzero derivative has
only finitely many zeros on that interval. -/
lemma finite_zeros_of_compact {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ s ∈ Icc a b, DifferentiableAt ℝ f s)
    (hnd : ∀ s ∈ Icc a b, f s = 0 → deriv f s ≠ 0) :
    (Icc a b ∩ {s | f s = 0}).Finite := by
  by_contra hinf
  let emb := Set.Infinite.natEmbedding _ hinf; let u : ℕ → ℝ := fun n ↦ (emb n).1
  obtain ⟨p, hp, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ (emb n).2.1
  have hcomp_inj := (Subtype.coe_injective.comp emb.injective).comp hφ.injective
  have hev_ne : ∀ᶠ n in atTop, (u ∘ φ) n ≠ p :=
    (em (∃ n₀, (u ∘ φ) n₀ = p)).elim
      (fun ⟨n₀, hn₀⟩ ↦ eventually_atTop.mpr ⟨n₀ + 1, fun n hn hnp ↦ by
        have := hcomp_inj (hnp.trans hn₀.symm); omega⟩)
      fun h ↦ by push Not at h; exact Eventually.of_forall h
  have hfp : f p = 0 := tendsto_nhds_unique ((hd p hp).continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ((emb (φ n)).2.2).symm))
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd p hp).hasDerivAt).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, hev_ne⟩)
  refine hnd p hp hfp (tendsto_nhds_unique hslope (tendsto_const_nhds.congr' ?_))
  filter_upwards [hev_ne] with n _
  change (0 : ℝ) = slope f p (u (φ n))
  rw [slope_def_field, hfp, (emb (φ n)).2.2, sub_zero, zero_div]

/-! ### 2. Critical Points of $\alpha$, $\eta$, and $\tau$ (Lemmas `ln1`–`ln3`) -/

/-- **Lemma `ln1`** (`\label{ln1}`): classification of critical points of $\alpha$ as local
minima/maxima, global maxima when $c \ge 0$ and $\psi(0) \in H \cup C$, and characterizations
in $H$ and $C$ when $c < 0$. -/
theorem lem_ln1 {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : deriv (fun t ↦ (ψ t).1) s₀ = 0) :
    deriv (deriv (fun t ↦ (ψ t).1)) s₀ ≠ 0 ∧
    (IsLocalMin (fun t ↦ (ψ t).1) s₀ ↔ 0 < c * (ψ s₀).1 - (ψ s₀).2.2) ∧
    (IsLocalMax (fun t ↦ (ψ t).1) s₀ ↔ c * (ψ s₀).1 - (ψ s₀).2.2 < 0) ∧
    (0 ≤ c → ψ 0 ∈ setH ∪ setC → IsMaxOn (fun t ↦ (ψ t).1) I s₀) ∧
    (c < 0 → ψ 0 ∈ setH →
      (IsLocalMin (fun t ↦ (ψ t).1) s₀ ↔ 2 * c * (ψ s₀).1 ^ 2 + 1 < 0) ∧
      (IsLocalMax (fun t ↦ (ψ t).1) s₀ ↔ 0 < 2 * c * (ψ s₀).1 ^ 2 + 1)) ∧
    (c < 0 → ψ 0 ∈ setC →
      (IsLocalMin (fun t ↦ (ψ t).1) s₀ ↔ (ψ s₀).1 < 0) ∧
      (IsLocalMax (fun t ↦ (ψ t).1) s₀ ↔ (ψ s₀).1 = 0)) := by
  have hsol := hmax.isSsSolOn
  have hcont : ContinuousOn (fun t ↦ (ψ t).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hcrit_data : ∀ s ∈ I, deriv (fun t ↦ (ψ t).1) s = 0 →
      (ψ s).2.1 = 0 ∧ HasDerivAt (deriv (fun t ↦ (ψ t).1)) (c * (ψ s).1 - (ψ s).2.2) s ∧
      c * (ψ s).1 - (ψ s).2.2 ≠ 0 := fun s hs hs_crit ↦ by
    have hτ : (ψ s).2.1 = 0 := by rw [← deriv_alpha_eq hsol hs, hs_crit]
    have hτ' := deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv hs hτ
    rw [deriv_tau_eq hsol hs, hτ, mul_zero, add_zero] at hτ'
    exact ⟨hτ, by simpa [hτ] using hasDerivAt2_alpha hsol hs, hτ'⟩
  obtain ⟨hτ₀, hd2₀, hne₀⟩ := hcrit_data s₀ hs₀ hcrit
  have hα_cont : ContinuousAt (fun t ↦ (ψ t).1) s₀ := (hasDerivAt_alpha hsol hs₀).continuousAt
  have hmin_iff := isLocalMin_iff_pos_of_hasDerivAt2_ne_zero hα_cont hcrit hd2₀ hne₀
  have hmax_iff := isLocalMax_iff_neg_of_hasDerivAt2_ne_zero hα_cont hcrit hd2₀ hne₀
  refine ⟨by rwa [hd2₀.deriv], hmin_iff, hmax_iff, ?_, ?_, ?_⟩
  · intro hc hHC
    have hneg_all : ∀ m ∈ I, deriv (fun t ↦ (ψ t).1) m = 0 →
        c * (ψ m).1 - (ψ m).2.2 < 0 := fun m hm hm_crit ↦
      lt_of_le_of_ne (hHC.elim
        (fun hH ↦ by have hmH := mem_setH_of_isSsSolOn hsol hH hm
                     nlinarith [(mem_setH_iff.mp hmH).2, setH_eta_pos hmH, hc])
        fun hC ↦ by have hmC := mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hm)
                    nlinarith [hmC.2.2.1, hmC.2.2.2, hc]) (hcrit_data m hm hm_crit).2.2
    refine isMaxOn_of_no_localMin hsol.ordConnected hcont hs₀
      (strictLocalMax_of_hasDerivAt2_neg hα_cont hcrit hd2₀ (hneg_all s₀ hs₀ hcrit))
      fun m hm hm_crit ↦ by
        obtain ⟨_, hm_d2, hm_ne⟩ := hcrit_data m hm hm_crit
        rw [isLocalMin_iff_pos_of_hasDerivAt2_ne_zero (hasDerivAt_alpha hsol hm).continuousAt
          hm_crit hm_d2 hm_ne]; linarith [hneg_all m hm hm_crit]
  · intro hc hH
    have hsH := mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH hs₀)
    have hinv : 2 * (ψ s₀).1 * (ψ s₀).2.2 = -1 := by
      have := hsH.1; rw [ssInvariant_def, hτ₀] at this; linarith
    have hid : 2 * (ψ s₀).1 * (c * (ψ s₀).1 - (ψ s₀).2.2) = 2 * c * (ψ s₀).1 ^ 2 + 1 := by
      linear_combination -hinv
    exact ⟨by rw [hmin_iff]; constructor <;> intro h <;> nlinarith [hsH.2],
      by rw [hmax_iff]; constructor <;> intro h <;> nlinarith [hsH.2]⟩
  · intro hc hC
    have hsC := mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs₀)
    have hinv : 2 * (ψ s₀).1 * (ψ s₀).2.2 = 0 := by
      have := hsC.2.1; rw [ssInvariant_def, hτ₀] at this; linarith
    have hne_pt : (ψ s₀).1 = 0 → 0 < (ψ s₀).2.2 := fun hα0 ↦
      lt_of_le_of_ne hsC.2.2.2 fun hη0 ↦ hsC.1 (by ext <;> simp [hα0, hτ₀, ← hη0])
    have hη_neg : (ψ s₀).1 < 0 → (ψ s₀).2.2 = 0 := fun hα_neg ↦
      (mul_eq_zero.mp (by linarith : (ψ s₀).1 * (ψ s₀).2.2 = 0)).resolve_left hα_neg.ne
    refine ⟨?_, ?_⟩
    · rw [hmin_iff]; refine ⟨fun hpos ↦ lt_of_le_of_ne hsC.2.2.1 fun hα0 ↦ ?_,
        fun hα_neg ↦ by rw [hη_neg hα_neg, sub_zero]; exact mul_pos_of_neg_of_neg hc hα_neg⟩
      rw [hα0, mul_zero, zero_sub] at hpos; linarith [hne_pt hα0]
    · rw [hmax_iff]; refine ⟨fun hneg ↦ by_contra fun hne ↦ ?_,
        fun hα0 ↦ by rw [hα0, mul_zero, zero_sub, neg_lt_zero]; exact hne_pt hα0⟩
      have hα_neg := lt_of_le_of_ne hsC.2.2.1 hne; have hη0 := hη_neg hα_neg; nlinarith

/-- When $c = 0$, $\eta$ is strictly decreasing on $I$. -/
theorem strictAntiOn_eta_of_c_eq_zero {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a 0 ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) :
    StrictAntiOn (fun t ↦ (ψ t).2.2) I := by
  have hanti : AntitoneOn (fun t ↦ (ψ t).2.2) I := antitoneOn_of_hasDerivWithinAt_nonpos
    hψ.ordConnected.convex (fun _ hs ↦ (hasDerivAt_eta hψ hs).continuousAt.continuousWithinAt)
    (fun _ hs ↦ (hasDerivAt_eta hψ (interior_subset hs)).hasDerivWithinAt)
    (fun s _ ↦ by nlinarith [sq_nonneg (ψ s).2.1, ha.le])
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hanti hx hy hxy.le) fun heq ↦ ?_
  have hτ_zero : ∀ t ∈ Ioo x y, (ψ t).2.1 = 0 := fun t ht ↦ by
    have htI := hψ.ordConnected.out hx hy ⟨ht.1.le, ht.2.le⟩
    have hconst : ∀ u ∈ Ioo x y, (ψ u).2.2 = (ψ x).2.2 := fun u hu ↦ by
      have huI := hψ.ordConnected.out hx hy ⟨hu.1.le, hu.2.le⟩
      linarith [hanti hx huI hu.1.le, hanti huI hy hu.2.le]
    have hev : (fun u ↦ (ψ u).2.2) =ᶠ[𝓝 t] fun _ ↦ (ψ x).2.2 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hconst
    have hd := deriv_eta_eq hψ htI
    rw [hev.deriv_eq, deriv_const'] at hd
    by_contra hne; nlinarith [ha, hd, mul_self_pos.mpr hne]
  let m := (x + y) / 2
  have hm_oo : m ∈ Ioo x y := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hev : (fun u ↦ (ψ u).2.1) =ᶠ[𝓝 m] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hm_oo.1 hm_oo.2) hτ_zero
  exact deriv_tau_ne_zero_of_tau_eq_zero hψ hnontriv
    (hψ.ordConnected.out hx hy ⟨hm_oo.1.le, hm_oo.2.le⟩) (hτ_zero m hm_oo)
    (by rw [hev.deriv_eq, deriv_const'])

/-- **Lemma `ln2`** (`\label{ln2}`): behavior of $\eta$ at critical points: when $c = 0$, $\eta$
is strictly decreasing and every critical point is an inflection point; when $c \neq 0$, critical
points satisfy $(c + a\tau)\tau = 0$ and are strict local minima/maxima. -/
theorem lem_ln2 {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : deriv (fun t ↦ (ψ t).2.2) s₀ = 0) :
    (c = 0 → StrictAntiOn (fun t ↦ (ψ t).2.2) I ∧
      deriv (deriv (fun t ↦ (ψ t).2.2)) s₀ = 0 ∧
      (∀ᶠ s in 𝓝[<] s₀, 0 < deriv (deriv (fun t ↦ (ψ t).2.2)) s) ∧
      (∀ᶠ s in 𝓝[>] s₀, deriv (deriv (fun t ↦ (ψ t).2.2)) s < 0)) ∧
    (c ≠ 0 → (c + a * (ψ s₀).2.1) * (ψ s₀).2.1 = 0 ∧
      ((ψ s₀).2.1 = 0 →
        deriv (deriv (fun t ↦ (ψ t).2.2)) s₀ = -c ^ 2 * (ψ s₀).1 + c * (ψ s₀).2.2 ∧
        deriv (deriv (fun t ↦ (ψ t).2.2)) s₀ ≠ 0 ∧
        (IsLocalMin (fun t ↦ (ψ t).2.2) s₀ ↔ 0 < -c ^ 2 * (ψ s₀).1 + c * (ψ s₀).2.2) ∧
        (IsLocalMax (fun t ↦ (ψ t).2.2) s₀ ↔ -c ^ 2 * (ψ s₀).1 + c * (ψ s₀).2.2 < 0)) ∧
      (c + a * (ψ s₀).2.1 = 0 →
        deriv (deriv (fun t ↦ (ψ t).2.2)) s₀ = -c * (ψ s₀).2.2 ∧
        deriv (deriv (fun t ↦ (ψ t).2.2)) s₀ ≠ 0 ∧
        (IsLocalMin (fun t ↦ (ψ t).2.2) s₀ ↔ c * (ψ s₀).2.2 < 0) ∧
        (IsLocalMax (fun t ↦ (ψ t).2.2) s₀ ↔ 0 < c * (ψ s₀).2.2))) := by
  have hsol := hmax.isSsSolOn
  have hprod : (c + a * (ψ s₀).2.1) * (ψ s₀).2.1 = 0 := by
    have := deriv_eta_eq hsol hs₀; rw [hcrit] at this; linarith
  have hη_cont : ContinuousAt (fun t ↦ (ψ t).2.2) s₀ := (hasDerivAt_eta hsol hs₀).continuousAt
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hτ₀ : (ψ s₀).2.1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linear_combination hprod : a * (ψ s₀).2.1 ^ 2 = 0)).resolve_left ha.ne')
    have hd2_eq : ∀ s ∈ I, deriv (deriv (fun t ↦ (ψ t).2.2)) s =
        -2 * a * (ψ s).2.1 * deriv (fun t ↦ (ψ t).2.1) s := fun s hs ↦ by
      rw [(hasDerivAt2_eta hsol hs).deriv, deriv_tau_eq hsol hs]; ring
    have hτ'₀ := deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv hs₀ hτ₀
    have hτ'_cont := (hasDerivAt2_tau hsol hs₀).continuousAt
    have hI_nhds := hsol.isOpen.mem_nhds hs₀
    refine ⟨strictAntiOn_eta_of_c_eq_zero ha hsol hnontriv,
      by rw [hd2_eq s₀ hs₀, hτ₀, mul_zero, zero_mul], ?_⟩
    rcases lt_or_gt_of_ne hτ'₀ with hτ' | hτ'
    · have hev := hτ'_cont.tendsto.eventually (eventually_lt_nhds hτ')
      refine ⟨?_, ?_⟩ <;> [filter_upwards [nhdsLT_pos_of_deriv_neg hτ₀ hτ',
          nhdsWithin_le_nhds hI_nhds, nhdsWithin_le_nhds hev] with s hs hsI hds;
        filter_upwards [nhdsGT_neg_of_deriv_neg hτ₀ hτ',
          nhdsWithin_le_nhds hI_nhds, nhdsWithin_le_nhds hev] with s hs hsI hds] <;>
      · rw [hd2_eq s hsI]; first | exact mul_pos_of_neg_of_neg (by nlinarith) hds |
          exact mul_neg_of_pos_of_neg (by nlinarith) hds
    · have hev := hτ'_cont.tendsto.eventually (eventually_gt_nhds hτ')
      refine ⟨?_, ?_⟩ <;> [filter_upwards [nhdsLT_neg_of_deriv_pos hτ₀ hτ',
          nhdsWithin_le_nhds hI_nhds, nhdsWithin_le_nhds hev] with s hs hsI hds;
        filter_upwards [nhdsGT_pos_of_deriv_pos hτ₀ hτ',
          nhdsWithin_le_nhds hI_nhds, nhdsWithin_le_nhds hev] with s hs hsI hds] <;>
      · rw [hd2_eq s hsI]; first | exact mul_pos (by nlinarith) hds |
          exact mul_neg_of_neg_of_pos (by nlinarith) hds
  · intro hc0; refine ⟨hprod, ?_, ?_⟩
    · intro hτ₀
      have hd2 : HasDerivAt (deriv (fun t ↦ (ψ t).2.2)) (-c ^ 2 * (ψ s₀).1 + c * (ψ s₀).2.2) s₀ :=
        (hasDerivAt2_eta hsol hs₀).congr_deriv (by rw [hτ₀]; ring)
      have hne : -c ^ 2 * (ψ s₀).1 + c * (ψ s₀).2.2 ≠ 0 := by
        have hτ' := deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv hs₀ hτ₀
        rw [deriv_tau_eq hsol hs₀, hτ₀] at hτ'
        intro heq; exact hτ' ((mul_eq_zero.mp (by linear_combination -heq :
          c * ((c + a * 0) * (ψ s₀).1 - (ψ s₀).2.2) = 0)).resolve_left hc0)
      exact ⟨hd2.deriv, hd2.deriv ▸ hne,
        isLocalMin_iff_pos_of_hasDerivAt2_ne_zero hη_cont hcrit hd2 hne,
        isLocalMax_iff_neg_of_hasDerivAt2_ne_zero hη_cont hcrit hd2 hne⟩
    · intro hcab
      have hd2 : HasDerivAt (deriv (fun t ↦ (ψ t).2.2)) (-c * (ψ s₀).2.2) s₀ :=
        (hasDerivAt2_eta hsol hs₀).congr_deriv (by
          linear_combination (2 * (ψ s₀).2.2 - (ψ s₀).1 * (c + 2 * a * (ψ s₀).2.1)) * hcab)
      have hne : -c * (ψ s₀).2.2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc0)
        (eta_ne_zero_of_add_mul_tau_eq_zero hsol hnontriv hs₀ hcab)
      exact ⟨hd2.deriv, hd2.deriv ▸ hne,
        (isLocalMin_iff_pos_of_hasDerivAt2_ne_zero hη_cont hcrit hd2 hne).trans
          ⟨by intro; linarith, by intro; linarith⟩,
        (isLocalMax_iff_neg_of_hasDerivAt2_ne_zero hη_cont hcrit hd2 hne).trans
          ⟨by intro; linarith, by intro; linarith⟩⟩

/-- **Lemma `ln3`** (`\label{ln3}`): classification of critical points of $\tau$, sign of
$c + a\tau(s_0)$ in $H \cup C$, and global minima of $\tau$ when $c = 0$ or $c > 0$ in
$H \cup C$. -/
theorem lem_ln3 {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hcrit : deriv (fun t ↦ (ψ t).2.1) s₀ = 0) :
    deriv (deriv (fun t ↦ (ψ t).2.1)) s₀ = 2 * (c + a * (ψ s₀).2.1) * (ψ s₀).2.1 ∧
    deriv (deriv (fun t ↦ (ψ t).2.1)) s₀ ≠ 0 ∧
    (IsLocalMin (fun t ↦ (ψ t).2.1) s₀ ↔ 0 < (ψ s₀).2.1 * (c + a * (ψ s₀).2.1)) ∧
    (IsLocalMax (fun t ↦ (ψ t).2.1) s₀ ↔ (ψ s₀).2.1 * (c + a * (ψ s₀).2.1) < 0) ∧
    (c = 0 → IsMinOn (fun t ↦ (ψ t).2.1) I s₀) ∧
    (ψ 0 ∈ setH ∪ setC → c + a * (ψ s₀).2.1 < 0) ∧
    (0 < c → ψ 0 ∈ setH ∪ setC → IsMinOn (fun t ↦ (ψ t).2.1) I s₀) := by
  have hsol := hmax.isSsSolOn
  have hcont : ContinuousOn (fun t ↦ (ψ t).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hcrit_data : ∀ s ∈ I, deriv (fun t ↦ (ψ t).2.1) s = 0 →
      (c + a * (ψ s).2.1) * (ψ s).1 = (ψ s).2.2 ∧
      HasDerivAt (deriv (fun t ↦ (ψ t).2.1)) (2 * (c + a * (ψ s).2.1) * (ψ s).2.1) s ∧
      2 * (c + a * (ψ s).2.1) * (ψ s).2.1 ≠ 0 := fun s hs hs_crit ↦ by
    have heq : (c + a * (ψ s).2.1) * (ψ s).1 = (ψ s).2.2 := by
      have := deriv_tau_eq hsol hs; rw [hs_crit] at this; linarith
    refine ⟨heq, (hasDerivAt2_tau hsol hs).congr_deriv (by linear_combination a * (ψ s).1 * heq),
      fun h0 ↦ (mul_eq_zero.mp h0).elim
        (fun h1 ↦ eta_ne_zero_of_add_mul_tau_eq_zero hsol hnontriv hs (by linarith)
          (by rw [← heq, show c + a * (ψ s).2.1 = 0 by linarith, zero_mul]))
        fun hτ ↦ deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv hs hτ hs_crit⟩
  have hHC_neg : ∀ s ∈ I, deriv (fun t ↦ (ψ t).2.1) s = 0 → ψ 0 ∈ setH ∪ setC →
      c + a * (ψ s).2.1 < 0 := fun s hs hs_crit hHC ↦ by
    obtain ⟨heq, _, _⟩ := hcrit_data s hs hs_crit
    rcases hHC with hH | hC
    · have hsH := mem_setH_of_isSsSolOn hsol hH hs
      nlinarith [(mem_setH_iff.mp hsH).2, setH_eta_pos hsH, heq]
    · have hsC := mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs)
      have hαη : (ψ s).1 * (ψ s).2.2 ≠ 0 := fun hmul ↦ by
        have hτ0 : (ψ s).2.1 = 0 := by
          have := hsC.2.1; rw [ssInvariant_def, mul_assoc, hmul, mul_zero, zero_add] at this
          exact sq_eq_zero_iff.mp this
        exact deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv hs hτ0 hs_crit
      have hneg := lt_of_le_of_ne (mul_nonpos_of_nonpos_of_nonneg hsC.2.2.1 hsC.2.2.2) hαη
      nlinarith [show (c + a * (ψ s).2.1) * (ψ s).1 ^ 2 = (ψ s).1 * (ψ s).2.2 by
        linear_combination (ψ s).1 * heq, sq_nonneg (ψ s).1]
  obtain ⟨_, hd2₀, hne₀⟩ := hcrit_data s₀ hs₀ hcrit
  have hτ_cont := (hasDerivAt_tau hsol hs₀).continuousAt
  have hmin_of_pos : (∀ m ∈ I, deriv (fun t ↦ (ψ t).2.1) m = 0 →
      0 < 2 * (c + a * (ψ m).2.1) * (ψ m).2.1) → IsMinOn (fun t ↦ (ψ t).2.1) I s₀ :=
    fun hpos_all ↦ isMinOn_of_no_localMax hsol.ordConnected hcont hs₀
      (strictLocalMin_of_hasDerivAt2_pos hτ_cont hcrit hd2₀ (hpos_all s₀ hs₀ hcrit))
      fun m hm hm_crit ↦ by
        obtain ⟨_, hm_d2, hm_ne⟩ := hcrit_data m hm hm_crit
        rw [isLocalMax_iff_neg_of_hasDerivAt2_ne_zero (hasDerivAt_tau hsol hm).continuousAt
          hm_crit hm_d2 hm_ne]
        linarith [hpos_all m hm hm_crit]
  refine ⟨hd2₀.deriv, hd2₀.deriv ▸ hne₀,
    (isLocalMin_iff_pos_of_hasDerivAt2_ne_zero hτ_cont hcrit hd2₀ hne₀).trans
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    (isLocalMax_iff_neg_of_hasDerivAt2_ne_zero hτ_cont hcrit hd2₀ hne₀).trans
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ?_, hHC_neg s₀ hs₀ hcrit, fun hc hHC ↦ hmin_of_pos fun m hm hm_crit ↦ mul_pos_of_neg_of_neg
      (by linarith [hHC_neg m hm hm_crit hHC]) (by nlinarith [hHC_neg m hm hm_crit hHC, ha, hc])⟩
  rintro rfl
  exact hmin_of_pos fun m hm hm_crit ↦ lt_of_le_of_ne
    (by nlinarith [sq_nonneg (ψ m).2.1, ha]) (hcrit_data m hm hm_crit).2.2.symm

/-! ### 3. Zeros of $\tau$ and $c + a\tau$, and Infinite Critical Points (Lemma `ln4`) -/

/-- **Lemma `ln4` (i)**: for $c \ge 0$, $\tau$ has at most two zeros in $I$. -/
theorem lem_ln4_i {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) :
    (I ∩ {s | (ψ s).2.1 = 0}).Finite ∧ (I ∩ {s | (ψ s).2.1 = 0}).ncard ≤ 2 := by
  have hsol := hmax.isSsSolOn
  refine atMostTwo_zeros_of_no_pos_max hsol.ordConnected
    ((continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn)
    (fun s hs hτ ↦ deriv_tau_ne_zero_of_tau_eq_zero hsol hnontriv hs hτ)
    fun m hm hm_pos hm_crit ↦ ?_
  rw [(lem_ln3 ha hmax hnontriv hm hm_crit).2.2.2.1]
  nlinarith [mul_pos hm_pos (by nlinarith [ha, hc, hm_pos] : 0 < c + a * (ψ m).2.1)]

/-- **Lemma `ln4` (ii)**: $\tau$ has infinitely many zeros in $I$ iff $\alpha$, $\tau$, and $\eta$
each have infinitely many critical points in $I$. -/
theorem lem_ln4_ii {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) :
    (I ∩ {s | (ψ s).2.1 = 0}).Infinite ↔
      (I ∩ {s | deriv (fun t ↦ (ψ t).1) s = 0}).Infinite ∧
      (I ∩ {s | deriv (fun t ↦ (ψ t).2.1) s = 0}).Infinite ∧
      (I ∩ {s | deriv (fun t ↦ (ψ t).2.2) s = 0}).Infinite := by
  have hsol := hmax.isSsSolOn
  have hα_eq : I ∩ {s | deriv (fun t ↦ (ψ t).1) s = 0} = I ∩ {s | (ψ s).2.1 = 0} := by
    ext s; refine and_congr_right fun hs ↦ ?_
    simp only [mem_ofPred_eq]; rw [deriv_alpha_eq hsol hs]
  have hη_sub : I ∩ {s | (ψ s).2.1 = 0} ⊆ I ∩ {s | deriv (fun t ↦ (ψ t).2.2) s = 0} :=
    fun s hs ↦ ⟨hs.1, by simp only [mem_ofPred_eq]; rw [deriv_eta_eq hsol hs.1, hs.2, mul_zero]⟩
  refine ⟨fun hinf ↦ ⟨hα_eq ▸ hinf, fun hfin ↦ ?_, hinf.mono hη_sub⟩,
    fun ⟨hα_inf, _, _⟩ ↦ hα_eq ▸ hα_inf⟩
  obtain ⟨F, hF⟩ := hfin.exists_finset_coe
  obtain ⟨A, hA_sub, hA_card⟩ := hinf.exists_subset_card_eq (F.card + 2)
  let emb := A.orderEmbOfFin hA_card
  have hrole : ∀ i : Fin (F.card + 1), ∃ r ∈ Ioo (emb i.castSucc) (emb i.succ),
      r ∈ (F : Set ℝ) := fun i ↦ by
    have hi1 := hA_sub (Finset.orderEmbOfFin_mem A hA_card i.castSucc)
    have hi2 := hA_sub (Finset.orderEmbOfFin_mem A hA_card i.succ)
    obtain ⟨r, hr, hdr⟩ := exists_deriv_eq_zero (emb.strictMono Fin.castSucc_lt_succ)
      (((continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn).mono
        (hsol.ordConnected.out hi1.1 hi2.1)) (hi1.2.trans hi2.2.symm)
    exact ⟨r, hr, hF ▸ ⟨hsol.ordConnected.out hi1.1 hi2.1 ⟨hr.1.le, hr.2.le⟩, hdr⟩⟩
  choose r hr_oo hr_F using hrole
  have hinj : Function.Injective (fun i : Fin (F.card + 1) ↦ (⟨r i, hr_F i⟩ : F)) := fun i j ↦ by
    intro hij; have hrij : r i = r j := congrArg Subtype.val hij; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;>
      have := emb.monotone (Fin.succ_le_castSucc_iff.mpr h) <;>
      linarith [(hr_oo i).1, (hr_oo i).2, (hr_oo j).1, (hr_oo j).2]
  have := Fintype.card_le_of_injective _ hinj; simp at this

private lemma lem_ln4_iii_setS {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hS : ψ 0 ∈ setS) :
    (I ∩ {s | c + a * (ψ s).2.1 = 0}).Finite ∧
    (I ∩ {s | c + a * (ψ s).2.1 = 0}).ncard ≤ 2 := by
  have hsol := hmax.isSsSolOn; let k : ℝ → ℝ := fun s ↦ c + a * (ψ s).2.1
  have hcont_τ : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hcont_k : ContinuousOn k I := continuousOn_const.add (continuousOn_const.mul hcont_τ)
  have hcont_η : ContinuousOn (fun s ↦ (ψ s).2.2) I :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hderiv_k : ∀ s ∈ I, HasDerivAt k (a * deriv (fun t ↦ (ψ t).2.1) s) s := fun s hs ↦ by
    simpa [k, deriv_tau_eq hsol hs] using (hasDerivAt_tau hsol hs).const_mul a |>.const_add c
  have hzero_k : ∀ s ∈ I, k s = 0 → deriv k s = -a * (ψ s).2.2 ∧ deriv k s ≠ 0 :=
    fun s hs hk ↦ by
      have hd := (hderiv_k s hs).deriv
      rw [deriv_tau_eq hsol hs, show c + a * (ψ s).2.1 = 0 from hk, zero_mul, zero_sub] at hd
      exact ⟨by linarith, hd ▸ mul_ne_zero ha.ne'
        (neg_ne_zero.mpr (eta_ne_zero_of_add_mul_tau_eq_zero hsol hnontriv hs hk))⟩
  refine finite_ncard_le_two_of_no_three fun u₁ hu₁ u₂ hu₂ u₃ hu₃ h12 h23 ↦ ?_
  have hsub_u : Icc u₁ u₃ ⊆ I := hsol.ordConnected.out hu₁.1 hu₃.1
  have hfin := finite_zeros_of_compact (fun s hs ↦ (hderiv_k s (hsub_u hs)).differentiableAt)
    (fun s hs hk ↦ (hzero_k s (hsub_u hs) hk).2)
  classical
  have hnext : ∀ p q, p ∈ Icc u₁ u₃ → q ∈ Icc u₁ u₃ → p < q → k q = 0 →
      ∃ r ∈ Ioc p q, k r = 0 ∧ ∀ t ∈ Ioo p r, k t ≠ 0 := fun p q hp hq hpq hkq ↦ by
    have hqF := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hq, hkq⟩, hpq⟩
    let r := (hfin.toFinset.filter (p < ·)).min' ⟨q, hqF⟩
    have hr := Finset.mem_filter.mp (Finset.min'_mem _ ⟨q, hqF⟩)
    have hr_mem := hfin.mem_toFinset.mp hr.1
    exact ⟨r, ⟨hr.2, Finset.min'_le _ q hqF⟩, hr_mem.2, fun t ht hkt ↦ by
      linarith [Finset.min'_le _ t (Finset.mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr ⟨⟨hp.1.trans ht.1.le, ht.2.le.trans hr_mem.1.2⟩, hkt⟩, ht.1⟩), ht.2]⟩
  obtain ⟨s₂, hs₂_oc, hk₂, hno12⟩ :=
    hnext u₁ u₂ ⟨le_rfl, (h12.trans h23).le⟩ ⟨h12.le, h23.le⟩ h12 hu₂.2
  have hs₂_cc : s₂ ∈ Icc u₁ u₃ := ⟨hs₂_oc.1.le, hs₂_oc.2.trans h23.le⟩
  obtain ⟨s₃, hs₃_oc, hk₃, hno23⟩ :=
    hnext s₂ u₃ hs₂_cc ⟨(h12.trans h23).le, le_rfl⟩ (hs₂_oc.2.trans_lt h23) hu₃.2
  have hs₂I : s₂ ∈ I := hsub_u hs₂_cc
  have hs₃I : s₃ ∈ I := hsub_u ⟨hs₂_cc.1.trans hs₃_oc.1.le, hs₃_oc.2⟩
  have hτ_neg : ∀ s ∈ Icc u₁ s₃, (ψ s).2.1 < 0 := by
    have hτ₁ : (ψ u₁).2.1 < 0 := by have h : c + a * (ψ u₁).2.1 = 0 := hu₁.2; nlinarith
    have hτ₃ : (ψ s₃).2.1 < 0 := by have h : c + a * (ψ s₃).2.1 = 0 := hk₃; nlinarith
    by_contra hnot; push Not at hnot; obtain ⟨s, hs_cc, hs_nonneg⟩ := hnot
    have hs_oo : s ∈ Ioo u₁ s₃ := ⟨lt_of_le_of_ne hs_cc.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hs_cc.2 (fun h ↦ by subst h; linarith)⟩
    obtain ⟨m, hm, htm, hm_loc⟩ := interior_max_of_gt_endpoints (hs₂_oc.1.trans hs₃_oc.1)
      (hcont_τ.mono (hsol.ordConnected.out hu₁.1 hs₃I)) hs_oo
      (hτ₁.trans_le hs_nonneg) (hτ₃.trans_le hs_nonneg)
    rw [(lem_ln3 ha hmax hnontriv (hsol.ordConnected.out hu₁.1 hs₃I ⟨hm.1.le, hm.2.le⟩)
      hm_loc.deriv_eq_zero).2.2.2.1] at hm_loc
    nlinarith [show 0 < c + a * (ψ m).2.1 by nlinarith [ha, hc, hs_nonneg.trans htm]]
  have hbound : ∀ {p q : ℝ} (σ : ℝ), σ ^ 2 = 1 → p ∈ I → q ∈ I → p < q →
      Icc p q ⊆ Icc u₁ s₃ → (∀ t ∈ Ioo p q, k t ≠ 0) → k p = 0 → k q = 0 →
      (∃ t ∈ Ioo p q, 0 < σ * k t) → 0 < σ * (c - a) :=
    fun {p q} σ hσ hpI hqI hpq hsub_pq hno hp0 hq0 ⟨t₀, ht₀, hkt₀⟩ ↦ by
      have hσ_ne : σ ≠ 0 := fun h ↦ by simp [h] at hσ
      have hpos : ∀ t ∈ Ioo p q, 0 < σ * k t := fun t ht ↦ by
        by_contra hle
        have hkt : σ * k t < 0 := lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero hσ_ne (hno t ht))
        have hck := (hcont_k.mono (hsol.ordConnected.out hpI hqI)).const_mul σ
        rcases le_total t₀ t with h | h <;>
          [obtain ⟨z, hz, hkz⟩ := intermediate_value_Icc' h
            (hck.mono (Icc_subset_Icc ht₀.1.le ht.2.le)) ⟨hkt.le, hkt₀.le⟩;
           obtain ⟨z, hz, hkz⟩ := intermediate_value_Icc h
            (hck.mono (Icc_subset_Icc ht.1.le ht₀.2.le)) ⟨hkt.le, hkt₀.le⟩] <;>
          exact hno z ⟨by linarith [hz.1, ht₀.1, ht.1], by linarith [hz.2, ht₀.2, ht.2]⟩
            ((mul_eq_zero.mp hkz).resolve_left hσ_ne)
      have hη_deriv : ∀ r ∈ I, k r = 0 →
          deriv (fun t ↦ σ * k t) r = -a * (σ * (ψ r).2.2) ∧ σ * (ψ r).2.2 ≠ 0 :=
        fun r hr hkr ↦ ⟨by rw [((hderiv_k r hr).const_mul σ).deriv,
            ← (hderiv_k r hr).deriv, (hzero_k r hr hkr).1]; ring,
          mul_ne_zero hσ_ne (eta_ne_zero_of_add_mul_tau_eq_zero hsol hnontriv hr hkr)⟩
      have hηp : σ * (ψ p).2.2 < 0 := lt_of_le_of_ne (not_lt.mp fun hp' ↦ by
        obtain ⟨t, ht, hkt⟩ := exists_mem_Ioo_of_eventually_nhdsGT hpq
          (nhdsGT_neg_of_deriv_neg (f := fun t ↦ σ * k t) (mul_eq_zero_of_right σ hp0)
            (by rw [(hη_deriv p hpI hp0).1]; nlinarith))
        exact lt_irrefl 0 ((hpos t ht).trans hkt)) (hη_deriv p hpI hp0).2
      have hηq : 0 < σ * (ψ q).2.2 := lt_of_le_of_ne (not_lt.mp fun hq' ↦ by
        obtain ⟨t, ht, hkt⟩ := exists_mem_Ioo_of_eventually_nhdsLT hpq
          (nhdsLT_neg_of_deriv_pos (f := fun t ↦ σ * k t) (mul_eq_zero_of_right σ hq0)
            (by rw [(hη_deriv q hqI hq0).1]; nlinarith))
        exact lt_irrefl 0 ((hpos t ht).trans hkt)) (hη_deriv q hqI hq0).2.symm
      obtain ⟨b, hb, hηb⟩ := intermediate_value_Icc hpq.le
        ((hcont_η.mono (hsol.ordConnected.out hpI hqI)).const_mul σ) ⟨hηp.le, hηq.le⟩
      have hb_oo : b ∈ Ioo p q := ⟨lt_of_le_of_ne hb.1 (fun h ↦ by subst h; linarith),
        lt_of_le_of_ne hb.2 (fun h ↦ by subst h; linarith)⟩
      have hbS := mem_setS_iff.mp (mem_setS_of_isSsSolOn hsol hS (hsol.ordConnected.out hpI hqI hb))
      rw [ssInvariant_def, (mul_eq_zero.mp hηb).resolve_left hσ_ne, mul_zero, zero_add] at hbS
      have hτb : (ψ b).2.1 = -1 :=
        (sq_eq_one_iff.mp hbS).resolve_left (by linarith [hτ_neg b (hsub_pq hb)])
      have hkb := hpos b hb_oo; dsimp [k] at hkb; rw [hτb] at hkb; linarith
  let σ : ℝ := if deriv k s₂ < 0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_deriv : deriv (fun t ↦ σ * k t) s₂ < 0 := by
    rw [((hderiv_k s₂ hs₂I).const_mul σ).deriv, ← (hderiv_k s₂ hs₂I).deriv]; dsimp [σ]
    split_ifs with h
    · rw [one_mul]; exact h
    · have := lt_of_le_of_ne (not_lt.mp h) (hzero_k s₂ hs₂I hk₂).2.symm; linarith
  obtain ⟨t₁, ht₁, h1⟩ := exists_mem_Ioo_of_eventually_nhdsLT hs₂_oc.1
    (nhdsLT_pos_of_deriv_neg (f := fun t ↦ σ * k t) (mul_eq_zero_of_right σ hk₂) hσ_deriv)
  obtain ⟨t₂, ht₂, h2⟩ := exists_mem_Ioo_of_eventually_nhdsGT hs₃_oc.1
    (nhdsGT_neg_of_deriv_neg (f := fun t ↦ σ * k t) (mul_eq_zero_of_right σ hk₂) hσ_deriv)
  linarith [hbound σ hσ_sq hu₁.1 hs₂I hs₂_oc.1 (fun _ h ↦ ⟨h.1, h.2.trans hs₃_oc.1.le⟩) hno12
    hu₁.2 hk₂ ⟨t₁, ht₁, h1⟩, hbound (-σ) (by rw [neg_sq]; exact hσ_sq) hs₂I hs₃I hs₃_oc.1
    (fun _ h ↦ ⟨hs₂_oc.1.le.trans h.1, h.2⟩) hno23 hk₂ hk₃ ⟨t₂, ht₂, by linarith⟩]

/-- **Lemma `ln4` (iii)**: $c + a\tau$ has at most two zeros in $I$. -/
theorem lem_ln4_iii {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) :
    (I ∩ {s | c + a * (ψ s).2.1 = 0}).Finite ∧
    (I ∩ {s | c + a * (ψ s).2.1 = 0}).ncard ≤ 2 := by
  have hsol := hmax.isSsSolOn
  have hcont_τ : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hcont_k : ContinuousOn (fun s ↦ c + a * (ψ s).2.1) I :=
    continuousOn_const.add (continuousOn_const.mul hcont_τ)
  have hderiv_k : ∀ s ∈ I,
      deriv (fun t ↦ c + a * (ψ t).2.1) s = a * deriv (fun t ↦ (ψ t).2.1) s := fun s hs ↦ by
    rw [((hasDerivAt_tau hsol hs).const_mul a |>.const_add c).deriv, (hasDerivAt_tau hsol hs).deriv]
  have hzero_k : ∀ s ∈ I, c + a * (ψ s).2.1 = 0 →
      deriv (fun t ↦ c + a * (ψ t).2.1) s ≠ 0 := fun s hs hk ↦ by
    rw [hderiv_k s hs]; refine mul_ne_zero ha.ne' ?_
    rw [deriv_tau_eq hsol hs, hk, zero_mul, zero_sub]
    exact neg_ne_zero.mpr (eta_ne_zero_of_add_mul_tau_eq_zero hsol hnontriv hs hk)
  rcases le_or_gt c 0 with hc | hc
  · refine atMostTwo_zeros_of_no_pos_max hsol.ordConnected hcont_k hzero_k fun m hm hp hc' hk ↦ ?_
    have hm_dτ := (mul_eq_zero.mp (hderiv_k m hm ▸ hc')).resolve_left ha.ne'
    have hmax_τ : IsLocalMax (fun t ↦ (ψ t).2.1) m := by
      filter_upwards [hk] with t ht
      change c + a * (ψ t).2.1 ≤ c + a * (ψ m).2.1 at ht; nlinarith [ha]
    rw [(lem_ln3 ha hmax hnontriv hm hm_dτ).2.2.2.1] at hmax_τ
    nlinarith [show 0 < (ψ m).2.1 by nlinarith [ha, hc, hp], hp]
  · rcases h0 with hHC | hS
    · refine atMostTwo_zeros_of_crit_subsingleton hsol.ordConnected hcont_k
        fun x hx y hy hdx hdy ↦ ?_
      have hx' := (mul_eq_zero.mp (hderiv_k x hx ▸ hdx)).resolve_left ha.ne'
      have hy' := (mul_eq_zero.mp (hderiv_k y hy ▸ hdy)).resolve_left ha.ne'
      have hmin_eq : (ψ x).2.1 = (ψ y).2.1 := le_antisymm
        ((lem_ln3 ha hmax hnontriv hx hx').2.2.2.2.2.2 hc hHC hy)
        ((lem_ln3 ha hmax hnontriv hy hy').2.2.2.2.2.2 hc hHC hx)
      by_contra hxy; wlog hlt : x < y generalizing x y
      · exact this y hy x hx hdy hdx hy' hx' hmin_eq.symm (Ne.symm hxy)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy))
      have hcab := (lem_ln3 ha hmax hnontriv hx hx').2.2.2.2.2.1 hHC
      have h0' : (c + a * (ψ x).2.1) * (ψ x).1 - (ψ x).2.2 = 0 := by
        rw [← deriv_tau_eq hsol hx, hx']
      have hstrict := strictLocalMin_of_hasDerivAt2_pos (hasDerivAt_tau hsol hx).continuousAt hx'
        ((hasDerivAt2_tau hsol hx).congr_deriv (show _ = 2 * (c + a * (ψ x).2.1) * (ψ x).2.1 by
          rw [h0', mul_zero, zero_add])) (by nlinarith [ha, hc, hcab])
      obtain ⟨t, ht, hpt⟩ := exists_mem_Ioo_of_eventually_nhdsGT hlt ((nhdsGT_le_nhdsNE x) hstrict)
      obtain ⟨m, hm, htm, hm_loc⟩ := interior_max_of_gt_endpoints hlt
        (hcont_τ.mono (hsol.ordConnected.out hx hy)) ht hpt (hmin_eq ▸ hpt)
      have hmp : (ψ m).2.1 ≤ (ψ x).2.1 :=
        (lem_ln3 ha hmax hnontriv (hsol.ordConnected.out hx hy ⟨hm.1.le, hm.2.le⟩)
          hm_loc.deriv_eq_zero).2.2.2.2.2.2 hc hHC hx
      linarith
    · exact lem_ln4_iii_setS ha hc hmax hnontriv hS

/-- **Lemma `ln4`** (`\label{ln4}`): bounds on zeros of $\tau$ ($c \ge 0$) and $c + a\tau$,
and equivalence between infinite zeros of $\tau$ and infinite critical points ($c < 0$). -/
theorem lem_ln4 {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) :
    (0 ≤ c → (I ∩ {s | (ψ s).2.1 = 0}).Finite ∧ (I ∩ {s | (ψ s).2.1 = 0}).ncard ≤ 2) ∧
    (c < 0 → ((I ∩ {s | (ψ s).2.1 = 0}).Infinite ↔
      (I ∩ {s | deriv (fun t ↦ (ψ t).1) s = 0}).Infinite ∧
      (I ∩ {s | deriv (fun t ↦ (ψ t).2.1) s = 0}).Infinite ∧
      (I ∩ {s | deriv (fun t ↦ (ψ t).2.2) s = 0}).Infinite)) ∧
    ((I ∩ {s | c + a * (ψ s).2.1 = 0}).Finite ∧
      (I ∩ {s | c + a * (ψ s).2.1 = 0}).ncard ≤ 2) :=
  ⟨fun hc ↦ lem_ln4_i ha hc hmax hnontriv,
   fun _ ↦ lem_ln4_ii hmax,
   lem_ln4_iii ha hmax hnontriv h0⟩

end Papers.arxiv_2109_03677
