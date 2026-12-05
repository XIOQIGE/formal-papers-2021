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

public import Papers.arxiv_2109_03677.OdeMonotonicity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# Endpoint Filters, Time Reversal, and Tail Monotonicity Helpers

Formalization of the endpoint filters `leftEnd`/`rightEnd` approaching $\omega_-$/$\omega_+$ on a
maximal open interval $I$, the time-reversal symmetry `revSsSol` of `\eqref{s2}`, and monotone-tail
calculus helpers used in Lemma `c41` and subsequent asymptotic lemmas.

## Main declarations

- `leftEnd`, `rightEnd`: filters approaching the left and right endpoints of $I$.
- `leftEnd_eq_atBot`, `rightEnd_eq_atTop`, `leftEnd_eq_nhdsGT`, `rightEnd_eq_nhdsLT`:
  identification of `leftEnd`/`rightEnd` with `atBot`/`atTop` or `𝓝[>] (sInf I)`/`𝓝[<] (sSup I)`.
- `revSsSol`, `isSsSolOn_rev`, `isMaximalSsSol_rev`, `isTrivialSsSol_rev_iff`:
  time-reversal symmetry $(\alpha, \tau, \eta)(s) \mapsto (-\alpha(-s), \tau(-s), -\eta(-s))$.
- `TailMono3`, `tailMono3_of_unbdd_left`, `tailMono3_of_unbdd_right`,
  `exists_forall_le_or_ge_of_mono_unbdd`, `abs_sub_le_mul_of_hasDerivAt_le`.

## Source correspondence

- `Self_similar_cone2021.tex` Section 2 (endpoint conventions $(\omega_-, \omega_+)$ and tail
  monotonicity from `Lemma ln6` used in `Lemma c41` onward, lines 659–723).
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2109_03677

/-! ### 1. Endpoint Filters `leftEnd` and `rightEnd` -/

/-- Filter approaching the left endpoint $\omega_-$ inside a nonempty open interval $I$. -/
noncomputable def leftEnd (I : Set ℝ) : Filter ℝ :=
  ⨅ r ∈ I, 𝓟 (I ∩ Iio r)

/-- Filter approaching the right endpoint $\omega_+$ inside a nonempty open interval $I$. -/
noncomputable def rightEnd (I : Set ℝ) : Filter ℝ :=
  ⨅ r ∈ I, 𝓟 (I ∩ Ioi r)

lemma leftEnd_def (I : Set ℝ) : leftEnd I = ⨅ r ∈ I, 𝓟 (I ∩ Iio r) := by rfl
lemma rightEnd_def (I : Set ℝ) : rightEnd I = ⨅ r ∈ I, 𝓟 (I ∩ Ioi r) := by rfl

lemma exists_mem_I_inter_Iio {I : Set ℝ} (hI : IsOpen I) {r : ℝ} (hr : r ∈ I) :
    ∃ t, t ∈ I ∩ Iio r := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI r hr
  exact ⟨r - ε / 2, hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    linarith), sub_lt_self r (half_pos hε)⟩

lemma exists_mem_I_inter_Ioi {I : Set ℝ} (hI : IsOpen I) {r : ℝ} (hr : r ∈ I) :
    ∃ t, t ∈ I ∩ Ioi r := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI r hr
  exact ⟨r + ε / 2, hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith), lt_add_of_pos_right r (half_pos hε)⟩

lemma leftEnd_hasBasis {I : Set ℝ} (hne : I.Nonempty) :
    (leftEnd I).HasBasis (fun r ↦ r ∈ I) (fun r ↦ I ∩ Iio r) := by
  rw [leftEnd_def]
  refine hasBasis_biInf_principal (fun r₁ hr₁ r₂ hr₂ ↦ ?_) hne
  rcases le_total r₁ r₂ with hle | hle
  · exact ⟨r₁, hr₁, subset_rfl, fun x hx ↦ ⟨hx.1, hx.2.trans_le hle⟩⟩
  · exact ⟨r₂, hr₂, fun x hx ↦ ⟨hx.1, hx.2.trans_le hle⟩, subset_rfl⟩

lemma rightEnd_hasBasis {I : Set ℝ} (hne : I.Nonempty) :
    (rightEnd I).HasBasis (fun r ↦ r ∈ I) (fun r ↦ I ∩ Ioi r) := by
  rw [rightEnd_def]
  refine hasBasis_biInf_principal (fun r₁ hr₁ r₂ hr₂ ↦ ?_) hne
  rcases le_total r₁ r₂ with hle | hle
  · exact ⟨r₂, hr₂, fun x hx ↦ ⟨hx.1, hle.trans_lt hx.2⟩, subset_rfl⟩
  · exact ⟨r₁, hr₁, subset_rfl, fun x hx ↦ ⟨hx.1, hle.trans_lt hx.2⟩⟩

lemma leftEnd_neBot {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) : (leftEnd I).NeBot :=
  (leftEnd_hasBasis hne).neBot_iff.mpr fun hr ↦ exists_mem_I_inter_Iio hI hr

lemma rightEnd_neBot {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) : (rightEnd I).NeBot :=
  (rightEnd_hasBasis hne).neBot_iff.mpr fun hr ↦ exists_mem_I_inter_Ioi hI hr

lemma leftEnd_eq_atBot {I : Set ℝ} (hord : I.OrdConnected) (hne : I.Nonempty)
    (hunbdd : ¬ BddBelow I) : leftEnd I = atBot := by
  refine le_antisymm ?_ ?_
  · rw [atBot_basis.ge_iff]
    intro b _
    obtain ⟨r, hr, hrb⟩ := not_bddBelow_iff.mp hunbdd b
    exact (leftEnd_hasBasis hne).mem_iff.mpr ⟨r, hr, fun x hx ↦ (hx.2.trans hrb).le⟩
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr (mem_atBot_sets.mpr ?_)
    refine ⟨r - 1, fun x hx ↦ ?_⟩
    obtain ⟨t, ht, htx⟩ := not_bddBelow_iff.mp hunbdd x
    exact ⟨hord.out ht hr ⟨htx.le, by linarith⟩,
      lt_of_le_of_lt hx (sub_lt_self r zero_lt_one)⟩

lemma rightEnd_eq_atTop {I : Set ℝ} (hord : I.OrdConnected) (hne : I.Nonempty)
    (hunbdd : ¬ BddAbove I) : rightEnd I = atTop := by
  refine le_antisymm ?_ ?_
  · rw [atTop_basis.ge_iff]
    intro b _
    obtain ⟨r, hr, hbr⟩ := not_bddAbove_iff.mp hunbdd b
    exact (rightEnd_hasBasis hne).mem_iff.mpr ⟨r, hr, fun x hx ↦ (hbr.trans hx.2).le⟩
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr (mem_atTop_sets.mpr ?_)
    refine ⟨r + 1, fun x hx ↦ ?_⟩
    obtain ⟨t, ht, hxt⟩ := not_bddAbove_iff.mp hunbdd x
    exact ⟨hord.out hr ht ⟨by linarith, hxt.le⟩,
      lt_of_lt_of_le (lt_add_of_pos_right r zero_lt_one) hx⟩

lemma leftEnd_eq_nhdsGT {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected) (hne : I.Nonempty)
    (hbdd : BddBelow I) : leftEnd I = 𝓝[>] (sInf I) := by
  have hsInf_lt : ∀ r ∈ I, sInf I < r := fun r hr ↦ by
    obtain ⟨t, ht, htr⟩ := exists_mem_I_inter_Iio hI hr
    exact lt_of_le_of_lt (csInf_le hbdd ht) htr
  refine le_antisymm ?_ ?_
  · rw [(nhdsGT_basis (sInf I)).ge_iff]
    intro b hb
    obtain ⟨r, hr, hrb⟩ := exists_lt_of_csInf_lt hne hb
    refine (leftEnd_hasBasis hne).mem_iff.mpr ⟨r, hr, fun x hx ↦ ⟨?_, hx.2.trans hrb⟩⟩
    exact hsInf_lt x hx.1
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr ?_
    filter_upwards [Ioo_mem_nhdsGT (hsInf_lt r hr)] with x hx
    obtain ⟨t, ht, htx⟩ := exists_lt_of_csInf_lt hne hx.1
    exact ⟨hord.out ht hr ⟨htx.le, hx.2.le⟩, hx.2⟩

lemma rightEnd_eq_nhdsLT {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected) (hne : I.Nonempty)
    (hbdd : BddAbove I) : rightEnd I = 𝓝[<] (sSup I) := by
  have hlt_sSup : ∀ r ∈ I, r < sSup I := fun r hr ↦ by
    obtain ⟨t, ht, hrt⟩ := exists_mem_I_inter_Ioi hI hr
    exact lt_of_lt_of_le hrt (le_csSup hbdd ht)
  refine le_antisymm ?_ ?_
  · rw [(nhdsLT_basis (sSup I)).ge_iff]
    intro a ha
    obtain ⟨r, hr, har⟩ := IsLUB.exists_between (isLUB_csSup hne hbdd) ha
    refine (rightEnd_hasBasis hne).mem_iff.mpr ⟨r, hr, fun x hx ↦ ⟨har.1.trans hx.2, ?_⟩⟩
    exact hlt_sSup x hx.1
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ le_principal_iff.mpr ?_
    filter_upwards [Ioo_mem_nhdsLT (hlt_sSup r hr)] with x hx
    obtain ⟨t, ht, hxt⟩ := IsLUB.exists_between (isLUB_csSup hne hbdd) hx.2
    exact ⟨hord.out hr ht ⟨hx.1.le, hxt.1.le⟩, hx.1⟩

lemma tendsto_leftEnd_atTop_iff {I : Set ℝ} (hne : I.Nonempty) {f : ℝ → ℝ} :
    Tendsto f (leftEnd I) atTop ↔ ∀ M : ℝ, ∃ u ∈ I, ∀ s ∈ I ∩ Iio u, M ≤ f s := by
  simpa only [true_implies, mem_Ici] using (leftEnd_hasBasis hne).tendsto_iff atTop_basis

lemma tendsto_rightEnd_atTop_iff {I : Set ℝ} (hne : I.Nonempty) {f : ℝ → ℝ} :
    Tendsto f (rightEnd I) atTop ↔ ∀ M : ℝ, ∃ u ∈ I, ∀ s ∈ I ∩ Ioi u, M ≤ f s := by
  simpa only [true_implies, mem_Ici] using (rightEnd_hasBasis hne).tendsto_iff atTop_basis

lemma tendsto_leftEnd_atBot_iff {I : Set ℝ} (hne : I.Nonempty) {f : ℝ → ℝ} :
    Tendsto f (leftEnd I) atBot ↔ ∀ M : ℝ, ∃ u ∈ I, ∀ s ∈ I ∩ Iio u, f s ≤ M := by
  simpa only [true_implies, mem_Iic] using (leftEnd_hasBasis hne).tendsto_iff atBot_basis

lemma tendsto_rightEnd_atBot_iff {I : Set ℝ} (hne : I.Nonempty) {f : ℝ → ℝ} :
    Tendsto f (rightEnd I) atBot ↔ ∀ M : ℝ, ∃ u ∈ I, ∀ s ∈ I ∩ Ioi u, f s ≤ M := by
  simpa only [true_implies, mem_Iic] using (rightEnd_hasBasis hne).tendsto_iff atBot_basis

lemma tendsto_leftEnd_nhds_iff {I : Set ℝ} (hne : I.Nonempty) {f : ℝ → ℝ} {L : ℝ} :
    Tendsto f (leftEnd I) (𝓝 L) ↔
      ∀ ε > 0, ∃ u ∈ I, ∀ s ∈ I ∩ Iio u, |f s - L| < ε := by
  simpa only [Metric.mem_ball, Real.dist_eq] using
    (leftEnd_hasBasis hne).tendsto_iff (Metric.nhds_basis_ball (x := L))

lemma tendsto_rightEnd_nhds_iff {I : Set ℝ} (hne : I.Nonempty) {f : ℝ → ℝ} {L : ℝ} :
    Tendsto f (rightEnd I) (𝓝 L) ↔
      ∀ ε > 0, ∃ u ∈ I, ∀ s ∈ I ∩ Ioi u, |f s - L| < ε := by
  simpa only [Metric.mem_ball, Real.dist_eq] using
    (rightEnd_hasBasis hne).tendsto_iff (Metric.nhds_basis_ball (x := L))

lemma tendsto_leftEnd_rev_iff {I : Set ℝ} (hne : I.Nonempty) {f : ℝ → ℝ} {F : Filter ℝ} :
    Tendsto (fun s ↦ f (-s)) (leftEnd (Neg.neg ⁻¹' I)) F ↔ Tendsto f (rightEnd I) F := by
  classical
  have hne' : (Neg.neg ⁻¹' I).Nonempty := ⟨-hne.some, by simpa using hne.some_mem⟩
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨u, hu, hfu⟩ := (leftEnd_hasBasis hne').mem_iff.mp (h hs)
    exact (rightEnd_hasBasis hne).mem_iff.mpr ⟨-u, hu, fun t ht ↦ by
      simpa using hfu (a := -t) ⟨by simpa using ht.1, neg_lt.mpr ht.2⟩⟩
  · obtain ⟨u, hu, hfu⟩ := (rightEnd_hasBasis hne).mem_iff.mp (h hs)
    exact (leftEnd_hasBasis hne').mem_iff.mpr
      ⟨-u, by simpa using hu, fun t ht ↦ hfu ⟨ht.1, lt_neg.mp ht.2⟩⟩

/-! ### 2. Time-Reversal Symmetry of `\eqref{s2}` -/

/-- Time-reversal symmetry $(\alpha, \tau, \eta)(s) \mapsto (-\alpha(-s), \tau(-s), -\eta(-s))$
preserving `\eqref{s2}` and $2\alpha\eta + \tau^2$. -/
def revSsSol (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (-(ψ (-s)).1, (ψ (-s)).2.1, -(ψ (-s)).2.2)

@[simp] lemma revSsSol_fst (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : (revSsSol ψ s).1 = -(ψ (-s)).1 := by rfl
@[simp] lemma revSsSol_snd_fst (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    (revSsSol ψ s).2.1 = (ψ (-s)).2.1 := by rfl
@[simp] lemma revSsSol_snd_snd (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    (revSsSol ψ s).2.2 = -(ψ (-s)).2.2 := by rfl

@[simp] lemma ssInvariant_rev (ψ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    ssInvariant (revSsSol ψ s) = ssInvariant (ψ (-s)) := by
  simp only [ssInvariant_def, revSsSol_fst, revSsSol_snd_fst, revSsSol_snd_snd]; ring

lemma isSsSolOn_rev {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) : IsSsSolOn a c (revSsSol ψ) (Neg.neg ⁻¹' I) := by
  rw [isSsSolOn_iff]
  refine ⟨hsol.isOpen.preimage continuous_neg,
    ⟨fun _ h1 _ h2 _ h ↦ hsol.ordConnected.out h2 h1 ⟨neg_le_neg h.2, neg_le_neg h.1⟩⟩,
    by simpa using hsol.zero_mem, fun s hs ↦ ?_⟩
  rw [ssVecField_def]
  exact (((hasDerivAt_alpha hsol hs).scomp s (hasDerivAt_neg s)).neg.congr_deriv
    (by simp only [revSsSol_snd_fst]; ring)).prodMk
    ((((hasDerivAt_tau hsol hs).scomp s (hasDerivAt_neg s)).congr_deriv
      (by simp only [revSsSol_fst, revSsSol_snd_fst, revSsSol_snd_snd]; ring)).prodMk
    (((hasDerivAt_eta hsol hs).scomp s (hasDerivAt_neg s)).neg.congr_deriv
      (by simp only [revSsSol_snd_fst]; ring)))

lemma isMaximalSsSol_rev {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) : IsMaximalSsSol a c (revSsSol ψ) (Neg.neg ⁻¹' I) := by
  let J : Set ℝ := Neg.neg ⁻¹' I
  have hnorm : ∀ s, ‖revSsSol ψ s‖ = ‖ψ (-s)‖ :=
    fun s ↦ by simp [revSsSol, Prod.norm_def, Real.norm_eq_abs]
  rw [isMaximalSsSol_iff]
  refine ⟨isSsSolOn_rev hmax.isSsSolOn, fun K δ hδ hδ0 ↦ ?_, fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨hsub, heq⟩ := hmax.maximal (isSsSolOn_rev hδ) (by
      simpa [revSsSol] using congrArg (fun p : ℝ × ℝ × ℝ ↦ (-p.1, p.2.1, -p.2.2)) hδ0)
    exact ⟨fun s hs ↦ hsub (by simpa using hs), fun s hs ↦ by
      simpa [revSsSol] using congrArg (fun p : ℝ × ℝ × ℝ ↦ (-p.1, p.2.1, -p.2.2))
        (heq (show -s ∈ Neg.neg ⁻¹' K by simpa using hs))⟩
  · have hI : BddBelow I := ⟨-B, fun t ht ↦ by linarith [hB (show -t ∈ J by simpa [J] using ht)]⟩
    rw [show sSup J = -sInf I by rw [show J = -I from rfl, Real.sSup_neg]]
    exact ((hmax.tendsto_norm_nhdsGT hI).comp (by simpa using
      (tendsto_neg_nhdsLT : Tendsto Neg.neg (𝓝[<] (-sInf I)) _))).congr fun s ↦ (hnorm s).symm
  · have hI : BddAbove I := ⟨-B, fun t ht ↦ by linarith [hB (show -t ∈ J by simpa [J] using ht)]⟩
    rw [show sInf J = -sSup I by rw [show J = -I from rfl, Real.sInf_neg]]
    exact ((hmax.tendsto_norm_nhdsLT hI).comp tendsto_neg_nhdsGT_neg).congr fun s ↦ (hnorm s).symm

lemma isTrivialSsSol_rev_iff {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsTrivialSsSol (revSsSol ψ) (Neg.neg ⁻¹' I) ↔ IsTrivialSsSol ψ I := by
  rw [isTrivialSsSol_iff, isTrivialSsSol_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, fun s hs ↦ by simpa using hb (-s) (by simpa using hs)⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, fun s hs ↦ hb (-s) hs⟩⟩

/-! ### 3. Monotone Tail and Calculus Helpers -/

/-- Componentwise monotonicity (`MonotoneOn` or `AntitoneOn`) of $\psi = (\alpha, \tau, \eta)$
on a set $J$. -/
abbrev TailMono3 (ψ : ℝ → ℝ × ℝ × ℝ) (J : Set ℝ) : Prop :=
  (MonotoneOn (fun t ↦ (ψ t).1) J ∨ AntitoneOn (fun t ↦ (ψ t).1) J) ∧
  (MonotoneOn (fun t ↦ (ψ t).2.1) J ∨ AntitoneOn (fun t ↦ (ψ t).2.1) J) ∧
  (MonotoneOn (fun t ↦ (ψ t).2.2) J ∨ AntitoneOn (fun t ↦ (ψ t).2.2) J)

lemma tailMono3_rev {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} {s₂ : ℝ}
    (h : TailMono3 ψ (I ∩ Ioi s₂)) : TailMono3 (revSsSol ψ) (Neg.neg ⁻¹' I ∩ Iio (-s₂)) := by
  have hrev : ∀ {g : ℝ → ℝ}, (MonotoneOn g (I ∩ Ioi s₂) ∨ AntitoneOn g (I ∩ Ioi s₂)) →
      MonotoneOn (fun t ↦ g (-t)) (Neg.neg ⁻¹' I ∩ Iio (-s₂)) ∨
        AntitoneOn (fun t ↦ g (-t)) (Neg.neg ⁻¹' I ∩ Iio (-s₂)) := fun hg ↦
    let sw {a : ℝ} (ha : a ∈ Neg.neg ⁻¹' I ∩ Iio (-s₂)) : -a ∈ I ∩ Ioi s₂ :=
      ⟨ha.1, lt_neg.mp ha.2⟩
    hg.elim (fun hm ↦ Or.inr fun _ hx _ hy hxy ↦ hm (sw hy) (sw hx) (neg_le_neg hxy))
      fun ha' ↦ Or.inl fun _ hx _ hy hxy ↦ ha' (sw hy) (sw hx) (neg_le_neg hxy)
  have hneg : ∀ {g : ℝ → ℝ}, (MonotoneOn g (I ∩ Ioi s₂) ∨ AntitoneOn g (I ∩ Ioi s₂)) →
      MonotoneOn (fun t ↦ -g (-t)) (Neg.neg ⁻¹' I ∩ Iio (-s₂)) ∨
        AntitoneOn (fun t ↦ -g (-t)) (Neg.neg ⁻¹' I ∩ Iio (-s₂)) := fun hg ↦
    (hrev hg).elim (fun hm ↦ Or.inr fun _ hx _ hy hxy ↦ neg_le_neg (hm hx hy hxy))
      fun ha' ↦ Or.inl fun _ hx _ hy hxy ↦ neg_le_neg (ha' hx hy hxy)
  exact ⟨hneg h.1, hrev h.2.1, hneg h.2.2⟩

lemma tail_unbdd_of_left_unbdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) {s₁ sbar : ℝ} (hs₁ : s₁ ∈ I) (hsbar : sbar ∈ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |f s| ≤ M) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio s₁, |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (hsol.ordConnected.out hs₁ hsbar))
  refine hunbdd ⟨max M M₀, fun s hs ↦ ?_⟩
  rcases lt_or_ge s s₁ with hlt | hge
  · exact (hM s ⟨hs.1, hlt⟩).trans (le_max_left _ _)
  · have hbd := hM₀ s ⟨hge, hs.2.le⟩
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans (le_max_right _ _)

lemma exists_forall_le_or_ge_of_mono_unbdd {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) {s₁ : ℝ} (hs₁ : s₁ ∈ I) {f : ℝ → ℝ} (hcont : ContinuousOn f I)
    (hm : MonotoneOn f (I ∩ Iio s₁) ∨ AntitoneOn f (I ∩ Iio s₁))
    (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio s₁, |f s| ≤ M) :
    (MonotoneOn f (I ∩ Iio s₁) ∧ ∀ B : ℝ, ∃ u ∈ I ∩ Iio s₁, ∀ s ∈ I ∩ Iio u, f s ≤ B) ∨
    (AntitoneOn f (I ∩ Iio s₁) ∧ ∀ B : ℝ, ∃ u ∈ I ∩ Iio s₁, ∀ s ∈ I ∩ Iio u, B ≤ f s) := by
  obtain ⟨u₀, hu₀⟩ := exists_mem_I_inter_Iio hI hs₁
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (hord.out hu₀.1 hs₁))
  have hunbdd_u₀ : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio u₀, |f s| ≤ M := by
    intro ⟨M, hM⟩; refine hunbdd ⟨max M M₀, fun s hs ↦ ?_⟩
    rcases lt_or_ge s u₀ with hlt | hge
    · exact (hM s ⟨hs.1, hlt⟩).trans (le_max_left _ _)
    · have hbd := hM₀ s ⟨hge, hs.2.le⟩
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans (le_max_right _ _)
  rcases hm with hmon | hant
  · refine Or.inl ⟨hmon, fun B ↦ ?_⟩
    have hex : ∃ u ∈ I ∩ Iio u₀, f u ≤ B := by
      by_contra hnot; push Not at hnot
      exact hunbdd_u₀ ⟨max |B| |f u₀|, fun s hs ↦ by
        have h1 : B < f s := hnot s hs
        have h2 : f s ≤ f u₀ := hmon ⟨hs.1, hs.2.trans hu₀.2⟩ hu₀ hs.2.le
        exact abs_le.mpr ⟨by linarith [abs_le.mp (le_max_left |B| |f u₀|)],
          by linarith [(abs_le.mp (le_max_right |B| |f u₀|)).2]⟩⟩
    obtain ⟨u, hu, hfu⟩ := hex
    exact ⟨u, ⟨hu.1, hu.2.trans hu₀.2⟩, fun s hs ↦
      (hmon ⟨hs.1, hs.2.trans (hu.2.trans hu₀.2)⟩ ⟨hu.1, hu.2.trans hu₀.2⟩ hs.2.le).trans hfu⟩
  · refine Or.inr ⟨hant, fun B ↦ ?_⟩
    have hex : ∃ u ∈ I ∩ Iio u₀, B ≤ f u := by
      by_contra hnot; push Not at hnot
      exact hunbdd_u₀ ⟨max |B| |f u₀|, fun s hs ↦ by
        have h1 : f s < B := hnot s hs
        have h2 : f u₀ ≤ f s := hant ⟨hs.1, hs.2.trans hu₀.2⟩ hu₀ hs.2.le
        exact abs_le.mpr ⟨by linarith [(abs_le.mp (le_max_right |B| |f u₀|)).1],
          by linarith [(abs_le.mp (le_max_left |B| |f u₀|)).2]⟩⟩
    obtain ⟨u, hu, hfu⟩ := hex
    exact ⟨u, ⟨hu.1, hu.2.trans hu₀.2⟩, fun s hs ↦
      hfu.trans (hant ⟨hs.1, hs.2.trans (hu.2.trans hu₀.2)⟩ ⟨hu.1, hu.2.trans hu₀.2⟩ hs.2.le)⟩

lemma deriv_nonneg_of_monotoneOn {I : Set ℝ} (hI : IsOpen I) {s₁ : ℝ}
    {f f' : ℝ → ℝ} (hm : MonotoneOn f (I ∩ Iio s₁))
    (hd : ∀ s ∈ I ∩ Iio s₁, HasDerivAt f (f' s) s) {s : ℝ} (hs : s ∈ I ∩ Iio s₁) :
    0 ≤ f' s := by
  have hslope : ∀ᶠ t in 𝓝[>] s, 0 ≤ slope f s t := by
    filter_upwards [nhdsWithin_le_nhds ((hI.inter isOpen_Iio).mem_nhds hs),
      self_mem_nhdsWithin] with t ht (hst : s < t)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hm hs ht hst.le)) (sub_pos.mpr hst).le
  exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hd s hs)).mono_left
    (nhdsGT_le_nhdsNE s)) hslope

lemma tailMono3_of_unbdd_left {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M) :
    ∃ s₁ ∈ I, s₁ ≤ sbar ∧ TailMono3 ψ (I ∩ Iio s₁) := by
  rcases lt_or_ge c 0 with hc | hc
  · have hdisj : (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).2.2| ≤ M) := by
      by_contra hnot; push Not at hnot
      obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩, ⟨M₃, hM₃⟩⟩ := hnot
      refine hunbdd ⟨max M₁ (max M₂ M₃), fun s hs ↦ ?_⟩
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact ⟨(hM₁ s hs).trans (le_max_left _ _),
        (hM₂ s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hM₃ s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    obtain ⟨s₁, hs₁, hm⟩ := ((lem_ln6 ha hmax hnontriv h0).2 hc sbar hsbar).1 hdisj
    exact ⟨s₁, hs₁.1, hs₁.2.le, hm⟩
  · obtain ⟨s₁, hs₁, _, _, _, hm, _⟩ := (lem_ln6 ha hmax hnontriv h0).1 hc
    rcases le_total s₁ sbar with hle | hle
    · exact ⟨s₁, hs₁, hle, hm⟩
    · have hsub : I ∩ Iio sbar ⊆ I ∩ Iio s₁ := fun _ h ↦ ⟨h.1, h.2.trans_le hle⟩
      exact ⟨sbar, hsbar, le_rfl,
        hm.1.elim (fun m ↦ Or.inl (m.mono hsub)) (fun m ↦ Or.inr (m.mono hsub)),
        hm.2.1.elim (fun m ↦ Or.inl (m.mono hsub)) (fun m ↦ Or.inr (m.mono hsub)),
        hm.2.2.elim (fun m ↦ Or.inl (m.mono hsub)) (fun m ↦ Or.inr (m.mono hsub))⟩

lemma tailMono3_of_unbdd_right {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, ‖ψ s‖ ≤ M) :
    ∃ s₂ ∈ I, sbar ≤ s₂ ∧ TailMono3 ψ (I ∩ Ioi s₂) := by
  rcases lt_or_ge c 0 with hc | hc
  · have hdisj : (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.1| ≤ M) ∨
        (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).2.2| ≤ M) := by
      by_contra hnot; push Not at hnot
      obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩, ⟨M₃, hM₃⟩⟩ := hnot
      refine hunbdd ⟨max M₁ (max M₂ M₃), fun s hs ↦ ?_⟩
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact ⟨(hM₁ s hs).trans (le_max_left _ _),
        (hM₂ s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hM₃ s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    obtain ⟨s₂, hs₂, hm⟩ := ((lem_ln6 ha hmax hnontriv h0).2 hc sbar hsbar).2 hdisj
    exact ⟨s₂, hs₂.1, hs₂.2.le, hm⟩
  · obtain ⟨_, _, s₂, hs₂, _, _, hm⟩ := (lem_ln6 ha hmax hnontriv h0).1 hc
    rcases le_total sbar s₂ with hle | hle
    · exact ⟨s₂, hs₂, hle, hm⟩
    · have hsub : I ∩ Ioi sbar ⊆ I ∩ Ioi s₂ := fun _ h ↦ ⟨h.1, hle.trans_lt h.2⟩
      exact ⟨sbar, hsbar, le_rfl,
        hm.1.elim (fun m ↦ Or.inl (m.mono hsub)) (fun m ↦ Or.inr (m.mono hsub)),
        hm.2.1.elim (fun m ↦ Or.inl (m.mono hsub)) (fun m ↦ Or.inr (m.mono hsub)),
        hm.2.2.elim (fun m ↦ Or.inl (m.mono hsub)) (fun m ↦ Or.inr (m.mono hsub))⟩

lemma norm_bdd_of_coord_bdd {ψ : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ} {Mα Mτ Mη : ℝ}
    (h1 : ∀ s ∈ J, |(ψ s).1| ≤ Mα) (h2 : ∀ s ∈ J, |(ψ s).2.1| ≤ Mτ)
    (h3 : ∀ s ∈ J, |(ψ s).2.2| ≤ Mη) : ∀ s ∈ J, ‖ψ s‖ ≤ max Mα (max Mτ Mη) := fun s hs ↦ by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨(h1 s hs).trans (le_max_left _ _),
    (h2 s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h3 s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma abs_sub_le_mul_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hM : ∀ t ∈ Icc a b, |f' t| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
    have hdiff : f b - f a = f' ξ * (b - a) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; exact hslope.symm
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hM ξ (Ioo_subset_Icc_self hξ)) (sub_nonneg.mpr hab)

end Papers.arxiv_2109_03677
