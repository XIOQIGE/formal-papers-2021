module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_05136.ParabolicSuperpotential

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Clarke Subdifferential Bounds for the Parabolic Superpotential (Proposition 5.1 (2)–(3))

This module formalizes the Aubin–Clarke directional derivative inequality, quantitative
subdifferential growth bounds (Proposition 5.1 (2)–(3), ``), and Hahn–Banach
subdifferential pullback along $\mathcal{W}_0 \hookrightarrow \mathcal{V}$ (``,
``) from Section 5 of Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi,
Mourad El Ouali, and Anand Srivastav, *Hemivariational Inequalities on Graphs*
(`arXiv:2106.05136v1`, `main.tex`, lines 626–634 and 721–726).

## Main declarations

- `Papers.arxiv_2106_05136.clarkeDirDeriv_timeSumFunctional_le`: discrete Aubin–Clarke
  directional derivative inequality for `timeSumFunctional` on `TimeVertexL2 G T`
  (Proposition 5.1 (2)).
- `Papers.arxiv_2106_05136.clarkeDirDeriv_timeSumFunctional_le_sqrt`,
  `Papers.arxiv_2106_05136.norm_le_timeSqrt_of_mem_clarkeSubdiff`,
  `Papers.arxiv_2106_05136.timeAlphaJ`,
  `Papers.arxiv_2106_05136.clarkeDirDeriv_timeSumFunctional_le_timeAlphaJ`,
  `Papers.arxiv_2106_05136.norm_le_timeAlphaJ_of_mem_clarkeSubdiff`,
  `Papers.arxiv_2106_05136.integrableOn_tsum_clarkeDirDeriv_eval`,
  `Papers.arxiv_2106_05136.tsum_clarkeDirDeriv_timeSumFunctional_eq_integral`: quantitative upper
  bounds on $\mathsf{J}^0(\phi; \psi)$ and $\|\theta\|_{\mathcal{V}^*}$ for
  $\theta \in \partial\mathsf{J}(\phi)$ (Proposition 5.1 (3), ``), together with the
  Fubini interchange identity for the integrated Clarke directional derivative.
- `Papers.arxiv_2106_05136.exists_mem_clarkeSubdiff_timeSumFunctional_comp`: Hahn–Banach
  subdifferential pullback $\partial(\mathsf{J} \circ \iota)(u) \subseteq
  \iota^* \partial\mathsf{J}(\iota u)$ along the dense embedding
  $\iota : \mathcal{W}_0 \hookrightarrow \mathcal{V}$ (``).

## Source correspondence

- Proposition 5.1 (2)–(3) (`main.tex`, lines 626–634, ``):
  `clarkeDirDeriv_timeSumFunctional_le`, `clarkeDirDeriv_timeSumFunctional_le_sqrt`,
  `norm_le_timeSqrt_of_mem_clarkeSubdiff`, `timeAlphaJ`,
  `clarkeDirDeriv_timeSumFunctional_le_timeAlphaJ`, `norm_le_timeAlphaJ_of_mem_clarkeSubdiff`.
- Section 5 (`main.tex`, lines 721–726, ``, ``):
  `exists_mem_clarkeSubdiff_timeSumFunctional_comp`.

## Formalization Notes

Formalization notes:

- In Proposition 5.1 (`main.tex`, line 632), the subdifferential
  $\partial(\mathsf{J}_{|\mathcal{V}})(\phi)$ on $\mathcal{V}$ is formalized directly as
  `TauCeti.clarkeSubdiff (timeSumFunctional G T j) φ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

namespace Papers.arxiv_2106_05136

section TimeSumFunctionalBounds

variable {V : Type u}

private lemma clarkeDirDeriv_eq_iInf_iSup_rat_clamped {g : ℝ → ℝ} (hg : Continuous g) (a d M : ℝ)
    (hM_quot : ∀ h s : ℝ, |h| < 1 → 0 < s → s < 1 → |(g (a + h + s * d) - g (a + h)) / s| ≤ M)
    (hM_dir : |TauCeti.clarkeDirDeriv g a d| ≤ M) :
    TauCeti.clarkeDirDeriv g a d =
      ⨅ n : ℕ, ⨆ p : ℚ × ℚ,
        if |(p.1 : ℝ)| < 1 / ((n : ℝ) + 1) ∧ (0 : ℝ) < (p.2 : ℝ) ∧
            (p.2 : ℝ) < 1 / ((n : ℝ) + 1) then
          max (-M) (min M ((g (a + p.1 + p.2 * d) - g (a + p.1)) / p.2))
        else -M := by
  let term : ℕ → ℚ × ℚ → ℝ := fun n p ↦
    if |(p.1 : ℝ)| < 1 / ((n : ℝ) + 1) ∧ (0 : ℝ) < (p.2 : ℝ) ∧
        (p.2 : ℝ) < 1 / ((n : ℝ) + 1) then
      max (-M) (min M ((g (a + p.1 + p.2 * d) - g (a + p.1)) / p.2))
    else -M
  have hterm_ge : ∀ n p, -M ≤ term n p := fun n p ↦ by
    dsimp [term]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hterm_le : ∀ n p, term n p ≤ M := fun n p ↦ by
    dsimp [term]; split_ifs with h
    · exact max_le (neg_le_self (by linarith [abs_nonneg (TauCeti.clarkeDirDeriv g a d)]))
        (min_le_left _ _)
    · linarith [abs_nonneg (TauCeti.clarkeDirDeriv g a d)]
  have hsup_bdd : ∀ n : ℕ, BddAbove (Set.range (term n)) := fun n ↦
    ⟨M, by rintro _ ⟨p, rfl⟩; exact hterm_le n p⟩
  have hinf_bdd : BddBelow (Set.range (fun n : ℕ ↦ ⨆ p : ℚ × ℚ, term n p)) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hterm_ge n (0, 1)).trans (le_ciSup (hsup_bdd n) (0, 1))
  let l := 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)
  let f_q : ℝ × ℝ → ℝ := fun q ↦ (g (a + q.1 + q.2 * d) - g (a + q.1)) / q.2
  have hlim_eq : TauCeti.clarkeDirDeriv g a d = Filter.limsup f_q l := by
    rw [TauCeti.clarkeDirDeriv_def]
    have hmap : Filter.map (fun p : ℝ × ℝ ↦ (g (p.1 + p.2 • d) - g p.1) / p.2)
        (𝓝 a ×ˢ 𝓝[>] 0) = Filter.map f_q l := by
      have hshift : Filter.map (fun x : ℝ ↦ x - a) (𝓝 a) = 𝓝 0 := by simp
      have hid : Filter.map id (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := Filter.map_id
      dsimp [l]
      rw [← hshift, ← hid, Filter.prod_map_map_eq, Filter.map_map]
      congr 1; ext q
      have hadd : a + (q.1 - a) = q.1 := by ring
      dsimp [f_q]; rw [hadd]
    have hmem (c : ℝ) :
        (∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0, (g (p.1 + p.2 • d) - g p.1) / p.2 ≤ c) ↔
          ∀ᶠ q in l, f_q q ≤ c := by
      have h1 : (∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0, (g (p.1 + p.2 • d) - g p.1) / p.2 ≤ c) ↔
          ∀ᶠ y in Filter.map (fun p : ℝ × ℝ ↦ (g (p.1 + p.2 • d) - g p.1) / p.2)
            (𝓝 a ×ˢ 𝓝[>] 0), y ≤ c := Iff.rfl
      have h2 : (∀ᶠ q in l, f_q q ≤ c) ↔ ∀ᶠ y in Filter.map f_q l, y ≤ c := Iff.rfl
      rw [h1, h2, hmap]
    rw [Filter.limsup_eq, Filter.limsup_eq]
    congr 1; ext c; exact hmem c
  have hbox_all : ∀ᶠ q : ℝ × ℝ in l, |q.1| < 1 ∧ 0 < q.2 ∧ q.2 < 1 := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 := by
      rw [Metric.eventually_nhds_iff]
      exact ⟨1, zero_lt_one, fun x hx ↦ by simpa [Real.dist_eq] using hx⟩
    exact Filter.eventually_prod_iff.mpr
      ⟨fun x ↦ |x| < 1, h1, fun s ↦ 0 < s ∧ s < 1, Ioo_mem_nhdsGT zero_lt_one,
        fun {x} hx {s} hs ↦ ⟨hx, hs⟩⟩
  have hle_dir : (⨅ n : ℕ, ⨆ p : ℚ × ℚ, term n p) ≤ TauCeti.clarkeDirDeriv g a d := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hbdd_up : l.IsBoundedUnder (· ≤ ·) f_q :=
      ⟨M, hbox_all.mono fun q ⟨hq1, hq2_pos, hq2_lt⟩ ↦
        (abs_le.mp (hM_quot q.1 q.2 hq1 hq2_pos hq2_lt)).2⟩
    have hev : ∀ᶠ q in l, f_q q < TauCeti.clarkeDirDeriv g a d + ε :=
      Filter.eventually_lt_of_limsup_lt
        (hlim_eq ▸ lt_add_of_pos_right (TauCeti.clarkeDirDeriv g a d) hε) hbdd_up
    rw [Filter.eventually_prod_iff] at hev
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
    rw [Metric.eventually_nhds_iff] at hP
    obtain ⟨δ₁, hδ₁, hPδ⟩ := hP
    obtain ⟨δ₂, hδ₂, hQδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hQ)
    let δ : ℝ := min 1 (min δ₁ δ₂)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ hδ₂)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < δ * (n : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp hn
      nlinarith
    refine (ciInf_le hinf_bdd n).trans (ciSup_le fun p ↦ ?_)
    dsimp [term]
    split_ifs with hp
    · obtain ⟨hp1, hp2_pos, hp2_lt⟩ := hp
      have hp1_δ₁ : dist (p.1 : ℝ) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero]
        exact hp1.trans (hinv_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hp2_δ₂ : dist (p.2 : ℝ) 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hp2_pos]
        exact hp2_lt.trans (hinv_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hlt := hPQ (hPδ hp1_δ₁) (hQδ hp2_δ₂ hp2_pos)
      refine max_le ?_ ((min_le_right _ _).trans hlt.le)
      linarith [(abs_le.mp hM_dir).1]
    · linarith [(abs_le.mp hM_dir).1]
  have hge_dir : TauCeti.clarkeDirDeriv g a d ≤ ⨅ n : ℕ, ⨆ p : ℚ × ℚ, term n p := by
    refine le_ciInf fun n ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_pos
    have hinv_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    have hfreq : ∃ᶠ q in l, TauCeti.clarkeDirDeriv g a d - ε < f_q q := by
      have hcob : l.IsCoboundedUnder (· ≤ ·) f_q :=
        Filter.isCoboundedUnder_le_of_eventually_le l
          (hbox_all.mono fun q ⟨hq1, hq2_pos, hq2_lt⟩ ↦
            (abs_le.mp (hM_quot q.1 q.2 hq1 hq2_pos hq2_lt)).1)
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      simp only [not_lt] at hnot
      have hle : Filter.limsup f_q l ≤ TauCeti.clarkeDirDeriv g a d - ε :=
        Filter.limsup_le_of_le hcob hnot
      rw [← hlim_eq] at hle
      linarith
    have hnhds :
        {q : ℝ × ℝ | |q.1| < 1 / ((n : ℝ) + 1) ∧ 0 < q.2 ∧ q.2 < 1 / ((n : ℝ) + 1)} ∈ l := by
      have h1 : {x : ℝ | |x| < 1 / ((n : ℝ) + 1)} ∈ 𝓝 (0 : ℝ) := by
        rw [Metric.mem_nhds_iff]
        exact ⟨1 / ((n : ℝ) + 1), hinv_pos, fun x hx ↦ by simpa [Real.dist_eq] using hx⟩
      exact Filter.mem_of_superset (Filter.prod_mem_prod h1 (Ioo_mem_nhdsGT hinv_pos))
        fun q ⟨hq1, hq2⟩ ↦ ⟨hq1, hq2.1, hq2.2⟩
    obtain ⟨q, hq_gt, hq1, hq2_pos, hq2_lt⟩ := (hfreq.and_eventually hnhds).exists
    have hcont_q : ContinuousAt f_q q := by
      have hnum : ContinuousAt (fun x : ℝ × ℝ ↦ g (a + x.1 + x.2 * d) - g (a + x.1)) q :=
        (hg.continuousAt.comp ((continuous_const.add continuous_fst).add
          (continuous_snd.mul continuous_const)).continuousAt).sub
          (hg.continuousAt.comp (continuous_const.add continuous_fst).continuousAt)
      exact hnum.div continuous_snd.continuousAt hq2_pos.ne'
    have hmem_nhds : {x : ℝ × ℝ |
        TauCeti.clarkeDirDeriv g a d - ε < f_q x ∧
          |x.1| < 1 / ((n : ℝ) + 1) ∧ 0 < x.2 ∧ x.2 < 1 / ((n : ℝ) + 1)} ∈ 𝓝 q := by
      have h1 : {x : ℝ | |x| < 1 / ((n : ℝ) + 1)} ∈ 𝓝 q.1 :=
        continuous_abs.continuousAt.eventually (gt_mem_nhds hq1)
      have h2 : {s : ℝ | 0 < s ∧ s < 1 / ((n : ℝ) + 1)} ∈ 𝓝 q.2 :=
        isOpen_Ioo.mem_nhds ⟨hq2_pos, hq2_lt⟩
      exact (hcont_q.eventually (lt_mem_nhds hq_gt)).and
        ((continuous_fst.continuousAt.eventually h1).and
          (continuous_snd.continuousAt.eventually h2))
    have hdense : DenseRange (fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    obtain ⟨p, hp_mem_int⟩ := hdense.exists_mem_open
      isOpen_interior ⟨q, mem_interior_iff_mem_nhds.mpr hmem_nhds⟩
    obtain ⟨hp_gt, hp1, hp2_pos, hp2_lt⟩ := interior_subset hp_mem_int
    have hp_le_M : f_q ((p.1 : ℝ), (p.2 : ℝ)) ≤ M :=
      (abs_le.mp (hM_quot p.1 p.2 (hp1.trans_le hinv_le1) hp2_pos (hp2_lt.trans_le hinv_le1))).2
    have hterm_eq : term n p = f_q ((p.1 : ℝ), (p.2 : ℝ)) := by
      dsimp [term, f_q]
      split_ifs with h
      · rw [min_eq_right hp_le_M, max_eq_right]
        linarith [(abs_le.mp (hM_quot p.1 p.2 (hp1.trans_le hinv_le1) hp2_pos
          (hp2_lt.trans_le hinv_le1))).1]
      · exact False.elim (h ⟨hp1, hp2_pos, hp2_lt⟩)
    have hle_sup : term n p ≤ ⨆ r : ℚ × ℚ, term n r := le_ciSup (hsup_bdd n) p
    linarith
  exact le_antisymm hge_dir hle_dir

private lemma aestronglyMeasurable_clarkeDirDeriv_eval
    {G : WeightedDigraph V} {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ ψ : TimeVertexL2 G T) (v : V) :
    AEStronglyMeasurable (fun t ↦ TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v))
      (volume.restrict (Set.Ioo 0 T)) := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have hφ : AEStronglyMeasurable (fun t ↦ φ t v) μ := aestronglyMeasurable_eval_timeVertexL2 φ v
  have hψ : AEStronglyMeasurable (fun t ↦ ψ t v) μ := aestronglyMeasurable_eval_timeVertexL2 ψ v
  let B0 : ℝ → ℝ := fun t ↦ α_j * (3 + 2 * |φ t v| + |ψ t v|) * |ψ t v| + 1
  have hB0_meas : AEStronglyMeasurable B0 μ := by
    have hmφ : AEStronglyMeasurable (fun t ↦ |φ t v|) μ := hφ.norm
    have hmψ : AEStronglyMeasurable (fun t ↦ |ψ t v|) μ := hψ.norm
    refine (((((hmφ.const_mul 2).const_add 3).add hmψ).const_mul α_j).mul
      hmψ).const_add 1 |>.congr (ae_of_all _ fun t ↦ ?_)
    dsimp [B0]; ring
  let term : ℕ → ℚ × ℚ → ℝ → ℝ := fun n p t ↦
    if |(p.1 : ℝ)| < 1 / ((n : ℝ) + 1) ∧ (0 : ℝ) < (p.2 : ℝ) ∧
        (p.2 : ℝ) < 1 / ((n : ℝ) + 1) then
      max (-B0 t) (min (B0 t) ((j t (φ t v + p.1 + p.2 * ψ t v) - j t (φ t v + p.1)) / p.2))
    else -B0 t
  have hterm_meas : ∀ (n : ℕ) (p : ℚ × ℚ), AEStronglyMeasurable (term n p) μ := by
    intro n p
    by_cases hp : |(p.1 : ℝ)| < 1 / ((n : ℝ) + 1) ∧ (0 : ℝ) < (p.2 : ℝ) ∧
        (p.2 : ℝ) < 1 / ((n : ℝ) + 1)
    · have h1 : AEStronglyMeasurable (fun t ↦ j t (φ t v + p.1 + p.2 * ψ t v)) μ :=
        aestronglyMeasurable_caratheodory hj.measurable
          (hj.ae.mono fun _ ht ↦ ht.1.continuous)
          ((hφ.add_const (p.1 : ℝ)).add (hψ.const_mul (p.2 : ℝ)))
      have h2 : AEStronglyMeasurable (fun t ↦ j t (φ t v + p.1)) μ :=
        aestronglyMeasurable_caratheodory hj.measurable
          (hj.ae.mono fun _ ht ↦ ht.1.continuous)
          (hφ.add_const (p.1 : ℝ))
      have hquot : AEStronglyMeasurable
          (fun t ↦ (j t (φ t v + p.1 + p.2 * ψ t v) - j t (φ t v + p.1)) / p.2) μ :=
        ((h1.sub h2).mul_const (p.2 : ℝ)⁻¹).congr
          (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
      have hmin : AEStronglyMeasurable
          (fun t ↦ max (-B0 t) (min (B0 t)
            ((j t (φ t v + p.1 + p.2 * ψ t v) - j t (φ t v + p.1)) / p.2))) μ :=
        hB0_meas.neg.sup (hB0_meas.inf hquot)
      exact hmin.congr
        (ae_of_all _ fun t ↦ by dsimp [term]; split_ifs; rfl)
    · exact hB0_meas.neg.congr
        (ae_of_all _ fun t ↦ by dsimp [term]; split_ifs; rfl)
  have hlim_meas : AEStronglyMeasurable (fun t ↦ ⨅ n : ℕ, ⨆ p : ℚ × ℚ, term n p t) μ :=
    aestronglyMeasurable_iInf fun n ↦ aestronglyMeasurable_iSup fun p ↦ hterm_meas n p
  refine hlim_meas.congr ?_
  filter_upwards [ae_hasSublinearClarkeGrowth hj] with t ht
  have hM_quot : ∀ h s : ℝ, |h| < 1 → 0 < s → s < 1 →
      |(j t (φ t v + h + s * ψ t v) - j t (φ t v + h)) / s| ≤ B0 t := by
    intro h s hh hs0 hs1
    have hsub := abs_sub_le_of_hasSublinearClarkeGrowth ht
      (φ t v + h + s * ψ t v) (φ t v + h)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hs0] at hsub
    have hα := hj.pos.le
    have hψ_nn := abs_nonneg (ψ t v)
    have h1 : |φ t v + h + s * ψ t v| ≤ |φ t v| + 1 + |ψ t v| := by
      have ha1 := abs_add_le (φ t v + h) (s * ψ t v)
      have ha2 := abs_add_le (φ t v) h
      rw [abs_mul, abs_of_pos hs0] at ha1
      have : s * |ψ t v| ≤ 1 * |ψ t v| := mul_le_mul_of_nonneg_right hs1.le hψ_nn
      linarith
    have h2 : |φ t v + h| ≤ |φ t v| + 1 := by
      have ha2 := abs_add_le (φ t v) h
      linarith
    have hsum_le : 1 + |φ t v + h + s * ψ t v| + |φ t v + h| ≤ 3 + 2 * |φ t v| + |ψ t v| := by
      linarith
    have hprod : α_j * (1 + |φ t v + h + s * ψ t v| + |φ t v + h|) * |ψ t v| ≤
        α_j * (3 + 2 * |φ t v| + |ψ t v|) * |ψ t v| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hα) hψ_nn
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    dsimp [B0]; nlinarith
  have hM_dir : |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)| ≤ B0 t := by
    have hbd := abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth ht (φ t v) (ψ t v)
    have hα := hj.pos.le
    have hφ_nn := abs_nonneg (φ t v)
    have hψ_nn := abs_nonneg (ψ t v)
    have hprod : α_j * (1 + |φ t v|) * |ψ t v| ≤
        α_j * (3 + 2 * |φ t v| + |ψ t v|) * |ψ t v| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hα) hψ_nn
    dsimp [B0]; linarith
  exact (clarkeDirDeriv_eq_iInf_iSup_rat_clamped ht.2.1.continuous (φ t v) (ψ t v) (B0 t)
    hM_quot hM_dir).symm

private lemma integrableOn_clarkeDirDeriv_eval
    {G : WeightedDigraph V} {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ ψ : TimeVertexL2 G T) (v : V) :
    IntegrableOn (fun t ↦ TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)) (Set.Ioo 0 T) := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hdom : IntegrableOn (fun t ↦ α_j * (|ψ t v| + |φ t v| * |ψ t v|)) (Set.Ioo 0 T) :=
    (((memLp_eval_timeVertexL2 ψ v).integrable one_le_two).norm.add
      ((memLp_eval_timeVertexL2 φ v).norm.integrable_mul
        (memLp_eval_timeVertexL2 ψ v).norm)).const_mul α_j
  refine hdom.mono' (aestronglyMeasurable_clarkeDirDeriv_eval hj φ ψ v) ?_
  filter_upwards [ae_hasSublinearClarkeGrowth hj] with t ht
  rw [Real.norm_eq_abs]
  have hbd := abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth ht (φ t v) (ψ t v)
  linarith [show α_j * (1 + |φ t v|) * |ψ t v| = α_j * (|ψ t v| + |φ t v| * |ψ t v|) by ring]

private lemma summable_mu_integral_abs {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (ψ : TimeVertexL2 G T) :
    Summable (fun v : V ↦ G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|) := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hmeas : ∀ v : V, AEStronglyMeasurable (fun t ↦ G.μ v * |ψ t v|)
      (volume.restrict (Set.Ioo 0 T)) := fun v ↦
    (aestronglyMeasurable_eval_timeVertexL2 ψ v).norm.const_mul (G.μ v)
  have hint_tsum : IntegrableOn (fun t ↦ ∑' v : V, G.μ v * |ψ t v|) (Set.Ioo 0 T) := by
    refine (((Lp.memLp ψ).integrable one_le_two).norm.const_mul
      (Real.sqrt (∑' v : V, G.μ v))).mono' (AEStronglyMeasurable.tsum hmeas)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun v ↦
      mul_nonneg (G.μ_pos v).le (abs_nonneg _))]
    exact tsum_weightedL2_abs_le G hμ (ψ t)
  have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun v t ↦ G.μ v * |ψ t v|) hmeas
    (fun v ↦ ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.μ_pos v).le (abs_nonneg _))])
    (ae_of_all _ fun t ↦ summable_weightedL2_abs_of_finiteMeasure G hμ (ψ t))
    hint_tsum (ae_of_all _ fun t ↦
      (summable_weightedL2_abs_of_finiteMeasure G hμ (ψ t)).hasSum)
  refine hhas.summable.congr fun v ↦ ?_
  exact MeasureTheory.integral_const_mul (G.μ v) (fun t ↦ |ψ t v|)

private lemma summable_mu_integral_mul_abs {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (φ ψ : TimeVertexL2 G T) :
    Summable (fun v : V ↦ G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hmeas : ∀ v : V, AEStronglyMeasurable (fun t ↦ G.μ v * |φ t v| * |ψ t v|)
      (volume.restrict (Set.Ioo 0 T)) := fun v ↦
    ((aestronglyMeasurable_eval_timeVertexL2 φ v).norm.const_mul (G.μ v)).mul
      (aestronglyMeasurable_eval_timeVertexL2 ψ v).norm
  have hint_tsum : IntegrableOn (fun t ↦ ∑' v : V, G.μ v * |φ t v| * |ψ t v|) (Set.Ioo 0 T) := by
    refine ((Lp.memLp φ).norm.integrable_mul (Lp.memLp ψ).norm).mono'
      (AEStronglyMeasurable.tsum hmeas) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun v ↦
      mul_nonneg (mul_nonneg (G.μ_pos v).le (abs_nonneg _)) (abs_nonneg _))]
    exact tsum_weightedL2_mul_abs_le G (φ t) (ψ t)
  have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun v t ↦ G.μ v * |φ t v| * |ψ t v|) hmeas
    (fun v ↦ ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (G.μ_pos v).le (abs_nonneg _)) (abs_nonneg _))])
    (ae_of_all _ fun t ↦ summable_weightedL2_mul_abs G (φ t) (ψ t))
    hint_tsum (ae_of_all _ fun t ↦ (summable_weightedL2_mul_abs G (φ t) (ψ t)).hasSum)
  refine hhas.summable.congr fun v ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1; exact funext fun t ↦ by ring

private lemma integral_mu_clarkeDirDeriv_norm_le {G : WeightedDigraph V} {T : ℝ}
    {j : ℝ → ℝ → ℝ} {α_j : ℝ} (hj : HasTimeSublinearClarkeGrowth T j α_j)
    (φ ψ : TimeVertexL2 G T) (v : V) :
    ∫ t in Set.Ioo 0 T, G.μ v * |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)| ≤
      α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
        G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hi1 : IntegrableOn (fun t ↦ G.μ v * |ψ t v|) (Set.Ioo 0 T) :=
    ((memLp_eval_timeVertexL2 ψ v).integrable one_le_two).norm.const_mul (G.μ v)
  have hi2 : IntegrableOn (fun t ↦ G.μ v * |φ t v| * |ψ t v|) (Set.Ioo 0 T) :=
    (((memLp_eval_timeVertexL2 φ v).norm.integrable_mul
      (memLp_eval_timeVertexL2 ψ v).norm).const_mul (G.μ v)).congr
      (ae_of_all _ fun t ↦ by dsimp; ring)
  have heval_dom : α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
      G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) =
      ∫ t in Set.Ioo 0 T, α_j * (G.μ v * |ψ t v| + G.μ v * |φ t v| * |ψ t v|) := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_add (f := fun t ↦ G.μ v * |ψ t v|)
          (g := fun t ↦ G.μ v * |φ t v| * |ψ t v|) hi1 hi2,
      MeasureTheory.integral_const_mul,
      show (∫ t in Set.Ioo 0 T, G.μ v * |φ t v| * |ψ t v|) =
          G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v| by
        rw [← MeasureTheory.integral_const_mul]; congr 1; exact funext fun t ↦ by ring]
  rw [heval_dom]
  refine integral_mono_ae ((integrableOn_clarkeDirDeriv_eval hj φ ψ v).norm.const_mul (G.μ v))
    ((hi1.add hi2).const_mul α_j) ?_
  filter_upwards [ae_hasSublinearClarkeGrowth hj] with t ht
  have hbd := abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth ht (φ t v) (ψ t v)
  calc G.μ v * |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)|
      ≤ G.μ v * (α_j * (1 + |φ t v|) * |ψ t v|) := mul_le_mul_of_nonneg_left hbd (G.μ_pos v).le
    _ = α_j * (G.μ v * |ψ t v| + G.μ v * |φ t v| * |ψ t v|) := by ring

private lemma summable_clarkeDirDeriv_timeSumFunctional
    {G : WeightedDigraph V} (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T)
    {j : ℝ → ℝ → ℝ} {α_j : ℝ} (hj : HasTimeSublinearClarkeGrowth T j α_j)
    (φ ψ : TimeVertexL2 G T) :
    Summable (fun v : V ↦
      G.μ v * ∫ t in (0 : ℝ)..T, TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)) := by
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hdom : Summable (fun v : V ↦
      α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
        G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|)) :=
    ((summable_mu_integral_abs hμ ψ).add (summable_mu_integral_mul_abs hμ φ ψ)).mul_left α_j
      |>.congr fun v ↦ by ring
  refine Summable.of_norm_bounded hdom fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v),
    intervalIntegral.integral_of_le hT, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc G.μ v * |∫ t in Set.Ioo 0 T, TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)|
      ≤ G.μ v * ∫ t in Set.Ioo 0 T, |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)| :=
        mul_le_mul_of_nonneg_left
          (by
            have hn := norm_integral_le_integral_norm
              (μ := volume.restrict (Set.Ioo 0 T))
              (fun t ↦ TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v))
            simpa only [Real.norm_eq_abs] using hn)
          (G.μ_pos v).le
    _ = ∫ t in Set.Ioo 0 T, G.μ v * |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)| :=
        (MeasureTheory.integral_const_mul _ _).symm
    _ ≤ α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
          G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) :=
        integral_mu_clarkeDirDeriv_norm_le hj φ ψ v

/-- Aubin–Clarke directional derivative upper bound for `timeSumFunctional G T j` on
`TimeVertexL2 G T` (Proposition 5.1, ``, lines 626–630). -/
theorem clarkeDirDeriv_timeSumFunctional_le {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ ψ : TimeVertexL2 G T) :
    TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ ≤
      ∑' v : V, G.μ v * ∫ t in (0 : ℝ)..T, TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v) := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  let l := 𝓝 φ ×ˢ 𝓝[>] (0 : ℝ)
  let q_tot : TimeVertexL2 G T × ℝ → ℝ := fun p ↦
    (timeSumFunctional G T j (p.1 + p.2 • ψ) - timeSumFunctional G T j p.1) / p.2
  rw [TauCeti.clarkeDirDeriv_def]
  have hcb : l.IsCoboundedUnder (· ≤ ·) q_tot :=
    TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ
      (locallyLipschitz_timeSumFunctional hμ hT hj).locallyLipschitzOn (mem_univ φ) ψ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq : ∃ᶠ p in l, TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ - ε < q_tot p := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    simp only [not_lt] at hnot
    have hle : Filter.limsup q_tot l ≤ TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ - ε :=
      Filter.limsup_le_of_le hcb hnot
    rw [TauCeti.clarkeDirDeriv_def] at hle
    linarith
  have hstep : ∀ k : ℕ, ∃ p : TimeVertexL2 G T × ℝ,
      ‖p.1 - φ‖ < (1 / 2 : ℝ) ^ k ∧ 0 < p.2 ∧ p.2 < (1 / 2 : ℝ) ^ k ∧
      TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ - ε < q_tot p := by
    intro k
    have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have h1 : {z : TimeVertexL2 G T | ‖z - φ‖ < (1 / 2 : ℝ) ^ k} ∈ 𝓝 φ := by
      rw [Metric.mem_nhds_iff]
      exact ⟨(1 / 2 : ℝ) ^ k, hr, fun z hz ↦ by simpa [dist_eq_norm] using hz⟩
    obtain ⟨p, hp_gt, hp1, hp2⟩ :=
      (hfreq.and_eventually (Filter.prod_mem_prod h1 (Ioo_mem_nhdsGT hr))).exists
    exact ⟨p, hp1, hp2.1, hp2.2, hp_gt⟩
  let u : ℕ → TimeVertexL2 G T := fun k ↦ (Classical.choose (hstep k)).1
  let s : ℕ → ℝ := fun k ↦ (Classical.choose (hstep k)).2
  have hu_norm : ∀ k : ℕ, ‖u k - φ‖ < (1 / 2 : ℝ) ^ k := fun k ↦
    (Classical.choose_spec (hstep k)).1
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ (Classical.choose_spec (hstep k)).2.1
  have hs_lt : ∀ k : ℕ, s k < (1 / 2 : ℝ) ^ k := fun k ↦ (Classical.choose_spec (hstep k)).2.2.1
  have hq_gt : ∀ k : ℕ, TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ - ε <
      (timeSumFunctional G T j (u k + s k • ψ) - timeSumFunctional G T j (u k)) / s k := fun k ↦
    (Classical.choose_spec (hstep k)).2.2.2
  have hsum_err_sq : Summable (fun k : ℕ ↦ ‖u k - φ‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    calc ‖u k - φ‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hu_norm k).le 2
      _ = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  let s_err : ℝ := ∑' k : ℕ, ‖u k - φ‖ ^ 2
  have hs_err_nn : 0 ≤ s_err := tsum_nonneg fun _ ↦ sq_nonneg _
  have h_err_vt : ∀ (k : ℕ) (v : V),
      ∫ t in Set.Ioo 0 T, G.μ v * (u k t v - φ t v) ^ 2 ≤ ‖u k - φ‖ ^ 2 := by
    intro k v
    let w_k : TimeVertexL2 G T := u k - φ
    have hcongr : (∫ t in Set.Ioo 0 T, G.μ v * (u k t v - φ t v) ^ 2) =
        ∫ t in Set.Ioo 0 T, G.μ v * (w_k t v) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u k) φ] with t ht
      have hsub_t : (u k - φ) t = u k t - φ t := ht
      have hsub : w_k t v = u k t v - φ t v := by
        change (u k - φ) t v = _; rw [hsub_t, WeightedLp.sub_apply]
      rw [hsub]
    rw [hcongr]
    refine (integral_mono_ae
      ((memLp_eval_timeVertexL2 w_k v).integrable_sq.const_mul (G.μ v))
      (integrableOn_timeVertexL2_norm_sq w_k)
      (ae_of_all _ fun t ↦ ?_)).trans (integral_timeVertexL2_norm_sq w_k).le
    calc G.μ v * (w_k t v) ^ 2
        ≤ ∑' w : V, G.μ w * (w_k t w) ^ 2 :=
          (weightedL2_summable_sq (w_k t)).le_tsum v
            (fun _ _ ↦ mul_nonneg (G.μ_pos _).le (sq_nonneg _))
      _ = ‖w_k t‖ ^ 2 := (weightedL2_norm_sq_eq (w_k t)).symm
  let D_enn : V → ℝ → ℝ≥0∞ := fun v t ↦ ∑' m : ℕ, ENNReal.ofReal ((u m t v - φ t v) ^ 2)
  let D_sq : V → ℝ → ℝ := fun v t ↦ (D_enn v t).toReal
  have hmeas_m : ∀ (v : V) (m : ℕ), AEStronglyMeasurable (fun t ↦ (u m t v - φ t v) ^ 2)
      (volume.restrict (Set.Ioo 0 T)) := fun v m ↦
    (((aestronglyMeasurable_eval_timeVertexL2 (u m - φ) v).pow 2).congr
      ((Lp.coeFn_sub (u m) φ).mono fun t ht ↦ by
        dsimp only
        have hsub_t : (u m - φ) t = u m t - φ t := ht
        have hsub : (u m - φ) t v = u m t v - φ t v := by
          rw [hsub_t, WeightedLp.sub_apply]
        change ((u m - φ) t v) ^ 2 = _
        rw [hsub]))
  have hD_enn_meas : ∀ v : V, AEMeasurable (D_enn v) (volume.restrict (Set.Ioo 0 T)) := fun v ↦
    AEMeasurable.tsum fun m ↦ (hmeas_m v m).aemeasurable.ennreal_ofReal
  have hD_enn_lint : ∀ v : V,
      ∫⁻ t in Set.Ioo 0 T, D_enn v t ≤ ENNReal.ofReal ((G.μ v)⁻¹ * s_err) := by
    intro v
    dsimp [D_enn]
    rw [MeasureTheory.lintegral_tsum (fun m ↦ (hmeas_m v m).aemeasurable.ennreal_ofReal)]
    have hsum_v : Summable (fun m : ℕ ↦ ∫ t in Set.Ioo 0 T, (u m t v - φ t v) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (fun m ↦ ?_) (hsum_err_sq.mul_left ((G.μ v)⁻¹))
      rw [← div_eq_inv_mul, le_div_iff₀ (G.μ_pos v), mul_comm,
        ← MeasureTheory.integral_const_mul]
      exact h_err_vt m v
    have hterm_eq : ∀ m : ℕ,
        (∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal ((u m t v - φ t v) ^ 2)) =
          ENNReal.ofReal (∫ t in Set.Ioo 0 T, (u m t v - φ t v) ^ 2) := fun m ↦
      (ofReal_integral_eq_lintegral_ofReal
        ((memLp_eval_timeVertexL2 (u m - φ) v).integrable_sq.congr
          ((Lp.coeFn_sub (u m) φ).mono fun t ht ↦ by
            dsimp only
            have hsub_t : (u m - φ) t = u m t - φ t := ht
            have hsub : (u m - φ) t v = u m t v - φ t v := by
              rw [hsub_t, WeightedLp.sub_apply]
            rw [hsub]))
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_v]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_inv_mul, le_div_iff₀ (G.μ_pos v), mul_comm,
      ← tsum_mul_left]
    refine (Summable.tsum_le_tsum (fun m ↦ ?_) (hsum_v.mul_left (G.μ v)) hsum_err_sq).trans le_rfl
    rw [← MeasureTheory.integral_const_mul]
    exact h_err_vt m v
  have hD_sq_int : ∀ v : V, IntegrableOn (D_sq v) (Set.Ioo 0 T) ∧
      G.μ v * ∫ t in Set.Ioo 0 T, D_sq v t ≤ s_err := by
    intro v
    have hint : IntegrableOn (D_sq v) (Set.Ioo 0 T) :=
      ⟨(hD_enn_meas v).ennreal_toReal.aestronglyMeasurable,
        (setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le).trans_lt
          ((hD_enn_lint v).trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint, ?_⟩
    have hlint_eq := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    have hle_ofReal : ENNReal.ofReal (∫ t in Set.Ioo 0 T, D_sq v t) ≤
        ENNReal.ofReal ((G.μ v)⁻¹ * s_err) := by
      rw [hlint_eq]
      exact (setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_toReal_le).trans
        (hD_enn_lint v)
    have hle_real := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (inv_nonneg.mpr (G.μ_pos v).le) hs_err_nn)).mp hle_ofReal
    rw [← div_eq_inv_mul, le_div_iff₀ (G.μ_pos v), mul_comm] at hle_real
    exact hle_real
  have h_ae_D_bound : ∀ v : V, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (∀ k : ℕ, |u k t v - φ t v| ≤ Real.sqrt (D_sq v t)) ∧
        Tendsto (fun k : ℕ ↦ u k t v) atTop (𝓝 (φ t v)) := by
    intro v
    have hae_fin : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), D_enn v t ≠ ⊤ :=
      (ae_lt_top' (hD_enn_meas v) ((hD_enn_lint v).trans_lt ENNReal.ofReal_lt_top).ne).mono
        fun _ h ↦ h.ne
    filter_upwards [hae_fin] with t ht
    have hsq_le : ∀ k : ℕ, (u k t v - φ t v) ^ 2 ≤ D_sq v t := fun k ↦ by
      have h1 : ENNReal.ofReal ((u k t v - φ t v) ^ 2) ≤ D_enn v t :=
        le_tsum (fun m ↦ ENNReal.ofReal ((u m t v - φ t v) ^ 2)) k
      exact (ENNReal.ofReal_le_iff_le_toReal ht).mp h1
    refine ⟨fun k ↦ ?_, ?_⟩
    · calc |u k t v - φ t v| = Real.sqrt ((u k t v - φ t v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (D_sq v t) := Real.sqrt_le_sqrt (hsq_le k)
    · let f_nn : ℕ → ℝ≥0 := fun m ↦ Real.toNNReal ((u m t v - φ t v) ^ 2)
      have hcoe : (∑' m : ℕ, (f_nn m : ℝ≥0∞)) ≠ ⊤ := by
        convert ht using 2
        ext m
        dsimp [f_nn]; rfl
      have hsum_t : Summable (fun m : ℕ ↦ (u m t v - φ t v) ^ 2) :=
        (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)).congr fun m ↦
          Real.coe_toNNReal _ (sq_nonneg _)
      have h0 := hsum_t.tendsto_atTop_zero
      rw [Metric.tendsto_atTop] at h0 ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := h0 (δ ^ 2) (sq_pos_of_pos hδ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk' := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk'
      rw [Real.dist_eq]
      nlinarith [abs_nonneg (u k t v - φ t v), sq_abs (u k t v - φ t v)]
  -- `k`-independent integrable majorant `M_vt v t` via AM-GM on `2 * √(D_sq v t) * |ψ t v|`.
  let M_vt : V → ℝ → ℝ := fun v t ↦
    α_j * (G.μ v * |ψ t v| + 2 * (G.μ v * |φ t v| * |ψ t v|) +
      G.μ v * D_sq v t + 2 * (G.μ v * |ψ t v| ^ 2))
  have hM_nonneg : ∀ v t, 0 ≤ M_vt v t := fun v t ↦ by
    dsimp [M_vt]; have := hj.pos.le; have := (G.μ_pos v).le
    have := abs_nonneg (φ t v); have := abs_nonneg (ψ t v)
    have : 0 ≤ D_sq v t := ENNReal.toReal_nonneg; positivity
  have hM_int_v : ∀ v : V, IntegrableOn (M_vt v) (Set.Ioo 0 T) ∧
      ∫ t in Set.Ioo 0 T, M_vt v t =
        α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
          2 * (G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) +
          G.μ v * (∫ t in Set.Ioo 0 T, D_sq v t) +
          2 * (G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v| ^ 2)) := by
    intro v
    have hi1 : IntegrableOn (fun t ↦ G.μ v * |ψ t v|) (Set.Ioo 0 T) :=
      ((memLp_eval_timeVertexL2 ψ v).integrable one_le_two).norm.const_mul (G.μ v)
    have hi2 : IntegrableOn (fun t ↦ 2 * (G.μ v * |φ t v| * |ψ t v|)) (Set.Ioo 0 T) :=
      ((((memLp_eval_timeVertexL2 φ v).norm.integrable_mul
        (memLp_eval_timeVertexL2 ψ v).norm).const_mul (G.μ v)).const_mul 2).congr
        (ae_of_all _ fun t ↦ by dsimp; ring)
    have hi3 : IntegrableOn (fun t ↦ G.μ v * D_sq v t) (Set.Ioo 0 T) :=
      (hD_sq_int v).1.const_mul (G.μ v)
    have hi4 : IntegrableOn (fun t ↦ 2 * (G.μ v * |ψ t v| ^ 2)) (Set.Ioo 0 T) :=
      (((memLp_eval_timeVertexL2 ψ v).norm.integrable_sq.const_mul (G.μ v)).const_mul 2).congr
        (ae_of_all _ fun t ↦ by simp only [Real.norm_eq_abs])
    refine ⟨(((hi1.add hi2).add hi3).add hi4).const_mul α_j, ?_⟩
    dsimp [M_vt]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    calc (∫ t in Set.Ioo 0 T,
          (G.μ v * |ψ t v| + 2 * (G.μ v * |φ t v| * |ψ t v|) +
            G.μ v * D_sq v t + 2 * (G.μ v * |ψ t v| ^ 2)))
        = (∫ t in Set.Ioo 0 T,
            (G.μ v * |ψ t v| + 2 * (G.μ v * |φ t v| * |ψ t v|) + G.μ v * D_sq v t)) +
          ∫ t in Set.Ioo 0 T, 2 * (G.μ v * |ψ t v| ^ 2) :=
          MeasureTheory.integral_add ((hi1.add hi2).add hi3) hi4
      _ = (∫ t in Set.Ioo 0 T, G.μ v * |ψ t v|) +
          (∫ t in Set.Ioo 0 T, 2 * (G.μ v * |φ t v| * |ψ t v|)) +
          (∫ t in Set.Ioo 0 T, G.μ v * D_sq v t) +
          ∫ t in Set.Ioo 0 T, 2 * (G.μ v * |ψ t v| ^ 2) := by
          rw [MeasureTheory.integral_add
              (f := fun t ↦ G.μ v * |ψ t v| + 2 * (G.μ v * |φ t v| * |ψ t v|))
              (g := fun t ↦ G.μ v * D_sq v t) (hi1.add hi2) hi3,
            MeasureTheory.integral_add
              (f := fun t ↦ G.μ v * |ψ t v|)
              (g := fun t ↦ 2 * (G.μ v * |φ t v| * |ψ t v|)) hi1 hi2]
      _ = G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
          2 * (G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) +
          G.μ v * (∫ t in Set.Ioo 0 T, D_sq v t) +
          2 * (G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v| ^ 2) := by
          rw [MeasureTheory.integral_const_mul (G.μ v) (fun t ↦ |ψ t v|),
            MeasureTheory.integral_const_mul (G.μ v) (D_sq v),
            show (∫ t in Set.Ioo 0 T, 2 * (G.μ v * |φ t v| * |ψ t v|)) =
                2 * (G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) by
              rw [← MeasureTheory.integral_const_mul (G.μ v),
                ← MeasureTheory.integral_const_mul (2 : ℝ)]
              exact integral_congr_ae (ae_of_all _ fun t ↦ by ring),
            show (∫ t in Set.Ioo 0 T, 2 * (G.μ v * |ψ t v| ^ 2)) =
                2 * (G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v| ^ 2) by
              rw [← MeasureTheory.integral_const_mul (G.μ v),
                ← MeasureTheory.integral_const_mul (2 : ℝ)]]
  have hs_D_summable : Summable (fun v : V ↦ G.μ v * ∫ t in Set.Ioo 0 T, D_sq v t) := by
    let a_mv : ℕ × V → ℝ := fun p ↦ ∫ t in Set.Ioo 0 T, G.μ p.2 * (u p.1 t p.2 - φ t p.2) ^ 2
    have ha_nn : ∀ p : ℕ × V, 0 ≤ a_mv p := fun _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (G.μ_pos _).le (sq_nonneg _)
    have ha_row : ∀ m : ℕ, HasSum (fun v : V ↦ a_mv (m, v)) (‖u m - φ‖ ^ 2) := by
      intro m
      let w_m : TimeVertexL2 G T := u m - φ
      have hsub_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), (u m - φ) t = u m t - φ t :=
        Lp.coeFn_sub (u m) φ
      have hmeas_v : ∀ v : V, AEStronglyMeasurable
          (fun t ↦ G.μ v * (u m t v - φ t v) ^ 2) (volume.restrict (Set.Ioo 0 T)) := fun v ↦
        ((memLp_eval_timeVertexL2 w_m v).integrable_sq.congr
          (hsub_ae.mono fun t ht ↦ by
            dsimp only
            have hsub_t : (u m - φ) t = u m t - φ t := ht
            have hsub : w_m t v = u m t v - φ t v := by
              change (u m - φ) t v = _; rw [hsub_t, WeightedLp.sub_apply]
            rw [hsub])).const_mul (G.μ v) |>.aestronglyMeasurable
      have hs_t : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          Summable (fun v : V ↦ G.μ v * (u m t v - φ t v) ^ 2) := by
        filter_upwards [hsub_ae] with t ht
        refine (weightedL2_summable_sq (w_m t)).congr fun v ↦ ?_
        have hsub : w_m t v = u m t v - φ t v := by
          change (u m - φ) t v = _; rw [ht, WeightedLp.sub_apply]
        rw [hsub]
      have hint_tsum : IntegrableOn
          (fun t ↦ ∑' v : V, G.μ v * (u m t v - φ t v) ^ 2) (Set.Ioo 0 T) := by
        refine (integrableOn_timeVertexL2_norm_sq w_m).congr ?_
        filter_upwards [hsub_ae] with t ht
        rw [weightedL2_norm_sq_eq (w_m t)]
        congr 1; exact funext fun v ↦ by
          have hsub : w_m t v = u m t v - φ t v := by
            change (u m - φ) t v = _; rw [ht, WeightedLp.sub_apply]
          rw [hsub]
      have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
        (fun v t ↦ G.μ v * (u m t v - φ t v) ^ 2) hmeas_v
        (fun v ↦ ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.μ_pos v).le (sq_nonneg _))])
        hs_t hint_tsum (hs_t.mono fun _ h ↦ h.hasSum)
      have heq_int : (∫ t in Set.Ioo 0 T, ∑' v : V, G.μ v * (u m t v - φ t v) ^ 2) =
          ‖u m - φ‖ ^ 2 := by
        change (∫ t in Set.Ioo 0 T, ∑' v : V, G.μ v * (u m t v - φ t v) ^ 2) = ‖w_m‖ ^ 2
        rw [← integral_timeVertexL2_norm_sq w_m]
        refine integral_congr_ae ?_
        filter_upwards [hsub_ae] with t ht
        rw [weightedL2_norm_sq_eq (w_m t)]
        congr 1; exact funext fun v ↦ by
          have hsub : w_m t v = u m t v - φ t v := by
            change (u m - φ) t v = _; rw [ht, WeightedLp.sub_apply]
          rw [hsub]
      rwa [heq_int] at hhas
    have ha_summable : Summable a_mv :=
      (summable_prod_of_nonneg ha_nn).mpr ⟨fun m ↦ (ha_row m).summable,
        by simpa [fun m ↦ (ha_row m).tsum_eq] using hsum_err_sq⟩
    have ha_col : ∀ v : V, Summable (fun m : ℕ ↦ a_mv (m, v)) := fun v ↦
      ha_summable.comp_injective fun _ _ h ↦ Prod.mk.inj h |>.1
    refine Summable.of_nonneg_of_le
      (fun v ↦ mul_nonneg (G.μ_pos v).le (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg))
      (fun v ↦ ?_)
      ((summable_prod_of_nonneg (fun p : V × ℕ ↦ ha_nn p.swap)).mp ha_summable.prod_symm).2
    have hlint_eq := ofReal_integral_eq_lintegral_ofReal (hD_sq_int v).1
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    have hle_ofReal : ENNReal.ofReal (∫ t in Set.Ioo 0 T, D_sq v t) ≤
        ENNReal.ofReal ((G.μ v)⁻¹ * ∑' m : ℕ, a_mv (m, v)) := by
      rw [hlint_eq]
      refine (setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_toReal_le).trans ?_
      dsimp [D_enn]
      rw [MeasureTheory.lintegral_tsum (fun m ↦ (hmeas_m v m).aemeasurable.ennreal_ofReal)]
      have hterm : ∀ m : ℕ,
          (∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal ((u m t v - φ t v) ^ 2)) =
            ENNReal.ofReal ((G.μ v)⁻¹ * a_mv (m, v)) := by
        intro m
        dsimp [a_mv]
        rw [← MeasureTheory.integral_const_mul,
          (ofReal_integral_eq_lintegral_ofReal
            ((memLp_eval_timeVertexL2 (u m - φ) v).integrable_sq.congr
              ((Lp.coeFn_sub (u m) φ).mono fun t ht ↦ by
                dsimp only
                have hsub_t : (u m - φ) t = u m t - φ t := ht
                have hsub : (u m - φ) t v = u m t v - φ t v := by
                  rw [hsub_t, WeightedLp.sub_apply]
                rw [hsub]))
            (ae_of_all _ fun _ ↦ sq_nonneg _)).symm]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (G.μ_pos v).ne', one_mul]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (inv_nonneg.mpr (G.μ_pos v).le) (ha_nn (m, v)))
        ((ha_col v).mul_left ((G.μ v)⁻¹)), tsum_mul_left]
    have hle_r := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (inv_nonneg.mpr (G.μ_pos v).le)
        (tsum_nonneg fun m ↦ ha_nn (m, v)))).mp hle_ofReal
    rw [← div_eq_inv_mul, le_div_iff₀ (G.μ_pos v), mul_comm] at hle_r
    exact hle_r
  have hM_summable : Summable (fun v : V ↦ ∫ t in Set.Ioo 0 T, M_vt v t) := by
    have hs4 : Summable (fun v : V ↦ G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v| ^ 2) := by
      have hmeas : ∀ v : V, AEStronglyMeasurable (fun t ↦ G.μ v * (ψ t v) ^ 2)
          (volume.restrict (Set.Ioo 0 T)) := fun v ↦
        ((memLp_eval_timeVertexL2 ψ v).integrable_sq.const_mul (G.μ v)).aestronglyMeasurable
      have hint_tsum : IntegrableOn (fun t ↦ ∑' v : V, G.μ v * (ψ t v) ^ 2) (Set.Ioo 0 T) :=
        (integrableOn_timeVertexL2_norm_sq ψ).congr_fun
          (fun t _ ↦ weightedL2_norm_sq_eq (ψ t)) measurableSet_Ioo
      have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
        (fun v t ↦ G.μ v * (ψ t v) ^ 2) hmeas
        (fun v ↦ ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.μ_pos v).le (sq_nonneg _))])
        (ae_of_all _ fun t ↦ weightedL2_summable_sq (ψ t))
        hint_tsum (ae_of_all _ fun t ↦ (weightedL2_summable_sq (ψ t)).hasSum)
      refine hhas.summable.congr fun v ↦ ?_
      rw [← MeasureTheory.integral_const_mul]; congr 1; exact funext fun t ↦ by rw [sq_abs]
    refine ((((summable_mu_integral_abs hμ ψ).add
        ((summable_mu_integral_mul_abs hμ φ ψ).mul_left 2)).add hs_D_summable).add
      (hs4.mul_left 2)).mul_left α_j |>.congr fun v ↦ ?_
    rw [(hM_int_v v).2]
  let f_k : ℕ → V → ℝ → ℝ := fun k v t ↦
    G.μ v * ((j t (u k t v + s k * ψ t v) - j t (u k t v)) / s k)
  have hf_k_bound : ∀ k v, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), |f_k k v t| ≤ M_vt v t := by
    intro k v
    filter_upwards [ae_hasSublinearClarkeGrowth hj, h_ae_D_bound v] with t ht hDt
    have hs0 : 0 < s k := hs_pos k
    have hs1 : s k ≤ 1 := (hs_lt k).le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hsub := abs_sub_le_of_hasSublinearClarkeGrowth ht (u k t v + s k * ψ t v) (u k t v)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hs0] at hsub
    have hu_abs : |u k t v| ≤ |φ t v| + Real.sqrt (D_sq v t) := by
      have h1 := abs_sub_abs_le_abs_sub (u k t v) (φ t v)
      linarith [hDt.1 k]
    have hstep : |u k t v + s k * ψ t v| ≤ |u k t v| + |ψ t v| := by
      have ha := abs_add_le (u k t v) (s k * ψ t v)
      rw [abs_mul, abs_of_pos hs0] at ha
      have : s k * |ψ t v| ≤ 1 * |ψ t v| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
      linarith
    have hα := hj.pos.le; have hψ_nn := abs_nonneg (ψ t v); have hμv := (G.μ_pos v).le
    have hsum_le : 1 + |u k t v + s k * ψ t v| + |u k t v| ≤
        1 + 2 * |φ t v| + 2 * Real.sqrt (D_sq v t) + |ψ t v| := by linarith
    have hprod : α_j * (1 + |u k t v + s k * ψ t v| + |u k t v|) * |ψ t v| ≤
        α_j * (1 + 2 * |φ t v| + 2 * Real.sqrt (D_sq v t) + |ψ t v|) * |ψ t v| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hα) hψ_nn
    have hamgm : 2 * (G.μ v * Real.sqrt (D_sq v t) * |ψ t v|) ≤
        G.μ v * D_sq v t + G.μ v * |ψ t v| ^ 2 := by
      have hsq_d : Real.sqrt (D_sq v t) ^ 2 = D_sq v t := Real.sq_sqrt ENNReal.toReal_nonneg
      have h2 := two_mul_le_add_sq (Real.sqrt (D_sq v t)) |ψ t v|
      rw [hsq_d] at h2; nlinarith
    dsimp [f_k, M_vt]
    rw [abs_mul, abs_of_pos (G.μ_pos v), abs_div, abs_of_pos hs0, ← mul_div_assoc, div_le_iff₀ hs0]
    have hmul_prod : G.μ v * (α_j * (1 + 2 * |φ t v| + 2 * Real.sqrt (D_sq v t) + |ψ t v|) *
        |ψ t v|) ≤ α_j * (G.μ v * |ψ t v| + 2 * (G.μ v * |φ t v| * |ψ t v|) +
        G.μ v * D_sq v t + 2 * (G.μ v * |ψ t v| ^ 2)) := by nlinarith
    have hstep1 : G.μ v * |j t (u k t v + s k * ψ t v) - j t (u k t v)| ≤
        G.μ v * (α_j * (1 + |u k t v + s k * ψ t v| + |u k t v|) * |ψ t v|) * s k := by
      have := mul_le_mul_of_nonneg_left hsub hμv; linarith
    have hstep2 : G.μ v * (α_j * (1 + |u k t v + s k * ψ t v| + |u k t v|) * |ψ t v|) ≤
        G.μ v * (α_j * (1 + 2 * |φ t v| + 2 * Real.sqrt (D_sq v t) + |ψ t v|) * |ψ t v|) :=
      mul_le_mul_of_nonneg_left hprod hμv
    have hstep3 := mul_le_mul_of_nonneg_right (hstep2.trans hmul_prod) hs0.le
    linarith [hstep1, hstep3]
  have hf_k_meas : ∀ k v, AEStronglyMeasurable (f_k k v) (volume.restrict (Set.Ioo 0 T)) := by
    intro k v
    have hu_m := aestronglyMeasurable_eval_timeVertexL2 (u k) v
    have hψ_m := aestronglyMeasurable_eval_timeVertexL2 ψ v
    have h1 := aestronglyMeasurable_caratheodory hj.measurable
      (hj.ae.mono fun _ ht ↦ ht.1.continuous) (hu_m.add (hψ_m.const_mul (s k)))
    have h2 := aestronglyMeasurable_caratheodory hj.measurable
      (hj.ae.mono fun _ ht ↦ ht.1.continuous) hu_m
    exact (((h1.sub h2).mul_const (s k)⁻¹).congr
      (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)).const_mul (G.μ v)
  let g_k : ℕ → V → ℝ → ℝ := fun k v t ↦ ⨆ m : ℕ, f_k (k + m) v t
  have hg_k_meas : ∀ k v, AEStronglyMeasurable (g_k k v) (volume.restrict (Set.Ioo 0 T)) :=
    fun k v ↦ aestronglyMeasurable_iSup fun m ↦ hf_k_meas (k + m) v
  have hg_k_bound : ∀ k v, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), |g_k k v t| ≤ M_vt v t := by
    intro k v
    filter_upwards [ae_all_iff.mpr fun m ↦ hf_k_bound (k + m) v] with t ht
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ f_k (k + m) v t) :=
      ⟨M_vt v t, by rintro _ ⟨m, rfl⟩; exact (abs_le.mp (ht m)).2⟩
    rw [abs_le]
    exact ⟨(abs_le.mp (ht 0)).1.trans (le_ciSup hbdd 0), ciSup_le fun m ↦ (abs_le.mp (ht m)).2⟩
  have hg_k_tendsto : ∀ v, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      Tendsto (fun k : ℕ ↦ g_k k v t) atTop
        (𝓝 (Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop)) := by
    intro v
    filter_upwards [ae_all_iff.mpr fun m ↦ hf_k_bound m v] with t ht
    have hbdd : ∀ k : ℕ, BddAbove (Set.range fun m : ℕ ↦ f_k (k + m) v t) := fun k ↦
      ⟨M_vt v t, by rintro _ ⟨m, rfl⟩; exact (abs_le.mp (ht (k + m))).2⟩
    have hlow : BddBelow (Set.range fun k : ℕ ↦ g_k k v t) := by
      refine ⟨-M_vt v t, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (abs_le.mp (ht (k + 0))).1.trans (le_ciSup (hbdd k) 0)
    have hlim_eq : Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop = ⨅ k : ℕ, g_k k v t := by
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun k ↦ Filter.limsup_le_of_le
          (Filter.isCoboundedUnder_le_of_eventually_le atTop
            (Eventually.of_forall fun m ↦ (abs_le.mp (ht m)).1)) ?_
        refine Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact le_ciSup (hbdd k) d
      · rw [Filter.limsup_eq]
        refine le_csInf ⟨M_vt v t, Eventually.of_forall fun m ↦ (abs_le.mp (ht m)).2⟩ ?_
        intro a ha
        obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ha
        exact (ciInf_le hlow k).trans (ciSup_le fun m ↦ hk (k + m) (Nat.le_add_right k m))
    rw [hlim_eq]
    refine tendsto_atTop_ciInf (fun k₁ k₂ hk ↦ ciSup_le fun m ↦ ?_) hlow
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_assoc]
    exact le_ciSup (hbdd k₁) (d + m)
  have hlimsup_le : ∀ v, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop ≤
        G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v) := by
    intro v
    filter_upwards [ae_hasSublinearClarkeGrowth hj, h_ae_D_bound v,
      ae_all_iff.mpr fun m ↦ hf_k_bound m v] with t ht hDt hf_t
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hμ_pos := G.μ_pos v
    let lt_f := 𝓝 (φ t v) ×ˢ 𝓝[>] (0 : ℝ)
    let q_loc : ℝ × ℝ → ℝ := fun q ↦ (j t (q.1 + q.2 * ψ t v) - j t q.1) / q.2
    have hbdd_loc : lt_f.IsBoundedUnder (· ≤ ·) q_loc := by
      refine ⟨α_j * (3 + 2 * |φ t v| + |ψ t v|) * |ψ t v|, Filter.eventually_map.mpr ?_⟩
      have h1 : {x : ℝ | |x - φ t v| < 1} ∈ 𝓝 (φ t v) := by
        rw [Metric.mem_nhds_iff]
        exact ⟨1, zero_lt_one, fun x hx ↦ by simpa [Real.dist_eq] using hx⟩
      filter_upwards [Filter.prod_mem_prod h1 (Ioo_mem_nhdsGT zero_lt_one)]
        with q ⟨hq1, hq2_pos, hq2_lt⟩
      have hsub := abs_sub_le_of_hasSublinearClarkeGrowth ht (q.1 + q.2 * ψ t v) q.1
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hq2_pos] at hsub
      have hq1_abs : |q.1| ≤ |φ t v| + 1 := by
        change |q.1 - φ t v| < 1 at hq1
        have := abs_sub_abs_le_abs_sub q.1 (φ t v); linarith
      have hq2_abs : |q.1 + q.2 * ψ t v| ≤ |φ t v| + 1 + |ψ t v| := by
        have ha := abs_add_le q.1 (q.2 * ψ t v)
        rw [abs_mul, abs_of_pos hq2_pos] at ha
        have : q.2 * |ψ t v| ≤ 1 * |ψ t v| := mul_le_mul_of_nonneg_right hq2_lt.le (abs_nonneg _)
        linarith
      have hα := hj.pos.le; have hψ_nn := abs_nonneg (ψ t v)
      have hsum : 1 + |q.1 + q.2 * ψ t v| + |q.1| ≤ 3 + 2 * |φ t v| + |ψ t v| := by linarith
      have hprod : α_j * (1 + |q.1 + q.2 * ψ t v| + |q.1|) * |ψ t v| ≤
          α_j * (3 + 2 * |φ t v| + |ψ t v|) * |ψ t v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hα) hψ_nn
      dsimp [q_loc]
      rw [div_le_iff₀ hq2_pos]
      have hsub' : j t (q.1 + q.2 * ψ t v) - j t q.1 ≤
          α_j * (1 + |q.1 + q.2 * ψ t v| + |q.1|) * |ψ t v| * q.2 := by
        calc j t (q.1 + q.2 * ψ t v) - j t q.1
            ≤ |j t (q.1 + q.2 * ψ t v) - j t q.1| := le_abs_self _
          _ ≤ α_j * (1 + |q.1 + q.2 * ψ t v| + |q.1|) * (q.2 * |ψ t v|) := hsub
          _ = α_j * (1 + |q.1 + q.2 * ψ t v| + |q.1|) * |ψ t v| * q.2 := by ring
      exact hsub'.trans (mul_le_mul_of_nonneg_right hprod hq2_pos.le)
    have hev : ∀ᶠ q in lt_f,
        q_loc q < TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v) + δ / G.μ v := by
      refine Filter.eventually_lt_of_limsup_lt ?_ hbdd_loc
      rw [TauCeti.clarkeDirDeriv_def]
      simpa only [q_loc, smul_eq_mul] using lt_add_of_pos_right _ (div_pos hδ hμ_pos)
    have ht_prod : Tendsto (fun k : ℕ ↦ (u k t v, s k)) atTop lt_f := by
      refine hDt.2.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs_pos⟩)
      have hpow : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun k ↦ (hs_pos k).le) (fun k ↦ (hs_lt k).le)
    refine Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun k ↦ (abs_le.mp (hf_t k)).1)) ?_
    filter_upwards [ht_prod.eventually hev] with k hlt
    dsimp [f_k, q_loc] at hlt ⊢
    have hmul_le : G.μ v * ((j t (u k t v + s k * ψ t v) - j t (u k t v)) / s k) ≤
        G.μ v * (TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v) + δ / G.μ v) :=
      mul_le_mul_of_nonneg_left hlt.le hμ_pos.le
    rw [mul_add, mul_div_cancel₀ _ hμ_pos.ne'] at hmul_le
    exact hmul_le
  have hlim_int : ∀ v : V, Tendsto (fun k : ℕ ↦ ∫ t in Set.Ioo 0 T, g_k k v t) atTop
      (𝓝 (∫ t in Set.Ioo 0 T, Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop)) := fun v ↦
    MeasureTheory.tendsto_integral_of_dominated_convergence (M_vt v)
      (fun k ↦ hg_k_meas k v) (hM_int_v v).1 (fun k ↦ hg_k_bound k v) (hg_k_tendsto v)
  have hlim_tsum : Tendsto
      (fun k : ℕ ↦ ∑' v : V, ∫ t in Set.Ioo 0 T, g_k k v t) atTop
      (𝓝 (∑' v : V, ∫ t in Set.Ioo 0 T, Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop)) := by
    refine tendsto_tsum_of_dominated_convergence hM_summable hlim_int
      (Eventually.of_forall fun k v ↦ ?_)
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae ((hM_int_v v).1.mono' (hg_k_meas k v) (hg_k_bound k v)).norm
        (hM_int_v v).1 ((hg_k_bound k v).mono fun _ h ↦ by
          dsimp only; rwa [Real.norm_eq_abs]))
  have hlim_ae_bound : ∀ v : V, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      |Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop| ≤ M_vt v t := by
    intro v
    filter_upwards [ae_all_iff.mpr fun k ↦ hg_k_bound k v, hg_k_tendsto v] with t htk hlim_t
    rw [abs_le]
    exact ⟨ge_of_tendsto' hlim_t fun k ↦ (abs_le.mp (htk k)).1,
      le_of_tendsto' hlim_t fun k ↦ (abs_le.mp (htk k)).2⟩
  have hlim_v_int : ∀ v : V, IntegrableOn
      (fun t ↦ Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop) (Set.Ioo 0 T) := fun v ↦
    (hM_int_v v).1.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ hg_k_meas k v) (hg_k_tendsto v))
      ((hlim_ae_bound v).mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hle_rhs : (∑' v : V, ∫ t in Set.Ioo 0 T, Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop) ≤
      ∑' v : V, G.μ v * ∫ t in (0 : ℝ)..T, TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v) := by
    have hsum_lim : Summable
        (fun v : V ↦ ∫ t in Set.Ioo 0 T, Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop) := by
      refine Summable.of_norm_bounded hM_summable fun v ↦ ?_
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hlim_v_int v).norm (hM_int_v v).1
          ((hlim_ae_bound v).mono fun _ h ↦ by dsimp only; rwa [Real.norm_eq_abs]))
    refine Summable.tsum_le_tsum (fun v ↦ ?_) hsum_lim
      (summable_clarkeDirDeriv_timeSumFunctional hμ hT hj φ ψ)
    rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    exact integral_mono_ae (hlim_v_int v)
      ((integrableOn_clarkeDirDeriv_eval hj φ ψ v).const_mul (G.μ v)) (hlimsup_le v)
  have hle_lim : TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ - ε ≤
      ∑' v : V, ∫ t in Set.Ioo 0 T, Filter.limsup (fun k : ℕ ↦ f_k k v t) atTop := by
    refine ge_of_tendsto' hlim_tsum fun k ↦ ?_
    refine (hq_gt k).le.trans ?_
    have hs1 := summable_timeSumFunctional hμ hT hj (u k + s k • ψ)
    have hs0 := summable_timeSumFunctional hμ hT hj (u k)
    have hq_eq : (timeSumFunctional G T j (u k + s k • ψ) - timeSumFunctional G T j (u k)) / s k =
        ∑' v : V, ∫ t in Set.Ioo 0 T, f_k k v t := by
      rw [timeSumFunctional_def, timeSumFunctional_def, ← hs1.tsum_sub hs0, ← tsum_div_const]
      congr 1; exact funext fun v ↦ by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        simp_rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
        rw [← mul_sub, mul_div_assoc,
          ← MeasureTheory.integral_sub (integrableOn_j_eval hj (u k + s k • ψ) v)
            (integrableOn_j_eval hj (u k) v), ← MeasureTheory.integral_div,
          ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (u k) (s k • ψ), Lp.coeFn_smul (s k) ψ] with t hadd hsmul
        dsimp [f_k]
        have heval : (u k + s k • ψ) t v = u k t v + s k * ψ t v := by
          rw [hadd, Pi.add_apply, WeightedLp.add_apply, hsmul, Pi.smul_apply, WeightedLp.smul_apply]
        exact congrArg (fun x ↦ G.μ v * ((j t x - j t (u k t v)) / s k)) heval
    rw [hq_eq]
    refine Summable.tsum_le_tsum (fun v ↦ ?_) ?_ ?_
    · refine integral_mono_ae
        ((hM_int_v v).1.mono' (hf_k_meas k v) (hf_k_bound k v))
        ((hM_int_v v).1.mono' (hg_k_meas k v) (hg_k_bound k v)) ?_
      filter_upwards [ae_all_iff.mpr fun m ↦ hf_k_bound (k + m) v] with t ht
      exact le_ciSup ⟨M_vt v t, by rintro _ ⟨m, rfl⟩; exact (abs_le.mp (ht m)).2⟩ 0
    · refine Summable.of_norm_bounded hM_summable fun v ↦ ?_
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae ((hM_int_v v).1.mono' (hf_k_meas k v) (hf_k_bound k v)).norm
          (hM_int_v v).1 ((hf_k_bound k v).mono fun _ h ↦ by
            dsimp only; rwa [Real.norm_eq_abs]))
    · refine Summable.of_norm_bounded hM_summable fun v ↦ ?_
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae ((hM_int_v v).1.mono' (hg_k_meas k v) (hg_k_bound k v)).norm
          (hM_int_v v).1 ((hg_k_bound k v).mono fun _ h ↦ by
            dsimp only; rwa [Real.norm_eq_abs]))
  rw [TauCeti.clarkeDirDeriv_def] at hle_lim
  linarith

/-- Sharp Aubin–Clarke growth bound (Proposition 5.1 (2), ``, lines 629 and 748):
`J^0(φ; ψ) ≤ α_j * (Real.sqrt ((∑' v, G.μ v) * T) + ‖φ‖) * ‖ψ‖` for `φ, ψ ∈ TimeVertexL2 G T`. -/
theorem clarkeDirDeriv_timeSumFunctional_le_sqrt {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ ψ : TimeVertexL2 G T) :
    TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ ≤
      α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) * ‖ψ‖ := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have h1 := clarkeDirDeriv_timeSumFunctional_le hμ hT hj φ ψ
  have hs_rhs := summable_clarkeDirDeriv_timeSumFunctional hμ hT hj φ ψ
  have hs_dom : Summable (fun v : V ↦
      α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
        G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|)) :=
    ((summable_mu_integral_abs hμ ψ).add (summable_mu_integral_mul_abs hμ φ ψ)).mul_left α_j
      |>.congr fun v ↦ by ring
  have h_sum1 : (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|) ≤
      Real.sqrt (∑' v : V, G.μ v) * ∫ t in Set.Ioo 0 T, ‖ψ t‖ := by
    have hmeas : ∀ v : V, AEStronglyMeasurable (fun t ↦ G.μ v * |ψ t v|)
        (volume.restrict (Set.Ioo 0 T)) := fun v ↦
      (aestronglyMeasurable_eval_timeVertexL2 ψ v).norm.const_mul (G.μ v)
    have hint_tsum : IntegrableOn (fun t ↦ ∑' v : V, G.μ v * |ψ t v|) (Set.Ioo 0 T) := by
      refine (((Lp.memLp ψ).integrable one_le_two).norm.const_mul
        (Real.sqrt (∑' v : V, G.μ v))).mono' (AEStronglyMeasurable.tsum hmeas)
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun v ↦
        mul_nonneg (G.μ_pos v).le (abs_nonneg _))]
      exact tsum_weightedL2_abs_le G hμ (ψ t)
    have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun v t ↦ G.μ v * |ψ t v|) hmeas
      (fun v ↦ ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.μ_pos v).le (abs_nonneg _))])
      (ae_of_all _ fun t ↦ summable_weightedL2_abs_of_finiteMeasure G hμ (ψ t))
      hint_tsum (ae_of_all _ fun t ↦
        (summable_weightedL2_abs_of_finiteMeasure G hμ (ψ t)).hasSum)
    have heq_s : (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|) =
        ∫ t in Set.Ioo 0 T, ∑' v : V, G.μ v * |ψ t v| := by
      rw [← hhas.tsum_eq]
      congr 1; exact funext fun v ↦
        (MeasureTheory.integral_const_mul (G.μ v) (fun t ↦ |ψ t v|)).symm
    rw [heq_s, ← MeasureTheory.integral_const_mul]
    exact integral_mono_ae hint_tsum
      (((Lp.memLp ψ).integrable one_le_two).norm.const_mul (Real.sqrt (∑' v : V, G.μ v)))
      (ae_of_all _ fun t ↦ tsum_weightedL2_abs_le G hμ (ψ t))
  have h_sum2 : (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) ≤
      ∫ t in Set.Ioo 0 T, ‖φ t‖ * ‖ψ t‖ := by
    have hmeas : ∀ v : V, AEStronglyMeasurable (fun t ↦ G.μ v * |φ t v| * |ψ t v|)
        (volume.restrict (Set.Ioo 0 T)) := fun v ↦
      ((aestronglyMeasurable_eval_timeVertexL2 φ v).norm.const_mul (G.μ v)).mul
        (aestronglyMeasurable_eval_timeVertexL2 ψ v).norm
    have hint_tsum : IntegrableOn (fun t ↦ ∑' v : V, G.μ v * |φ t v| * |ψ t v|) (Set.Ioo 0 T) := by
      refine ((Lp.memLp φ).norm.integrable_mul (Lp.memLp ψ).norm).mono'
        (AEStronglyMeasurable.tsum hmeas) (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun v ↦
        mul_nonneg (mul_nonneg (G.μ_pos v).le (abs_nonneg _)) (abs_nonneg _))]
      exact tsum_weightedL2_mul_abs_le G (φ t) (ψ t)
    have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun v t ↦ G.μ v * |φ t v| * |ψ t v|) hmeas
      (fun v ↦ ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (G.μ_pos v).le (abs_nonneg _)) (abs_nonneg _))])
      (ae_of_all _ fun t ↦ summable_weightedL2_mul_abs G (φ t) (ψ t))
      hint_tsum (ae_of_all _ fun t ↦ (summable_weightedL2_mul_abs G (φ t) (ψ t)).hasSum)
    have heq_s : (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) =
        ∫ t in Set.Ioo 0 T, ∑' v : V, G.μ v * |φ t v| * |ψ t v| := by
      rw [← hhas.tsum_eq]
      congr 1; exact funext fun v ↦ by
        rw [← MeasureTheory.integral_const_mul]; congr 1; exact funext fun t ↦ by ring
    rw [heq_s]
    exact integral_mono_ae hint_tsum ((Lp.memLp φ).norm.integrable_mul (Lp.memLp ψ).norm)
      (ae_of_all _ fun t ↦ tsum_weightedL2_mul_abs_le G (φ t) (ψ t))
  have h2 : (∑' v : V, G.μ v * ∫ t in (0 : ℝ)..T, TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)) ≤
      α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) * ‖ψ‖ := by
    refine (Summable.tsum_le_tsum (fun v ↦ ?_) hs_rhs hs_dom).trans ?_
    · rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      calc ∫ t in Set.Ioo 0 T, G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)
          ≤ ∫ t in Set.Ioo 0 T, G.μ v * |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)| :=
            integral_mono_ae ((integrableOn_clarkeDirDeriv_eval hj φ ψ v).const_mul (G.μ v))
              ((integrableOn_clarkeDirDeriv_eval hj φ ψ v).norm.const_mul (G.μ v))
              (ae_of_all _ fun t ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (G.μ_pos v).le)
        _ ≤ α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
              G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) :=
            integral_mu_clarkeDirDeriv_norm_le hj φ ψ v
    · rw [tsum_mul_left, Summable.tsum_add
          (f := fun v ↦ G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|)
          (g := fun v ↦ G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|)
          (summable_mu_integral_abs hμ ψ) (summable_mu_integral_mul_abs hμ φ ψ)]
      have hb0 := integral_timeVertexL2_norm_le hT ψ
      have hb2 := integral_timeVertexL2_norm_mul_le φ ψ
      have hsqrt_prod : Real.sqrt (∑' v : V, G.μ v) * Real.sqrt T =
          Real.sqrt ((∑' v : V, G.μ v) * T) :=
        (Real.sqrt_mul (tsum_nonneg fun v ↦ (G.μ_pos v).le) T).symm
      have h0 : (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|) ≤
          Real.sqrt ((∑' v : V, G.μ v) * T) * ‖ψ‖ := by
        calc (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|)
            ≤ Real.sqrt (∑' v : V, G.μ v) * ∫ t in Set.Ioo 0 T, ‖ψ t‖ := h_sum1
          _ ≤ Real.sqrt (∑' v : V, G.μ v) * (Real.sqrt T * ‖ψ‖) :=
              mul_le_mul_of_nonneg_left hb0 (Real.sqrt_nonneg _)
          _ = Real.sqrt ((∑' v : V, G.μ v) * T) * ‖ψ‖ := by rw [← mul_assoc, hsqrt_prod]
      have h2' : (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) ≤ ‖φ‖ * ‖ψ‖ :=
        h_sum2.trans hb2
      have hsum_le : (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|) +
          (∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) ≤
          (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) * ‖ψ‖ := by linarith
      calc α_j * ((∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |ψ t v|) +
            ∑' v : V, G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|)
          ≤ α_j * ((Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left hsum_le hj.pos.le
        _ = α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) * ‖ψ‖ := by ring
  exact h1.trans h2

/-- Sharp dual norm bound `‖φStar‖ ≤ α_j * (Real.sqrt ((∑' v, G.μ v) * T) + ‖φ‖)` for every
`φStar ∈ ∂J(φ)` (``, line 748). -/
theorem norm_le_timeSqrt_of_mem_clarkeSubdiff {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ : TimeVertexL2 G T)
    {φStar : StrongDual ℝ (TimeVertexL2 G T)}
    (hφStar : φStar ∈ TauCeti.clarkeSubdiff (timeSumFunctional G T j) φ) :
    ‖φStar‖ ≤ α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) := by
  have hnonneg : 0 ≤ α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) :=
    mul_nonneg hj.pos.le (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg φ))
  refine ContinuousLinearMap.opNorm_le_bound φStar hnonneg fun ψ ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, (hφStar ψ).trans (clarkeDirDeriv_timeSumFunctional_le_sqrt hμ hT hj φ ψ)⟩
  have hneg := (hφStar (-ψ)).trans (clarkeDirDeriv_timeSumFunctional_le_sqrt hμ hT hj φ (-ψ))
  rw [φStar.map_neg, norm_neg] at hneg
  linarith

/-- Effective growth constant `c_J = α_j * max (√((∑' v, μ(v)) * T)) 1` in Proposition 5.1
(``, lines 627–633). -/
def timeAlphaJ (G : WeightedDigraph V) (T α_j : ℝ) : ℝ :=
  α_j * max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1

/-- Definitional unfolding of `timeAlphaJ`. -/
theorem timeAlphaJ_def (G : WeightedDigraph V) (T α_j : ℝ) :
    timeAlphaJ G T α_j = α_j * max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1 := by
  unfold timeAlphaJ; rfl

/-- Strict positivity of `timeAlphaJ G T α_j` when `0 < α_j`. -/
theorem timeAlphaJ_pos (G : WeightedDigraph V) (T : ℝ) {α_j : ℝ} (hα : 0 < α_j) :
    0 < timeAlphaJ G T α_j := by
  dsimp [timeAlphaJ]
  have : 0 < max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

/-- Proposition 5.1 (2) (``, line 629):
`J^0(φ; ψ) ≤ timeAlphaJ G T α_j * (1 + ‖φ‖) * ‖ψ‖` for all `φ, ψ ∈ TimeVertexL2 G T`. -/
theorem clarkeDirDeriv_timeSumFunctional_le_timeAlphaJ {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ ψ : TimeVertexL2 G T) :
    TauCeti.clarkeDirDeriv (timeSumFunctional G T j) φ ψ ≤
      timeAlphaJ G T α_j * (1 + ‖φ‖) * ‖ψ‖ := by
  refine (clarkeDirDeriv_timeSumFunctional_le_sqrt hμ hT hj φ ψ).trans ?_
  dsimp [timeAlphaJ]
  have hmul : Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖ ≤
      max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1 * (1 + ‖φ‖) := by
    have hm1 : (1 : ℝ) ≤ max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1 := le_max_right _ _
    have hm2 : Real.sqrt ((∑' v : V, G.μ v) * T) ≤ max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1 :=
      le_max_left _ _
    nlinarith [norm_nonneg φ]
  calc α_j * (Real.sqrt ((∑' v : V, G.μ v) * T) + ‖φ‖) * ‖ψ‖
      ≤ α_j * (max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1 * (1 + ‖φ‖)) * ‖ψ‖ := by
        have := hj.pos.le; have := norm_nonneg ψ; gcongr
    _ = α_j * max (Real.sqrt ((∑' v : V, G.μ v) * T)) 1 * (1 + ‖φ‖) * ‖ψ‖ := by ring

/-- Proposition 5.1 (3) (``, line 632): dual norm bound
`‖φStar‖ ≤ timeAlphaJ G T α_j * (1 + ‖φ‖)` for every `φStar ∈ ∂J(φ)`. -/
theorem norm_le_timeAlphaJ_of_mem_clarkeSubdiff {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ : TimeVertexL2 G T)
    {φStar : StrongDual ℝ (TimeVertexL2 G T)}
    (hφStar : φStar ∈ TauCeti.clarkeSubdiff (timeSumFunctional G T j) φ) :
    ‖φStar‖ ≤ timeAlphaJ G T α_j * (1 + ‖φ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound φStar
    (mul_nonneg (timeAlphaJ_pos G T hj.pos).le (by positivity)) fun ψ ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, (hφStar ψ).trans (clarkeDirDeriv_timeSumFunctional_le_timeAlphaJ hμ hT hj φ ψ)⟩
  have hneg := (hφStar (-ψ)).trans (clarkeDirDeriv_timeSumFunctional_le_timeAlphaJ hμ hT hj φ (-ψ))
  rw [φStar.map_neg, norm_neg] at hneg
  linarith

/-- Joint integrability on `(0, T)` of the vertexwise Clarke directional derivative sum
`t ↦ ∑' v, G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)`. -/
theorem integrableOn_tsum_clarkeDirDeriv_eval {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ ψ : TimeVertexL2 G T) :
    IntegrableOn
      (fun t ↦ ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v))
      (Set.Ioo 0 T) := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v))
      (volume.restrict (Set.Ioo 0 T)) :=
    AEStronglyMeasurable.tsum fun v ↦
      (aestronglyMeasurable_clarkeDirDeriv_eval hj φ ψ v).const_mul (G.μ v)
  have hdom : IntegrableOn
      (fun t ↦ α_j * (Real.sqrt (∑' v : V, G.μ v) * ‖ψ t‖ + ‖φ t‖ * ‖ψ t‖))
      (Set.Ioo 0 T) :=
    ((((Lp.memLp ψ).integrable one_le_two).norm.const_mul
      (Real.sqrt (∑' v : V, G.μ v))).add
      ((Lp.memLp φ).norm.integrable_mul (Lp.memLp ψ).norm)).const_mul α_j
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_hasSublinearClarkeGrowth hj] with t ht
  rw [Real.norm_eq_abs]
  have hs_abs : Summable (fun v : V ↦ α_j * (G.μ v * |ψ t v| + G.μ v * |φ t v| * |ψ t v|)) :=
    ((summable_weightedL2_abs_of_finiteMeasure G hμ (ψ t)).add
      (summable_weightedL2_mul_abs G (φ t) (ψ t))).mul_left α_j
  have h_summ : Summable (fun v : V ↦ G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)) := by
    refine Summable.of_norm_bounded hs_abs fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v)]
    have hbd := abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth ht (φ t v) (ψ t v)
    calc G.μ v * |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)|
        ≤ G.μ v * (α_j * (1 + |φ t v|) * |ψ t v|) := mul_le_mul_of_nonneg_left hbd (G.μ_pos v).le
      _ = α_j * (G.μ v * |ψ t v| + G.μ v * |φ t v| * |ψ t v|) := by ring
  refine (norm_tsum_le_tsum_norm h_summ.norm).trans ?_
  refine (Summable.tsum_le_tsum (fun v ↦ ?_) h_summ.norm hs_abs).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v)]
    have hbd := abs_clarkeDirDeriv_le_of_hasSublinearClarkeGrowth ht (φ t v) (ψ t v)
    calc G.μ v * |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)|
        ≤ G.μ v * (α_j * (1 + |φ t v|) * |ψ t v|) := mul_le_mul_of_nonneg_left hbd (G.μ_pos v).le
      _ = α_j * (G.μ v * |ψ t v| + G.μ v * |φ t v| * |ψ t v|) := by ring
  · rw [tsum_mul_left, Summable.tsum_add
      (summable_weightedL2_abs_of_finiteMeasure G hμ (ψ t))
      (summable_weightedL2_mul_abs G (φ t) (ψ t))]
    have hb1 := tsum_weightedL2_abs_le G hμ (ψ t)
    have hb2 := tsum_weightedL2_mul_abs_le G (φ t) (ψ t)
    have hα := hj.pos.le
    exact mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hα

/-- Fubini/Tonelli interchange for the discrete Clarke directional derivative sum on `(0, T)`. -/
theorem tsum_clarkeDirDeriv_timeSumFunctional_eq_integral {G : WeightedDigraph V}
    (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T) {j : ℝ → ℝ → ℝ} {α_j : ℝ}
    (hj : HasTimeSublinearClarkeGrowth T j α_j) (φ ψ : TimeVertexL2 G T) :
    (∑' v : V, G.μ v * ∫ t in (0 : ℝ)..T, TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)) =
      ∫ t in (0 : ℝ)..T, ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v) := by
  have : Countable V := countable_of_hasFiniteVertexMeasure hμ
  have hfin : volume (Set.Ioo (0 : ℝ) T) ≠ ∞ := measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_restrict.2 hfin
  simp_rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul (G.μ _)]
  refine MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun v ↦ (integrableOn_clarkeDirDeriv_eval hj φ ψ v).const_mul (G.μ v)) ?_
  have hdom : Summable (fun v : V ↦
      α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
        G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|)) :=
    ((summable_mu_integral_abs hμ ψ).add (summable_mu_integral_mul_abs hμ φ ψ)).mul_left α_j
      |>.congr fun v ↦ by ring
  refine Summable.of_nonneg_of_le (fun v ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun v ↦ ?_) hdom
  calc ∫ t in Set.Ioo 0 T, ‖G.μ v * TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)‖
      = ∫ t in Set.Ioo 0 T, G.μ v * |TauCeti.clarkeDirDeriv (j t) (φ t v) (ψ t v)| := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.μ_pos v)]
    _ ≤ α_j * (G.μ v * (∫ t in Set.Ioo 0 T, |ψ t v|) +
          G.μ v * ∫ t in Set.Ioo 0 T, |φ t v| * |ψ t v|) :=
        integral_mu_clarkeDirDeriv_norm_le hj φ ψ v

/-- Subdifferential pullback (``, ``, lines 721–726): every element of
`∂(J ∘ w0ToTimeVertexL2 G T)(u)` is the restriction of some `ζ ∈ ∂J(w0ToTimeVertexL2 G T u)`. -/
theorem exists_mem_clarkeSubdiff_timeSumFunctional_comp {G : WeightedDigraph V}
    [Fact G.IsLocallyFinite] (hμ : G.HasFiniteVertexMeasure) {T : ℝ} (hT : 0 ≤ T)
    {j : ℝ → ℝ → ℝ} {α_j : ℝ} (hj : HasTimeSublinearClarkeGrowth T j α_j)
    (u : TimeGraphW0 G T) {ξ : StrongDual ℝ (TimeGraphW0 G T)}
    (hξ : ξ ∈ TauCeti.clarkeSubdiff
      (fun w : TimeGraphW0 G T ↦ timeSumFunctional G T j (w0ToTimeVertexL2 G T w)) u) :
    ∃ ζ ∈ TauCeti.clarkeSubdiff (timeSumFunctional G T j) (w0ToTimeVertexL2 G T u),
      ξ = ζ.comp (w0ToTimeVertexL2 G T) :=
  clarkeSubdiff_comp_continuousLinearMap_subset
    (locallyLipschitz_timeSumFunctional hμ hT hj) (w0ToTimeVertexL2_injective G T) u ξ hξ

end TimeSumFunctionalBounds

end Papers.arxiv_2106_05136
