module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13050.DyadicCubes

/-!
# Minkowski Dimension of Product Sets

Formalizes Section 2 product-summability of standard Minkowski dimension together with upper and
lower Minkowski dimension product inequalities of Machiel van Frankenhuijsen and Clayton Moore
Williams, *The Fractal Dimension of Product Sets* (arXiv:2102.13050v2).

Supplementary cube `s`-dimensional outer content and ball-vs-cube comparison results retained from
`arXiv:2102.13050v1` Section 2 live in `Papers.«arxiv-2102.13050».CubeOuterContent`.

## Main declarations

* `dyadicLogRatio_euclideanProdSet`, `upperMinkowskiDim_euclideanProdSet_le`,
  `lowerMinkowskiDim_euclideanProdSet_ge_add`, `max_le_lowerMinkowskiDim_euclideanProdSet`,
  `max_le_upperMinkowskiDim_euclideanProdSet`, `hasMinkowskiDim_euclideanProdSet`,
  `minkowskiDim_euclideanProdSet`

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 2, Corollary 2.6.1 (`\label{minkdimprodeq}`, lines 265–267):
    `dyadicLogRatio_euclideanProdSet`, `upperMinkowskiDim_euclideanProdSet_le`,
    `lowerMinkowskiDim_euclideanProdSet_ge_add`, `max_le_lowerMinkowskiDim_euclideanProdSet`,
    `max_le_upperMinkowskiDim_euclideanProdSet`, `hasMinkowskiDim_euclideanProdSet`,
    `minkowskiDim_euclideanProdSet`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter Set
open scoped Topology

/-! ### Standard, Upper, and Lower Minkowski Dimension of Product Sets -/

section ProductDimension

/-- Exact logarithmic ratio additivity `dyadicLogRatio (euclideanProdSet A B) ε =
dyadicLogRatio A ε + dyadicLogRatio B ε` for bounded nonempty `A ⊆ ℝᵐ`, `B ⊆ ℝⁿ`, and any `ε : ℝ`.
-/
theorem dyadicLogRatio_euclideanProdSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (ε : ℝ) :
    dyadicLogRatio (euclideanProdSet A B) ε = dyadicLogRatio A ε + dyadicLogRatio B ε := by
  have hposA : (0 : ℝ) < dyadicCoverNumber A ε := by
    exact_mod_cast dyadicCoverNumber_pos_of_nonempty hA hneA ε
  have hposB : (0 : ℝ) < dyadicCoverNumber B ε := by
    exact_mod_cast dyadicCoverNumber_pos_of_nonempty hB hneB ε
  rw [dyadicLogRatio_def, dyadicLogRatio_def, dyadicLogRatio_def,
    dyadicCoverNumber_euclideanProdSet hA hB ε, Nat.cast_mul,
    Real.log_mul hposA.ne' hposB.ne', add_div]

private lemma dyadicLogRatio_bdd {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (dyadicLogRatio A) ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (dyadicLogRatio A) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ dyadicLogRatio A ε) := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio_euclidean hA
  have hdiff := (tendsto_dyadicLogRatio_sub_minkowskiLogRatio hA hne).eventually
    (Iio_mem_nhds zero_lt_one)
  have hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ dyadicLogRatio A ε := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [dyadicLogRatio_def]
    have h1 : (1 : ℝ) ≤ dyadicCoverNumber A ε := by
      exact_mod_cast dyadicCoverNumber_pos_of_nonempty hA hne ε
    have hlog_pos : 0 < Real.log (1 / ε) := by
      rw [one_div, Real.log_inv]
      exact neg_pos.mpr (Real.log_neg hε.1 hε.2)
    exact div_nonneg (Real.log_nonneg h1) hlog_pos.le
  have hup : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dyadicLogRatio A ε ≤ M + 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hdiff] with ε hε hd
    have hMε := (hM ε hε).2
    change dyadicLogRatio A ε - minkowskiLogRatio A ε < 1 at hd
    linarith
  exact ⟨Filter.isBoundedUnder_of_eventually_le (a := M + 1) hup,
    Filter.isBoundedUnder_of_eventually_ge (a := 0) hnonneg, hnonneg⟩

private lemma real_limsup_add_le_of_bdd {f g : ℝ → ℝ}
    (hf_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f)
    (hf_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) f)
    (hg_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) g)
    (hg_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) g) :
    Filter.limsup (fun ε ↦ f ε + g ε) (𝓝[>] 0) ≤
      Filter.limsup f (𝓝[>] 0) + Filter.limsup g (𝓝[>] 0) := by
  obtain ⟨af, haf⟩ := hf_ge
  obtain ⟨ag, hag⟩ := hg_ge
  rw [Filter.eventually_map] at haf hag
  have hfg_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (fun ε ↦ f ε + g ε) :=
    Filter.isBoundedUnder_of_eventually_ge (a := af + ag)
      ((haf.and hag).mono fun _ h ↦ add_le_add h.1 h.2)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  let δ : ℝ := (y - (Filter.limsup f (𝓝[>] 0) + Filter.limsup g (𝓝[>] 0))) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
  have hf_ev := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hf_le
  have hg_ev := Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hg_le
  refine Filter.limsup_le_of_le hfg_ge.isCoboundedUnder_le ?_
  filter_upwards [hf_ev, hg_ev] with ε hεf hεg
  dsimp [δ] at hεf hεg
  linarith

private lemma real_add_liminf_le_of_bdd {f g : ℝ → ℝ}
    (hf_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f)
    (hf_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) f)
    (hg_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) g)
    (hg_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) g) :
    Filter.liminf f (𝓝[>] 0) + Filter.liminf g (𝓝[>] 0) ≤
      Filter.liminf (fun ε ↦ f ε + g ε) (𝓝[>] 0) := by
  obtain ⟨bf, hbf⟩ := hf_le
  obtain ⟨bg, hbg⟩ := hg_le
  rw [Filter.eventually_map] at hbf hbg
  have hfg_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun ε ↦ f ε + g ε) :=
    Filter.isBoundedUnder_of_eventually_le (a := bf + bg)
      ((hbf.and hbg).mono fun _ h ↦ add_le_add h.1 h.2)
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  let δ : ℝ := (Filter.liminf f (𝓝[>] 0) + Filter.liminf g (𝓝[>] 0) - y) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
  have hf_ev := Filter.eventually_lt_of_lt_liminf (sub_lt_self _ hδ) hf_ge
  have hg_ev := Filter.eventually_lt_of_lt_liminf (sub_lt_self _ hδ) hg_ge
  refine Filter.le_liminf_of_le hfg_le.isCoboundedUnder_ge ?_
  filter_upwards [hf_ev, hg_ev] with ε hεf hεg
  dsimp [δ] at hεf hεg
  linarith

/-- Upper Minkowski dimension subadditivity on Euclidean products: for bounded nonempty `A ⊆ ℝᵐ`
and `B ⊆ ℝⁿ`, `upperMinkowskiDim (euclideanProdSet A B) ≤ upperMinkowskiDim A +
upperMinkowskiDim B`. -/
theorem upperMinkowskiDim_euclideanProdSet_le {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) :
    upperMinkowskiDim (euclideanProdSet A B) ≤ upperMinkowskiDim A + upperMinkowskiDim B := by
  obtain ⟨hf_le, hf_ge, _⟩ := dyadicLogRatio_bdd hA hneA
  obtain ⟨hg_le, hg_ge, _⟩ := dyadicLogRatio_bdd hB hneB
  rw [upperMinkowskiDim_eq_limsup_dyadicLogRatio (isBounded_euclideanProdSet hA hB)
      (nonempty_euclideanProdSet hneA hneB),
    upperMinkowskiDim_eq_limsup_dyadicLogRatio hA hneA,
    upperMinkowskiDim_eq_limsup_dyadicLogRatio hB hneB]
  have hfn : dyadicLogRatio (euclideanProdSet A B) =
      fun ε ↦ dyadicLogRatio A ε + dyadicLogRatio B ε :=
    funext (dyadicLogRatio_euclideanProdSet hA hB hneA hneB)
  rw [hfn]
  exact real_limsup_add_le_of_bdd hf_le hf_ge hg_le hg_ge

/-- Lower Minkowski dimension superadditivity on Euclidean products: for bounded nonempty `A ⊆ ℝᵐ`
and `B ⊆ ℝⁿ`, `lowerMinkowskiDim A + lowerMinkowskiDim B ≤
lowerMinkowskiDim (euclideanProdSet A B)`. -/
theorem lowerMinkowskiDim_euclideanProdSet_ge_add {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) :
    lowerMinkowskiDim A + lowerMinkowskiDim B ≤ lowerMinkowskiDim (euclideanProdSet A B) := by
  obtain ⟨hf_le, hf_ge, _⟩ := dyadicLogRatio_bdd hA hneA
  obtain ⟨hg_le, hg_ge, _⟩ := dyadicLogRatio_bdd hB hneB
  rw [lowerMinkowskiDim_eq_liminf_dyadicLogRatio (isBounded_euclideanProdSet hA hB)
      (nonempty_euclideanProdSet hneA hneB),
    lowerMinkowskiDim_eq_liminf_dyadicLogRatio hA hneA,
    lowerMinkowskiDim_eq_liminf_dyadicLogRatio hB hneB]
  have hfn : dyadicLogRatio (euclideanProdSet A B) =
      fun ε ↦ dyadicLogRatio A ε + dyadicLogRatio B ε :=
    funext (dyadicLogRatio_euclideanProdSet hA hB hneA hneB)
  rw [hfn]
  exact real_add_liminf_le_of_bdd hf_le hf_ge hg_le hg_ge

/-- Factor-maximum lower bound on the lower Minkowski dimension of a Euclidean product of bounded
nonempty sets. -/
theorem max_le_lowerMinkowskiDim_euclideanProdSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) :
    max (lowerMinkowskiDim A) (lowerMinkowskiDim B) ≤
      lowerMinkowskiDim (euclideanProdSet A B) := by
  have hadd := lowerMinkowskiDim_euclideanProdSet_ge_add hA hB hneA hneB
  have h0A := lowerMinkowskiDim_nonneg (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)
  have h0B := lowerMinkowskiDim_nonneg (hasFiniteUpperBoxDim_of_isBounded_euclidean hB)
  exact max_le (by linarith) (by linarith)

/-- Factor-maximum lower bound on the upper Minkowski dimension of a Euclidean product of bounded
nonempty sets. -/
theorem max_le_upperMinkowskiDim_euclideanProdSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) :
    max (upperMinkowskiDim A) (upperMinkowskiDim B) ≤
      upperMinkowskiDim (euclideanProdSet A B) := by
  obtain ⟨_, hf_ge, hf_nn⟩ := dyadicLogRatio_bdd hA hneA
  obtain ⟨_, hg_ge, hg_nn⟩ := dyadicLogRatio_bdd hB hneB
  obtain ⟨hp_le, _, _⟩ := dyadicLogRatio_bdd (isBounded_euclideanProdSet hA hB)
    (nonempty_euclideanProdSet hneA hneB)
  rw [upperMinkowskiDim_eq_limsup_dyadicLogRatio (isBounded_euclideanProdSet hA hB)
      (nonempty_euclideanProdSet hneA hneB),
    upperMinkowskiDim_eq_limsup_dyadicLogRatio hA hneA,
    upperMinkowskiDim_eq_limsup_dyadicLogRatio hB hneB]
  refine max_le ?_ ?_
  · refine Filter.limsup_le_limsup ?_ hf_ge.isCoboundedUnder_le hp_le
    filter_upwards [hg_nn] with ε hε
    rw [dyadicLogRatio_euclideanProdSet hA hB hneA hneB ε]
    linarith
  · refine Filter.limsup_le_limsup ?_ hg_ge.isCoboundedUnder_le hp_le
    filter_upwards [hf_nn] with ε hε
    rw [dyadicLogRatio_euclideanProdSet hA hB hneA hneB ε]
    linarith

/-- Product-summability of `HasMinkowskiDim`: if bounded nonempty sets `A ⊆ ℝᵐ` and `B ⊆ ℝⁿ`
have standard Minkowski dimensions `d₁` and `d₂`, then `euclideanProdSet A B` has standard Minkowski
dimension `d₁ + d₂`. -/
theorem hasMinkowskiDim_euclideanProdSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {d₁ d₂ : ℝ} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hd₁ : HasMinkowskiDim A d₁) (hd₂ : HasMinkowskiDim B d₂) :
    HasMinkowskiDim (euclideanProdSet A B) (d₁ + d₂) := by
  rw [hasMinkowskiDim_iff_tendsto_dyadicLogRatio (isBounded_euclideanProdSet hA hB)
    (nonempty_euclideanProdSet hneA hneB)]
  have ht₁ := (hasMinkowskiDim_iff_tendsto_dyadicLogRatio hA hneA).mp hd₁
  have ht₂ := (hasMinkowskiDim_iff_tendsto_dyadicLogRatio hB hneB).mp hd₂
  have hfn : dyadicLogRatio (euclideanProdSet A B) =
      fun ε ↦ dyadicLogRatio A ε + dyadicLogRatio B ε :=
    funext (dyadicLogRatio_euclideanProdSet hA hB hneA hneB)
  rw [hfn]
  exact ht₁.add ht₂

/-- Product-summability of `minkowskiDim`: when bounded nonempty sets `A ⊆ ℝᵐ` and `B ⊆ ℝⁿ`
both possess standard Minkowski dimensions, `minkowskiDim (euclideanProdSet A B) = minkowskiDim A +
minkowskiDim B`. -/
theorem minkowskiDim_euclideanProdSet {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hdA : ∃ d₁, HasMinkowskiDim A d₁) (hdB : ∃ d₂, HasMinkowskiDim B d₂) :
    minkowskiDim (euclideanProdSet A B) = minkowskiDim A + minkowskiDim B := by
  obtain ⟨d₁, hd₁⟩ := hdA
  obtain ⟨d₂, hd₂⟩ := hdB
  rw [(hasMinkowskiDim_euclideanProdSet hA hB hneA hneB hd₁ hd₂).minkowskiDim_eq,
    hd₁.minkowskiDim_eq, hd₂.minkowskiDim_eq]

end ProductDimension

end Papers.arxiv_2102_13050

end
