module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Karafyllis–Tsinias Comparison Characterization (`arXiv:2108.06416v8` §2.1)

Formalization of Proposition 1 (`\label{karaf}`) and Remark 1 of `arXiv:2108.06416v8`:

1. Sufficiency of a `(\mathcal{KL}, \mathcal{N})` comparison bound
   `‖x(t)‖ ≤ β(θ(t₀) ‖x₀‖, t - t₀)` for `IsKarafyllisGNUAS` and `IsGNUAS`.
2. Full Karafyllis–Tsinias equivalence `isKarafyllisGNUAS_iff_kl_bound` under `(G1)` and `(G2)` via
   the diagonalized tail-supremum construction and smoothed integral comparison function.
3. Specialization `θ ≡ 1` (`isGUAS_of_kl_bound_const_one`, Remark 1(i)–(ii)).
4. Sufficiency and equivalence under the literal paper comparison class `IsPaperClassKL`
   (`isKarafyllisGNUAS_of_paper_kl_bound`, `isGNUAS_of_paper_kl_bound`,
   `isKarafyllisGNUAS_iff_paper_kl_bound`) assuming `(G1)` and `(G2)`.

## Main declarations

* `Papers.«arxiv-2108.06416».isKarafyllisGNUAS_of_kl_bound`
* `Papers.«arxiv-2108.06416».isGNUAS_of_kl_bound`
* `Papers.«arxiv-2108.06416».isGUAS_of_kl_bound_const_one`
* `Papers.«arxiv-2108.06416».isKarafyllisGNUAS_iff_kl_bound`
* `Papers.«arxiv-2108.06416».isKarafyllisGNUAS_of_paper_kl_bound`
* `Papers.«arxiv-2108.06416».isGNUAS_of_paper_kl_bound`
* `Papers.«arxiv-2108.06416».isKarafyllisGNUAS_iff_paper_kl_bound`

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §2.1):
  Definition 1 (`\label{DNU}`), Proposition 1 (`\label{karaf}`, eq. `\label{referencial2}`),
  and Remark 1 (items i–iii).

## Formalization Notes

* Definition 1 (`\label{DNU}`, `IsGNUAS`) states only pointwise-in-`t₀` Lyapunov stability and
  pointwise attractivity, and the §2.1 standing assumptions (`\label{referencial}`, lines 269–287)
  omit continuity of `g` (`SatisfiesG1`) and continuity at `0` for class `\mathcal{K}`.
* Proposition 1 (`\label{karaf}`) cites Karafyllis–Tsinias Prop. 2.5 to assert equivalence between
  `\label{DNU}` and a `(\mathcal{KL}, \mathcal{N})` bound (`\label{referencial2}`), and Remark 1(ii)
  notes the `θ ≡ 1` specialization to GUAS. Both the converse characterization
  (`isKarafyllisGNUAS_iff_kl_bound`, `isKarafyllisGNUAS_iff_paper_kl_bound`) and sufficiency under
  `IsPaperClassKL` (`isKarafyllisGNUAS_of_paper_kl_bound`) require `(G1)` and `(G2)`, with the
  converse additionally requiring compact-set uniform boundedness and uniform attractivity
  (`IsKarafyllisGNUAS`); see `Papers.«arxiv-2108.06416».prop1_converse_counterexample` and
  `Papers.«arxiv-2108.06416».prop1_paper_kl_without_g1_counterexample`
  (`KarafyllisCounterexample.lean`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Proposition 1 (`\label{karaf}`) and Remark 1 -/

section KarafyllisProposition

/-- **Sufficiency in Proposition 1 (`\label{karaf}`)**: a `(\mathcal{KL}, \mathcal{N})` bound
`‖x(t)‖ ≤ β(θ(t₀) ‖x₀‖, t - t₀)` implies Karafyllis–Tsinias nonuniform global asymptotic
stability (`IsKarafyllisGNUAS`). -/
theorem isKarafyllisGNUAS_of_kl_bound {n : ℕ} {g : ℝ → Euc n → Euc n} {β : ℝ → ℝ → ℝ}
    {θ : ℝ → ℝ} (hβ : ODE.IsClassKL β) (hθ : IsClassN θ)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀)) :
    IsKarafyllisGNUAS g := by
  rw [isKarafyllisGNUAS_iff, isGNUAS_iff]
  rw [isClassN_iff] at hθ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t₀ ht₀ η hη
    obtain ⟨δ₁, hδ₁, hsmall⟩ := (hβ.isClassK_left le_rfl).exists_pos_forall_lt hη
    have hθ_pos : 0 < θ t₀ := hθ.1 t₀ ht₀
    refine ⟨δ₁ / θ t₀, div_pos hδ₁ hθ_pos, fun x₀ hx₀ x hx t ht ↦ ?_⟩
    have hmul : θ t₀ * ‖x₀‖ < δ₁ :=
      (mul_lt_mul_of_pos_left hx₀ hθ_pos).trans_eq (mul_div_cancel₀ δ₁ hθ_pos.ne')
    have hmono : β (θ t₀ * ‖x₀‖) (t - t₀) ≤ β (θ t₀ * ‖x₀‖) 0 :=
      hβ.antitoneOn_right (mul_nonneg hθ_pos.le (norm_nonneg x₀))
        le_rfl (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
    exact (hbnd t₀ ht₀ x₀ x hx t ht).trans_lt
      (hmono.trans_lt (hsmall _ ⟨mul_nonneg hθ_pos.le (norm_nonneg x₀), hmul⟩))
  · intro t₀ ht₀ x₀ x hx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : 0 ≤ θ t₀ * ‖x₀‖ := mul_nonneg (hθ.1 t₀ ht₀).le (norm_nonneg x₀)
    have hshift : Tendsto (fun t : ℝ ↦ β (θ t₀ * ‖x₀‖) (t - t₀)) atTop (𝓝 0) :=
      (hβ.tendsto_right h0).comp (tendsto_id.atTop_add tendsto_const_nhds)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hshift
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hbnd t₀ ht₀ x₀ x hx t ht
  · intro T hT R hr
    have hθT : 0 ≤ θ T := (hθ.1 T hT).le
    refine ⟨β (θ T * R) 0, hβ.nonneg (mul_nonneg hθT hr) le_rfl, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hr1 : θ t₀ * ‖x₀‖ ≤ θ T * R :=
      mul_le_mul (hθ.2 ht₀.1 hT ht₀.2) hx₀ (norm_nonneg x₀) hθT
    have h1 := (hβ.isClassK_left (sub_nonneg.mpr ht)).monotoneOn
      (mul_nonneg (hθ.1 t₀ ht₀.1).le (norm_nonneg x₀)) (mul_nonneg hθT hr) hr1
    have h2 :=
      hβ.antitoneOn_right (mul_nonneg hθT hr) le_rfl (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
    exact ((hbnd t₀ ht₀.1 x₀ x hx t ht).trans h1).trans h2
  · intro T hT R hr η hη
    have hθT : 0 ≤ θ T := (hθ.1 T hT).le
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_right (mul_nonneg hθT hr)) η hη
    refine ⟨max S₀ 0, le_max_right S₀ 0, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hs : 0 ≤ t - t₀ := by linarith [le_max_right S₀ 0]
    have hsS : S₀ ≤ t - t₀ := by linarith [le_max_left S₀ 0]
    have hr1 : θ t₀ * ‖x₀‖ ≤ θ T * R :=
      mul_le_mul (hθ.2 ht₀.1 hT ht₀.2) hx₀ (norm_nonneg x₀) hθT
    have h1 := (hβ.isClassK_left hs).monotoneOn
      (mul_nonneg (hθ.1 t₀ ht₀.1).le (norm_nonneg x₀)) (mul_nonneg hθT hr) hr1
    have h2 := hS₀ (t - t₀) hsS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg (mul_nonneg hθT hr) hs)] at h2
    exact ((hbnd t₀ ht₀.1 x₀ x hx t (by linarith)).trans h1).trans_lt h2

/-- **Sufficiency in Proposition 1 (`\label{karaf}`) for `IsGNUAS` (`\label{DNU}`)**: a
`(\mathcal{KL}, \mathcal{N})` bound implies global nonuniform asymptotic stability. -/
theorem isGNUAS_of_kl_bound {n : ℕ} {g : ℝ → Euc n → Euc n} {β : ℝ → ℝ → ℝ}
    {θ : ℝ → ℝ} (hβ : ODE.IsClassKL β) (hθ : IsClassN θ)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀)) :
    IsGNUAS g :=
  (isKarafyllisGNUAS_of_kl_bound hβ hθ hbnd).isGNUAS

/-- **Remark 1(i)–(ii)**: taking `θ ≡ 1` in Proposition 1 yields global uniform asymptotic
stability (`IsGUAS`). -/
theorem isGUAS_of_kl_bound_const_one {n : ℕ} {g : ℝ → Euc n → Euc n} {β : ℝ → ℝ → ℝ}
    (hβ : ODE.IsClassKL β)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β ‖x₀‖ (t - t₀)) :
    IsGUAS g := by
  have hθ : IsClassN (fun _ : ℝ ↦ 1) :=
    isClassN_iff.mpr ⟨fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl⟩
  have hK := isKarafyllisGNUAS_of_kl_bound hβ hθ (by simpa only [one_mul] using hbnd)
  rw [isGUAS_iff]
  refine ⟨fun η hη ↦ ?_, (isGNUAS_iff.mp hK.isGNUAS).2⟩
  obtain ⟨δ, hδ, hsmall⟩ := (hβ.isClassK_left le_rfl).exists_pos_forall_lt hη
  refine ⟨δ, hδ, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
  have hmono : β ‖x₀‖ (t - t₀) ≤ β ‖x₀‖ 0 :=
    hβ.antitoneOn_right (norm_nonneg x₀) le_rfl (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
  exact (hbnd t₀ ht₀ x₀ x hx t ht).trans_lt (hmono.trans_lt (hsmall ‖x₀‖ ⟨norm_nonneg x₀, hx₀⟩))

section KarafyllisConverseHelpers

private lemma isForwardSol_zero_of_satisfiesG2 {n : ℕ} {g : ℝ → Euc n → Euc n}
    (hg2 : SatisfiesG2 g) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsForwardSol g t₀ 0 (fun _ ↦ 0) :=
  isForwardSol_iff.mpr ⟨rfl, fun t ht ↦ by
    rw [satisfiesG2_iff.mp hg2 t (ht₀.trans ht)]
    exact hasDerivWithinAt_const t (Ici t₀) 0⟩

private lemma exists_uniform_lyapunov_on_Icc {n : ℕ} {g : ℝ → Euc n → Euc n}
    (hg1 : SatisfiesG1 g) (hg2 : SatisfiesG2 g) (hgnuas : IsGNUAS g) {T : ℝ} (hT : 0 ≤ T) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ ∈ Icc 0 T, ∀ x₀ : Euc n, ‖x₀‖ < δ →
      ∀ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ < η := by
  have hg1' := satisfiesG1_iff.mp hg1
  have hK_comp : IsCompact (Icc 0 T ×ˢ Metric.closedBall (0 : Euc n) 1) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn
    (hg1'.2.2.1.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
  let L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right L₀ 0
  let Klip : ℝ≥0 := Real.toNNReal L
  have hlip : ∀ t ∈ Icc 0 T, LipschitzOnWith Klip (g t) (Metric.closedBall 0 1) := fun t ht ↦ by
    have hdiff : Differentiable ℝ (g t) := (hg1'.2.1 t ht.1).differentiable one_ne_zero
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hdiff.differentiableAt)
      (fun z hz ↦ ?_) (convex_closedBall 0 1)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL_nonneg]
    exact (hL₀ (t, z) ⟨ht, hz⟩).trans (le_max_left L₀ 0)
  intro η hη
  obtain ⟨δ₁, hδ₁, hT_stab⟩ := (isGNUAS_iff.mp hgnuas).1 T hT η hη
  let r₁ : ℝ := min (min δ₁ η) 1
  have hr₁_pos : 0 < r₁ := lt_min (lt_min hδ₁ hη) zero_lt_one
  have hr₁_le1 : r₁ ≤ 1 := min_le_right _ _
  have hr₁_le_δ₁ : r₁ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁_le_η : r₁ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r₁ * Real.exp (-L * T), mul_pos hr₁_pos (Real.exp_pos _),
    fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
  have hshort : ∀ s ∈ Icc t₀ T, ‖x s‖ < r₁ := by
    intro s hs; by_contra hnot
    let S : Set ℝ := {u ∈ Icc t₀ T | r₁ ≤ ‖x u‖}
    have hS_closed : IsClosed S :=
      (hx.continuousOn.mono Icc_subset_Ici_self).norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have htstar_mem : sInf S ∈ S :=
      hS_closed.csInf_mem ⟨s, hs, not_lt.mp hnot⟩ ⟨t₀, fun _ hu ↦ hu.1.1⟩
    set tstar := sInf S
    have hexp_le1 : Real.exp (-L * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL_nonneg) hT)
    have hx0_lt : ‖x₀‖ < r₁ :=
      hx₀.trans_le ((mul_le_mul_of_nonneg_left hexp_le1 hr₁_pos.le).trans_eq (mul_one r₁))
    have ht₀_lt : t₀ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by
      have hmem := htstar_mem.2
      rw [← h, hx.initial] at hmem; linarith
    have hbefore : ∀ u ∈ Ico t₀ tstar, x u ∈ Metric.closedBall (0 : Euc n) 1 := fun u hu ↦ by
      have hu_not : u ∉ S := notMem_of_lt_csInf hu.2 ⟨t₀, fun _ hv ↦ hv.1.1⟩
      have hult : ‖x u‖ < r₁ := by_contra fun hge ↦
        hu_not ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hult.le.trans hr₁_le1
    have hdist := dist_le_of_trajectories_ODE_of_mem (v := g) (δ := ‖x₀‖)
      (s := fun _ ↦ Metric.closedBall 0 1)
      (fun u hu ↦ hlip u ⟨ht₀.1.trans hu.1, hu.2.le.trans htstar_mem.1.2⟩)
      (hx.continuousOn.mono Icc_subset_Ici_self)
      (fun u hu ↦ (hx.hasDerivWithinAt hu.1).mono (Ici_subset_Ici.mpr hu.1))
      hbefore continuousOn_const
      (fun u hu ↦ (isForwardSol_zero_of_satisfiesG2 hg2 ht₀.1).hasDerivWithinAt hu.1
        |>.mono (Ici_subset_Ici.mpr hu.1))
      (fun _ _ ↦ Metric.mem_closedBall_self zero_le_one)
      (by simp [hx.initial]) tstar ⟨ht₀_lt.le, le_rfl⟩
    simp only [dist_zero_right] at hdist
    have hKlip : (Klip : ℝ) = L := Real.coe_toNNReal L hL_nonneg
    change ‖x tstar‖ ≤ ‖x₀‖ * Real.exp ((Klip : ℝ) * (tstar - t₀)) at hdist
    rw [hKlip] at hdist
    have hexp_le : Real.exp (L * (tstar - t₀)) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht₀.1, htstar_mem.1.2]) hL_nonneg)
    have hcontr : ‖x tstar‖ < r₁ := by
      calc ‖x tstar‖ ≤ ‖x₀‖ * Real.exp (L * (tstar - t₀)) := hdist
        _ ≤ ‖x₀‖ * Real.exp (L * T) := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg x₀)
        _ < (r₁ * Real.exp (-L * T)) * Real.exp (L * T) :=
            mul_lt_mul_of_pos_right hx₀ (Real.exp_pos _)
        _ = r₁ := by rw [mul_assoc, ← Real.exp_add]; simp
    linarith [htstar_mem.2]
  by_cases htT : t ≤ T
  · exact (hshort t ⟨ht, htT⟩).trans_le hr₁_le_η
  · have hxT : IsForwardSol g T (x T) x := isForwardSol_iff.mpr
      ⟨rfl, fun u hu ↦ (hx.hasDerivWithinAt (ht₀.2.trans hu)).mono (Ici_subset_Ici.mpr ht₀.2)⟩
    exact hT_stab (x T) ((hshort T ⟨ht₀.2, le_rfl⟩).trans_le hr₁_le_δ₁) x hxT t (not_le.mp htT).le

private noncomputable def trajTailSup {n : ℕ} (g : ℝ → Euc n → Euc n) (T r s : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ t₀ ∈ Icc 0 T, ∃ x₀ : Euc n, ‖x₀‖ ≤ r ∧
    ∃ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x ∧ ∃ τ : ℝ, t₀ + s ≤ τ ∧ y = ‖x τ‖}

private lemma trajTailSup_nonempty {n : ℕ} {g : ℝ → Euc n → Euc n} (hg2 : SatisfiesG2 g)
    {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) :
    {y : ℝ | ∃ t₀ ∈ Icc 0 T, ∃ x₀ : Euc n, ‖x₀‖ ≤ r ∧
      ∃ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x ∧ ∃ τ : ℝ, t₀ + s ≤ τ ∧ y = ‖x τ‖}.Nonempty :=
  ⟨0, 0, ⟨le_rfl, hT⟩, 0, by simpa using hr, fun _ ↦ 0,
    isForwardSol_zero_of_satisfiesG2 hg2 le_rfl, s, by linarith, by simp⟩

private lemma trajTailSup_bddAbove {n : ℕ} {g : ℝ → Euc n → Euc n} (hK : IsKarafyllisGNUAS g)
    {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (_ : 0 ≤ s) :
    BddAbove {y : ℝ | ∃ t₀ ∈ Icc 0 T, ∃ x₀ : Euc n, ‖x₀‖ ≤ r ∧
      ∃ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x ∧ ∃ τ : ℝ, t₀ + s ≤ τ ∧ y = ‖x τ‖} := by
  obtain ⟨M, _, hM⟩ := (isKarafyllisGNUAS_iff.mp hK).2.1 T hT r hr
  exact ⟨M, fun _ ⟨t₀, ht₀, x₀, hx₀, x, hx, τ, hτ, hy⟩ ↦ hy ▸ hM t₀ ht₀ x₀ hx₀ x hx τ (by linarith)⟩

private lemma trajTailSup_nonneg {n : ℕ} {g : ℝ → Euc n → Euc n} (hg2 : SatisfiesG2 g)
    (hK : IsKarafyllisGNUAS g) {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ trajTailSup g T r s :=
  le_csSup (trajTailSup_bddAbove hK hT hr hs)
    ⟨0, ⟨le_rfl, hT⟩, 0, by simpa using hr, fun _ ↦ 0,
      isForwardSol_zero_of_satisfiesG2 hg2 le_rfl, s, by linarith, by simp⟩

private lemma norm_le_trajTailSup {n : ℕ} {g : ℝ → Euc n → Euc n} (hK : IsKarafyllisGNUAS g)
    {T r t₀ t : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (ht₀ : t₀ ∈ Icc 0 T) {x₀ : Euc n} (hx₀ : ‖x₀‖ ≤ r)
    {x : ℝ → Euc n} (hx : IsForwardSol g t₀ x₀ x) (ht : t₀ ≤ t) :
    ‖x t‖ ≤ trajTailSup g T r (t - t₀) :=
  le_csSup (trajTailSup_bddAbove hK hT hr (sub_nonneg.mpr ht))
    ⟨t₀, ht₀, x₀, hx₀, x, hx, t, by linarith, rfl⟩

private lemma trajTailSup_zero_left {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) :
    trajTailSup g T 0 s = 0 := by
  refine le_antisymm (csSup_le (trajTailSup_nonempty hg2 hT le_rfl) ?_)
    (trajTailSup_nonneg hg2 hK hT le_rfl hs)
  rintro y ⟨t₀, ht₀, x₀, hx₀, x, hx, τ, hτ, rfl⟩
  obtain rfl : x₀ = 0 := norm_le_zero_iff.mp hx₀
  obtain ⟨z, _, huniq⟩ := hasUniqueGlobalForwardSolutions_iff.mp
    hg1.hasUniqueGlobalForwardSolutions t₀ ht₀.1 0
  have hxz := (huniq x hx).trans (huniq _ (isForwardSol_zero_of_satisfiesG2 hg2 ht₀.1)).symm
  have hτ_ge : t₀ ≤ τ := by linarith
  rw [hxz hτ_ge, norm_zero]

private lemma trajTailSup_mono_left {n : ℕ} {g : ℝ → Euc n → Euc n} (hg2 : SatisfiesG2 g)
    (hK : IsKarafyllisGNUAS g) {T r₁ r₂ s : ℝ} (hT : 0 ≤ T) (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂)
    (hs : 0 ≤ s) : trajTailSup g T r₁ s ≤ trajTailSup g T r₂ s :=
  csSup_le_csSup (trajTailSup_bddAbove hK hT (hr₁.trans hrr) hs)
    (trajTailSup_nonempty hg2 hT hr₁)
    (fun _ ⟨t₀, ht₀, x₀, hx₀, x, hx, τ, hτ, hy⟩ ↦
      ⟨t₀, ht₀, x₀, hx₀.trans hrr, x, hx, τ, hτ, hy⟩)

private lemma trajTailSup_anti_right {n : ℕ} {g : ℝ → Euc n → Euc n} (hg2 : SatisfiesG2 g)
    (hK : IsKarafyllisGNUAS g) {T r s₁ s₂ : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (hs₁ : 0 ≤ s₁)
    (_ : s₁ ≤ s₂) : trajTailSup g T r s₂ ≤ trajTailSup g T r s₁ :=
  csSup_le_csSup (trajTailSup_bddAbove hK hT hr hs₁) (trajTailSup_nonempty hg2 hT hr)
    (fun _ ⟨t₀, ht₀, x₀, hx₀, x, hx, τ, hτ, hy⟩ ↦
      ⟨t₀, ht₀, x₀, hx₀, x, hx, τ, by linarith, hy⟩)

private lemma trajTailSup_le_of_lyapunov {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ δ → trajTailSup g T r 0 ≤ η := by
  obtain ⟨δ₀, hδ₀, hstab⟩ := exists_uniform_lyapunov_on_Icc hg1 hg2 hK.isGNUAS hT η hη
  refine ⟨δ₀ / 2, half_pos hδ₀, fun r hr hle ↦ csSup_le (trajTailSup_nonempty hg2 hT hr) ?_⟩
  rintro y ⟨t₀, ht₀, x₀, hx₀, x, hx, τ, hτ, rfl⟩
  exact (hstab t₀ ht₀ x₀ (hx₀.trans_lt (hle.trans_lt (half_lt_self hδ₀))) x hx τ (by linarith)).le

private lemma trajTailSup_eventually_le {n : ℕ} {g : ℝ → Euc n → Euc n} (hg2 : SatisfiesG2 g)
    (hK : IsKarafyllisGNUAS g) {T r η : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) (hη : 0 < η) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ s : ℝ, S ≤ s → trajTailSup g T r s ≤ η := by
  obtain ⟨S, hS, hattr⟩ := (isKarafyllisGNUAS_iff.mp hK).2.2 T hT r hr η hη
  refine ⟨S, hS, fun s hs ↦ csSup_le (trajTailSup_nonempty hg2 hT hr) ?_⟩
  rintro y ⟨t₀, ht₀, x₀, hx₀, x, hx, τ, hτ, rfl⟩
  exact (hattr t₀ ht₀ x₀ hx₀ x hx τ (by linarith)).le

private noncomputable def karafScaleSeq {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) : ℕ → ℝ
  | 0 =>
    let δ₀ := Classical.choose
      (trajTailSup_le_of_lyapunov hg1 hg2 hK (T := 1) zero_le_one zero_lt_one)
    max (1 : ℝ) (1 / δ₀)
  | k + 1 =>
    let δk := Classical.choose (trajTailSup_le_of_lyapunov hg1 hg2 hK
      (T := ((k + 1 : ℕ) : ℝ) + 1) (by positivity)
      (one_div_pos.mpr (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1)))
    max (karafScaleSeq hg1 hg2 hK k + 1) ((((k + 1 : ℕ) : ℝ) + 1) / δk)

private lemma karafScaleSeq_one_le {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) (m : ℕ) :
    1 ≤ karafScaleSeq hg1 hg2 hK m := by
  induction m with
  | zero => exact le_max_left (1 : ℝ) _
  | succ m ih =>
      exact (by linarith : (1 : ℝ) ≤ karafScaleSeq hg1 hg2 hK m + 1).trans (le_max_left _ _)

private lemma karafScaleSeq_spec {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) (k : ℕ) :
    1 ≤ karafScaleSeq hg1 hg2 hK k ∧
      karafScaleSeq hg1 hg2 hK k + 1 ≤ karafScaleSeq hg1 hg2 hK (k + 1) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ ((k : ℝ) + 1) / karafScaleSeq hg1 hg2 hK k →
        trajTailSup g ((k : ℝ) + 1) r 0 ≤ 1 / ((k : ℝ) + 1) := by
  have h1 := karafScaleSeq_one_le hg1 hg2 hK
  refine ⟨h1 k, le_max_left _ _, fun r hr hle ↦ ?_⟩
  cases k with
  | zero =>
    let ex := trajTailSup_le_of_lyapunov hg1 hg2 hK (T := 1) zero_le_one zero_lt_one
    have hδ := Classical.choose_spec ex
    have hc : 1 / Classical.choose ex ≤ karafScaleSeq hg1 hg2 hK 0 := le_max_right _ _
    have h1' : (1 : ℝ) / karafScaleSeq hg1 hg2 hK 0 ≤ Classical.choose ex :=
      (div_le_iff₀ (zero_lt_one.trans_le (h1 0))).mpr
        (by rw [mul_comm]; exact (div_le_iff₀ hδ.1).mp hc)
    simpa using hδ.2 r hr ((by simpa using hle : r ≤ 1 / karafScaleSeq hg1 hg2 hK 0).trans h1')
  | succ m =>
    let ex := trajTailSup_le_of_lyapunov hg1 hg2 hK
      (T := ((m + 1 : ℕ) : ℝ) + 1) (by positivity)
      (one_div_pos.mpr (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1))
    have hδ := Classical.choose_spec ex
    have hc : (((m + 1 : ℕ) : ℝ) + 1) / Classical.choose ex ≤
        karafScaleSeq hg1 hg2 hK (m + 1) := le_max_right _ _
    have h1' : (((m + 1 : ℕ) : ℝ) + 1) / karafScaleSeq hg1 hg2 hK (m + 1) ≤
        Classical.choose ex :=
      (div_le_iff₀ (zero_lt_one.trans_le (h1 (m + 1)))).mpr
        (by rw [mul_comm]; exact (div_le_iff₀ hδ.1).mp hc)
    exact hδ.2 r hr (hle.trans h1')

private lemma karafScaleSeq_monotone {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) :
    Monotone (karafScaleSeq hg1 hg2 hK) :=
  monotone_nat_of_le_succ fun k ↦ by linarith [(karafScaleSeq_spec hg1 hg2 hK k).2.1]

private noncomputable def karafSup {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) (u s : ℝ) : ℝ :=
  ⨆ k : ℕ, trajTailSup g ((k : ℝ) + 1) (u / karafScaleSeq hg1 hg2 hK k) s

private lemma karafSup_bddAbove {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    BddAbove (Set.range fun k : ℕ ↦
      trajTailSup g ((k : ℝ) + 1) (u / karafScaleSeq hg1 hg2 hK k) s) := by
  let N : ℕ := ⌊u⌋₊
  let finSet : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦
    trajTailSup g ((k : ℝ) + 1) (u / karafScaleSeq hg1 hg2 hK k) s
  have hfin_ne : finSet.Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos N))⟩
  refine ⟨max 1 (finSet.max' hfin_ne), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ N
  · exact (Finset.le_max' finSet _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))).trans
      (le_max_right _ _)
  · have hu_le : u ≤ (k : ℝ) + 1 := by
      have h1 : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
      have h2 : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hk)
      push_cast at h2; linarith
    have hck_pos : 0 < karafScaleSeq hg1 hg2 hK k :=
      zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1
    have hanti := trajTailSup_anti_right hg2 hK (T := (k : ℝ) + 1) (by positivity)
      (div_nonneg hu hck_pos.le) le_rfl hs
    have htail := (karafScaleSeq_spec hg1 hg2 hK k).2.2 (u / karafScaleSeq hg1 hg2 hK k)
      (div_nonneg hu hck_pos.le) (div_le_div_of_nonneg_right hu_le hck_pos.le)
    have hfrac : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (hanti.trans (htail.trans hfrac)).trans (le_max_left _ _)

private lemma karafSup_nonneg {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    0 ≤ karafSup hg1 hg2 hK u s := by
  have hc0 : 0 < karafScaleSeq hg1 hg2 hK 0 :=
    zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK 0).1
  have h0 : 0 ≤ trajTailSup g ((0 : ℕ) + 1) (u / karafScaleSeq hg1 hg2 hK 0) s := by
    simpa using trajTailSup_nonneg hg2 hK zero_le_one (div_nonneg hu hc0.le) hs
  exact h0.trans (le_ciSup (karafSup_bddAbove hg1 hg2 hK hu hs) 0)

private lemma karafSup_zero_left {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {s : ℝ} (hs : 0 ≤ s) :
    karafSup hg1 hg2 hK 0 s = 0 := by
  refine le_antisymm (ciSup_le fun k ↦ ?_) (karafSup_nonneg hg1 hg2 hK le_rfl hs)
  simp only [zero_div, trajTailSup_zero_left hg1 hg2 hK (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hs,
    le_refl]

private lemma karafSup_monotoneOn_left {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (fun u ↦ karafSup hg1 hg2 hK u s) (Ici 0) := fun u₁ hu₁ u₂ hu₂ huu ↦
  ciSup_mono (karafSup_bddAbove hg1 hg2 hK hu₂ hs) fun k ↦ by
    have hck : 0 < karafScaleSeq hg1 hg2 hK k :=
      zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1
    exact trajTailSup_mono_left hg2 hK (by positivity) (div_nonneg hu₁ hck.le)
      (div_le_div_of_nonneg_right huu hck.le) hs

private lemma karafSup_antitoneOn_right {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {u : ℝ} (hu : 0 ≤ u) :
    AntitoneOn (fun s ↦ karafSup hg1 hg2 hK u s) (Ici 0) := fun s₁ hs₁ s₂ hs₂ hss ↦
  ciSup_mono (karafSup_bddAbove hg1 hg2 hK hu hs₁) fun k ↦ by
    have hck : 0 < karafScaleSeq hg1 hg2 hK k :=
      zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1
    exact trajTailSup_anti_right hg2 hK (by positivity) (div_nonneg hu hck.le) hs₁ hss

private lemma karafSup_small_left {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ δ → karafSup hg1 hg2 hK u 0 ≤ ε := by
  obtain ⟨K, hK_lt⟩ := exists_nat_gt (1 / ε)
  have hK_bound : 1 / ((K : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀' hε).mp hK_lt]
  choose δf hδf using fun k : Fin K ↦ trajTailSup_le_of_lyapunov hg1 hg2 hK
    (T := ((k : ℕ) : ℝ) + 1) (by positivity) hε
  let finDeltas : Finset ℝ := insert 1 (Finset.univ.image fun k : Fin K ↦
    δf k * karafScaleSeq hg1 hg2 hK k)
  have hδ_pos : 0 < finDeltas.min' (Finset.insert_nonempty _ _) := by
    rw [Finset.lt_min'_iff]
    rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hx_img with ⟨k, _, rfl⟩
      exact mul_pos (hδf k).1 (zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1)
  refine ⟨finDeltas.min' (Finset.insert_nonempty _ _), hδ_pos, fun u hu hle ↦ ciSup_le fun k ↦ ?_⟩
  have hck : 0 < karafScaleSeq hg1 hg2 hK k :=
    zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1
  by_cases hk : k < K
  · let kf : Fin K := ⟨k, hk⟩
    have hle_kf : u ≤ δf kf * karafScaleSeq hg1 hg2 hK k :=
      hle.trans (Finset.min'_le finDeltas _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ kf))))
    exact (hδf kf).2 (u / karafScaleSeq hg1 hg2 hK k) (div_nonneg hu hck.le)
      ((div_le_iff₀ hck).mpr hle_kf)
  · have hKk : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hk
      linarith
    have hu_le : u ≤ (k : ℝ) + 1 := by
      have hu1 : u ≤ 1 := hle.trans (Finset.min'_le finDeltas 1 (Finset.mem_insert_self _ _))
      linarith [(Nat.cast_nonneg (α := ℝ) k)]
    exact ((karafScaleSeq_spec hg1 hg2 hK k).2.2 (u / karafScaleSeq hg1 hg2 hK k)
      (div_nonneg hu hck.le) (div_le_div_of_nonneg_right hu_le hck.le)).trans
      ((div_le_div_of_nonneg_left zero_le_one (by positivity) hKk).trans hK_bound)

private lemma karafSup_tendsto_right {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun s ↦ karafSup hg1 hg2 hK u s) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
  let K : ℕ := max K₀ ⌊u⌋₊
  have hK_bound : 1 / ((K : ℝ) + 1) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 < ε * (K₀ : ℝ) := (div_lt_iff₀' hε).mp hK₀
    have h2 : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left K₀ ⌊u⌋₊
    nlinarith
  choose Sf hSf using fun k : Fin K ↦
    let hck : 0 < karafScaleSeq hg1 hg2 hK k :=
      zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1
    trajTailSup_eventually_le hg2 hK (T := ((k : ℕ) : ℝ) + 1) (by positivity)
      (div_nonneg hu hck.le) (half_pos hε)
  let finS : Finset ℝ := insert 0 (Finset.univ.image Sf)
  refine ⟨finS.max' (Finset.insert_nonempty _ _), fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (Finset.le_max' finS 0 (Finset.mem_insert_self _ _)).trans hs
  have hle_half : karafSup hg1 hg2 hK u s ≤ ε / 2 := ciSup_le fun k ↦ by
    have hck : 0 < karafScaleSeq hg1 hg2 hK k :=
      zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1
    by_cases hk : k < K
    · let kf : Fin K := ⟨k, hk⟩
      exact (hSf kf).2 s ((Finset.le_max' finS (Sf kf)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ kf)))).trans hs)
    · have hKk : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hk
        linarith
      have hu_le : u ≤ (k : ℝ) + 1 := by
        have hfl : (⌊u⌋₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right K₀ ⌊u⌋₊
        linarith [Nat.lt_floor_add_one u]
      have hanti := trajTailSup_anti_right hg2 hK (T := (k : ℝ) + 1) (by positivity)
        (div_nonneg hu hck.le) le_rfl hs0
      have htail := (karafScaleSeq_spec hg1 hg2 hK k).2.2 (u / karafScaleSeq hg1 hg2 hK k)
        (div_nonneg hu hck.le) (div_le_div_of_nonneg_right hu_le hck.le)
      exact hanti.trans (htail.trans
        ((div_le_div_of_nonneg_left zero_le_one (by positivity) hKk).trans hK_bound))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (karafSup_nonneg hg1 hg2 hK hu hs0)]
  linarith

private noncomputable def karafBeta {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) (r s : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (max r 0 * (1 + τ)) (max s 0)) +
    max r 0 * Real.exp (-max s 0)

private lemma karafSup_scaled_intervalIntegrable {n : ℕ} {g : ℝ → Euc n → Euc n}
    (hg1 : SatisfiesG1 g) (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    IntervalIntegrable (fun τ : ℝ ↦ karafSup hg1 hg2 hK (r * (1 + τ)) s) volume 0 1 := by
  refine MonotoneOn.intervalIntegrable fun τ₁ hτ₁ τ₂ hτ₂ hτ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hτ₁ hτ₂
  exact karafSup_monotoneOn_left hg1 hg2 hK hs
    (mul_nonneg hr (by linarith [hτ₁.1])) (mul_nonneg hr (by linarith [hτ₂.1]))
    (mul_le_mul_of_nonneg_left (by linarith) hr)

private lemma karafBeta_isClassKL {n : ℕ} {g : ℝ → Euc n → Euc n} (hg1 : SatisfiesG1 g)
    (hg2 : SatisfiesG2 g) (hK : IsKarafyllisGNUAS g) :
    ODE.IsClassKL (karafBeta hg1 hg2 hK) := by
  rw [ODE.isClassKL_iff]
  refine ⟨fun s hs ↦ ⟨?_, ?_, ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
  · intro r₀ hr₀
    rcases (mem_Ici.mp hr₀).eq_or_lt with rfl | hr₀_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hsmall⟩ := karafSup_small_left hg1 hg2 hK (by linarith : 0 < ε / 3)
      refine ⟨min (δ / 2) (ε / 3), lt_min (half_pos hδ) (by linarith), fun r hr hdist ↦ ?_⟩
      have hr0 : 0 ≤ r := mem_Ici.mp hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0] at hdist
      have hβ0 : karafBeta hg1 hg2 hK 0 s = 0 := by
        simp [karafBeta, max_eq_left hs, karafSup_zero_left hg1 hg2 hK hs]
      have hβr : karafBeta hg1 hg2 hK r s =
          (∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (r * (1 + τ)) s) + r * Real.exp (-s) := by
        simp [karafBeta, max_eq_left hr0, max_eq_left hs]
      have hint_le : (∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (r * (1 + τ)) s) ≤ ε / 3 := by
        calc (∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (r * (1 + τ)) s)
          _ ≤ ∫ _ in (0 : ℝ)..1, (ε / 3) :=
              intervalIntegral.integral_mono_on zero_le_one
                (karafSup_scaled_intervalIntegrable hg1 hg2 hK hr0 hs) intervalIntegrable_const
                fun τ hτ ↦ by
                  have hτ0 : 0 ≤ r * (1 + τ) := mul_nonneg hr0 (by linarith [hτ.1])
                  have hanti : karafSup hg1 hg2 hK (r * (1 + τ)) s ≤
                      karafSup hg1 hg2 hK (r * (1 + τ)) 0 :=
                    karafSup_antitoneOn_right hg1 hg2 hK hτ0 le_rfl hs hs
                  have hmono : karafSup hg1 hg2 hK (r * (1 + τ)) 0 ≤
                      karafSup hg1 hg2 hK (2 * r) 0 :=
                    karafSup_monotoneOn_left hg1 hg2 hK le_rfl hτ0 (mem_Ici.mpr (by linarith))
                      (by nlinarith [hτ.2, hr0])
                  exact (hanti.trans hmono).trans
                    (hsmall (2 * r) (by linarith) (by linarith [hdist.trans_le (min_le_left _ _)]))
          _ = ε / 3 := by simp
      have hnonneg : 0 ≤ karafBeta hg1 hg2 hK r s := by
        rw [hβr]
        refine add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
          karafSup_nonneg hg1 hg2 hK (mul_nonneg hr0 (by linarith [hτ.1])) hs)
          (mul_nonneg hr0 (Real.exp_nonneg _))
      have hexp1 : r * Real.exp (-s) ≤ r := by
        simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hr0
      rw [hβ0, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hβr]
      linarith [hdist.trans_le (min_le_right _ _)]
    · have hmono_u : MonotoneOn (fun u ↦ karafSup hg1 hg2 hK u s) (uIcc 0 (4 * r₀)) := by
        rw [uIcc_of_le (by linarith)]
        exact (karafSup_monotoneOn_left hg1 hg2 hK hs).mono Icc_subset_Ici_self
      have hint_u := hmono_u.intervalIntegrable (μ := volume)
      have hint_uIcc :
          IntegrableOn (fun u ↦ karafSup hg1 hg2 hK u s) (uIcc 0 (4 * r₀)) volume := by
        rw [uIcc_of_le (by linarith)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hint_u
      have hprim := intervalIntegral.continuousOn_primitive_interval hint_uIcc
      rw [uIcc_of_le (by linarith)] at hprim
      let F : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, karafSup hg1 hg2 hK v s
      let G : ℝ → ℝ := fun r ↦ r⁻¹ * (F (2 * r) - F r) + r * Real.exp (-s)
      let I : Set ℝ := Icc (r₀ / 2) (2 * r₀)
      have hG_cont : ContinuousWithinAt G I r₀ := by
        have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) I r₀ :=
          (hprim (2 * r₀) ⟨by linarith, by linarith⟩).comp
            (continuous_const.mul continuous_id).continuousWithinAt
            (fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
        have hF1 : ContinuousWithinAt F I r₀ :=
          (hprim r₀ ⟨by linarith, by linarith⟩).mono
            (fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
        exact ((continuousWithinAt_id.inv₀ hr₀_pos.ne').mul (hF2.sub hF1)).add
          (continuousWithinAt_id.mul continuousWithinAt_const)
      have hEq : EqOn (fun r ↦ karafBeta hg1 hg2 hK r s) G I := fun r hr ↦ by
        have hr_pos : 0 < r := by linarith [hr.1]
        have hlin : (fun τ : ℝ ↦ karafSup hg1 hg2 hK (r * (1 + τ)) s) =
            fun τ : ℝ ↦ karafSup hg1 hg2 hK (r * τ + r) s := by ext τ; ring_nf
        have hchg : (∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (r * (1 + τ)) s) =
            r⁻¹ * (F (2 * r) - F r) := by
          rw [hlin, intervalIntegral.integral_comp_mul_add
            (fun u ↦ karafSup hg1 hg2 hK u s) hr_pos.ne' r]
          have h0r : r * 0 + r = r := by ring
          have h1r : r * 1 + r = 2 * r := by ring
          rw [h0r, h1r, smul_eq_mul]; congr 1
          have h0r_int :
              IntervalIntegrable (fun u ↦ karafSup hg1 hg2 hK u s) volume 0 r :=
            hint_u.mono_set (by
              rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 4 * r₀), uIcc_of_le hr_pos.le]
              exact Icc_subset_Icc_right (by linarith [hr.2]))
          have hr2_int :
              IntervalIntegrable (fun u ↦ karafSup hg1 hg2 hK u s) volume r (2 * r) :=
            hint_u.mono_set (by
              rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 4 * r₀),
                uIcc_of_le (by linarith : r ≤ 2 * r)]
              exact Icc_subset_Icc hr_pos.le (by linarith [hr.2]))
          have hadj := intervalIntegral.integral_add_adjacent_intervals h0r_int hr2_int
          dsimp only [F]; linarith
        dsimp only [karafBeta, G]
        rw [max_eq_left hr_pos.le, max_eq_left hs, hchg]
      have hmem_nhds : I ∈ 𝓝[Ici 0] r₀ := nhdsWithin_le_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self)
      exact (hG_cont.congr hEq (hEq ⟨by linarith, by linarith⟩)).mono_of_mem_nhdsWithin hmem_nhds
  · simp [karafBeta, max_eq_left hs, karafSup_zero_left hg1 hg2 hK hs]
  · intro r₁ hr₁ r₂ hr₂ hrr
    simp only [karafBeta, max_eq_left hr₁, max_eq_left hr₂, max_eq_left hs]
    have hint_le := intervalIntegral.integral_mono_on zero_le_one
      (karafSup_scaled_intervalIntegrable hg1 hg2 hK hr₁ hs)
      (karafSup_scaled_intervalIntegrable hg1 hg2 hK hr₂ hs)
      fun τ hτ ↦ karafSup_monotoneOn_left hg1 hg2 hK hs
        (mul_nonneg hr₁ (by linarith [hτ.1])) (mul_nonneg hr₂ (by linarith [hτ.1]))
        (mul_le_mul_of_nonneg_right hrr.le (by linarith [hτ.1]))
    have hexp_lt : r₁ * Real.exp (-s) < r₂ * Real.exp (-s) :=
      mul_lt_mul_of_pos_right hrr (Real.exp_pos _)
    linarith
  · intro s₁ hs₁ s₂ hs₂ hss
    simp only [karafBeta, max_eq_left hr, max_eq_left hs₁, max_eq_left hs₂]
    have hint_le := intervalIntegral.integral_mono_on zero_le_one
      (karafSup_scaled_intervalIntegrable hg1 hg2 hK hr hs₂)
      (karafSup_scaled_intervalIntegrable hg1 hg2 hK hr hs₁)
      fun τ hτ ↦ karafSup_antitoneOn_right hg1 hg2 hK
        (mul_nonneg hr (by linarith [hτ.1])) hs₁ hs₂ hss
    have hexp_le : r * Real.exp (-s₂) ≤ r * Real.exp (-s₁) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hr
    linarith
  · have hlim1 : Tendsto (fun s ↦ karafSup hg1 hg2 hK (2 * r) s) atTop (𝓝 0) :=
      karafSup_tendsto_right hg1 hg2 hK (by linarith)
    have hlim2 : Tendsto (fun s ↦ r * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul r
    have hsum := hlim1.add hlim2; rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ ?_) ?_ hsum
    · dsimp only [karafBeta]; rw [max_eq_left hr]
      exact add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
        karafSup_nonneg hg1 hg2 hK (mul_nonneg hr (by linarith [hτ.1])) (le_max_right _ _))
        (mul_nonneg hr (Real.exp_nonneg _))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      dsimp only [karafBeta]; rw [max_eq_left hr, max_eq_left hs]
      have hint_le : (∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (r * (1 + τ)) s) ≤
          karafSup hg1 hg2 hK (2 * r) s := by
        calc (∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (r * (1 + τ)) s)
          _ ≤ ∫ _ in (0 : ℝ)..1, karafSup hg1 hg2 hK (2 * r) s :=
              intervalIntegral.integral_mono_on zero_le_one
                (karafSup_scaled_intervalIntegrable hg1 hg2 hK hr hs) intervalIntegrable_const
                fun τ hτ ↦ karafSup_monotoneOn_left hg1 hg2 hK hs
                  (mul_nonneg hr (by linarith [hτ.1])) (mem_Ici.mpr (by linarith))
                  (by nlinarith [hτ.2, hr])
          _ = karafSup hg1 hg2 hK (2 * r) s := by simp
      linarith

end KarafyllisConverseHelpers

/-- **Full Equivalence in Proposition 1 (`\label{karaf}`, Karafyllis–Tsinias Prop. 2.5)**:
assuming `(G1)` and `(G2)`, a system is `IsKarafyllisGNUAS` if and only if there exist
`β` (`ODE.IsClassKL β`) and `θ` (`IsClassN θ`) such that every forward solution satisfies
`‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀)` for all `t ≥ t₀ ≥ 0`. -/
theorem isKarafyllisGNUAS_iff_kl_bound {n : ℕ} {g : ℝ → Euc n → Euc n}
    (hg1 : SatisfiesG1 g) (hg2 : SatisfiesG2 g) :
    IsKarafyllisGNUAS g ↔ ∃ β : ℝ → ℝ → ℝ, ∃ θ : ℝ → ℝ, ODE.IsClassKL β ∧ IsClassN θ ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
        IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀) := by
  refine ⟨fun hK ↦ ?_, fun ⟨β, θ, hβ, hθ, hbnd⟩ ↦ isKarafyllisGNUAS_of_kl_bound hβ hθ hbnd⟩
  let θ : ℝ → ℝ := fun t₀ ↦ karafScaleSeq hg1 hg2 hK ⌊max t₀ 0⌋₊
  have hθ : IsClassN θ := isClassN_iff.mpr ⟨fun t₀ _ ↦
    zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK _).1,
    fun t₁ _ t₂ _ h12 ↦ karafScaleSeq_monotone hg1 hg2 hK
      (Nat.floor_mono (max_le_max_right 0 h12))⟩
  refine ⟨karafBeta hg1 hg2 hK, θ, karafBeta_isClassKL hg1 hg2 hK, hθ, ?_⟩
  intro t₀ ht₀ x₀ x hx t ht
  let k : ℕ := ⌊t₀⌋₊
  have hθ_eq : θ t₀ = karafScaleSeq hg1 hg2 hK k := by dsimp only [θ]; rw [max_eq_left ht₀]
  let u : ℝ := θ t₀ * ‖x₀‖
  let s : ℝ := t - t₀
  have hck_pos : 0 < karafScaleSeq hg1 hg2 hK k :=
    zero_lt_one.trans_le (karafScaleSeq_spec hg1 hg2 hK k).1
  have hu : 0 ≤ u := mul_nonneg (hθ_eq ▸ hck_pos.le) (norm_nonneg x₀)
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hx₀_eq : ‖x₀‖ = u / karafScaleSeq hg1 hg2 hK k := by
    dsimp only [u]; rw [hθ_eq, mul_div_cancel_left₀ _ hck_pos.ne']
  have hstep1 : ‖x t‖ ≤ trajTailSup g ((k : ℝ) + 1) (u / karafScaleSeq hg1 hg2 hK k) s := by
    rw [← hx₀_eq]
    exact norm_le_trajTailSup hK (by positivity) (norm_nonneg x₀)
      ⟨ht₀, (Nat.lt_floor_add_one t₀).le⟩ le_rfl hx ht
  have hstep2 : trajTailSup g ((k : ℝ) + 1) (u / karafScaleSeq hg1 hg2 hK k) s ≤
      karafSup hg1 hg2 hK u s := le_ciSup (karafSup_bddAbove hg1 hg2 hK hu hs) k
  have hstep3 : karafSup hg1 hg2 hK u s ≤ karafBeta hg1 hg2 hK u s := by
    dsimp only [karafBeta]; rw [max_eq_left hu, max_eq_left hs]
    have hint : karafSup hg1 hg2 hK u s ≤
        ∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (u * (1 + τ)) s := by
      calc karafSup hg1 hg2 hK u s
        _ = ∫ _ in (0 : ℝ)..1, karafSup hg1 hg2 hK u s := by simp
        _ ≤ ∫ τ in (0 : ℝ)..1, karafSup hg1 hg2 hK (u * (1 + τ)) s :=
            intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
              (karafSup_scaled_intervalIntegrable hg1 hg2 hK hu hs)
              fun τ hτ ↦ karafSup_monotoneOn_left hg1 hg2 hK hs hu
                (mul_nonneg hu (by linarith [hτ.1])) (by nlinarith [hτ.1])
    linarith [mul_nonneg hu (Real.exp_nonneg (-s))]
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Sufficiency in Proposition 1 (`\label{karaf}`) under literal `IsPaperClassKL`**: assuming
`(G1)` and `(G2)`, a bound `‖x(t)‖ ≤ β(θ(t₀) ‖x₀‖, t - t₀)` with `IsPaperClassKL β` and
`IsClassN θ` implies `IsKarafyllisGNUAS g`. Even without continuity of `β(·, 0)` at `0`, uniform
attractivity from `closedBall 0 1` yields a finite horizon `S ≥ 0`, and Grönwall comparison with
the zero equilibrium on `[t₀, t₀ + S]` establishes Lyapunov stability at each `t₀ ≥ 0`. -/
theorem isKarafyllisGNUAS_of_paper_kl_bound {n : ℕ} {g : ℝ → Euc n → Euc n} {β : ℝ → ℝ → ℝ}
    {θ : ℝ → ℝ} (hg1 : SatisfiesG1 g) (hg2 : SatisfiesG2 g) (hβ : IsPaperClassKL β)
    (hθ : IsClassN θ)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀)) :
    IsKarafyllisGNUAS g := by
  rw [isPaperClassKL_iff] at hβ
  rw [isClassN_iff] at hθ
  have hβ_nonneg : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ β r s := fun r s hr hs ↦ by
    have h0 := (hβ.1 s hs).1
    have hm := (hβ.1 s hs).2 le_rfl hr hr
    linarith
  have hattr : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsForwardSol g t₀ x₀ x → Tendsto x atTop (𝓝 0) := by
    intro t₀ ht₀ x₀ x hx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : 0 ≤ θ t₀ * ‖x₀‖ := mul_nonneg (hθ.1 t₀ ht₀).le (norm_nonneg x₀)
    have hshift : Tendsto (fun t : ℝ ↦ β (θ t₀ * ‖x₀‖) (t - t₀)) atTop (𝓝 0) :=
      (hβ.2 _ h0).2.comp (tendsto_id.atTop_add tendsto_const_nhds)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hshift
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hbnd t₀ ht₀ x₀ x hx t ht
  have hunif_bdd : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ t₀ ∈ Icc 0 T,
      ∀ x₀ : Euc n, ‖x₀‖ ≤ R → ∀ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x →
        ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ M := by
    intro T hT R hr
    have hθT : 0 ≤ θ T := (hθ.1 T hT).le
    refine ⟨β (θ T * R) 0, hβ_nonneg _ _ (mul_nonneg hθT hr) le_rfl,
      fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hr1 : θ t₀ * ‖x₀‖ ≤ θ T * R :=
      mul_le_mul (hθ.2 ht₀.1 hT ht₀.2) hx₀ (norm_nonneg x₀) hθT
    have h1 := (hβ.1 (t - t₀) (sub_nonneg.mpr ht)).2
      (mul_nonneg (hθ.1 t₀ ht₀.1).le (norm_nonneg x₀)) (mul_nonneg hθT hr) hr1
    have h2 := (hβ.2 (θ T * R) (mul_nonneg hθT hr)).1
      le_rfl (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
    exact ((hbnd t₀ ht₀.1 x₀ x hx t ht).trans h1).trans h2
  have hunif_attr : ∀ T : ℝ, 0 ≤ T → ∀ R : ℝ, 0 ≤ R → ∀ η : ℝ, 0 < η →
      ∃ S : ℝ, 0 ≤ S ∧ ∀ t₀ ∈ Icc 0 T, ∀ x₀ : Euc n, ‖x₀‖ ≤ R →
        ∀ x : ℝ → Euc n, IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ + S ≤ t → ‖x t‖ < η := by
    intro T hT R hr η hη
    have hθT : 0 ≤ θ T := (hθ.1 T hT).le
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp (hβ.2 (θ T * R) (mul_nonneg hθT hr)).2 η hη
    refine ⟨max S₀ 0, le_max_right S₀ 0, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦ ?_⟩
    have hs : 0 ≤ t - t₀ := by linarith [le_max_right S₀ 0]
    have hsS : S₀ ≤ t - t₀ := by linarith [le_max_left S₀ 0]
    have hr1 : θ t₀ * ‖x₀‖ ≤ θ T * R :=
      mul_le_mul (hθ.2 ht₀.1 hT ht₀.2) hx₀ (norm_nonneg x₀) hθT
    have h1 := (hβ.1 (t - t₀) hs).2
      (mul_nonneg (hθ.1 t₀ ht₀.1).le (norm_nonneg x₀)) (mul_nonneg hθT hr) hr1
    have h2 := hS₀ (t - t₀) hsS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ_nonneg _ _ (mul_nonneg hθT hr) hs)] at h2
    exact ((hbnd t₀ ht₀.1 x₀ x hx t (by linarith)).trans h1).trans_lt h2
  refine isKarafyllisGNUAS_iff.mpr ⟨isGNUAS_iff.mpr ⟨?_, hattr⟩, hunif_bdd, hunif_attr⟩
  intro t₀ ht₀ η hη
  obtain ⟨S, hS, hS_attr⟩ := hunif_attr t₀ ht₀ 1 zero_le_one η hη
  have hg1' := satisfiesG1_iff.mp hg1
  have hK_comp : IsCompact (Icc t₀ (t₀ + S) ×ˢ Metric.closedBall (0 : Euc n) 1) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn
    (hg1'.2.2.1.mono (prod_mono (fun _ hu ↦ ht₀.trans hu.1) (subset_univ _)))
  let L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right L₀ 0
  let Klip : ℝ≥0 := Real.toNNReal L
  have hlip : ∀ u ∈ Icc t₀ (t₀ + S), LipschitzOnWith Klip (g u) (Metric.closedBall 0 1) :=
    fun u hu ↦ by
      have hdiff : Differentiable ℝ (g u) :=
        (hg1'.2.1 u (ht₀.trans hu.1)).differentiable one_ne_zero
      refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hdiff.differentiableAt)
        (fun z hz ↦ ?_) (convex_closedBall 0 1)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL_nonneg]
      exact (hL₀ (u, z) ⟨hu, hz⟩).trans (le_max_left L₀ 0)
  let r₁ : ℝ := min η 1
  have hr₁_pos : 0 < r₁ := lt_min hη zero_lt_one
  have hr₁_le1 : r₁ ≤ 1 := min_le_right _ _
  have hr₁_le_η : r₁ ≤ η := min_le_left _ _
  have hexp_le1 : Real.exp (-L * S) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL_nonneg) hS)
  refine ⟨r₁ * Real.exp (-L * S), mul_pos hr₁_pos (Real.exp_pos _),
    fun x₀ hx₀ x hx t ht ↦ ?_⟩
  have hshort : ∀ s ∈ Icc t₀ (t₀ + S), ‖x s‖ < r₁ := by
    intro s hs; by_contra hnot
    let exitSet : Set ℝ := {u ∈ Icc t₀ (t₀ + S) | r₁ ≤ ‖x u‖}
    have hexit_closed : IsClosed exitSet :=
      (hx.continuousOn.mono Icc_subset_Ici_self).norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have htstar_mem : sInf exitSet ∈ exitSet :=
      hexit_closed.csInf_mem ⟨s, hs, not_lt.mp hnot⟩ ⟨t₀, fun _ hu ↦ hu.1.1⟩
    set tstar := sInf exitSet
    have hx0_lt : ‖x₀‖ < r₁ :=
      hx₀.trans_le ((mul_le_mul_of_nonneg_left hexp_le1 hr₁_pos.le).trans_eq (mul_one r₁))
    have ht₀_lt : t₀ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by
      have hmem := htstar_mem.2
      rw [← h, hx.initial] at hmem; linarith
    have hbefore : ∀ u ∈ Ico t₀ tstar, x u ∈ Metric.closedBall (0 : Euc n) 1 := fun u hu ↦ by
      have hu_not : u ∉ exitSet := notMem_of_lt_csInf hu.2 ⟨t₀, fun _ hv ↦ hv.1.1⟩
      have hult : ‖x u‖ < r₁ := by_contra fun hge ↦
        hu_not ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hult.le.trans hr₁_le1
    have hdist := dist_le_of_trajectories_ODE_of_mem (v := g) (δ := ‖x₀‖)
      (s := fun _ ↦ Metric.closedBall 0 1)
      (fun u hu ↦ hlip u ⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩)
      (hx.continuousOn.mono Icc_subset_Ici_self)
      (fun u hu ↦ (hx.hasDerivWithinAt hu.1).mono (Ici_subset_Ici.mpr hu.1))
      hbefore continuousOn_const
      (fun u hu ↦ (isForwardSol_zero_of_satisfiesG2 hg2 ht₀).hasDerivWithinAt hu.1
        |>.mono (Ici_subset_Ici.mpr hu.1))
      (fun _ _ ↦ Metric.mem_closedBall_self zero_le_one)
      (by simp [hx.initial]) tstar ⟨ht₀_lt.le, le_rfl⟩
    simp only [dist_zero_right] at hdist
    have hKlip : (Klip : ℝ) = L := Real.coe_toNNReal L hL_nonneg
    change ‖x tstar‖ ≤ ‖x₀‖ * Real.exp ((Klip : ℝ) * (tstar - t₀)) at hdist
    rw [hKlip] at hdist
    have hexp_le : Real.exp (L * (tstar - t₀)) ≤ Real.exp (L * S) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [htstar_mem.1.2]) hL_nonneg)
    have hcontr : ‖x tstar‖ < r₁ := by
      calc ‖x tstar‖ ≤ ‖x₀‖ * Real.exp (L * (tstar - t₀)) := hdist
        _ ≤ ‖x₀‖ * Real.exp (L * S) := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg x₀)
        _ < (r₁ * Real.exp (-L * S)) * Real.exp (L * S) :=
            mul_lt_mul_of_pos_right hx₀ (Real.exp_pos _)
        _ = r₁ := by rw [mul_assoc, ← Real.exp_add]; simp
    linarith [htstar_mem.2]
  by_cases htS : t ≤ t₀ + S
  · exact (hshort t ⟨ht, htS⟩).trans_le hr₁_le_η
  · have hx₀_le1 : ‖x₀‖ ≤ 1 :=
      (hx₀.le.trans ((mul_le_mul_of_nonneg_left hexp_le1 hr₁_pos.le).trans_eq (mul_one r₁))).trans
        hr₁_le1
    exact hS_attr t₀ ⟨ht₀, le_rfl⟩ x₀ hx₀_le1 x hx t (not_le.mp htS).le

/-- **Sufficiency in Proposition 1 (`\label{karaf}`) under literal `IsPaperClassKL` for
`IsGNUAS`**: assuming `(G1)` and `(G2)`, a `(\mathcal{KL}, \mathcal{N})` bound with
`IsPaperClassKL β` and `IsClassN θ` implies global nonuniform asymptotic stability (`IsGNUAS`). -/
theorem isGNUAS_of_paper_kl_bound {n : ℕ} {g : ℝ → Euc n → Euc n} {β : ℝ → ℝ → ℝ}
    {θ : ℝ → ℝ} (hg1 : SatisfiesG1 g) (hg2 : SatisfiesG2 g) (hβ : IsPaperClassKL β)
    (hθ : IsClassN θ)
    (hbnd : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
      IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀)) :
    IsGNUAS g :=
  (isKarafyllisGNUAS_of_paper_kl_bound hg1 hg2 hβ hθ hbnd).isGNUAS

/-- **Full Equivalence in Proposition 1 (`\label{karaf}`) under literal `IsPaperClassKL`**:
assuming `(G1)` and `(G2)`, `IsKarafyllisGNUAS g` holds if and only if there exist `β`
(`IsPaperClassKL β`) and `θ` (`IsClassN θ`) bounding every forward solution by
`‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀)`. -/
theorem isKarafyllisGNUAS_iff_paper_kl_bound {n : ℕ} {g : ℝ → Euc n → Euc n}
    (hg1 : SatisfiesG1 g) (hg2 : SatisfiesG2 g) :
    IsKarafyllisGNUAS g ↔ ∃ β : ℝ → ℝ → ℝ, ∃ θ : ℝ → ℝ, IsPaperClassKL β ∧ IsClassN θ ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc n, ∀ x : ℝ → Euc n,
        IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀) := by
  refine ⟨fun hK ↦ ?_, fun ⟨β, θ, hβ, hθ, hbnd⟩ ↦
    isKarafyllisGNUAS_of_paper_kl_bound hg1 hg2 hβ hθ hbnd⟩
  obtain ⟨β, θ, hβ, hθ, hbnd⟩ := (isKarafyllisGNUAS_iff_kl_bound hg1 hg2).mp hK
  exact ⟨β, θ, isPaperClassKL_of_isClassKL hβ, hθ, hbnd⟩

end KarafyllisProposition

end Papers.arxiv_2108_06416
