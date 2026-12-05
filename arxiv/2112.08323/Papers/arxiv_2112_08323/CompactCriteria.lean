module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2112_08323.Operators

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Sequential Compactness Criterion and Compact Operators into $\mathbb{T}_{\sigma_2,\infty}$

This module formalizes the sequential pointwise-convergence compactness criterion and the
characterizations of compact weighted composition and multiplication operators into
$\mathbb{T}_{\sigma_2,\infty}$ from Section 5 of P. Muthukumar,
Ajay K. Sharma, and Vivek Kumar, *Weighted composition operators between weighted Hardy spaces on
rooted trees* (`arXiv:2112.08323v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_08323.IsCompactHardyOp`: compactness predicate for a linear operator
  $\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$ via `IsCompactOperator`.
* `Papers.arxiv_2112_08323.comap_dist_atTop_eq_cofinite`: equivalence of the radial infinity
  filter `Filter.comap (T.dist o) atTop` with `Filter.cofinite`.
* `Papers.arxiv_2112_08323.isCompactOperator_weightedComp_iff_tendsto_zero`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_iff_tendsto_zero`: sequential
  pointwise-convergence compactness criterion for $W_{\psi,\varphi}$ across all
  $0 < p, q \le \infty$.
* `Papers.arxiv_2112_08323.isCompactOperator_of_quasiOpNorm_tendsto`: closure of compact
  operators between $\mathbb{T}_{\sigma,p}$ spaces under operator quasi-norm convergence.
* `Papers.arxiv_2112_08323.isCompactOperator_weightedComp_top_top_iff`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_top_top_iff`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_mul_top_top_iff`: compactness of
  $W_{\psi,\varphi}, M_\psi : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$.
* `Papers.arxiv_2112_08323.isCompactOperator_weightedComp_to_top_iff`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_to_top_iff`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_mul_to_top_iff`: compactness of
  $W_{\psi,\varphi}, M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ for
  $0 < p < \infty$.

## Source correspondence

* `main.tex`,  (lines 865–1028), including
   (lines 874–879) and  (lines 947–955).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_08323

/-! ### Compact operator predicate and radial infinity filter -/

section CompactSetup

variable {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree) (o : V)
  (σ₁ : V → ℝ) (hσ₁ : IsWeight σ₁) (p : ℝ≥0∞)
  (σ₂ : V → ℝ) (hσ₂ : IsWeight σ₂) (q : ℝ≥0∞)

/-- Predicate stating that a linear map $L : (V \to \mathbb{C}) \toₗ[\mathbb{C}] (V \to \mathbb{C})$
defines a compact continuous linear operator $\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$.
-/
def IsCompactHardyOp (L : (V → ℂ) →ₗ[ℂ] (V → ℂ)) : Prop :=
  ∃ W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q,
    (∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ⇑(W f) = L ⇑f) ∧ IsCompactOperator W

theorem isCompactHardyOp_def (L : (V → ℂ) →ₗ[ℂ] (V → ℂ)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L =
      (∃ W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q,
        (∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p, ⇑(W f) = L ⇑f) ∧ IsCompactOperator W) := by
  rfl

variable {T hT o σ₁ hσ₁ p σ₂ hσ₂ q}

theorem IsCompactHardyOp.isBoundedHardyOp {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)}
    (h : IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L := by
  rcases h with ⟨W, hW, _⟩
  rw [isBoundedHardyOp_def]
  exact ⟨W, hW⟩

@[simp]
theorem isCompactHardyOp_iff_of_isBounded {L : (V → ℂ) →ₗ[ℂ] (V → ℂ)}
    (h : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q L ↔ IsCompactOperator h.clm := by
  constructor
  · rintro ⟨W, hW, hWc⟩
    rwa [← h.clm_unique hW]
  · intro hc
    exact ⟨h.clm, h.coe_clm_apply, hc⟩

end CompactSetup

/-- On a locally finite tree, the radial limit filter `|y| → ∞` (`Filter.comap (T.dist o) atTop`)
equals `Filter.cofinite`. -/
theorem comap_dist_atTop_eq_cofinite {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) :
    Filter.comap (T.dist o) atTop = Filter.cofinite := by
  refine le_antisymm ?_ ?_
  · rw [Filter.le_cofinite_iff_compl_singleton_mem]
    intro y
    refine Filter.mem_comap.mpr ⟨Set.Ici (T.dist o y + 1), Filter.Ici_mem_atTop _, ?_⟩
    intro x hx hxy
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_singleton_iff] at hx hxy
    subst hxy
    omega
  · intro s hs
    obtain ⟨N, hN, hNs⟩ := Filter.mem_comap.mp hs
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hN
    refine Filter.mem_cofinite.mpr ((finite_dist_lt hT o M).subset fun x hx ↦ ?_)
    change T.dist o x < M
    by_contra hle
    exact hx (hNs (hM _ (Nat.le_of_not_lt hle)))

/-! ### Sequential compactness criterion and operator-limit closure -/

private theorem tendsto_eval_of_tendsto {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞} (hp : 0 < p)
    {u : ℕ → WeightedTreeHardy T hT o σ hσ p} {w : WeightedTreeHardy T hT o σ hσ p}
    (hu : Tendsto u atTop (𝓝 w)) (x : V) :
    Tendsto (fun n ↦ u n x) atTop (𝓝 (w x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero hp] at hu
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  let Cx : ℝ := (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ x
  have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
  have hc_pos : 0 < (levelCard T o (T.dist o x) : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
  have hCx : 0 < Cx := div_pos (Real.rpow_pos_of_pos hc_pos _) (hσ.pos x)
  obtain ⟨N, hN⟩ := hu (ε / Cx) (div_pos hε hCx)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _)] at hdist
  rw [dist_eq_norm, ← sub_apply]
  calc
    ‖(u n - w) x‖ ≤ Cx * ‖u n - w‖ := norm_apply_le hp (u n - w) x
    _ < Cx * (ε / Cx) := mul_lt_mul_of_pos_left hdist hCx
    _ = ε := mul_div_cancel₀ ε hCx.ne'

private theorem tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun j : ℕ ↦ ∑ x ∈ s, f x j) atTop (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem exists_strictMono_subseq_of_frequently {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ n ≥ N, P n) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ k : ℕ, P (m k) := by
  have hstep : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ P k := fun n ↦ by
    obtain ⟨k, hk, hPk⟩ := h (n + 1)
    exact ⟨k, Nat.lt_of_succ_le hk, hPk⟩
  choose next hnext_lt hnext_P using hstep
  let m : ℕ → ℕ := Nat.rec (Classical.choose (h 0)) fun _ prev ↦ next prev
  refine ⟨m, strictMono_nat_of_lt_succ fun k ↦ hnext_lt (m k), fun k ↦ ?_⟩
  cases k with
  | zero => exact (Classical.choose_spec (h 0)).2
  | succ k => exact hnext_P (m k)

/-- For $0 < p, q \le \infty$, a bounded weighted composition
operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$ is compact if
and only if $\|W_{\psi,\varphi}(u_n)\|_{\sigma_2,q} \to 0$ for every bounded sequence $\{u_n\}$
in $\mathbb{T}_{\sigma_1,p}$ converging to $0$ pointwise on $V$. -/
theorem isCompactOperator_weightedComp_iff_tendsto_zero {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {q : ℝ≥0∞} (hq : 0 < q)
    {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (weightedCompMap ψ φ)) :
    IsCompactOperator hW.clm ↔
      ∀ u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p,
        (∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) →
        (∀ x : V, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) →
        Tendsto (fun n ↦ ‖hW.clm (u n)‖) atTop (𝓝 0) := by
  constructor
  · intro hcomp u ⟨B, hB⟩ hpt
    rcases hcomp with ⟨K, hK, hK_pre⟩
    obtain ⟨δ, hδ, hsub⟩ :=
      ((nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₁) (hσ := hσ₁) hp).mem_iff).mp
        hK_pre
    let B' : ℝ := max B 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    let c₀ : ℝ := δ / (2 * B')
    have hc₀ : 0 < c₀ := div_pos hδ (mul_pos zero_lt_two hB')
    let c : ℂ := (c₀ : ℂ)
    have hc_mem : ∀ n : ℕ, hW.clm (c • u n) ∈ K := by
      intro n
      apply hsub
      change ‖c • u n‖ < δ
      rw [norm_smul' hp, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
      calc
        c₀ * ‖u n‖ ≤ c₀ * B' := mul_le_mul_of_nonneg_left ((hB n).trans (le_max_left _ _)) hc₀.le
        _ = δ / 2 := by dsimp [c₀]; field_simp [hB'.ne']
        _ < δ := half_lt_self hδ
    by_contra hnot
    have hnot' : ∃ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ε ≤ ‖hW.clm (u n)‖ := by
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      refine ⟨ε, hε, fun N ↦ ?_⟩
      obtain ⟨n, hn, hge⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _)] at hge
      exact ⟨n, hn, hge⟩
    obtain ⟨ε, hε, hfreq⟩ := hnot'
    obtain ⟨m, hm_mono, hm_ge⟩ := exists_strictMono_subseq_of_frequently hfreq
    obtain ⟨w, _, τ, hτ_mono, hτ_lim⟩ :=
      hK.isSeqCompact (fun k ↦ hc_mem (m k))
    have hpt_w : ∀ x : V, w x = 0 := by
      intro x
      have h1 : Tendsto (fun k ↦ hW.clm (c • u (m (τ k))) x) atTop (𝓝 (w x)) :=
        tendsto_eval_of_tendsto hq hτ_lim x
      have h2 : Tendsto (fun k ↦ hW.clm (c • u (m (τ k))) x) atTop (𝓝 0) := by
        have h_eq : (fun k ↦ hW.clm (c • u (m (τ k))) x) =
            fun k ↦ c * (ψ x * u (m (τ k)) (φ x)) := by
          ext k
          rw [hW.clm_apply, weightedCompMap_apply, coe_smul, Pi.smul_apply, smul_eq_mul,
            mul_left_comm]
        rw [h_eq]
        have hu_sub : Tendsto (fun k ↦ u (m (τ k)) (φ x)) atTop (𝓝 0) :=
          (hpt (φ x)).comp (hm_mono.comp hτ_mono).tendsto_atTop
        simpa [mul_zero] using (hu_sub.const_mul (ψ x)).const_mul c
      exact tendsto_nhds_unique h1 h2
    have hw0 : w = 0 := by ext x; exact hpt_w x
    rw [hw0, tendsto_iff_norm_sub_tendsto_zero hq] at hτ_lim
    simp only [sub_zero, Function.comp_apply] at hτ_lim
    rw [Metric.tendsto_atTop] at hτ_lim
    obtain ⟨K₀, hK₀⟩ := hτ_lim (c₀ * ε) (mul_pos hc₀ hε)
    have hlt := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _), map_smul, norm_smul' hq,
      Complex.norm_real, Real.norm_of_nonneg hc₀.le] at hlt
    have hge : c₀ * ε ≤ c₀ * ‖hW.clm (u (m (τ K₀)))‖ :=
      mul_le_mul_of_nonneg_left (hm_ge (τ K₀)) hc₀.le
    exact hlt.not_ge hge
  · intro hseq
    let B₁ : Set (WeightedTreeHardy T hT o σ₁ hσ₁ p) := {f | ‖f‖ ≤ 1}
    have hB₁ : B₁ ∈ 𝓝 (0 : WeightedTreeHardy T hT o σ₁ hσ₁ p) :=
      Filter.mem_of_superset
        ((nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₁) (hσ := hσ₁)
          hp).mem_of_mem zero_lt_one)
        (fun _ (hf : ‖_‖ < 1) ↦ hf.le)
    refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact hW.clm).mpr
      ⟨B₁, hB₁, hW.clm '' B₁, ?_, Subset.rfl⟩
    rw [isCompact_iff_isSeqCompact]
    intro y hy
    choose f hf_mem hf_eq using hy
    let _ : Countable V := countable_vertices hT
    let R : V → ℝ := fun x ↦ (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ₁ x
    let Y := ∀ x : V, Metric.closedBall (0 : ℂ) (R x)
    let F : ℕ → Y := fun k x ↦ ⟨f k x, by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_mem : x ∈ levelSphere T o (T.dist o x) := (mem_levelSphere hT o _).mpr rfl
      have hc_nn : 0 ≤ (levelCard T o (T.dist o x) : ℝ) := by positivity
      have hR_nn : 0 ≤ R x := div_nonneg (Real.rpow_nonneg hc_nn _) (hσ₁.nonneg x)
      calc
        ‖f k x‖ ≤ R x * ‖f k‖ := norm_apply_le hp (f k) x
        _ ≤ R x * 1 := mul_le_mul_of_nonneg_left (hf_mem k) hR_nn
        _ = R x := mul_one _⟩
    obtain ⟨g₀, φ_seq, hφ_mono, hF_tend⟩ := CompactSpace.tendsto_subseq F
    let g : V → ℂ := fun x ↦ (g₀ x).1
    have hpt_conv : ∀ x : V, Tendsto (fun k ↦ f (φ_seq k) x) atTop (𝓝 (g x)) := fun x ↦
      continuous_subtype_val.continuousAt.tendsto.comp
        ((continuous_apply x).continuousAt.tendsto.comp hF_tend)
    have hg_mem_norm : MemWeightedTreeHardy T o σ₁ p g ∧ hardyNorm T o σ₁ p g ≤ 1 := by
      rcases eq_or_ne p ∞ with rfl | hp_top
      · have hpt_le : ∀ x : V, σ₁ x * ‖g x‖ ≤ 1 := by
          intro x
          have htend : Tendsto (fun k ↦ σ₁ x * ‖f (φ_seq k) x‖) atTop (𝓝 (σ₁ x * ‖g x‖)) :=
            (hpt_conv x).norm.const_mul (σ₁ x)
          refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
          exact (mul_norm_apply_le_norm_top (f (φ_seq k)) x).trans (hf_mem (φ_seq k))
        refine ⟨(memWeightedTreeHardy_top_iff T o σ₁).mpr
          ⟨1, by rintro _ ⟨x, rfl⟩; exact hpt_le x⟩, ?_⟩
        have : Nonempty V := hT.connected.nonempty
        rw [hardyNorm_top]
        exact ciSup_le hpt_le
      · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
        have hmean_le : ∀ n : ℕ, levelMean T o σ₁ p.toReal n g ≤ 1 := by
          intro n
          have hcont : Tendsto (fun k ↦ levelMean T o σ₁ p.toReal n (f (φ_seq k))) atTop
              (𝓝 (levelMean T o σ₁ p.toReal n g)) := by
            simp_rw [levelMean_def]
            refine Tendsto.rpow_const ?_ (Or.inr (by positivity))
            refine Tendsto.const_mul _ (tendsto_sum_atTop (levelSphere T o n) fun x _ ↦ ?_)
            exact ((hpt_conv x).norm.rpow_const (Or.inr hpr.le)).const_mul _
          refine le_of_tendsto hcont (Eventually.of_forall fun k ↦ ?_)
          exact (levelMean_le_norm hp.ne' hp_top (f (φ_seq k)) n).trans (hf_mem (φ_seq k))
        refine ⟨(memWeightedTreeHardy_iff_bddAbove T o σ₁ hp.ne' hp_top).mpr
          ⟨1, by rintro _ ⟨n, rfl⟩; exact hmean_le n⟩, ?_⟩
        rw [hardyNorm_of_ne_zero_of_ne_top T o σ₁ hp.ne' hp_top]
        exact ciSup_le hmean_le
    let G : WeightedTreeHardy T hT o σ₁ hσ₁ p := ⟨g, hg_mem_norm.1⟩
    have hG_mem : G ∈ B₁ := hg_mem_norm.2
    let u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p := fun k ↦ f (φ_seq k) - G
    have hu_bdd : ∃ B : ℝ, ∀ k : ℕ, ‖u k‖ ≤ B := by
      rcases le_or_gt 1 p with hp1 | hp1
      · refine ⟨2, fun k ↦ ?_⟩
        calc
          ‖u k‖ = ‖f (φ_seq k) + -G‖ := by dsimp [u]; rw [sub_eq_add_neg]
          _ ≤ ‖f (φ_seq k)‖ + ‖-G‖ := norm_add_le_of_one_le hp1 _ _
          _ = ‖f (φ_seq k)‖ + ‖G‖ := by rw [norm_neg']
          _ ≤ 1 + 1 := add_le_add (hf_mem (φ_seq k)) hG_mem
          _ = 2 := by norm_num
      · have hp_top : p ≠ ∞ := (hp1.trans ENNReal.one_lt_top).ne
        have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
        refine ⟨(2 : ℝ) ^ (1 / p.toReal), fun k ↦ ?_⟩
        have hrpow : ‖u k‖ ^ p.toReal ≤ 2 := by
          calc
            ‖u k‖ ^ p.toReal = ‖f (φ_seq k) + -G‖ ^ p.toReal := by dsimp [u]; rw [sub_eq_add_neg]
            _ ≤ ‖f (φ_seq k)‖ ^ p.toReal + ‖-G‖ ^ p.toReal :=
              norm_rpow_add_le_of_le_one hp.ne' hp1.le _ _
            _ = ‖f (φ_seq k)‖ ^ p.toReal + ‖G‖ ^ p.toReal := by rw [norm_neg']
            _ ≤ (1 : ℝ) ^ p.toReal + (1 : ℝ) ^ p.toReal :=
              add_le_add
                (Real.rpow_le_rpow (norm_nonneg' _) (hf_mem (φ_seq k)) hpr.le)
                (Real.rpow_le_rpow (norm_nonneg' _) hG_mem hpr.le)
            _ = 2 := by norm_num
        have hlhs_nn : 0 ≤ ‖u k‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg' _) _
        calc
          ‖u k‖ = (‖u k‖ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (norm_nonneg' _), mul_one_div_cancel hpr.ne', Real.rpow_one]
          _ ≤ (2 : ℝ) ^ (1 / p.toReal) := Real.rpow_le_rpow hlhs_nn hrpow (by positivity)
    have hu_pt : ∀ x : V, Tendsto (fun k ↦ u k x) atTop (𝓝 0) := fun x ↦ by
      simpa [u, G] using (hpt_conv x).sub_const (g x)
    have hu_norm_tend := hseq u hu_bdd hu_pt
    have hy_sub_tend : Tendsto (y ∘ φ_seq) atTop (𝓝 (hW.clm G)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero hq]
      simpa [u, map_sub, hf_eq] using hu_norm_tend
    exact ⟨hW.clm G, ⟨G, hG_mem, rfl⟩, φ_seq, hφ_mono, hy_sub_tend⟩

private theorem isBoundedHardyOp_weightedComp_of_mapsTo_of_seq {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {q : ℝ≥0∞} (hq : 0 < q)
    {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ q (weightedCompMap ψ φ ⇑f))
    (hseq : ∀ u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p,
      (∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) →
      (∀ x : V, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) →
      Tendsto (fun n ↦ hardyNorm T o σ₂ q (weightedCompMap ψ φ ⇑(u n))) atTop (𝓝 0)) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (weightedCompMap ψ φ) := by
  let L₀ : WeightedTreeHardy T hT o σ₁ hσ₁ p →ₗ[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q :=
    { toFun := fun f ↦ ⟨weightedCompMap ψ φ ⇑f, hmaps f⟩
      map_add' := fun f g ↦ DFunLike.coe_injective (by simp)
      map_smul' := fun c f ↦ DFunLike.coe_injective (by simp) }
  rw [isBoundedHardyOp_iff_exists_bound hp hq]
  refine ⟨hmaps, ?_⟩
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ g : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      ((n : ℝ) + 1) ^ 2 * ‖g‖ < ‖L₀ g‖ := fun n ↦ hnot (((n : ℝ) + 1) ^ 2) (by positivity)
  choose g hg using hex
  have hgn_pos : ∀ n : ℕ, 0 < ‖g n‖ := by
    intro n
    by_contra hle
    have h0 : ‖g n‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg' (g n))
    have hgn0 : g n = 0 := (norm_eq_zero_iff' (g n)).mp h0
    have hlt := hg n
    simp only [hgn0, map_zero, norm_zero', mul_zero, lt_self_iff_false] at hlt
  let c : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 1) * ‖g n‖)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦
    div_pos zero_lt_one (mul_pos (by positivity) (hgn_pos n))
  let u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p := fun n ↦ ((c n : ℝ) : ℂ) • g n
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 / ((n : ℝ) + 1) := by
    intro n
    rw [norm_smul' hp, Complex.norm_real, Real.norm_of_nonneg (hc_pos n).le]
    dsimp [c]
    field_simp [(hgn_pos n).ne']
  have hu_bdd : ∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B :=
    ⟨1, fun n ↦ by rw [hu_norm n]; exact (div_le_one (by positivity)).mpr (by linarith)⟩
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero hp, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sub_zero, hu_norm n, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn_pos)]
    have hgt : 1 / ε < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _))
  have hu_pt : ∀ x : V, Tendsto (fun n ↦ u n x) atTop (𝓝 0) :=
    fun x ↦ tendsto_eval_of_tendsto hp hu_tend x
  have hlim := hseq u hu_bdd hu_pt
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
  have hlt := hN N le_rfl
  have heq : hardyNorm T o σ₂ q (weightedCompMap ψ φ ⇑(u N)) = ‖L₀ (u N)‖ := by rfl
  rw [heq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _)] at hlt
  have hge : (1 : ℝ) < ‖L₀ (u N)‖ := by
    have hn_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmul : c N * (((N : ℝ) + 1) ^ 2 * ‖g N‖) = (N : ℝ) + 1 := by
      dsimp [c]
      field_simp [(hgn_pos N).ne', hn_pos.ne']
    calc
      (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
      _ = c N * (((N : ℝ) + 1) ^ 2 * ‖g N‖) := hmul.symm
      _ < c N * ‖L₀ (g N)‖ := mul_lt_mul_of_pos_left (hg N) (hc_pos N)
      _ = ‖L₀ (u N)‖ := by
        dsimp only [u]
        rw [L₀.map_smul, norm_smul' hq, Complex.norm_real, Real.norm_of_nonneg (hc_pos N).le]
  linarith

/-- For $0 < p, q \le \infty$, a weighted composition map $W_{\psi,\varphi}$ mapping
$\mathbb{T}_{\sigma_1,p}$ into $\mathbb{T}_{\sigma_2,q}$ defines a compact operator if and only if
$\|W_{\psi,\varphi}(u_n)\|_{\sigma_2,q} \to 0$ for every bounded sequence $\{u_n\}$ in
$\mathbb{T}_{\sigma_1,p}$ converging to $0$ pointwise on $V$. -/
theorem isCompactHardyOp_weightedComp_iff_tendsto_zero {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {q : ℝ≥0∞} (hq : 0 < q)
    {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ q (weightedCompMap ψ φ ⇑f)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (weightedCompMap ψ φ) ↔
      ∀ u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p,
        (∃ B : ℝ, ∀ n : ℕ, ‖u n‖ ≤ B) →
        (∀ x : V, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) →
        Tendsto (fun n ↦ hardyNorm T o σ₂ q (weightedCompMap ψ φ ⇑(u n))) atTop (𝓝 0) := by
  constructor
  · intro hc
    have hW := hc.isBoundedHardyOp
    rw [isCompactHardyOp_iff_of_isBounded hW,
      isCompactOperator_weightedComp_iff_tendsto_zero hp hq hW] at hc
    intro u hu_bdd hu_pt
    refine (hc u hu_bdd hu_pt).congr fun n ↦ ?_
    rw [norm_def, hW.coe_clm_apply]
  · intro hseq
    have hW := isBoundedHardyOp_weightedComp_of_mapsTo_of_seq (hσ₂ := hσ₂) hp hq hmaps hseq
    rw [isCompactHardyOp_iff_of_isBounded hW,
      isCompactOperator_weightedComp_iff_tendsto_zero hp hq hW]
    intro u hu_bdd hu_pt
    refine (hseq u hu_bdd hu_pt).congr fun n ↦ ?_
    rw [norm_def, hW.coe_clm_apply]

/-- A continuous linear operator between discrete weighted Hardy spaces ($0 < p, q \le \infty$) that
is the limit in `quasiOpNorm` of compact operators is itself compact. -/
theorem isCompactOperator_of_quasiOpNorm_tendsto {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {q : ℝ≥0∞} (hq : 0 < q)
    {W : WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q}
    {Wn : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p →L[ℂ] WeightedTreeHardy T hT o σ₂ hσ₂ q}
    (hWn : ∀ n : ℕ, IsCompactOperator (Wn n))
    (htend : Tendsto (fun n : ℕ ↦ quasiOpNorm (W - Wn n)) atTop (𝓝 0)) :
    IsCompactOperator W := by
  let _ : CompleteSpace (WeightedTreeHardy T hT o σ₂ hσ₂ q) := completeSpace_of_pos hq
  let B₁ : Set (WeightedTreeHardy T hT o σ₁ hσ₁ p) := {f | ‖f‖ ≤ 1}
  have hB₁ : B₁ ∈ 𝓝 (0 : WeightedTreeHardy T hT o σ₁ hσ₁ p) :=
    Filter.mem_of_superset
      ((nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₁) (hσ := hσ₁) hp).mem_of_mem
        zero_lt_one)
      (fun _ (hf : ‖_‖ < 1) ↦ hf.le)
  have htb : TotallyBounded (W '' B₁) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let δ : ℝ := if 1 ≤ q then ε / 3 else (ε / 3) ^ (1 / q.toReal)
    have hδ : 0 < δ := by
      dsimp [δ]
      split_ifs
      · positivity
      · positivity
    have hdist_le : ∀ g₁ g₂ : WeightedTreeHardy T hT o σ₂ hσ₂ q,
        ‖g₁ - g₂‖ ≤ δ → dist g₁ g₂ ≤ ε / 3 := by
      intro g₁ g₂ hg
      rcases le_or_gt 1 q with hq1 | hq1
      · have hδ_eq : δ = ε / 3 := ite_eq_left_iff.mpr fun h ↦ absurd hq1 h
        rw [dist_eq_norm_of_one_le hq1]
        exact hg.trans_eq hδ_eq
      · have hq_top : q ≠ ∞ := (hq1.trans ENNReal.one_lt_top).ne
        have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
        have hδ_eq : δ = (ε / 3) ^ (1 / q.toReal) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq1)
        rw [dist_eq_norm_rpow_of_lt_one hq.ne' hq1]
        calc
          ‖g₁ - g₂‖ ^ q.toReal ≤ δ ^ q.toReal := Real.rpow_le_rpow (norm_nonneg' _) hg hqr.le
          _ = ε / 3 := by
            rw [hδ_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hqr.ne', Real.rpow_one]
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨n, hn⟩ := htend δ hδ
    have hnorm_diff : quasiOpNorm (W - Wn n) < δ := by
      have h := hn n le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (quasiOpNorm_nonneg _)] at h
    obtain ⟨U, hU, K₀, hK₀, hUK₀⟩ :=
      (isCompactOperator_iff_exists_mem_nhds_image_subset_compact (Wn n)).mp (hWn n)
    obtain ⟨r, hr, hrU⟩ :=
      ((nhds_zero_hasBasis_norm (T := T) (hT := hT) (o := o) (σ := σ₁) (hσ := hσ₁) hp).mem_iff).mp
        hU
    let c : ℂ := ((r / 2 : ℝ) : ℂ)
    have hc_pos : 0 < r / 2 := half_pos hr
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let K₁ : Set (WeightedTreeHardy T hT o σ₂ hσ₂ q) := (fun x ↦ c⁻¹ • x) '' K₀
    have hK₁ : IsCompact K₁ := hK₀.image (continuous_const_smul c⁻¹)
    have hWn_sub : Wn n '' B₁ ⊆ K₁ := by
      rintro _ ⟨f, hf, rfl⟩
      have hcf_mem : c • f ∈ U := by
        apply hrU
        change ‖c • f‖ < r
        rw [norm_smul' hp, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        calc
          (r / 2) * ‖f‖ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hf hc_pos.le
          _ = r / 2 := mul_one _
          _ < r := half_lt_self hr
      have hWn_cf : Wn n (c • f) ∈ K₀ := hUK₀ ⟨c • f, hcf_mem, rfl⟩
      refine ⟨Wn n (c • f), hWn_cf, ?_⟩
      dsimp only
      rw [map_smul, inv_smul_smul₀ hc_ne]
    obtain ⟨t, ht, hK₁_sub⟩ :=
      (Metric.totallyBounded_iff.mp hK₁.totallyBounded) (ε / 3) (by positivity)
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hWnf : Wn n f ∈ ⋃ y ∈ t, Metric.ball y (ε / 3) := hK₁_sub (hWn_sub ⟨f, hf, rfl⟩)
    rw [Set.mem_iUnion₂] at hWnf ⊢
    obtain ⟨y, hy_t, hy_ball⟩ := hWnf
    refine ⟨y, hy_t, ?_⟩
    rw [Metric.mem_ball] at hy_ball ⊢
    have hdiff_norm : ‖W f - Wn n f‖ ≤ δ := by
      change ‖(W - Wn n) f‖ ≤ δ
      calc
        ‖(W - Wn n) f‖ ≤ quasiOpNorm (W - Wn n) * ‖f‖ := le_quasiOpNorm hp hq (W - Wn n) f
        _ ≤ δ * 1 := mul_le_mul hnorm_diff.le hf (norm_nonneg' f) hδ.le
        _ = δ := mul_one δ
    have hdiff_dist : dist (W f) (Wn n f) ≤ ε / 3 := hdist_le (W f) (Wn n f) hdiff_norm
    calc
      dist (W f) y ≤ dist (W f) (Wn n f) + dist (Wn n f) y := dist_triangle _ _ _
      _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hdiff_dist hy_ball
      _ < ε := by linarith
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact W).mpr
    ⟨B₁, hB₁, closure (W '' B₁), ?_, subset_closure⟩
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

/-! ### Compact operators into $\mathbb{T}_{\sigma_2,\infty}$ -/

/-- Epsilon-radius characterization of radial convergence to $0$ as $|y| \to \infty$ for a
nonnegative function on a rooted graph. -/
theorem tendsto_zero_comap_dist_iff {V : Type*} (T : SimpleGraph V)
    (o : V) {g : V → ℝ} (hg : ∀ y : V, 0 ≤ g y) :
    Tendsto g (Filter.comap (T.dist o) atTop) (𝓝 0) ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ y : V, M ≤ T.dist o y → g y < ε := by
  constructor
  · intro ht ε hε
    obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp (ht (Metric.ball_mem_nhds 0 hε))
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hU
    refine ⟨M, fun y hy ↦ ?_⟩
    have hy_ball : g y ∈ Metric.ball (0 : ℝ) ε := hsub (hM _ hy)
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hg y)] at hy_ball
  · intro h
    rw [(Metric.nhds_basis_ball (x := (0 : ℝ))).tendsto_right_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine Filter.mem_comap.mpr ⟨Set.Ici M, Filter.Ici_mem_atTop M, fun y hy ↦ ?_⟩
    change g y ∈ Metric.ball (0 : ℝ) ε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hg y)]
    exact hM y hy

private theorem eventually_all_finset {ι α : Type*} {l : Filter ι} {p : α → ι → Prop}
    (s : Finset α) (hs : ∀ x ∈ s, ∀ᶠ n in l, p x n) :
    ∀ᶠ n in l, ∀ x ∈ s, p x n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    filter_upwards [hs a (Finset.mem_insert_self a t),
      ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)] with n ha ht x hx
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact ha
    · exact ht x hxt

private theorem weightedComp_to_top_fiber_le {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞} (hp : 0 < p)
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) (x : V) :
    σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) ≤
      quasiOpNorm hW.clm := by
  let fx := normalizedPoint T hT o σ₁ hσ₁ p (φ x)
  have hpos := hσ₁.pos (φ x)
  have hc_nn : 0 ≤ (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by positivity
  have hval : σ₂ x * ‖hW.clm fx x‖ =
      σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by
    rw [hW.clm_apply, weightedCompMap_apply, normalizedPoint_apply_self, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc_nn hpos.le)]
    ring
  calc
    σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)
      = σ₂ x * ‖hW.clm fx x‖ := hval.symm
    _ ≤ ‖hW.clm fx‖ := mul_norm_apply_le_norm_top (hW.clm fx) x
    _ ≤ quasiOpNorm hW.clm * ‖fx‖ := le_quasiOpNorm hp ENNReal.zero_lt_top hW.clm fx
    _ = quasiOpNorm hW.clm := by rw [norm_normalizedPoint T hT o σ₁ hσ₁ hp (φ x), mul_one]

/-- For a bounded operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to
\mathbb{T}_{\sigma_2,\infty}$ ($0 < p \le \infty$), each fiber family over $\varphi^{-1}(y)$ is
bounded above by $\|W_{\psi,\varphi}\|$. -/
theorem bddAbove_fiber_to_top {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree}
    {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞} (hp : 0 < p)
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) (y : V) :
    BddAbove (Set.range fun x : {x : V // φ x = y} ↦
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) * (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)) :=
  ⟨quasiOpNorm hW.clm, by rintro _ ⟨x, rfl⟩; exact weightedComp_to_top_fiber_le hp hW x.1⟩

/-- For a bounded operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to
\mathbb{T}_{\sigma_2,\infty}$, each fiber family over $\varphi^{-1}(y)$ is bounded above by
$\|W_{\psi,\varphi}\|$. -/
theorem bddAbove_fiber_top_top {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree}
    {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) (y : V) :
    BddAbove (Set.range fun x : {x : V // φ x = y} ↦ σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1)) := by
  simpa using bddAbove_fiber_to_top ENNReal.zero_lt_top hW y

private theorem norm_clm_normalizedPoint_to_top {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞} (hp : 0 < p)
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) (y : V) :
    ‖hW.clm (normalizedPoint T hT o σ₁ hσ₁ p y)‖ =
      ⨆ x : {x : V // φ x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
          (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal) := by
  let fy := normalizedPoint T hT o σ₁ hσ₁ p y
  have hfib_nn : 0 ≤ ⨆ x : {x : V // φ x = y},
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
        (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal) := by
    rcases isEmpty_or_nonempty {x : V // φ x = y} with hemp | ⟨⟨x₀, hx₀⟩⟩
    · simp
    · have h0 : 0 ≤ σ₂ x₀ * ‖ψ x₀‖ / σ₁ (φ x₀) *
          (levelCard T o (T.dist o (φ x₀)) : ℝ) ^ (1 / p.toReal) :=
        mul_nonneg
          (div_nonneg (mul_nonneg (hσ₂.nonneg x₀) (norm_nonneg _)) (hσ₁.nonneg (φ x₀)))
          (by positivity)
      exact h0.trans (le_ciSup (bddAbove_fiber_to_top hp hW y) ⟨x₀, hx₀⟩)
  refine le_antisymm ?_ ?_
  · rw [norm_top_le_iff hfib_nn]
    intro x
    by_cases hφ : φ x = y
    · have hpos := hσ₁.pos (φ x)
      have hc_nn : 0 ≤ (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by positivity
      have hval : σ₂ x * ‖hW.clm fy x‖ =
          σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) := by
        dsimp [fy]
        rw [hW.clm_apply, weightedCompMap_apply, ← hφ, normalizedPoint_apply_self, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc_nn hpos.le)]
        ring
      rw [hval]
      exact le_ciSup (bddAbove_fiber_to_top hp hW y) ⟨x, hφ⟩
    · have h0 : hW.clm fy x = 0 := by
        dsimp [fy]
        rw [hW.clm_apply, weightedCompMap_apply, normalizedPoint_apply_of_ne T hT o σ₁ hσ₁ p hφ,
          mul_zero]
      rw [h0, norm_zero, mul_zero]
      exact hfib_nn
  · rcases isEmpty_or_nonempty {x : V // φ x = y} with hemp | hne
    · simp
    · refine ciSup_le fun ⟨x, hx⟩ ↦ ?_
      have hpos := hσ₁.pos y
      have hc_nn : 0 ≤ (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) := by positivity
      have hval : σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
          (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) =
          σ₂ x * ‖hW.clm fy x‖ := by
        dsimp [fy]
        rw [hW.clm_apply, weightedCompMap_apply, hx, normalizedPoint_apply_self, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc_nn hpos.le)]
        ring
      rw [hval]
      exact mul_norm_apply_le_norm_top (hW.clm fy) x

private theorem isCompactOperator_weightedComp_to_top_iff_aux {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    IsCompactOperator hW.clm ↔
      Tendsto (fun y : V ↦ ⨆ x : {x : V // φ x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
          (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal))
        (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  let g : V → ℝ := fun y ↦ ⨆ x : {x : V // φ x = y},
    σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) * (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)
  have hg_nn : ∀ y : V, 0 ≤ g y := fun y ↦ by
    dsimp [g]
    rw [← norm_clm_normalizedPoint_to_top hp hW y]
    exact norm_nonneg' _
  rw [isCompactOperator_weightedComp_iff_tendsto_zero hp ENNReal.zero_lt_top hW,
    tendsto_zero_comap_dist_iff T o hg_nn]
  constructor
  · intro hseq ε hε
    by_contra hnot
    push Not at hnot
    choose y hy_dist hy_ge using hnot
    let u : ℕ → WeightedTreeHardy T hT o σ₁ hσ₁ p := fun k ↦
      normalizedPoint T hT o σ₁ hσ₁ p (y k)
    have hu_bdd : ∃ B : ℝ, ∀ k : ℕ, ‖u k‖ ≤ B :=
      ⟨1, fun k ↦ (norm_normalizedPoint T hT o σ₁ hσ₁ hp (y k)).le⟩
    have hu_pt : ∀ x : V, Tendsto (fun k ↦ u k x) atTop (𝓝 0) := by
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (T.dist o x)] with k hk
      have hne : x ≠ y k := fun hxy ↦ (hk.trans_le (hy_dist k)).ne (congrArg (T.dist o) hxy)
      exact (normalizedPoint_apply_of_ne T hT o σ₁ hσ₁ p hne).symm
    have hlim := hseq u hu_bdd hu_pt
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _),
      norm_clm_normalizedPoint_to_top hp hW (y N)] at hlt
    exact hlt.not_ge (hy_ge N)
  · intro htail u ⟨B, hB⟩ hpt
    let B' : ℝ := max B 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    let C : ℝ := quasiOpNorm hW.clm + 1
    have hC : 0 < C := by linarith [quasiOpNorm_nonneg hW.clm]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := htail (ε / (2 * B')) (div_pos hε (mul_pos zero_lt_two hB'))
    let S : Finset V := (finite_dist_lt hT o M).toFinset
    have hfin_ev : ∀ y ∈ S, ∀ᶠ n : ℕ in atTop,
        σ₁ y * ‖u n y‖ / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) < ε / (2 * C) := by
      intro y _
      have hy_mem : y ∈ levelSphere T o (T.dist o y) := (mem_levelSphere hT o _).mpr rfl
      have hc_pos : 0 < (levelCard T o (T.dist o y) : ℝ) := by
        rw [levelCard_def]
        exact_mod_cast Finset.card_pos.mpr ⟨y, hy_mem⟩
      have hcr_pos : 0 < (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) :=
        Real.rpow_pos_of_pos hc_pos _
      have htend_y : Tendsto
          (fun n : ℕ ↦ σ₁ y * ‖u n y‖ / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal))
          atTop (𝓝 0) := by
        simpa using (((hpt y).norm.const_mul (σ₁ y)).div_const _)
      have hmem := htend_y (Metric.ball_mem_nhds 0 (div_pos hε (mul_pos zero_lt_two hC)))
      filter_upwards [hmem] with n hn
      change _ ∈ Metric.ball (0 : ℝ) _ at hn
      have hnn : 0 ≤ σ₁ y * ‖u n y‖ / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) :=
        div_nonneg (mul_nonneg (hσ₁.nonneg y) (norm_nonneg _)) hcr_pos.le
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
    have hall_ev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ S,
        σ₁ y * ‖u n y‖ / (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) < ε / (2 * C) :=
      eventually_all_finset S hfin_ev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg' _)]
    have hub : ‖hW.clm (u n)‖ ≤ ε / 2 := by
      rw [norm_top_le_iff (by positivity)]
      intro x
      by_cases hlt : T.dist o (φ x) < M
      · have hφS : φ x ∈ S := (finite_dist_lt hT o M).mem_toFinset.mpr hlt
        have hsmall := (hN n hn (φ x) hφS).le
        have hφ_mem : φ x ∈ levelSphere T o (T.dist o (φ x)) :=
          (mem_levelSphere hT o _).mpr rfl
        have hc_pos : 0 < (levelCard T o (T.dist o (φ x)) : ℝ) := by
          rw [levelCard_def]
          exact_mod_cast Finset.card_pos.mpr ⟨φ x, hφ_mem⟩
        have hcr_pos : 0 < (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) :=
          Real.rpow_pos_of_pos hc_pos _
        have hpos₁ := hσ₁.pos (φ x)
        have hfib_le : σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
            (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) ≤ C :=
          (weightedComp_to_top_fiber_le hp hW x).trans (by dsimp [C]; linarith)
        calc
          σ₂ x * ‖hW.clm (u n) x‖
            = (σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
                (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) *
              (σ₁ (φ x) * ‖u n (φ x)‖ /
                (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) := by
              rw [hW.clm_apply, weightedCompMap_apply, norm_mul]
              field_simp [hpos₁.ne', hcr_pos.ne']
          _ ≤ C * (ε / (2 * C)) :=
              mul_le_mul hfib_le hsmall
                (div_nonneg (mul_nonneg hpos₁.le (norm_nonneg _)) hcr_pos.le) hC.le
          _ = ε / 2 := by field_simp [hC.ne']
      · have hge : M ≤ T.dist o (φ x) := Nat.le_of_not_lt hlt
        have hfib_lt : σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
            (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) ≤ ε / (2 * B') :=
          (le_ciSup (bddAbove_fiber_to_top hp hW (φ x)) ⟨x, rfl⟩).trans (hM (φ x) hge).le
        have hgrow := norm_apply_le hp (u n) (φ x)
        have hun_le : ‖u n‖ ≤ B' := (hB n).trans (le_max_left B 1)
        calc
          σ₂ x * ‖hW.clm (u n) x‖
            = (σ₂ x * ‖ψ x‖) * ‖u n (φ x)‖ := by
              rw [hW.clm_apply, weightedCompMap_apply, norm_mul, mul_assoc]
          _ ≤ (σ₂ x * ‖ψ x‖) *
                ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) / σ₁ (φ x) * ‖u n‖) :=
              mul_le_mul_of_nonneg_left hgrow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _))
          _ = (σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
                (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) * ‖u n‖ := by ring
          _ ≤ (ε / (2 * B')) * B' :=
              mul_le_mul hfib_lt hun_le (norm_nonneg' _) (by positivity)
          _ = ε / 2 := by field_simp [hB'.ne']
    exact hub.trans_lt (half_lt_self hε)

/-- A bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$ is compact if
and only if $\sup_{x \in \varphi^{-1}(y)} \frac{\sigma_2(x) \|\psi(x)\|}{\sigma_1(\varphi(x))} \to
0$ as $|y| \to \infty$. -/
theorem isCompactOperator_weightedComp_top_top_iff {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    IsCompactOperator hW.clm ↔
      Tendsto (fun y : V ↦ ⨆ x : {x : V // φ x = y}, σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1))
        (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  simpa using isCompactOperator_weightedComp_to_top_iff_aux ENNReal.zero_lt_top hW

/-- For $0 < p < \infty$, a bounded weighted composition operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ is compact if and
only if $\sup_{x \in \varphi^{-1}(y)} \frac{\sigma_2(x) \|\psi(x)\|}{\sigma_1(\varphi(x))}
c_{|\varphi(x)|}^{1/p} \to 0$ as $|y| \to \infty$. -/
theorem isCompactOperator_weightedComp_to_top_iff {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ)) :
    IsCompactOperator hW.clm ↔
      Tendsto (fun y : V ↦ ⨆ x : {x : V // φ x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
          (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal))
        (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  let _ := hp_top
  exact isCompactOperator_weightedComp_to_top_iff_aux hp hW

/-- Any nonnegative function on a locally finite rooted tree that converges to $0$ as
$|x| \to \infty$ is bounded above on $V$. -/
theorem bddAbove_of_tendsto_comap_dist {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) {g : V → ℝ} (hg : ∀ x : V, 0 ≤ g x)
    (ht : Tendsto g (Filter.comap (T.dist o) atTop) (𝓝 0)) :
    BddAbove (Set.range g) := by
  obtain ⟨M, hM⟩ := (tendsto_zero_comap_dist_iff T o hg).mp ht 1 zero_lt_one
  have hfin : (g '' {x : V | T.dist o x < M}).Finite := (finite_dist_lt hT o M).image g
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨max B 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hlt : T.dist o x < M
  · exact (hB ⟨x, hlt, rfl⟩).trans (le_max_left B 1)
  · exact (hM x (Nat.le_of_not_lt hlt)).le.trans (le_max_right B 1)

private theorem isBoundedHardyOp_weightedComp_to_top_of_mapsTo_of_tendsto {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ}
    {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞} (hp : 0 < p) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ ∞ (weightedCompMap ψ φ ⇑f))
    (htend : Tendsto (fun y : V ↦ ⨆ x : {x : V // φ x = y},
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
        (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal))
      (Filter.comap (T.dist o) atTop) (𝓝 0)) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ) := by
  have hbdd_fib : ∀ y : V, BddAbove (Set.range fun x : {x : V // φ x = y} ↦
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
        (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)) := by
    intro y
    let fy := normalizedPoint T hT o σ₁ hσ₁ p y
    obtain ⟨B, hB⟩ := (memWeightedTreeHardy_top_iff T o σ₂).mp (hmaps fy)
    refine ⟨B, ?_⟩
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hpos := hσ₁.pos y
    have hc_nn : 0 ≤ (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) := by positivity
    have hval : σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
        (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) =
        σ₂ x * ‖weightedCompMap ψ φ ⇑fy x‖ := by
      dsimp [fy]
      rw [weightedCompMap_apply, hx, normalizedPoint_apply_self, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc_nn hpos.le)]
      ring
    dsimp only
    rw [hval]
    exact hB ⟨x, rfl⟩
  let g : V → ℝ := fun y ↦ ⨆ x : {x : V // φ x = y},
    σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
      (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal)
  have hg_nn : ∀ y : V, 0 ≤ g y := by
    intro y
    dsimp [g]
    rcases isEmpty_or_nonempty {x : V // φ x = y} with _ | ⟨⟨x₀, hx₀⟩⟩
    · simp
    · have h0 : 0 ≤ σ₂ x₀ * ‖ψ x₀‖ / σ₁ (φ x₀) *
          (levelCard T o (T.dist o (φ x₀)) : ℝ) ^ (1 / p.toReal) :=
        mul_nonneg (div_nonneg (mul_nonneg (hσ₂.nonneg x₀) (norm_nonneg _)) (hσ₁.nonneg (φ x₀)))
          (by positivity)
      exact h0.trans (le_ciSup (hbdd_fib y) ⟨x₀, hx₀⟩)
  obtain ⟨M₀, hM₀⟩ := bddAbove_of_tendsto_comap_dist hT o hg_nn htend
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hfib_le_M : ∀ x : V,
      σ₂ x * ‖ψ x‖ / σ₁ (φ x) * (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) ≤ M :=
    fun x ↦ ((le_ciSup (hbdd_fib (φ x)) ⟨x, rfl⟩).trans (hM₀ ⟨φ x, rfl⟩)).trans (le_max_left M₀ 0)
  rw [isBoundedHardyOp_iff_exists_bound hp ENNReal.zero_lt_top]
  refine ⟨hmaps, M, hM_nn, fun f ↦ ?_⟩
  have : Nonempty V := ⟨o⟩
  rw [hardyNorm_top]
  refine ciSup_le fun x ↦ ?_
  have hgrow := norm_apply_le hp f (φ x)
  calc
    σ₂ x * ‖weightedCompMap ψ φ ⇑f x‖
      = (σ₂ x * ‖ψ x‖) * ‖f (φ x)‖ := by rw [weightedCompMap_apply, norm_mul, mul_assoc]
    _ ≤ (σ₂ x * ‖ψ x‖) *
          ((levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal) / σ₁ (φ x) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hgrow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _))
    _ = (σ₂ x * ‖ψ x‖ / σ₁ (φ x) *
          (levelCard T o (T.dist o (φ x)) : ℝ) ^ (1 / p.toReal)) * ‖f‖ := by ring
    _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (hfib_le_M x) (norm_nonneg' f)

/-- A weighted composition map $W_{\psi,\varphi}$ mapping $\mathbb{T}_{\sigma_1,\infty}$ into
$\mathbb{T}_{\sigma_2,\infty}$ defines a compact operator if and only if
$\sup_{x \in \varphi^{-1}(y)} \frac{\sigma_2(x) \|\psi(x)\|}{\sigma_1(\varphi(x))} \to 0$ as
$|y| \to \infty$. -/
theorem isCompactHardyOp_weightedComp_top_top_iff {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ ∞,
      MemWeightedTreeHardy T o σ₂ ∞ (weightedCompMap ψ φ ⇑f)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ φ) ↔
      Tendsto (fun y : V ↦ ⨆ x : {x : V // φ x = y}, σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1))
        (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  constructor
  · intro hc
    have hW := hc.isBoundedHardyOp
    exact (isCompactOperator_weightedComp_top_top_iff hW).mp
      ((isCompactHardyOp_iff_of_isBounded hW).mp hc)
  · intro htend
    have htend' : Tendsto (fun y : V ↦ ⨆ x : {x : V // φ x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
          (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / (∞ : ℝ≥0∞).toReal))
        (Filter.comap (T.dist o) atTop) (𝓝 0) := by
      simpa using htend
    have hW := isBoundedHardyOp_weightedComp_to_top_of_mapsTo_of_tendsto
      (hσ₂ := hσ₂) ENNReal.zero_lt_top hmaps htend'
    rw [isCompactHardyOp_iff_of_isBounded hW, isCompactOperator_weightedComp_top_top_iff hW]
    exact htend

/-- For $0 < p < \infty$, a weighted composition map $W_{\psi,\varphi}$ mapping
$\mathbb{T}_{\sigma_1,p}$ into $\mathbb{T}_{\sigma_2,\infty}$ defines a compact operator if and
only if $\sup_{x \in \varphi^{-1}(y)} \frac{\sigma_2(x) \|\psi(x)\|}{\sigma_1(\varphi(x))}
c_{|\varphi(x)|}^{1/p} \to 0$ as $|y| \to \infty$. -/
theorem isCompactHardyOp_weightedComp_to_top_iff {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} {φ : V → V}
    (hmaps : ∀ f : WeightedTreeHardy T hT o σ₁ hσ₁ p,
      MemWeightedTreeHardy T o σ₂ ∞ (weightedCompMap ψ φ ⇑f)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ φ) ↔
      Tendsto (fun y : V ↦ ⨆ x : {x : V // φ x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ (φ x.1) *
          (levelCard T o (T.dist o (φ x.1)) : ℝ) ^ (1 / p.toReal))
        (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  constructor
  · intro hc
    have hW := hc.isBoundedHardyOp
    exact (isCompactOperator_weightedComp_to_top_iff hp hp_top hW).mp
      ((isCompactHardyOp_iff_of_isBounded hW).mp hc)
  · intro htend
    have hW := isBoundedHardyOp_weightedComp_to_top_of_mapsTo_of_tendsto
      (hσ₂ := hσ₂) hp hmaps htend
    rw [isCompactHardyOp_iff_of_isBounded hW,
      isCompactOperator_weightedComp_to_top_iff hp hp_top hW]
    exact htend

private theorem isBoundedHardyOp_mul_to_top_of_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ}
    (hM : BddAbove (Set.range fun x : V ↦
      σ₂ x / σ₁ x * ‖ψ x‖ * (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal))) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (mulMap ψ) := by
  rw [isBoundedHardyOp_iff_exists_bound hp ENNReal.zero_lt_top]
  let M : ℝ := ⨆ x : V,
    σ₂ x / σ₁ x * ‖ψ x‖ * (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal)
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ σ₂ o / σ₁ o * ‖ψ o‖ * (levelCard T o (T.dist o o) : ℝ) ^ (1 / p.toReal) :=
      mul_nonneg (mul_nonneg (div_nonneg (hσ₂.nonneg o) (hσ₁.nonneg o)) (norm_nonneg _))
        (by positivity)
    exact h0.trans (le_ciSup hM o)
  have hpt : ∀ (f : WeightedTreeHardy T hT o σ₁ hσ₁ p) (x : V),
      σ₂ x * ‖mulMap ψ ⇑f x‖ ≤ M * ‖f‖ := by
    intro f x
    have hgrow := norm_apply_le hp f x
    calc
      σ₂ x * ‖mulMap ψ ⇑f x‖ = (σ₂ x * ‖ψ x‖) * ‖f x‖ := by
        rw [mulMap_apply, norm_mul, mul_assoc]
      _ ≤ (σ₂ x * ‖ψ x‖) *
            ((levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal) / σ₁ x * ‖f‖) :=
        mul_le_mul_of_nonneg_left hgrow (mul_nonneg (hσ₂.nonneg x) (norm_nonneg _))
      _ = (σ₂ x / σ₁ x * ‖ψ x‖ *
            (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal)) * ‖f‖ := by ring
      _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (le_ciSup hM x) (norm_nonneg' f)
  refine ⟨fun f ↦ (memWeightedTreeHardy_top_iff T o σ₂).mpr
    ⟨M * ‖f‖, by rintro _ ⟨x, rfl⟩; exact hpt f x⟩, M, hM_nn, fun f ↦ ?_⟩
  have : Nonempty V := ⟨o⟩
  rw [hardyNorm_top]
  exact ciSup_le (hpt f)

private theorem ciSup_id_fiber {V : Type*} (g : V → ℝ) (y : V) :
    (⨆ x : {x : V // id x = y}, g x.1) = g y := by
  let _ : Unique {x : V // id x = y} :=
    { default := ⟨y, rfl⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext hx }
  exact ciSup_unique (s := fun x : {x : V // id x = y} ↦ g x.1)

/-- The multiplication operator
$M_\psi : \mathbb{T}_{\sigma_1,\infty} \to \mathbb{T}_{\sigma_2,\infty}$ is compact if and only if
$\frac{\sigma_2(x)}{\sigma_1(x)} \|\psi(x)\| \to 0$ as $|x| \to \infty$. -/
theorem isCompactHardyOp_mul_top_top_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂}
    {ψ : V → ℂ} :
    IsCompactHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (mulMap ψ) ↔
      Tendsto (fun x : V ↦ σ₂ x / σ₁ x * ‖ψ x‖) (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  have hfib : (fun y : V ↦ ⨆ x : {x : V // id x = y}, σ₂ x.1 * ‖ψ x.1‖ / σ₁ (id x.1)) =
      fun y : V ↦ σ₂ y / σ₁ y * ‖ψ y‖ := by
    ext y
    change (⨆ x : {x : V // id x = y}, σ₂ x.1 * ‖ψ x.1‖ / σ₁ x.1) = σ₂ y / σ₁ y * ‖ψ y‖
    rw [ciSup_id_fiber (fun z ↦ σ₂ z * ‖ψ z‖ / σ₁ z) y]
    ring
  constructor
  · intro hc
    have hb : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ id) :=
      mulMap_eq_weightedCompMap ψ ▸ hc.isBoundedHardyOp
    have hcomp : IsCompactOperator hb.clm := by
      rwa [← isCompactHardyOp_iff_of_isBounded hb, ← mulMap_eq_weightedCompMap]
    have ht := (isCompactOperator_weightedComp_top_top_iff hb).mp hcomp
    rwa [hfib] at ht
  · intro ht
    have hbdd₀ := bddAbove_of_tendsto_comap_dist hT o
      (fun x ↦ mul_nonneg (div_nonneg (hσ₂.nonneg x) (hσ₁.nonneg x)) (norm_nonneg _)) ht
    have hbdd : BddAbove (Set.range fun x : V ↦
        σ₂ x / σ₁ x * ‖ψ x‖ * (levelCard T o (T.dist o x) : ℝ) ^ (1 / (∞ : ℝ≥0∞).toReal)) := by
      simpa using hbdd₀
    have hb := isBoundedHardyOp_mul_to_top_of_bddAbove (hT := hT) (hσ₁ := hσ₁) (hσ₂ := hσ₂)
      ENNReal.zero_lt_top hbdd
    rw [isCompactHardyOp_iff_of_isBounded hb]
    have hb' : IsBoundedHardyOp T hT o σ₁ hσ₁ ∞ σ₂ hσ₂ ∞ (weightedCompMap ψ id) :=
      mulMap_eq_weightedCompMap ψ ▸ hb
    have heq : hb.clm = hb'.clm :=
      hb'.clm_unique fun f ↦ by rw [hb.coe_clm_apply, mulMap_eq_weightedCompMap]
    rw [heq, isCompactOperator_weightedComp_top_top_iff hb', hfib]
    exact ht

/-- For $0 < p < \infty$, the multiplication operator
$M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,\infty}$ is compact if and only if
$\frac{\sigma_2(x)}{\sigma_1(x)} \|\psi(x)\| c_{|x|}^{1/p} \to 0$ as $|x| \to \infty$. -/
theorem isCompactHardyOp_mul_to_top_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {ψ : V → ℂ} :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (mulMap ψ) ↔
      Tendsto (fun x : V ↦ σ₂ x / σ₁ x * ‖ψ x‖ * (levelCard T o (T.dist o x) : ℝ) ^ (1 / p.toReal))
        (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  have hfib : (fun y : V ↦ ⨆ x : {x : V // id x = y},
      σ₂ x.1 * ‖ψ x.1‖ / σ₁ (id x.1) *
        (levelCard T o (T.dist o (id x.1)) : ℝ) ^ (1 / p.toReal)) =
      fun y : V ↦ σ₂ y / σ₁ y * ‖ψ y‖ * (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) := by
    ext y
    change (⨆ x : {x : V // id x = y},
        σ₂ x.1 * ‖ψ x.1‖ / σ₁ x.1 * (levelCard T o (T.dist o x.1) : ℝ) ^ (1 / p.toReal)) =
      σ₂ y / σ₁ y * ‖ψ y‖ * (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal)
    rw [ciSup_id_fiber
      (fun z ↦ σ₂ z * ‖ψ z‖ / σ₁ z * (levelCard T o (T.dist o z) : ℝ) ^ (1 / p.toReal)) y]
    ring
  constructor
  · intro hc
    have hb : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ id) :=
      mulMap_eq_weightedCompMap ψ ▸ hc.isBoundedHardyOp
    have hcomp : IsCompactOperator hb.clm := by
      rwa [← isCompactHardyOp_iff_of_isBounded hb, ← mulMap_eq_weightedCompMap]
    have ht := (isCompactOperator_weightedComp_to_top_iff hp hp_top hb).mp hcomp
    rwa [hfib] at ht
  · intro ht
    have hbdd := bddAbove_of_tendsto_comap_dist hT o
      (fun x ↦ mul_nonneg (mul_nonneg (div_nonneg (hσ₂.nonneg x) (hσ₁.nonneg x)) (norm_nonneg _))
        (by positivity)) ht
    have hb := isBoundedHardyOp_mul_to_top_of_bddAbove (hT := hT) (hσ₁ := hσ₁) (hσ₂ := hσ₂) hp hbdd
    rw [isCompactHardyOp_iff_of_isBounded hb]
    have hb' : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ ∞ (weightedCompMap ψ id) :=
      mulMap_eq_weightedCompMap ψ ▸ hb
    have heq : hb.clm = hb'.clm :=
      hb'.clm_unique fun f ↦ by rw [hb.coe_clm_apply, mulMap_eq_weightedCompMap]
    rw [heq, isCompactOperator_weightedComp_to_top_iff hp hp_top hb', hfib]
    exact ht


end Papers.arxiv_2112_08323
