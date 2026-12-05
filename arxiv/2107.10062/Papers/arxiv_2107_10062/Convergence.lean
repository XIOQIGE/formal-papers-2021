module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Hieu Thao, Oleg Soloviev, Russell
   Luke, Michel Verhaegen, "Projection methods for high numerical aperture phase retrieval",
   arXiv:2107.10062, https://arxiv.org/abs/2107.10062, DOI:
   https://doi.org/10.1088/1361-6420/ac3322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AlmostAveraged
public import Papers.arxiv_2107_10062.Geometry
public import Papers.arxiv_2107_10062.Projectors

/-!
# High-NA Phase Retrieval: Almost Averagedness and Linear Convergence Analysis

Formalizes Section 6 (``) of `arXiv:2107.10062` under standard Lean
axioms on `Optimization` and `Metric` carriers: operator bridges, averagedness and local almost
averagedness of projectors and $T_{\mathrm{AP}}$, closedness of $\mathrm{Fix}(T_{\mathrm{AP}})$,
subsequential and R-linear convergence, and $(n = 2, m = 2)$ high-NA joint witnesses.

## Main declarations

* `Papers.arxiv_2107_10062.apOp_eq_setValuedComp`, `mem_setValuedFix_apOp_of_mem_inter`,
  `setValuedImage_apOp_subset`: operator bridges for `apOp`.
* `Papers.arxiv_2107_10062.isSetValuedAveragedOn_metricProjSet_omegaZero`,
  `isSetValuedAveragedOn_metricProjSet_prodSetA`, `isSetValuedAveragedOn_metricProjSet_diagSetD`,
  `exists_ball_isAlmostAveragedOn_metricProjSet_omegaDiv`,
  `exists_ball_isAlmostAveragedOn_metricProjSet_prodSetB`,
  `isPointwiseAlmostAveragedAt_comp_highNA`,
  `exists_ball_isAlmostAveragedOn_apOp_prodSetA_prodSetB`: projector and $T_{\mathrm{AP}}$ a.a.
* `Papers.arxiv_2107_10062.isClosed_setValuedFix_apOp_prodSetA_prodSetB`,
  `exists_convergent_subseq_apOp_prodSetA_prodSetB`, `linear_convergence_abstract_repaired`,
  `exists_ball_linear_convergence_abstract_repaired`, `linear_convergence_apOp_inconsistent`,
  `exists_ball_linear_convergence_apOp_inconsistent`,
  `exists_ball_linear_convergence_apOp_consistent`: closedness, subsequential, and R-linear rates.
* `Papers.arxiv_2107_10062.exists_nontrivial_highNA_consistent_convergence`,
  `exists_nontrivial_highNA_inconsistent_convergence`: $(n = 2, m = 2)$ high-NA joint witnesses.

## Source correspondence

`manuscript.tex` (`arXiv:2107.10062`), Section 6
(``, ``, ``,
``, ``, ``,
``, ``,
``, lines 1004--1008, ``).

## Formalization Notes

* `` (lines 972--979) and `` (lines
  983--992): pointwise a.a. at one fixed point does not control iterates near other fixed points
  (`Errata.lean` and `README.md#formalization-notes`); repaired via Luke, Nguyen, and Tam (2018).
-/

public section

open scoped BigOperators InnerProductSpace Matrix Real

namespace Papers.arxiv_2107_10062

open Optimization
open Metric (ball unpSet metricProjSet nearestPointProj infDist)

/-! ### 1. Operator Bridges and Fixed Points of $T_{\mathrm{AP}}$ -/
/-- Agreement between `apOp A B` and `Optimization.setValuedComp` of metric projectors. -/
theorem apOp_eq_setValuedComp {V : Type*} [PseudoMetricSpace V] (A B : Set V) :
    apOp A B = setValuedComp (metricProjSet A) (metricProjSet B) := by
  funext x; ext a; rw [mem_apOp_iff, mem_setValuedComp_iff]
/-- Every intersection point $x \in A \cap B$ is a fixed point of $T_{\mathrm{AP}}[A, B]$. -/
theorem mem_setValuedFix_apOp_of_mem_inter {V : Type*} [PseudoMetricSpace V] {A B : Set V} {x : V}
    (hx : x ∈ A ∩ B) : x ∈ setValuedFix (apOp A B) :=
  mem_setValuedFix_iff.mpr (mem_apOp_iff.mpr
    ⟨x, Metric.self_mem_metricProjSet hx.2, Metric.self_mem_metricProjSet hx.1⟩)
/-- The image of any subset $S$ under $T_{\mathrm{AP}}[A, B] = P_A P_B$ lies inside $A$. -/
theorem setValuedImage_apOp_subset {V : Type*} [PseudoMetricSpace V] (A B S : Set V) :
    setValuedImage (apOp A B) S ⊆ A := fun a ha ↦ by
  rcases mem_setValuedImage_iff.mp ha with ⟨_, -, h⟩; rcases mem_apOp_iff.mp h with ⟨b, -, haA⟩
  exact Metric.metricProjSet_subset A b haA

/-! ### 2. Pointwise Almost Averagedness of High-NA Projectors and $T_{\mathrm{AP}}$ -/

/-- Global $(1/2)$-averagedness of $P_{\Omega_0}$ on $\mathcal{H}$. -/
theorem isSetValuedAveragedOn_metricProjSet_omegaZero {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    IsSetValuedAveragedOn (metricProjSet (omegaZero kX kY kZ)) Set.univ (1 / 2) :=
  isSetValuedAveragedOn_metricProjSet_of_isClosed_convex (isClosed_omegaZero kX kY kZ)
    (convex_omegaZero kX kY kZ) Set.univ
/-- Global $(1/2)$-averagedness of $P_A$ on $\mathcal{H}^m$. -/
theorem isSetValuedAveragedOn_metricProjSet_prodSetA {n : ℕ} (m : ℕ)
    (kX kY kZ : Fin n × Fin n → ℝ) :
    IsSetValuedAveragedOn (metricProjSet (prodSetA m kX kY kZ)) Set.univ (1 / 2) :=
  isSetValuedAveragedOn_metricProjSet_of_isClosed_convex (isClosed_prodSetA m kX kY kZ)
    (convex_prodSetA m kX kY kZ) Set.univ
/-- Global $(1/2)$-averagedness of $P_D$ on $\mathcal{H}^{m+1}$. -/
theorem isSetValuedAveragedOn_metricProjSet_diagSetD (n m : ℕ) :
    IsSetValuedAveragedOn (metricProjSet (diagSetD n (m + 1))) Set.univ (1 / 2) :=
  isSetValuedAveragedOn_metricProjSet_of_isClosed_convex (isClosed_diagSetD n (m + 1))
    (convex_diagSetD n (m + 1)) Set.univ
/-- Local $(\varepsilon, 1/2)$-almost averagedness of $P_{\Omega_d}$ on $\mathcal{H}$. -/
theorem exists_ball_isAlmostAveragedOn_metricProjSet_omegaDiv {n : ℕ} [NeZero n]
    {φ r : Fin n × Fin n → ℝ} {xHat : HighNAField n} (hxHat : xHat ∈ omegaDiv φ r)
    (hG : ∀ ξ, propAmp φ xHat ξ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball xHat δ ⊆ unpSet (omegaDiv φ r) ∧
      IsAlmostAveragedOn (metricProjSet (omegaDiv φ r)) (ball xHat δ) ε (1 / 2) :=
  exists_ball_isAlmostAveragedOn_metricProjSet_of_isLocallyProxRegularAt
    (isLocallyProxRegularAt_omegaDiv hxHat hG) (isClosed_omegaDiv φ r) hε
/-- Local $(\varepsilon, 1/2)$-almost averagedness of $P_B$ on $\mathcal{H}^m$. -/
theorem exists_ball_isAlmostAveragedOn_metricProjSet_prodSetB {n m : ℕ} [NeZero n]
    {φ r : Fin m → Fin n × Fin n → ℝ} {bHat : HighNAFieldProd n m} (hbHat : bHat ∈ prodSetB φ r)
    (hG : ∀ d ξ, propAmp (φ d) (bHat d) ξ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball bHat δ ⊆ unpSet (prodSetB φ r) ∧
      IsAlmostAveragedOn (metricProjSet (prodSetB φ r)) (ball bHat δ) ε (1 / 2) :=
  exists_ball_isAlmostAveragedOn_metricProjSet_of_isLocallyProxRegularAt
    (isLocallyProxRegularAt_prodSetB hbHat hG) (isClosed_prodSetB φ r) hε
/-- Quantitative $(\varepsilon, 1/2)$-almost averagedness of $P_B$ inside $\mathrm{Unp}(B)$. -/
theorem isAlmostAveragedOn_metricProjSet_prodSetB_ball_of_ball_subset_unpSet {n m : ℕ}
    {φ r : Fin m → Fin n × Fin n → ℝ} {bHat : HighNAFieldProd n m} (hbHat : bHat ∈ prodSetB φ r)
    {R ε : ℝ} (hR : 0 < R) (hball : ball bHat R ⊆ unpSet (prodSetB φ r)) (hε : 0 < ε) :
    IsAlmostAveragedOn (metricProjSet (prodSetB φ r)) (ball bHat ((ε * R) / (8 * (1 + ε)))) ε
      (1 / 2) := by
  set δ : ℝ := (ε * R) / (8 * (1 + ε)); have h1ε : 0 < 1 + ε := by linarith
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hR) (by positivity)
  have h8δ_lt : 8 * δ < R := by
    rw [show 8 * δ = (ε * R) / (1 + ε) by dsimp [δ]; field_simp [h1ε.ne'], div_lt_iff₀ h1ε]
    nlinarith
  have hcoeff : R / (R - 8 * δ) = 1 + ε := by
    rw [div_eq_iff (sub_ne_zero.mpr h8δ_lt.ne')]; dsimp [δ]; field_simp [h1ε.ne']; ring
  have hball_δ := (Metric.ball_subset_ball (by linarith : δ ≤ R)).trans hball
  simp only [isAlmostAveragedOn_iff, isPointwiseAlmostAveragedAt_iff]
  intro y hy yPlus hyPlus z hz zPlus hzPlus
  rw [Metric.eq_nearestPointProj_of_mem_unpSet (hball_δ hy) hyPlus,
    Metric.eq_nearestPointProj_of_mem_unpSet (hball_δ hz) hzPlus]
  have hbound := Metric.norm_nearestPointProj_sub_sq_add_le_of_ball_subset_unpSet
    (isClosed_prodSetB φ r) hbHat hR hball hδ_pos h8δ_lt hz hy
  rw [hcoeff] at hbound; linarith [hbound, show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num]
/-- Pointwise almost averagedness of $T_1 \circ T_2$ on $\mathcal{H}^m$. -/
theorem isPointwiseAlmostAveragedAt_comp_highNA {n m : ℕ}
    {T₁ T₂ : HighNAFieldProd n m → Set (HighNAFieldProd n m)}
    {S₁ U₁ S₂ U₂ : Set (HighNAFieldProd n m)} {ε₁ ε₂ α₁ α₂ : ℝ}
    (hT₁ : ∀ y₁ ∈ S₁, IsPointwiseAlmostAveragedAt T₁ y₁ U₁ ε₁ α₁)
    (hT₂ : ∀ y₂ ∈ S₂, IsPointwiseAlmostAveragedAt T₂ y₂ U₂ ε₂ α₂)
    (hU : setValuedImage T₂ U₂ ⊆ U₁) (hS : setValuedImage T₂ S₂ ⊆ S₁)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ε₁ + ε₂ + ε₁ * ε₂ ∧ (2 * max α₁ α₂) / (1 + max α₁ α₂) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ y ∈ S₂, IsPointwiseAlmostAveragedAt (setValuedComp T₁ T₂) y U₂
        (ε₁ + ε₂ + ε₁ * ε₂) ((2 * max α₁ α₂) / (1 + max α₁ α₂)) :=
  ⟨by positivity, ⟨two_mul_max_div_one_add_max_pos hα₁.1,
    two_mul_max_div_one_add_max_lt_one hα₁.1 hα₁.2 hα₂.2⟩,
    isPointwiseAlmostAveragedAt_comp_of_subset hT₁ hT₂ hU hS hε₁ hα₁.1 hα₁.2.le hα₂.1 hα₂.2.le⟩
/-- Quantitative $(\varepsilon, 2/3)$-almost averagedness of $T_{\mathrm{AP}} = P_A P_B$. -/
theorem isAlmostAveragedOn_apOp_of_ball_subset_unpSet_prodSetB {n m : ℕ}
    (kX kY kZ : Fin n × Fin n → ℝ) {φ r : Fin m → Fin n × Fin n → ℝ}
    {bHat : HighNAFieldProd n m} (hbHat : bHat ∈ prodSetB φ r) {R ε : ℝ} (hR : 0 < R)
    (hball : ball bHat R ⊆ unpSet (prodSetB φ r)) (hε : 0 < ε) :
    IsAlmostAveragedOn (apOp (prodSetA m kX kY kZ) (prodSetB φ r))
      (ball bHat ((ε * R) / (8 * (1 + ε)))) ε (2 / 3) := by
  rw [apOp_eq_setValuedComp]; exact IsAlmostAveragedOn.comp_one_half
    (isSetValuedAveragedOn_metricProjSet_prodSetA m kX kY kZ)
    (isAlmostAveragedOn_metricProjSet_prodSetB_ball_of_ball_subset_unpSet hbHat hR hball hε)
    (Set.subset_univ _)
/-- Local $(\varepsilon, 2/3)$-almost averagedness of $T_{\mathrm{AP}} = P_A P_B$. -/
theorem exists_ball_isAlmostAveragedOn_apOp_prodSetA_prodSetB {n m : ℕ} [NeZero n]
    (kX kY kZ : Fin n × Fin n → ℝ) {φ r : Fin m → Fin n × Fin n → ℝ}
    {bHat : HighNAFieldProd n m} (hbHat : bHat ∈ prodSetB φ r)
    (hG : ∀ d ξ, propAmp (φ d) (bHat d) ξ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball bHat δ ⊆ unpSet (prodSetB φ r) ∧
      IsAlmostAveragedOn (apOp (prodSetA m kX kY kZ) (prodSetB φ r)) (ball bHat δ) ε (2 / 3) := by
  obtain ⟨δ, hδ, hball, haaB⟩ := exists_ball_isAlmostAveragedOn_metricProjSet_prodSetB hbHat hG hε
  refine ⟨δ, hδ, hball, ?_⟩; rw [apOp_eq_setValuedComp]
  exact IsAlmostAveragedOn.comp_one_half
    (isSetValuedAveragedOn_metricProjSet_prodSetA m kX kY kZ) haaB (Set.subset_univ _)

/-! ### 3. Closedness of $\mathrm{Fix}(T_{\mathrm{AP}})$ and Subsequential Convergence -/
private lemma mem_metricProjSet_prodSetA_iff_eq_nearestPointProj {n m : ℕ}
    (kX kY kZ : Fin n × Fin n → ℝ) (y a : HighNAFieldProd n m) :
    a ∈ metricProjSet (prodSetA m kX kY kZ) y ↔ a = nearestPointProj (prodSetA m kX kY kZ) y := by
  have hy : y ∈ unpSet (prodSetA m kX kY kZ) := (Metric.unpSet_eq_univ_of_isClosed_convex
    ⟨0, zero_mem_prodSetA m kX kY kZ⟩ (isClosed_prodSetA m kX kY kZ)
    (convex_prodSetA m kX kY kZ)) ▸ Set.mem_univ y
  exact ⟨Metric.eq_nearestPointProj_of_mem_unpSet hy,
    fun h ↦ h ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hy⟩
private lemma continuous_nearestPointProj_prodSetA {n m : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    Continuous (nearestPointProj (prodSetA m kX kY kZ)) := by
  set P := nearestPointProj (prodSetA m kX kY kZ)
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun y z ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq := Metric.norm_nearestPointProj_sub_sq_add_le_of_convex
    (isClosed_prodSetA m kX kY kZ) (convex_prodSetA m kX kY kZ) y z
  nlinarith [sq_nonneg ‖(P y - y) - (P z - z)‖, norm_nonneg (y - z), norm_nonneg (P y - P z)]
/-- Topological closedness of $\mathrm{Fix}(T_{\mathrm{AP}}[A, B])$ on $\mathcal{H}^m$. -/
theorem isClosed_setValuedFix_apOp_prodSetA_prodSetB {n m : ℕ} [NeZero n]
    (kX kY kZ : Fin n × Fin n → ℝ) (φ r : Fin m → Fin n × Fin n → ℝ) :
    IsClosed (setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r))) := by
  set A := prodSetA m kX kY kZ; set B := prodSetB φ r
  refine IsSeqClosed.isClosed fun xSeq x hx_mem hx_lim ↦ ?_
  choose bSeq hb_proj hx_proj using fun k ↦ mem_apOp_iff.mp (mem_setValuedFix_iff.mp (hx_mem k))
  obtain ⟨b, hbB, ψ, hψ_mono, hb_lim⟩ := (isCompact_prodSetB φ r).tendsto_subseq
    fun k ↦ Metric.metricProjSet_subset B (xSeq k) (hb_proj k)
  have hx_sub := hx_lim.comp hψ_mono.tendsto_atTop
  have hb_proj_lim : b ∈ metricProjSet B x := Metric.mem_metricProjSet_iff.mpr
    ⟨hbB, fun q hq ↦ le_of_tendsto_of_tendsto (hx_sub.dist hb_lim) (hx_sub.dist tendsto_const_nhds)
      (Filter.Eventually.of_forall fun k ↦ (Metric.mem_metricProjSet_iff.mp (hb_proj _)).2 q hq)⟩
  have hcongr : (fun k ↦ nearestPointProj A (bSeq (ψ k))) = xSeq ∘ ψ := funext fun k ↦
    ((mem_metricProjSet_prodSetA_iff_eq_nearestPointProj kX kY kZ _ _).mp (hx_proj (ψ k))).symm
  have hx_eq : x = nearestPointProj A b := tendsto_nhds_unique hx_sub
    (hcongr ▸ (((continuous_nearestPointProj_prodSetA kX kY kZ).tendsto b).comp hb_lim))
  exact mem_setValuedFix_iff.mpr (mem_apOp_iff.mpr
    ⟨b, hb_proj_lim, (mem_metricProjSet_prodSetA_iff_eq_nearestPointProj kX kY kZ b x).mpr hx_eq⟩)
/-- Subsequential convergence of $T_{\mathrm{AP}}$-iterates to $\mathrm{Fix}(T_{\mathrm{AP}})$. -/
theorem exists_convergent_subseq_apOp_prodSetA_prodSetB {n m : ℕ} [NeZero n]
    (kX kY kZ : Fin n × Fin n → ℝ) {φ r : Fin m → Fin n × Fin n → ℝ} (u : ℕ → HighNAFieldProd n m)
    (hu : ∀ k, u (k + 1) ∈ apOp (prodSetA m kX kY kZ) (prodSetB φ r) (u k)) :
    ∃ xBar ∈ setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Filter.Tendsto (u ∘ ψ) Filter.atTop (nhds xBar) := by
  set A := prodSetA m kX kY kZ; set B := prodSetB φ r
  choose b hb_proj hu_proj using fun k ↦ mem_apOp_iff.mp (hu k)
  have hbB : ∀ k, b k ∈ B := fun k ↦ Metric.metricProjSet_subset B (u k) (hb_proj k)
  have huA : ∀ k, u (k + 1) ∈ A := fun k ↦ Metric.metricProjSet_subset A (b k) (hu_proj k)
  have hu_eq : ∀ k, u (k + 1) = nearestPointProj A (b k) := fun k ↦
    (mem_metricProjSet_prodSetA_iff_eq_nearestPointProj kX kY kZ (b k) (u (k + 1))).mp (hu_proj k)
  have hpyth : ∀ k, ‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 2) - b (k + 2)‖ ^ 2 ≤
      ‖u (k + 1) - b (k + 1)‖ ^ 2 := fun k ↦ by
    have hself : nearestPointProj A (u (k + 1)) = u (k + 1) :=
      ((mem_metricProjSet_prodSetA_iff_eq_nearestPointProj kX kY kZ _ _).mp
        (Metric.self_mem_metricProjSet (huA k))).symm
    have hconv := Metric.norm_nearestPointProj_sub_sq_add_le_of_convex
      (isClosed_prodSetA m kX kY kZ) (convex_prodSetA m kX kY kZ) (b (k + 1)) (u (k + 1))
    rw [← hu_eq (k + 1), hself, sub_self, sub_zero, norm_sub_rev (b (k + 1)) (u (k + 1))] at hconv
    linarith [pow_le_pow_left₀ (norm_nonneg _)
      ((Metric.mem_metricProjSet_iff_norm.mp (hb_proj (k + 2))).2 (b (k + 1)) (hbB (k + 1))) 2]
  let a : ℕ → ℝ := fun k ↦ ‖u (k + 1) - b (k + 1)‖ ^ 2
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds (⨅ k, a k)) := tendsto_atTop_ciInf
    (antitone_nat_of_succ_le fun k ↦ by linarith [hpyth k, sq_nonneg ‖u (k + 2) - u (k + 1)‖])
    ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hsub_a : Filter.Tendsto (fun k ↦ a k - a (k + 1)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, sub_self] using
      ha_lim.sub (ha_lim.comp (Filter.tendsto_add_atTop_nat 1))
  have hdiff_sq : Filter.Tendsto (fun k ↦ ‖u (k + 2) - u (k + 1)‖ ^ 2) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by dsimp only [a]; linarith [hpyth k]) hsub_a
  have hstep : Filter.Tendsto (fun k ↦ u (k + 2) - u (k + 1)) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hdiff_sq
    rw [Function.comp_def, Real.sqrt_zero] at h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (h.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))
  obtain ⟨bBar, hbBarB, φ₀, hφ₀_mono, hb_sub_lim⟩ :=
    (isCompact_prodSetB φ r).tendsto_subseq (x := fun k ↦ b (k + 1)) fun k ↦ hbB (k + 1)
  set xBar := nearestPointProj A bBar; let ψ : ℕ → ℕ := fun k ↦ φ₀ k + 1
  have hu2_lim : Filter.Tendsto (fun k ↦ u (φ₀ k + 2)) Filter.atTop (nhds xBar) :=
    (((continuous_nearestPointProj_prodSetA kX kY kZ).tendsto bBar).comp hb_sub_lim).congr
      fun k ↦ (hu_eq (φ₀ k + 1)).symm
  have hψ_mono : StrictMono ψ := fun _ _ hij ↦ Nat.add_lt_add_right (hφ₀_mono hij) 1
  have hu_ψ_lim : Filter.Tendsto (u ∘ ψ) Filter.atTop (nhds xBar) := by
    have hsub := hu2_lim.sub (hstep.comp hφ₀_mono.tendsto_atTop); rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by
      change u (φ₀ k + 2) - (u (φ₀ k + 2) - u (φ₀ k + 1)) = u (φ₀ k + 1); abel
  have hbBar_proj : bBar ∈ metricProjSet B xBar := Metric.mem_metricProjSet_iff.mpr
    ⟨hbBarB, fun q hq ↦ le_of_tendsto_of_tendsto (hu_ψ_lim.dist hb_sub_lim)
      (hu_ψ_lim.dist tendsto_const_nhds)
      (Filter.Eventually.of_forall fun k ↦ (Metric.mem_metricProjSet_iff.mp (hb_proj _)).2 q hq)⟩
  exact ⟨xBar, mem_setValuedFix_iff.mpr (mem_apOp_iff.mpr
    ⟨bBar, hbBar_proj, (mem_metricProjSet_prodSetA_iff_eq_nearestPointProj kX kY kZ _ _).mpr rfl⟩),
    ψ, hψ_mono, hu_ψ_lim⟩

/-! ### 4. Repaired Abstract, Inconsistent, and Consistent Linear Convergence -/
private lemma rate_bounds_of_sqrt_lt {ε α κ : ℝ} (hε : 0 ≤ ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hrate : Real.sqrt (ε * α / (1 - α)) < κ) :
    0 ≤ Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) ∧ Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) < 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hsq : ε * α / (1 - α) < κ ^ 2 := by
    have hlt := pow_lt_pow_left₀ hrate (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (mul_nonneg hε hα.1.le) h1α.le)] at hlt
  have hε_lt : ε < κ ^ 2 * (1 - α) / α := by
    rw [div_lt_iff₀ h1α] at hsq; rw [lt_div_iff₀ hα.1]; linarith
  rcases le_or_gt 0 (1 + ε - κ ^ 2 * (1 - α) / α) with hnonneg | hneg
  · exact (Real.sqrt_lt_sqrt hnonneg (by linarith)).trans_eq Real.sqrt_one
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]; exact zero_lt_one
private lemma two_thirds_mem_Ioo : (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
private lemma two_thirds_rate_lt {ε κ : ℝ} (h : Real.sqrt (2 * ε) < κ) :
    Real.sqrt (ε * (2 / 3) / (1 - 2 / 3)) < κ := by
  rwa [show ε * (2 / 3) / (1 - 2 / 3) = 2 * ε by ring]
private lemma two_thirds_rate_eq (ε κ : ℝ) :
    Real.sqrt (1 + ε - κ ^ 2 * (1 - 2 / 3) / (2 / 3)) = Real.sqrt (1 + ε - κ ^ 2 / 2) := by
  congr 1; ring
/-- Repaired invariant-domain abstract R-linear convergence under distance localization. -/
theorem linear_convergence_abstract_repaired {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {T : H → Set H} {Λ U : Set H} {xHat : H} {ε α κ : ℝ} (hFix : IsClosed (setValuedFix T))
    (hxHat : xHat ∈ Λ ∩ setValuedFix T) (hU : U ∈ nhds xHat)
    (hinv : setValuedImage T (Λ ∩ U) ⊆ Λ ∩ U)
    (hloc : ∀ x ∈ Λ ∩ U, infDist x (setValuedFix T ∩ Λ) = infDist x (setValuedFix T ∩ Λ ∩ U))
    (hε : 0 ≤ ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hrate : Real.sqrt (ε * α / (1 - α)) < κ)
    (haa : ∀ y ∈ setValuedFix T ∩ Λ ∩ U, IsPointwiseAlmostAveragedAt T y (Λ ∩ U) ε α)
    (hsubreg : IsMetricallySubregularOn (setValuedResidual T) U 0 Λ κ) :
    (0 ≤ Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) ∧ Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) < 1) ∧
    ∀ u : ℕ → H, u 0 ∈ Λ ∩ U → (∀ k, u (k + 1) ∈ T (u k)) →
      (∀ k, u k ∈ Λ ∩ U) ∧ ∃ xBar ∈ setValuedFix T,
        IsLinearlyConvergentTo u xBar (Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)) := by
  have hmain := linear_convergence_of_pointwiseAlmostAveraged_subregular hFix hε hα.1 hα.2
    ((Real.sqrt_nonneg _).trans_lt hrate) hrate hsubreg Set.inter_subset_left
    ⟨xHat, ⟨hxHat.2, hxHat.1⟩, mem_of_mem_nhds hU⟩ hloc haa
  refine ⟨hmain.1, fun u hu₀ hu_step ↦ ?_⟩
  have hu_mem : ∀ k, u k ∈ Λ ∩ U := Nat.rec hu₀ fun k ih ↦
    hinv (mem_setValuedImage_iff.mpr ⟨u k, ih, hu_step k⟩)
  exact ⟨hu_mem, hmain.2 u hu_mem hu_step⟩
/-- Repaired local-ball abstract R-linear convergence criterion on $\mathcal{H}^m$. -/
theorem exists_ball_linear_convergence_abstract_repaired {n m : ℕ}
    {T : HighNAFieldProd n m → Set (HighNAFieldProd n m)} {Λ U : Set (HighNAFieldProd n m)}
    {xHat : HighNAFieldProd n m} {ε α κ : ℝ} (hFix : IsClosed (setValuedFix T))
    (hxHat : xHat ∈ Λ ∩ setValuedFix T) (hU : U ∈ nhds xHat) (hinv : setValuedImage T (U ∩ Λ) ⊆ Λ)
    (hε : 0 ≤ ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hrate : Real.sqrt (ε * α / (1 - α)) < κ)
    (haa : IsAlmostAveragedOn T U ε α)
    (hsubreg : IsMetricallySubregularOn (setValuedResidual T) U 0 Λ κ) :
    ∃ δ > 0, ball xHat δ ⊆ U ∧ IsAlmostAveragedOn T (ball xHat δ) ε α ∧
      (0 ≤ Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) ∧ Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) < 1) ∧
      ∀ u : ℕ → HighNAFieldProd n m, u 0 ∈ Λ ∩ ball xHat δ → (∀ k, u (k + 1) ∈ T (u k)) →
        (∀ k, u k ∈ Λ ∩ U) ∧ ∃ xBar ∈ setValuedFix T,
          IsLinearlyConvergentTo u xBar (Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)) := by
  obtain ⟨δ, hδ_pos, hball, haa_δ, hconv⟩ :=
    exists_ball_linear_convergence_of_almostAveraged_subregular hFix hxHat hU hinv hε hα.1 hα.2
      ((Real.sqrt_nonneg _).trans_lt hrate) hrate haa hsubreg
  exact ⟨δ, hδ_pos, hball, haa_δ, rate_bounds_of_sqrt_lt hε hα hrate, hconv⟩
/-- Repaired invariant-domain R-linear convergence of $T_{\mathrm{AP}}$ (inconsistent model). -/
theorem linear_convergence_apOp_inconsistent {n m : ℕ} [NeZero n] (kX kY kZ : Fin n × Fin n → ℝ)
    {φ r : Fin m → Fin n × Fin n → ℝ} {aHat bHat : HighNAFieldProd n m}
    {U : Set (HighNAFieldProd n m)} {ε κ : ℝ} (haHat_A : aHat ∈ prodSetA m kX kY kZ)
    (haHat_fix : aHat ∈ setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)))
    (hbHat : metricProjSet (prodSetB φ r) aHat = {bHat}) (hG : ∀ d ξ, propAmp (φ d) (bHat d) ξ ≠ 0)
    (hε : 0 < ε) (hU_nhds : U ∈ nhds bHat)
    (haa : IsAlmostAveragedOn (apOp (prodSetA m kX kY kZ) (prodSetB φ r)) U ε (2 / 3))
    (haHat_U : aHat ∈ U) (hinv : setValuedImage
      (apOp (prodSetA m kX kY kZ) (prodSetB φ r)) (prodSetA m kX kY kZ ∩ U) ⊆ U)
    (hloc : ∀ x ∈ prodSetA m kX kY kZ ∩ U,
      infDist x (setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)) ∩ prodSetA m kX kY kZ) =
        infDist x (setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)) ∩
          prodSetA m kX kY kZ ∩ U))
    (hrate : Real.sqrt (2 * ε) < κ) (hsubreg : IsMetricallySubregularOn
      (setValuedResidual (apOp (prodSetA m kX kY kZ) (prodSetB φ r))) U 0 (prodSetA m kX kY kZ) κ) :
    U ∩ unpSet (prodSetB φ r) ∈ nhds bHat ∧
    (0 ≤ Real.sqrt (1 + ε - κ ^ 2 / 2) ∧ Real.sqrt (1 + ε - κ ^ 2 / 2) < 1) ∧
    ∀ u : ℕ → HighNAFieldProd n m, u 0 ∈ prodSetA m kX kY kZ ∩ U →
      (∀ k, u (k + 1) ∈ apOp (prodSetA m kX kY kZ) (prodSetB φ r) (u k)) →
        (∀ k, u k ∈ prodSetA m kX kY kZ ∩ U) ∧
        ∃ xBar ∈ setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)),
          IsLinearlyConvergentTo u xBar (Real.sqrt (1 + ε - κ ^ 2 / 2)) := by
  set A := prodSetA m kX kY kZ; set B := prodSetB φ r; set T := apOp A B
  have hbB := Metric.metricProjSet_subset B aHat (hbHat ▸ Set.mem_singleton bHat)
  have hunp := Filter.inter_mem hU_nhds (isLocallyProxRegularAt_prodSetB hbB hG).unpSet_mem_nhds
  have haa_S₀ : ∀ y ∈ setValuedFix T ∩ A ∩ U, IsPointwiseAlmostAveragedAt T y (A ∩ U) ε (2 / 3) :=
    fun y hy ↦ ((isAlmostAveragedOn_iff.mp haa) y hy.2).mono_set Set.inter_subset_right
  have hmain := linear_convergence_of_pointwiseAlmostAveraged_subregular
    (isClosed_setValuedFix_apOp_prodSetA_prodSetB kX kY kZ φ r) hε.le two_thirds_mem_Ioo.1
    two_thirds_mem_Ioo.2 ((Real.sqrt_nonneg _).trans_lt (two_thirds_rate_lt hrate))
    (two_thirds_rate_lt hrate) hsubreg Set.inter_subset_left ⟨aHat, ⟨haHat_fix, haHat_A⟩, haHat_U⟩
    hloc haa_S₀
  rw [two_thirds_rate_eq] at hmain; refine ⟨hunp, hmain.1, fun u hu₀ hu_step ↦ ?_⟩
  have hinv_AU := Set.subset_inter (setValuedImage_apOp_subset A B (A ∩ U)) hinv
  have hu_mem : ∀ k, u k ∈ A ∩ U := Nat.rec hu₀ fun k ih ↦
    hinv_AU (mem_setValuedImage_iff.mpr ⟨u k, ih, hu_step k⟩)
  exact ⟨hu_mem, hmain.2 u hu_mem hu_step⟩
/-- Repaired local-ball R-linear convergence of $T_{\mathrm{AP}}$ in the inconsistent model. -/
theorem exists_ball_linear_convergence_apOp_inconsistent {n m : ℕ} [NeZero n]
    (kX kY kZ : Fin n × Fin n → ℝ) {φ r : Fin m → Fin n × Fin n → ℝ}
    {aHat bHat : HighNAFieldProd n m} {U : Set (HighNAFieldProd n m)} {ε κ : ℝ}
    (haHat_A : aHat ∈ prodSetA m kX kY kZ)
    (haHat_fix : aHat ∈ setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)))
    (hbHat : metricProjSet (prodSetB φ r) aHat = {bHat}) (hG : ∀ d ξ, propAmp (φ d) (bHat d) ξ ≠ 0)
    (hε : 0 < ε) (hU_open : IsOpen U) (hbHat_U : bHat ∈ U)
    (haa : IsAlmostAveragedOn (apOp (prodSetA m kX kY kZ) (prodSetB φ r)) U ε (2 / 3))
    (haHat_U : aHat ∈ U) (hrate : Real.sqrt (2 * ε) < κ)
    (hsubreg : IsMetricallySubregularOn
      (setValuedResidual (apOp (prodSetA m kX kY kZ) (prodSetB φ r))) U 0 (prodSetA m kX kY kZ) κ) :
    U ∩ unpSet (prodSetB φ r) ∈ nhds bHat ∧ ∃ δ > 0, ball aHat δ ⊆ U ∧
      (0 ≤ Real.sqrt (1 + ε - κ ^ 2 / 2) ∧ Real.sqrt (1 + ε - κ ^ 2 / 2) < 1) ∧
      ∀ u : ℕ → HighNAFieldProd n m, u 0 ∈ prodSetA m kX kY kZ ∩ ball aHat δ →
        (∀ k, u (k + 1) ∈ apOp (prodSetA m kX kY kZ) (prodSetB φ r) (u k)) →
          (∀ k, u k ∈ prodSetA m kX kY kZ ∩ U) ∧
          ∃ xBar ∈ setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)),
            IsLinearlyConvergentTo u xBar (Real.sqrt (1 + ε - κ ^ 2 / 2)) := by
  have hbHat_B := Metric.metricProjSet_subset (prodSetB φ r) aHat (hbHat ▸ Set.mem_singleton bHat)
  have hunp_nhds := Filter.inter_mem (hU_open.mem_nhds hbHat_U)
    (isLocallyProxRegularAt_prodSetB hbHat_B hG).unpSet_mem_nhds
  obtain ⟨δ, hδ_pos, hball, -, hc_bounds, hconv⟩ := exists_ball_linear_convergence_abstract_repaired
    (isClosed_setValuedFix_apOp_prodSetA_prodSetB kX kY kZ φ r) ⟨haHat_A, haHat_fix⟩
    (hU_open.mem_nhds haHat_U) (setValuedImage_apOp_subset _ _ _) hε.le two_thirds_mem_Ioo
    (two_thirds_rate_lt hrate) haa hsubreg
  rw [two_thirds_rate_eq] at hc_bounds hconv; exact ⟨hunp_nhds, δ, hδ_pos, hball, hc_bounds, hconv⟩
/-- Local R-linear convergence of $T_{\mathrm{AP}}$ in the consistent high-NA feasibility model. -/
theorem exists_ball_linear_convergence_apOp_consistent {n m : ℕ} [NeZero n]
    (kX kY kZ : Fin n × Fin n → ℝ) {φ r : Fin m → Fin n × Fin n → ℝ} {xHat : HighNAField n}
    (hxHat_mem : dupField m xHat ∈ prodSetA m kX kY kZ ∩ prodSetB φ r)
    (hG : ∀ d ξ, propAmp (φ d) xHat ξ ≠ 0) {ε κ : ℝ} (hε : 0 < ε) (hrate : Real.sqrt (2 * ε) < κ)
    (hsubreg : IsMetricallySubregularAt
      (setValuedResidual (apOp (prodSetA m kX kY kZ) (prodSetB φ r))) (dupField m xHat) 0
      (prodSetA m kX kY kZ) κ) :
    ∃ δ > 0, IsAlmostAveragedOn (apOp (prodSetA m kX kY kZ) (prodSetB φ r))
      (ball (dupField m xHat) δ) ε (2 / 3) ∧
      (0 ≤ Real.sqrt (1 + ε - κ ^ 2 / 2) ∧ Real.sqrt (1 + ε - κ ^ 2 / 2) < 1) ∧
      ∀ u : ℕ → HighNAFieldProd n m, u 0 ∈ prodSetA m kX kY kZ ∩ ball (dupField m xHat) δ →
        (∀ k, u (k + 1) ∈ apOp (prodSetA m kX kY kZ) (prodSetB φ r) (u k)) →
          ∃ xBar ∈ setValuedFix (apOp (prodSetA m kX kY kZ) (prodSetB φ r)),
            IsLinearlyConvergentTo u xBar (Real.sqrt (1 + ε - κ ^ 2 / 2)) := by
  set aHat := dupField m xHat
  obtain ⟨-, U₂, hU₂_nhds, hsubreg₂⟩ := isMetricallySubregularAt_iff.mp hsubreg
  have hG_aHat : ∀ d ξ, propAmp (φ d) (aHat d) ξ ≠ 0 := fun d ξ ↦ by
    simpa only [aHat, dupField_def, Metric.diagVec_apply] using hG d ξ
  obtain ⟨δ₁, hδ₁_pos, -, haa₁⟩ :=
    exists_ball_isAlmostAveragedOn_apOp_prodSetA_prodSetB kX kY kZ hxHat_mem.2 hG_aHat hε
  obtain ⟨δ, hδ_pos, -, haa_δ, hc_bounds, hconv⟩ := exists_ball_linear_convergence_abstract_repaired
    (isClosed_setValuedFix_apOp_prodSetA_prodSetB kX kY kZ φ r)
    ⟨hxHat_mem.1, mem_setValuedFix_apOp_of_mem_inter hxHat_mem⟩
    (Filter.inter_mem (Metric.ball_mem_nhds aHat hδ₁_pos) hU₂_nhds)
    (setValuedImage_apOp_subset _ _ _) hε.le two_thirds_mem_Ioo (two_thirds_rate_lt hrate)
    (haa₁.mono_set Set.inter_subset_left) (hsubreg₂.mono_set Set.inter_subset_right)
  rw [two_thirds_rate_eq] at hc_bounds hconv
  exact ⟨δ, hδ_pos, haa_δ, hc_bounds, fun u hu₀ hu_step ↦ (hconv u hu₀ hu_step).2⟩

/-! ### 5. Non-Degenerate $(n = 2, m = 2)$ Consistent and Inconsistent High-NA Witnesses -/
private noncomputable abbrev witnessKX : Fin 2 × Fin 2 → ℝ := fun _ ↦ 3 / 5
private noncomputable abbrev witnessKY : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
private noncomputable abbrev witnessKZ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 4 / 5
private noncomputable abbrev witnessPhi : Fin 2 → Fin 2 × Fin 2 → ℝ :=
  fun d _ ↦ if d = 0 then 0 else Real.pi / 2
private noncomputable abbrev wDFT := Matrix.unitaryDFT2D 2 2
private noncomputable abbrev wMod := polModulateField witnessKX witnessKY witnessKZ
private noncomputable abbrev wSetA := prodSetA 2 witnessKX witnessKY witnessKZ
private noncomputable abbrev wSetB (ρ : Fin 2 → ℝ) := prodSetB witnessPhi fun d _ ↦ 2 * ρ d ^ 2
private noncomputable abbrev witnessZ0 : Fin 2 × Fin 2 → ℂ := wDFTᴴ *ᵥ fun _ ↦ 1
private noncomputable abbrev witnessXHat : HighNAField 2 := wMod witnessZ0
private noncomputable abbrev witnessAHat : HighNAFieldProd 2 2 := dupField 2 witnessXHat
private noncomputable abbrev witnessUnitField (z : Fin 2 × Fin 2 → ℂ) : HighNAFieldProd 2 2 :=
  dupField 2 (wMod (wDFTᴴ *ᵥ fun ξ ↦ ((1 / ‖(wDFT *ᵥ z) ξ‖ : ℝ) : ℂ) * (wDFT *ᵥ z) ξ))
private lemma witness_k_unit : ∀ ξ, witnessKX ξ ^ 2 + witnessKY ξ ^ 2 + witnessKZ ξ ^ 2 = 1 :=
  fun _ ↦ by norm_num [witnessKX, witnessKY, witnessKZ]
private lemma witness_k_den : ∀ ξ, 1 + witnessKZ ξ ≠ 0 := fun _ ↦ by norm_num [witnessKZ]
private lemma witness_polWeight_const (c : PolIndex) (ξ : Fin 2 × Fin 2) :
    polWeight witnessKX witnessKY witnessKZ c ξ =
      polWeight witnessKX witnessKY witnessKZ c (0, 0) := by rw [polWeight_def, polWeight_def]
private lemma witnessPhi_ne : witnessPhi 0 ≠ witnessPhi 1 := fun h ↦ by
  have hval := congrFun h (0, 0); simp only [witnessPhi, ↓reduceIte, one_ne_zero] at hval
  linarith [Real.pi_pos]
private lemma witness_rate_lt : Real.sqrt (2 * (1 / 8 : ℝ)) < 1 := by
  rw [show (2 : ℝ) * (1 / 8) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
private lemma witness_rate_eq : Real.sqrt (1 + (1 / 8 : ℝ) - 1 ^ 2 / 2) = Real.sqrt (5 / 8) := by
  congr 1; norm_num
private lemma witness_propOp_wMod (θ : ℝ) (z : Fin 2 × Fin 2 → ℂ) (c : PolIndex)
    (ξ : Fin 2 × Fin 2) : propOp (fun _ ↦ θ) (wMod z) c ξ = (polWeight witnessKX witnessKY
      witnessKZ c (0, 0) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (wDFT *ᵥ z) ξ := by
  have hfun : (fun ζ ↦ wMod z c ζ * Complex.exp (Complex.I * (θ : ℂ))) = ((polWeight witnessKX
      witnessKY witnessKZ c (0, 0) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • z := by
    ext ζ; rw [polModulateField_apply, witness_polWeight_const c, Pi.smul_apply, smul_eq_mul]; ring
  rw [propOp_apply, hfun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
private lemma witness_sum_norm_sq_propOp (θ : ℝ) (z : Fin 2 × Fin 2 → ℂ) (ξ : Fin 2 × Fin 2) :
    ∑ c : PolIndex, ‖propOp (fun _ ↦ θ) (wMod z) c ξ‖ ^ 2 = 2 * ‖(wDFT *ᵥ z) ξ‖ ^ 2 := by
  have hterm : ∀ c : PolIndex, ‖propOp (fun _ ↦ θ) (wMod z) c ξ‖ ^ 2 =
      polWeight witnessKX witnessKY witnessKZ c (0, 0) ^ 2 * ‖(wDFT *ᵥ z) ξ‖ ^ 2 := fun c ↦ by
    rw [witness_propOp_wMod, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.sum_mul, polWeight_sum_sq_eq_two witness_k_unit witness_k_den (0, 0)]
private lemma witness_propAmp_wMod (θ : ℝ) (z : Fin 2 × Fin 2 → ℂ) (ξ : Fin 2 × Fin 2) :
    propAmp (fun _ ↦ θ) (wMod z) ξ = Real.sqrt 2 * ‖(wDFT *ᵥ z) ξ‖ := by
  rw [propAmp_apply, witness_sum_norm_sq_propOp, Real.sqrt_mul two_pos.le,
    Real.sqrt_sq (norm_nonneg _)]
private lemma witness_metricProjSet_omegaDiv {θ ρ : ℝ} (hρ : 0 ≤ ρ) {z : Fin 2 × Fin 2 → ℂ}
    (hz : ∀ ξ, (wDFT *ᵥ z) ξ ≠ 0) :
    metricProjSet (omegaDiv (fun _ ↦ θ) (fun _ ↦ 2 * ρ ^ 2)) (wMod z) =
      {wMod (wDFTᴴ *ᵥ fun ξ ↦ ((ρ / ‖(wDFT *ᵥ z) ξ‖ : ℝ) : ℂ) * (wDFT *ᵥ z) ξ)} := by
  set zHat := wDFT *ᵥ z; set w : Fin 2 × Fin 2 → ℂ := fun ξ ↦ ((ρ / ‖zHat ξ‖ : ℝ) : ℂ) * zHat ξ
  set x := wMod z; set p := wMod (wDFTᴴ *ᵥ w)
  have hamp_ne : ∀ ξ, propAmp (fun _ ↦ θ) x ξ ≠ 0 := fun ξ ↦ by
    rw [witness_propAmp_wMod]
    exact mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) (norm_ne_zero_iff.mpr (hz ξ))
  have hscale : ∀ ξ, Real.sqrt (2 * ρ ^ 2) / propAmp (fun _ ↦ θ) x ξ = ρ / ‖zHat ξ‖ := fun ξ ↦ by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq hρ, witness_propAmp_wMod,
      mul_div_mul_left _ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  have hp_prop : ∀ c ξ, propOp (fun _ ↦ θ) p c ξ =
      ((Real.sqrt (2 * ρ ^ 2) / propAmp (fun _ ↦ θ) x ξ : ℝ) : ℂ) * propOp (fun _ ↦ θ) x c ξ :=
    fun c ξ ↦ by
      rw [hscale ξ, witness_propOp_wMod, witness_propOp_wMod,
        Matrix.unitaryDFT2D_mulVec_conjTranspose_self]; dsimp only [w, zHat]; ring
  ext q; rw [mem_metricProjSet_omegaDiv_iff (fun _ ↦ by positivity), Set.mem_singleton_iff]
  refine ⟨fun ⟨y, hqy, hy⟩ ↦ ?_, fun hqp ↦ ⟨propOp (fun _ ↦ θ) p, by rw [hqp, propOpInv_propOp],
    fun ξ ↦ ⟨fun _ c ↦ hp_prop c ξ, fun h0 ↦ absurd h0 (hamp_ne ξ)⟩⟩⟩
  rw [hqy, show y = propOp (fun _ ↦ θ) p from highNAField_ext fun c ξ ↦
    ((hy ξ).1 (hamp_ne ξ) c).trans (hp_prop c ξ).symm, propOpInv_propOp]
private lemma witness_apOp_eq_singleton {ρ : Fin 2 → ℝ} (hρ₀ : 0 ≤ ρ 0) (hρ₁ : 0 ≤ ρ 1)
    (havg : (ρ 0 + ρ 1) / 2 = 1) {z : Fin 2 × Fin 2 → ℂ} (hz : ∀ ξ, (wDFT *ᵥ z) ξ ≠ 0) :
    metricProjSet (wSetB ρ) (dupField 2 (wMod z)) = {WithLp.toLp 2 fun d ↦ wMod (wDFTᴴ *ᵥ fun ξ ↦
      ((ρ d / ‖(wDFT *ᵥ z) ξ‖ : ℝ) : ℂ) * (wDFT *ᵥ z) ξ)} ∧
    apOp wSetA (wSetB ρ) (dupField 2 (wMod z)) = {witnessUnitField z} := by
  set zHat := wDFT *ᵥ z; set w : Fin 2 → Fin 2 × Fin 2 → ℂ :=
    fun d ξ ↦ ((ρ d / ‖zHat ξ‖ : ℝ) : ℂ) * zHat ξ
  set bStar : HighNAFieldProd 2 2 := WithLp.toLp 2 fun d ↦ wMod (wDFTᴴ *ᵥ w d)
  have hρ : ∀ d : Fin 2, 0 ≤ ρ d := fun d ↦ by fin_cases d <;> assumption
  have hprojB : metricProjSet (wSetB ρ) (dupField 2 (wMod z)) = {bStar} := by
    dsimp only [wSetB]; rw [metricProjSet_prodSetB]; ext b
    rw [Metric.mem_piLpSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hb ↦ highNAFieldProd_ext fun d ↦ ?_, fun hb d ↦ ?_⟩
    · have hd := hb d; rwa [dupField_def, Metric.diagVec_apply,
        witness_metricProjSet_omegaDiv (hρ d) hz, Set.mem_singleton_iff] at hd
    · subst hb; rw [dupField_def, Metric.diagVec_apply, witness_metricProjSet_omegaDiv (hρ d) hz]
      exact Set.mem_singleton _
  set wUnit : Fin 2 × Fin 2 → ℂ := fun ξ ↦ ((1 / ‖zHat ξ‖ : ℝ) : ℂ) * zHat ξ
  have havg_bStar : Metric.piLpAvg bStar = wMod (wDFTᴴ *ᵥ wUnit) := by
    rw [Metric.piLpAvg_def, Fin.sum_univ_two, Fintype.card_fin]
    change (2 : ℝ)⁻¹ • (wMod (wDFTᴴ *ᵥ w 0) + wMod (wDFTᴴ *ᵥ w 1)) = _
    rw [← polModulateField_add, ← Matrix.mulVec_add, ← polModulateField_smul_real]
    have hc : (2 : ℝ)⁻¹ • (wDFTᴴ *ᵥ (w 0 + w 1)) = ((2 : ℂ)⁻¹) • (wDFTᴴ *ᵥ (w 0 + w 1)) := by
      ext ξ; simp [Complex.real_smul]
    rw [hc, ← Matrix.mulVec_smul]; congr 2; ext ξ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, w, wUnit]
    have h1 : (((ρ 0 + ρ 1) / 2 : ℝ) : ℂ) = 1 := by rw [havg, Complex.ofReal_one]
    push_cast at h1 ⊢; linear_combination (zHat ξ / (‖zHat ξ‖ : ℂ)) * h1
  have hprojA : metricProjSet wSetA bStar = {witnessUnitField z} := by
    dsimp only [wSetA]; rw [prodSetA_def, Metric.metricProjSet_diagSet, havg_bStar,
      Metric.metricProjSet_eq_singleton_of_mem (mem_omegaZero_iff.mpr ⟨_, rfl⟩),
      Set.image_singleton]
  refine ⟨hprojB, ?_⟩; ext a; rw [mem_apOp_iff, hprojB]
  simp only [Set.mem_singleton_iff, exists_eq_left, hprojA]
private lemma witnessUnitField_mem_fix {ρ : Fin 2 → ℝ} (hρ₀ : 0 ≤ ρ 0) (hρ₁ : 0 ≤ ρ 1)
    (havg : (ρ 0 + ρ 1) / 2 = 1) {z : Fin 2 × Fin 2 → ℂ} (hz : ∀ ξ, (wDFT *ᵥ z) ξ ≠ 0) :
    witnessUnitField z ∈ setValuedFix (apOp wSetA (wSetB ρ)) ∩ wSetA := by
  set zHat := wDFT *ᵥ z; set wUnit : Fin 2 × Fin 2 → ℂ := fun ξ ↦ ((1 / ‖zHat ξ‖ : ℝ) : ℂ) * zHat ξ
  set zPlus := wDFTᴴ *ᵥ wUnit
  have hzPlus_dft := Matrix.unitaryDFT2D_mulVec_conjTranspose_self 2 2 wUnit
  have hw_norm : ∀ ξ, ‖wUnit ξ‖ = 1 := fun ξ ↦ by
    have hp : 0 < ‖zHat ξ‖ := norm_pos_iff.mpr (hz ξ); dsimp only [wUnit]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      one_div_mul_cancel hp.ne']
  have hzPlus_ne : ∀ ξ, (wDFT *ᵥ zPlus) ξ ≠ 0 := fun ξ ↦ by
    rw [hzPlus_dft]; exact norm_ne_zero_iff.mp (by rw [hw_norm ξ]; exact one_ne_zero)
  have hap := (witness_apOp_eq_singleton hρ₀ hρ₁ havg hzPlus_ne).2
  have hidem : witnessUnitField zPlus = witnessUnitField z := by
    dsimp only [witnessUnitField]; rw [hzPlus_dft]; congr 3; ext ξ; rw [hw_norm ξ]
    simp [wUnit, zHat]
  rw [hidem] at hap
  exact ⟨mem_setValuedFix_iff.mpr (hap ▸ Set.mem_singleton _), mem_prodSetA_iff.mpr
    ((Metric.mem_diagSet_iff _).mpr ⟨_, mem_omegaZero_iff.mpr ⟨zPlus, rfl⟩, rfl⟩)⟩
private lemma witness_dft_ne_zero_of_mem_ball {z : Fin 2 × Fin 2 → ℂ}
    (hb : dupField 2 (wMod z) ∈ ball witnessAHat 2) : ∀ ξ, (wDFT *ᵥ z) ξ ≠ 0 := fun ξ h0 ↦ by
  have hlt : ‖dupField 2 (wMod z) - witnessAHat‖ < 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hb
  have hd : ‖dupField 2 (wMod z) - witnessAHat‖ ^ 2 < 4 := by
    nlinarith [norm_nonneg (dupField 2 (wMod z) - witnessAHat)]
  have hsub : dupField 2 (wMod z) - witnessAHat = dupField 2 (wMod (z - witnessZ0)) :=
    highNAFieldProd_ext fun _ ↦ highNAField_ext fun _ _ ↦ by
      simp [dupField_def, polModulateField_apply, mul_sub]
  have hnorm_eq : ‖dupField 2 (wMod z) - witnessAHat‖ ^ 2 =
      4 * ∑ ζ : Fin 2 × Fin 2, ‖(wDFT *ᵥ z) ζ - 1‖ ^ 2 := by
    rw [hsub, norm_sq_highNAFieldProd, Fin.sum_univ_two]
    simp only [dupField_def, Metric.diagVec_apply]
    rw [← two_mul, norm_sq_polModulateField witness_k_unit witness_k_den,
      ← Matrix.sum_norm_sq_unitaryDFT2D_mulVec 2 2 (z - witnessZ0), Matrix.mulVec_sub,
      Matrix.unitaryDFT2D_mulVec_conjTranspose_self]; simp only [Pi.sub_apply]; ring
  rw [hnorm_eq] at hd
  have hle := Finset.single_le_sum (f := fun ζ : Fin 2 × Fin 2 ↦ ‖(wDFT *ᵥ z) ζ - 1‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ξ)
  rw [h0, zero_sub, norm_neg, norm_one, one_pow] at hle; linarith
private lemma witness_subregular_ball {ρ : Fin 2 → ℝ} (hρ₀ : 0 ≤ ρ 0) (hρ₁ : 0 ≤ ρ 1)
    (havg : (ρ 0 + ρ 1) / 2 = 1) :
    IsMetricallySubregularOn (setValuedResidual (apOp wSetA (wSetB ρ)))
      (ball witnessAHat 2) 0 wSetA 1 := by
  rw [isMetricallySubregularOn_iff]; rintro u ⟨hu_ball, huA⟩
  obtain ⟨x, hx, rfl⟩ := (Metric.mem_diagSet_iff (Fin 2)).mp (mem_prodSetA_iff.mp huA)
  obtain ⟨z, rfl⟩ := mem_omegaZero_iff.mp hx; set u₀ := Metric.diagVec (Fin 2) (wMod z)
  have hz_ne := witness_dft_ne_zero_of_mem_ball hu_ball
  have hap := (witness_apOp_eq_singleton hρ₀ hρ₁ havg hz_ne).2
  have hfix := witnessUnitField_mem_fix hρ₀ hρ₁ havg hz_ne
  have hres : setValuedResidual (apOp wSetA (wSetB ρ)) u₀ = {u₀ - witnessUnitField z} := by
    ext v; rw [mem_setValuedResidual_iff, show u₀ = dupField 2 (wMod z) from rfl, hap]; simp
  rw [one_mul, hres, Metric.infDist_singleton, dist_zero_left, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨zero_mem_setValuedResidual_iff.mpr hfix.1, hfix.2⟩
/-- Non-degenerate $(n = 2, m = 2)$ consistent high-NA convergence witness with rate
$\sqrt{5/8} < 1$. -/
theorem exists_nontrivial_highNA_consistent_convergence :
    ∃ (kX kY kZ : Fin 2 × Fin 2 → ℝ) (φ r : Fin 2 → Fin 2 × Fin 2 → ℝ) (xHat : HighNAField 2),
      (∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) ∧ (∀ ξ, 1 + kZ ξ ≠ 0) ∧
      polWeight kX kY kZ polXZ (0, 0) ≠ 0 ∧
      polWeight kX kY kZ polXX (0, 0) ≠ polWeight kX kY kZ polYY (0, 0) ∧ φ 0 ≠ φ 1 ∧
      dupField 2 xHat ∈ prodSetA 2 kX kY kZ ∩ prodSetB φ r ∧ (∀ d ξ, propAmp (φ d) xHat ξ ≠ 0) ∧
      IsMetricallySubregularAt (setValuedResidual (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r)))
        (dupField 2 xHat) 0 (prodSetA 2 kX kY kZ) 1 ∧
      ∃ δ > 0, IsAlmostAveragedOn (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r))
        (ball (dupField 2 xHat) δ) (1 / 8) (2 / 3) ∧
        ∀ u : ℕ → HighNAFieldProd 2 2, u 0 ∈ prodSetA 2 kX kY kZ ∩ ball (dupField 2 xHat) δ →
          (∀ k, u (k + 1) ∈ apOp (prodSetA 2 kX kY kZ) (prodSetB φ r) (u k)) →
            ∃ xBar ∈ setValuedFix (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r)),
              IsLinearlyConvergentTo u xBar (Real.sqrt (5 / 8)) := by
  let ρ : Fin 2 → ℝ := fun _ ↦ 1
  have hdft_z0 := Matrix.unitaryDFT2D_mulVec_conjTranspose_self 2 2 (fun _ ↦ (1 : ℂ))
  have hmem_A : witnessAHat ∈ wSetA := mem_prodSetA_iff.mpr ((Metric.mem_diagSet_iff (Fin 2)).mpr
    ⟨witnessXHat, mem_omegaZero_iff.mpr ⟨witnessZ0, rfl⟩, rfl⟩)
  have hmem_B : witnessAHat ∈ wSetB ρ := mem_prodSetB_iff.mpr fun d ↦ mem_omegaDiv_iff.mpr fun ξ ↦
    by rw [Metric.diagVec_apply, witness_sum_norm_sq_propOp, hdft_z0]; norm_num [ρ]
  have hG : ∀ d ξ, propAmp (witnessPhi d) witnessXHat ξ ≠ 0 := fun d ξ ↦ by
    rw [witness_propAmp_wMod, hdft_z0, norm_one, mul_one]; exact Real.sqrt_ne_zero'.mpr two_pos
  have hsubreg_at : IsMetricallySubregularAt (setValuedResidual (apOp wSetA (wSetB ρ)))
      witnessAHat 0 wSetA 1 := isMetricallySubregularAt_iff.mpr
    ⟨zero_mem_setValuedResidual_iff.mpr (mem_setValuedFix_apOp_of_mem_inter ⟨hmem_A, hmem_B⟩),
      ball witnessAHat 2, Metric.ball_mem_nhds _ two_pos,
      witness_subregular_ball zero_le_one zero_le_one (by norm_num [ρ])⟩
  obtain ⟨δ, hδ_pos, haa, -, hconv⟩ := exists_ball_linear_convergence_apOp_consistent
    witnessKX witnessKY witnessKZ ⟨hmem_A, hmem_B⟩ hG (by norm_num : (0 : ℝ) < 1 / 8)
    witness_rate_lt hsubreg_at
  rw [witness_rate_eq] at hconv
  exact ⟨witnessKX, witnessKY, witnessKZ, witnessPhi, fun d _ ↦ 2 * ρ d ^ 2, witnessXHat,
    witness_k_unit, witness_k_den, by norm_num [polWeight_polXZ, witnessKX],
    by norm_num [polWeight_polXX, polWeight_polYY, witnessKX, witnessKY, witnessKZ], witnessPhi_ne,
    ⟨hmem_A, hmem_B⟩, hG, hsubreg_at, δ, hδ_pos, haa, hconv⟩
/-- Non-degenerate $(n = 2, m = 2)$ inconsistent high-NA witness ($A \cap B = \emptyset$) jointly
satisfying both local-ball and invariant-domain convergence criteria. -/
theorem exists_nontrivial_highNA_inconsistent_convergence :
    ∃ (kX kY kZ : Fin 2 × Fin 2 → ℝ) (φ r : Fin 2 → Fin 2 × Fin 2 → ℝ)
      (aHat bHat : HighNAFieldProd 2 2) (U U' : Set (HighNAFieldProd 2 2)),
      (∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) ∧ (∀ ξ, 1 + kZ ξ ≠ 0) ∧
      polWeight kX kY kZ polXZ (0, 0) ≠ 0 ∧ φ 0 ≠ φ 1 ∧
      prodSetA 2 kX kY kZ ∩ prodSetB φ r = ∅ ∧ aHat ∈ prodSetA 2 kX kY kZ ∧
      aHat ∈ setValuedFix (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r)) ∧
      metricProjSet (prodSetB φ r) aHat = {bHat} ∧ (∀ d ξ, propAmp (φ d) (bHat d) ξ ≠ 0) ∧
      IsOpen U ∧ bHat ∈ U ∧ aHat ∈ U ∧
      IsAlmostAveragedOn (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r)) U (1 / 8) (2 / 3) ∧
      IsMetricallySubregularOn (setValuedResidual (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r))) U 0
        (prodSetA 2 kX kY kZ) 1 ∧ U' ∈ nhds bHat ∧ aHat ∈ U' ∧
      setValuedImage (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r)) (prodSetA 2 kX kY kZ ∩ U') ⊆ U' ∧
      (∀ u : ℕ → HighNAFieldProd 2 2, u 0 ∈ prodSetA 2 kX kY kZ ∩ U' →
        (∀ k, u (k + 1) ∈ apOp (prodSetA 2 kX kY kZ) (prodSetB φ r) (u k)) →
          (∀ k, u k ∈ prodSetA 2 kX kY kZ ∩ U') ∧
          ∃ xBar ∈ setValuedFix (apOp (prodSetA 2 kX kY kZ) (prodSetB φ r)),
            IsLinearlyConvergentTo u xBar (Real.sqrt (5 / 8))) := by
  let ρ : Fin 2 → ℝ := fun d ↦ if d = 0 then 999 / 1000 else 1001 / 1000
  set B := wSetB ρ; set T := apOp wSetA B
  have ⟨hρ₀, hρ₁, havg⟩ : 0 ≤ ρ 0 ∧ 0 ≤ ρ 1 ∧ (ρ 0 + ρ 1) / 2 = 1 := by norm_num [ρ]
  have hdft_z0 := Matrix.unitaryDFT2D_mulVec_conjTranspose_self 2 2 (fun _ ↦ (1 : ℂ))
  have hz0_ne : ∀ ξ, (wDFT *ᵥ witnessZ0) ξ ≠ 0 := fun ξ ↦ by rw [hdft_z0]; exact one_ne_zero
  have hemp : wSetA ∩ B = ∅ := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro huA huB
    obtain ⟨x, -, rfl⟩ := (Metric.mem_diagSet_iff (Fin 2)).mp (mem_prodSetA_iff.mp huA)
    have h0 := sum_norm_sq_propOp (witnessPhi 0) x; have h1 := sum_norm_sq_propOp (witnessPhi 1) x
    have hx0 := mem_prodSetB_iff.mp huB 0; have hx1 := mem_prodSetB_iff.mp huB 1
    rw [Metric.diagVec_apply] at hx0 hx1
    simp_rw [mem_omegaDiv_iff.mp hx0] at h0; simp_rw [mem_omegaDiv_iff.mp hx1] at h1
    have heq := h0.trans h1.symm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, ρ, ↓reduceIte, one_ne_zero] at heq; norm_num at heq
  have haHat_A : witnessAHat ∈ wSetA := mem_prodSetA_iff.mpr ((Metric.mem_diagSet_iff (Fin 2)).mpr
    ⟨witnessXHat, mem_omegaZero_iff.mpr ⟨witnessZ0, rfl⟩, rfl⟩)
  have hunit_eq : witnessUnitField witnessZ0 = witnessAHat := by
    dsimp only [witnessUnitField]; congr 3; ext ξ; rw [hdft_z0]; simp
  have hap_aHat := witness_apOp_eq_singleton hρ₀ hρ₁ havg hz0_ne; rw [hunit_eq] at hap_aHat
  set bHat : HighNAFieldProd 2 2 := WithLp.toLp 2 fun d ↦ wMod (wDFTᴴ *ᵥ fun ξ ↦
    ((ρ d / ‖(wDFT *ᵥ witnessZ0) ξ‖ : ℝ) : ℂ) * (wDFT *ᵥ witnessZ0) ξ)
  have hbHat_proj : metricProjSet B witnessAHat = {bHat} := hap_aHat.1
  have haHat_fix : witnessAHat ∈ setValuedFix T := mem_setValuedFix_iff.mpr
    (by change witnessAHat ∈ apOp wSetA B witnessAHat; rw [hap_aHat.2]; exact Set.mem_singleton _)
  have hbHat_B := Metric.metricProjSet_subset B witnessAHat (hbHat_proj ▸ Set.mem_singleton bHat)
  have hbHat_eq : ∀ d : Fin 2, bHat d = ρ d • witnessXHat := fun d ↦ by
    change wMod _ = ρ d • wMod witnessZ0; rw [← polModulateField_smul_real]; congr 1
    have hw : (fun ξ ↦ ((ρ d / ‖(wDFT *ᵥ witnessZ0) ξ‖ : ℝ) : ℂ) * (wDFT *ᵥ witnessZ0) ξ) =
        ((ρ d : ℂ) • fun _ : Fin 2 × Fin 2 ↦ 1) := by ext ξ; rw [hdft_z0]; simp
    rw [hw, Matrix.mulVec_smul]; ext ξ; simp [Complex.real_smul]
  have hbHat_amp_sq : ∀ d ξ, propAmp (witnessPhi d) (bHat d) ξ ^ 2 = 2 * ρ d ^ 2 := fun d ξ ↦
    (propAmp_sq _ _ _).trans (mem_omegaDiv_iff.mp (mem_prodSetB_iff.mp hbHat_B d) ξ)
  have hG_bHat : ∀ d ξ, propAmp (witnessPhi d) (bHat d) ξ ≠ 0 := fun d ξ h0 ↦ by
    have hsq := hbHat_amp_sq d ξ; rw [h0] at hsq; fin_cases d <;> norm_num [ρ] at hsq
  have hball1_unp : ball bHat 1 ⊆ unpSet B := by
    intro w hw; dsimp only [B, wSetB]
    rw [prodSetB_def, Metric.unpSet_piLpSet, Metric.mem_piLpSet_iff]
    intro d; refine omegaDivProxNhds_subset_unpSet (mem_prodSetB_iff.mp hbHat_B d) (hG_bHat d) ?_
    rw [mem_omegaDivProxNhds_iff]; intro ξ
    have hd : ‖w - bHat‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_lt : ‖w - bHat‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w - bHat)]
    have h2 := Finset.single_le_sum (f := fun ζ : Fin 2 × Fin 2 ↦
      ∑ c : PolIndex, ‖propOp (witnessPhi d) (w d - bHat d) c ζ‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ξ)
    have h4 : ‖w d - bHat d‖ ^ 2 ≤ ‖w - bHat‖ ^ 2 := by
      rw [← PiLp.sub_apply, norm_sq_highNAFieldProd]
      exact Finset.single_le_sum (f := fun d' : Fin 2 ↦ ‖(w - bHat) d'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ d)
    have hgt1 : 1 < propAmp (witnessPhi d) (bHat d) ξ ^ 2 := by
      rw [hbHat_amp_sq]; fin_cases d <;> norm_num [ρ]
    nlinarith [propAmp_sq (witnessPhi d) (w d - bHat d) ξ,
      sum_norm_sq_propOp (witnessPhi d) (w d - bHat d),
      propAmp_nonneg (witnessPhi d) (w d - bHat d) ξ, propAmp_nonneg (witnessPhi d) (bHat d) ξ]
  set U := ball bHat (1 / 72)
  have haa_U : IsAlmostAveragedOn T U (1 / 8) (2 / 3) := by
    have h := isAlmostAveragedOn_apOp_of_ball_subset_unpSet_prodSetB witnessKX witnessKY witnessKZ
      hbHat_B zero_lt_one hball1_unp (by norm_num : (0 : ℝ) < 1 / 8)
    rwa [show ((1 / 8 : ℝ) * 1) / (8 * (1 + 1 / 8)) = 1 / 72 by norm_num] at h
  have hxHat_norm_sq : ‖witnessXHat‖ ^ 2 = 8 := by
    rw [norm_sq_polModulateField witness_k_unit witness_k_den,
      ← Matrix.sum_norm_sq_unitaryDFT2D_mulVec 2 2 witnessZ0, hdft_z0]; simp; norm_num
  have hdist_ab : dist witnessAHat bHat = 1 / 250 := by
    have hsq : dist witnessAHat bHat ^ 2 = (1 / 250 : ℝ) ^ 2 := by
      rw [dist_eq_norm, norm_sq_highNAFieldProd, Fin.sum_univ_two]
      have hsub : ∀ d : Fin 2, (witnessAHat - bHat) d = (1 - ρ d) • witnessXHat := fun d ↦ by
        rw [PiLp.sub_apply, hbHat_eq d, sub_smul, one_smul]; simp [dupField_def]
      rw [hsub 0, hsub 1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, hxHat_norm_sq]; norm_num [ρ]
    nlinarith [hsq, dist_nonneg (x := witnessAHat) (y := bHat)]
  have haHat_U : witnessAHat ∈ U := Metric.mem_ball.mpr (by linarith)
  have hU_sub_ball2 : U ⊆ ball witnessAHat 2 := fun u hu ↦ Metric.mem_ball.mpr <| by
    linarith [dist_triangle u bHat witnessAHat, Metric.mem_ball.mp hu,
      dist_comm witnessAHat bHat ▸ hdist_ab]
  have hsubreg_U : IsMetricallySubregularOn (setValuedResidual T) U 0 wSetA 1 :=
    (witness_subregular_ball hρ₀ hρ₁ havg).mono_set hU_sub_ball2
  set U' : Set (HighNAFieldProd 2 2) :=
    ball witnessAHat (1 / 300) ∪ (setValuedFix T ∩ wSetA ∩ ball witnessAHat (1 / 150)) ∪ (U \ wSetA)
  have hU'_sub_U : U' ⊆ U := by
    rintro u ((hu1 | hu2) | hu3); · exact Metric.mem_ball.mpr (by
      linarith [dist_triangle u witnessAHat bHat, Metric.mem_ball.mp hu1, hdist_ab])
    · exact Metric.mem_ball.mpr (by
        linarith [dist_triangle u witnessAHat bHat, Metric.mem_ball.mp hu2.2, hdist_ab])
    · exact hu3.1
  have hU'_nhds : U' ∈ nhds bHat := Filter.mem_of_superset
    ((Metric.isOpen_ball.sdiff (isClosed_prodSetA 2 _ _ _)).mem_nhds
      ⟨Metric.mem_ball_self (by norm_num), fun hbA ↦ hemp.subset ⟨hbA, hbHat_B⟩⟩)
    Set.subset_union_right
  have haHat_U' : witnessAHat ∈ U' := Or.inl (Or.inl (Metric.mem_ball_self (by norm_num)))
  have hAU'_iff : ∀ u, u ∈ wSetA ∩ U' ↔ u ∈ wSetA ∩ ball witnessAHat (1 / 300) ∨
      u ∈ setValuedFix T ∩ wSetA ∩ ball witnessAHat (1 / 150) := fun u ↦
    ⟨fun ⟨huA, h⟩ ↦ h.elim (fun h12 ↦ h12.elim (fun h1 ↦ Or.inl ⟨huA, h1⟩) Or.inr)
      fun h3 ↦ absurd huA h3.2,
     fun h ↦ h.elim (fun ⟨huA, h1⟩ ↦ ⟨huA, Or.inl (Or.inl h1)⟩)
      fun h2 ↦ ⟨h2.1.2, Or.inl (Or.inr h2)⟩⟩
  have hinv_U' : setValuedImage T (wSetA ∩ U') ⊆ U' := by
    rintro v hv; obtain ⟨u, huAU', hvu⟩ := mem_setValuedImage_iff.mp hv
    obtain ⟨x, hx, rfl⟩ := (Metric.mem_diagSet_iff (Fin 2)).mp (mem_prodSetA_iff.mp huAU'.1)
    obtain ⟨z, rfl⟩ := mem_omegaZero_iff.mp hx; set u₀ := dupField 2 (wMod z)
    have hz_ne := witness_dft_ne_zero_of_mem_ball (hU_sub_ball2 (hU'_sub_U huAU'.2))
    have hap : T u₀ = {witnessUnitField z} := (witness_apOp_eq_singleton hρ₀ hρ₁ havg hz_ne).2
    have hv_eq : v = witnessUnitField z := by
      have hv_mem : v ∈ T u₀ := hvu; rwa [hap, Set.mem_singleton_iff] at hv_mem
    rcases (hAU'_iff u₀).mp huAU' with ⟨-, hu300⟩ | ⟨⟨hu_fix, huA⟩, hu150⟩
    · have hfejer := (isPointwiseAlmostAveragedAt_iff.mp
        ((isAlmostAveragedOn_iff.mp haa_U) witnessAHat haHat_U)) witnessAHat
        (mem_setValuedFix_iff.mp haHat_fix) u₀ (hU'_sub_U huAU'.2) v hvu
      have hv150 : v ∈ ball witnessAHat (1 / 150) := by
        rw [Metric.mem_ball, dist_eq_norm] at hu300 ⊢
        nlinarith [hfejer, sq_nonneg ‖(v - u₀) - (witnessAHat - witnessAHat)‖,
          norm_nonneg (u₀ - witnessAHat), norm_nonneg (v - witnessAHat)]
      exact Or.inl (Or.inr ⟨hv_eq ▸ witnessUnitField_mem_fix hρ₀ hρ₁ havg hz_ne, hv150⟩)
    · have hu_self : u₀ = witnessUnitField z := by
        have hmem := mem_setValuedFix_iff.mp hu_fix; rwa [hap, Set.mem_singleton_iff] at hmem
      rw [hv_eq, ← hu_self]; exact Or.inl (Or.inr ⟨⟨hu_fix, huA⟩, hu150⟩)
  have hloc_U' : ∀ x ∈ wSetA ∩ U', infDist x (setValuedFix T ∩ wSetA) =
      infDist x (setValuedFix T ∩ wSetA ∩ U') := by
    intro x hx; have haS₀ : witnessAHat ∈ setValuedFix T ∩ wSetA ∩ U' :=
      ⟨⟨haHat_fix, haHat_A⟩, haHat_U'⟩
    refine le_antisymm (Metric.infDist_le_infDist_of_subset Set.inter_subset_left
      ⟨witnessAHat, haS₀⟩) ?_
    rcases (hAU'_iff x).mp hx with ⟨-, hx300⟩ | ⟨⟨hx_fix, hxA⟩, hx150⟩
    · refine (Metric.le_infDist (⟨witnessAHat, haHat_fix, haHat_A⟩ :
        (setValuedFix T ∩ wSetA).Nonempty)).mpr fun y hy ↦ ?_
      by_cases hy150 : y ∈ ball witnessAHat (1 / 150)
      · exact Metric.infDist_le_dist_of_mem ⟨hy, Or.inl (Or.inr ⟨hy, hy150⟩)⟩
      · have hy_ge : 1 / 150 ≤ dist y witnessAHat :=
          not_lt.mp (by simpa [Metric.mem_ball] using hy150)
        linarith [show dist y witnessAHat ≤ dist x y + dist x witnessAHat by
            simpa [dist_comm] using dist_triangle y x witnessAHat,
          Metric.mem_ball.mp hx300, Metric.infDist_le_dist_of_mem (x := x) haS₀]
    · have hxS₀ : x ∈ setValuedFix T ∩ wSetA ∩ U' :=
        ⟨⟨hx_fix, hxA⟩, Or.inl (Or.inr ⟨⟨hx_fix, hxA⟩, hx150⟩)⟩
      rw [le_antisymm ((Metric.infDist_le_dist_of_mem (x := x) hxS₀).trans_eq (dist_self x))
        Metric.infDist_nonneg]
      exact Metric.infDist_nonneg
  have hconv_U' := (linear_convergence_apOp_inconsistent witnessKX witnessKY witnessKZ haHat_A
    haHat_fix hbHat_proj hG_bHat (by norm_num : (0 : ℝ) < 1 / 8) hU'_nhds
    (haa_U.mono_set hU'_sub_U) haHat_U' hinv_U' hloc_U' witness_rate_lt
    (hsubreg_U.mono_set hU'_sub_U)).2.2
  rw [witness_rate_eq] at hconv_U'
  exact ⟨witnessKX, witnessKY, witnessKZ, witnessPhi, fun d _ ↦ 2 * ρ d ^ 2, witnessAHat, bHat, U,
    U', witness_k_unit, witness_k_den, by norm_num [polWeight_polXZ, witnessKX], witnessPhi_ne,
    hemp, haHat_A, haHat_fix, hbHat_proj, hG_bHat, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num), haHat_U, haa_U, hsubreg_U, hU'_nhds, haHat_U', hinv_U',
    hconv_U'⟩

end Papers.arxiv_2107_10062
