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

public import Papers.arxiv_2107_10062.Feasibility

/-!
# High-NA Phase Retrieval: Prox-Regularity Geometry

Formalizes Section 5 (``, "Geometry of high-NA phase retrieval") of
`arXiv:2107.10062`, proving local prox-regularity (local single-valuedness of the metric
projection) for all single-space and product-space constraint sets in the unknown-amplitude and
known-amplitude high-numerical-aperture phase retrieval feasibility models.

## Main declarations

* `Papers.arxiv_2107_10062.isLocallyProxRegularAt_iff_eventually_subsingleton_metricProjSet` and
  `isLocallyProxRegularOn_iff_forall_eventually_subsingleton_metricProjSet`:
  equivalence in a proper pseudometric space between local single-valuedness (`Set.Subsingleton`)
  of `Metric.metricProjSet` and `Metric.IsLocallyProxRegularAt` / `Metric.IsLocallyProxRegularOn`.
* `Papers.arxiv_2107_10062.isLocallyProxRegularOn_omegaZero`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularOn_prodSetA`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularOn_diagSetD`: global local prox-regularity of the
  closed convex linear subspaces $\Omega_0$, $A$, and $D$.
* `Papers.arxiv_2107_10062.dupProxNhds`, `Papers.arxiv_2107_10062.dupProxNhds_mem_nhds`,
  `Papers.arxiv_2107_10062.dupProxNhds_subset_unpSet_diagSet`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularAt_dupField_iff`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularAt_piLpSet_highNA_iff`: explicit duplication
  neighborhood $\mathcal{U}$ and prox-regularity preservation under diagonal duplication and
  finite $\ell^2$ products.
* `Papers.arxiv_2107_10062.omegaDivProxNhds`,
  `Papers.arxiv_2107_10062.omegaDivProxNhds_mem_nhds`,
  `Papers.arxiv_2107_10062.propAmp_add_ge`,
  `Papers.arxiv_2107_10062.propAmp_ne_zero_of_mem_omegaDivProxNhds`,
  `Papers.arxiv_2107_10062.omegaDivProxNhds_subset_unpSet`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularAt_omegaDiv`: neighborhood $U_d$, reverse-triangle
  bound, and local prox-regularity of $\Omega_d$ where $\mathcal{G}_\varphi(\hat{x}) \neq 0$.
* `Papers.arxiv_2107_10062.chiProxNhds`, `Papers.arxiv_2107_10062.chiProxNhds_mem_nhds`,
  `Papers.arxiv_2107_10062.norm_sum_polWeight_amp_mul_gt_zero_of_mem_chiProxNhds`,
  `Papers.arxiv_2107_10062.chiProxNhds_subset_unpSet_chiSet`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularAt_chiSet`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularOn_chiSet`: neighborhood $U_\chi$, Cauchy--Schwarz
  positivity, and local prox-regularity of $\chi$ when $\mathcal{A}$ is nonzero everywhere.
* `Papers.arxiv_2107_10062.isLocallyProxRegularAt_prodSetAChi`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularOn_prodSetAChi`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularAt_prodSetB`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularAt_prodSetBPlus`,
  `Papers.arxiv_2107_10062.isLocallyProxRegularAt_prodSetBChi`,
  `Papers.arxiv_2107_10062.exists_nontrivial_highNA_proxRegular`: local prox-regularity of
  $A_\chi$, $B$, $B^+$, and $B_\chi$, and a non-degenerate $(n = 2, m = 2)$ high-NA witness.

## Source correspondence

`manuscript.tex` (`arXiv:2107.10062`), Section 5
(``):
* ``: `isLocallyProxRegularAt_iff_eventually_subsingleton_metricProjSet`,
  `isLocallyProxRegularOn_iff_forall_eventually_subsingleton_metricProjSet`.
* ``: `isLocallyProxRegularOn_omegaZero`, `isLocallyProxRegularOn_prodSetA`,
  `isLocallyProxRegularOn_diagSetD`.
* ``, ``,
  ``: `dupProxNhds`, `mem_dupProxNhds_iff`,
  `dupProxNhds_mem_nhds`, `dupProxNhds_subset_unpSet_diagSet`,
  `isLocallyProxRegularAt_dupField_iff`, `isLocallyProxRegularAt_piLpSet_highNA_iff`.
* ``, ``, ``:
  `omegaDivProxNhds`, `omegaDivProxNhds_mem_nhds`, `propAmp_add_ge`,
  `propAmp_ne_zero_of_mem_omegaDivProxNhds`, `omegaDivProxNhds_subset_unpSet`,
  `isLocallyProxRegularAt_omegaDiv`.
* ``, ``, ``: `chiProxNhds`,
  `chiProxNhds_mem_nhds`, `norm_sum_polWeight_amp_mul_gt_zero_of_mem_chiProxNhds`,
  `chiProxNhds_subset_unpSet_chiSet`, `isLocallyProxRegularAt_chiSet`,
  `isLocallyProxRegularOn_chiSet`.
* ``: `isLocallyProxRegularAt_prodSetAChi`,
  `isLocallyProxRegularOn_prodSetAChi`.
* `` (``,
  ``, ``):
  `isLocallyProxRegularAt_prodSetB`, `isLocallyProxRegularAt_prodSetBPlus`,
  `isLocallyProxRegularAt_prodSetBChi`.

## Formalization Notes

None in this module (`omegaDiv` uses the repaired single-$E_c$ intensity constraint from
`Papers/arxiv_2107_10062/Feasibility.lean`; see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators InnerProductSpace Matrix Real

namespace Papers.arxiv_2107_10062

/-! ### 1. Single-Valuedness Characterization of Local Prox-Regularity -/

private lemma mem_unpSet_iff_subsingleton_metricProjSet
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {S : Set X}
    (hS_ne : S.Nonempty) (hS : IsClosed S) {x : X} :
    x ∈ Metric.unpSet S ↔ (Metric.metricProjSet S x).Subsingleton := by
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
  refine ⟨fun ⟨p, _, huniq⟩ q₁ hq₁ q₂ hq₂ ↦ (huniq q₁ hq₁).trans (huniq q₂ hq₂).symm, fun hsub ↦ ?_⟩
  obtain ⟨p, hp⟩ := Metric.metricProjSet_nonempty hS_ne hS x
  exact ⟨p, hp, fun q hq ↦ hsub hq hp⟩

/-- In a proper pseudometric space, a closed set $S$ is locally prox-regular at $\hat{x}$ if and
only if $\hat{x} \in S$ and the metric projection set $\Pi_S(x)$ is single-valued
(`Set.Subsingleton`) for all $x$ in a neighborhood of $\hat{x}$. -/
theorem isLocallyProxRegularAt_iff_eventually_subsingleton_metricProjSet
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {S : Set X} (hS : IsClosed S) {xHat : X} :
    Metric.IsLocallyProxRegularAt S xHat ↔
      xHat ∈ S ∧ ∀ᶠ x in nhds xHat, (Metric.metricProjSet S x).Subsingleton := by
  rw [Metric.isLocallyProxRegularAt_iff]
  refine and_congr_right fun hxHat ↦ ?_
  have heq : Metric.unpSet S = {x | (Metric.metricProjSet S x).Subsingleton} :=
    Set.ext fun _ ↦ mem_unpSet_iff_subsingleton_metricProjSet ⟨xHat, hxHat⟩ hS
  rw [heq]; rfl

/-- In a proper pseudometric space, a closed set $S$ is globally locally prox-regular on $S$ if and
only if at every point $\hat{x} \in S$ the metric projection set $\Pi_S(x)$ is eventually
single-valued near $\hat{x}$. -/
theorem isLocallyProxRegularOn_iff_forall_eventually_subsingleton_metricProjSet
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {S : Set X} (hS : IsClosed S) :
    Metric.IsLocallyProxRegularOn S ↔
      ∀ xHat ∈ S, ∀ᶠ x in nhds xHat, (Metric.metricProjSet S x).Subsingleton := by
  rw [Metric.isLocallyProxRegularOn_iff]
  refine forall₂_congr fun xHat hxHat ↦ ?_
  rw [isLocallyProxRegularAt_iff_eventually_subsingleton_metricProjSet hS]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxHat, h⟩⟩

/-! ### 2. Prox-Regularity of Closed Convex Subspaces $\Omega_0$, $A$, and $D$ -/

/-- Global local prox-regularity of the unknown-amplitude pupil subspace $\Omega_0$. -/
theorem isLocallyProxRegularOn_omegaZero {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) :
    Metric.IsLocallyProxRegularOn (omegaZero kX kY kZ) :=
  Metric.isLocallyProxRegularOn_of_isClosed_convex
    (isClosed_omegaZero kX kY kZ) (convex_omegaZero kX kY kZ)

/-- Global local prox-regularity of the duplicated unknown-amplitude subspace $A = [\Omega_0]_m$. -/
theorem isLocallyProxRegularOn_prodSetA {n : ℕ} (m : ℕ) (kX kY kZ : Fin n × Fin n → ℝ) :
    Metric.IsLocallyProxRegularOn (prodSetA m kX kY kZ) :=
  Metric.isLocallyProxRegularOn_of_isClosed_convex
    (isClosed_prodSetA m kX kY kZ) (convex_prodSetA m kX kY kZ)

/-- Global local prox-regularity of the diagonal subspace $D = [\mathcal{H}]_k$. -/
theorem isLocallyProxRegularOn_diagSetD (n k : ℕ) :
    Metric.IsLocallyProxRegularOn (diagSetD n k) :=
  Metric.isLocallyProxRegularOn_of_isClosed_convex
    (isClosed_diagSetD n k) (convex_diagSetD n k)

/-! ### 3. Prox-Regularity under Diagonal Duplication and Product Spaces -/

/-- Explicit duplication neighborhood
$\mathcal{U} = \{w = [\hat{x}]_m + r \in \mathcal{H}^m \mid
  \hat{x} + \frac{1}{m} \sum_{k=1}^m r_k \in U\}$ lifting a neighborhood $U \subseteq \mathcal{H}$
of $\hat{x}$ to $\mathcal{H}^m$. -/
noncomputable def dupProxNhds (m : ℕ) {n : ℕ} (xHat : HighNAField n)
    (U : Set (HighNAField n)) : Set (HighNAFieldProd n m) :=
  {w | xHat + Metric.piLpAvg (w - dupField m xHat) ∈ U}

theorem dupProxNhds_def (m : ℕ) {n : ℕ} (xHat : HighNAField n) (U : Set (HighNAField n)) :
    dupProxNhds m xHat U = {w | xHat + Metric.piLpAvg (w - dupField m xHat) ∈ U} := by rfl

/-- For `[NeZero m]`, membership in `dupProxNhds m xHat U` is equivalent to the coordinate average
$\overline{w} = \frac{1}{m} \sum_{k=1}^m w_k$ belonging to $U$. -/
@[simp, grind =] theorem mem_dupProxNhds_iff {n m : ℕ} [NeZero m] {xHat : HighNAField n}
    {U : Set (HighNAField n)} {w : HighNAFieldProd n m} :
    w ∈ dupProxNhds m xHat U ↔ Metric.piLpAvg w ∈ U := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  change xHat + Metric.piLpAvg (w - Metric.diagVec (Fin m) xHat) ∈ U ↔ Metric.piLpAvg w ∈ U
  have havg : xHat + Metric.piLpAvg (w - Metric.diagVec (Fin m) xHat) = Metric.piLpAvg w := by
    rw [sub_eq_add_neg, Metric.piLpAvg_add,
      show (-Metric.diagVec (Fin m) xHat : HighNAFieldProd n m) =
        (-1 : ℝ) • Metric.diagVec (Fin m) xHat by rw [neg_one_smul],
      Metric.piLpAvg_smul, Metric.piLpAvg_diagVec, neg_one_smul]
    abel
  rw [havg]

/-- For `[NeZero m]`, `dupProxNhds m xHat U` coincides with $\{w \mid \overline{w} \in U\}$. -/
theorem dupProxNhds_eq_preimage_piLpAvg {n m : ℕ} [NeZero m] (xHat : HighNAField n)
    (U : Set (HighNAField n)) :
    dupProxNhds m xHat U = {w | Metric.piLpAvg w ∈ U} :=
  Set.ext fun _ ↦ mem_dupProxNhds_iff

/-- If $U$ is a neighborhood of $\hat{x}$ in $\mathcal{H}$, then `dupProxNhds m xHat U` is a
neighborhood of $[\hat{x}]_m$ in $\mathcal{H}^m$. -/
theorem dupProxNhds_mem_nhds {n m : ℕ} {xHat : HighNAField n} {U : Set (HighNAField n)}
    (hU : U ∈ nhds xHat) :
    dupProxNhds m xHat U ∈ nhds (dupField m xHat) := by
  have hcont : Continuous (fun w : HighNAFieldProd n m ↦
      xHat + Metric.piLpAvg (w - dupField m xHat)) :=
    continuous_const.add (Metric.continuous_piLpAvg.comp (continuous_id.sub continuous_const))
  have hval : xHat + Metric.piLpAvg (dupField m xHat - dupField m xHat) = xHat := by
    rw [sub_self, Metric.piLpAvg_zero, add_zero]
  exact hcont.continuousAt.preimage_mem_nhds (hval.symm ▸ hU)

/-- For `[NeZero m]`, if $U \subseteq \mathrm{Unp}(\Omega)$, then `dupProxNhds m xHat U` is
contained in $\mathrm{Unp}([\Omega]_m)$. -/
theorem dupProxNhds_subset_unpSet_diagSet {n m : ℕ} [NeZero m] (xHat : HighNAField n)
    {Ω U : Set (HighNAField n)} (hU : U ⊆ Metric.unpSet Ω) :
    dupProxNhds m xHat U ⊆ Metric.unpSet (Metric.diagSet (Fin m) Ω) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  intro w hw
  rw [Metric.unpSet_diagSet, Set.mem_preimage]
  exact hU (mem_dupProxNhds_iff.mp hw)

/-- Duplication invariance of local prox-regularity on `HighNAFieldProd n m` for `[NeZero m]`:
$[\Omega]_m$ is locally prox-regular at $[\hat{x}]_m$ if and only if $\Omega$ is locally
prox-regular at $\hat{x}$. -/
theorem isLocallyProxRegularAt_dupField_iff {n m : ℕ} [NeZero m]
    {Ω : Set (HighNAField n)} {xHat : HighNAField n} :
    Metric.IsLocallyProxRegularAt (Metric.diagSet (Fin m) Ω) (dupField m xHat) ↔
      Metric.IsLocallyProxRegularAt Ω xHat := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  exact Metric.isLocallyProxRegularAt_diagSet_iff

/-- Componentwise characterization of local prox-regularity for product sets in
`HighNAFieldProd n p`: $\prod_{k=1}^p \Omega_k$ is locally prox-regular at
$(\hat{x}_1, \dots, \hat{x}_p)$ if and only if each $\Omega_k$ is locally prox-regular at
$\hat{x}_k$. -/
theorem isLocallyProxRegularAt_piLpSet_highNA_iff {n p : ℕ}
    {Ω : Fin p → Set (HighNAField n)} {xHat : HighNAFieldProd n p} :
    Metric.IsLocallyProxRegularAt (Metric.piLpSet Ω) xHat ↔
      ∀ k : Fin p, Metric.IsLocallyProxRegularAt (Ω k) (xHat k) :=
  Metric.isLocallyProxRegularAt_piLpSet_iff

/-! ### 4. Local Prox-Regularity of the Phase-Diversity Intensity Set $\Omega_d$ -/

private lemma continuous_sum_univ_geom {X ι M : Type*} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {f : ι → X → M}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  exact Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ by
    simp_rw [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma propAmp_zero_apply {n : ℕ} (φ : Fin n × Fin n → ℝ) (ξ : Fin n × Fin n) :
    propAmp φ 0 ξ = 0 :=
  (propAmp_eq_zero_iff φ 0 ξ).mpr fun _ ↦ by simp

/-- Explicit neighborhood $U_d = \{x \in \mathcal{H} \mid
  \forall \xi,\; \mathcal{G}_\varphi(x - \hat{x})[\xi] < \mathcal{G}_\varphi(\hat{x})[\xi]\}$
around $\hat{x}$ on which $P_{\Omega_d}$ is single-valued. -/
noncomputable def omegaDivProxNhds {n : ℕ} (φ : Fin n × Fin n → ℝ)
    (xHat : HighNAField n) : Set (HighNAField n) :=
  {x | ∀ ξ, propAmp φ (x - xHat) ξ < propAmp φ xHat ξ}

theorem omegaDivProxNhds_def {n : ℕ} (φ : Fin n × Fin n → ℝ) (xHat : HighNAField n) :
    omegaDivProxNhds φ xHat = {x | ∀ ξ, propAmp φ (x - xHat) ξ < propAmp φ xHat ξ} := by rfl

@[simp, grind =] theorem mem_omegaDivProxNhds_iff {n : ℕ} {φ : Fin n × Fin n → ℝ}
    {xHat x : HighNAField n} :
    x ∈ omegaDivProxNhds φ xHat ↔ ∀ ξ, propAmp φ (x - xHat) ξ < propAmp φ xHat ξ := by rfl

/-- When $\mathcal{G}_\varphi(\hat{x})$ is nonzero everywhere, `omegaDivProxNhds φ xHat` is a
neighborhood of $\hat{x}$ in $\mathcal{H}$. -/
theorem omegaDivProxNhds_mem_nhds {n : ℕ} {φ : Fin n × Fin n → ℝ} {xHat : HighNAField n}
    (hG : ∀ ξ, propAmp φ xHat ξ ≠ 0) :
    omegaDivProxNhds φ xHat ∈ nhds xHat := by
  have heq : omegaDivProxNhds φ xHat =
      ⋂ ξ : Fin n × Fin n, {x : HighNAField n | propAmp φ (x - xHat) ξ < propAmp φ xHat ξ} := by
    ext x; simp
  rw [heq, Filter.iInter_mem]
  intro ξ
  have hpos : 0 < propAmp φ xHat ξ := lt_of_le_of_ne (propAmp_nonneg φ xHat ξ) (hG ξ).symm
  have hcont : Continuous (fun x : HighNAField n ↦ propAmp φ (x - xHat) ξ) :=
    ((continuous_apply ξ).comp (continuous_propAmp φ)).comp (continuous_id.sub continuous_const)
  have hmem : propAmp φ (xHat - xHat) ξ < propAmp φ xHat ξ := by
    rw [sub_self, propAmp_zero_apply]; exact hpos
  exact (isOpen_lt hcont continuous_const).mem_nhds hmem

/-- Pointwise reverse-triangle lower bound for the propagated amplitude $\mathcal{G}_\varphi$:
$\sqrt{\sum_{c \in \mathcal{I}} (|M_\varphi(\hat{x})_c[\xi]| - |M_\varphi(r)_c[\xi]|)^2}
  \le \mathcal{G}_\varphi(\hat{x} + r)[\xi]$. -/
theorem propAmp_add_ge {n : ℕ} (φ : Fin n × Fin n → ℝ) (xHat r : HighNAField n)
    (ξ : Fin n × Fin n) :
    Real.sqrt (∑ c : PolIndex, (‖propOp φ xHat c ξ‖ - ‖propOp φ r c ξ‖) ^ 2) ≤
      propAmp φ (xHat + r) ξ := by
  rw [propAmp_apply]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ ↦ ?_)
  have hadd : propOp φ (xHat + r) c ξ = propOp φ xHat c ξ + propOp φ r c ξ := by
    rw [propOp_add]; rfl
  rw [hadd, ← sq_abs (‖propOp φ xHat c ξ‖ - ‖propOp φ r c ξ‖)]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2
  · have h := norm_sub_le (propOp φ xHat c ξ + propOp φ r c ξ) (propOp φ xHat c ξ)
    rw [add_sub_cancel_left] at h; linarith
  · have h := norm_sub_le (propOp φ xHat c ξ + propOp φ r c ξ) (propOp φ r c ξ)
    rw [add_sub_cancel_right] at h; linarith

/-- Every field $x \in U_d$ (`omegaDivProxNhds φ xHat`) has everywhere-nonzero propagated
amplitude $\mathcal{G}_\varphi(x)[\xi] \neq 0$. -/
theorem propAmp_ne_zero_of_mem_omegaDivProxNhds {n : ℕ} {φ : Fin n × Fin n → ℝ}
    {xHat x : HighNAField n} (hx : x ∈ omegaDivProxNhds φ xHat) (ξ : Fin n × Fin n) :
    propAmp φ x ξ ≠ 0 := by
  intro hzero
  have hge := propAmp_add_ge φ xHat (x - xHat) ξ
  rw [add_sub_cancel, hzero] at hge
  have hsum_eq : ∑ c : PolIndex, (‖propOp φ xHat c ξ‖ - ‖propOp φ (x - xHat) c ξ‖) ^ 2 = 0 :=
    (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
      (le_antisymm hge (Real.sqrt_nonneg _))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_eq
  have hnorm_eq : ∀ c : PolIndex, ‖propOp φ xHat c ξ‖ = ‖propOp φ (x - xHat) c ξ‖ := fun c ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hall c (Finset.mem_univ c)))
  have hamp_eq : propAmp φ xHat ξ = propAmp φ (x - xHat) ξ := by simp_rw [propAmp_apply, hnorm_eq]
  exact lt_irrefl _ (hamp_eq ▸ mem_omegaDivProxNhds_iff.mp hx ξ)

private noncomputable def pixelChannelSwapLIE (n : ℕ) :
    HighNAField n ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin n × Fin n ↦ EuclideanSpace ℂ PolIndex) where
  toFun x := WithLp.toLp 2 fun ξ ↦ WithLp.toLp 2 fun c ↦ x c ξ
  invFun y := WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun ξ ↦ y ξ c
  map_add' _ _ := by ext ξ c; rfl
  map_smul' _ _ := by ext ξ c; rfl
  left_inv _ := by ext c ξ; rfl
  right_inv _ := by ext ξ c; rfl
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 fun ξ ↦ WithLp.toLp 2 fun c ↦ x c ξ :
        PiLp 2 (fun _ : Fin n × Fin n ↦ EuclideanSpace ℂ PolIndex))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, norm_sq_highNAField, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ _ ↦ EuclideanSpace.norm_sq_eq _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For `[NeZero n]`, if $\hat{x} \in \Omega_d$ has everywhere-nonzero propagated amplitude
$\mathcal{G}_\varphi(\hat{x})$, then $U_d \subseteq \mathrm{Unp}(\Omega_d)$. -/
theorem omegaDivProxNhds_subset_unpSet {n : ℕ} [NeZero n] {φ r : Fin n × Fin n → ℝ}
    {xHat : HighNAField n} (hxHat : xHat ∈ omegaDiv φ r) (hG : ∀ ξ, propAmp φ xHat ξ ≠ 0) :
    omegaDivProxNhds φ xHat ⊆ Metric.unpSet (omegaDiv φ r) := by
  have hr_pos : ∀ ξ, 0 < r ξ := fun ξ ↦ by
    rw [← mem_omegaDiv_iff.mp hxHat ξ, ← propAmp_sq]
    exact sq_pos_of_ne_zero (hG ξ)
  let e : PiLp 2 (fun _ : Fin n × Fin n ↦ EuclideanSpace ℂ PolIndex) ≃ₗᵢ[ℝ] HighNAField n :=
    (pixelChannelSwapLIE n).symm.trans (propOpLIE φ).symm
  have homega : omegaDiv φ r =
      e '' Metric.piLpSet (fun ξ : Fin n × Fin n ↦
        Metric.sphere (0 : EuclideanSpace ℂ PolIndex) (Real.sqrt (r ξ))) := by
    rw [← image_propOpLIE_symm_sphereSet φ r]
    ext x; simp only [Set.mem_image, e, LinearIsometryEquiv.trans_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨pixelChannelSwapLIE n y, Metric.mem_piLpSet_iff.mpr fun ξ ↦ ?_,
        congrArg (propOpLIE φ).symm ((pixelChannelSwapLIE n).symm_apply_apply y)⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖pixelChannelSwapLIE n y ξ‖ ^ 2 = r ξ := by
        rw [EuclideanSpace.norm_sq_eq]; exact mem_sphereSet_iff.mp hy ξ
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(pixelChannelSwapLIE n).symm z, mem_sphereSet_iff.mpr fun ξ ↦ ?_, rfl⟩
      have hzξ : ‖z ξ‖ = Real.sqrt (r ξ) := by
        simpa [Metric.mem_sphere, dist_zero_right] using Metric.mem_piLpSet_iff.mp hz ξ
      have hsq : ‖z ξ‖ ^ 2 = r ξ := by rw [hzξ, Real.sq_sqrt (hr_pos ξ).le]
      rwa [EuclideanSpace.norm_sq_eq] at hsq
  intro x hx
  have hx_ne : ∀ ξ, propAmp φ x ξ ≠ 0 := propAmp_ne_zero_of_mem_omegaDivProxNhds hx
  rw [homega, Metric.unpSet_linearIsometryEquiv_image, Metric.unpSet_piLpSet]
  refine ⟨e.symm x, Metric.mem_piLpSet_iff.mpr fun ξ ↦ ?_, e.apply_symm_apply x⟩
  rw [Metric.unpSet_sphere 0 (Real.sqrt_pos.mpr (hr_pos ξ)), Set.mem_compl_iff,
    Set.mem_singleton_iff]
  intro hzero
  exact hx_ne ξ ((propAmp_eq_zero_iff φ x ξ).mpr fun c ↦ by
    simpa [e, pixelChannelSwapLIE] using congrArg (fun u : EuclideanSpace ℂ PolIndex ↦ u c) hzero)

/-- Local prox-regularity of the phase-diversity intensity constraint set $\Omega_d$ at every point
$\hat{x} \in \Omega_d$ whose propagated amplitude $\mathcal{G}_\varphi(\hat{x})$ is nonzero
everywhere (`[NeZero n]`). -/
theorem isLocallyProxRegularAt_omegaDiv {n : ℕ} [NeZero n] {φ r : Fin n × Fin n → ℝ}
    {xHat : HighNAField n} (hxHat : xHat ∈ omegaDiv φ r) (hG : ∀ ξ, propAmp φ xHat ξ ≠ 0) :
    Metric.IsLocallyProxRegularAt (omegaDiv φ r) xHat :=
  Metric.isLocallyProxRegularAt_iff.mpr
    ⟨hxHat, Filter.mem_of_superset (omegaDivProxNhds_mem_nhds hG)
      (omegaDivProxNhds_subset_unpSet hxHat hG)⟩

/-! ### 5. Local Prox-Regularity of the Known-Amplitude Pupil Set $\chi$ -/

/-- Explicit neighborhood
$U_\chi = \{x \in \mathcal{H} \mid
  \forall \xi,\; \sqrt{\sum_{c \in \mathcal{I}} |(x - \hat{x})_c[\xi]|^2}
    < \sqrt{2}\,|\mathcal{A}[\xi]|\}$
around $\hat{x}$ on which $P_\chi$ is single-valued. -/
noncomputable def chiProxNhds {n : ℕ} (amp : Fin n × Fin n → ℝ)
    (xHat : HighNAField n) : Set (HighNAField n) :=
  {x | ∀ ξ, Real.sqrt (∑ c : PolIndex, ‖(x - xHat) c ξ‖ ^ 2) < Real.sqrt 2 * |amp ξ|}

theorem chiProxNhds_def {n : ℕ} (amp : Fin n × Fin n → ℝ) (xHat : HighNAField n) :
    chiProxNhds amp xHat =
      {x | ∀ ξ, Real.sqrt (∑ c : PolIndex, ‖(x - xHat) c ξ‖ ^ 2) < Real.sqrt 2 * |amp ξ|} := by
  rfl

@[simp, grind =] theorem mem_chiProxNhds_iff {n : ℕ} {amp : Fin n × Fin n → ℝ}
    {xHat x : HighNAField n} :
    x ∈ chiProxNhds amp xHat ↔
      ∀ ξ, Real.sqrt (∑ c : PolIndex, ‖(x - xHat) c ξ‖ ^ 2) < Real.sqrt 2 * |amp ξ| := by
  rfl

/-- When the pupil amplitude $\mathcal{A}$ is nonzero everywhere, `chiProxNhds amp xHat` is a
neighborhood of $\hat{x}$ in $\mathcal{H}$. -/
theorem chiProxNhds_mem_nhds {n : ℕ} {amp : Fin n × Fin n → ℝ} {xHat : HighNAField n}
    (hamp : ∀ ξ, amp ξ ≠ 0) :
    chiProxNhds amp xHat ∈ nhds xHat := by
  have heq : chiProxNhds amp xHat = ⋂ ξ : Fin n × Fin n,
      {x : HighNAField n |
        Real.sqrt (∑ c : PolIndex, ‖(x - xHat) c ξ‖ ^ 2) < Real.sqrt 2 * |amp ξ|} := by
    ext x; simp
  rw [heq, Filter.iInter_mem]
  intro ξ
  have hpos : 0 < Real.sqrt 2 * |amp ξ| := mul_pos (by positivity) (abs_pos.mpr (hamp ξ))
  have hcont : Continuous
      (fun x : HighNAField n ↦ Real.sqrt (∑ c : PolIndex, ‖(x - xHat) c ξ‖ ^ 2)) := by
    refine Real.continuous_sqrt.comp (continuous_sum_univ_geom fun c ↦ ?_)
    exact (((PiLp.continuous_apply 2 _ ξ).comp
      ((PiLp.continuous_apply 2 _ c).comp (continuous_id.sub continuous_const))).norm).pow 2
  exact (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hpos)

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ∑ i : ι, u i * v i ≤ Real.sqrt (∑ i : ι, u i ^ 2) * Real.sqrt (∑ i : ι, v i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

/-- Cauchy--Schwarz lower bound on $U_\chi$: for unit wave vectors with $1 + k_{\mathrm{Z}} \neq 0$,
everywhere-nonzero amplitude $\mathcal{A}$, $\hat{x} \in \chi$, and $x \in U_\chi$, the weighted
polarization correlation $\sum_{c \in \mathcal{I}} E_c(\xi) \mathcal{A}(\xi) x_c(\xi)$ has strictly
positive modulus at every pixel $\xi$. -/
theorem norm_sum_polWeight_amp_mul_gt_zero_of_mem_chiProxNhds {n : ℕ}
    {kX kY kZ amp : Fin n × Fin n → ℝ} (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∀ ξ, amp ξ ≠ 0)
    {xHat x : HighNAField n} (hxHat : xHat ∈ chiSet kX kY kZ amp)
    (hx : x ∈ chiProxNhds amp xHat) (ξ : Fin n × Fin n) :
    0 < ‖∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ‖ := by
  obtain ⟨Φ, hΦ⟩ := mem_chiSet_iff.mp hxHat
  set sX : ℂ := ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ
  set sHat : ℂ := ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * xHat c ξ
  set sRem : ℂ := ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * (x - xHat) c ξ
  have hsplit : sX = sHat + sRem := by
    simp only [sX, sHat, sRem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : x c ξ = xHat c ξ + (x - xHat) c ξ := by simp
    rw [hc, mul_add]
  have hrev : ‖sHat‖ - ‖sRem‖ ≤ ‖sX‖ := by
    have h := norm_sub_le (sHat + sRem) sRem
    rw [add_sub_cancel_right, ← hsplit] at h; linarith
  have hsHat_norm : ‖sHat‖ = 2 * amp ξ ^ 2 := by
    have hsHat_eq : sHat =
        ((∑ c : PolIndex, polWeight kX kY kZ c ξ ^ 2 : ℝ) * amp ξ ^ 2 : ℝ) *
          Complex.exp (Complex.I * (Φ ξ : ℂ)) := by
      simp only [sHat, hΦ, polModulateField_apply]
      push_cast; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsHat_eq, polWeight_sum_sq_eq_two hk_unit hk_den ξ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hsRem_le : ‖sRem‖ ≤
      Real.sqrt 2 * |amp ξ| * Real.sqrt (∑ c : PolIndex, ‖(x - xHat) c ξ‖ ^ 2) := by
    have htri : ‖sRem‖ ≤
        ∑ c : PolIndex, (|polWeight kX kY kZ c ξ| * |amp ξ|) * ‖(x - xHat) c ξ‖ := by
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have hcs := sum_mul_le_sqrt_mul_sqrt
      (fun c : PolIndex ↦ |polWeight kX kY kZ c ξ| * |amp ξ|)
      (fun c : PolIndex ↦ ‖(x - xHat) c ξ‖)
    have hsq_sum : ∑ c : PolIndex, (|polWeight kX kY kZ c ξ| * |amp ξ|) ^ 2 =
        (Real.sqrt 2 * |amp ξ|) ^ 2 := by
      have hterm : ∀ c : PolIndex, (|polWeight kX kY kZ c ξ| * |amp ξ|) ^ 2 =
          polWeight kX kY kZ c ξ ^ 2 * amp ξ ^ 2 := fun _ ↦ by rw [mul_pow, sq_abs, sq_abs]
      simp_rw [hterm, ← Finset.sum_mul, polWeight_sum_sq_eq_two hk_unit hk_den ξ]
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    rw [hsq_sum, Real.sqrt_sq (by positivity)] at hcs
    exact htri.trans hcs
  have hpos : 0 < Real.sqrt 2 * |amp ξ| := mul_pos (by positivity) (abs_pos.mpr (hamp ξ))
  have hmul := mul_lt_mul_of_pos_left (mem_chiProxNhds_iff.mp hx ξ) hpos
  have hrhs : (Real.sqrt 2 * |amp ξ|) * (Real.sqrt 2 * |amp ξ|) = 2 * amp ξ ^ 2 := by
    calc (Real.sqrt 2 * |amp ξ|) * (Real.sqrt 2 * |amp ξ|)
        = Real.sqrt 2 ^ 2 * |amp ξ| ^ 2 := by ring
      _ = 2 * amp ξ ^ 2 := by rw [Real.sq_sqrt (by positivity), sq_abs]
  linarith

private lemma mem_unpSet_chiSet_of_sum_ne_zero {n : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) {x : HighNAField n}
    (hw_ne : ∀ ξ, ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ ≠ 0) :
    x ∈ Metric.unpSet (chiSet kX kY kZ amp) := by
  let w : Fin n × Fin n → ℂ :=
    fun ξ ↦ ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ
  have hw_pos : ∀ ξ, 0 < ‖w ξ‖ := fun ξ ↦ norm_pos_iff.mpr (hw_ne ξ)
  let Ψ₀ : Fin n × Fin n → ℝ := fun ξ ↦ Complex.arg (w ξ)
  have hu₀_eq : ∀ ξ, (‖w ξ‖ : ℂ) * Complex.exp (Complex.I * (Ψ₀ ξ : ℂ)) = w ξ := fun ξ ↦ by
    simpa only [Ψ₀, mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I (w ξ)
  let p₀ : HighNAField n := polModulateField kX kY kZ
    (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ₀ ξ : ℂ)))
  have hp₀_mem : p₀ ∈ chiSet kX kY kZ amp := mem_chiSet_iff.mpr ⟨Ψ₀, rfl⟩
  have hnorm_unit : ∀ (Ψ : Fin n × Fin n → ℝ) (ξ : Fin n × Fin n),
      ‖Complex.exp (Complex.I * (Ψ ξ : ℂ))‖ = 1 := fun Ψ ξ ↦ by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (Ψ ξ)
  have hq_norm_sq : ∀ Ψ : Fin n × Fin n → ℝ,
      ‖polModulateField kX kY kZ
        (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))‖ ^ 2 =
        2 * ∑ ξ : Fin n × Fin n, amp ξ ^ 2 := fun Ψ ↦ by
    rw [norm_sq_polModulateField hk_unit hk_den]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun ξ _ ↦ ?_)
    rw [norm_mul, hnorm_unit Ψ ξ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hq_inner : ∀ Ψ : Fin n × Fin n → ℝ,
      ⟪x, polModulateField kX kY kZ
        (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))⟫_ℝ =
        ∑ ξ : Fin n × Fin n, (w ξ * star (Complex.exp (Complex.I * (Ψ ξ : ℂ)))).re := fun Ψ ↦ by
    rw [inner_polModulateField_right]
    refine Finset.sum_congr rfl fun ξ _ ↦ congrArg Complex.re ?_
    have hstar_amp : star (amp ξ : ℂ) = (amp ξ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [star_mul', hstar_amp]
    simp only [w, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hunit_id : ∀ (ξ : Fin n × Fin n) (u : ℂ), ‖u‖ = 1 →
      ‖w ξ - (‖w ξ‖ : ℂ) * u‖ ^ 2 = 2 * ‖w ξ‖ * (‖w ξ‖ - (w ξ * star u).re) := by
    intro ξ u hu
    rw [norm_sub_sq_real]
    have hnu : ‖(‖w ξ‖ : ℂ) * u‖ ^ 2 = ‖w ξ‖ ^ 2 := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hin : ⟪w ξ, (‖w ξ‖ : ℂ) * u⟫_ℝ = ‖w ξ‖ * (w ξ * star u).re := by
      rw [← Complex.real_smul, real_inner_smul_right]
      congr 1
      rw [Complex.inner, Complex.star_def]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hnu, hin]; ring
  have hdiff_sq : ∀ Ψ : Fin n × Fin n → ℝ,
      ‖x - polModulateField kX kY kZ
        (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))‖ ^ 2 - ‖x - p₀‖ ^ 2 =
        ∑ ξ : Fin n × Fin n,
          ‖w ξ - (‖w ξ‖ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ))‖ ^ 2 / ‖w ξ‖ := by
    intro Ψ
    rw [norm_sub_sq_real, norm_sub_sq_real, hq_norm_sq Ψ, hq_norm_sq Ψ₀, hq_inner Ψ, hq_inner Ψ₀]
    have hp₀_re : ∀ ξ, (w ξ * star (Complex.exp (Complex.I * (Ψ₀ ξ : ℂ)))).re = ‖w ξ‖ := fun ξ ↦ by
      have h0 := hunit_id ξ (Complex.exp (Complex.I * (Ψ₀ ξ : ℂ))) (hnorm_unit Ψ₀ ξ)
      rw [hu₀_eq ξ, sub_self, norm_zero, zero_pow two_ne_zero] at h0
      nlinarith [hw_pos ξ]
    simp_rw [hp₀_re]
    have hlin : (‖x‖ ^ 2 - 2 * ∑ ξ, (w ξ * star (Complex.exp (Complex.I * (Ψ ξ : ℂ)))).re +
        2 * ∑ ξ, amp ξ ^ 2) - (‖x‖ ^ 2 - 2 * ∑ ξ, ‖w ξ‖ + 2 * ∑ ξ, amp ξ ^ 2) =
        ∑ ξ : Fin n × Fin n,
          2 * (‖w ξ‖ - (w ξ * star (Complex.exp (Complex.I * (Ψ ξ : ℂ)))).re) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hlin]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [hunit_id ξ _ (hnorm_unit Ψ ξ)]
    have hne : ‖w ξ‖ ≠ 0 := (hw_pos ξ).ne'
    field_simp [hne]
  have hp₀_proj : p₀ ∈ Metric.metricProjSet (chiSet kX kY kZ amp) x := by
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨hp₀_mem, fun q hq ↦ ?_⟩
    obtain ⟨Ψ, rfl⟩ := mem_chiSet_iff.mp hq
    have hnonneg : 0 ≤ ‖x - polModulateField kX kY kZ
        (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))‖ ^ 2 - ‖x - p₀‖ ^ 2 := by
      rw [hdiff_sq Ψ]; exact Finset.sum_nonneg fun ξ _ ↦ div_nonneg (sq_nonneg _) (hw_pos ξ).le
    nlinarith [norm_nonneg (x - p₀), norm_nonneg (x - polModulateField kX kY kZ
      (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ))))]
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
  refine ⟨p₀, hp₀_proj, fun q hq ↦ ?_⟩
  obtain ⟨Ψ, rfl⟩ := mem_chiSet_iff.mp (Metric.metricProjSet_subset _ _ hq)
  have hpow : ‖x - polModulateField kX kY kZ
      (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))‖ ^ 2 ≤ ‖x - p₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((Metric.mem_metricProjSet_iff_norm.mp hq).2 p₀ hp₀_mem) 2
  have hsq_le : ∑ ξ : Fin n × Fin n,
      ‖w ξ - (‖w ξ‖ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ))‖ ^ 2 / ‖w ξ‖ ≤ 0 := by
    rw [← hdiff_sq Ψ]; linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ξ _ ↦ div_nonneg (sq_nonneg _) (hw_pos ξ).le)).mp
    (le_antisymm hsq_le (Finset.sum_nonneg fun ξ _ ↦ div_nonneg (sq_nonneg _) (hw_pos ξ).le))
  apply highNAField_ext; intro c ξ
  simp only [p₀, polModulateField_apply]
  have hnum_zero : ‖w ξ - (‖w ξ‖ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ))‖ ^ 2 = 0 :=
    (div_eq_zero_iff.mp (hall ξ (Finset.mem_univ ξ))).resolve_right (hw_pos ξ).ne'
  have hweq : (‖w ξ‖ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)) =
      (‖w ξ‖ : ℂ) * Complex.exp (Complex.I * (Ψ₀ ξ : ℂ)) :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnum_zero))).symm.trans (hu₀_eq ξ).symm
  rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos ξ).ne') hweq]

/-- Under unit wave vectors with $1 + k_{\mathrm{Z}} \neq 0$ and everywhere-nonzero pupil amplitude
$\mathcal{A}$, for every $\hat{x} \in \chi$ the neighborhood $U_\chi$ (`chiProxNhds amp xHat`) is
contained in $\mathrm{Unp}(\chi)$. -/
theorem chiProxNhds_subset_unpSet_chiSet {n : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∀ ξ, amp ξ ≠ 0)
    {xHat : HighNAField n} (hxHat : xHat ∈ chiSet kX kY kZ amp) :
    chiProxNhds amp xHat ⊆ Metric.unpSet (chiSet kX kY kZ amp) := fun _ hx ↦
  mem_unpSet_chiSet_of_sum_ne_zero hk_unit hk_den fun ξ ↦
    norm_ne_zero_iff.mp
      (norm_sum_polWeight_amp_mul_gt_zero_of_mem_chiProxNhds hk_unit hk_den hamp hxHat hx ξ).ne'

/-- Pointwise local prox-regularity of the known-amplitude pupil constraint set $\chi$ at any
$\hat{x} \in \chi$ when the amplitude $\mathcal{A}$ is nonzero everywhere. -/
theorem isLocallyProxRegularAt_chiSet {n : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∀ ξ, amp ξ ≠ 0)
    {xHat : HighNAField n} (hxHat : xHat ∈ chiSet kX kY kZ amp) :
    Metric.IsLocallyProxRegularAt (chiSet kX kY kZ amp) xHat :=
  Metric.isLocallyProxRegularAt_iff.mpr
    ⟨hxHat, Filter.mem_of_superset (chiProxNhds_mem_nhds hamp)
      (chiProxNhds_subset_unpSet_chiSet hk_unit hk_den hamp hxHat)⟩

/-- Global local prox-regularity of the known-amplitude pupil constraint set $\chi$ when the
amplitude $\mathcal{A}$ is nonzero everywhere. -/
theorem isLocallyProxRegularOn_chiSet {n : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∀ ξ, amp ξ ≠ 0) :
    Metric.IsLocallyProxRegularOn (chiSet kX kY kZ amp) :=
  Metric.isLocallyProxRegularOn_iff.mpr fun _ hxHat ↦
    isLocallyProxRegularAt_chiSet hk_unit hk_den hamp hxHat

/-! ### 6. Local Prox-Regularity of $A_\chi$, $B$, $B^+$, and $B_\chi$ -/

/-- Pointwise local prox-regularity of the duplicated known-amplitude set $A_\chi = [\chi]_m$ at
$[\hat{x}]_m$ for $\hat{x} \in \chi$ when $\mathcal{A}$ is nonzero everywhere (`[NeZero m]`). -/
theorem isLocallyProxRegularAt_prodSetAChi {n m : ℕ} [NeZero m]
    {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∀ ξ, amp ξ ≠ 0)
    {xHat : HighNAField n} (hxHat : xHat ∈ chiSet kX kY kZ amp) :
    Metric.IsLocallyProxRegularAt (prodSetAChi m kX kY kZ amp) (dupField m xHat) := by
  rw [prodSetAChi_def, isLocallyProxRegularAt_dupField_iff]
  exact isLocallyProxRegularAt_chiSet hk_unit hk_den hamp hxHat

/-- Global local prox-regularity of the duplicated known-amplitude set $A_\chi = [\chi]_m$ when the
pupil amplitude $\mathcal{A}$ is nonzero everywhere. -/
theorem isLocallyProxRegularOn_prodSetAChi {n : ℕ} (m : ℕ)
    {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∀ ξ, amp ξ ≠ 0) :
    Metric.IsLocallyProxRegularOn (prodSetAChi m kX kY kZ amp) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Metric.isLocallyProxRegularOn_iff]
    intro w hw
    have hsub : ∀ u v : HighNAFieldProd n 0, u = v := fun u v ↦
      highNAFieldProd_ext fun d ↦ Fin.elim0 d
    refine Metric.isLocallyProxRegularAt_iff.mpr ⟨hw, Filter.univ_mem' fun z ↦ ?_⟩
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
    exact ⟨w, Metric.mem_metricProjSet_iff.mpr ⟨hw, fun q _ ↦ by rw [hsub z w, hsub q w]⟩,
      fun q _ ↦ hsub q w⟩
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    rw [prodSetAChi_def, Metric.isLocallyProxRegularOn_diagSet_iff]
    exact isLocallyProxRegularOn_chiSet hk_unit hk_den hamp

/-- Local prox-regularity of $B = \prod_{d=1}^m \Omega_d$ at $w \in B$ when
$\mathcal{G}_{\varphi_d}(w_d)$ is nonzero everywhere for each $d$ (`[NeZero n]`). -/
theorem isLocallyProxRegularAt_prodSetB {n m : ℕ} [NeZero n]
    {φ r : Fin m → Fin n × Fin n → ℝ} {w : HighNAFieldProd n m}
    (hw : w ∈ prodSetB φ r) (hG : ∀ d ξ, propAmp (φ d) (w d) ξ ≠ 0) :
    Metric.IsLocallyProxRegularAt (prodSetB φ r) w := by
  rw [prodSetB_def, isLocallyProxRegularAt_piLpSet_highNA_iff]
  exact fun d ↦ isLocallyProxRegularAt_omegaDiv (mem_prodSetB_iff.mp hw d) (hG d)

/-- Local prox-regularity of $B^+ = \Omega_0 \times \prod_{d=1}^m \Omega_d$ at $w \in B^+$ when
$\mathcal{G}_{\varphi_d}(w_{d+1})$ is nonzero everywhere for each $d$ (`[NeZero n]`). -/
theorem isLocallyProxRegularAt_prodSetBPlus {n m : ℕ} [NeZero n]
    {kX kY kZ : Fin n × Fin n → ℝ} {φ r : Fin m → Fin n × Fin n → ℝ}
    {w : HighNAFieldProd n (m + 1)} (hw : w ∈ prodSetBPlus kX kY kZ φ r)
    (hG : ∀ d : Fin m, ∀ ξ, propAmp (φ d) (w d.succ) ξ ≠ 0) :
    Metric.IsLocallyProxRegularAt (prodSetBPlus kX kY kZ φ r) w := by
  obtain ⟨hw₀, hwd⟩ := mem_prodSetBPlus_iff.mp hw
  rw [prodSetBPlus_def, isLocallyProxRegularAt_piLpSet_highNA_iff, Fin.forall_fin_succ]
  exact ⟨(Metric.isLocallyProxRegularOn_iff.mp (isLocallyProxRegularOn_omegaZero kX kY kZ))
    (w 0) hw₀, fun d ↦ isLocallyProxRegularAt_omegaDiv (hwd d) (hG d)⟩

/-- Local prox-regularity of $B_\chi = \chi \times \prod_{d=1}^m \Omega_d$ at $w \in B_\chi$ when
$\mathcal{A}$ is nonzero everywhere and $\mathcal{G}_{\varphi_d}(w_{d+1})$ is nonzero everywhere
for each $d$ (`[NeZero n]`). -/
theorem isLocallyProxRegularAt_prodSetBChi {n m : ℕ} [NeZero n]
    {kX kY kZ amp : Fin n × Fin n → ℝ} {φ r : Fin m → Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∀ ξ, amp ξ ≠ 0)
    {w : HighNAFieldProd n (m + 1)} (hw : w ∈ prodSetBChi kX kY kZ amp φ r)
    (hG : ∀ d : Fin m, ∀ ξ, propAmp (φ d) (w d.succ) ξ ≠ 0) :
    Metric.IsLocallyProxRegularAt (prodSetBChi kX kY kZ amp φ r) w := by
  obtain ⟨hw₀, hwd⟩ := mem_prodSetBChi_iff.mp hw
  rw [prodSetBChi_def, isLocallyProxRegularAt_piLpSet_highNA_iff, Fin.forall_fin_succ]
  exact ⟨isLocallyProxRegularAt_chiSet hk_unit hk_den hamp hw₀,
    fun d ↦ isLocallyProxRegularAt_omegaDiv (hwd d) (hG d)⟩

/-! ### 7. Non-Degenerate Joint Prox-Regularity Witness -/

/-- Concrete non-degenerate $(n = 2, m = 2)$ high-NA configuration with anisotropic tilted wave
vector $(3/5, 0, 4/5)$, strictly positive non-constant amplitude $\mathcal{A}$, distinct phase
diversities $\varphi_0 \neq \varphi_1$, and everywhere-nonzero propagated amplitudes
$\mathcal{G}_{\varphi_d}(x_0)$, jointly witnessing local prox-regularity for $\Omega_d$, $\chi$,
$A_\chi$, $B$, $B^+$, and $B_\chi$. -/
theorem exists_nontrivial_highNA_proxRegular :
    ∃ (kX kY kZ amp : Fin 2 × Fin 2 → ℝ) (φ r : Fin 2 → Fin 2 × Fin 2 → ℝ)
      (x₀ : HighNAField 2),
      (∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) ∧
      (∀ ξ, 1 + kZ ξ ≠ 0) ∧
      polWeight kX kY kZ polXX (0, 0) ≠ polWeight kX kY kZ polYY (0, 0) ∧
      (∀ ξ, amp ξ ≠ 0) ∧
      amp (0, 0) ≠ amp (0, 1) ∧
      φ 0 ≠ φ 1 ∧
      x₀ ∈ chiSet kX kY kZ amp ∧
      (∀ d, x₀ ∈ omegaDiv (φ d) (r d)) ∧
      (∀ d ξ, propAmp (φ d) x₀ ξ ≠ 0) ∧
      (∀ d, Metric.IsLocallyProxRegularAt (omegaDiv (φ d) (r d)) x₀) ∧
      Metric.IsLocallyProxRegularAt (chiSet kX kY kZ amp) x₀ ∧
      Metric.IsLocallyProxRegularAt (prodSetAChi 2 kX kY kZ amp) (dupField 2 x₀) ∧
      Metric.IsLocallyProxRegularAt (prodSetB φ r) (dupField 2 x₀) ∧
      Metric.IsLocallyProxRegularAt (prodSetBPlus kX kY kZ φ r) (dupField 3 x₀) ∧
      Metric.IsLocallyProxRegularAt (prodSetBChi kX kY kZ amp φ r) (dupField 3 x₀) := by
  let kX : Fin 2 × Fin 2 → ℝ := fun _ ↦ 3 / 5
  let kY : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
  let kZ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 4 / 5
  let amp : Fin 2 × Fin 2 → ℝ := fun ξ ↦ if ξ = (0, 0) then 3 else 1
  let φ : Fin 2 → Fin 2 × Fin 2 → ℝ :=
    fun d ξ ↦ if d = 0 then 0 else if ξ = (0, 0) then Real.pi / 2 else 0
  let r : Fin 2 → Fin 2 × Fin 2 → ℝ := fun d ↦ vectorialPSF kX kY kZ amp 0 (φ d)
  let x₀ : HighNAField 2 :=
    polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))
  have hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1 := fun _ ↦ by norm_num [kX, kY, kZ]
  have hk_den : ∀ ξ, 1 + kZ ξ ≠ 0 := fun _ ↦ by norm_num [kZ]
  have hamp : ∀ ξ, amp ξ ≠ 0 := fun ξ ↦ by by_cases h : ξ = (0, 0) <;> simp [amp, h]
  have hx_chi : x₀ ∈ chiSet kX kY kZ amp := mem_chiSet_iff.mpr ⟨0, rfl⟩
  have hx_om0 : x₀ ∈ omegaZero kX kY kZ := chiSet_subset_omegaZero kX kY kZ amp hx_chi
  have hx_div : ∀ d : Fin 2, x₀ ∈ omegaDiv (φ d) (r d) := fun d ↦
    polModulateField_mem_omegaDiv_vectorialPSF kX kY kZ amp 0 (φ d)
  have hd00 : Matrix.unitaryDFT1D 2 0 0 = ((Real.sqrt (2 : ℕ) : ℂ))⁻¹ := by
    simp [Matrix.unitaryDFT1D_apply]
  have hd01 : Matrix.unitaryDFT1D 2 0 1 = ((Real.sqrt (2 : ℕ) : ℂ))⁻¹ := by
    simp [Matrix.unitaryDFT1D_apply]
  have hd10 : Matrix.unitaryDFT1D 2 1 0 = ((Real.sqrt (2 : ℕ) : ℂ))⁻¹ := by
    simp [Matrix.unitaryDFT1D_apply]
  have hd11 : Matrix.unitaryDFT1D 2 1 1 = -((Real.sqrt (2 : ℕ) : ℂ))⁻¹ := by
    rw [Matrix.unitaryDFT1D_apply]
    have hexp : -(2 * ↑Real.pi * Complex.I * ((1 : Fin 2).val : ℂ) * ((1 : Fin 2).val : ℂ) /
        ((2 : ℕ) : ℂ)) = -(↑Real.pi * Complex.I) := by rw [Fin.val_one]; push_cast; ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hinv_ne : ((Real.sqrt (2 : ℕ) : ℂ))⁻¹ * ((Real.sqrt (2 : ℕ) : ℂ))⁻¹ ≠ 0 := by
    have hs : (Real.sqrt (2 : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hs)
  have hexp_pi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; rfl, Complex.exp_pi_div_two_mul_I]
  have hG : ∀ d : Fin 2, ∀ ξ : Fin 2 × Fin 2, propAmp (φ d) x₀ ξ ≠ 0 := by
    intro d ξ
    rw [ne_eq, propAmp_eq_zero_iff]
    intro hall
    have hyy := hall polYY
    simp only [propOp_apply, x₀, polModulateField_apply, polWeight_polYY, kY, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.unitaryDFT2D_apply, amp, φ] at hyy
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have h3I3_ne : (3 * Complex.I + 3 : ℂ) ≠ 0 := fun hc ↦ by
      have hi := congrArg Complex.im hc; norm_num at hi
    have h3I1_ne : (3 * Complex.I - 1 : ℂ) ≠ 0 := fun hc ↦ by
      have hi := congrArg Complex.im hc; norm_num at hi
    fin_cases d <;> fin_cases ξ
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, hd00, hd01, hd10, hd11, Prod.mk.injEq,
        one_ne_zero, and_self, and_false, false_and, ↓reduceIte, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, mul_one, hexp_pi2] at hyy
      push_cast at hyy
    · exact hinv_ne (mul_right_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) (by linear_combination hyy))
    · exact hinv_ne (mul_right_cancel₀ h2_ne (by linear_combination hyy))
    · exact hinv_ne (mul_right_cancel₀ h2_ne (by linear_combination hyy))
    · exact hinv_ne (mul_right_cancel₀ h2_ne (by linear_combination hyy))
    · exact hinv_ne (mul_right_cancel₀ h3I3_ne (by linear_combination hyy))
    · exact hinv_ne (mul_right_cancel₀ h3I1_ne (by linear_combination hyy))
    · exact hinv_ne (mul_right_cancel₀ h3I1_ne (by linear_combination hyy))
    · exact hinv_ne (mul_right_cancel₀ h3I1_ne (by linear_combination hyy))
  have hB_mem : dupField 2 x₀ ∈ prodSetB φ r := mem_prodSetB_iff.mpr fun d ↦ by simpa using hx_div d
  have hBP_mem : dupField 3 x₀ ∈ prodSetBPlus kX kY kZ φ r :=
    mem_prodSetBPlus_iff.mpr ⟨by simpa using hx_om0, fun d ↦ by simpa using hx_div d⟩
  have hBC_mem : dupField 3 x₀ ∈ prodSetBChi kX kY kZ amp φ r :=
    mem_prodSetBChi_iff.mpr ⟨by simpa using hx_chi, fun d ↦ by simpa using hx_div d⟩
  refine ⟨kX, kY, kZ, amp, φ, r, x₀, hk_unit, hk_den, ?_, hamp, ?_, ?_, hx_chi, hx_div, hG,
    fun d ↦ isLocallyProxRegularAt_omegaDiv (hx_div d) (hG d),
    isLocallyProxRegularAt_chiSet hk_unit hk_den hamp hx_chi,
    isLocallyProxRegularAt_prodSetAChi hk_unit hk_den hamp hx_chi,
    isLocallyProxRegularAt_prodSetB hB_mem (fun d ξ ↦ by simpa using hG d ξ),
    isLocallyProxRegularAt_prodSetBPlus hBP_mem (fun d ξ ↦ by simpa using hG d ξ),
    isLocallyProxRegularAt_prodSetBChi hk_unit hk_den hamp hBC_mem
      (fun d ξ ↦ by simpa using hG d ξ)⟩
  · norm_num [polWeight_polXX, polWeight_polYY, kX, kY, kZ]
  · simp [amp]
  · intro h
    have hval := congrFun h (0, 0)
    have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
    simp only [φ, ↓reduceIte, one_ne_zero] at hval; linarith

end Papers.arxiv_2107_10062
