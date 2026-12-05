module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_09383.UniqueCluster

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lightning Model: Boundary and Uniformity Counterexamples for $\Psi_n^\eta$

Formalization of statement-sharpness counterexamples for Parts 2 and 3 of ``
(`Lightning_Model_revise_jtp.tex`, lines 730–739,
`arXiv:2101.09383`), pairing with the repaired theorems in `UniqueCluster.lean`:

1. **Boundary parameter $\epsilon = 1$ in ``**: Under the model's standing
   parameter range $\epsilon \in [0, 1]$ together with $\epsilon > 0$, setting $\epsilon = 1$ gives
   $\eta = \log(1/\epsilon)/n = 0$ and $\Psi_n^0 = \mathrm{id}$. For every $n \in \mathbb{N}$ with
   $n > \log(1/1) = 0$, the deterministic configuration `zeroAtOriginConfig` ($\phi(0) = 0$ and
   $\phi(v) = 1$ for $v \neq 0$) admits no open outgoing edges from $0$ in $f_1(\Psi_n^0(\phi))$,
   so $B_n$ is not bidirectionally connected.
2. **Non-existence of a universal $\delta > 0$ independent of $\epsilon$ in ``**:
   For every $\epsilon \in (0, 1)$ and $n > \log(1/\epsilon)$ with $\eta = \log(1/\epsilon)/n$, the
   $2n$ pairwise vertex-disjoint outward boundary edges $((k, 2n-1), (k, 2n))$ ($0 \le k < 2n$)
   from $L_1$ to $L_0$ break independently with probability at least $\eta (1 - \epsilon)^2 / 4$.
   Consequently, the no-break probability satisfies
   $$\lambda\big(\{\phi \in \mathbb{V} : f_\epsilon(\phi) \le f_\epsilon(\Psi_n^\eta(\phi))\}\big)
     \le \exp\!\Big(-\frac{(1 - \epsilon)^2}{2}\log\frac{1}{\epsilon}\Big) \xrightarrow[\epsilon
     \to 0^+]{} 0,$$
   refuting the existence of a universal constant $\delta > 0$ independent of both $\epsilon$ and
   $n$.

## Main declarations

- **Boundary counterexamples at $\epsilon = 1$**: `boxScaleTransform_zero`, `zeroAtOriginConfig`,
  `zeroAtOriginConfig_def`, `not_intLInfBall_subset_strongCluster_zeroAtOriginConfig`,
  `lemma43_part2_standing_hypotheses_at_one`,
  `not_forall_eps_le_one_box_biConnected_edgeMap_boxScaleTransform`,
  `not_forall_eps_le_one_intLInfBall_subset_strongCluster`.
- **Quantitative upper bound and refutation of universal $\delta > 0$**:
  `vertexMeasure_noBreak_boxScaleTransform_le`, `exists_eps_and_nat_inv_lt`,
  `not_exists_universal_delta_noBreak_boxScaleTransform`,
  `not_exists_universal_delta_noBreak_boxScaleTransform_Ioc`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex`:
  - `` Part 2 (``, lines 730, 733–734):
    `not_intLInfBall_subset_strongCluster_zeroAtOriginConfig`,
    `not_forall_eps_le_one_box_biConnected_edgeMap_boxScaleTransform`,
    `not_forall_eps_le_one_intLInfBall_subset_strongCluster`.
  - `` Part 3 (``, lines 735–739):
    `vertexMeasure_noBreak_boxScaleTransform_le`,
    `not_exists_universal_delta_noBreak_boxScaleTransform`,
    `not_exists_universal_delta_noBreak_boxScaleTransform_Ioc`.

## Formalization Notes

Documents and proves formal counterexamples for the two statement discrepancies in Lemma 4.3
(``, `Lightning_Model_revise_jtp.tex:730-739`); see
`README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Relation SimpleGraph Combinatorics.Grid
open scoped ENNReal

namespace Papers.arxiv_2101_09383

/-! ### Boundary Counterexample at $\epsilon = 1$ for Central Sub-Box Connectivity -/

section CentralSubboxBoundaryCounterexample

/-- At $\eta = 0$, the rescaling factor `boxScaleFactor n 0 a` is identically $1$. -/
@[simp]
theorem boxScaleFactor_zero (n : ℕ) (a : Vertex) : boxScaleFactor n 0 a = 1 := by
  simp [boxScaleFactor_def]

/-- At $\eta = 0$, `boxScaleTransform n 0` is the identity map on `VertexConfig`. -/
@[simp]
theorem boxScaleTransform_zero (n : ℕ) (φ : VertexConfig) :
    boxScaleTransform n 0 φ = φ := by
  ext a
  exact (coe_boxScaleTransform_apply n le_rfl zero_lt_one φ a).trans (by simp)

/-- Deterministic vertex potential configuration equal to $0$ at the origin and $1$ at every
nonzero vertex. -/
noncomputable def zeroAtOriginConfig : VertexConfig := by
  classical
  exact fun v ↦ if v = 0 then 0 else 1

/-- Definitional unfolding of `zeroAtOriginConfig`. -/
theorem zeroAtOriginConfig_def (v : Vertex) :
    zeroAtOriginConfig v = @ite _ (v = 0) (Classical.propDecidable _) 0 1 := by
  classical
  simp [zeroAtOriginConfig]

private lemma eq_zero_of_reaches_zeroAtOriginConfig {v : Vertex}
    (hr : Reaches (edgeMap 1 zeroAtOriginConfig) 0 v) : v = 0 := by
  rw [reaches_def] at hr
  induction hr with
  | refl => rfl
  | @tail c d _ hcd ih =>
    subst ih
    obtain ⟨hadj, hopen⟩ := (toDigraph_adj _ 0 d).mp hcd
    have hd0 : d ≠ 0 := hadj.ne'
    rw [edgeMap_apply_eq_true, zeroAtOriginConfig_def, zeroAtOriginConfig_def] at hopen
    simp [hd0] at hopen

/-- Joint satisfiability of the hypotheses $\epsilon > 0$, $\epsilon \le 1$, and
$n > \log(1/\epsilon)$ at the boundary parameter $\epsilon = 1$, $n = 1$. -/
theorem lemma43_part2_standing_hypotheses_at_one :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ Real.log (1 / (1 : ℝ)) < ((1 : ℕ) : ℝ) := by
  refine ⟨zero_lt_one, le_rfl, ?_⟩
  norm_num

/-- At $\epsilon = 1$, for every $n \in \mathbb{N}$ satisfying $n > \log(1/1)$, the vertex
$(1, 0)$ lies in $B_n$ yet is not bidirectionally connected to $0$ in
$f_1(\Psi_n^{\log(1/1)/n}(\text{`zeroAtOriginConfig`}))$, so $B_n$ is not contained in the strong
cluster of the origin. -/
theorem not_intLInfBall_subset_strongCluster_zeroAtOriginConfig {n : ℕ}
    (hn : Real.log (1 / (1 : ℝ)) < (n : ℝ)) :
    (![1, 0] : Vertex) ∈ intLInfBall (0 : Vertex) n ∧
      ¬ BiConnected
          (edgeMap 1 (boxScaleTransform n (Real.log (1 / (1 : ℝ)) / n) zeroAtOriginConfig))
          0 (![1, 0] : Vertex) ∧
      ¬ ((intLInfBall (0 : Vertex) n : Set Vertex) ⊆
          strongCluster (edgeMap 1
            (boxScaleTransform n (Real.log (1 / (1 : ℝ)) / n) zeroAtOriginConfig)) 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by simpa using hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have he1_mem : (![1, 0] : Vertex) ∈ intLInfBall (0 : Vertex) n := by
    rw [mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff]
    intro i; fin_cases i <;> simp [hn1]
  have he1_ne : (![1, 0] : Vertex) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have hη0 : Real.log (1 / (1 : ℝ)) / (n : ℝ) = 0 := by simp
  have hnot_bi : ¬ BiConnected
      (edgeMap 1 (boxScaleTransform n (Real.log (1 / (1 : ℝ)) / n) zeroAtOriginConfig))
      0 (![1, 0] : Vertex) := by
    rw [hη0, boxScaleTransform_zero]
    intro hbi
    exact he1_ne (eq_zero_of_reaches_zeroAtOriginConfig hbi.1)
  exact ⟨he1_mem, hnot_bi, fun hsub ↦ hnot_bi (hsub he1_mem)⟩

/-- Without the strict upper bound $\epsilon < 1$, pairwise bidirectional connectivity of $B_n$ in
$f_\epsilon(\Psi_n^{\log(1/\epsilon)/n}(\phi))$ does not hold for all $\epsilon \in (0, 1]$,
$n > \log(1/\epsilon)$, and $\phi \in \mathbb{V}$. -/
theorem not_forall_eps_le_one_box_biConnected_edgeMap_boxScaleTransform :
    ¬ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, Real.log (1 / ε) < (n : ℝ) →
      ∀ φ : VertexConfig, ∀ u ∈ intLInfBall (0 : Vertex) n,
        ∀ v ∈ intLInfBall (0 : Vertex) n,
          BiConnected (edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)) u v := by
  intro hall
  obtain ⟨h0, h1, hn⟩ := lemma43_part2_standing_hypotheses_at_one
  obtain ⟨he1, hnot_bi, _⟩ := not_intLInfBall_subset_strongCluster_zeroAtOriginConfig hn
  exact hnot_bi (hall 1 h0 h1 1 hn zeroAtOriginConfig 0 (self_mem_intLInfBall 0 1) ![1, 0] he1)

/-- Without the strict upper bound $\epsilon < 1$, containment of $B_n$ in the strong cluster of
the origin in $f_\epsilon(\Psi_n^{\log(1/\epsilon)/n}(\phi))$ does not hold for all
$\epsilon \in (0, 1]$, $n > \log(1/\epsilon)$, and $\phi \in \mathbb{V}$. -/
theorem not_forall_eps_le_one_intLInfBall_subset_strongCluster :
    ¬ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, Real.log (1 / ε) < (n : ℝ) →
      ∀ φ : VertexConfig,
        (intLInfBall (0 : Vertex) n : Set Vertex) ⊆
          strongCluster (edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)) 0 := by
  intro hall
  obtain ⟨h0, h1, hn⟩ := lemma43_part2_standing_hypotheses_at_one
  obtain ⟨_, _, hnot_sub⟩ := not_intLInfBall_subset_strongCluster_zeroAtOriginConfig hn
  exact hnot_sub (hall 1 h0 h1 1 hn zeroAtOriginConfig)

end CentralSubboxBoundaryCounterexample

/-! ### Quantitative Upper Bound and Refutation of Universal $\delta > 0$ as $\epsilon \to 0^+$ -/

section NoBreakUniversalCounterexample

private def innerTopVertex (n : ℕ) (k : Fin (2 * n)) : Vertex :=
  ![(k.1 : ℤ), 2 * (n : ℤ) - 1]

private def outerTopVertex (n : ℕ) (k : Fin (2 * n)) : Vertex :=
  ![(k.1 : ℤ), 2 * (n : ℤ)]

private lemma adj_innerTopVertex_outerTopVertex (n : ℕ) (k : Fin (2 * n)) :
    baseGraph.Adj (innerTopVertex n k) (outerTopVertex n k) := by
  rw [baseGraph_adj, Fin.sum_univ_two]
  simp [innerTopVertex, outerTopVertex]

private lemma innerTopVertex_ne_outerTopVertex (n : ℕ) (k : Fin (2 * n)) :
    innerTopVertex n k ≠ outerTopVertex n k :=
  (adj_innerTopVertex_outerTopVertex n k).ne

private lemma boxScaleFactor_innerTopVertex {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (k : Fin (2 * n)) :
    boxScaleFactor n η (innerTopVertex n k) = 1 - η := by
  have hk_lt : k.1 < 2 * n := k.2
  have hnorm : intLInfNorm (innerTopVertex n k) = 2 * n - 1 := by
    apply le_antisymm
    · rw [intLInfNorm_le_iff]
      intro i; fin_cases i <;> simp only [innerTopVertex, Fin.zero_eta, Fin.mk_one, Matrix.cons_val]
      · omega
      · omega
    · have h1 : (2 * (n : ℤ) - 1).natAbs ≤ intLInfNorm (innerTopVertex n k) :=
        natAbs_le_intLInfNorm (innerTopVertex n k) 1
      omega
  have hball : innerTopVertex n k ∈ intLInfBall (0 : Vertex) (2 * n) := by
    rw [mem_intLInfBall, intLInfDist_zero_left]; omega
  simp only [boxScaleFactor_def, hball, ↓reduceIte, hnorm]
  have hexp : 2 * n - (2 * n - 1) = 1 := by omega
  rw [hexp, pow_one]

private lemma boxScaleFactor_outerTopVertex {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (k : Fin (2 * n)) :
    boxScaleFactor n η (outerTopVertex n k) = 1 := by
  have hk_lt : k.1 < 2 * n := k.2
  have hnorm : intLInfNorm (outerTopVertex n k) = 2 * n := by
    apply le_antisymm
    · rw [intLInfNorm_le_iff]
      intro i; fin_cases i <;> simp only [outerTopVertex, Fin.zero_eta, Fin.mk_one, Matrix.cons_val]
      · omega
      · omega
    · have h1 : (2 * (n : ℤ)).natAbs ≤ intLInfNorm (outerTopVertex n k) :=
        natAbs_le_intLInfNorm (outerTopVertex n k) 1
      omega
  have hball : outerTopVertex n k ∈ intLInfBall (0 : Vertex) (2 * n) := by
    rw [mem_intLInfBall, intLInfDist_zero_left]; omega
  simp only [boxScaleFactor_def, hball, ↓reduceIte, hnorm, Nat.sub_self, pow_zero]

private def brokenRegion (ε η : ℝ) : Set (unitInterval × unitInterval) :=
  {p | (1 - η) * (p.1 : ℝ) + ε ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < (p.1 : ℝ) + ε}

private lemma measurableSet_brokenRegion (ε η : ℝ) : MeasurableSet (brokenRegion ε η) :=
  (measurableSet_le
    ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).add_const ε)
    (measurable_subtype_coe.comp measurable_snd)).inter
    (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
      ((measurable_subtype_coe.comp measurable_fst).add_const ε))

private lemma prod_unitLebesgue_brokenRegion_ge {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ENNReal.ofReal (η * (1 - ε) ^ 2 / 4) ≤
      (unitLebesgue.prod unitLebesgue) (brokenRegion ε η) := by
  rw [Measure.prod_apply (measurableSet_brokenRegion ε η)]
  let S : Set unitInterval :=
    (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc ((1 - ε) / 2) (1 - ε)
  have hS_meas : MeasurableSet S := measurableSet_Icc.preimage measurable_subtype_coe
  have hS_sub : Set.Icc ((1 - ε) / 2) (1 - ε) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hS_vol : unitLebesgue S = ENNReal.ofReal ((1 - ε) / 2) := by
    rw [show S = (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc ((1 - ε) / 2) (1 - ε) from rfl,
      ← Measure.map_apply measurable_subtype_coe measurableSet_Icc, map_coe_unitLebesgue,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left hS_sub,
      Real.volume_Icc]
    congr 1; ring
  have hslice_ge : ∀ s : unitInterval,
      S.indicator (fun _ ↦ ENNReal.ofReal (η * ((1 - ε) / 2))) s ≤
        unitLebesgue (Prod.mk s ⁻¹' brokenRegion ε η) := by
    intro s
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs]
      have hs1 : (1 - ε) / 2 ≤ (s : ℝ) := hs.1
      have hs2 : (s : ℝ) ≤ 1 - ε := hs.2
      have hpre : Prod.mk s ⁻¹' brokenRegion ε η =
          (Subtype.val : unitInterval → ℝ) ⁻¹'
            Set.Ico ((1 - η) * (s : ℝ) + ε) ((s : ℝ) + ε) := rfl
      have hIco_sub : Set.Ico ((1 - η) * (s : ℝ) + ε) ((s : ℝ) + ε) ⊆ Set.Icc (0 : ℝ) 1 := by
        intro y hy
        exact ⟨by nlinarith [hy.1, s.2.1], by linarith [hy.2]⟩
      rw [hpre, ← Measure.map_apply measurable_subtype_coe measurableSet_Ico, map_coe_unitLebesgue,
        Measure.restrict_apply measurableSet_Ico, Set.inter_eq_self_of_subset_left hIco_sub,
        Real.volume_Ico]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
    · rw [Set.indicator_of_notMem hs]
      exact zero_le
  calc ENNReal.ofReal (η * (1 - ε) ^ 2 / 4)
    _ = ENNReal.ofReal (η * ((1 - ε) / 2)) * ENNReal.ofReal ((1 - ε) / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ∫⁻ s : unitInterval,
          S.indicator (fun _ ↦ ENNReal.ofReal (η * ((1 - ε) / 2))) s ∂unitLebesgue := by
        rw [lintegral_indicator hS_meas, lintegral_const, Measure.restrict_apply_univ, hS_vol]
    _ ≤ ∫⁻ s : unitInterval, unitLebesgue (Prod.mk s ⁻¹' brokenRegion ε η) ∂unitLebesgue :=
        lintegral_mono hslice_ge

/-- Quantitative upper bound on the no-break probability of $\Psi_n^\eta$ for $\epsilon \in (0, 1)$,
$n > \log(1/\epsilon)$, and $\eta = \log(1/\epsilon)/n$:
$$\lambda\big(\{\phi \in \mathbb{V} : f_\epsilon(\phi) \le f_\epsilon(\Psi_n^\eta(\phi))\}\big)
  \le \exp\!\Big(-\frac{(1 - \epsilon)^2}{2}\log\frac{1}{\epsilon}\Big).$$ -/
theorem vertexMeasure_noBreak_boxScaleTransform_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : Real.log (1 / ε) < (n : ℝ)) :
    vertexMeasure {φ : VertexConfig |
      edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)} ≤
      ENNReal.ofReal (Real.exp (-((1 - ε) ^ 2 / 2 * Real.log (1 / ε)))) := by
  classical
  have hlog_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr hε1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hlog_pos.trans hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  set η : ℝ := Real.log (1 / ε) / n
  have hη0 : 0 < η := div_pos hlog_pos hn_pos
  have hη1 : η < 1 := (div_lt_one hn_pos).mpr hn
  let pairVerts : Fin (2 * n) → Finset Vertex :=
    fun k ↦ {innerTopVertex n k, outerTopVertex n k}
  have hdisj : Pairwise (Function.onFun Disjoint pairVerts) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    have hv1_0 : v 0 = (k₁.1 : ℤ) := by
      rcases Finset.mem_insert.mp hv1 with rfl | hmem
      · rfl
      · rw [Finset.mem_singleton.mp hmem]; rfl
    have hv2_0 : v 0 = (k₂.1 : ℤ) := by
      rcases Finset.mem_insert.mp hv2 with rfl | hmem
      · rfl
      · rw [Finset.mem_singleton.mp hmem]; rfl
    exact hne (Fin.ext (Int.ofNat.inj (hv1_0.symm.trans hv2_0)))
  have hindep : iIndepFun
      (fun (k : Fin (2 * n)) (φ : VertexConfig) (v : pairVerts k) ↦ φ v.1) vertexMeasure :=
    iIndepFun_eval_vertexMeasure.finsets_comp
      (fun v ↦ (measurable_pi_apply v).aemeasurable) pairVerts hdisj
  let notBroken : Fin (2 * n) → Set VertexConfig :=
    fun k ↦ (fun φ : VertexConfig ↦ (φ (innerTopVertex n k), φ (outerTopVertex n k))) ⁻¹'
      (brokenRegion ε η)ᶜ
  have hcomap : ∀ k : Fin (2 * n),
      MeasurableSet[MeasurableSpace.comap
        (fun (φ : VertexConfig) (v : pairVerts k) ↦ φ v.1) MeasurableSpace.pi]
        (notBroken k) := by
    intro k
    have ha_mem : innerTopVertex n k ∈ pairVerts k := Finset.mem_insert_self _ _
    have hb_mem : outerTopVertex n k ∈ pairVerts k :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let proj : ((v : pairVerts k) → unitInterval) → unitInterval × unitInterval :=
      fun u ↦ (u ⟨innerTopVertex n k, ha_mem⟩, u ⟨outerTopVertex n k, hb_mem⟩)
    have hproj : Measurable proj := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact ⟨proj ⁻¹' (brokenRegion ε η)ᶜ, (measurableSet_brokenRegion ε η).compl.preimage hproj, rfl⟩
  have hsub : {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)} ⊆
      ⋂ k : Fin (2 * n), notBroken k := by
    intro φ hle
    rw [Set.mem_iInter]
    intro k hmem_brk
    let he : DirEdge :=
      ⟨(innerTopVertex n k, outerTopVertex n k), adj_innerTopVertex_outerTopVertex n k⟩
    have hopen : edgeMap ε φ he = true := (edgeMap_apply_eq_true ε φ he).mpr hmem_brk.2
    have hopen_psi : edgeMap ε (boxScaleTransform n η φ) he = true :=
      edgeConfig_le_iff.mp hle he hopen
    rw [edgeMap_apply_eq_true, coe_boxScaleTransform_apply n hη0.le hη1,
      coe_boxScaleTransform_apply n hη0.le hη1] at hopen_psi
    change boxScaleFactor n η (outerTopVertex n k) * (φ (outerTopVertex n k) : ℝ) <
      boxScaleFactor n η (innerTopVertex n k) * (φ (innerTopVertex n k) : ℝ) + ε at hopen_psi
    rw [boxScaleFactor_innerTopVertex hn1 η k, boxScaleFactor_outerTopVertex hn1 η k,
      one_mul] at hopen_psi
    exact not_lt_of_ge hmem_brk.1 hopen_psi
  have hfactor_le : ∀ k : Fin (2 * n),
      vertexMeasure (notBroken k) ≤ ENNReal.ofReal (1 - η * (1 - ε) ^ 2 / 4) := by
    intro k
    have hmap : vertexMeasure.map
        (fun φ : VertexConfig ↦ (φ (innerTopVertex n k), φ (outerTopVertex n k))) =
        unitLebesgue.prod unitLebesgue := by
      rw [vertexMeasure_def]
      exact Measure.infinitePi_map_eval_prod (innerTopVertex_ne_outerTopVertex n k)
    have hmeas_brk :
        vertexMeasure
          ((fun φ : VertexConfig ↦ (φ (innerTopVertex n k), φ (outerTopVertex n k))) ⁻¹'
            brokenRegion ε η) =
          (unitLebesgue.prod unitLebesgue) (brokenRegion ε η) := by
      rw [← hmap, Measure.map_apply
        ((measurable_pi_apply (innerTopVertex n k)).prodMk
          (measurable_pi_apply (outerTopVertex n k)))
        (measurableSet_brokenRegion ε η)]
    have hcomp_meas : MeasurableSet
        ((fun φ : VertexConfig ↦ (φ (innerTopVertex n k), φ (outerTopVertex n k))) ⁻¹'
          brokenRegion ε η) :=
      (measurableSet_brokenRegion ε η).preimage
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    change vertexMeasure
      (((fun φ : VertexConfig ↦ (φ (innerTopVertex n k), φ (outerTopVertex n k))) ⁻¹'
        brokenRegion ε η)ᶜ) ≤ _
    rw [measure_compl hcomp_meas (measure_ne_top vertexMeasure _), measure_univ, hmeas_brk]
    have hbrk_ge := prod_unitLebesgue_brokenRegion_ge hε0 hε1 hη0 hη1
    have hnonneg : 0 ≤ η * (1 - ε) ^ 2 / 4 := by positivity
    rw [← ENNReal.ofReal_one]
    exact (tsub_le_tsub le_rfl hbrk_ge).trans_eq (ENNReal.ofReal_sub 1 hnonneg).symm
  have hbase_nonneg : 0 ≤ 1 - η * (1 - ε) ^ 2 / 4 := by
    have hsq_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h1m_le_exp : 1 - η * (1 - ε) ^ 2 / 4 ≤ Real.exp (-(η * (1 - ε) ^ 2 / 4)) := by
    have := Real.add_one_le_exp (-(η * (1 - ε) ^ 2 / 4))
    linarith
  have hexp_eq : Real.exp (-(η * (1 - ε) ^ 2 / 4)) ^ (2 * n) =
      Real.exp (-((1 - ε) ^ 2 / 2 * Real.log (1 / ε))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    dsimp only [η]
    push_cast
    field_simp [hn0]
    ring
  calc vertexMeasure {φ : VertexConfig | edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n η φ)}
    _ ≤ vertexMeasure (⋂ k : Fin (2 * n), notBroken k) := measure_mono hsub
    _ = ∏ k : Fin (2 * n), vertexMeasure (notBroken k) := hindep.meas_iInter hcomap
    _ ≤ ∏ _ : Fin (2 * n), ENNReal.ofReal (1 - η * (1 - ε) ^ 2 / 4) :=
        Finset.prod_le_prod fun k _ ↦ hfactor_le k
    _ = ENNReal.ofReal ((1 - η * (1 - ε) ^ 2 / 4) ^ (2 * n)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hbase_nonneg]
    _ ≤ ENNReal.ofReal (Real.exp (-(η * (1 - ε) ^ 2 / 4)) ^ (2 * n)) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hbase_nonneg h1m_le_exp (2 * n))
    _ = ENNReal.ofReal (Real.exp (-((1 - ε) ^ 2 / 2 * Real.log (1 / ε)))) := by
        rw [hexp_eq]

/-- Non-vacuity witness for the hypotheses $\epsilon \in (0, 1)$ and $n > 1 / \epsilon$. -/
theorem exists_eps_and_nat_inv_lt :
    ∃ (ε : ℝ) (n : ℕ), 0 < ε ∧ ε < 1 ∧ 1 / ε < (n : ℝ) :=
  ⟨1 / 2, 3, by norm_num, by norm_num, by norm_num⟩

/-- Non-existence of a universal lower bound independent of $\epsilon$: there is no constant
$\delta > 0$ independent of both $\epsilon \in (0, 1)$ and $n > 1 / \epsilon$ lower-bounding the
probability that $\Psi_n^{\log(1/\epsilon)/n}$ breaks no open directed edges. -/
theorem not_exists_universal_delta_noBreak_boxScaleTransform :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 1 / ε < (n : ℝ) →
      ENNReal.ofReal δ ≤
        vertexMeasure {φ : VertexConfig |
          edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)} := by
  rintro ⟨δ, hδ, hall⟩
  let m : ℝ := min 1 δ
  have hm0 : 0 < m := lt_min zero_lt_one hδ
  have hm1 : m ≤ 1 := min_le_left 1 δ
  have hmδ : m ≤ δ := min_le_right 1 δ
  let ε : ℝ := m ^ 8 / 2
  have hm8_pos : 0 < m ^ 8 := pow_pos hm0 8
  have hm8_le1 : m ^ 8 ≤ 1 := pow_le_one₀ hm0.le hm1
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_half : ε ≤ 1 / 2 := by dsimp only [ε]; linarith
  have hε1 : ε < 1 := by linarith
  let n : ℕ := Nat.floor (1 / ε) + 1
  have hn_inv : 1 / ε < (n : ℝ) := by
    simpa [n] using Nat.lt_floor_add_one (1 / ε)
  have hn_log : Real.log (1 / ε) < (n : ℝ) := by
    have hle := Real.log_le_sub_one_of_pos (one_div_pos.mpr hε0)
    linarith
  have hle_exp : ENNReal.ofReal δ ≤
      ENNReal.ofReal (Real.exp (-((1 - ε) ^ 2 / 2 * Real.log (1 / ε)))) :=
    (hall ε hε0 hε1 n hn_inv).trans (vertexMeasure_noBreak_boxScaleTransform_le hε0 hε1 hn_log)
  have hreal_le : δ ≤ Real.exp (-((1 - ε) ^ 2 / 2 * Real.log (1 / ε))) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle_exp
  have hinv_lt : (m⁻¹) ^ 8 < 1 / ε := by
    rw [inv_pow, ← one_div]
    exact one_div_lt_one_div_of_lt hε0 (by dsimp only [ε]; linarith)
  have hlog_gt : 8 * Real.log (m⁻¹) < Real.log (1 / ε) := by
    have hlt := Real.log_lt_log (pow_pos (inv_pos.mpr hm0) 8) hinv_lt
    rwa [Real.log_pow] at hlt
  have hlog_m_nonneg : 0 ≤ Real.log (m⁻¹) :=
    Real.log_nonneg ((one_le_inv₀ hm0).mpr hm1)
  have hlog_eps_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).mpr hε1)
  have hcoeff_ge : 1 / 8 ≤ (1 - ε) ^ 2 / 2 := by nlinarith
  have hprod_gt : Real.log (m⁻¹) < (1 - ε) ^ 2 / 2 * Real.log (1 / ε) := by
    calc Real.log (m⁻¹)
      _ = (1 / 8 : ℝ) * (8 * Real.log (m⁻¹)) := by ring
      _ < (1 / 8 : ℝ) * Real.log (1 / ε) := by linarith
      _ ≤ (1 - ε) ^ 2 / 2 * Real.log (1 / ε) :=
          mul_le_mul_of_nonneg_right hcoeff_ge hlog_eps_pos.le
  have hexp_lt : Real.exp (-((1 - ε) ^ 2 / 2 * Real.log (1 / ε))) < m := by
    have hlt := Real.exp_lt_exp.mpr (neg_lt_neg hprod_gt)
    rwa [Real.exp_neg (Real.log m⁻¹), Real.exp_log (inv_pos.mpr hm0), inv_inv] at hlt
  linarith

/-- Non-existence of a universal lower bound independent of $\epsilon$ stated over the full
positive standing parameter range $\epsilon \in (0, 1]$. -/
theorem not_exists_universal_delta_noBreak_boxScaleTransform_Ioc :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 1 / ε < (n : ℝ) →
      ENNReal.ofReal δ ≤
        vertexMeasure {φ : VertexConfig |
          edgeMap ε φ ≤ edgeMap ε (boxScaleTransform n (Real.log (1 / ε) / n) φ)} :=
  fun ⟨δ, hδ, hall⟩ ↦ not_exists_universal_delta_noBreak_boxScaleTransform
    ⟨δ, hδ, fun ε hε0 hε1 n hn ↦ hall ε hε0 hε1.le n hn⟩

end NoBreakUniversalCounterexample

end Papers.arxiv_2101_09383
