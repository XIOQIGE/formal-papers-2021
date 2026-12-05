module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2104_05073.OrthantAndLowDim
public import Papers.arxiv_2104_05073.StripKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multipoint Spin Correlators, Clustering, Large-Width Limits, and Subleading Definitions

This module formalizes connected, disconnected, and full `n`-point spin correlation functions on a
phase-separated strip, subset restrictions and prefix marginalization of joint passage
probabilities, asymptotic clustering as any horizontal coordinate tends to `∓∞`, the infinite-width
limit `R → ∞`, and the canonical `O(R⁻¹/²)` field-theoretic and probabilistic subleading spin
correlator definitions from Alessio Squarcini, *"Multipoint correlation functions at phase
separation. Exact results from field theory"*, `arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Subset restriction, clustering, and prefix marginalization**:
  `StripConfig.restrictSubset`, `StripConfig.restrictSingleton`, `StripConfig.prefixConfig`,
  `tendsto_stripClusterFun_atBot`, `tendsto_stripClusterFun_atTop`,
  `integral_passageProb_prefix`.
* **Connected, disconnected, and full spin correlators**:
  `vevJump`, `vevHalfJump`, `vevAvg`, `spinConnectedCorrelator`, `spinCorrelatorSector`,
  `disconnectedDiagramCount`, `card_powersetCard_connected`, `sum_choose_eq_two_pow`,
  `spinCorrelatorSector_zero`, `spinCorrelatorSector_self`, `spinCorrelator`,
  `spinCorrelator_eq_sum_powerset`, `spinCorrelator_one`, `spinCorrelator_one_ising`,
  `spinCorrelator_two`, `spinCorrelator_three`, `tendsto_spinCorrelator_atBot`,
  `tendsto_spinCorrelator_atTop`.
* **Large-width limit `R → ∞`**:
  `tendsto_bridgeCorrMatrix_atTop`, `tendsto_chiVar_atTop`, `mkStripConfigAtWidth`,
  `stripClusterFunAtWidth`, `spinCorrelatorAtWidth`, `tendsto_stripClusterFun_width_atTop`,
  `tendsto_spinCorrelator_width_atTop`, `tendsto_spinCorrelator_width_atTop_const`.
* **Order-`R⁻¹/²` field-theoretic and probabilistic correlator definitions**:
  `subleadingCoeffI`, `spinConnectedSubleading`, `spinCorrelatorSubleading`,
  `probSharpProfile`, `probSubleadingCorrelator`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  * Sec. 2.1 (`(29012021_0917)`, `(07062020_02)`–`(29012021_0848)`): `integral_passageProb_prefix`,
    `vevJump`, `vevHalfJump`, `spinConnectedCorrelator`.
  * Sec. 2.3–2.4 (`(29012021_1001)`–`(29012021_1002)`, Theorem `clusteringGn`): `vevAvg`,
    `spinCorrelatorSector`, `disconnectedDiagramCount`, `spinCorrelator`, `spinCorrelator_one`,
    `spinCorrelator_two`, `spinCorrelator_three`, `tendsto_spinCorrelator_atBot`,
    `tendsto_spinCorrelator_atTop`.
  * Sec. 2.5: `tendsto_bridgeCorrMatrix_atTop`, `tendsto_chiVar_atTop`,
    `tendsto_stripClusterFun_width_atTop`, `tendsto_spinCorrelator_width_atTop`,
    `tendsto_spinCorrelator_width_atTop_const`.
  * Sec. 3.1–3.3 (`(29012021_1117)`, `(29012021_1613)`): `subleadingCoeffI`,
    `spinConnectedSubleading`, `spinCorrelatorSubleading`, `probSharpProfile`,
    `probSubleadingCorrelator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2104_05073

/-! ### 1. Subset Restriction, Strip-Level Clustering, and Prefix Marginalization -/

section SubsetAndMarginalization

/-- Restriction of an `n`-point strip configuration `c` to an ordered subset `K` of insertion
indices. -/
def StripConfig.restrictSubset {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    StripConfig K.card where
  R := c.R
  m := c.m
  x := c.x ∘ subsetEmbed K
  y := c.y ∘ subsetEmbed K
  hR := c.hR
  hm := c.hm
  hy_top hk := by
    let j : Fin n := subsetEmbed K ⟨0, hk⟩
    have : NeZero n := ⟨j.pos.ne'⟩
    exact lt_of_le_of_lt (c.hy_strictAnti.antitone (Fin.zero_le j)) (c.hy_top j.pos)
  hy_strictAnti := c.hy_strictAnti.comp_strictMono (K.orderEmbOfFin rfl).strictMono
  hy_bot hk := by
    let j : Fin n := subsetEmbed K ⟨K.card - 1, Nat.sub_lt hk zero_lt_one⟩
    exact lt_of_lt_of_le (c.hy_bot j.pos)
      (c.hy_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)))

/-- Definitional unfolding of `StripConfig.restrictSubset`. -/
theorem StripConfig.restrictSubset_def {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    c.restrictSubset K =
      { R := c.R
        m := c.m
        x := c.x ∘ subsetEmbed K
        y := c.y ∘ subsetEmbed K
        hR := c.hR
        hm := c.hm
        hy_top := by
          intro hk
          let j : Fin n := subsetEmbed K ⟨0, hk⟩
          have : NeZero n := ⟨j.pos.ne'⟩
          exact lt_of_le_of_lt (c.hy_strictAnti.antitone (Fin.zero_le j)) (c.hy_top j.pos)
        hy_strictAnti := c.hy_strictAnti.comp_strictMono (K.orderEmbOfFin rfl).strictMono
        hy_bot := by
          intro hk
          let j : Fin n := subsetEmbed K ⟨K.card - 1, Nat.sub_lt hk zero_lt_one⟩
          exact lt_of_lt_of_le (c.hy_bot j.pos)
            (c.hy_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))) } := by
  rfl

@[simp]
theorem StripConfig.restrictSubset_R {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).R = c.R := by
  rfl

@[simp]
theorem StripConfig.restrictSubset_m {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).m = c.m := by
  rfl

@[simp]
theorem StripConfig.restrictSubset_x {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).x = c.x ∘ subsetEmbed K := by
  rfl

@[simp]
theorem StripConfig.restrictSubset_y {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).y = c.y ∘ subsetEmbed K := by
  rfl

@[simp]
theorem StripConfig.tau_restrictSubset {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).tau = c.tau ∘ subsetEmbed K := by
  rfl

@[simp]
theorem StripConfig.eta_restrictSubset {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).eta = c.eta ∘ subsetEmbed K := by
  rfl

/-- Compatibility of normalized scaling coordinates under `StripConfig.restrictSubset`. -/
@[simp]
theorem StripConfig.chi_restrictSubset {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).chi = c.chi ∘ subsetEmbed K := by
  rfl

/-- Principal-submatrix compatibility of `corrMatrix` under `StripConfig.restrictSubset`. -/
@[simp]
theorem StripConfig.corrMatrix_restrictSubset {n : ℕ} (c : StripConfig n) (K : Finset (Fin n)) :
    (c.restrictSubset K).corrMatrix = c.corrMatrix.submatrix (subsetEmbed K) (subsetEmbed K) := by
  rfl

/-- Single-point strip configuration extracted at insertion index `j`. -/
def StripConfig.restrictSingleton {n : ℕ} (c : StripConfig n) (j : Fin n) : StripConfig 1 where
  R := c.R
  m := c.m
  x := fun _ => c.x j
  y := fun _ => c.y j
  hR := c.hR
  hm := c.hm
  hy_top _ := (abs_lt.mp (c.abs_y_lt j)).2
  hy_strictAnti i₁ i₂ h := absurd (Subsingleton.elim i₁ i₂) h.ne
  hy_bot _ := by linarith [(abs_lt.mp (c.abs_y_lt j)).1]

/-- Definitional unfolding of `StripConfig.restrictSingleton`. -/
theorem StripConfig.restrictSingleton_def {n : ℕ} (c : StripConfig n) (j : Fin n) :
    c.restrictSingleton j =
      { R := c.R
        m := c.m
        x := fun _ => c.x j
        y := fun _ => c.y j
        hR := c.hR
        hm := c.hm
        hy_top := fun _ => (abs_lt.mp (c.abs_y_lt j)).2
        hy_strictAnti := fun i₁ i₂ h => absurd (Subsingleton.elim i₁ i₂) h.ne
        hy_bot := fun _ => by linarith [(abs_lt.mp (c.abs_y_lt j)).1] } := by
  rfl

@[simp]
theorem StripConfig.restrictSingleton_R {n : ℕ} (c : StripConfig n) (j : Fin n) :
    (c.restrictSingleton j).R = c.R := by
  rfl

@[simp]
theorem StripConfig.restrictSingleton_m {n : ℕ} (c : StripConfig n) (j : Fin n) :
    (c.restrictSingleton j).m = c.m := by
  rfl

@[simp]
theorem StripConfig.restrictSingleton_x {n : ℕ} (c : StripConfig n) (j : Fin n) (i : Fin 1) :
    (c.restrictSingleton j).x i = c.x j := by
  rfl

@[simp]
theorem StripConfig.restrictSingleton_y {n : ℕ} (c : StripConfig n) (j : Fin n) (i : Fin 1) :
    (c.restrictSingleton j).y i = c.y j := by
  rfl

@[simp]
theorem StripConfig.tau_restrictSingleton {n : ℕ} (c : StripConfig n) (j : Fin n) (i : Fin 1) :
    (c.restrictSingleton j).tau i = c.tau j := by
  rfl

@[simp]
theorem StripConfig.eta_restrictSingleton {n : ℕ} (c : StripConfig n) (j : Fin n) (i : Fin 1) :
    (c.restrictSingleton j).eta i = c.eta j := by
  rfl

@[simp]
theorem StripConfig.chi_restrictSingleton {n : ℕ} (c : StripConfig n) (j : Fin n) (i : Fin 1) :
    (c.restrictSingleton j).chi i = c.chi j := by
  rfl

private lemma clusterPoly_castOrderIso {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (S : Matrix (Fin m₂) (Fin m₂) ℝ) (z : Fin m₂ → ℝ) :
    clusterPoly m₁ (S.submatrix (Fin.castOrderIso h) (Fin.castOrderIso h))
      (z ∘ Fin.castOrderIso h) = clusterPoly m₂ S z := by
  subst h
  rfl

/-- On the empty subset, `stripClusterFun (c.restrictSubset ∅) = 1`. -/
@[simp]
theorem stripClusterFun_restrictSubset_empty {n : ℕ} (c : StripConfig n) :
    stripClusterFun (c.restrictSubset ∅) = 1 := by
  rw [stripClusterFun_def]
  exact clusterPoly_castOrderIso Finset.card_empty
    ((c.restrictSubset ∅).corrMatrix.submatrix (Fin.castOrderIso Finset.card_empty).symm
      (Fin.castOrderIso Finset.card_empty).symm)
    ((fun j => √2 * (c.restrictSubset ∅).chi j) ∘
      (Fin.castOrderIso Finset.card_empty).symm) |>.trans (clusterPoly_zero _ _)

/-- On `Finset.univ`, `stripClusterFun (c.restrictSubset Finset.univ) = stripClusterFun c`. -/
@[simp]
theorem stripClusterFun_restrictSubset_univ {n : ℕ} (c : StripConfig n) :
    stripClusterFun (c.restrictSubset Finset.univ) = stripClusterFun c := by
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃o Fin n :=
    Fin.castOrderIso (Finset.card_fin n)
  have he : ⇑(subsetEmbed (Finset.univ : Finset (Fin n))) = ⇑e := by
    rw [subsetEmbed_def]
    exact (Finset.orderEmbOfFin_unique rfl (fun _ => Finset.mem_univ _) e.strictMono).symm
  rw [stripClusterFun_def, stripClusterFun_def, StripConfig.corrMatrix_restrictSubset,
    StripConfig.chi_restrictSubset]
  have hS : c.corrMatrix.submatrix (subsetEmbed (Finset.univ : Finset (Fin n)))
      (subsetEmbed (Finset.univ : Finset (Fin n))) = c.corrMatrix.submatrix e e := by
    rw [he]
  have hz : (fun j => √2 * (c.chi ∘ subsetEmbed (Finset.univ : Finset (Fin n))) j) =
      (fun j => √2 * c.chi j) ∘ e := by
    rw [he]; rfl
  rw [hS, hz]
  exact clusterPoly_castOrderIso (Finset.card_fin n) c.corrMatrix _

/-- On a singleton `{j}`, `stripClusterFun (c.restrictSubset {j})` agrees with
`stripClusterFun (c.restrictSingleton j)`. -/
theorem stripClusterFun_restrictSubset_singleton {n : ℕ} (c : StripConfig n) (j : Fin n) :
    stripClusterFun (c.restrictSubset {j}) = stripClusterFun (c.restrictSingleton j) := by
  let e : Fin ({j} : Finset (Fin n)).card ≃o Fin 1 :=
    Fin.castOrderIso (Finset.card_singleton j)
  have he : ∀ k : Fin ({j} : Finset (Fin n)).card, subsetEmbed {j} k = j := fun k => by
    have hmem := Finset.orderEmbOfFin_mem ({j} : Finset (Fin n)) rfl k
    exact Finset.mem_singleton.mp hmem
  rw [stripClusterFun_def, stripClusterFun_def, StripConfig.corrMatrix_restrictSubset,
    StripConfig.chi_restrictSubset]
  have hS : c.corrMatrix.submatrix (subsetEmbed {j}) (subsetEmbed {j}) =
      (c.restrictSingleton j).corrMatrix.submatrix e e := by
    ext a b
    simp [StripConfig.corrMatrix_def, bridgeCorrMatrix_def, he]
  have hz : (fun k => √2 * (c.chi ∘ subsetEmbed {j}) k) =
      (fun k => √2 * (c.restrictSingleton j).chi k) ∘ e := by
    ext a
    simp [Function.comp_apply, he]
  rw [hS, hz]
  exact clusterPoly_castOrderIso (Finset.card_singleton j) (c.restrictSingleton j).corrMatrix _

/-- Compatibility of `stripClusterFun` with `removeIdx` subset embeddings. -/
theorem stripClusterFun_restrictSubset_map_removeIdx {n : ℕ} (c : StripConfig (n + 1))
    (j : Fin (n + 1)) (L : Finset (Fin n)) :
    stripClusterFun (c.restrictSubset (L.map (removeIdx j))) =
      stripClusterFun ((c.removePoint j).restrictSubset L) := by
  let K := L.map (removeIdx j)
  let e : Fin K.card ≃o Fin L.card := Fin.castOrderIso (Finset.card_map _)
  let f : Fin K.card → Fin (n + 1) := fun k => removeIdx j (subsetEmbed L (e k))
  have hf_mem : ∀ k, f k ∈ K := fun k =>
    Finset.mem_map_of_mem (removeIdx j) (Finset.orderEmbOfFin_mem L rfl (e k))
  have hf_mono : StrictMono f :=
    (Fin.strictMono_succAbove j).comp ((L.orderEmbOfFin rfl).strictMono.comp e.strictMono)
  have heq : ⇑(subsetEmbed K) = f := by
    rw [subsetEmbed_def]
    exact (Finset.orderEmbOfFin_unique rfl hf_mem hf_mono).symm
  rw [stripClusterFun_def, stripClusterFun_def, StripConfig.corrMatrix_restrictSubset,
    StripConfig.chi_restrictSubset]
  have hS : c.corrMatrix.submatrix (subsetEmbed K) (subsetEmbed K) =
      ((c.removePoint j).restrictSubset L).corrMatrix.submatrix e e := by
    ext a b
    simp [heq, f, StripConfig.corrMatrix_def, bridgeCorrMatrix_def, StripConfig.tau_def,
      removeIdx_def]
  have hz : (fun k => √2 * (c.chi ∘ subsetEmbed K) k) =
      (fun k => √2 * ((c.removePoint j).restrictSubset L).chi k) ∘ e := by
    ext a
    simp [Function.comp_apply, heq, f, StripConfig.chi_def, removeIdx_def]
  rw [hS, hz]
  exact clusterPoly_castOrderIso (Finset.card_map _)
    ((c.removePoint j).restrictSubset L).corrMatrix _

private lemma chi_updateX_fun {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) :
    (fun i => √2 * (c.updateX j t).chi i) =
      Function.update (fun i => √2 * c.chi i) j
        (√2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * t) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self, StripConfig.chi_def, chiVar_def, rescaledX_def,
      StripConfig.tau_def, StripConfig.updateX_R, StripConfig.updateX_m, StripConfig.updateX_x,
      StripConfig.updateX_y]
    ring
  · simp [Function.update_of_ne hij, StripConfig.chi_def]

/-- Strip-level clustering as `x_j → -∞`: `stripClusterFun (c.updateX j t)` converges to
`-stripClusterFun (c.removePoint j)`. -/
theorem tendsto_stripClusterFun_atBot {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    Tendsto (fun t => stripClusterFun (c.updateX j t)) atBot
      (𝓝 (-stripClusterFun (c.removePoint j))) := by
  let α : ℝ := √2 / (corrScale c.R c.m * kappaFactor (c.tau j))
  have hα : 0 < α := div_pos (Real.sqrt_pos.mpr two_pos)
    (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
  have hscale : Tendsto (fun t : ℝ => α * t) atBot atBot :=
    Tendsto.const_mul_atBot hα tendsto_id
  have hpoly := (tendsto_clusterPoly_atBot j c.corrMatrix_posSemidef
    (fun i => √2 * c.chi i)).comp hscale
  have hfn : (fun t => stripClusterFun (c.updateX j t)) =
      (fun s => clusterPoly (n + 1) c.corrMatrix
        (Function.update (fun i => √2 * c.chi i) j s)) ∘ (fun t => α * t) := by
    ext t
    simp only [Function.comp_apply, stripClusterFun_def, StripConfig.corrMatrix_updateX,
      chi_updateX_fun, α]
  rw [hfn]
  exact hpoly

/-- Strip-level clustering as `x_j → +∞`: `stripClusterFun (c.updateX j t)` converges to
`stripClusterFun (c.removePoint j)`. -/
theorem tendsto_stripClusterFun_atTop {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    Tendsto (fun t => stripClusterFun (c.updateX j t)) atTop
      (𝓝 (stripClusterFun (c.removePoint j))) := by
  let α : ℝ := √2 / (corrScale c.R c.m * kappaFactor (c.tau j))
  have hα : 0 < α := div_pos (Real.sqrt_pos.mpr two_pos)
    (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
  have hscale : Tendsto (fun t : ℝ => α * t) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_id
  have hpoly := (tendsto_clusterPoly_atTop j c.corrMatrix_posSemidef
    (fun i => √2 * c.chi i)).comp hscale
  have hfn : (fun t => stripClusterFun (c.updateX j t)) =
      (fun s => clusterPoly (n + 1) c.corrMatrix
        (Function.update (fun i => √2 * c.chi i) j s)) ∘ (fun t => α * t) := by
    ext t
    simp only [Function.comp_apply, stripClusterFun_def, StripConfig.corrMatrix_updateX,
      chi_updateX_fun, α]
  rw [hfn]
  exact hpoly

/-- Prefix `k`-point configuration obtained by retaining the first `k` insertions of a
`(k + m)`-point strip configuration. -/
def StripConfig.prefixConfig {k m : ℕ} (c : StripConfig (k + m)) : StripConfig k where
  R := c.R
  m := c.m
  x := fun i => c.x (Fin.castAdd m i)
  y := fun i => c.y (Fin.castAdd m i)
  hR := c.hR
  hm := c.hm
  hy_top hk := c.hy_top (Nat.add_pos_left hk m)
  hy_strictAnti := c.hy_strictAnti.comp_strictMono fun _ _ hij => hij
  hy_bot hk := lt_of_lt_of_le (c.hy_bot (Nat.add_pos_left hk m))
    (c.hy_strictAnti.antitone (Fin.mk_le_mk.mpr (by simp; omega)))

/-- Definitional unfolding of `StripConfig.prefixConfig`. -/
theorem StripConfig.prefixConfig_def {k m : ℕ} (c : StripConfig (k + m)) :
    c.prefixConfig =
      { R := c.R
        m := c.m
        x := fun i => c.x (Fin.castAdd m i)
        y := fun i => c.y (Fin.castAdd m i)
        hR := c.hR
        hm := c.hm
        hy_top := fun hk => c.hy_top (Nat.add_pos_left hk m)
        hy_strictAnti := c.hy_strictAnti.comp_strictMono fun _ _ hij => hij
        hy_bot := fun hk => lt_of_lt_of_le (c.hy_bot (Nat.add_pos_left hk m))
          (c.hy_strictAnti.antitone (Fin.mk_le_mk.mpr (by simp; omega))) } := by
  rfl

@[simp]
theorem StripConfig.prefixConfig_R {k m : ℕ} (c : StripConfig (k + m)) :
    c.prefixConfig.R = c.R := by
  rfl

@[simp]
theorem StripConfig.prefixConfig_m {k m : ℕ} (c : StripConfig (k + m)) :
    c.prefixConfig.m = c.m := by
  rfl

@[simp]
theorem StripConfig.prefixConfig_x {k m : ℕ} (c : StripConfig (k + m)) (i : Fin k) :
    c.prefixConfig.x i = c.x (Fin.castAdd m i) := by
  rfl

@[simp]
theorem StripConfig.prefixConfig_y {k m : ℕ} (c : StripConfig (k + m)) (i : Fin k) :
    c.prefixConfig.y i = c.y (Fin.castAdd m i) := by
  rfl

/-- Correlation matrix of `c.prefixConfig` as the leading `k × k` principal submatrix. -/
@[simp]
theorem StripConfig.corrMatrix_prefixConfig {k m : ℕ} (c : StripConfig (k + m)) :
    c.prefixConfig.corrMatrix = c.corrMatrix.submatrix (Fin.castAdd m) (Fin.castAdd m) := by
  rfl

private lemma measurable_passageProb_x {n : ℕ} (c : StripConfig n) :
    Measurable fun x : Fin n → ℝ => passageProb { c with x := x } := by
  have hm := TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 c.corrMatrix
  have hlin : Measurable (fun x : Fin n → ℝ =>
      WithLp.toLp 2 fun j => √2 * (x j / corrScale c.R c.m / kappaFactor (c.tau j))) := by
    refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp ?_
    exact measurable_pi_iff.mpr fun j => by fun_prop
  have hfn : (fun x : Fin n → ℝ => passageProb { c with x := x }) =
      fun x => (2 : ℝ) ^ ((n : ℝ) / 2) /
          ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
          (WithLp.toLp 2 fun j => √2 * (x j / corrScale c.R c.m / kappaFactor (c.tau j))) := by
    ext x
    rfl
  rw [hfn]
  exact measurable_const.mul (hm.comp hlin)

private lemma integrable_passageProb_updateX {n : ℕ} (c : StripConfig (n + 1))
    (j : Fin (n + 1)) :
    Integrable fun t : ℝ => passageProb (c.updateX j t) := by
  by_contra h
  have h0 := integral_undef h
  linarith [integral_passageProb_updateX c j, passageProb_pos (c.removePoint j)]

private lemma lintegral_passageProb_prefix {k m : ℕ} (c : StripConfig (k + m)) :
    (∫⁻ u : Fin m → ℝ,
        ENNReal.ofReal (passageProb { c with x := Fin.append c.prefixConfig.x u })) =
      ENNReal.ofReal (passageProb c.prefixConfig) := by
  induction m with
  | zero =>
    have heq : ∀ u : Fin 0 → ℝ,
        ({ c with x := Fin.append c.prefixConfig.x u } : StripConfig k) = c.prefixConfig := by
      intro u
      ext i
      · rfl
      · rfl
      · change Fin.append c.prefixConfig.x u (Fin.castAdd 0 i) = c.x i
        rw [Fin.append_left]
        rfl
      · rfl
    simp_rw [heq]
    have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    rw [lintegral_const, huniv, mul_one]
  | succ m ih =>
    let jLast : Fin (k + m + 1) := Fin.last (k + m)
    let cRem : StripConfig (k + m) := c.removePoint jLast
    have hcast_eq : ∀ i : Fin k, (Fin.castAdd m i).castSucc = Fin.castAdd (m + 1) i :=
      fun _ => rfl
    have hpre : cRem.prefixConfig = c.prefixConfig := by
      ext i
      · rfl
      · rfl
      · have hlt : (Fin.castAdd m i).castSucc < jLast :=
          Fin.mk_lt_mk.mpr (by simp; omega)
        simp [cRem, hcast_eq, Fin.succAbove_of_castSucc_lt _ _ hlt]
      · have hlt : (Fin.castAdd m i).castSucc < jLast :=
          Fin.mk_lt_mk.mpr (by simp; omega)
        simp [cRem, hcast_eq, Fin.succAbove_of_castSucc_lt _ _ hlt]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm
    have hf_meas : Measurable (fun u : Fin (m + 1) → ℝ =>
        ENNReal.ofReal (passageProb { c with x := Fin.append c.prefixConfig.x u })) :=
      ENNReal.measurable_ofReal.comp <| (measurable_passageProb_x c).comp <|
        measurable_pi_iff.mpr fun i => by
          by_cases hi : i.val < k
          · have hcast : i = Fin.castAdd (m + 1) ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hcast]
            simp only [Fin.append_left]
            exact measurable_const
          · have hnat : i = Fin.natAdd k ⟨i.val - k, by omega⟩ := Fin.ext (by simp; omega)
            rw [hnat]
            simp only [Fin.append_right]
            exact measurable_pi_apply _
    rw [← hmp.lintegral_comp hf_meas]
    let g : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (passageProb { c with x := Fin.append c.prefixConfig.x (e z) })
    have hg_meas : AEMeasurable g (volume.prod volume) :=
      (hf_meas.comp e.measurable).aemeasurable
    change (∫⁻ z, g z ∂volume.prod volume) = _
    rw [lintegral_prod_symm g hg_meas]
    have hinner : ∀ u' : Fin m → ℝ,
        (∫⁻ t : ℝ, ENNReal.ofReal
            (passageProb { c with x := Fin.append c.prefixConfig.x (e (t, u')) })) =
          ENNReal.ofReal (passageProb { cRem with x := Fin.append cRem.prefixConfig.x u' }) := by
      intro u'
      let cBase : StripConfig (k + (m + 1)) :=
        { c with x := Fin.append c.prefixConfig.x (e (0, u')) }
      have hupd : ∀ t : ℝ,
          ({ c with x := Fin.append c.prefixConfig.x (e (t, u')) } : StripConfig (k + (m + 1))) =
            cBase.updateX jLast t := by
        intro t
        ext i
        · rfl
        · rfl
        · simp only [StripConfig.updateX_x, cBase]
          by_cases hij : i = jLast
          · subst hij
            have hlast : jLast = Fin.natAdd k (Fin.last m) := Fin.ext (by simp [jLast])
            rw [Function.update_self, hlast, Fin.append_right]
            simp [e, MeasurableEquiv.piFinSuccAbove]
          · rw [Function.update_of_ne hij]
            by_cases hik : i.val < k
            · have hc : i = Fin.castAdd (m + 1) ⟨i.val, hik⟩ := Fin.ext rfl
              rw [hc, Fin.append_left, Fin.append_left]
            · let r : Fin (m + 1) := ⟨i.val - k, by omega⟩
              have hr_ne : r ≠ Fin.last m := fun h => hij <| Fin.ext <| by
                have := congrArg Fin.val h; simp [r, jLast] at this ⊢; omega
              obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hr_ne
              have hn : i = Fin.natAdd k ((Fin.last m).succAbove q) :=
                Fin.ext (by rw [hq]; simp [r]; omega)
              rw [hn, Fin.append_right, Fin.append_right]
              simp [e, MeasurableEquiv.piFinSuccAbove]
        · rfl
      have hrem : cBase.removePoint jLast =
          { cRem with x := Fin.append cRem.prefixConfig.x u' } := by
        ext i
        · rfl
        · rfl
        · simp only [StripConfig.removePoint_x, Function.comp_apply, cBase]
          by_cases hik : i.val < k
          · have hi1 : i = Fin.castAdd m ⟨i.val, hik⟩ := Fin.ext rfl
            have hlt_ik : i.castSucc < jLast := Fin.castSucc_lt_last i
            have hi2 : jLast.succAbove i = Fin.castAdd (m + 1) ⟨i.val, hik⟩ :=
              Fin.ext (by rw [Fin.succAbove_of_castSucc_lt _ _ hlt_ik]; rfl)
            rw [hi2, Fin.append_left]
            conv_rhs => rw [hi1, Fin.append_left]
            rw [hpre]
          · have hi_lt : i.val < k + m := i.isLt
            let q : Fin m := ⟨i.val - k, by omega⟩
            have hi1 : i = Fin.natAdd k q := Fin.ext (by simp [q]; omega)
            have hlt_ik : i.castSucc < jLast := Fin.castSucc_lt_last i
            have hlt_qm : q.castSucc < Fin.last m := Fin.castSucc_lt_last q
            have hi2 : jLast.succAbove i = Fin.natAdd k ((Fin.last m).succAbove q) :=
              Fin.ext (by
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt_ik,
                  Fin.succAbove_of_castSucc_lt _ _ hlt_qm]
                simp [q]; omega)
            rw [hi2, Fin.append_right]
            conv_rhs => rw [hi1, Fin.append_right]
            simp [e, MeasurableEquiv.piFinSuccAbove]
        · rfl
      simp_rw [hupd]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_passageProb_updateX cBase jLast)
        (Filter.Eventually.of_forall fun t => passageProb_nonneg _),
        integral_passageProb_updateX, hrem]
    rw [lintegral_congr hinner, ih cRem, hpre]

/-- Marginalization of the joint passage probability over the last `m` horizontal coordinates
yields the `k`-point prefix passage probability. -/
theorem integral_passageProb_prefix {k m : ℕ} (c : StripConfig (k + m)) :
    (∫ u : Fin m → ℝ, passageProb { c with x := Fin.append c.prefixConfig.x u }) =
      passageProb c.prefixConfig := by
  let f : (Fin m → ℝ) → ℝ := fun u => passageProb { c with x := Fin.append c.prefixConfig.x u }
  have hf_meas : Measurable f := (measurable_passageProb_x c).comp <|
    measurable_pi_iff.mpr fun i => by
      by_cases hik : i.val < k
      · rw [show i = Fin.castAdd m ⟨i.val, hik⟩ from Fin.ext rfl]
        simp only [Fin.append_left]
        exact measurable_const
      · rw [show i = Fin.natAdd k ⟨i.val - k, by omega⟩ from Fin.ext (by simp; omega)]
        simp only [Fin.append_right]
        exact measurable_pi_apply _
  have hlint := lintegral_passageProb_prefix c
  have hint : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    simp [HasFiniteIntegral, f, Real.eNorm_of_nonneg (passageProb_nonneg _), hlint]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun u => passageProb_nonneg _) hint.aestronglyMeasurable]
  change (∫⁻ u : Fin m → ℝ, ENNReal.ofReal (f u)).toReal = _
  rw [hlint, ENNReal.toReal_ofReal (passageProb_nonneg _)]

end SubsetAndMarginalization

/-! ### 2. Connected, Disconnected, and Full `n`-Point Spin Correlators -/

section SpinCorrelators

/-- Jump `a - b` of vacuum expectation values across the `ab` interface. -/
def vevJump (a b : ℝ) : ℝ := a - b

/-- Definitional unfolding of `vevJump`. -/
theorem vevJump_def (a b : ℝ) : vevJump a b = a - b := by
  rfl

/-- Half-jump `(a - b) / 2` of vacuum expectation values across the `ab` interface. -/
def vevHalfJump (a b : ℝ) : ℝ := (a - b) / 2

/-- Definitional unfolding of `vevHalfJump`. -/
theorem vevHalfJump_def (a b : ℝ) : vevHalfJump a b = (a - b) / 2 := by
  rfl

/-- Arithmetic average `(a + b) / 2` of vacuum expectation values across the `ab` interface. -/
def vevAvg (a b : ℝ) : ℝ := (a + b) / 2

/-- Definitional unfolding of `vevAvg`. -/
theorem vevAvg_def (a b : ℝ) : vevAvg a b = (a + b) / 2 := by
  rfl

/-- Relation `vevHalfJump a b = vevJump a b / 2`. -/
theorem vevHalfJump_eq_div (a b : ℝ) : vevHalfJump a b = vevJump a b / 2 := by
  rfl

@[simp]
theorem vevAvg_add_vevHalfJump (a b : ℝ) : vevAvg a b + vevHalfJump a b = a := by
  rw [vevAvg_def, vevHalfJump_def]
  ring

@[simp]
theorem vevAvg_sub_vevHalfJump (a b : ℝ) : vevAvg a b - vevHalfJump a b = b := by
  rw [vevAvg_def, vevHalfJump_def]
  ring

/-- Leading-order connected `n`-point spin correlation function `G_n^{\mathrm{CP}}`. -/
def spinConnectedCorrelator {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) : ℝ :=
  (∏ j : Fin n, -vevHalfJump (vevA j) (vevB j)) * stripClusterFun c

/-- Definitional unfolding of `spinConnectedCorrelator`. -/
theorem spinConnectedCorrelator_def {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinConnectedCorrelator c vevA vevB =
      (∏ j : Fin n, -vevHalfJump (vevA j) (vevB j)) * stripClusterFun c := by
  rfl

/-- Sector contribution `(G_n)^{[\mathcal{D}_{ab}^{(m)}]}` with `m` disconnected spin insertions
(guarded to `0` for `n < m`). -/
def spinCorrelatorSector {n : ℕ} (m : ℕ) (c : StripConfig n) (vevA vevB : Fin n → ℝ) : ℝ :=
  if m ≤ n then
    ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
      (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
        (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
        stripClusterFun (c.restrictSubset V)
  else 0

/-- Definitional unfolding of `spinCorrelatorSector`. -/
theorem spinCorrelatorSector_def {n : ℕ} (m : ℕ) (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinCorrelatorSector m c vevA vevB =
      if m ≤ n then
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
          (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
            (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
            stripClusterFun (c.restrictSubset V)
      else 0 := by
  rfl

/-- Evaluation of `spinCorrelatorSector` when `m ≤ n`. -/
theorem spinCorrelatorSector_of_le {n m : ℕ} (hm : m ≤ n) (c : StripConfig n)
    (vevA vevB : Fin n → ℝ) :
    spinCorrelatorSector m c vevA vevB =
      ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
          (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
          stripClusterFun (c.restrictSubset V) := by
  rw [spinCorrelatorSector_def, ite_eq_left_iff.mpr fun h => absurd hm h]

/-- Vanishing of `spinCorrelatorSector` for `n < m`. -/
theorem spinCorrelatorSector_of_gt {n m : ℕ} (hm : n < m) (c : StripConfig n)
    (vevA vevB : Fin n → ℝ) :
    spinCorrelatorSector m c vevA vevB = 0 := by
  rw [spinCorrelatorSector_def, ite_eq_right_iff.mpr fun h => absurd h hm.not_ge]

/-- Total number `2 ^ m * n.choose m` of disconnected diagrams with `m` detached spin fields,
accounting for left/right passage past each detached insertion. -/
def disconnectedDiagramCount (n m : ℕ) : ℕ :=
  2 ^ m * Nat.choose n m

/-- Definitional unfolding of `disconnectedDiagramCount`. -/
theorem disconnectedDiagramCount_def (n m : ℕ) :
    disconnectedDiagramCount n m = 2 ^ m * Nat.choose n m := by
  rfl

/-- Number of connected vertex subsets in the `m`-disconnected sector equals `Nat.choose n m`. -/
theorem card_powersetCard_connected {n m : ℕ} (hm : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).powersetCard (n - m)).card = Nat.choose n m := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hm]

/-- Binomial sum of diagram subset counts across all `m ∈ {0, ..., n}` equals `2 ^ n`. -/
theorem sum_choose_eq_two_pow (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Nat.choose n m = 2 ^ n :=
  Nat.sum_range_choose n

/-- The `m = 0` sector coincides with the connected correlation function `spinConnectedCorrelator`.
-/
@[simp]
theorem spinCorrelatorSector_zero {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinCorrelatorSector 0 c vevA vevB = spinConnectedCorrelator c vevA vevB := by
  have hpc : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [spinCorrelatorSector_of_le (Nat.zero_le n), Nat.sub_zero, hpc, Finset.sum_singleton,
    Finset.sdiff_self, Finset.prod_empty, one_mul, stripClusterFun_restrictSubset_univ,
    spinConnectedCorrelator_def]

/-- The `m = n` fully disconnected sector equals `∏ i, vevAvg (vevA i) (vevB i)`. -/
@[simp]
theorem spinCorrelatorSector_self {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinCorrelatorSector n c vevA vevB = ∏ i : Fin n, vevAvg (vevA i) (vevB i) := by
  rw [spinCorrelatorSector_of_le le_rfl, Nat.sub_self, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.sdiff_empty, Finset.prod_empty,
    stripClusterFun_restrictSubset_empty, mul_one, mul_one]

/-- Leading-order full `n`-point spin correlation function `G_n` summing all sectors
`m = 0, ..., n`. -/
def spinCorrelator {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), spinCorrelatorSector m c vevA vevB

/-- Definitional unfolding of `spinCorrelator`. -/
theorem spinCorrelator_def {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinCorrelator c vevA vevB =
      ∑ m ∈ Finset.range (n + 1), spinCorrelatorSector m c vevA vevB := by
  rfl

/-- For `n = 0`, `spinCorrelator c vevA vevB = 1`. -/
@[simp]
theorem spinCorrelator_zero (c : StripConfig 0) (vevA vevB : Fin 0 → ℝ) :
    spinCorrelator c vevA vevB = 1 := by
  rw [spinCorrelator_def, Finset.sum_range_one, spinCorrelatorSector_zero,
    spinConnectedCorrelator_def, Fin.prod_univ_zero, stripClusterFun_zero, mul_one]

/-- Subset-sum representation of `spinCorrelator` over all subsets `V : Finset (Fin n)`. -/
theorem spinCorrelator_eq_sum_powerset {n : ℕ} (c : StripConfig n) (vevA vevB : Fin n → ℝ) :
    spinCorrelator c vevA vevB =
      ∑ V : Finset (Fin n),
        (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
          (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
          stripClusterFun (c.restrictSubset V) := by
  rw [spinCorrelator_def, ← Finset.sum_range_reflect]
  have hsec : ∀ k ∈ Finset.range (n + 1),
      spinCorrelatorSector (n + 1 - 1 - k) c vevA vevB =
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
            (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
            stripClusterFun (c.restrictSubset V) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    rw [hsub1, spinCorrelatorSector_of_le (Nat.sub_le n k), Nat.sub_sub_self hkn]
  rw [Finset.sum_congr rfl hsec]
  have hmap : ∀ V ∈ (Finset.univ : Finset (Finset (Fin n))), V.card ∈ Finset.range (n + 1) :=
    fun V _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using V.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (Finset.univ.filter fun V : Finset (Fin n) => V.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext V
    simp
  rw [hfilt]

/-- Explicit one-point magnetization profile in terms of `erf (c.chi 0)`. -/
theorem spinCorrelator_one (c : StripConfig 1) (vevA vevB : Fin 1 → ℝ) :
    spinCorrelator c vevA vevB =
      vevAvg (vevA 0) (vevB 0) -
        vevHalfJump (vevA 0) (vevB 0) * TauCeti.Real.erf (c.chi 0) := by
  rw [spinCorrelator_def, Finset.sum_range_succ, Finset.sum_range_one, spinCorrelatorSector_zero,
    spinCorrelatorSector_self, spinConnectedCorrelator_def, Fin.prod_univ_one, Fin.prod_univ_one,
    stripClusterFun_one_eq_erf]
  ring

/-- Ising specialization of the one-point magnetization profile: when `vevA 0 = -M` and
`vevB 0 = M`, `spinCorrelator c vevA vevB = M * erf (c.chi 0)`. -/
theorem spinCorrelator_one_ising (c : StripConfig 1) {vevA vevB : Fin 1 → ℝ} {M : ℝ}
    (ha : vevA 0 = -M) (hb : vevB 0 = M) :
    spinCorrelator c vevA vevB = M * TauCeti.Real.erf (c.chi 0) := by
  rw [spinCorrelator_one, ha, hb, vevAvg_def, vevHalfJump_def]
  ring

/-- Explicit two-point spin correlation function decomposing into `𝒢_2`, `𝒢_1`, and constant VEV
products. -/
theorem spinCorrelator_two (c : StripConfig 2) (vevA vevB : Fin 2 → ℝ) :
    spinCorrelator c vevA vevB =
      vevHalfJump (vevA 0) (vevB 0) * vevHalfJump (vevA 1) (vevB 1) * stripClusterFun c -
        vevHalfJump (vevA 0) (vevB 0) * vevAvg (vevA 1) (vevB 1) *
          stripClusterFun (c.restrictSingleton 0) -
        vevHalfJump (vevA 1) (vevB 1) * vevAvg (vevA 0) (vevB 0) *
          stripClusterFun (c.restrictSingleton 1) +
        vevAvg (vevA 0) (vevB 0) * vevAvg (vevA 1) (vevB 1) := by
  have hp1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have hc0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hc1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  rw [spinCorrelator_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    spinCorrelatorSector_zero, spinCorrelatorSector_self, spinConnectedCorrelator_def,
    spinCorrelatorSector_of_le (by decide : 1 ≤ 2)]
  simp only [Nat.reduceSub]
  rw [hp1, Finset.sum_pair (by decide), hc0, hc1, Fin.prod_univ_two, Fin.prod_univ_two,
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
    stripClusterFun_restrictSubset_singleton, stripClusterFun_restrictSubset_singleton]
  ring

/-- Explicit three-point spin correlation function decomposing into `𝒢_3`, three `𝒢_2` terms,
three `𝒢_1` terms, and the fully disconnected VEV product. -/
theorem spinCorrelator_three (c : StripConfig 3) (vevA vevB : Fin 3 → ℝ) :
    spinCorrelator c vevA vevB =
      -vevHalfJump (vevA 0) (vevB 0) * vevHalfJump (vevA 1) (vevB 1) *
          vevHalfJump (vevA 2) (vevB 2) * stripClusterFun c +
        vevHalfJump (vevA 0) (vevB 0) * vevHalfJump (vevA 1) (vevB 1) *
          vevAvg (vevA 2) (vevB 2) * stripClusterFun (c.removePoint 2) +
        vevHalfJump (vevA 0) (vevB 0) * vevHalfJump (vevA 2) (vevB 2) *
          vevAvg (vevA 1) (vevB 1) * stripClusterFun (c.removePoint 1) +
        vevHalfJump (vevA 1) (vevB 1) * vevHalfJump (vevA 2) (vevB 2) *
          vevAvg (vevA 0) (vevB 0) * stripClusterFun (c.removePoint 0) -
        vevHalfJump (vevA 0) (vevB 0) * vevAvg (vevA 1) (vevB 1) *
          vevAvg (vevA 2) (vevB 2) * stripClusterFun (c.restrictSingleton 0) -
        vevHalfJump (vevA 1) (vevB 1) * vevAvg (vevA 0) (vevB 0) *
          vevAvg (vevA 2) (vevB 2) * stripClusterFun (c.restrictSingleton 1) -
        vevHalfJump (vevA 2) (vevB 2) * vevAvg (vevA 0) (vevB 0) *
          vevAvg (vevA 1) (vevB 1) * stripClusterFun (c.restrictSingleton 2) +
        vevAvg (vevA 0) (vevB 0) * vevAvg (vevA 1) (vevB 1) * vevAvg (vevA 2) (vevB 2) := by
  have hp2 : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hp1 : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  have hm01 : ({0, 1} : Finset (Fin 3)) = Finset.univ.map (removeIdx 2) := by decide
  have hm02 : ({0, 2} : Finset (Fin 3)) = Finset.univ.map (removeIdx 1) := by decide
  have hm12 : ({1, 2} : Finset (Fin 3)) = Finset.univ.map (removeIdx 0) := by decide
  have h2_01 : stripClusterFun (c.restrictSubset {0, 1}) = stripClusterFun (c.removePoint 2) := by
    rw [hm01, stripClusterFun_restrictSubset_map_removeIdx, stripClusterFun_restrictSubset_univ]
  have h2_02 : stripClusterFun (c.restrictSubset {0, 2}) = stripClusterFun (c.removePoint 1) := by
    rw [hm02, stripClusterFun_restrictSubset_map_removeIdx, stripClusterFun_restrictSubset_univ]
  have h2_12 : stripClusterFun (c.restrictSubset {1, 2}) = stripClusterFun (c.removePoint 0) := by
    rw [hm12, stripClusterFun_restrictSubset_map_removeIdx, stripClusterFun_restrictSubset_univ]
  have hc01 : (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} := by decide
  have hc02 : (Finset.univ : Finset (Fin 3)) \ {0, 2} = {1} := by decide
  have hc12 : (Finset.univ : Finset (Fin 3)) \ {1, 2} = {0} := by decide
  have hc0 : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  have hc1 : (Finset.univ : Finset (Fin 3)) \ {1} = {0, 2} := by decide
  have hc2 : (Finset.univ : Finset (Fin 3)) \ {2} = {0, 1} := by decide
  rw [spinCorrelator_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, spinCorrelatorSector_zero, spinCorrelatorSector_self,
    spinConnectedCorrelator_def, spinCorrelatorSector_of_le (by decide : 1 ≤ 3),
    spinCorrelatorSector_of_le (by decide : 2 ≤ 3)]
  simp only [Nat.reduceSub]
  rw [hp2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hp1, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    h2_01, h2_02, h2_12, hc01, hc02, hc12, hc0, hc1, hc2,
    stripClusterFun_restrictSubset_singleton, stripClusterFun_restrictSubset_singleton,
    stripClusterFun_restrictSubset_singleton, Fin.prod_univ_three, Fin.prod_univ_three,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
  ring

private lemma powerset_succ_split {n : ℕ} (j : Fin (n + 1)) (F : Finset (Fin (n + 1)) → ℝ) :
    (∑ V : Finset (Fin (n + 1)), F V) =
      ∑ L : Finset (Fin n),
        (F (L.map (removeIdx j)) + F (insert j (L.map (removeIdx j)))) := by
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun V : Finset (Fin (n + 1)) => j ∈ V),
    Finset.sum_add_distrib]
  congr 1
  · symm
    refine Finset.sum_bij (fun L _ => L.map (removeIdx j)) ?_ ?_ ?_ ?_
    · intro L _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, not_exists,
        not_and]
      intro k _ hk
      exact Fin.succAbove_ne j k hk
    · intro L₁ _ L₂ _ h
      exact Finset.map_injective (removeIdx j) h
    · intro V hV
      have hjV : j ∉ V := (Finset.mem_filter.mp hV).2
      refine ⟨Finset.univ.filter (fun k => removeIdx j k ∈ V), Finset.mem_univ _, ?_⟩
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hiV
        have hij : i ≠ j := fun h => hjV (h ▸ hiV)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
        have hrem : removeIdx j k = i := hk
        exact ⟨k, hrem.symm ▸ hiV, hrem⟩
    · intro _ _; rfl
  · symm
    refine Finset.sum_bij (fun L _ => insert j (L.map (removeIdx j))) ?_ ?_ ?_ ?_
    · intro L _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j _⟩
    · intro L₁ _ L₂ _ h
      have hj1 : j ∉ L₁.map (removeIdx j) := by
        simp only [Finset.mem_map, not_exists, not_and]
        exact fun k _ hk => Fin.succAbove_ne j k hk
      have hj2 : j ∉ L₂.map (removeIdx j) := by
        simp only [Finset.mem_map, not_exists, not_and]
        exact fun k _ hk => Fin.succAbove_ne j k hk
      have h1 := congrArg (fun s => Finset.erase s j) h
      have hmap : L₁.map (removeIdx j) = L₂.map (removeIdx j) := by
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using h1
      exact Finset.map_injective (removeIdx j) hmap
    · intro V hV
      have hjV : j ∈ V := (Finset.mem_filter.mp hV).2
      refine ⟨Finset.univ.filter (fun k => removeIdx j k ∈ V), Finset.mem_univ _, ?_⟩
      ext i
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact hjV
        · exact hk
      · intro hiV
        by_cases hij : i = j
        · exact Or.inl hij
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
          have hrem : removeIdx j k = i := hk
          exact Or.inr ⟨k, hrem.symm ▸ hiV, hrem⟩
    · intro _ _; rfl

private lemma sdiff_map_removeIdx {n : ℕ} (j : Fin (n + 1)) (L : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ (L.map (removeIdx j)) =
      insert j ((Finset.univ \ L).map (removeIdx j)) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
  by_cases hij : i = j
  · subst hij
    simp [removeIdx_def, Fin.succAbove_ne]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp [hij, removeIdx_def, (Fin.succAbove_right_injective).eq_iff]

private lemma sdiff_insert_map_removeIdx {n : ℕ} (j : Fin (n + 1)) (L : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ insert j (L.map (removeIdx j)) =
      (Finset.univ \ L).map (removeIdx j) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
    not_or]
  by_cases hij : i = j
  · subst hij
    simp [removeIdx_def, Fin.succAbove_ne]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp [hij, removeIdx_def, (Fin.succAbove_right_injective).eq_iff]

private lemma tendsto_stripClusterFun_restrictSubset_insert {n : ℕ} (c : StripConfig (n + 1))
    (j : Fin (n + 1)) (L : Finset (Fin n)) :
    Tendsto
        (fun t => stripClusterFun ((c.updateX j t).restrictSubset (insert j (L.map (removeIdx j)))))
        atBot (𝓝 (-stripClusterFun ((c.removePoint j).restrictSubset L))) ∧
      Tendsto
        (fun t => stripClusterFun ((c.updateX j t).restrictSubset (insert j (L.map (removeIdx j)))))
        atTop (𝓝 (stripClusterFun ((c.removePoint j).restrictSubset L))) := by
  let M := L.map (removeIdx j)
  let K := insert j M
  have hjM : j ∉ M := by
    simp only [M, Finset.mem_map, not_exists, not_and]
    exact fun k _ hk => Fin.succAbove_ne j k hk
  have hcard : K.card = L.card + 1 := by
    rw [Finset.card_insert_of_notMem hjM, Finset.card_map]
  let e : Fin (L.card + 1) ≃o Fin K.card := Fin.castOrderIso hcard.symm
  have hjK : j ∈ (K : Set (Fin (n + 1))) := Finset.mem_insert_self j M
  rw [← Finset.range_orderEmbOfFin K rfl] at hjK
  rcases hjK with ⟨k₀, hk₀⟩
  let k₀' : Fin (L.card + 1) := e.symm k₀
  have hk₀' : subsetEmbed K (e k₀') = j := by simpa [subsetEmbed_def, k₀'] using hk₀
  let cSub : StripConfig (L.card + 1) :=
    { R := c.R
      m := c.m
      x := c.x ∘ subsetEmbed K ∘ e
      y := c.y ∘ subsetEmbed K ∘ e
      hR := c.hR
      hm := c.hm
      hy_top hpos := by
        let i := subsetEmbed K (e ⟨0, hpos⟩)
        have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
        exact lt_of_le_of_lt (c.hy_strictAnti.antitone (Fin.zero_le i))
          (c.hy_top (Nat.succ_pos n))
      hy_strictAnti := c.hy_strictAnti.comp_strictMono
        ((K.orderEmbOfFin rfl).strictMono.comp e.strictMono)
      hy_bot hpos := by
        let i := subsetEmbed K (e ⟨L.card, Nat.lt_succ_self L.card⟩)
        exact lt_of_lt_of_le (c.hy_bot (Nat.succ_pos n))
          (c.hy_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))) }
  have hupd_eq : ∀ t : ℝ,
      stripClusterFun ((c.updateX j t).restrictSubset K) =
        stripClusterFun (cSub.updateX k₀' t) := by
    intro t
    rw [stripClusterFun_def, stripClusterFun_def]
    have hS : (cSub.updateX k₀' t).corrMatrix =
        ((c.updateX j t).restrictSubset K).corrMatrix.submatrix e e := by
      ext a b
      simp [cSub, StripConfig.corrMatrix_def, bridgeCorrMatrix_def, StripConfig.tau_def]
    have hz : (fun i => √2 * (cSub.updateX k₀' t).chi i) =
        (fun i => √2 * ((c.updateX j t).restrictSubset K).chi i) ∘ e := by
      ext a
      rw [Function.comp_apply, StripConfig.chi_restrictSubset]
      simp only [Function.comp_apply, StripConfig.chi_def, StripConfig.updateX_R,
        StripConfig.updateX_m, StripConfig.updateX_x, StripConfig.updateX_y, cSub]
      by_cases ha : a = k₀'
      · subst ha
        simp [hk₀']
      · have hne : subsetEmbed K (e a) ≠ j := by
          rw [← hk₀']
          exact (subsetEmbed K).injective.ne (e.injective.ne ha)
        simp [Function.update_of_ne ha, Function.update_of_ne hne]
    rw [hS, hz, clusterPoly_castOrderIso hcard.symm]
  have hrem_eq : cSub.removePoint k₀' = (c.removePoint j).restrictSubset L := by
    let f : Fin L.card → Fin n := fun m => by
      have hmK : subsetEmbed K (e (k₀'.succAbove m)) ∈ K :=
        Finset.orderEmbOfFin_mem K rfl _
      have hnej : subsetEmbed K (e (k₀'.succAbove m)) ≠ j := by
        rw [← hk₀']
        exact (subsetEmbed K).injective.ne (e.injective.ne (Fin.succAbove_ne k₀' m))
      exact Classical.choose (Finset.mem_map.mp (Finset.mem_of_mem_insert_of_ne hmK hnej))
    have hf_spec : ∀ m : Fin L.card,
        f m ∈ L ∧ removeIdx j (f m) = subsetEmbed K (e (k₀'.succAbove m)) := fun m => by
      have hmK : subsetEmbed K (e (k₀'.succAbove m)) ∈ K :=
        Finset.orderEmbOfFin_mem K rfl _
      have hnej : subsetEmbed K (e (k₀'.succAbove m)) ≠ j := by
        rw [← hk₀']
        exact (subsetEmbed K).injective.ne (e.injective.ne (Fin.succAbove_ne k₀' m))
      exact Classical.choose_spec (Finset.mem_map.mp (Finset.mem_of_mem_insert_of_ne hmK hnej))
    have hf_mono : StrictMono f := fun a b hab => by
      have hlt : removeIdx j (f a) < removeIdx j (f b) := by
        rw [(hf_spec a).2, (hf_spec b).2]
        exact (K.orderEmbOfFin rfl).strictMono (e.strictMono (Fin.strictMono_succAbove k₀' hab))
      exact (Fin.strictMono_succAbove j).lt_iff_lt.mp hlt
    have hf_eq : f = ⇑(subsetEmbed L) := by
      rw [subsetEmbed_def]
      exact Finset.orderEmbOfFin_unique rfl (fun m => (hf_spec m).1) hf_mono
    ext m
    · rfl
    · rfl
    · simp only [StripConfig.removePoint_x, StripConfig.restrictSubset_x, Function.comp_apply,
        cSub, ← hf_eq]
      exact congrArg c.x (hf_spec m).2.symm
    · simp only [StripConfig.removePoint_y, StripConfig.restrictSubset_y, Function.comp_apply,
        cSub, ← hf_eq]
      exact congrArg c.y (hf_spec m).2.symm
  have hfn : (fun t => stripClusterFun ((c.updateX j t).restrictSubset K)) =
      fun t => stripClusterFun (cSub.updateX k₀' t) := funext hupd_eq
  change Tendsto (fun t => stripClusterFun ((c.updateX j t).restrictSubset K)) _ _ ∧
    Tendsto (fun t => stripClusterFun ((c.updateX j t).restrictSubset K)) _ _
  rw [hfn, ← hrem_eq]
  exact ⟨tendsto_stripClusterFun_atBot cSub k₀', tendsto_stripClusterFun_atTop cSub k₀'⟩

private lemma spinCorrelator_updateX_sum {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1))
    (vevA vevB : Fin (n + 1) → ℝ) (t : ℝ) :
    spinCorrelator (c.updateX j t) vevA vevB =
      ∑ L : Finset (Fin n),
        ((∏ i ∈ Finset.univ \ L,
            vevAvg ((vevA ∘ removeIdx j) i) ((vevB ∘ removeIdx j) i)) *
          (∏ k ∈ L, -vevHalfJump ((vevA ∘ removeIdx j) k) ((vevB ∘ removeIdx j) k)) *
          (vevAvg (vevA j) (vevB j) * stripClusterFun ((c.removePoint j).restrictSubset L) -
            vevHalfJump (vevA j) (vevB j) *
              stripClusterFun
                ((c.updateX j t).restrictSubset (insert j (L.map (removeIdx j)))))) := by
  rw [spinCorrelator_eq_sum_powerset, powerset_succ_split j]
  refine Finset.sum_congr rfl fun L _ => ?_
  let M := L.map (removeIdx j)
  have hjM : j ∉ M := by
    simp only [M, Finset.mem_map, not_exists, not_and]
    exact fun k _ hk => Fin.succAbove_ne j k hk
  have hjM' : j ∉ (Finset.univ \ L).map (removeIdx j) := by
    simp only [Finset.mem_map, not_exists, not_and]
    exact fun k _ hk => Fin.succAbove_ne j k hk
  have hno_j : (c.updateX j t).restrictSubset M = c.restrictSubset M := by
    ext k
    · rfl
    · rfl
    · simp only [StripConfig.restrictSubset_x, StripConfig.updateX_x, Function.comp_apply]
      have hmem : subsetEmbed M k ∈ M := Finset.orderEmbOfFin_mem M rfl k
      exact Function.update_of_ne (fun h : subsetEmbed M k = j => hjM (h ▸ hmem)) _ _
    · rfl
  change (∏ i ∈ Finset.univ \ M, vevAvg (vevA i) (vevB i)) *
        (∏ k ∈ M, -vevHalfJump (vevA k) (vevB k)) *
        stripClusterFun ((c.updateX j t).restrictSubset M) +
      (∏ i ∈ Finset.univ \ insert j M, vevAvg (vevA i) (vevB i)) *
        (∏ k ∈ insert j M, -vevHalfJump (vevA k) (vevB k)) *
        stripClusterFun ((c.updateX j t).restrictSubset (insert j M)) = _
  rw [hno_j, stripClusterFun_restrictSubset_map_removeIdx, sdiff_map_removeIdx,
    sdiff_insert_map_removeIdx, Finset.prod_insert hjM', Finset.prod_insert hjM,
    Finset.prod_map, Finset.prod_map]
  simp only [Function.comp_apply]
  ring

/-- Clustering property of the `(n + 1)`-point spin correlation function as `x_j → -∞`:
it factorizes into `vevA j` times the `n`-point correlation function omitting insertion `j`. -/
theorem tendsto_spinCorrelator_atBot {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1))
    (vevA vevB : Fin (n + 1) → ℝ) :
    Tendsto (fun t => spinCorrelator (c.updateX j t) vevA vevB) atBot
      (𝓝 (vevA j *
        spinCorrelator (c.removePoint j) (vevA ∘ removeIdx j) (vevB ∘ removeIdx j))) := by
  simp_rw [spinCorrelator_updateX_sum, spinCorrelator_eq_sum_powerset, Finset.mul_sum]
  refine tendsto_finsetSum _ fun L _ => ?_
  let W : ℝ := (∏ i ∈ Finset.univ \ L, vevAvg ((vevA ∘ removeIdx j) i) ((vevB ∘ removeIdx j) i)) *
    (∏ k ∈ L, -vevHalfJump ((vevA ∘ removeIdx j) k) ((vevB ∘ removeIdx j) k))
  let G : ℝ := stripClusterFun ((c.removePoint j).restrictSubset L)
  have hlim : Tendsto
      (fun t => W * (vevAvg (vevA j) (vevB j) * G - vevHalfJump (vevA j) (vevB j) *
        stripClusterFun ((c.updateX j t).restrictSubset (insert j (L.map (removeIdx j))))))
      atBot (𝓝 (W * (vevAvg (vevA j) (vevB j) * G - vevHalfJump (vevA j) (vevB j) * (-G)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_stripClusterFun_restrictSubset_insert c j L).1))
  have heq : W * (vevAvg (vevA j) (vevB j) * G - vevHalfJump (vevA j) (vevB j) * (-G)) =
      vevA j * (W * G) := by
    linear_combination W * G * vevAvg_add_vevHalfJump (vevA j) (vevB j)
  rwa [heq] at hlim

/-- Clustering property of the `(n + 1)`-point spin correlation function as `x_j → +∞`:
it factorizes into `vevB j` times the `n`-point correlation function omitting insertion `j`. -/
theorem tendsto_spinCorrelator_atTop {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1))
    (vevA vevB : Fin (n + 1) → ℝ) :
    Tendsto (fun t => spinCorrelator (c.updateX j t) vevA vevB) atTop
      (𝓝 (vevB j *
        spinCorrelator (c.removePoint j) (vevA ∘ removeIdx j) (vevB ∘ removeIdx j))) := by
  simp_rw [spinCorrelator_updateX_sum, spinCorrelator_eq_sum_powerset, Finset.mul_sum]
  refine tendsto_finsetSum _ fun L _ => ?_
  let W : ℝ := (∏ i ∈ Finset.univ \ L, vevAvg ((vevA ∘ removeIdx j) i) ((vevB ∘ removeIdx j) i)) *
    (∏ k ∈ L, -vevHalfJump ((vevA ∘ removeIdx j) k) ((vevB ∘ removeIdx j) k))
  let G : ℝ := stripClusterFun ((c.removePoint j).restrictSubset L)
  have hlim : Tendsto
      (fun t => W * (vevAvg (vevA j) (vevB j) * G - vevHalfJump (vevA j) (vevB j) *
        stripClusterFun ((c.updateX j t).restrictSubset (insert j (L.map (removeIdx j))))))
      atTop (𝓝 (W * (vevAvg (vevA j) (vevB j) * G - vevHalfJump (vevA j) (vevB j) * G))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_stripClusterFun_restrictSubset_insert c j L).2))
  have heq : W * (vevAvg (vevA j) (vevB j) * G - vevHalfJump (vevA j) (vevB j) * G) =
      vevB j * (W * G) := by
    linear_combination W * G * vevAvg_sub_vevHalfJump (vevA j) (vevB j)
  rwa [heq] at hlim

end SpinCorrelators

/-! ### 3. Large-Width Limit `R → ∞` -/

section LargeWidthLimit

/-- In the large-width limit `R → ∞` at fixed vertical coordinates `y`, the Brownian bridge
correlation matrix converges entrywise to `Matrix.allOnesMatrix (Fin n) (Fin n)`. -/
theorem tendsto_bridgeCorrMatrix_atTop {n : ℕ} (y : Fin n → ℝ) :
    Tendsto (fun R => bridgeCorrMatrix fun j => rescaledY R (y j))
      atTop (𝓝 (Matrix.allOnesMatrix (Fin n) (Fin n))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simpa [bridgeCorrMatrix_def, Matrix.allOnesMatrix_apply] using
    tendsto_bridgeCorrCoeff_atTop (y i) (y j)

/-- In the large-width limit `R → ∞` with `0 < m` and fixed `(x, y)`, the normalized scaling
coordinate `chiVar R m x y` converges to `0`. -/
theorem tendsto_chiVar_atTop (m x y : ℝ) (hm : 0 < m) :
    Tendsto (fun R => chiVar R m x y) atTop (𝓝 0) := by
  have hscale : Tendsto (fun R : ℝ => corrScale R m) atTop atTop := by
    simp_rw [corrScale_def]
    exact Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hx : Tendsto (fun R : ℝ => rescaledX R m x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hy : Tendsto (fun R : ℝ => rescaledY R y) atTop (𝓝 0) := by
    simpa only [rescaledY_def, id_eq] using
      (tendsto_const_nhds (x := 2 * y)).div_atTop tendsto_id
  have hk : Tendsto (fun R : ℝ => kappaFactor (rescaledY R y)) atTop (𝓝 1) := by
    simpa [kappaFactor_def] using (tendsto_const_nhds (x := (1 : ℝ)).sub (hy.pow 2)).sqrt
  simpa [chiVar_def, Pi.div_def] using hx.div hk one_ne_zero

/-- Strip configuration at width `R` for fixed `m > 0` and insertion coordinates `(x, y)` once
`R` is large enough that `∀ j, |y j| < R / 2`. -/
def mkStripConfigAtWidth {n : ℕ} (R m : ℝ) (x y : Fin n → ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy : StrictAnti y) (hyR : ∀ j, |y j| < R / 2) :
    StripConfig n where
  R := R
  m := m
  x := x
  y := y
  hR := hR
  hm := hm
  hy_top hn := (abs_lt.mp (hyR ⟨0, hn⟩)).2
  hy_strictAnti := hy
  hy_bot hn := by linarith [(abs_lt.mp (hyR ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)).1]

/-- Definitional unfolding of `mkStripConfigAtWidth`. -/
theorem mkStripConfigAtWidth_def {n : ℕ} (R m : ℝ) (x y : Fin n → ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy : StrictAnti y) (hyR : ∀ j, |y j| < R / 2) :
    mkStripConfigAtWidth R m x y hR hm hy hyR =
      { R := R
        m := m
        x := x
        y := y
        hR := hR
        hm := hm
        hy_top := fun hn => (abs_lt.mp (hyR ⟨0, hn⟩)).2
        hy_strictAnti := hy
        hy_bot := fun hn => by
          linarith [(abs_lt.mp (hyR ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)).1] } := by
  rfl

private lemma eventually_validWidth_atTop {n : ℕ} {m : ℝ} (hm : 0 < m)
    {y : Fin n → ℝ} (hy : StrictAnti y) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ 0 < m ∧ StrictAnti y ∧ ∀ j : Fin n, |y j| < R / 2 := by
  have hj : ∀ j : Fin n, ∀ᶠ R : ℝ in atTop, |y j| < R / 2 := fun j => by
    filter_upwards [eventually_gt_atTop (2 * |y j|)] with R hR
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_all.mpr hj] with R hR hjR
  exact ⟨hR, hm, hy, hjR⟩

/-- Value of `stripClusterFun` at strip width `R` for fixed `(m, x, y)` (guarded to `0` when `R`
does not enclose `y`). -/
def stripClusterFunAtWidth {n : ℕ} (R m : ℝ) (x y : Fin n → ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < m ∧ StrictAnti y ∧ ∀ j, |y j| < R / 2 then
    stripClusterFun (mkStripConfigAtWidth R m x y h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Definitional unfolding of `stripClusterFunAtWidth`. -/
theorem stripClusterFunAtWidth_def {n : ℕ} (R m : ℝ) (x y : Fin n → ℝ) :
    stripClusterFunAtWidth R m x y =
      if h : 0 < R ∧ 0 < m ∧ StrictAnti y ∧ ∀ j, |y j| < R / 2 then
        stripClusterFun (mkStripConfigAtWidth R m x y h.1 h.2.1 h.2.2.1 h.2.2.2)
      else 0 := by
  rfl

/-- Agreement of `stripClusterFunAtWidth` with `stripClusterFun` whenever `R` encloses `y`. -/
@[simp]
theorem stripClusterFunAtWidth_of_valid {n : ℕ} {R m : ℝ} {x y : Fin n → ℝ}
    (hR : 0 < R) (hm : 0 < m) (hy : StrictAnti y) (hyR : ∀ j, |y j| < R / 2) :
    stripClusterFunAtWidth R m x y =
      stripClusterFun (mkStripConfigAtWidth R m x y hR hm hy hyR) := by
  have hv : 0 < R ∧ 0 < m ∧ StrictAnti y ∧ ∀ j, |y j| < R / 2 := ⟨hR, hm, hy, hyR⟩
  simp [stripClusterFunAtWidth_def, hv]

/-- Value of `spinCorrelator` at strip width `R` for fixed `(m, x, y)` and vacuum expectation
values `(vevA, vevB)` (guarded to `0` when `R` does not enclose `y`). -/
def spinCorrelatorAtWidth {n : ℕ} (R m : ℝ) (x y vevA vevB : Fin n → ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < m ∧ StrictAnti y ∧ ∀ j, |y j| < R / 2 then
    spinCorrelator (mkStripConfigAtWidth R m x y h.1 h.2.1 h.2.2.1 h.2.2.2) vevA vevB
  else 0

/-- Definitional unfolding of `spinCorrelatorAtWidth`. -/
theorem spinCorrelatorAtWidth_def {n : ℕ} (R m : ℝ) (x y vevA vevB : Fin n → ℝ) :
    spinCorrelatorAtWidth R m x y vevA vevB =
      if h : 0 < R ∧ 0 < m ∧ StrictAnti y ∧ ∀ j, |y j| < R / 2 then
        spinCorrelator (mkStripConfigAtWidth R m x y h.1 h.2.1 h.2.2.1 h.2.2.2) vevA vevB
      else 0 := by
  rfl

/-- Agreement of `spinCorrelatorAtWidth` with `spinCorrelator` whenever `R` encloses `y`. -/
@[simp]
theorem spinCorrelatorAtWidth_of_valid {n : ℕ} {R m : ℝ} {x y : Fin n → ℝ}
    (vevA vevB : Fin n → ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy : StrictAnti y) (hyR : ∀ j, |y j| < R / 2) :
    spinCorrelatorAtWidth R m x y vevA vevB =
      spinCorrelator (mkStripConfigAtWidth R m x y hR hm hy hyR) vevA vevB := by
  have hv : 0 < R ∧ 0 < m ∧ StrictAnti y ∧ ∀ j, |y j| < R / 2 := ⟨hR, hm, hy, hyR⟩
  simp [spinCorrelatorAtWidth_def, hv]

/-- Large-width selection rule: as `R → ∞` with `0 < m` and `StrictAnti y`,
`stripClusterFunAtWidth R m x y` converges to `(1 + (-1) ^ n) / 2`. -/
theorem tendsto_stripClusterFun_width_atTop {n : ℕ} {m : ℝ} (hm : 0 < m)
    (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : StrictAnti y) :
    Tendsto (fun R => stripClusterFunAtWidth R m x y) atTop
      (𝓝 ((1 + (-1 : ℝ) ^ n) / 2)) := by
  let S : ℝ → Matrix (Fin n) (Fin n) ℝ := fun R => bridgeCorrMatrix fun j => rescaledY R (y j)
  let z : ℝ → Fin n → ℝ := fun R j => √2 * chiVar R m (x j) (y j)
  have hS_psd : ∀ᶠ R in atTop, (S R).PosSemidef := by
    filter_upwards [eventually_validWidth_atTop hm hy] with R h
    exact (mkStripConfigAtWidth R m x y h.1 h.2.1 h.2.2.1 h.2.2.2).corrMatrix_posSemidef
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simpa using (tendsto_chiVar_atTop m (x j) (y j) hm).const_mul √2
  have hpoly := tendsto_clusterPoly_allOnes_zero hS_psd (tendsto_bridgeCorrMatrix_atTop y) hz_lim
  refine hpoly.congr' ?_
  filter_upwards [eventually_validWidth_atTop hm hy] with R h
  rw [stripClusterFunAtWidth_of_valid h.1 h.2.1 h.2.2.1 h.2.2.2]
  rfl

private lemma sum_powerset_vev_parity {n : ℕ} (vevA vevB : Fin n → ℝ) :
    (∑ V : Finset (Fin n),
      (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
        (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
        ((1 + (-1 : ℝ) ^ V.card) / 2)) =
      ((∏ j : Fin n, vevA j) + (∏ j : Fin n, vevB j)) / 2 := by
  have hpa := Finset.prod_add (fun j : Fin n => vevHalfJump (vevA j) (vevB j))
    (fun i : Fin n => vevAvg (vevA i) (vevB i)) Finset.univ
  have hpb := Finset.prod_add (fun j : Fin n => -vevHalfJump (vevA j) (vevB j))
    (fun i : Fin n => vevAvg (vevA i) (vevB i)) Finset.univ
  simp only [Finset.powerset_univ, add_comm (vevHalfJump _ _),
    add_comm (-vevHalfJump _ _), ← sub_eq_add_neg, vevAvg_add_vevHalfJump,
    vevAvg_sub_vevHalfJump] at hpa hpb
  have hterm : ∀ V : Finset (Fin n),
      (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
          (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
          ((1 + (-1 : ℝ) ^ V.card) / 2) =
        ((∏ j ∈ V, vevHalfJump (vevA j) (vevB j)) *
            (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) +
          (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
            (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i))) / 2 := fun V => by
    have hneg : (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) =
        (-1 : ℝ) ^ V.card * ∏ j ∈ V, vevHalfJump (vevA j) (vevB j) :=
      Finset.prod_neg (fun j => vevHalfJump (vevA j) (vevB j))
    have hsq : (-1 : ℝ) ^ V.card * (-1 : ℝ) ^ V.card = 1 := by
      rw [← mul_pow]; norm_num
    rw [hneg]
    linear_combination
      (1 / 2 : ℝ) * (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
        (∏ j ∈ V, vevHalfJump (vevA j) (vevB j)) * hsq
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← hpa, ← hpb]

/-- Large-width phase-averaging limit: as `R → ∞` with `0 < m` and `StrictAnti y`,
`spinCorrelatorAtWidth R m x y vevA vevB` converges to `((∏ j, vevA j) + (∏ j, vevB j)) / 2`. -/
theorem tendsto_spinCorrelator_width_atTop {n : ℕ} {m : ℝ} (hm : 0 < m)
    (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : StrictAnti y) (vevA vevB : Fin n → ℝ) :
    Tendsto (fun R => spinCorrelatorAtWidth R m x y vevA vevB) atTop
      (𝓝 (((∏ j : Fin n, vevA j) + (∏ j : Fin n, vevB j)) / 2)) := by
  rw [← sum_powerset_vev_parity vevA vevB]
  have hsum : Tendsto
      (fun R => ∑ V : Finset (Fin n),
        (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
          (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
          stripClusterFunAtWidth R m (x ∘ subsetEmbed V) (y ∘ subsetEmbed V))
      atTop
      (𝓝 (∑ V : Finset (Fin n),
        (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
          (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j)) *
          ((1 + (-1 : ℝ) ^ V.card) / 2))) :=
    tendsto_finsetSum _ fun V _ => tendsto_const_nhds.mul
      (tendsto_stripClusterFun_width_atTop hm (x ∘ subsetEmbed V)
        (hy.comp_strictMono (V.orderEmbOfFin rfl).strictMono))
  refine hsum.congr' ?_
  filter_upwards [eventually_validWidth_atTop hm hy] with R h
  rw [spinCorrelatorAtWidth_of_valid vevA vevB h.1 h.2.1 h.2.2.1 h.2.2.2,
    spinCorrelator_eq_sum_powerset]
  refine Finset.sum_congr rfl fun V _ => ?_
  have hyV : StrictAnti (y ∘ subsetEmbed V) :=
    hy.comp_strictMono (V.orderEmbOfFin rfl).strictMono
  have hyRV : ∀ k, |(y ∘ subsetEmbed V) k| < R / 2 := fun k => h.2.2.2 (subsetEmbed V k)
  rw [stripClusterFunAtWidth_of_valid h.1 h.2.1 hyV hyRV]
  rfl

/-- Large-width phase-averaging limit for identical spin insertions (`vevA = fun _ => a`,
`vevB = fun _ => b`), converging to `(a ^ n + b ^ n) / 2`. -/
theorem tendsto_spinCorrelator_width_atTop_const {n : ℕ} {m : ℝ} (hm : 0 < m)
    (x : Fin n → ℝ) {y : Fin n → ℝ} (hy : StrictAnti y) (a b : ℝ) :
    Tendsto (fun R => spinCorrelatorAtWidth R m x y (fun _ => a) (fun _ => b)) atTop
      (𝓝 ((a ^ n + b ^ n) / 2)) := by
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    tendsto_spinCorrelator_width_atTop hm x hy (fun _ => a) (fun _ => b)

end LargeWidthLimit

/-! ### 4. Order-`R⁻¹/²` Field-Theoretic and Probabilistic Spin Correlator Definitions -/

section SubleadingDefs

/-- Vacuum-expectation-value prefactor
`I_{k, n} = cFactor k * ∏_{j ≠ k} (-vevHalfJump (vevA j) (vevB j))` entering the `O(R⁻¹/²)`
connected spin correlation function. -/
def subleadingCoeffI {n : ℕ} (vevA vevB cFactor : Fin n → ℝ) (k : Fin n) : ℝ :=
  cFactor k * ∏ j ∈ Finset.univ.erase k, -vevHalfJump (vevA j) (vevB j)

/-- Definitional unfolding of `subleadingCoeffI`. -/
theorem subleadingCoeffI_def {n : ℕ} (vevA vevB cFactor : Fin n → ℝ) (k : Fin n) :
    subleadingCoeffI vevA vevB cFactor k =
      cFactor k * ∏ j ∈ Finset.univ.erase k, -vevHalfJump (vevA j) (vevB j) := by
  rfl

/-- Field-theoretic `O(R⁻¹/²)` connected spin correlation correction
`[G_n^CP]_1 = (1 / √(2 m R)) * ∑_k I_{k, n} ∂_{η_k} 𝒢_n`. -/
def spinConnectedSubleading {n : ℕ} (c : StripConfig n) (vevA vevB cFactor : Fin n → ℝ) : ℝ :=
  1 / √(2 * c.m * c.R) *
    ∑ k : Fin n,
      subleadingCoeffI vevA vevB cFactor k *
        deriv (fun ηk => stripClusterFun (c.updateX k (corrScale c.R c.m * ηk))) (c.eta k)

/-- Definitional unfolding of `spinConnectedSubleading`. -/
theorem spinConnectedSubleading_def {n : ℕ} (c : StripConfig n) (vevA vevB cFactor : Fin n → ℝ) :
    spinConnectedSubleading c vevA vevB cFactor =
      1 / √(2 * c.m * c.R) *
        ∑ k : Fin n,
          subleadingCoeffI vevA vevB cFactor k *
            deriv (fun ηk => stripClusterFun (c.updateX k (corrScale c.R c.m * ηk))) (c.eta k) := by
  rfl

/-- Full field-theoretic `O(R⁻¹/²)` spin correlation correction `[G_n]_1`, summing connected
`O(R⁻¹/²)` contributions over nonempty subsets `V` weighted by `vevAvg` on `Finset.univ \ V`. -/
def spinCorrelatorSubleading {n : ℕ} (c : StripConfig n) (vevA vevB cFactor : Fin n → ℝ) : ℝ :=
  ∑ V ∈ Finset.univ.filter Finset.Nonempty,
    (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
      spinConnectedSubleading (c.restrictSubset V)
        (vevA ∘ subsetEmbed V) (vevB ∘ subsetEmbed V) (cFactor ∘ subsetEmbed V)

/-- Definitional unfolding of `spinCorrelatorSubleading`. -/
theorem spinCorrelatorSubleading_def {n : ℕ} (c : StripConfig n)
    (vevA vevB cFactor : Fin n → ℝ) :
    spinCorrelatorSubleading c vevA vevB cFactor =
      ∑ V ∈ Finset.univ.filter Finset.Nonempty,
        (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
          spinConnectedSubleading (c.restrictSubset V)
            (vevA ∘ subsetEmbed V) (vevB ∘ subsetEmbed V) (cFactor ∘ subsetEmbed V) := by
  rfl

/-- Sharp-interface magnetization profile `σ^{(0)}(x | u) = vevAvg - vevHalfJump * sign(x - u)`
given interfacial crossing abscissa `u`. -/
def probSharpProfile (vevA vevB x u : ℝ) : ℝ :=
  vevAvg vevA vevB - vevHalfJump vevA vevB * Real.sign (x - u)

/-- Definitional unfolding of `probSharpProfile`. -/
theorem probSharpProfile_def (vevA vevB x u : ℝ) :
    probSharpProfile vevA vevB x u =
      vevAvg vevA vevB - vevHalfJump vevA vevB * Real.sign (x - u) := by
  rfl

/-- Subleading `O(R⁻¹/²)` spin correlation correction `[G_n]_1` in the interfacial probabilistic
picture with structure amplitudes `ampA`, obtained by pinning each crossing coordinate `u_k = c.x k`
and integrating `probSharpProfile` over the remaining `n - 1` crossing coordinates. -/
def probSubleadingCorrelator :
    {n : ℕ} → StripConfig n → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | _ + 1, c, vevA, vevB, ampA =>
    ∑ k, ampA k * ∫ u',
      passageProb { c with x := k.insertNth (c.x k) u' } *
        ∏ i, probSharpProfile (vevA (k.succAbove i)) (vevB (k.succAbove i))
          (c.x (k.succAbove i)) (u' i)

/-- At `n = 0`, `probSubleadingCorrelator` vanishes identically. -/
@[simp]
theorem probSubleadingCorrelator_zero (c : StripConfig 0) (vevA vevB ampA : Fin 0 → ℝ) :
    probSubleadingCorrelator c vevA vevB ampA = 0 := by
  rfl

/-- Definitional unfolding of `probSubleadingCorrelator` for `m + 1` insertions. -/
theorem probSubleadingCorrelator_succ {m : ℕ} (c : StripConfig (m + 1))
    (vevA vevB ampA : Fin (m + 1) → ℝ) :
    probSubleadingCorrelator c vevA vevB ampA =
      ∑ k : Fin (m + 1), ampA k * ∫ u' : Fin m → ℝ,
        passageProb { c with x := k.insertNth (c.x k) u' } *
          ∏ i : Fin m, probSharpProfile (vevA (k.succAbove i)) (vevB (k.succAbove i))
            (c.x (k.succAbove i)) (u' i) := by
  rfl

end SubleadingDefs

end Papers.arxiv_2104_05073
