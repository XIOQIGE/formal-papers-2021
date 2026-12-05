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

public import Papers.arxiv_2104_05073.RapidityPrincipalValue
public import Papers.arxiv_2104_05073.SubleadingCorrections

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Sign

/-!
# Probabilistic Interface Reconstruction, `O(R⁻¹/²)` Matching, and Block Diagrams

This module formalizes Sec. 3.3 of Alessio Squarcini, *"Multipoint correlation functions at phase
separation. Exact results from field theory"*, `arXiv:2104.05073v1`, under standard Lean axioms:

* **Circle block diagrams and leading reconstruction**: `circleBlockDiagram`, marginal Gaussian CDF
  identification `circleBlockDiagram_eq_gaussianCDFSubset`, diagrammatic expansions of
  `stripClusterFun` and `pvClusterIntegral`, sign expectations, and
  `integral_passageProb_sharpProfile_eq_spinCorrelator`.
* **Order-`R⁻¹/²` matching & mixed partials**:
  `probSubleadingCorrelator_eq_spinCorrelatorSubleading` (`A_ab^(σ_k) = c_ab^(σ_k) / m`),
  `mixedPartialX_spinConnectedSubleading`, `mixedPartialX_spinCorrelatorSubleading`,
  `mixedPartialX_spinCorrelatorSubleading_eta`, and `mixedPartialX_probSubleadingCorrelator`.
* **Modified diamond-and-circle block diagrams**: `diamondBlockDiagram`,
  `diamondBlockDiagram_eq_deriv_circleBlock`, one- and two-point formulas, and
  `spinConnectedSubleading_eq_sum_diamondBlockDiagram` /
  `spinConnectedSubleading_two_eq_diamondBlockDiagram`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 3.3 (`(29012021_1613)`, `(06012021_2016)`, `(29012021_1628)`, `(29012021_1629)`,
  `(29012021_1630)`, `(07012021_0929)`, `(07012021_0930)`, `(29012021_1303)`,
  `(08042021_0949)`, L1672–1898).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2104_05073

private lemma ae_coords_ne {n : ℕ} (x₀ : Fin n → ℝ) :
    ∀ᵐ u : Fin n → ℝ ∂volume, ∀ j : Fin n, u j ≠ x₀ j := by
  rw [eventually_iff_exists_mem]; refine ⟨{u | ∀ j, u j ≠ x₀ j}, ?_, fun _ h => h⟩
  rw [mem_ae_iff, show {u : Fin n → ℝ | ∀ j, u j ≠ x₀ j}ᶜ = ⋃ j, {u | u j = x₀ j} by
    ext u; simp, measure_iUnion_null_iff]
  intro j; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  rw [show {u : Fin (m + 1) → ℝ | u j = x₀ j} = e ⁻¹' ({x₀ j} ×ˢ Set.univ) by ext u; simp [e],
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).measure_preimage
      (((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

private lemma integral_pi_insertNth_swap {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin (m + 1)) {f : (Fin (m + 1) → ℝ) → E} (hf : Integrable f volume) :
    ∫ u : Fin (m + 1) → ℝ, f u = ∫ u' : Fin m → ℝ, ∫ t : ℝ, f (i.insertNth t u') := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have he : (fun z : ℝ × (Fin m → ℝ) => f (i.insertNth z.1 z.2)) = f ∘ e := by
    ext z; dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hint : Integrable (fun z : ℝ × (Fin m → ℝ) => f (i.insertNth z.1 z.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, he]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp e.measurableEmbedding f, show (fun z => f (e z)) = _ from he.symm,
    Measure.volume_eq_prod, ← integral_prod_swap,
    integral_prod (fun z : (Fin m → ℝ) × ℝ => f (i.insertNth z.swap.1 z.swap.2)) hint.swap]; rfl

private lemma abs_finset_prod_le_one {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ S, |f j| ≤ 1) : |∏ j ∈ S, f j| ≤ 1 := by
  rw [Finset.abs_prod]
  have hle : (∏ j ∈ S, |f j|) ≤ ∏ _j ∈ S, (1 : ℝ) := by gcongr with j hj; exact hf j hj
  simpa using hle

private lemma integrable_gaussian_mul {n : ℕ} {g w : (Fin n → ℝ) → ℝ} {C α M : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hg : AEStronglyMeasurable g volume)
    (hwm : AEStronglyMeasurable w volume)
    (hbg : ∀ u, |g u| ≤ C * ∏ j, Real.exp (-α * (u j) ^ 2)) (hw : ∀ u, |w u| ≤ M) :
    Integrable (fun u => g u * w u) volume :=
  ((Integrable.fintype_prod fun _ : Fin n => integrable_exp_neg_mul_sq hα).const_mul
    (C * M)).mono' (hg.mul hwm) (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hbg u) (hw u) (abs_nonneg _) (by positivity)).trans_eq (by ring))

private lemma integrable_gaussian_affine_prod {n : ℕ} (a b x : Fin n → ℝ) {g : (Fin n → ℝ) → ℝ}
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hg : AEStronglyMeasurable g volume)
    (hbg : ∀ u, |g u| ≤ C * ∏ j, Real.exp (-α * (u j) ^ 2)) :
    Integrable (fun u : Fin n → ℝ =>
      g u * ∏ j : Fin n, (a j * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b j))
      volume :=
  integrable_gaussian_mul (M := ∏ j : Fin n, (|a j| + |b j|)) hC hα hg
    (Finset.measurable_prod _ fun j _ => (measurable_const.mul (measurable_const.indicator
      (measurableSet_Iic.preimage (measurable_pi_apply j)))).add
      measurable_const).aestronglyMeasurable
    hbg (fun u => by
      rw [Finset.abs_prod]; gcongr with j; by_cases hu : u j ≤ x j
      · rw [Set.indicator_of_mem hu, mul_one]; exact abs_add_le _ _
      · rw [Set.indicator_of_notMem hu, mul_zero, zero_add]
        exact le_add_of_nonneg_left (abs_nonneg _))

private lemma integrable_passageProb_mul_of_bound {n : ℕ} (c : StripConfig n)
    {w : (Fin n → ℝ) → ℝ} (hwm : Measurable w) {M : ℝ} (hw : ∀ u : Fin n → ℝ, |w u| ≤ M) :
    Integrable (fun u : Fin n → ℝ => passageProb { c with x := u } * w u) volume :=
  let ⟨_, hC, _, hα, hb⟩ := exists_gaussian_bound_passageProb c
  integrable_gaussian_mul hC hα (continuous_passageProb_x c).aestronglyMeasurable
    hwm.aestronglyMeasurable hb hw

private lemma continuous_insertNth_x {m : ℕ} (k : Fin (m + 1)) (xk : ℝ) :
    Continuous (fun u' : Fin m → ℝ => k.insertNth (α := fun _ => ℝ) xk u') :=
  continuous_pi fun j => by
    by_cases hj : j = k
    · subst hj; simpa using continuous_const
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using continuous_apply i

private lemma continuous_insertNth_t {m : ℕ} (k : Fin (m + 1)) (u' : Fin m → ℝ) :
    Continuous (fun t : ℝ => k.insertNth (α := fun _ => ℝ) t u') :=
  continuous_pi fun j => by
    by_cases hj : j = k
    · subst hj; simpa using continuous_id'
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using continuous_const

private lemma integrable_passageProb_insertNth_mul {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) {w : (Fin m → ℝ) → ℝ} {M : ℝ} (hwm : Measurable w)
    (hw : ∀ u', |w u'| ≤ M) :
    Integrable (fun u' => passageProb { c with x := k.insertNth (c.x k) u' } * w u') volume := by
  obtain ⟨C, hC, α, hα, hb⟩ := exists_gaussian_bound_passageProb c
  refine integrable_gaussian_mul (C := C * Real.exp (-α * (c.x k) ^ 2)) (M := M)
    (mul_nonneg hC (Real.exp_pos _).le) hα
    ((continuous_passageProb_x c).comp (continuous_insertNth_x k (c.x k))).aestronglyMeasurable
    hwm.aestronglyMeasurable (fun u' => ?_) hw
  have hbu := hb (k.insertNth (α := fun _ => ℝ) (c.x k) u')
  rw [Fin.prod_univ_succAbove _ k, k.insertNth_apply_same, ← mul_assoc] at hbu
  simpa only [Fin.insertNth_apply_succAbove] using hbu

private lemma prod_sign_eq_sum_indicator {ι : Type*} (S : Finset ι) (u x : ι → ℝ) :
    (∏ i ∈ S, if u i ≤ x i then (1 : ℝ) else -1) =
      ∑ T ∈ S.powerset, (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (S.card - T.card) *
        ∏ i ∈ T, (Set.Iic (x i)).indicator (fun _ => (1 : ℝ)) (u i) := by
  classical
  simp_rw [show ∀ i, (if u i ≤ x i then (1 : ℝ) else -1) =
    2 * (Set.Iic (x i)).indicator (fun _ => (1 : ℝ)) (u i) + (-1) from
    fun i => by by_cases hu : u i ≤ x i <;> simp [hu]; ring]
  rw [Finset.prod_add (f := fun i => 2 * (Set.Iic (x i)).indicator (fun _ => (1 : ℝ)) (u i))
    (g := fun _ => (-1 : ℝ)) S]
  exact Finset.sum_congr rfl fun T hT => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]; ring

private lemma prod_sign_ae_eq {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (S : Finset (Fin n)) :
    (∫ u : Fin n → ℝ, g u * ∏ j ∈ S, Real.sign (x j - u j)) =
      ∫ u : Fin n → ℝ, g u * ∏ j ∈ S, if u j ≤ x j then (1 : ℝ) else -1 := by
  refine integral_congr_ae ?_; filter_upwards [ae_coords_ne x] with u hu
  congr 1; refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_or_gt_of_ne (hu j) with hlt | hgt
  · simp [hlt.le, Real.sign_of_pos (sub_pos.mpr hlt)]
  · simp [not_le.mpr hgt, Real.sign_of_neg (sub_neg.mpr hgt)]

private lemma prod_probSharpProfile_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b x u : ι → ℝ) :
    (∏ j : ι, probSharpProfile (a j) (b j) (x j) (u j)) =
      ∑ V : Finset ι,
        ((∏ i ∈ Finset.univ \ V, vevAvg (a i) (b i)) * (∏ j ∈ V, -vevHalfJump (a j) (b j))) *
          ∏ j ∈ V, Real.sign (x j - u j) := by
  simp_rw [show ∀ j, probSharpProfile (a j) (b j) (x j) (u j) =
    -vevHalfJump (a j) (b j) * Real.sign (x j - u j) + vevAvg (a j) (b j) from
    fun j => by rw [probSharpProfile_def]; ring]
  rw [Finset.prod_add (f := fun j => -vevHalfJump (a j) (b j) * Real.sign (x j - u j))
    (g := fun j => vevAvg (a j) (b j)) Finset.univ, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun V _ => by rw [Finset.prod_mul_distrib]; ring

private lemma clusterPoly_castOrderIso {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (S : Matrix (Fin m₂) (Fin m₂) ℝ) (z : Fin m₂ → ℝ) :
    clusterPoly m₁ (S.submatrix (Fin.castOrderIso h) (Fin.castOrderIso h))
      (z ∘ Fin.castOrderIso h) = clusterPoly m₂ S z := by subst h; rfl

private lemma integral_finOne_eq (f : ℝ → ℝ) : (∫ u' : Fin 1 → ℝ, f (u' 0)) = ∫ t : ℝ, f t :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f

private lemma prod_succAbove {m : ℕ} (k : Fin (m + 1)) (f : Fin (m + 1) → ℝ) :
    (∏ i : Fin m, f (k.succAbove i)) = ∏ j ∈ Finset.univ.erase k, f j :=
  Finset.prod_bij (fun i _ => k.succAbove i)
    (fun i _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne k i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    (fun j hj => by
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      exact ⟨i, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

private lemma two_pow_prod_neg_halfJump {m : ℕ} (k : Fin (m + 1)) (vevA vevB : Fin (m + 1) → ℝ) :
    (2 : ℝ) ^ m * (∏ j ∈ Finset.univ.erase k, -vevHalfJump (vevA j) (vevB j)) =
      ∏ j ∈ Finset.univ.erase k, -vevJump (vevA j) (vevB j) := by
  rw [show (2 : ℝ) ^ m = ∏ _j ∈ Finset.univ.erase k, (2 : ℝ) by
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)], ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [vevHalfJump_def, vevJump_def]; ring

private lemma notMem_map_removeIdx {m : ℕ} (k : Fin (m + 1)) (L : Finset (Fin m)) :
    k ∉ L.map (removeIdx k) := by
  simp only [Finset.mem_map, not_exists, not_and]; exact fun _ _ => Fin.succAbove_ne k _

private lemma restrictSubset_updateX {n : ℕ} (c : StripConfig n) (V : Finset (Fin n))
    (r : Fin V.card) (s : ℝ) :
    (c.restrictSubset V).updateX r s = (c.updateX (subsetEmbed V r) s).restrictSubset V := by
  ext i <;> [simp; simp; skip; simp]
  simp only [StripConfig.updateX_x, StripConfig.restrictSubset_x, Function.comp_apply]
  by_cases hi : i = r <;> simp [hi, (subsetEmbed V).injective.ne]

/-! ### 1. Circle Block Diagrams and Leading-Order Probabilistic Reconstruction -/

section CircleBlockDiagrams

/-- Circle block diagram `⟦ ∏_{j ∈ T} θ(x_j - u_j) ⟧`, giving the joint probability under
`passageProb` that the fluctuating interface satisfies `u j ≤ c.x j` at every insertion `j ∈ T`. -/
def circleBlockDiagram {n : ℕ} (c : StripConfig n) (T : Finset (Fin n)) : ℝ :=
  ∫ u : Fin n → ℝ,
    passageProb { c with x := u } * ∏ j ∈ T, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ)) (u j)

/-- Definitional unfolding of `circleBlockDiagram`. -/
theorem circleBlockDiagram_def {n : ℕ} (c : StripConfig n) (T : Finset (Fin n)) :
    circleBlockDiagram c T =
      ∫ u : Fin n → ℝ, passageProb { c with x := u } *
        ∏ j ∈ T, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ)) (u j) := by rfl

/-- Normalization of the empty circle block diagram `⟦ 1 ⟧ = 1`. -/
@[simp]
theorem circleBlockDiagram_empty {n : ℕ} (c : StripConfig n) : circleBlockDiagram c ∅ = 1 := by
  simp [circleBlockDiagram_def, integral_passageProb_eq_one]

/-- Full circle block diagram `⟦ ∏_j θ_j ⟧` equals
`gaussianCDF c.corrMatrix (fun j => √2 * c.chi j)`. -/
theorem circleBlockDiagram_univ {n : ℕ} (c : StripConfig n) :
    circleBlockDiagram c Finset.univ = gaussianCDF c.corrMatrix (fun j => √2 * c.chi j) :=
  (gaussianCDF_chi_eq_integral_passageProb c).symm

/-- Every circle block diagram `⟦ ∏_{j ∈ T} θ_j ⟧` equals the marginal multivariate Gaussian CDF
`gaussianCDFSubset c.corrMatrix (fun j => √2 * c.chi j) T`. -/
theorem circleBlockDiagram_eq_gaussianCDFSubset :
    ∀ {n : ℕ} (c : StripConfig n) (T : Finset (Fin n)),
      circleBlockDiagram c T = gaussianCDFSubset c.corrMatrix (fun j => √2 * c.chi j) T
  | _, c, T => by
    by_cases hT : T = Finset.univ
    · subst hT; rw [circleBlockDiagram_univ, gaussianCDFSubset_univ]
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ T := by
        by_contra h; push Not at h; exact hT (Finset.eq_univ_iff_forall.mpr h)
      rcases Nat.exists_eq_succ_of_ne_zero j₀.pos.ne' with ⟨m, rfl⟩
      let L : Finset (Fin m) := Finset.univ.filter fun i => j₀.succAbove i ∈ T
      have hTL : T = L.map (removeIdx j₀) := by
        ext j; simp only [L, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          removeIdx_def]
        refine ⟨fun hj => ?_, fun ⟨_, hi, h⟩ => h ▸ hi⟩
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = j₀ => hj₀ (h ▸ hj))
        exact ⟨i, hj, rfl⟩
      have hint : Integrable (fun u : Fin (m + 1) → ℝ => passageProb { c with x := u } *
          ∏ j ∈ T, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ)) (u j)) volume :=
        integrable_passageProb_mul_of_bound c (Finset.measurable_prod T fun j _ =>
          measurable_const.indicator (measurableSet_Iic.preimage (measurable_pi_apply j)))
          fun u => abs_finset_prod_le_one T _ fun j _ => by by_cases hu : u j ≤ c.x j <;> simp [hu]
      rw [circleBlockDiagram_def, integral_pi_insertNth_swap j₀ hint]
      have hinner : ∀ u' : Fin m → ℝ,
          (∫ t : ℝ, passageProb { c with x := j₀.insertNth (α := fun _ => ℝ) t u' } *
            ∏ j ∈ T, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ))
              ((j₀.insertNth (α := fun _ => ℝ) t u') j)) =
          passageProb { c.removePoint j₀ with x := u' } *
            ∏ i ∈ L, (Set.Iic ((c.removePoint j₀).x i)).indicator (fun _ => (1 : ℝ)) (u' i) :=
        fun u' => by
          let cBase : StripConfig (m + 1) := { c with x := j₀.insertNth 0 u' }
          have hprod : ∀ t : ℝ, (∏ j ∈ T, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ))
              ((j₀.insertNth (α := fun _ => ℝ) t u') j)) =
              ∏ i ∈ L, (Set.Iic ((c.removePoint j₀).x i)).indicator (fun _ => (1 : ℝ)) (u' i) :=
            fun t => by
              rw [hTL, Finset.prod_map]; refine Finset.prod_congr rfl fun i _ => ?_
              change (Set.Iic (c.x (j₀.succAbove i))).indicator (fun _ => (1 : ℝ))
                (j₀.insertNth (α := fun _ => ℝ) t u' (j₀.succAbove i)) = _
              rw [j₀.insertNth_apply_succAbove]; rfl
          have hupd : ∀ t : ℝ, ({ c with x := j₀.insertNth (α := fun _ => ℝ) t u' } :
              StripConfig (m + 1)) = cBase.updateX j₀ t := fun t => by
            ext k <;> [rfl; rfl; skip; rfl]; simp only [StripConfig.updateX_x, cBase]
            by_cases hk : k = j₀
            · subst hk; simp
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk; simp
          simp_rw [hprod, integral_mul_const, hupd, integral_passageProb_updateX,
            show cBase.removePoint j₀ = { c.removePoint j₀ with x := u' } by ext i <;> simp [cBase]]
      rw [integral_congr_ae (ae_of_all _ hinner), ← circleBlockDiagram_def,
        circleBlockDiagram_eq_gaussianCDFSubset (c.removePoint j₀) L]
      let hcard : T.card = L.card := hTL ▸ Finset.card_map (removeIdx j₀)
      let eOrder : Fin T.card ≃o Fin L.card := Fin.castOrderIso hcard
      let e : Fin T.card ≃ Fin L.card := eOrder.toEquiv
      have heq : ⇑(subsetEmbed T) = fun k => removeIdx j₀ (subsetEmbed L (e k)) := by
        rw [subsetEmbed_def]
        exact (Finset.orderEmbOfFin_unique rfl (fun k => by
          have hm := Finset.mem_map_of_mem (removeIdx j₀) (Finset.orderEmbOfFin_mem L rfl (e k))
          rwa [← hTL] at hm)
          ((Fin.strictMono_succAbove j₀).comp
            ((L.orderEmbOfFin rfl).strictMono.comp eOrder.strictMono))).symm
      rw [gaussianCDFSubset_def, gaussianCDFSubset_def]
      have hS : c.corrMatrix.submatrix (subsetEmbed T) (subsetEmbed T) =
          ((c.removePoint j₀).corrMatrix.submatrix (subsetEmbed L) (subsetEmbed L)).submatrix
            e e := by
        ext a b; simp [heq, StripConfig.corrMatrix_def, bridgeCorrMatrix_def,
          StripConfig.tau_def, removeIdx_def]
      have hz : (fun j => √2 * c.chi j) ∘ subsetEmbed T =
          ((fun i => √2 * (c.removePoint j₀).chi i) ∘ subsetEmbed L) ∘ e := by
        ext a; simp [heq, StripConfig.chi_def, removeIdx_def]
      rw [hS, hz]
      exact (gaussianCDF_equiv e _ _).symm

/-- Diagrammatic expansion `(07012021_0930)` of `stripClusterFun` into circle block diagrams
over all subsets `T : Finset (Fin n)`. -/
theorem stripClusterFun_eq_sum_circleBlock {n : ℕ} (c : StripConfig n) :
    stripClusterFun c =
      ∑ T : Finset (Fin n),
        (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (n - T.card) * circleBlockDiagram c T := by
  have hint : ∀ T : Finset (Fin n), Integrable (fun u : Fin n → ℝ =>
      (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (n - T.card) * (passageProb { c with x := u } *
        ∏ j ∈ T, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ)) (u j))) volume := fun T =>
    (integrable_passageProb_mul_of_bound c (Finset.measurable_prod T fun j _ =>
      measurable_const.indicator (measurableSet_Iic.preimage (measurable_pi_apply j)))
      fun u => abs_finset_prod_le_one T _ fun j _ => by
        by_cases hu : u j ≤ c.x j <;> simp [hu]).const_mul _
  have hexpand : ∀ u : Fin n → ℝ,
      passageProb { c with x := u } * (∏ j : Fin n, if u j ≤ c.x j then (1 : ℝ) else -1) =
        ∑ T : Finset (Fin n), (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (n - T.card) *
          (passageProb { c with x := u } *
            ∏ j ∈ T, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ)) (u j)) := fun u => by
    rw [prod_sign_eq_sum_indicator Finset.univ u c.x, Finset.powerset_univ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by simp only [Finset.card_univ, Fintype.card_fin]; ring
  rw [stripClusterFun_eq_integral_passageProb]; simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun T _ => hint T]
  exact Finset.sum_congr rfl fun T _ => by rw [integral_const_mul, circleBlockDiagram_def]

/-- Cardinality-grouped form of `(07012021_0930)`, expressing `𝒢_n` as a sum over `k = 0..n` of
`k`-circle block diagrams. -/
theorem stripClusterFun_eq_sum_range_circleBlock {n : ℕ} (c : StripConfig n) :
    stripClusterFun c =
      ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, circleBlockDiagram c T := by
  rw [stripClusterFun_eq_sum_circleBlock, ← Finset.sum_fiberwise_of_maps_to
    (fun T _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using T.card_le_univ)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show Finset.univ.filter (fun T : Finset (Fin n) => T.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k by ext T; simp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]

/-- Combined `(07012021_0929)` and `(07012021_0930)` identity evaluating the rapidity
principal-value matrix element `Lbag 𝔐_n Rbag` as `2⁻ⁿ` times the circle block diagram sum. -/
theorem tendsto_pvClusterIntegral_eq_sum_circleBlock {n : ℕ} (c : StripConfig n) :
    Tendsto (fun ε => pvClusterIntegral c ε) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ (-(n : ℤ)) * ∑ T : Finset (Fin n),
        (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (n - T.card) * circleBlockDiagram c T : ℝ) : ℂ)) := by
  rw [← stripClusterFun_eq_sum_circleBlock]; exact tendsto_pvClusterIntegral_nhdsGT_zero c

/-- Probabilistic expectation of the subset sign product `∏ j ∈ V, Real.sign (c.x j - u j)` equals
`stripClusterFun (c.restrictSubset V)`. -/
theorem integral_passageProb_prod_sign_subset_eq_stripClusterFun {n : ℕ} (c : StripConfig n)
    (V : Finset (Fin n)) :
    (∫ u : Fin n → ℝ, passageProb { c with x := u } * ∏ j ∈ V, Real.sign (c.x j - u j)) =
      stripClusterFun (c.restrictSubset V) := by
  rw [prod_sign_ae_eq, integral_passageProb_prod_sign_subset]

/-- Probabilistic sign-product reconstruction `⟦ ∏_{j=1}^n s_j ⟧ = 𝒢_n` of the full cluster
function. -/
theorem integral_passageProb_prod_sign_eq_stripClusterFun {n : ℕ} (c : StripConfig n) :
    (∫ u : Fin n → ℝ, passageProb { c with x := u } * ∏ j : Fin n, Real.sign (c.x j - u j)) =
      stripClusterFun c := by
  rw [integral_passageProb_prod_sign_subset_eq_stripClusterFun, stripClusterFun_restrictSubset_univ]

/-- Prefix sign-product reconstruction `⟦ ∏_{j=1}^k s_j ⟧ = 𝒢_k(x_1, ..., x_k)` for `k ≤ k + m`
insertions. -/
theorem integral_passageProb_prod_sign_prefix {k m : ℕ} (c : StripConfig (k + m)) :
    (∫ u : Fin (k + m) → ℝ, passageProb { c with x := u } *
        ∏ j : Fin k, Real.sign (c.x (Fin.castAdd m j) - u (Fin.castAdd m j))) =
      stripClusterFun c.prefixConfig := by
  let V : Finset (Fin (k + m)) := Finset.univ.map ⟨Fin.castAdd m, Fin.castAdd_injective k m⟩
  simp_rw [show ∀ u : Fin (k + m) → ℝ,
    (∏ j : Fin k, Real.sign (c.x (Fin.castAdd m j) - u (Fin.castAdd m j))) =
      ∏ j ∈ V, Real.sign (c.x j - u j) from fun u => by rw [Finset.prod_map]; rfl,
    integral_passageProb_prod_sign_subset_eq_stripClusterFun]
  have hcard : V.card = k := (Finset.card_map _).trans (Finset.card_fin k)
  let e : Fin V.card ≃o Fin k := Fin.castOrderIso hcard
  have heq : ⇑(subsetEmbed V) = fun i => Fin.castAdd m (e i) := by
    rw [subsetEmbed_def]
    exact (Finset.orderEmbOfFin_unique rfl
      (fun i => Finset.mem_map.mpr ⟨e i, Finset.mem_univ _, rfl⟩)
      (fun _ _ h => e.strictMono h)).symm
  rw [stripClusterFun_def, stripClusterFun_def, StripConfig.corrMatrix_restrictSubset,
    StripConfig.chi_restrictSubset]
  have hS : c.corrMatrix.submatrix (subsetEmbed V) (subsetEmbed V) =
      c.prefixConfig.corrMatrix.submatrix e e := by
    ext a b; simp [heq, StripConfig.corrMatrix_def, bridgeCorrMatrix_def, StripConfig.tau_def]
  have hz : (fun i => √2 * (c.chi ∘ subsetEmbed V) i) = (fun j => √2 * c.prefixConfig.chi j) ∘ e :=
    by ext a; simp [heq, StripConfig.chi_def]
  rw [hS, hz]; exact clusterPoly_castOrderIso hcard c.prefixConfig.corrMatrix _

/-- Leading-order probabilistic reconstruction `(06012021_2016)`: integrating the product of sharp
magnetization profiles `probSharpProfile` against `passageProb` reproduces `spinCorrelator`. -/
theorem integral_passageProb_sharpProfile_eq_spinCorrelator {n : ℕ} (c : StripConfig n)
    (vevA vevB : Fin n → ℝ) :
    (∫ u : Fin n → ℝ, passageProb { c with x := u } *
        ∏ j : Fin n, probSharpProfile (vevA j) (vevB j) (c.x j) (u j)) =
      spinCorrelator c vevA vevB := by
  let W : Finset (Fin n) → ℝ := fun V =>
    (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
      (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j))
  have hint : ∀ V : Finset (Fin n), Integrable (fun u : Fin n → ℝ =>
      W V * (passageProb { c with x := u } * ∏ j ∈ V, Real.sign (c.x j - u j))) volume :=
    fun V => (integrable_passageProb_mul_of_bound c (Finset.measurable_prod V fun j _ =>
      TauCeti.measurable_real_sign.comp (measurable_const.sub (measurable_pi_apply j)))
      fun u => abs_finset_prod_le_one V _ fun j _ => by
        rcases Real.sign_apply_eq (c.x j - u j) with h | h | h <;> simp [h]).const_mul _
  simp_rw [prod_probSharpProfile_eq_sum, Finset.mul_sum,
    show ∀ (V : Finset (Fin n)) (u : Fin n → ℝ),
      passageProb { c with x := u } * (((∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
        (∏ j ∈ V, -vevHalfJump (vevA j) (vevB j))) * ∏ j ∈ V, Real.sign (c.x j - u j)) =
      W V * (passageProb { c with x := u } * ∏ j ∈ V, Real.sign (c.x j - u j)) from
      fun _ _ => by dsimp only [W]; ring]
  rw [integral_finsetSum Finset.univ fun V _ => hint V, spinCorrelator_eq_sum_powerset]
  exact Finset.sum_congr rfl fun V _ => by
    rw [integral_const_mul, integral_passageProb_prod_sign_subset_eq_stripClusterFun]

end CircleBlockDiagrams

/-! ### 2. Exact `O(R⁻¹/²)` Probabilistic and Field-Theoretic Matching -/

section SubleadingMatching

private lemma deriv_restrictSubset_updateX_eq {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) (L : Finset (Fin m))
    {V : Finset (Fin (m + 1))} (hV : V = insert k (L.map (removeIdx k)))
    {r : Fin V.card} (hr : subsetEmbed V r = k) :
    deriv (fun s => stripClusterFun ((c.restrictSubset V).updateX r s))
        ((c.restrictSubset V).x r) =
      2 * ∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (c.x k) u' } *
        ∏ i ∈ L, if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1 := by
  let w : (Fin m → ℝ) → ℝ := fun u' => ∏ i ∈ L, if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1
  have hwm : Measurable w := Finset.measurable_prod L fun i _ => Measurable.ite
    (measurableSet_Iic.preimage (measurable_pi_apply i)) measurable_const measurable_const
  have hd := hasDerivAt_orthantWeight_updateX c k 2 (-1) hwm zero_le_one
    (fun u' => abs_finset_prod_le_one L _ fun _ _ => by split_ifs <;> norm_num) (c.x k)
  have hfun : (fun s => stripClusterFun ((c.restrictSubset V).updateX r s)) =
      fun s => ∫ u : Fin (m + 1) → ℝ, passageProb { c with x := u } *
        (2 * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + (-1)) * w (u ∘ k.succAbove) := by
    ext s
    rw [restrictSubset_updateX, hr, ← integral_passageProb_prod_sign_subset (c.updateX k s) V]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hV_split : (∏ j ∈ V, if u j ≤ (c.updateX k s).x j then (1 : ℝ) else -1) =
        (if u k ≤ s then (1 : ℝ) else -1) * w (u ∘ k.succAbove) := by
      rw [hV, Finset.prod_insert (notMem_map_removeIdx k L), Finset.prod_map,
        StripConfig.updateX_x, Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun i _ => by
        change (if u (k.succAbove i) ≤ Function.update c.x k s (k.succAbove i) then (1 : ℝ)
          else -1) = _
        rw [Function.update_of_ne (Fin.succAbove_ne k i)]; rfl
    have hk_eq : (if u k ≤ s then (1 : ℝ) else -1) =
        2 * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + (-1) := by
      by_cases hu : u k ≤ s <;> simp [hu]; ring
    change passageProb { c with x := u } * _ = _; rw [hV_split, hk_eq]; ring
  rw [show (c.restrictSubset V).x r = c.x k by simp [hr], hfun]; exact hd.deriv

private lemma sum_subsetEmbed {n : ℕ} (V : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ r : Fin V.card, f (subsetEmbed V r)) = ∑ k ∈ V, f k :=
  Finset.sum_bij (fun r _ => subsetEmbed V r) (fun r _ => Finset.orderEmbOfFin_mem V rfl r)
    (fun _ _ _ _ h => (subsetEmbed V).injective h)
    (fun k hk => by
      have hk' : k ∈ Set.range ⇑(V.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨r, hr⟩ := hk'; exact ⟨r, Finset.mem_univ _, hr⟩) (fun _ _ => rfl)

/-- Exact `O(R⁻¹/²)` matching `(29012021_1630)` between the probabilistic subleading spin
correlator `probSubleadingCorrelator` with structure amplitudes `cFactor k / c.m` and the
field-theoretic subleading correlator `spinCorrelatorSubleading`. -/
theorem probSubleadingCorrelator_eq_spinCorrelatorSubleading :
    ∀ {n : ℕ} (c : StripConfig n) (vevA vevB cFactor : Fin n → ℝ),
      probSubleadingCorrelator c vevA vevB (fun k => cFactor k / c.m) =
        spinCorrelatorSubleading c vevA vevB cFactor
  | 0, c, vevA, vevB, cFactor => by
    rw [probSubleadingCorrelator_zero, spinCorrelatorSubleading_def]
    simp [Finset.eq_empty_of_forall_notMem]
  | m + 1, c, vevA, vevB, cFactor => by
    let term : Finset (Fin (m + 1)) → Fin (m + 1) → ℝ := fun V k =>
      (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
        (1 / (2 * c.m) * (cFactor k * (∏ j ∈ V.erase k, -vevHalfJump (vevA j) (vevB j)) *
          deriv (fun s => stripClusterFun ((c.updateX k s).restrictSubset V)) (c.x k)))
    have hrhs_V : ∀ V : Finset (Fin (m + 1)),
        (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
          spinConnectedSubleading (c.restrictSubset V)
            (vevA ∘ subsetEmbed V) (vevB ∘ subsetEmbed V) (cFactor ∘ subsetEmbed V) =
          ∑ k : Fin (m + 1), if k ∈ V then term V k else 0 := fun V => by
      rw [spinConnectedSubleading_eq_sum_deriv_x, StripConfig.restrictSubset_m]
      have hterm_eq : ∀ r : Fin V.card,
          (∏ i ∈ Finset.univ \ V, vevAvg (vevA i) (vevB i)) *
            (1 / (2 * c.m) * (subleadingCoeffI (vevA ∘ subsetEmbed V) (vevB ∘ subsetEmbed V)
              (cFactor ∘ subsetEmbed V) r *
              deriv (fun s => stripClusterFun ((c.restrictSubset V).updateX r s))
                ((c.restrictSubset V).x r))) = term V (subsetEmbed V r) := fun r => by
        have hprod : (∏ q ∈ Finset.univ.erase r,
            -vevHalfJump (vevA (subsetEmbed V q)) (vevB (subsetEmbed V q))) =
            ∏ j ∈ V.erase (subsetEmbed V r), -vevHalfJump (vevA j) (vevB j) :=
          Finset.prod_bij (fun q _ => subsetEmbed V q) (fun q hq => Finset.mem_erase.mpr
            ⟨(subsetEmbed V).injective.ne (Finset.ne_of_mem_erase hq),
              Finset.orderEmbOfFin_mem V rfl q⟩) (fun _ _ _ _ h => (subsetEmbed V).injective h)
            (fun j hj => by
              have hj' : j ∈ Set.range ⇑(V.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_erase.mp hj).2
              obtain ⟨q, hq⟩ := hj'
              exact ⟨q, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1
                (hq ▸ congrArg (subsetEmbed V) h), Finset.mem_univ _⟩, hq⟩) (fun _ _ => rfl)
        dsimp only [term]; rw [subleadingCoeffI_def, Function.comp_apply]
        dsimp only [Function.comp_def]
        simp_rw [restrictSubset_updateX, hprod, StripConfig.restrictSubset_x]; rfl
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun r _ => hterm_eq r,
        sum_subsetEmbed V (term V)]; simp [Finset.sum_ite_mem]
    rw [spinCorrelatorSubleading_def]; simp_rw [hrhs_V]
    rw [Finset.sum_comm, probSubleadingCorrelator_succ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt_eq : (∑ V ∈ Finset.univ.filter Finset.Nonempty, if k ∈ V then term V k else 0) =
        ∑ L : Finset (Fin m), term (insert k (L.map (removeIdx k))) k := by
      rw [← Finset.sum_filter, Finset.filter_filter,
        show (Finset.univ.filter fun V : Finset (Fin (m + 1)) => V.Nonempty ∧ k ∈ V) =
          Finset.univ.filter fun V : Finset (Fin (m + 1)) => k ∈ V by
          ext V; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun hk => ⟨⟨k, hk⟩, hk⟩⟩]
      symm; refine Finset.sum_bij (fun L _ => insert k (L.map (removeIdx k))) (fun _ _ => by simp)
        (fun L₁ _ L₂ _ h => by
          have he := congrArg (fun s => Finset.erase s k) h
          rw [Finset.erase_insert (notMem_map_removeIdx k L₁),
            Finset.erase_insert (notMem_map_removeIdx k L₂)] at he
          exact Finset.map_injective (removeIdx k) he)
        (fun V hV => ⟨Finset.univ.filter (fun i : Fin m => removeIdx k i ∈ V), Finset.mem_univ _,
          by ext j; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
               Finset.mem_univ, true_and]
             by_cases hj : j = k
             · subst hj; simp [(Finset.mem_filter.mp hV).2]
             · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [hj, removeIdx_def]⟩)
        (fun _ _ => rfl)
    have hintL : ∀ L : Finset (Fin m), Integrable (fun u' : Fin m → ℝ =>
        ((∏ i ∈ Finset.univ \ L, vevAvg (vevA (k.succAbove i)) (vevB (k.succAbove i))) *
          (∏ i ∈ L, -vevHalfJump (vevA (k.succAbove i)) (vevB (k.succAbove i)))) *
          (passageProb { c with x := k.insertNth (c.x k) u' } *
            ∏ i ∈ L, Real.sign (c.x (k.succAbove i) - u' i))) volume := fun L =>
      (integrable_passageProb_insertNth_mul c k (Finset.measurable_prod L fun i _ =>
        TauCeti.measurable_real_sign.comp (measurable_const.sub (measurable_pi_apply i))) fun u' =>
          abs_finset_prod_le_one L _ fun i _ => by
            rcases Real.sign_apply_eq (c.x (k.succAbove i) - u' i) with h | h | h <;> simp [h]
        ).const_mul _
    rw [hfilt_eq]
    simp_rw [prod_probSharpProfile_eq_sum (fun i => vevA (k.succAbove i))
      (fun i => vevB (k.succAbove i)) (fun i => c.x (k.succAbove i)), Finset.mul_sum,
      show ∀ (L : Finset (Fin m)) (u' : Fin m → ℝ) (W : ℝ),
        passageProb { c with x := k.insertNth (c.x k) u' } *
          (W * ∏ j ∈ L, Real.sign (c.x (k.succAbove j) - u' j)) =
        W * (passageProb { c with x := k.insertNth (c.x k) u' } *
          ∏ j ∈ L, Real.sign (c.x (k.succAbove j) - u' j)) from fun _ _ _ => by ring]
    rw [integral_finsetSum Finset.univ fun L _ => hintL L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    let V : Finset (Fin (m + 1)) := insert k (L.map (removeIdx k))
    have hkV : k ∈ Set.range ⇑(V.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self k _
    obtain ⟨r, hr⟩ := hkV; replace hr : subsetEmbed V r = k := hr
    have hsdiff : (Finset.univ : Finset (Fin (m + 1))) \ V =
        (Finset.univ \ L).map (removeIdx k) := by
      ext j; simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, not_or]
      by_cases hj : j = k
      · subst hj; simp [removeIdx_def, Fin.succAbove_ne]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [hj, removeIdx_def]
    have hI := prod_sign_ae_eq (fun u' => passageProb { c with x := k.insertNth (c.x k) u' })
      (fun i => c.x (k.succAbove i)) L
    have hderiv := deriv_restrictSubset_updateX_eq c k L rfl (hr := hr)
    dsimp only [V] at hr
    simp_rw [restrictSubset_updateX, StripConfig.restrictSubset_x, Function.comp_apply] at hderiv
    rw [hr] at hderiv; dsimp only [term]
    rw [integral_const_mul, hI, hsdiff, Finset.prod_map,
      Finset.erase_insert (notMem_map_removeIdx k L), Finset.prod_map, hderiv]
    simp_rw [show ∀ i : Fin m, removeIdx k i = k.succAbove i from fun _ => rfl]
    field_simp [c.hm.ne']

/-- General structure-amplitude form of `(29012021_1630)` for arbitrary `ampA : Fin n → ℝ`. -/
theorem probSubleadingCorrelator_eq_spinCorrelatorSubleading_amp {n : ℕ} (c : StripConfig n)
    (vevA vevB ampA : Fin n → ℝ) :
    probSubleadingCorrelator c vevA vevB ampA =
      spinCorrelatorSubleading c vevA vevB (fun k => c.m * ampA k) := by
  have heq : (fun k => (c.m * ampA k) / c.m) = ampA := funext fun k =>
    mul_div_cancel_left₀ (ampA k) c.hm.ne'
  rw [← probSubleadingCorrelator_eq_spinCorrelatorSubleading c vevA vevB (fun k => c.m * ampA k),
    heq]

end SubleadingMatching

/-! ### 3. Mixed Horizontal Partial Derivatives at Order `R⁻¹/²` -/

section MixedPartialsSubleading

private def passageProbDeriv {n : ℕ} (c : StripConfig n) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  -(2 / corrScale c.R c.m ^ 2 * ((precisionMatrixB c.tau).mulVec x) k) *
    passageProb { c with x := x }

private lemma continuous_passageProbDeriv {n : ℕ} (c : StripConfig n) (k : Fin n) :
    Continuous (passageProbDeriv c k) := by
  have hsum : Continuous (fun x : Fin n → ℝ => ((precisionMatrixB c.tau).mulVec x) k) := by
    simp only [Matrix.mulVec, dotProduct]
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]; exact (continuous_const.mul (continuous_apply a)).add ih
  exact (Continuous.neg (continuous_const.mul hsum)).mul (continuous_passageProb_x c)

private lemma exists_gaussian_bound_passageProbDeriv {n : ℕ} (c : StripConfig n) (k : Fin n) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ α' : ℝ, 0 < α' ∧
      ∀ u : Fin n → ℝ, |passageProbDeriv c k u| ≤ C' * ∏ j : Fin n, Real.exp (-α' * (u j) ^ 2) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  let M : ℝ := 2 / corrScale c.R c.m ^ 2 * ∑ j : Fin n, |precisionMatrixB c.tau k j|
  let α' : ℝ := α / 2; let K : ℝ := 1 + 2 / α
  refine ⟨M * C * K, by positivity, α', half_pos hα, fun u => ?_⟩
  have hprod_le : ∀ j : Fin n, |u j| * (∏ i : Fin n, Real.exp (-α * (u i) ^ 2)) ≤
      K * ∏ i : Fin n, Real.exp (-α' * (u i) ^ 2) := fun j => by
    have hpoly : |u j| * Real.exp (-α * (u j) ^ 2) ≤ K * Real.exp (-α' * (u j) ^ 2) := by
      have h1 : |u j| ≤ 1 + (u j) ^ 2 := by
        rcases le_total (|u j|) 1 with h | h <;> nlinarith [sq_nonneg (u j), sq_abs (u j)]
      have h2 : (u j) ^ 2 ≤ (2 / α) * Real.exp (α' * (u j) ^ 2) := by
        calc (u j) ^ 2 = (2 / α) * (α' * (u j) ^ 2) := by dsimp [α']; field_simp [hα.ne']
          _ ≤ (2 / α) * Real.exp (α' * (u j) ^ 2) := mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (α' * (u j) ^ 2)]) (by positivity)
      have h3 : (1 : ℝ) ≤ Real.exp (α' * (u j) ^ 2) := by rw [Real.one_le_exp_iff]; positivity
      calc |u j| * Real.exp (-α * (u j) ^ 2)
          ≤ (K * Real.exp (α' * (u j) ^ 2)) * Real.exp (-α * (u j) ^ 2) :=
            mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith) (Real.exp_pos _).le
        _ = K * Real.exp (-α' * (u j) ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [α']; ring
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc, ← mul_assoc]
    refine mul_le_mul hpoly ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    rw [← Real.exp_sum, ← Real.exp_sum, Real.exp_le_exp]
    exact Finset.sum_le_sum fun i _ => by dsimp [α']; nlinarith [sq_nonneg (u i)]
  have habs_mv : |(precisionMatrixB c.tau).mulVec u k| ≤
      ∑ j : Fin n, |precisionMatrixB c.tau k j| * |u j| := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
  rw [passageProbDeriv, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  have hsum : (∑ j : Fin n, |precisionMatrixB c.tau k j| *
      (|u j| * ∏ i : Fin n, Real.exp (-α * (u i) ^ 2))) ≤
      (∑ j : Fin n, |precisionMatrixB c.tau k j|) * (K * ∏ i : Fin n, Real.exp (-α' * (u i) ^ 2)) :=
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hprod_le j) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm
  calc 2 / corrScale c.R c.m ^ 2 * |(precisionMatrixB c.tau).mulVec u k| *
          |passageProb { c with x := u }|
      ≤ C * (2 / corrScale c.R c.m ^ 2 * ∑ j : Fin n, |precisionMatrixB c.tau k j| *
          (|u j| * ∏ i : Fin n, Real.exp (-α * (u i) ^ 2))) := by
        refine (mul_le_mul (mul_le_mul_of_nonneg_left habs_mv (by positivity)) (hbound u)
          (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (M * C * K) * ∏ i : Fin n, Real.exp (-α' * (u i) ^ 2) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hC).trans_eq
          (by dsimp [M]; ring)

private lemma hasDerivAt_passageProb_updateX {n : ℕ} (c : StripConfig n) (k : Fin n)
    (u : Fin n → ℝ) :
    HasDerivAt (fun s => passageProb ({ c with x := u }.updateX k s))
      (passageProbDeriv c k u) (u k) := by
  let lam := corrScale c.R c.m; let B := precisionMatrixB c.tau; let v : Fin n → ℝ := Pi.single k 1
  have hfn : (fun s => passageProb ({ c with x := u }.updateX k s)) =
      fun s => (lam ^ (-(n : ℤ)) * normFactorN c.tau) * Real.exp (-(1 / lam ^ 2) *
        (Function.update u k s ⬝ᵥ B.mulVec (Function.update u k s))) := by
    ext s; rw [passageProb_eq_normFactor_exp]
    have htau : ({ c with x := u }.updateX k s).tau = c.tau := rfl
    have heta : ({ c with x := u }.updateX k s).eta = lam⁻¹ • Function.update u k s := by
      ext j; simp [StripConfig.eta_def, rescaledX_def, lam, div_eq_inv_mul]
    rw [htau, heta, quadFormB_eq_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]; congr 2; ring
  have hquad_eq : ∀ s, Function.update u k s ⬝ᵥ B.mulVec (Function.update u k s) =
      u ⬝ᵥ B.mulVec u + 2 * (s - u k) * (B.mulVec u) k +
        (s - u k) ^ 2 * (v ⬝ᵥ B.mulVec v) := fun s => by
    have hsym : u ⬝ᵥ B.mulVec v = (B.mulVec u) k := by
      simp only [dotProduct, Matrix.mulVec, v, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [B]; rw [mul_comm, (precisionMatrixB_isSymm c.tau).apply i k]
    have hvk : v ⬝ᵥ B.mulVec u = (B.mulVec u) k := by simp [v, single_dotProduct]
    rw [show Function.update u k s = u + (s - u k) • v from
        funext fun j => by by_cases hj : j = k <;> simp [hj, v],
      add_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hsym, hvk]; ring
  have hquad : HasDerivAt (fun s => Function.update u k s ⬝ᵥ B.mulVec (Function.update u k s))
      (2 * (B.mulVec u) k) (u k) := by
    simp_rw [hquad_eq]
    have hs : HasDerivAt (fun s => s - u k) 1 (u k) := (hasDerivAt_id (u k)).sub_const (u k)
    exact (((hs.const_mul 2 |>.mul_const ((B.mulVec u) k)).const_add (u ⬝ᵥ B.mulVec u)).add
      ((hs.pow 2).mul_const (v ⬝ᵥ B.mulVec v))).congr_deriv (by simp)
  have hd := (((hquad.const_mul (-(1 / lam ^ 2))).exp).const_mul
    (lam ^ (-(n : ℤ)) * normFactorN c.tau))
  rw [hfn]; refine hd.congr_deriv ?_
  have hpp := (congrFun hfn (u k)).symm
  rw [StripConfig.updateX_self { c with x := u } k] at hpp
  simp only [Function.update_eq_self] at hpp ⊢
  rw [← mul_assoc, hpp]; dsimp [passageProbDeriv, lam, B]; ring

private lemma integral_insertNth_affine_eq_orthant {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ) :
    (∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (x k) u' } *
      ∏ i : Fin m, (a (k.succAbove i) *
        (Set.Iic (x (k.succAbove i))).indicator (fun _ => (1 : ℝ)) (u' i) +
        b (k.succAbove i))) =
      ∫ u : Fin (m + 1) → ℝ, passageProbDeriv c k u *
        ∏ j : Fin (m + 1), (Function.update a k 1 j *
          (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) +
          Function.update b k 0 j) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  obtain ⟨C', hC', α', hα', hbound'⟩ := exists_gaussian_bound_passageProbDeriv c k
  let g : (Fin (m + 1) → ℝ) → ℝ := fun u => passageProb { c with x := u }
  let g' : (Fin (m + 1) → ℝ) → ℝ := passageProbDeriv c k
  have hslice_dom : ∀ u' t, |g' (k.insertNth t u')| ≤ C' * Real.exp (-α' * t ^ 2) := fun u' t => by
    have hb := hbound' (k.insertNth (α := fun _ => ℝ) t u')
    rw [Fin.prod_univ_succAbove _ k, k.insertNth_apply_same] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le ?_) hC')
    rw [← Real.exp_sum, Real.exp_le_one_iff]
    exact Finset.sum_nonpos fun i _ => by
      simp only [Fin.insertNth_apply_succAbove]; nlinarith [sq_nonneg (u' i)]
  have hftc : ∀ (u' : Fin m → ℝ) (xk : ℝ),
      g (k.insertNth xk u') = ∫ t in Set.Iic xk, g' (k.insertNth t u') := fun u' xk => by
    have hcont : ContinuousWithinAt (fun t => g (k.insertNth t u')) (Set.Iic xk) xk :=
      ((continuous_passageProb_x c).comp (continuous_insertNth_t k u')).continuousWithinAt
    have hder : ∀ t ∈ Set.Iio xk, HasDerivAt (fun s => g (k.insertNth s u'))
        (g' (k.insertNth t u')) t := fun t _ => by
      have hd := hasDerivAt_passageProb_updateX c k (k.insertNth t u')
      rw [k.insertNth_apply_same] at hd
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => congrArg passageProb ?_)
      ext j <;> [simp; simp; skip; simp]
      simp only [StripConfig.updateX_x]
      by_cases hj : j = k
      · subst hj; simp
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [hj]
    have hint : IntegrableOn (fun t => g' (k.insertNth t u')) (Set.Iic xk) volume :=
      ((integrable_exp_neg_mul_sq hα').const_mul C').mono'
        ((continuous_passageProbDeriv c k).comp (continuous_insertNth_t k u')).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hslice_dom u' t) |>.integrableOn
    have hlim : Tendsto (fun t => g (k.insertNth t u')) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun t => C * Real.exp (-α * t ^ 2))
          (fun _ => norm_nonneg _) (fun t => ?_) ?_)
      · have hb := hbound (k.insertNth (α := fun _ => ℝ) t u')
        rw [Fin.prod_univ_succAbove _ k, k.insertNth_apply_same] at hb; rw [Real.norm_eq_abs]
        refine hb.trans (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (Real.exp_pos _).le ?_) hC)
        rw [← Real.exp_sum, Real.exp_le_one_iff]
        exact Finset.sum_nonpos fun i _ => by
          simp only [Fin.insertNth_apply_succAbove]; nlinarith [sq_nonneg (u' i)]
      · have hsq : Tendsto (fun t : ℝ => t ^ 2) atBot atTop :=
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            tendsto_abs_atBot_atTop).congr fun t => sq_abs t
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (hsq.const_mul_atTop hα))).const_mul C
    rw [integral_Iic_of_hasDerivAt_of_tendsto hcont hder hint hlim, sub_zero]
  have hf := integrable_gaussian_affine_prod (Function.update a k 1) (Function.update b k 0) x
    hC' hα' (continuous_passageProbDeriv c k).aestronglyMeasurable hbound'
  rw [integral_pi_insertNth_swap k hf]
  refine integral_congr_ae (ae_of_all _ fun u' => ?_)
  change g (k.insertNth (x k) u') * _ = _
  rw [hftc u' (x k), ← integral_indicator measurableSet_Iic, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hprod : (∏ j : Fin (m + 1), (Function.update a k 1 j * (Set.Iic (x j)).indicator
      (fun _ => (1 : ℝ)) ((k.insertNth (α := fun _ => ℝ) t u') j) + Function.update b k 0 j)) =
      (Set.Iic (x k)).indicator (fun _ => (1 : ℝ)) t *
        ∏ i : Fin m, (a (k.succAbove i) *
          (Set.Iic (x (k.succAbove i))).indicator (fun _ => (1 : ℝ)) (u' i) +
          b (k.succAbove i)) := by
    rw [Fin.prod_univ_succAbove _ k, k.insertNth_apply_same, Function.update_self,
      Function.update_self, one_mul, add_zero]
    congr 1; exact Finset.prod_congr rfl fun i _ => by simp [Fin.succAbove_ne k i]
  dsimp only [g']; rw [hprod]; by_cases ht : t ∈ Set.Iic (x k) <;> simp [ht]

private lemma prod_update_one {m : ℕ} (k : Fin (m + 1)) (f : Fin (m + 1) → ℝ) :
    (∏ j : Fin (m + 1), Function.update f k 1 j) = ∏ j ∈ Finset.univ.erase k, f j := by
  rw [Fin.prod_univ_succAbove _ k, Function.update_self, one_mul, ← prod_succAbove k f]
  exact Finset.prod_congr rfl fun i _ => Function.update_of_ne (Fin.succAbove_ne k i) _ _

/-- Mixed horizontal partial derivative of the connected `O(R⁻¹/²)` spin correlator correction
`[G_n^CP]_1` in terms of `∂_{x_k} P_n`. -/
theorem mixedPartialX_spinConnectedSubleading {n : ℕ} (c : StripConfig n)
    (vevA vevB cFactor : Fin n → ℝ) :
    mixedPartialX (fun x => spinConnectedSubleading { c with x := x } vevA vevB cFactor) c.x =
      ∑ k : Fin n, (cFactor k / c.m) * (∏ j ∈ Finset.univ.erase k, -vevJump (vevA j) (vevB j)) *
        deriv (fun s => passageProb (c.updateX k s)) (c.x k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spinConnectedSubleading_def]
  · rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    let w : Fin (m + 1) → ℝ := fun k => 1 / c.m * subleadingCoeffI vevA vevB cFactor k
    let a : Fin (m + 1) → Fin (m + 1) → ℝ := fun k => Function.update (fun _ => 2) k 1
    let b : Fin (m + 1) → Fin (m + 1) → ℝ := fun k => Function.update (fun _ => -1) k 0
    have hsum : (fun x : Fin (m + 1) → ℝ =>
          spinConnectedSubleading { c with x := x } vevA vevB cFactor) =
        fun x => ∑ k : Fin (m + 1), w k * ∫ u : Fin (m + 1) → ℝ, passageProbDeriv c k u *
          ∏ j : Fin (m + 1), (a k j * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b k j) :=
      funext fun x => by
        rw [spinConnectedSubleading_eq_sum_deriv_x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [deriv_stripClusterFun_updateX, ← integral_insertNth_affine_eq_orthant c k]
        change 1 / (2 * c.m) * (subleadingCoeffI vevA vevB cFactor k * (2 * ∫ u' : Fin m → ℝ,
          passageProb { c with x := k.insertNth (x k) u' } *
            ∏ i : Fin m, if u' i ≤ x (k.succAbove i) then (1 : ℝ) else -1)) = _
        rw [show (∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (x k) u' } *
              ∏ i : Fin m, if u' i ≤ x (k.succAbove i) then (1 : ℝ) else -1) =
            ∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (x k) u' } *
              ∏ i : Fin m, (2 * (Set.Iic (x (k.succAbove i))).indicator
                (fun _ => (1 : ℝ)) (u' i) + (-1)) from
            integral_congr_ae (ae_of_all _ fun u' => congrArg _ (Finset.prod_congr rfl fun i _ => by
              by_cases hu : u' i ≤ x (k.succAbove i) <;> simp [hu]; ring))]; dsimp [w]; ring
    rw [hsum, mixedPartialX_sum_prodOrthantIntegral Finset.univ w a b _
      (fun k _ => continuous_passageProbDeriv c k)
      (fun k _ => exists_gaussian_bound_passageProbDeriv c k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [w]
    rw [prod_update_one, subleadingCoeffI_def, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.add_sub_cancel,
      (hasDerivAt_passageProb_updateX c k c.x).deriv.symm]
    linear_combination (cFactor k / c.m) * deriv (fun s => passageProb (c.updateX k s)) (c.x k) *
      two_pow_prod_neg_halfJump k vevA vevB

/-- Mixed horizontal partial derivative `(29012021_1628)` of the probabilistic subleading spin
correlator `probSubleadingCorrelator`. -/
theorem mixedPartialX_probSubleadingCorrelator {n : ℕ} (c : StripConfig n)
    (vevA vevB ampA : Fin n → ℝ) :
    mixedPartialX (fun x => probSubleadingCorrelator { c with x := x } vevA vevB ampA) c.x =
      ∑ k : Fin n, ampA k * (∏ j ∈ Finset.univ.erase k, -vevJump (vevA j) (vevB j)) *
        deriv (fun s => passageProb (c.updateX k s)) (c.x k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [probSubleadingCorrelator_zero]
  · rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    have hsharp : ∀ (a b x₀ u₀ : ℝ), u₀ ≠ x₀ → probSharpProfile a b x₀ u₀ =
          -vevJump a b * (Set.Iic x₀).indicator (fun _ => (1 : ℝ)) u₀ + a := by
      intro a b x₀ u₀ hne; rw [probSharpProfile_def, vevAvg_def, vevHalfJump_def, vevJump_def]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [Real.sign_of_pos (sub_pos.mpr h), Set.indicator_of_mem h.le]; ring
      · rw [Real.sign_of_neg (sub_neg.mpr h), Set.indicator_of_notMem (not_le.mpr h)]; ring
    let a : Fin (m + 1) → Fin (m + 1) → ℝ :=
      fun k => Function.update (fun j => -vevJump (vevA j) (vevB j)) k 1
    let b : Fin (m + 1) → Fin (m + 1) → ℝ := fun k => Function.update vevA k 0
    have hsum : (fun x : Fin (m + 1) → ℝ =>
          probSubleadingCorrelator { c with x := x } vevA vevB ampA) =
        fun x => ∑ k : Fin (m + 1), ampA k * ∫ u : Fin (m + 1) → ℝ, passageProbDeriv c k u *
          ∏ j : Fin (m + 1), (a k j * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b k j) :=
      funext fun x => by
        rw [probSubleadingCorrelator_succ]
        refine Finset.sum_congr rfl fun k _ => congrArg (ampA k * ·) ?_
        rw [← integral_insertNth_affine_eq_orthant c k]; refine integral_congr_ae ?_
        filter_upwards [ae_coords_ne (fun i : Fin m => x (k.succAbove i))] with u' hu'
        exact congrArg _ (Finset.prod_congr rfl fun i _ =>
          hsharp (vevA (k.succAbove i)) (vevB (k.succAbove i)) (x (k.succAbove i)) (u' i) (hu' i))
    rw [hsum, mixedPartialX_sum_prodOrthantIntegral Finset.univ ampA a b _
      (fun k _ => continuous_passageProbDeriv c k)
      (fun k _ => exists_gaussian_bound_passageProbDeriv c k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [prod_update_one, (hasDerivAt_passageProb_updateX c k c.x).deriv.symm, mul_assoc]

/-- Mixed horizontal partial derivative `(29012021_1629)` of the full `O(R⁻¹/²)` spin correlator
correction `[G_n]_1` in terms of `∂_{x_k} P_n`. -/
theorem mixedPartialX_spinCorrelatorSubleading {n : ℕ} (c : StripConfig n)
    (vevA vevB cFactor : Fin n → ℝ) :
    mixedPartialX (fun x => spinCorrelatorSubleading { c with x := x } vevA vevB cFactor) c.x =
      ∑ k : Fin n, (cFactor k / c.m) * (∏ j ∈ Finset.univ.erase k, -vevJump (vevA j) (vevB j)) *
        deriv (fun s => passageProb (c.updateX k s)) (c.x k) := by
  rw [show (fun x => spinCorrelatorSubleading { c with x := x } vevA vevB cFactor) =
    fun x => probSubleadingCorrelator { c with x := x } vevA vevB (fun k => cFactor k / c.m) from
      funext fun x => (probSubleadingCorrelator_eq_spinCorrelatorSubleading { c with x := x }
        vevA vevB cFactor).symm, mixedPartialX_probSubleadingCorrelator]

/-- Rescaled-coordinate form of `(29012021_1629)`:
`∂_{x_1} ⋯ ∂_{x_n} [G_n]_1 = 2^n / √(2 m R) * ∑_k I_{k, n} ∂_{η_k} P_n`. -/
theorem mixedPartialX_spinCorrelatorSubleading_eta {n : ℕ} (c : StripConfig n)
    (vevA vevB cFactor : Fin n → ℝ) :
    mixedPartialX (fun x => spinCorrelatorSubleading { c with x := x } vevA vevB cFactor) c.x =
      (2 : ℝ) ^ n / √(2 * c.m * c.R) * ∑ k : Fin n, subleadingCoeffI vevA vevB cFactor k *
        deriv (fun ηk => passageProb (c.updateX k (corrScale c.R c.m * ηk))) (c.eta k) := by
  rw [mixedPartialX_spinCorrelatorSubleading]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    have hlam_pos := corrScale_pos c.hR c.hm; have h2m_pos : 0 < 2 * c.m := mul_pos two_pos c.hm
    have hpref : (2 : ℝ) ^ (m + 1) / √(2 * c.m * c.R) * corrScale c.R c.m = (2 : ℝ) ^ m / c.m := by
      rw [corrScale_def, Real.sqrt_div c.hR.le, show 2 * c.m * c.R = (2 * c.m) * c.R by ring,
        Real.sqrt_mul h2m_pos.le, pow_succ]
      field_simp [Real.sqrt_ne_zero'.mpr c.hR, Real.sqrt_ne_zero'.mpr h2m_pos, c.hm.ne']
      rw [Real.sq_sqrt h2m_pos.le]
    have hchain : ∀ k : Fin (m + 1),
        deriv (fun ηk => passageProb (c.updateX k (corrScale c.R c.m * ηk))) (c.eta k) =
          corrScale c.R c.m * deriv (fun s => passageProb (c.updateX k s)) (c.x k) := fun k => by
      have hmul : corrScale c.R c.m * c.eta k = c.x k := by
        rw [StripConfig.eta_def, rescaledX_def, mul_div_cancel₀ _ hlam_pos.ne']
      have hd_f := hmul ▸ hasDerivAt_passageProb_updateX c k c.x
      have hd_c := hd_f.comp (c.eta k) ((hasDerivAt_id (c.eta k)).const_mul (corrScale c.R c.m))
      change deriv ((fun s => passageProb (c.updateX k s)) ∘
        fun ηk => corrScale c.R c.m * ηk) (c.eta k) = _
      rw [hd_c.deriv, ← hmul, hd_f.deriv]; ring
    simp_rw [hchain, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    calc (cFactor k / c.m) * (∏ j ∈ Finset.univ.erase k, -vevJump (vevA j) (vevB j)) *
          deriv (fun s => passageProb (c.updateX k s)) (c.x k)
        = (2 : ℝ) ^ m / c.m *
            (cFactor k * ∏ j ∈ Finset.univ.erase k, -vevHalfJump (vevA j) (vevB j)) *
            deriv (fun s => passageProb (c.updateX k s)) (c.x k) := by
          rw [← two_pow_prod_neg_halfJump k vevA vevB]; ring
      _ = (2 : ℝ) ^ (m + 1) / √(2 * c.m * c.R) * (subleadingCoeffI vevA vevB cFactor k *
            (corrScale c.R c.m * deriv (fun s => passageProb (c.updateX k s)) (c.x k))) := by
          rw [← hpref, subleadingCoeffI_def]; ring

end MixedPartialsSubleading

/-! ### 4. Modified Diamond-and-Circle Block Diagrams -/

section DiamondBlockDiagrams

/-- Modified diamond-and-circle block diagram `⟦ δ_k ∏_{j ∈ T, j ≠ k} θ(x_j - u_j) ⟧`, pinning
the `k`-th interfacial crossing coordinate at `c.x k` (orange diamond) and integrating the
remaining coordinates with Heaviside indicators over `T \ {k}` (circles). -/
def diamondBlockDiagram : {n : ℕ} → StripConfig n → Fin n → Finset (Fin n) → ℝ
  | 0, _, k, _ => Fin.elim0 k
  | _ + 1, c, k, T =>
      ∫ u', passageProb { c with x := k.insertNth (c.x k) u' } *
        ∏ i ∈ Finset.univ.filter (fun i => k.succAbove i ∈ T),
          (Set.Iic (c.x (k.succAbove i))).indicator (fun _ => (1 : ℝ)) (u' i)

/-- Definitional unfolding of `diamondBlockDiagram` for `m + 1` insertions. -/
theorem diamondBlockDiagram_def {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1))
    (T : Finset (Fin (m + 1))) :
    diamondBlockDiagram c k T =
      ∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (c.x k) u' } *
        ∏ i ∈ Finset.univ.filter (fun i : Fin m => k.succAbove i ∈ T),
          (Set.Iic (c.x (k.succAbove i))).indicator (fun _ => (1 : ℝ)) (u' i) := by rfl

/-- Erasing `k` from `T` does not change `diamondBlockDiagram c k T`. -/
@[simp]
theorem diamondBlockDiagram_erase_self {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1))
    (T : Finset (Fin (m + 1))) :
    diamondBlockDiagram c k (T.erase k) = diamondBlockDiagram c k T := by
  rw [diamondBlockDiagram_def, diamondBlockDiagram_def]
  congr 1; ext u'; congr 1; congr 1; ext i; simp

/-- Modified block diagram derivative identity `(29012021_1303)`: differentiating a circle block
diagram containing `k` with respect to `x_k` replaces circle `k` with a diamond `δ_k`. -/
theorem diamondBlockDiagram_eq_deriv_circleBlock {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) {T : Finset (Fin (m + 1))} (hk : k ∈ T) :
    deriv (fun s => circleBlockDiagram (c.updateX k s) T) (c.x k) =
      diamondBlockDiagram c k T := by
  let S : Finset (Fin m) := Finset.univ.filter fun i => k.succAbove i ∈ T
  let w : (Fin m → ℝ) → ℝ := fun u' =>
    ∏ i ∈ S, (Set.Iic (c.x (k.succAbove i))).indicator (fun _ => (1 : ℝ)) (u' i)
  have hwm : Measurable w := Finset.measurable_prod S fun i _ =>
    measurable_const.indicator (measurableSet_Iic.preimage (measurable_pi_apply i))
  have hd := hasDerivAt_orthantWeight_updateX c k 1 0 hwm zero_le_one
    (fun u' => abs_finset_prod_le_one S _ fun i _ => by
      by_cases hu : u' i ≤ c.x (k.succAbove i) <;> simp [hu]) (c.x k)
  have hTS : T.erase k = S.map (removeIdx k) := by
    ext j; simp only [S, Finset.mem_erase, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, removeIdx_def]
    refine ⟨fun ⟨hne, hjT⟩ => ?_, fun ⟨i, hi, h⟩ => ⟨h ▸ Fin.succAbove_ne k i, h ▸ hi⟩⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne; exact ⟨i, hjT, rfl⟩
  have hfun : (fun s => circleBlockDiagram (c.updateX k s) T) =
      fun s => ∫ u : Fin (m + 1) → ℝ, passageProb { c with x := u } *
        (1 * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + 0) * w (u ∘ k.succAbove) := by
    ext s; rw [circleBlockDiagram_def]; refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hsplit : (∏ j ∈ T, (Set.Iic ((c.updateX k s).x j)).indicator (fun _ => (1 : ℝ)) (u j)) =
        (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) * w (u ∘ k.succAbove) := by
      rw [← Finset.mul_prod_erase T _ hk, hTS, Finset.prod_map, StripConfig.updateX_x,
        Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun i _ => by
        change (Set.Iic (Function.update c.x k s (k.succAbove i))).indicator
          (fun _ => (1 : ℝ)) (u (k.succAbove i)) = _
        rw [Function.update_of_ne (Fin.succAbove_ne k i)]; rfl
    dsimp only; simp only [StripConfig.updateX_R, StripConfig.updateX_m, StripConfig.updateX_y]
    rw [hsplit]; ring
  rw [hfun, hd.deriv, one_mul, diamondBlockDiagram_def]

/-- Evaluation of the single-diamond block diagram `⟦ δ_k ⟧ = P_1(x_k, y_k)`. -/
theorem diamondBlockDiagram_empty {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1)) :
    diamondBlockDiagram c k ∅ = passageProb (c.restrictSingleton k) := by
  let V : Finset (Fin (m + 1)) := {k}
  have hr : subsetEmbed V ⟨0, by simp [V]⟩ = k :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem V rfl _)
  have hd := deriv_restrictSubset_updateX_eq c k ∅ (by simp [V]) (r := ⟨0, by simp [V]⟩) hr
  simp only [Finset.prod_empty, mul_one] at hd; rw [diamondBlockDiagram_def]
  simp only [Finset.notMem_empty, Finset.filter_false, Finset.prod_empty, mul_one]
  let e : Fin V.card ≃o Fin 1 := Fin.castOrderIso (Finset.card_singleton k)
  have hstrip : ∀ s : ℝ,
      stripClusterFun ((c.restrictSubset V).updateX ⟨0, by simp [V]⟩ s) =
        stripClusterFun ((c.restrictSingleton k).updateX 0 s) := fun s => by
    rw [stripClusterFun_def, stripClusterFun_def]
    have hS : ((c.restrictSubset V).updateX ⟨0, by simp [V]⟩ s).corrMatrix =
        ((c.restrictSingleton k).updateX 0 s).corrMatrix.submatrix e e := by
      ext a b
      have ha : subsetEmbed V a = k := Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem V rfl a)
      have hb : subsetEmbed V b = k := Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem V rfl b)
      simp only [StripConfig.corrMatrix_def, bridgeCorrMatrix_def, StripConfig.tau_def,
        StripConfig.updateX_R, StripConfig.updateX_y, StripConfig.restrictSubset_R,
        StripConfig.restrictSubset_y, Function.comp_apply, StripConfig.restrictSingleton_R,
        StripConfig.restrictSingleton_y, Matrix.submatrix_apply, Matrix.of_apply, ha, hb]
    have hz : (fun i => √2 * ((c.restrictSubset V).updateX ⟨0, by simp [V]⟩ s).chi i) =
        (fun j => √2 * ((c.restrictSingleton k).updateX 0 s).chi j) ∘ e := by
      ext a
      have ha : a = ⟨0, by simp [V]⟩ := Fin.ext (by have := a.isLt; simp [V] at this; omega)
      subst ha
      simp [StripConfig.chi_def, chiVar_def, rescaledX_def, hr, show e ⟨0, _⟩ = 0 from rfl]
    rw [hS, hz]; exact clusterPoly_castOrderIso (Finset.card_singleton k) _ _
  have hderiv_1 : deriv (fun s => stripClusterFun ((c.restrictSingleton k).updateX 0 s))
      ((c.restrictSingleton k).x 0) = 2 * passageProb (c.restrictSingleton k) := by
    have huniv : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [measureReal_def, volume_pi, Measure.pi_univ]; simp
    have hc_ins : ∀ u' : Fin 0 → ℝ,
        ({ c.restrictSingleton k with
          x := (0 : Fin 1).insertNth ((c.restrictSingleton k).x 0) u' } : StripConfig 1) =
          c.restrictSingleton k := fun _ => by
      ext i <;> [rfl; rfl; (have hi := Fin.eq_zero i; subst hi; simp); rfl]
    rw [deriv_stripClusterFun_updateX]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, hc_ins, integral_unique,
      huniv, one_smul]
  simp_rw [hstrip, show (c.restrictSubset V).x ⟨0, by simp [V]⟩ = (c.restrictSingleton k).x 0 by
    simp [hr], hderiv_1] at hd; linarith

/-- Singleton diamond block diagram `⟦ δ_k ⟧ = P_1(x_k, y_k)`. -/
theorem diamondBlockDiagram_singleton {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1)) :
    diamondBlockDiagram c k {k} = passageProb (c.restrictSingleton k) := by
  rw [← diamondBlockDiagram_erase_self c k {k}, Finset.erase_singleton, diamondBlockDiagram_empty]

private lemma diamondBlockDiagram_two_aux (c : StripConfig 2) {j k : Fin 2} (hjk : j ≠ k) :
    let ρ := bridgeCorrCoeff (c.tau 0) (c.tau 1)
    diamondBlockDiagram c j {0, 1} =
      (1 / 2 : ℝ) * passageProb (c.restrictSingleton j) *
        (1 + TauCeti.Real.erf ((c.chi k - ρ * c.chi j) / √(1 - ρ ^ 2))) := by
  have hk0 : j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 := by fin_cases j <;> fin_cases k <;> simp_all
  have hsucc : j.succAbove 0 = k := by rcases hk0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hins : ∀ u' : Fin 1 → ℝ,
      ({ c with x := j.insertNth (c.x j) u' } : StripConfig 2) = c.updateX k (u' 0) := fun u' => by
    ext i <;> [rfl; rfl; skip; rfl]
    by_cases hik : i = k
    · subst hik; rw [StripConfig.updateX_x, Function.update_self, ← hsucc]
      exact j.insertNth_apply_succAbove (α := fun _ => ℝ) (c.x j) u' 0
    · have hij : i = j := by fin_cases j <;> fin_cases k <;> fin_cases i <;> simp_all
      subst hij; simp [hik]
  rw [diamondBlockDiagram_def, show (Finset.univ.filter fun i : Fin 1 =>
    j.succAbove i ∈ ({0, 1} : Finset (Fin 2))) = {0} by
      rw [Finset.ext_iff]; intro i; fin_cases i; fin_cases k <;> simp [hsucc]]
  simp_rw [Finset.prod_singleton, hins, hsucc]
  rw [integral_finOne_eq (fun t => passageProb (c.updateX k t) *
      (Set.Iic (c.x k)).indicator (fun _ => (1 : ℝ)) t),
    show (fun t : ℝ => passageProb (c.updateX k t) *
      (Set.Iic (c.x k)).indicator (fun _ => (1 : ℝ)) t) =
      (Set.Iic (c.x k)).indicator (fun t => passageProb (c.updateX k t)) from
      funext fun t => by by_cases ht : t ≤ c.x k <;> simp [ht],
    integral_indicator measurableSet_Iic, setIntegral_Iic_passageProb_two c hjk.symm]

/-- Two-point modified diamond-and-circle block diagram `⟦ δ_1 θ_2 ⟧` (Sec. 3.3, line 1887). -/
theorem diamondBlockDiagram_two_fst (c : StripConfig 2) :
    let ρ := bridgeCorrCoeff (c.tau 0) (c.tau 1)
    diamondBlockDiagram c 0 {0, 1} =
      (1 / 2 : ℝ) * passageProb (c.restrictSingleton 0) *
        (1 + TauCeti.Real.erf ((c.chi 1 - ρ * c.chi 0) / √(1 - ρ ^ 2))) :=
  diamondBlockDiagram_two_aux c (by decide : (0 : Fin 2) ≠ 1)

/-- Symmetric two-point modified diamond-and-circle block diagram `⟦ θ_1 δ_2 ⟧`. -/
theorem diamondBlockDiagram_two_snd (c : StripConfig 2) :
    let ρ := bridgeCorrCoeff (c.tau 0) (c.tau 1)
    diamondBlockDiagram c 1 {0, 1} =
      (1 / 2 : ℝ) * passageProb (c.restrictSingleton 1) *
        (1 + TauCeti.Real.erf ((c.chi 0 - ρ * c.chi 1) / √(1 - ρ ^ 2))) :=
  diamondBlockDiagram_two_aux c (by decide : (1 : Fin 2) ≠ 0)

/-- General `(m + 1)`-point modified diamond-and-circle block diagram expansion of
`spinConnectedSubleading`. -/
theorem spinConnectedSubleading_eq_sum_diamondBlockDiagram {m : ℕ} (c : StripConfig (m + 1))
    (vevA vevB cFactor : Fin (m + 1) → ℝ) :
    spinConnectedSubleading c vevA vevB cFactor =
      1 / c.m * ∑ k : Fin (m + 1),
        subleadingCoeffI vevA vevB cFactor k *
          ∑ T ∈ (Finset.univ.erase k).powerset,
            (2 : ℝ) ^ T.card * (-1 : ℝ) ^ (m - T.card) * diamondBlockDiagram c k T := by
  rw [spinConnectedSubleading_eq_sum_deriv_x, show (1 : ℝ) / (2 * c.m) = 1 / c.m * (1 / 2) by ring,
    mul_assoc, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [deriv_stripClusterFun_updateX c k, mul_left_comm (1 / 2 : ℝ), ← mul_assoc (1 / 2 : ℝ) 2,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]; congr 1
  have hint : ∀ L : Finset (Fin m), Integrable (fun u' : Fin m → ℝ =>
      (2 : ℝ) ^ L.card * (-1 : ℝ) ^ (m - L.card) *
        (passageProb { c with x := k.insertNth (c.x k) u' } *
          ∏ i ∈ L, (Set.Iic (c.x (k.succAbove i))).indicator (fun _ => (1 : ℝ)) (u' i))) volume :=
    fun L => (integrable_passageProb_insertNth_mul c k (Finset.measurable_prod L fun i _ =>
      measurable_const.indicator (measurableSet_Iic.preimage (measurable_pi_apply i)))
      fun u' => abs_finset_prod_le_one L _ fun i _ => by
        by_cases hu : u' i ≤ c.x (k.succAbove i) <;> simp [hu]).const_mul _
  have hexp : ∀ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (c.x k) u' } *
        (∏ i : Fin m, if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1) =
      ∑ L : Finset (Fin m), (2 : ℝ) ^ L.card * (-1 : ℝ) ^ (m - L.card) *
        (passageProb { c with x := k.insertNth (c.x k) u' } *
          ∏ i ∈ L, (Set.Iic (c.x (k.succAbove i))).indicator (fun _ => (1 : ℝ)) (u' i)) :=
    fun u' => by
      rw [prod_sign_eq_sum_indicator Finset.univ u' (fun i => c.x (k.succAbove i)),
        Finset.powerset_univ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ => by
        simp only [Finset.card_univ, Fintype.card_fin]; ring
  simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun L _ => hint L]
  refine Finset.sum_bij (fun L _ => L.map (removeIdx k)) (fun L _ => by
    simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_map, Finset.mem_erase,
      forall_exists_index, and_imp]
    rintro j i _ rfl; exact ⟨Fin.succAbove_ne k i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Finset.map_injective (removeIdx k) h)
    (fun T hT => ⟨Finset.univ.filter (fun i : Fin m => removeIdx k i ∈ T), Finset.mem_univ _, by
      ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hjT => ?_⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp
        (Finset.mem_powerset.mp hT hjT)).1
      exact ⟨i, hjT, rfl⟩⟩)
    (fun L _ => by
      rw [integral_const_mul, Finset.card_map, diamondBlockDiagram_def]
      congr 2; ext u'; congr 1; congr 1; ext i; simp [removeIdx_def])

/-- Two-point modified diamond-and-circle block diagram expansion `(08042021_0949)` of
`[G_2^CP]_1` (matching `A_ab^(σ_k) = c_ab^(σ_k) / m`). -/
theorem spinConnectedSubleading_two_eq_diamondBlockDiagram (c : StripConfig 2)
    (vevA vevB cFactor : Fin 2 → ℝ) :
    spinConnectedSubleading c vevA vevB cFactor =
      -vevHalfJump (vevA 1) (vevB 1) * (cFactor 0 / c.m) *
          (2 * diamondBlockDiagram c 0 {0, 1} - diamondBlockDiagram c 0 {0}) -
        vevHalfJump (vevA 0) (vevB 0) * (cFactor 1 / c.m) *
          (2 * diamondBlockDiagram c 1 {0, 1} - diamondBlockDiagram c 1 {1}) := by
  rw [spinConnectedSubleading_two, diamondBlockDiagram_two_fst, diamondBlockDiagram_two_snd,
    diamondBlockDiagram_singleton, diamondBlockDiagram_singleton]; ring

end DiamondBlockDiagrams

end Papers.arxiv_2104_05073
