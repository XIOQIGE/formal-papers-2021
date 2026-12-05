module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suchandan Kayal, N. Balakrishnan, "Weighted
   fractional generalized cumulative past entropy and its properties", arXiv:2106.10312 (v2),
   https://arxiv.org/abs/2106.10312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_10312.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Order-Statistic Spacing Distributions for Empirical WFGCPE (Section 3)

Distributional foundations for the order-statistic spacing sums appearing in Section 3 of *Weighted
Fractional Generalized Cumulative Past Entropy and Its Properties* (`arXiv:2106.10312v2`):
- **Beta spacings for i.i.d. `Unif(0, 1)` samples** (Pyke 1965 / Rényi 1953):
  `hasLaw_uniformSpacing_betaMeasure`, `integral_uniformSpacing`, `variance_uniformSpacing`, and
  the off-diagonal covariance `covariance_uniformSpacing` (`-1 / ((1 + n)² (2 + n))`, repairing
  Eqs. 3.4 and 3.8 in Formalization note 9).
- **Independent exponential spacings for i.i.d. `Exp(θ)` samples** (Pyke 1965 / Rényi 1953):
  `iIndepFun_expSpacing_and_hasLaw`.
- **Linear-combination moment helpers**: `integral_const_mul_sum_mul`,
  `variance_const_mul_sum_mul`, `uniformSpacing_transformed_moments`, and `rpow_two_mul_gamma_eq`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`),
Section 3 Examples 3.1–3.3 (`manuscript.tex:676-739`).
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Uniform Order-Statistic Spacings: Beta Laws, Variances, and Covariances -/

private def spacingMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ if i = j then 1 else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0

private def spacingLinEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun y j := if _ : (j : ℕ) = 0 then y j else y j - y ⟨(j : ℕ) - 1, by omega⟩
  invFun w i := ∑ j : Fin m with j ≤ i, w j
  map_add' x y := funext fun j ↦ by by_cases hj : (j : ℕ) = 0 <;> simp [hj]; ring
  map_smul' c x := funext fun j ↦ by by_cases hj : (j : ℕ) = 0 <;> simp [hj]; ring
  left_inv y := funext fun i ↦ by
    have hpart : ∀ (k : ℕ) (hk : k < m),
        (∑ j : Fin m with j ≤ ⟨k, hk⟩,
          if _ : (j : ℕ) = 0 then y j else y j - y ⟨(j : ℕ) - 1, by omega⟩) = y ⟨k, hk⟩ := by
      intro k; induction k with
      | zero =>
        intro hk
        rw [show (Finset.univ.filter fun j : Fin m ↦ j ≤ ⟨0, hk⟩) = {⟨0, hk⟩} from by
          ext j; simp [Fin.ext_iff, Fin.le_def], Finset.sum_singleton, dite_eq_left rfl]
      | succ p ih =>
        intro hk
        rw [show (Finset.univ.filter fun j : Fin m ↦ j ≤ ⟨p + 1, hk⟩) =
          insert ⟨p + 1, hk⟩ (Finset.univ.filter fun j : Fin m ↦ j ≤ ⟨p, by omega⟩) from by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.le_def]; omega,
          Finset.sum_insert (by simp), ih (by omega), dite_eq_right (Nat.succ_ne_zero p)]
        have hprev : (⟨(p + 1) - 1, by omega⟩ : Fin m) = ⟨p, by omega⟩ := Fin.ext (by simp)
        rw [hprev]; ring
    exact hpart i.1 i.2
  right_inv w := funext fun j ↦ by
    dsimp only
    rcases eq_or_ne (j : ℕ) 0 with hj0 | hjpos
    · rw [dite_eq_left hj0, show (Finset.univ.filter fun i : Fin m ↦ i ≤ j) = {j} from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; change (i : ℕ) ≤ (j : ℕ) ↔ (i : ℕ) = (j : ℕ); omega,
        Finset.sum_singleton]
    · have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ i ≤ ⟨(j : ℕ) - 1, by omega⟩) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change ¬ ((j : ℕ) ≤ (j : ℕ) - 1); omega
      rw [dite_eq_right hjpos, show (Finset.univ.filter fun i : Fin m ↦ i ≤ j) =
        insert j (Finset.univ.filter fun i : Fin m ↦ i ≤ ⟨(j : ℕ) - 1, by omega⟩) from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; change (i : ℕ) ≤ (j : ℕ) ↔ (i : ℕ) = (j : ℕ) ∨ (i : ℕ) ≤ (j : ℕ) - 1
          omega,
        Finset.sum_insert hnotmem]; ring

private lemma spacingLinEquiv_apply {m : ℕ} (y : Fin m → ℝ) (j : Fin m) :
    spacingLinEquiv m y j =
      if _ : (j : ℕ) = 0 then y j else y j - y ⟨(j : ℕ) - 1, by omega⟩ := rfl

private lemma spacingLinEquiv_symm_apply (m : ℕ) (w : Fin m → ℝ) (i : Fin m) :
    (spacingLinEquiv m).symm w i = ∑ j : Fin m with j ≤ i, w j := rfl

private lemma det_spacingLinEquiv (m : ℕ) :
    LinearMap.det ((spacingLinEquiv m : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
      (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = 1 := by
  have heq : ((spacingLinEquiv m : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
      (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = Matrix.toLin' (spacingMatrix m) := by
    refine LinearMap.ext fun y ↦ funext fun j ↦ ?_
    change spacingLinEquiv m y j = (Matrix.toLin' (spacingMatrix m)) y j
    rw [spacingLinEquiv_apply]; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rcases eq_or_ne (j : ℕ) 0 with hj0 | hjpos
    · rw [dite_eq_left hj0, Finset.sum_eq_single j]
      · simp [spacingMatrix]
      · intro k _ hk; simp only [spacingMatrix, hk.symm, ↓reduceIte, mul_eq_zero]
        left; split_ifs with h <;> [omega; rfl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hjpos]
      let jp : Fin m := ⟨(j : ℕ) - 1, by omega⟩
      have hne : j ≠ jp := fun h ↦ by have := congrArg Fin.val h; simp [jp] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase j).erase jp, spacingMatrix m j k * y k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk2 : k ≠ jp := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [spacingMatrix, hk1.symm, ↓reduceIte, mul_eq_zero]; left
        split_ifs with h
        · exact absurd (Fin.ext (by simp [jp]; omega)) hk2
        · rfl
      rw [hrest, add_zero]
      simp [spacingMatrix, hne, show (jp : ℕ) + 1 = (j : ℕ) from by simp [jp]; omega,
        sub_eq_add_neg, jp]
  have htri : (spacingMatrix m).IsLowerTriangular := fun i j hij ↦ by
    have hlt : (i : ℕ) < (j : ℕ) := hij
    dsimp [spacingMatrix]; split_ifs with h1 h2
    · subst h1; omega
    · omega
    · rfl
  rw [heq, LinearMap.det_toLin', Matrix.det_of_isLowerTriangular _ htri]; simp [spacingMatrix]

private lemma strictMono_pos_symm_spacingLinEquiv_iff (m : ℕ) (w : Fin m → ℝ) :
    (StrictMono ((spacingLinEquiv m).symm w) ∧ ∀ i : Fin m, 0 < (spacingLinEquiv m).symm w i) ↔
      (∀ j : Fin m, 0 < w j) := by
  constructor
  · rintro ⟨hmono, hpos⟩ j
    rw [← LinearEquiv.apply_symm_apply (spacingLinEquiv m) w, spacingLinEquiv_apply]
    split_ifs with hj0
    · exact hpos _
    · exact sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (by omega)))
  · intro hw
    refine ⟨fun i₁ i₂ hlt ↦ ?_, fun i ↦ ?_⟩
    · simp only [spacingLinEquiv_symm_apply]
      have hsub : Finset.univ.filter (fun j : Fin m ↦ j ≤ i₁) ⊆
          Finset.univ.filter (fun j : Fin m ↦ j ≤ i₂) := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hlt.le
      rw [← Finset.sum_sdiff hsub]
      linarith [Finset.sum_pos (fun j _ ↦ hw j)
        (⟨i₂, Finset.mem_sdiff.mpr ⟨by simp, by simp [not_le.mpr hlt]⟩⟩ :
          (Finset.univ.filter (fun j : Fin m ↦ j ≤ i₂) \
            Finset.univ.filter (fun j : Fin m ↦ j ≤ i₁)).Nonempty)]
    · simp only [spacingLinEquiv_symm_apply]
      have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i)
      exact Finset.sum_pos (fun j _ ↦ hw j)
        (⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _)⟩⟩ :
          (Finset.univ.filter fun j : Fin m ↦ j ≤ i).Nonempty)

private lemma symm_spacingLinEquiv_mem_Ioo_one_iff (m : ℕ) (w : Fin m → ℝ)
    (hw : ∀ j : Fin m, 0 < w j) :
    (∀ i : Fin m, (spacingLinEquiv m).symm w i < 1) ↔ ∑ j : Fin m, w j < 1 := by
  rcases m with _ | k
  · simp
  · constructor
    · intro h
      have hlast := h ⟨k, Nat.lt_succ_self k⟩; rw [spacingLinEquiv_symm_apply] at hlast
      rwa [show (Finset.univ.filter fun j : Fin (k + 1) ↦ j ≤ ⟨k, Nat.lt_succ_self k⟩) =
        Finset.univ from by ext j; simp [Fin.le_def, Nat.lt_succ_iff.mp j.isLt]] at hlast
    · intro hsum i; rw [spacingLinEquiv_symm_apply]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ ↦ (hw j).le).trans_lt hsum

private lemma map_withDensity_spacingLinEquiv (m : ℕ) (f : (Fin m → ℝ) → ℝ≥0∞) :
    ((volume : Measure (Fin m → ℝ)).withDensity f).map (spacingLinEquiv m) =
      (volume : Measure (Fin m → ℝ)).withDensity (fun w ↦ f ((spacingLinEquiv m).symm w)) := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    (spacingLinEquiv m).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hvol : (volume : Measure (Fin m → ℝ)).map e = volume := by
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [show (e : (Fin 0 → ℝ) → (Fin 0 → ℝ)) = id from funext fun x ↦ Subsingleton.elim _ _,
        Measure.map_id]
    · let _ : NeZero m := ⟨hm0⟩
      have hdet := det_spacingLinEquiv m
      change (volume : Measure (Fin m → ℝ)).map
        ((spacingLinEquiv m : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) =
        volume
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero),
        hdet]; simp
  change ((volume : Measure (Fin m → ℝ)).withDensity f).map e =
    (volume : Measure (Fin m → ℝ)).withDensity (fun w ↦ f (e.symm w))
  rw [e.map_withDensity volume f, hvol]

private def simplexOpen (n : ℕ) : Set (Fin n → ℝ) :=
  {d | (∀ j, 0 < d j) ∧ ∑ j, d j < 1}

private lemma map_spacing_orderStats_uniformMeasure (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x)) =
      volume.withDensity ((simplexOpen n).indicator fun _ ↦ (n.factorial : ℝ≥0∞)) := by
  have hlin_meas : Measurable (spacingLinEquiv n) :=
    (spacingLinEquiv n).toContinuousLinearEquiv.continuous.measurable
  change (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
      ((spacingLinEquiv n) ∘ fun x i ↦ TauCeti.orderStatistic i x) = _
  rw [← Measure.map_map hlin_meas (by fun_prop),
    TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n, map_withDensity_spacingLinEquiv]
  congr 1; ext w
  by_cases hw : w ∈ simplexOpen n
  · obtain ⟨hmono, hpos⟩ := (strictMono_pos_symm_spacingLinEquiv_iff n w).mpr hw.1
    have hmem : (spacingLinEquiv n).symm w ∈
        {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1} :=
      ⟨hmono, fun i ↦ ⟨hpos i, (symm_spacingLinEquiv_mem_Ioo_one_iff n w hw.1).mpr hw.2 i⟩⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw]
  · have hnot : (spacingLinEquiv n).symm w ∉
        {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1} := by
      rintro ⟨hmono, hIoo⟩
      have hpos := (strictMono_pos_symm_spacingLinEquiv_iff n w).mp ⟨hmono, fun i ↦ (hIoo i).1⟩
      exact hw ⟨hpos, (symm_spacingLinEquiv_mem_Ioo_one_iff n w hpos).mp fun i ↦ (hIoo i).2⟩
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hw]

private lemma map_spacing_orderStats_uniformMeasure_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x))).map (fun d ↦ d ∘ σ) =
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x)) := by
  rw [map_spacing_orderStats_uniformMeasure]
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
  have he_symm : ∀ d : Fin n → ℝ, e.symm d = d ∘ σ.symm := fun d ↦ by
    ext j; exact Equiv.piCongrLeft_symm_apply (fun _ : Fin n ↦ ℝ) σ.symm d j
  have hmp : MeasurePreserving e volume volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure ℝ)) σ.symm
  have hcomp : (fun d : Fin n → ℝ ↦ d ∘ σ) = e := funext fun d ↦ by
    ext j; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [hcomp, e.map_withDensity volume _, hmp.map_eq]
  congr 1; ext d; simp only [he_symm]
  by_cases hd : d ∈ simplexOpen n
  · have hd' : d ∘ σ.symm ∈ simplexOpen n :=
      ⟨fun j ↦ hd.1 _, by simpa [Equiv.sum_comp] using hd.2⟩
    rw [Set.indicator_of_mem hd', Set.indicator_of_mem hd]
  · rw [Set.indicator_of_notMem fun hmem ↦ hd
      ⟨fun j ↦ by simpa using hmem.1 (σ j), by simpa [Equiv.sum_comp] using hmem.2⟩,
      Set.indicator_of_notMem hd]

/-- Every interior spacing `U_{(l)} - U_{(l-1)}` (`1 ≤ l < n`) of i.i.d. `Unif(0, 1)` order
statistics has law `Beta(1, n)` (Pyke 1965 / Rényi 1953, `manuscript.tex:677`). -/
theorem hasLaw_uniformSpacing_betaMeasure {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    HasLaw
      (fun x : Fin n → ℝ ↦
        TauCeti.orderStatistic ⟨l, hln⟩ x - TauCeti.orderStatistic ⟨l - 1, by omega⟩ x)
      (ProbabilityTheory.betaMeasure 1 n)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  have hn : 0 < n := by omega
  refine ⟨((TauCeti.measurable_orderStatistic ⟨l, hln⟩).sub
    (TauCeti.measurable_orderStatistic ⟨l - 1, by omega⟩)).aemeasurable, ?_⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ ⟨l, hln⟩
  let S : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x ↦ spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x)
  have hS : Measurable S :=
    (spacingLinEquiv n).toContinuousLinearEquiv.continuous.measurable.comp (by fun_prop)
  have hproj_l : (fun x : Fin n → ℝ ↦
      TauCeti.orderStatistic ⟨l, hln⟩ x - TauCeti.orderStatistic ⟨l - 1, by omega⟩ x) =
      (fun d : Fin n → ℝ ↦ d ⟨0, hn⟩) ∘ ((fun d : Fin n → ℝ ↦ d ∘ σ) ∘ S) := by
    ext x; simp [S, σ, spacingLinEquiv_apply, show l ≠ 0 by omega]
  have hproj_0 : (fun d : Fin n → ℝ ↦ d ⟨0, hn⟩) ∘ S = TauCeti.orderStatistic ⟨0, hn⟩ := by
    ext x; simp [S, spacingLinEquiv_apply]
  have hperm_meas : Measurable (fun d : Fin n → ℝ ↦ d ∘ σ) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)
  rw [hproj_l, ← Measure.map_map (measurable_pi_apply _) (hperm_meas.comp hS),
    ← Measure.map_map hperm_meas hS, map_spacing_orderStats_uniformMeasure_perm n σ,
    Measure.map_map (measurable_pi_apply _) hS, hproj_0,
    TauCeti.Probability.map_orderStatistic_pi_uniformMeasure ⟨0, hn⟩]
  simp

/-- Mean of an interior uniform spacing `U_{(l)} - U_{(l-1)}`: `1 / (1 + n)`. -/
theorem integral_uniformSpacing {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    ∫ x : Fin n → ℝ,
      (TauCeti.orderStatistic ⟨l, hln⟩ x - TauCeti.orderStatistic ⟨l - 1, by omega⟩ x)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) =
    1 / (1 + (n : ℝ)) := by
  rw [(hasLaw_uniformSpacing_betaMeasure hl1 hln).integral_eq,
    TauCeti.Probability.integral_id_betaMeasure zero_lt_one (by exact_mod_cast (by omega : 0 < n))]

/-- Variance of an interior uniform spacing `U_{(l)} - U_{(l-1)}`:
`n / ((1 + n)^2 * (2 + n))`. -/
theorem variance_uniformSpacing {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    Var[fun x : Fin n → ℝ ↦
        TauCeti.orderStatistic ⟨l, hln⟩ x - TauCeti.orderStatistic ⟨l - 1, by omega⟩ x;
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1] =
    (n : ℝ) / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ))) := by
  rw [(hasLaw_uniformSpacing_betaMeasure hl1 hln).variance_eq,
    TauCeti.Probability.variance_id_betaMeasure zero_lt_one (by exact_mod_cast (by omega : 0 < n))]
  ring

private def extSpacing {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  if _ : (j : ℕ) = 0 then TauCeti.orderStatistic ⟨0, NeZero.pos n⟩ x
  else if hjn : (j : ℕ) < n then
    TauCeti.orderStatistic ⟨(j : ℕ), hjn⟩ x -
      TauCeti.orderStatistic ⟨(j : ℕ) - 1, by omega⟩ x
  else 1 - TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ x

private lemma measurable_extSpacing {n : ℕ} [NeZero n] :
    Measurable (fun x : Fin n → ℝ ↦ extSpacing x) := by
  refine Measurable.of_eval fun j ↦ ?_; dsimp [extSpacing]; split_ifs
  · exact TauCeti.measurable_orderStatistic _
  · exact (TauCeti.measurable_orderStatistic _).sub (TauCeti.measurable_orderStatistic _)
  · exact measurable_const.sub (TauCeti.measurable_orderStatistic _)

private lemma sum_extSpacing_eq_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ∑ j : Fin (n + 1), extSpacing x j = 1 := by
  have hn : 0 < n := NeZero.pos n
  have hpart : ∀ (k : ℕ), k ≤ n →
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ k), extSpacing x j) =
        if hkn : k < n then TauCeti.orderStatistic ⟨k, hkn⟩ x else 1 := by
    intro k; induction k with
    | zero =>
      intro _
      have hset : Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ 0) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]; omega
      rw [hset, Finset.sum_singleton, dite_eq_left hn]; simp [extSpacing]
    | succ m ih =>
      intro hm1
      have hset : Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ m + 1) =
          insert ⟨m + 1, by omega⟩
            (Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp), ih (by omega), dite_eq_left (by omega)]
      by_cases hm1_lt : m + 1 < n
      · rw [dite_eq_left hm1_lt]; simp [extSpacing, hm1_lt]
      · rw [dite_eq_right hm1_lt]; have hm_eq : m = n - 1 := by omega
        dsimp [extSpacing]; rw [dite_eq_right hm1_lt]; subst hm_eq; ring
  rw [← show Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ n) = Finset.univ from by
    ext j; simp [Nat.lt_succ_iff.mp j.isLt], hpart n le_rfl, dite_eq_right (lt_irrefl n)]

private def appendLast {n : ℕ} (d : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  if hjn : (j : ℕ) < n then d ⟨j, hjn⟩ else 1 - ∑ i : Fin n, d i

private def reflectCoord {n : ℕ} (k₀ : Fin n) (d : Fin n → ℝ) : Fin n → ℝ :=
  Function.update d k₀ (1 - ∑ i : Fin n, d i)

private lemma sum_reflectCoord {n : ℕ} (k₀ : Fin n) (d : Fin n → ℝ) :
    ∑ i : Fin n, reflectCoord k₀ d i = 1 - d k₀ := by
  dsimp [reflectCoord]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
    Finset.sum_erase_eq_sub (Finset.mem_univ k₀)]; ring

private lemma reflectCoord_involutive {n : ℕ} (k₀ : Fin n) (d : Fin n → ℝ) :
    reflectCoord k₀ (reflectCoord k₀ d) = d := by
  ext i; by_cases hi : i = k₀
  · subst hi; simp only [reflectCoord, Function.update_self]
    rw [← reflectCoord, sum_reflectCoord]; ring
  · simp [reflectCoord, hi]

private lemma measurePreserving_reflectCoord {n : ℕ} (k₀ : Fin n) :
    MeasurePreserving (reflectCoord k₀) volume volume := by
  let A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun d i ↦ if i = k₀ then -∑ j : Fin n, d j else d i
      map_add' := fun x y ↦ by
        ext i; by_cases hi : i = k₀
        · simp [hi, Finset.sum_add_distrib, add_comm]
        · simp [hi]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i = k₀ <;> simp [hi, ← Finset.mul_sum] }
  let c : Fin n → ℝ := fun i ↦ if i = k₀ then 1 else 0
  have hcomp : reflectCoord k₀ = (fun w ↦ c + w) ∘ A := by
    ext d i; simp only [Function.comp_apply, Pi.add_apply, reflectCoord, A, c, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases hi : i = k₀
    · subst hi; simp [sub_eq_add_neg]
    · simp [hi]
  have hAA : A.comp A = LinearMap.id := by
    refine LinearMap.ext fun d ↦ funext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, A, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : (∑ j : Fin n, if j = k₀ then -∑ m : Fin n, d m else d j) = -d k₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ite_eq_left rfl,
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj),
        Finset.sum_erase_eq_sub (Finset.mem_univ k₀)]; ring
    by_cases hi : i = k₀
    · subst hi; simp [hsum]
    · simp [hi]
  have hdet_sq : A.det ^ 2 = 1 := by
    have := congrArg LinearMap.det hAA
    rw [LinearMap.det_comp, LinearMap.det_id, ← sq] at this; exact this
  have hdet_abs : |A.det| = 1 := abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp hdet_sq)
  have hmpA : MeasurePreserving A volume volume := ⟨A.continuous_of_finiteDimensional.measurable, by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (fun h ↦ by simp [h] at hdet_abs),
      abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]⟩
  rw [hcomp]; exact (measurePreserving_add_left volume c).comp hmpA

private lemma map_extSpacing_uniformMeasure_perm_last {n : ℕ} [NeZero n] (k₀ : Fin n) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ extSpacing x)).map (fun w ↦ w ∘ Equiv.swap k₀.castSucc (Fin.last n)) =
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x ↦ extSpacing x) := by
  have hn : 0 < n := NeZero.pos n
  have hmeas_app : Measurable (appendLast (n := n)) := by
    refine Measurable.of_eval fun j ↦ ?_; dsimp [appendLast]; split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have heq_ext : (fun x : Fin n → ℝ ↦ extSpacing x) =
      appendLast ∘ (fun x ↦ spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x)) := by
    ext x j; simp only [Function.comp_apply, extSpacing, appendLast, spacingLinEquiv_apply]
    by_cases hj0 : (j : ℕ) = 0
    · rw [dite_eq_left hj0, dite_eq_left (by omega : (j : ℕ) < n),
        dite_eq_left (by simpa using hj0)]
      congr 1; exact Fin.ext hj0.symm
    · rw [dite_eq_right hj0]
      by_cases hjn : (j : ℕ) < n
      · rw [dite_eq_left hjn, dite_eq_left hjn, dite_eq_right (by simpa using hj0)]
      · rw [dite_eq_right hjn, dite_eq_right hjn]
        have hlast := spacingLinEquiv_symm_apply n
          (spacingLinEquiv n fun i ↦ TauCeti.orderStatistic i x) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        rw [LinearEquiv.symm_apply_apply] at hlast
        rw [show (Finset.univ : Finset (Fin n)) =
          Finset.univ.filter (fun i : Fin n ↦ i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) from by
            ext i; simp [Fin.le_def, (Nat.le_sub_one_iff_lt hn).mpr i.isLt]]
        simp_rw [spacingLinEquiv_apply] at hlast; rw [← hlast]
  have hfun : ((fun w : Fin (n + 1) → ℝ ↦ w ∘ Equiv.swap k₀.castSucc (Fin.last n)) ∘
      appendLast) = appendLast ∘ reflectCoord k₀ := by
    ext d j; simp only [Function.comp_apply, appendLast]
    by_cases hjn : (j : ℕ) < n
    · have hj_ne_last : j ≠ Fin.last n := fun h ↦ by simp [h] at hjn
      by_cases hjk : (⟨j, hjn⟩ : Fin n) = k₀
      · have hj_eq : j = k₀.castSucc := Fin.ext (by simpa using congrArg Fin.val hjk)
        rw [hj_eq, Equiv.swap_apply_left, Fin.val_last, dite_eq_right (lt_irrefl n),
          Fin.val_castSucc, dite_eq_left k₀.isLt]; simp [reflectCoord, Fin.eta]
      · have hj_ne_k : j ≠ k₀.castSucc := fun h ↦ hjk (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Equiv.swap_apply_of_ne_of_ne hj_ne_k hj_ne_last, dite_eq_left hjn, dite_eq_left hjn]
        simp [reflectCoord, hjk]
    · have hj_eq_last : j = Fin.last n :=
        Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hj_eq_last, Equiv.swap_apply_right, Fin.val_castSucc, dite_eq_left k₀.isLt,
        Fin.val_last, dite_eq_right (lt_irrefl n), sum_reflectCoord]; ring
  have hsp_meas : Measurable (fun x : Fin n → ℝ ↦
      spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x)) :=
    (spacingLinEquiv n).toContinuousLinearEquiv.continuous.measurable.comp (by fun_prop)
  have hmeas_swap : Measurable (fun w : Fin (n + 1) → ℝ ↦
      w ∘ Equiv.swap k₀.castSucc (Fin.last n)) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [heq_ext, ← Measure.map_map hmeas_app hsp_meas, Measure.map_map hmeas_swap hmeas_app, hfun,
    ← Measure.map_map hmeas_app (measurePreserving_reflectCoord k₀).measurable]
  congr 1; rw [map_spacing_orderStats_uniformMeasure]
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    ⟨⟨reflectCoord k₀, reflectCoord k₀, reflectCoord_involutive k₀, reflectCoord_involutive k₀⟩,
      (measurePreserving_reflectCoord k₀).measurable,
      (measurePreserving_reflectCoord k₀).measurable⟩
  change (volume.withDensity ((simplexOpen n).indicator fun _ ↦ (n.factorial : ℝ≥0∞))).map e = _
  rw [e.map_withDensity volume _,
    show (volume : Measure (Fin n → ℝ)).map e = volume from
      (measurePreserving_reflectCoord k₀).map_eq]
  congr 1; ext d
  have hpre : e.symm d ∈ simplexOpen n ↔ d ∈ simplexOpen n := by
    change reflectCoord k₀ d ∈ simplexOpen n ↔ d ∈ simplexOpen n
    simp only [simplexOpen, Set.mem_ofPred_eq, sum_reflectCoord]
    constructor <;> rintro ⟨hpos, hlt⟩
    · refine ⟨fun j ↦ ?_, by linarith [by simpa [reflectCoord] using hpos k₀]⟩
      by_cases hj : j = k₀
      · subst hj; linarith
      · simpa [reflectCoord, hj] using hpos j
    · refine ⟨fun j ↦ ?_, by linarith [hpos k₀]⟩
      by_cases hj : j = k₀
      · subst hj; simp [reflectCoord]; linarith
      · simpa [reflectCoord, hj] using hpos j
  by_cases hd : d ∈ simplexOpen n
  · rw [Set.indicator_of_mem (hpre.mpr hd), Set.indicator_of_mem hd]
  · rw [Set.indicator_of_notMem (mt hpre.mp hd), Set.indicator_of_notMem hd]

/-- Off-diagonal covariance of distinct interior uniform spacings `U_{(l₁)} - U_{(l₁-1)}` and
`U_{(l₂)} - U_{(l₂-1)}` (`l₁ ≠ l₂`): `-1 / ((1 + n)^2 * (2 + n))` (Formalization note 9,
repairing Eqs. 3.4 and 3.8). -/
theorem covariance_uniformSpacing {n l₁ l₂ : ℕ} (hl₁1 : 1 ≤ l₁) (hl₁n : l₁ < n)
    (hl₂1 : 1 ≤ l₂) (hl₂n : l₂ < n) (hne : l₁ ≠ l₂) :
    cov[fun x : Fin n → ℝ ↦
          TauCeti.orderStatistic ⟨l₁, hl₁n⟩ x - TauCeti.orderStatistic ⟨l₁ - 1, by omega⟩ x,
        fun x : Fin n → ℝ ↦
          TauCeti.orderStatistic ⟨l₂, hl₂n⟩ x - TauCeti.orderStatistic ⟨l₂ - 1, by omega⟩ x;
        Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1] =
      -1 / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ))) := by
  have hn : 0 < n := by omega
  let _ : NeZero n := ⟨hn.ne'⟩
  set P_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  have hmem : ∀ j : Fin (n + 1), MemLp (fun x : Fin n → ℝ ↦ extSpacing x j) 2 P_U := by
    intro j
    have hcoord : ∀ᵐ x ∂P_U, ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]; intro i
      have hc : P_U.map (fun x : Fin n → ℝ ↦ x i) = TauCeti.Probability.uniformMeasure 0 1 :=
        (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) i).map_eq
      have hnull : TauCeti.Probability.uniformMeasure 0 1 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        rw [TauCeti.Probability.uniformMeasure_apply,
          show (Set.Icc (0 : ℝ) 1)ᶜ ∩ Set.Ioc (0 : ℝ) 1 = ∅ from by
            ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2a, h2b⟩; exact h1 ⟨le_of_lt h2a, h2b⟩,
          measure_empty, mul_zero]
      rw [← hc, Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl] at hnull
      exact ae_iff.mpr hnull
    refine MemLp.of_bound ((measurable_pi_apply j).comp measurable_extSpacing).aestronglyMeasurable
      2 ?_
    filter_upwards [hcoord] with x hx
    have hord : ∀ k : Fin n, TauCeti.orderStatistic k x ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      rw [TauCeti.orderStatistic_def]; exact hx (Tuple.sort x k)
    rw [Real.norm_eq_abs, abs_le]; dsimp [extSpacing]; split_ifs with h0 hln
    · have hp : TauCeti.orderStatistic 0 x ∈ Set.Icc (0 : ℝ) 1 := hord 0
      constructor <;> linarith [hp.1, hp.2]
    · have hp1 := hord ⟨(j : ℕ), hln⟩; have hp2 := hord ⟨(j : ℕ) - 1, by omega⟩
      constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
    · have hp := hord ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩; constructor <;> linarith [hp.1, hp.2]
  let idx₁ : Fin (n + 1) := ⟨l₁, by omega⟩
  let idx₂ : Fin (n + 1) := ⟨l₂, by omega⟩
  have h1_eq : (fun x : Fin n → ℝ ↦
      TauCeti.orderStatistic ⟨l₁, hl₁n⟩ x - TauCeti.orderStatistic ⟨l₁ - 1, by omega⟩ x) =
      fun x ↦ extSpacing x idx₁ := funext fun x ↦ by
    simp [extSpacing, idx₁, show l₁ ≠ 0 by omega, hl₁n]
  have h2_eq : (fun x : Fin n → ℝ ↦
      TauCeti.orderStatistic ⟨l₂, hl₂n⟩ x - TauCeti.orderStatistic ⟨l₂ - 1, by omega⟩ x) =
      fun x ↦ extSpacing x idx₂ := funext fun x ↦ by
    simp [extSpacing, idx₂, show l₂ ≠ 0 by omega, hl₂n]
  rw [h1_eq, h2_eq]
  have hcov_of_law : ∀ j k : Fin (n + 1),
      P_U.map (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x j)) =
        P_U.map (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x k)) →
      cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x j; P_U] =
        cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x k; P_U] := fun j k hlaw_eq ↦ by
    have hm : ∀ r : Fin (n + 1), AEMeasurable
        (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x r)) P_U := fun r ↦
      ((measurable_pi_apply idx₁).comp measurable_extSpacing |>.prodMk
        ((measurable_pi_apply r).comp measurable_extSpacing)).aemeasurable
    have h1 : cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x j; P_U] =
        cov[Prod.fst, Prod.snd; P_U.map fun x ↦ (extSpacing x idx₁, extSpacing x j)] :=
      (⟨hm j, rfl⟩ :
        HasLaw (fun x ↦ (extSpacing x idx₁, extSpacing x j)) _ P_U).covariance_fun_comp
        measurable_fst.aemeasurable measurable_snd.aemeasurable
    have h2 : cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x k; P_U] =
        cov[Prod.fst, Prod.snd; P_U.map fun x ↦ (extSpacing x idx₁, extSpacing x j)] :=
      (⟨hm k, hlaw_eq.symm⟩ :
        HasLaw (fun x ↦ (extSpacing x idx₁, extSpacing x k)) _ P_U).covariance_fun_comp
        measurable_fst.aemeasurable measurable_snd.aemeasurable
    exact h1.trans h2.symm
  have hpair_eq : ∀ j : Fin (n + 1), j ≠ idx₁ →
      cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x j; P_U] =
        cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x idx₂; P_U] := by
    intro j hj
    have hsp_meas : Measurable (fun x : Fin n → ℝ ↦
        spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x)) :=
      (spacingLinEquiv n).toContinuousLinearEquiv.continuous.measurable.comp (by fun_prop)
    have hperm_inner : ∀ a b : Fin n, a ≠ ⟨l₁, hl₁n⟩ → b ≠ ⟨l₁, hl₁n⟩ →
        P_U.map (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x a.castSucc)) =
          P_U.map (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x b.castSucc)) := by
      intro a b ha hb
      let σ : Equiv.Perm (Fin n) := Equiv.swap a b
      have hσl : σ ⟨l₁, hl₁n⟩ = ⟨l₁, hl₁n⟩ := Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
      have hcomp_c : ∀ c : Fin n,
          (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x c.castSucc)) =
            (fun d : Fin n → ℝ ↦ (d ⟨l₁, hl₁n⟩, d c)) ∘
              (fun x ↦ spacingLinEquiv n (fun i ↦ TauCeti.orderStatistic i x)) := by
        intro c; ext x
        · simp [extSpacing, idx₁, show l₁ ≠ 0 by omega, hl₁n, spacingLinEquiv_apply]
        · dsimp only [Function.comp_apply, extSpacing, spacingLinEquiv_apply, Fin.val_castSucc]
          by_cases hc0 : (c : ℕ) = 0
          · rw [dite_eq_left hc0, dite_eq_left hc0]; congr 1; exact Fin.ext hc0.symm
          · rw [dite_eq_right hc0, dite_eq_left c.isLt, dite_eq_right hc0]
      have hswap_pair : (fun d : Fin n → ℝ ↦ (d ⟨l₁, hl₁n⟩, d a)) =
          (fun d : Fin n → ℝ ↦ (d ⟨l₁, hl₁n⟩, d b)) ∘ (fun d ↦ d ∘ σ) := by
        ext d <;> simp [σ, hσl]
      have hpair_meas : ∀ k : Fin n, Measurable (fun d : Fin n → ℝ ↦ (d ⟨l₁, hl₁n⟩, d k)) :=
        fun k ↦ (measurable_pi_apply _).prodMk (measurable_pi_apply k)
      rw [hcomp_c a, hcomp_c b, ← Measure.map_map (hpair_meas a) hsp_meas, hswap_pair,
        ← Measure.map_map (hpair_meas b) (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)),
        map_spacing_orderStats_uniformMeasure_perm n σ, Measure.map_map (hpair_meas b) hsp_meas]
    by_cases hjn : (j : ℕ) < n
    · rw [show j = (⟨(j : ℕ), hjn⟩ : Fin n).castSucc from rfl,
        show idx₂ = (⟨l₂, hl₂n⟩ : Fin n).castSucc from rfl]
      exact hcov_of_law _ _ (hperm_inner ⟨(j : ℕ), hjn⟩ ⟨l₂, hl₂n⟩
        (fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun h ↦ hne (by simpa using congrArg Fin.val h.symm)))
    · have hj_last : j = Fin.last n :=
        Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hj_last]; refine hcov_of_law (Fin.last n) idx₂ ?_
      have hidx1_ne_last : idx₁ ≠ Fin.last n := Fin.ne_of_lt (Fin.mk_lt_mk.mpr hl₁n)
      have hidx1_ne_idx2 : idx₁ ≠ idx₂ := fun h ↦ hne (congrArg Fin.val h)
      have hswap_last : (fun w : Fin (n + 1) → ℝ ↦ (w idx₁, w (Fin.last n))) =
          (fun w : Fin (n + 1) → ℝ ↦ (w idx₁, w idx₂)) ∘
            (fun w ↦ w ∘ Equiv.swap (⟨l₂, hl₂n⟩ : Fin n).castSucc (Fin.last n)) :=
        funext fun w ↦ Prod.ext
          (by change w idx₁ = w (Equiv.swap idx₂ (Fin.last n) idx₁)
              rw [Equiv.swap_apply_of_ne_of_ne hidx1_ne_idx2 hidx1_ne_last])
          (by change w (Fin.last n) = w (Equiv.swap idx₂ (Fin.last n) idx₂)
              rw [Equiv.swap_apply_left])
      have hp1 : Measurable (fun w : Fin (n + 1) → ℝ ↦ (w idx₁, w (Fin.last n))) :=
        (measurable_pi_apply idx₁).prodMk (measurable_pi_apply (Fin.last n))
      have hp2 : Measurable (fun w : Fin (n + 1) → ℝ ↦ (w idx₁, w idx₂)) :=
        (measurable_pi_apply idx₁).prodMk (measurable_pi_apply idx₂)
      rw [show (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x (Fin.last n))) =
          (fun w : Fin (n + 1) → ℝ ↦ (w idx₁, w (Fin.last n))) ∘ extSpacing from rfl,
        show (fun x : Fin n → ℝ ↦ (extSpacing x idx₁, extSpacing x idx₂)) =
          (fun w : Fin (n + 1) → ℝ ↦ (w idx₁, w idx₂)) ∘ extSpacing from rfl,
        ← Measure.map_map hp1 measurable_extSpacing, hswap_last,
        ← Measure.map_map hp2 (Measurable.of_eval fun _ ↦ measurable_pi_apply _),
        map_extSpacing_uniformMeasure_perm_last ⟨l₂, hl₂n⟩,
        Measure.map_map hp2 measurable_extSpacing]
  have hsum0 : cov[fun x ↦ extSpacing x idx₁, fun x ↦ ∑ j : Fin (n + 1), extSpacing x j; P_U] =
      0 := by simp_rw [sum_extSpacing_eq_one]; exact covariance_const_right (1 : ℝ)
  rw [covariance_fun_sum_right hmem (hmem idx₁), ← Finset.add_sum_erase _ _ (Finset.mem_univ idx₁),
    Finset.sum_congr rfl fun j hj ↦ hpair_eq j (Finset.ne_of_mem_erase hj), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ idx₁), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, nsmul_eq_mul,
    show cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x idx₁; P_U] =
      (n : ℝ) / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ))) by
      rw [covariance_self (hmem idx₁).aemeasurable, ← h1_eq]
      exact variance_uniformSpacing hl₁1 hl₁n]
    at hsum0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hden_pos : 0 < (1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)) := by positivity
  rw [show cov[fun x ↦ extSpacing x idx₁, fun x ↦ extSpacing x idx₂; P_U] =
      -((n : ℝ) / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)))) / (n : ℝ) from
      eq_div_of_mul_eq hn_pos.ne' (by linarith)]
  field_simp [hn_pos.ne', hden_pos.ne']

/-! ### 2. Independent Exponential Order-Statistic Spacings -/

private lemma factorial_mul_pow_eq_prod_sub (m : ℕ) (θ : ℝ) :
    (m.factorial : ℝ) * θ ^ m = ∏ j : Fin m, θ * ((m : ℝ) - (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [show (∏ i : Fin m, θ * ((m : ℝ) + 1 - ((i : ℝ) + 1))) =
      ∏ i : Fin m, θ * ((m : ℝ) - (i : ℝ)) from Finset.prod_congr rfl fun i _ ↦ by ring, ← ih]
    ring

private lemma sum_cumSum_eq_sum_sub_mul (m : ℕ) (w : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m with j ≤ i, w j = ∑ j : Fin m, ((m : ℝ) - (j : ℝ)) * w j := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : #{i : Fin m | j ≤ i} = m - (j : ℕ) := by
    rw [← Finset.card_range (m - (j : ℕ))]
    refine Finset.card_bij (fun (i : Fin m) _ ↦ (i : ℕ) - (j : ℕ))
      (fun i hi ↦ Finset.mem_range.mpr (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega))
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk
        exact ⟨⟨(j : ℕ) + k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega)⟩, by dsimp; omega⟩)
  rw [hcard, Nat.cast_sub j.isLt.le]

/-- Joint independence and exponential marginal laws `Exp(θ (n - j))` of the order-statistic
spacings `D_j = Y_{(j)} - Y_{(j-1)}` (`Y_{(-1)} = 0`) of i.i.d. `Exp(θ)` random variables
(Pyke 1965 / Rényi 1953, `manuscript.tex:720`). -/
theorem iIndepFun_expSpacing_and_hasLaw {n : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    let expSpacing : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦
      if _ : (j : ℕ) = 0 then TauCeti.orderStatistic j x
      else TauCeti.orderStatistic j x - TauCeti.orderStatistic ⟨(j : ℕ) - 1, by omega⟩ x
    iIndepFun expSpacing (Measure.pi fun _ : Fin n ↦ expMeasure θ) ∧
      ∀ j : Fin n,
        HasLaw (expSpacing j) (expMeasure (θ * ((n - (j : ℕ) : ℕ) : ℝ)))
          (Measure.pi fun _ : Fin n ↦ expMeasure θ) := by
  intro expSpacing
  set P_E : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ
  set Q : Fin n → Measure ℝ := fun j ↦ expMeasure (θ * ((n - (j : ℕ) : ℕ) : ℝ))
  have hr_pos : ∀ j : Fin n, 0 < θ * ((n - (j : ℕ) : ℕ) : ℝ) := fun j ↦
    mul_pos hθ (by exact_mod_cast Nat.sub_pos_of_lt j.isLt)
  let _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  let _ : ∀ j, IsProbabilityMeasure (Q j) := fun j ↦ isProbabilityMeasure_expMeasure (hr_pos j)
  let S_pos : Set (Fin n → ℝ) := {y : Fin n → ℝ | StrictMono y ∧ ∀ i, 0 < y i}
  have hS_pos : MeasurableSet S_pos := by
    rw [show S_pos = {y : Fin n → ℝ | StrictMono y} ∩
      ⋂ i : Fin n, {y : Fin n → ℝ | (0 : ℝ) < y i} from by ext y; simp [S_pos]]
    exact (TauCeti.measurableSet_setOf_strictMono (α := ℝ)).inter
      (MeasurableSet.iInter fun i : Fin n ↦
        measurableSet_lt measurable_const (measurable_pi_apply i))
  have hae_pos : ∀ᵐ y ∂P_E, ∀ i : Fin n, 0 < y i := by
    simpa [P_E, expMeasure] using
      TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ θ)
  have hP_E_dens : P_E = (volume : Measure (Fin n → ℝ)).withDensity
      fun y ↦ ∏ i : Fin n, gammaPDF 1 θ (y i) := by
    simpa [P_E, expMeasure] using
      TauCeti.Probability.pi_gammaMeasure_eq_withDensity (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ θ)
  have hQ_dens : Measure.pi Q = (volume : Measure (Fin n → ℝ)).withDensity
      fun w ↦ ∏ j : Fin n, gammaPDF 1 (θ * ((n - (j : ℕ) : ℕ) : ℝ)) (w j) := by
    simpa [Q, expMeasure] using TauCeti.Probability.pi_gammaMeasure_eq_withDensity
      (fun _ : Fin n ↦ (1 : ℝ)) (fun j : Fin n ↦ θ * ((n - (j : ℕ) : ℕ) : ℝ))
  have hord_map : P_E.map (fun x i ↦ TauCeti.orderStatistic i x) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (S_pos.indicator fun y ↦ (n.factorial : ℝ≥0∞) * ∏ i : Fin n, gammaPDF 1 θ (y i)) := by
    have hset_ae : ({y : Fin n → ℝ | StrictMono y} : Set (Fin n → ℝ)) =ᵐ[P_E] S_pos :=
      hae_pos.mono fun y hy ↦ ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
    rw [TauCeti.Probability.map_orderStatistics_pi, Measure.restrict_congr_set hset_ae,
      hP_E_dens, restrict_withDensity hS_pos]
    refine Measure.ext fun A hA ↦ ?_
    rw [smul_apply,
      withDensity_apply
        (S_pos.indicator fun y ↦ (n.factorial : ℝ≥0∞) * ∏ i : Fin n, gammaPDF 1 θ (y i)) hA,
      nsmul_eq_mul, withDensity_apply (fun y ↦ ∏ i : Fin n, gammaPDF 1 θ (y i)) hA,
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), setLIntegral_indicator hS_pos,
      Measure.restrict_restrict hA, Set.inter_comm]
  have hmap_all : P_E.map (fun x j ↦ expSpacing j x) = Measure.pi Q := by
    have heq : (fun x : Fin n → ℝ ↦ fun j ↦ expSpacing j x) =
        (spacingLinEquiv n) ∘ (fun x i ↦ TauCeti.orderStatistic i x) := by
      ext x j; simp [expSpacing, spacingLinEquiv_apply]
    have hlin_meas : Measurable (spacingLinEquiv n) :=
      (spacingLinEquiv n).toContinuousLinearEquiv.continuous.measurable
    rw [heq, ← Measure.map_map hlin_meas (by fun_prop), hord_map,
      map_withDensity_spacingLinEquiv, hQ_dens]
    refine withDensity_congr_ae ?_
    have hw_ne : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)), ∀ j : Fin n, w j ≠ 0 :=
      ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) (i := j)).eventually
        ((volume : Measure ℝ).ae_ne 0)
    filter_upwards [hw_ne] with w hw_ne
    by_cases hw : ∀ j : Fin n, 0 < w j
    · have hmem : (spacingLinEquiv n).symm w ∈ S_pos :=
        (strictMono_pos_symm_spacingLinEquiv_iff n w).mpr hw
      rw [Set.indicator_of_mem hmem]
      simp only [gammaPDF, gammaPDFReal, ite_eq_left (hmem.2 _).le, ite_eq_left (hw _).le,
        sub_self, Real.rpow_zero, Real.rpow_one, mul_one, Real.Gamma_one, div_one]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
        ← ENNReal.ofReal_natCast n.factorial, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity)]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_assoc, factorial_mul_pow_eq_prod_sub n θ, ← Real.exp_sum,
        show (∏ j : Fin n, θ * ((n - (j : ℕ) : ℕ) : ℝ) *
          Real.exp (-(θ * ((n - (j : ℕ) : ℕ) : ℝ) * w j))) =
          (∏ j : Fin n, θ * ((n - (j : ℕ) : ℕ) : ℝ)) *
            Real.exp (∑ j : Fin n, -(θ * ((n - (j : ℕ) : ℕ) : ℝ) * w j)) by
          rw [Finset.prod_mul_distrib, Real.exp_sum],
        show (∏ j : Fin n, θ * ((n : ℝ) - (j : ℝ))) =
          ∏ j : Fin n, θ * ((n - (j : ℕ) : ℕ) : ℝ) from
          Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_sub j.isLt.le]]
      congr 2
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; congr 1; rw [← Finset.mul_sum]
      simp_rw [spacingLinEquiv_symm_apply]
      rw [sum_cumSum_eq_sum_sub_mul n w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Nat.cast_sub j.isLt.le]; ring
    · rw [Set.indicator_of_notMem fun h ↦ hw ((strictMono_pos_symm_spacingLinEquiv_iff n w).mp h)]
      push Not at hw; obtain ⟨j₀, hj₀⟩ := hw; symm
      have hj₀_lt : w j₀ < 0 := lt_of_le_of_ne hj₀ (hw_ne j₀)
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        simp [gammaPDF, gammaPDFReal, ite_eq_right (not_le.mpr hj₀_lt)])
  have hmeas_each : ∀ j : Fin n, Measurable (expSpacing j) := fun j ↦ by
    dsimp [expSpacing]; split_ifs
    · exact TauCeti.measurable_orderStatistic j
    · exact (TauCeti.measurable_orderStatistic j).sub (TauCeti.measurable_orderStatistic _)
  have hlaw_each : ∀ j : Fin n, HasLaw (expSpacing j) (Q j) P_E := fun j ↦ by
    refine ⟨(hmeas_each j).aemeasurable, ?_⟩
    rw [show expSpacing j = (fun d : Fin n → ℝ ↦ d j) ∘ (fun x j' ↦ expSpacing j' x) from rfl,
      ← Measure.map_map (measurable_pi_apply j) (Measurable.of_eval hmeas_each), hmap_all,
      (measurePreserving_eval Q j).map_eq]
  refine ⟨?_, hlaw_each⟩
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hmeas_each j).aemeasurable,
    hmap_all]
  exact Measure.pi_eq fun s _ ↦ by
    rw [Measure.pi_pi]; exact Finset.prod_congr rfl fun j _ ↦ by rw [(hlaw_each j).map_eq]

/-! ### 3. Linear-Combination Moment Helpers -/

/-- Linearity of expectation for weighted sums `c * ∑ i ∈ s, w i * D i`. -/
lemma integral_const_mul_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (c : ℝ) (w : ι → ℝ) (D : ι → Ω → ℝ)
    (hD : ∀ i ∈ s, Integrable (D i) P) :
    ∫ ω, c * ∑ i ∈ s, w i * D i ω ∂P = c * ∑ i ∈ s, w i * ∫ ω, D i ω ∂P := by
  rw [integral_const_mul]; congr 1
  rw [MeasureTheory.integral_finsetSum s (fun i hi ↦ (hD i hi).const_mul (w i))]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) (D i)

/-- Exact variance expansion (including off-diagonal covariances) for `c * ∑ i ∈ s, w i * D i`. -/
lemma variance_const_mul_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq ι] (s : Finset ι) (c : ℝ) (w : ι → ℝ)
    (D : ι → Ω → ℝ) (hD : ∀ i ∈ s, MemLp (D i) 2 P) :
    Var[fun ω ↦ c * ∑ i ∈ s, w i * D i ω; P] =
      c ^ 2 * (∑ i ∈ s, w i ^ 2 * Var[D i; P] +
        ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j * cov[D i, D j; P]) := by
  rw [variance_const_mul, variance_fun_sum' fun i hi ↦ (hD i hi).const_mul (w i)]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase s (fun j ↦ cov[fun ω ↦ w i * D i ω, fun ω ↦ w j * D j ω; P]) hi,
    covariance_self ((hD i hi).const_mul (w i)).aemeasurable, variance_const_mul]
  congr 1; simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact mean and covariance-corrected variance for any weighted sum of `φ(T_i)`-spacings when
`φ(T_i) ~ Unif(0, 1)`. -/
lemma uniformSpacing_transformed_moments {n : ℕ} [NeZero n] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_law : μ.map φ = TauCeti.Probability.uniformMeasure 0 1)
    {c : ℝ} {w : ℕ → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf_ae : f =ᵐ[Measure.pi fun _ : Fin n ↦ μ]
      fun T ↦ c * ∑ l ∈ Finset.Ico 1 n, w l *
        (if hln : l < n then
          TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ φ (T i)) -
            TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ φ (T i))
        else 0)) :
    ∫ T : Fin n → ℝ, f T ∂(Measure.pi fun _ : Fin n ↦ μ) =
      c * ∑ l ∈ Finset.Ico 1 n, w l * (1 / (1 + (n : ℝ))) ∧
    Var[f; Measure.pi fun _ : Fin n ↦ μ] =
      c ^ 2 * (∑ l ∈ Finset.Ico 1 n,
          w l ^ 2 * ((n : ℝ) / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)))) +
        ∑ l₁ ∈ Finset.Ico 1 n, ∑ l₂ ∈ (Finset.Ico 1 n).erase l₁,
          w l₁ * w l₂ * (-1 / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ))))) := by
  have hn : 0 < n := NeZero.pos n
  set P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  set P_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  have hlaw_φ : HasLaw (fun T : Fin n → ℝ ↦ fun i ↦ φ (T i)) P_U P := by
    refine ⟨(Measurable.of_eval fun i ↦ hφ_meas.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ hφ_meas.aemeasurable]; simp_rw [hφ_law]; rfl
  let D : ℕ → (Fin n → ℝ) → ℝ := fun l T ↦
    if hln : l < n then
      TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ φ (T i)) -
        TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ φ (T i))
    else 0
  have hlaw_D : ∀ l ∈ Finset.Ico 1 n, HasLaw (D l) (ProbabilityTheory.betaMeasure 1 n) P := by
    intro l hl; have hm := Finset.mem_Ico.mp hl
    convert (hasLaw_uniformSpacing_betaMeasure hm.1 hm.2).comp hlaw_φ using 1; ext T; simp [D, hm.2]
  have hmem_D : ∀ l ∈ Finset.Ico 1 n, MemLp (D l) 2 P := fun l hl ↦ by
    let _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 n) :=
      ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one (by exact_mod_cast hn)
    exact (hlaw_D l hl).memLp (memLp_of_bounded (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 n)
      measurable_id.aestronglyMeasurable 2)
  refine ⟨?_, ?_⟩
  · rw [integral_congr_ae hf_ae, integral_const_mul_sum_mul (Finset.Ico 1 n) c w D
      fun l hl ↦ (hmem_D l hl).integrable one_le_two]
    congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(hlaw_D l hl).integral_eq,
      TauCeti.Probability.integral_id_betaMeasure zero_lt_one (by exact_mod_cast hn)]
  · rw [variance_congr hf_ae, variance_const_mul_sum_mul (Finset.Ico 1 n) c w D hmem_D]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [(hlaw_D l hl).variance_eq,
        TauCeti.Probability.variance_id_betaMeasure zero_lt_one (by exact_mod_cast hn)]; ring
    · refine Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun l₂ hl₂ ↦ ?_
      have hl₁m := Finset.mem_Ico.mp hl₁
      have hl₂m := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hl₂)
      let g : ∀ k, k < n → (Fin n → ℝ) → ℝ := fun k h u ↦
        TauCeti.orderStatistic ⟨k, h⟩ u - TauCeti.orderStatistic ⟨k - 1, by omega⟩ u
      have hg : ∀ k h, Measurable (g k h) := fun _ _ ↦
        (TauCeti.measurable_orderStatistic _).sub (TauCeti.measurable_orderStatistic _)
      rw [show D l₁ = g l₁ hl₁m.2 ∘ (fun T i ↦ φ (T i)) from by ext T; simp [D, g, hl₁m.2],
        show D l₂ = g l₂ hl₂m.2 ∘ (fun T i ↦ φ (T i)) from by ext T; simp [D, g, hl₂m.2],
        hlaw_φ.covariance_comp (hg l₁ hl₁m.2).aemeasurable (hg l₂ hl₂m.2).aemeasurable,
        covariance_uniformSpacing hl₁m.1 hl₁m.2 hl₂m.1 hl₂m.2 (Finset.ne_of_mem_erase hl₂).symm]

/-- Power-simplification identity `((-log (l / n)) ^ γ) ^ 2 = (-log (l / n)) ^ (2 * γ)` for
`l < n`. -/
lemma rpow_two_mul_gamma_eq {n l : ℕ} [NeZero n] (hln : l < n) (γ : ℝ) :
    ((-Real.log ((l : ℝ) / n)) ^ γ) ^ 2 = (-Real.log ((l : ℝ) / n)) ^ (2 * γ) := by
  have hnn : 0 ≤ -Real.log ((l : ℝ) / n) := neg_nonneg.mpr (Real.log_nonpos (by positivity)
    ((div_le_one (by exact_mod_cast (NeZero.pos n))).mpr (by exact_mod_cast hln.le)))
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn, mul_comm γ, Nat.cast_ofNat]

end Papers.arxiv_2106_10312
