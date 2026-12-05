module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Statistics.TimeSeries.FunctionalDependence

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.Convergence

/-!
# Finite-Lag Filtrations, Physical Dependence, and Non-Asymptotic Burkholder–Davis–Gundy Bounds

Formalizes the non-stationary causal innovation framework on `(ℤ → E, Measure.infinitePi μ)` for
`arXiv:2110.14067`: finite-lag $\sigma$-algebras `finiteLagSigma`, locally stationary functionals
`locallyStationaryFunctional`, coupled causal processes `coupledCausalProcess`, physical dependence
coefficients `physDepCoeff` and `supPhysDepCoeff`, stationary shift-invariance under i.i.d.
innovations (`physDepCoeff_stationary_eq`), conditional-expectation $L^m$ contraction, upward
martingale convergence, and non-asymptotic Burkholder–Davis–Gundy moment and covariance bounds.

## Main declarations

- `Papers.«arxiv-2110.14067».finiteLagSigma`,
  `Papers.«arxiv-2110.14067».locallyStationaryFunctional`,
  `Papers.«arxiv-2110.14067».coupledCausalProcess`, `Papers.«arxiv-2110.14067».physDepCoeff`,
  `Papers.«arxiv-2110.14067».supPhysDepCoeff`,
  `Papers.«arxiv-2110.14067».physDepCoeff_stationary_eq`,
  `Papers.«arxiv-2110.14067».measurePreserving_swapCoord`.
- `Papers.«arxiv-2110.14067».eLpNorm_condExp_finiteLagSigma_sub_le_physDepCoeff`,
  `Papers.«arxiv-2110.14067».tendsto_eLpNorm_condExp_finiteLagSigma`,
  `Papers.«arxiv-2110.14067».eLpNorm_causalProcess_sub_condExp_le`.
- `Papers.«arxiv-2110.14067».eLpNorm_mul_half_le`,
  `Papers.«arxiv-2110.14067».integral_rpow_eq_eLpNorm_toReal_rpow`,
  `Papers.«arxiv-2110.14067».eLpNorm_toReal_add_le`,
  `Papers.«arxiv-2110.14067».eLpNorm_toReal_sum_le`,
  `Papers.«arxiv-2110.14067».eLpNorm_sum_causalProcess_sub_condExp_le`,
  `Papers.«arxiv-2110.14067».eLpNorm_sum_causalProcess_le`,
  `Papers.«arxiv-2110.14067».eLpNorm_sum_condExp_causalProcess_le`,
  `Papers.«arxiv-2110.14067».abs_integral_mul_causalProcess_le`.

## Source correspondence

Corresponds to `Arxiv.tex`: `\label{eq.defEps}` (`causalProcess`,
`measurable_causalProcess`), Example 2 (`Arxiv.tex:215-217`, `locallyStationaryFunctional`,
`measurable_locallyStationaryFunctional`, `causalProcess_locallyStationaryFunctional_apply`),
`\label{eq.defX_ik}` (`finiteLagSigma`, `coupledCausalProcess`, `physDepCoeff`, `supPhysDepCoeff`),
Remark 3 (`Arxiv.tex:254-260`, `physDepCoeff_stationary_eq`), `\label{eq.cov}`
(`abs_integral_mul_causalProcess_le`), and `\label{lemma.linear_comb}` / `\label{eq.truncate}`
(`eLpNorm_condExp_finiteLagSigma_sub_le_physDepCoeff`, `tendsto_eLpNorm_condExp_finiteLagSigma`,
`eLpNorm_causalProcess_sub_condExp_le`, `eLpNorm_sum_causalProcess_sub_condExp_le`,
`eLpNorm_sum_causalProcess_le`, `eLpNorm_sum_condExp_causalProcess_le`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Finite-lag filtrations, locally stationary functionals, and physical dependence -/

section CoreDefs

/-- Finite-lag innovation $\sigma$-algebra $\mathcal{F}_{i, s} = \sigma(e_{i - s}, \dots, e_i)$. -/
@[implicit_reducible]
def finiteLagSigma (E : Type*) [MeasurableSpace E] (i : ℤ) (s : ℕ) : MeasurableSpace (ℤ → E) :=
  TauCeti.Probability.blockSigma (fun r (x : ℤ → E) ↦ x r) (Set.Icc (i - (s : ℤ)) i)
lemma finiteLagSigma_def (E : Type*) [MeasurableSpace E] (i : ℤ) (s : ℕ) : finiteLagSigma E i s =
    TauCeti.Probability.blockSigma (fun r (x : ℤ → E) ↦ x r) (Set.Icc (i - (s : ℤ)) i) := by rfl
/-- `finiteLagSigma E i` is monotone in the lag `s : ℕ`. -/
theorem finiteLagSigma_mono (E : Type*) [MeasurableSpace E] (i : ℤ) :
    Monotone (finiteLagSigma E i) := fun _ _ _ ↦
  TauCeti.Probability.blockSigma_mono (Set.Icc_subset_Icc_left (by omega))
/-- Every `finiteLagSigma E i s` lies below the ambient product $\sigma$-algebra. -/
theorem finiteLagSigma_le (E : Type*) [MeasurableSpace E] (i : ℤ) (s : ℕ) :
    finiteLagSigma E i s ≤ (inferInstance : MeasurableSpace (ℤ → E)) :=
  TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r
/-- Every `finiteLagSigma E i s` lies below `innovationFiltration E i`. -/
theorem finiteLagSigma_le_innovationFiltration (E : Type*) [MeasurableSpace E] (i : ℤ) (s : ℕ) :
    finiteLagSigma E i s ≤ innovationFiltration E i :=
  TauCeti.Probability.blockSigma_mono fun _ hr ↦ hr.2
/-- The supremum of `finiteLagSigma E i s` over `s : ℕ` equals `innovationFiltration E i`. -/
theorem iSup_finiteLagSigma_eq_innovationFiltration (E : Type*) [MeasurableSpace E] (i : ℤ) :
    (⨆ s : ℕ, finiteLagSigma E i s) = innovationFiltration E i := by
  refine le_antisymm (iSup_le fun s ↦ finiteLagSigma_le_innovationFiltration E i s) ?_
  rw [innovationFiltration_def, TauCeti.Probability.blockSigma_le_iff]; intro r hr
  have hr_mem : r ∈ Set.Icc (i - (((i - r).toNat : ℕ) : ℤ)) i := by
    simp only [Set.mem_Icc, Set.mem_Iic] at hr ⊢; omega
  exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun k (x : ℤ → E) ↦ x k)
    hr_mem).mono (le_iSup (fun s : ℕ ↦ finiteLagSigma E i s) (i - r).toNat) le_rfl

/-- Locally stationary causal functional $g_{T, i, j}(u) = f_j(i / T, u)$ specializing the
non-stationary innovation representation via rescaled time $i / T$. -/
noncomputable def locallyStationaryFunctional {E ι : Type*} (f : ι → ℝ → (ℕ → E) → ℝ) (T : ℕ)
    (i : ℤ) (j : ι) (u : ℕ → E) : ℝ := f j ((i : ℝ) / (T : ℝ)) u
lemma locallyStationaryFunctional_def {E ι : Type*} (f : ι → ℝ → (ℕ → E) → ℝ) (T : ℕ) (i : ℤ)
    (j : ι) : locallyStationaryFunctional f T i j = fun u ↦ f j ((i : ℝ) / (T : ℝ)) u := by rfl
@[simp, grind =] lemma locallyStationaryFunctional_apply {E ι : Type*} (f : ι → ℝ → (ℕ → E) → ℝ)
    (T : ℕ) (i : ℤ) (j : ι) (u : ℕ → E) :
    locallyStationaryFunctional f T i j u = f j ((i : ℝ) / (T : ℝ)) u := by rfl
/-- Joint measurability of each component $f_j : \mathbb{R} \times E^{\mathbb{N}} \to \mathbb{R}$
implies measurability of `locallyStationaryFunctional f T i j`. -/
theorem measurable_locallyStationaryFunctional {E ι : Type*} [MeasurableSpace E]
    {f : ι → ℝ → (ℕ → E) → ℝ} (hf : ∀ j, Measurable (Function.uncurry (f j)))
    (T : ℕ) (i : ℤ) (j : ι) : Measurable (locallyStationaryFunctional f T i j) := by
  rw [locallyStationaryFunctional_def]; exact (hf j).comp (measurable_const.prodMk measurable_id)
/-- Evaluating `causalProcess` on `locallyStationaryFunctional f T i j` yields the locally
stationary time series $X_{i, j} = f_j(i / T, e_i, e_{i - 1}, \dots)$. -/
@[grind =] theorem causalProcess_locallyStationaryFunctional_apply {E ι : Type*}
    (f : ι → ℝ → (ℕ → E) → ℝ) (T : ℕ) (i : ℤ) (j : ι) (ω : ℤ → E) :
    causalProcess (locallyStationaryFunctional f T i j) i ω =
      f j ((i : ℝ) / (T : ℝ)) (fun r : ℕ ↦ ω (i - (r : ℤ))) := by simp

/-- Coupled causal process $X_i(k)$ replacing coordinate $i - k$ of `w.1` by `w.2 (i - k)` when
$k \ge 0$, and leaving $X_i(w.1)$ unchanged when $k < 0$. -/
def coupledCausalProcess {E : Type*} (G : (ℕ → E) → ℝ) (i k : ℤ) (w : (ℤ → E) × (ℤ → E)) : ℝ :=
  if 0 ≤ k then causalProcess G i (Function.update w.1 (i - k) (w.2 (i - k)))
  else causalProcess G i w.1
lemma coupledCausalProcess_def {E : Type*} (G : (ℕ → E) → ℝ) (i k : ℤ) :
    coupledCausalProcess G i k = fun w : (ℤ → E) × (ℤ → E) ↦
      if 0 ≤ k then causalProcess G i (Function.update w.1 (i - k) (w.2 (i - k)))
      else causalProcess G i w.1 := by rfl
@[simp, grind =] lemma coupledCausalProcess_apply {E : Type*} (G : (ℕ → E) → ℝ) (i k : ℤ)
    (w : (ℤ → E) × (ℤ → E)) : coupledCausalProcess G i k w =
      if 0 ≤ k then causalProcess G i (Function.update w.1 (i - k) (w.2 (i - k)))
      else causalProcess G i w.1 := by rfl
/-- Evaluation of `coupledCausalProcess` at a nonnegative lag $k \ge 0$. -/
theorem coupledCausalProcess_of_nonneg {E : Type*} (G : (ℕ → E) → ℝ) {i k : ℤ} (hk : 0 ≤ k)
    (w : (ℤ → E) × (ℤ → E)) : coupledCausalProcess G i k w =
      causalProcess G i (Function.update w.1 (i - k) (w.2 (i - k))) := by simp [hk]
/-- Evaluation of `coupledCausalProcess` at a negative lag $k < 0$. -/
theorem coupledCausalProcess_of_lt {E : Type*} (G : (ℕ → E) → ℝ) {i k : ℤ} (hk : k < 0)
    (w : (ℤ → E) × (ℤ → E)) : coupledCausalProcess G i k w = causalProcess G i w.1 := by
  simp [not_le.mpr hk]

variable {E : Type*} [MeasurableSpace E]

/-- A measurable causal functional induces a measurable process on `ℤ → E`. -/
theorem measurable_causalProcess {G : (ℕ → E) → ℝ} (hG : Measurable G) (i : ℤ) :
    Measurable (causalProcess G i) :=
  (measurable_innovationFiltration_causalProcess hG i).mono (innovationFiltration_le E i) le_rfl
/-- A measurable causal functional induces a measurable coupled process on `(ℤ → E) × (ℤ → E)`. -/
theorem measurable_coupledCausalProcess {G : (ℕ → E) → ℝ} (hG : Measurable G) (i k : ℤ) :
    Measurable (coupledCausalProcess G i k) := by
  by_cases hk : 0 ≤ k
  · rw [show coupledCausalProcess G i k = fun w : (ℤ → E) × (ℤ → E) ↦
      causalProcess G i (Function.update w.1 (i - k) (w.2 (i - k))) from
      funext fun w ↦ coupledCausalProcess_of_nonneg G hk w]
    refine (measurable_causalProcess hG i).comp (Measurable.of_eval fun t ↦ ?_)
    by_cases ht : t = i - k
    · subst ht; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne ht]; fun_prop
  · rw [show coupledCausalProcess G i k = fun w : (ℤ → E) × (ℤ → E) ↦ causalProcess G i w.1 from
      funext fun w ↦ coupledCausalProcess_of_lt G (not_le.mp hk) w]
    exact (measurable_causalProcess hG i).comp measurable_fst

/-- Physical dependence coefficient $\delta_{i, m}(G; k) = \|X_i - X_i(k)\|_{L^m}$. -/
noncomputable def physDepCoeff (G : (ℕ → E) → ℝ) (μ : ℤ → Measure E) (m : ℝ≥0∞) (i k : ℤ) : ℝ :=
  (eLpNorm (fun w : (ℤ → E) × (ℤ → E) ↦ causalProcess G i w.1 - coupledCausalProcess G i k w) m
    ((Measure.infinitePi μ).prod (Measure.infinitePi μ))).toReal
lemma physDepCoeff_def (G : (ℕ → E) → ℝ) (μ : ℤ → Measure E) (m : ℝ≥0∞) (i k : ℤ) :
    physDepCoeff G μ m i k = (eLpNorm (fun w : (ℤ → E) × (ℤ → E) ↦
      causalProcess G i w.1 - coupledCausalProcess G i k w) m
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ))).toReal := by rfl
/-- Every physical dependence coefficient `physDepCoeff G μ m i k` is nonnegative. -/
theorem physDepCoeff_nonneg (G : (ℕ → E) → ℝ) (μ : ℤ → Measure E) (m : ℝ≥0∞) (i k : ℤ) :
    0 ≤ physDepCoeff G μ m i k := by exact ENNReal.toReal_nonneg
/-- `physDepCoeff` vanishes at every negative lag $k < 0$. -/
theorem physDepCoeff_of_lt_zero (G : (ℕ → E) → ℝ) (μ : ℤ → Measure E) (m : ℝ≥0∞) (i : ℤ)
    {k : ℤ} (hk : k < 0) : physDepCoeff G μ m i k = 0 := by
  rw [physDepCoeff_def, show (fun w : (ℤ → E) × (ℤ → E) ↦
      causalProcess G i w.1 - coupledCausalProcess G i k w) = 0 by ext w; simp [not_le.mpr hk],
    eLpNorm_zero, ENNReal.toReal_zero]

/-- Uniform physical dependence coefficient
$\delta_m(k) = \sup_{i \in \mathbb{Z}, j \in \iota} \delta_{i, j, m}(k)$. -/
noncomputable def supPhysDepCoeff {ι : Type*} (g : ℤ → ι → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (m : ℝ≥0∞) (k : ℤ) : ℝ := sSup (Set.range fun p : ℤ × ι ↦ physDepCoeff (g p.1 p.2) μ m p.1 k)
lemma supPhysDepCoeff_def {ι : Type*} (g : ℤ → ι → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (m : ℝ≥0∞) (k : ℤ) : supPhysDepCoeff g μ m k =
      sSup (Set.range fun p : ℤ × ι ↦ physDepCoeff (g p.1 p.2) μ m p.1 k) := by rfl
/-- Every uniform physical dependence coefficient `supPhysDepCoeff g μ m k` is nonnegative. -/
theorem supPhysDepCoeff_nonneg {ι : Type*} (g : ℤ → ι → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (m : ℝ≥0∞) (k : ℤ) : 0 ≤ supPhysDepCoeff g μ m k := by
  exact Real.sSup_nonneg fun _ ⟨_, hp⟩ ↦ hp ▸ physDepCoeff_nonneg _ _ _ _ _
/-- `supPhysDepCoeff` vanishes at every negative lag $k < 0$. -/
theorem supPhysDepCoeff_of_lt_zero {ι : Type*} (g : ℤ → ι → (ℕ → E) → ℝ) (μ : ℤ → Measure E)
    (m : ℝ≥0∞) {k : ℤ} (hk : k < 0) : supPhysDepCoeff g μ m k = 0 := by
  rw [supPhysDepCoeff_def]
  refine le_antisymm ?_ (Real.sSup_nonneg fun _ ⟨_, hp⟩ ↦ hp ▸ physDepCoeff_nonneg _ _ _ _ _)
  rcases Set.eq_empty_or_nonempty
      (Set.range fun p : ℤ × ι ↦ physDepCoeff (g p.1 p.2) μ m p.1 k) with he | hne
  · rw [he, Real.sSup_empty]
  · exact csSup_le hne fun _ ⟨p, hp⟩ ↦ hp ▸ le_of_eq (physDepCoeff_of_lt_zero _ _ _ _ hk)
/-- Under boundedness of the range of `physDepCoeff` at lag `k`, each individual coefficient
is bounded above by `supPhysDepCoeff`. -/
theorem physDepCoeff_le_supPhysDepCoeff {ι : Type*} {g : ℤ → ι → (ℕ → E) → ℝ}
    {μ : ℤ → Measure E} {m : ℝ≥0∞} {k : ℤ}
    (hbdd : BddAbove (Set.range fun p : ℤ × ι ↦ physDepCoeff (g p.1 p.2) μ m p.1 k))
    (i : ℤ) (j : ι) : physDepCoeff (g i j) μ m i k ≤ supPhysDepCoeff g μ m k := by
  exact le_csSup hbdd ⟨(i, j), rfl⟩

/-- **Stationary shift-invariance of physical dependence.** Under i.i.d. innovations with common
law `ν` and a time-homogeneous measurable functional `G`, the physical dependence coefficient
$\delta_{i, m}(G; k)$ does not depend on `i` and equals $\delta_{k, m}(G; k)$. -/
theorem physDepCoeff_stationary_eq {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (ν : Measure E) [IsProbabilityMeasure ν] (m : ℝ≥0∞) (i k : ℤ) :
    physDepCoeff G (fun _ : ℤ ↦ ν) m i k = physDepCoeff G (fun _ : ℤ ↦ ν) m k k := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ ν; set Q := P.prod P
  let d : ℤ := i - k; let τ : (ℤ → E) → (ℤ → E) := fun x t ↦ x (t + d)
  have hτ_mp : MeasurePreserving τ P P := ⟨Measurable.of_eval fun t ↦ measurable_pi_apply (t + d),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ ν) (add_left_injective d)⟩
  let fk : (ℤ → E) × (ℤ → E) → ℝ := fun w ↦ causalProcess G k w.1 - coupledCausalProcess G k k w
  have hfk_sm : AEStronglyMeasurable fk Q := (((measurable_causalProcess hG k).comp
    measurable_fst).sub (measurable_coupledCausalProcess hG k k)).aestronglyMeasurable
  have hcomp : (fun w : (ℤ → E) × (ℤ → E) ↦
      causalProcess G i w.1 - coupledCausalProcess G i k w) = fk ∘ Prod.map τ τ := by
    ext ⟨x, y⟩; simp only [Function.comp_apply, Prod.map_apply, fk]
    have h1 : causalProcess G i x = causalProcess G k (τ x) := by
      simp only [causalProcess_apply, τ]; congr 1; ext r; congr 1; dsimp [d]; ring
    have h2 : coupledCausalProcess G i k (x, y) = coupledCausalProcess G k k (τ x, τ y) := by
      by_cases hk : 0 ≤ k
      · simp only [coupledCausalProcess_of_nonneg G hk, causalProcess_apply, sub_self]
        congr 1; ext r; by_cases hr : k - (r : ℤ) = 0
        · rw [show i - (r : ℤ) = i - k by omega, hr, Function.update_self, Function.update_self]
          simp [τ, d]
        · rw [Function.update_of_ne (by omega : i - (r : ℤ) ≠ i - k), Function.update_of_ne hr]
          simp only [τ, d]; congr 1; ring
      · simp only [coupledCausalProcess_of_lt G (not_le.mp hk), h1]
    rw [h1, h2]
  rw [physDepCoeff_def, physDepCoeff_def, hcomp,
    eLpNorm_comp_measurePreserving hfk_sm (hτ_mp.prod hτ_mp)]

end CoreDefs

/-! ### Coordinate-swap invariance, contraction, and upward $L^m$ convergence -/

section ContractionAndConvergence

/-- Involution on `(ℤ → E) × (ℤ → E)` exchanging coordinate `r` between the two copies. -/
def swapCoord {E : Type*} (r : ℤ) (w : (ℤ → E) × (ℤ → E)) : (ℤ → E) × (ℤ → E) :=
  (Function.update w.1 r (w.2 r), Function.update w.2 r (w.1 r))
lemma swapCoord_def {E : Type*} (r : ℤ) : swapCoord (E := E) r =
    fun w ↦ (Function.update w.1 r (w.2 r), Function.update w.2 r (w.1 r)) := by rfl
@[simp, grind =] lemma swapCoord_apply {E : Type*} (r : ℤ) (w : (ℤ → E) × (ℤ → E)) :
    swapCoord r w = (Function.update w.1 r (w.2 r), Function.update w.2 r (w.1 r)) := by rfl
/-- `swapCoord r` is an involution. -/
theorem swapCoord_involutive {E : Type*} (r : ℤ) (w : (ℤ → E) × (ℤ → E)) :
    swapCoord r (swapCoord r w) = w := by
  rcases w with ⟨x, y⟩; ext t <;> by_cases ht : t = r <;> simp [swapCoord, ht]

variable {E : Type*} [MeasurableSpace E]

/-- `swapCoord r` is measurable on `(ℤ → E) × (ℤ → E)`. -/
theorem measurable_swapCoord (r : ℤ) : Measurable (swapCoord (E := E) r) := by
  refine Measurable.prodMk (Measurable.of_eval fun t ↦ ?_) (Measurable.of_eval fun t ↦ ?_)
  · by_cases ht : t = r
    · subst ht; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne ht]; fun_prop
  · by_cases ht : t = r
    · subst ht; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne ht]; fun_prop

private lemma measurableEmbedding_swapCoord (r : ℤ) : MeasurableEmbedding (swapCoord (E := E) r) :=
  ⟨Function.LeftInverse.injective (swapCoord_involutive r), measurable_swapCoord r, fun U hU ↦ by
    rw [show swapCoord r '' U = swapCoord r ⁻¹' U by
      ext w; exact ⟨fun ⟨v, hv, hvw⟩ ↦ by subst hvw; simpa [swapCoord_involutive] using hv,
        fun hw ↦ ⟨swapCoord r w, hw, swapCoord_involutive r w⟩⟩]
    exact measurable_swapCoord r hU⟩

/-- Exchanging coordinate `r` between two independent copies of `Measure.infinitePi μ` preserves
`(Measure.infinitePi μ).prod (Measure.infinitePi μ)`. -/
theorem measurePreserving_swapCoord (μ : ℤ → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (r : ℤ) : MeasurePreserving (swapCoord (E := E) r)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ; let J : Set ℤ := {r}ᶜ
  set Prest : Measure (J → E) := Measure.infinitePi fun j : J ↦ μ j.1
  let split : (ℤ → E) → (J → E) × E := fun x ↦ (J.domRestrict x, x r)
  let join : (J → E) × E → (ℤ → E) := fun p i ↦ if h : i = r then p.2 else p.1 ⟨i, h⟩
  have hsplit_m : Measurable split := (Set.measurable_restrict J).prodMk (measurable_pi_apply r)
  have hjoin_m : Measurable join := Measurable.of_eval fun i ↦ by
    by_cases h : i = r
    · subst h; simp only [join, ↓reduceDIte]; fun_prop
    · simp only [join, h, ↓reduceDIte]; fun_prop
  have hsplit_mp : MeasurePreserving split P (Prest.prod (μ r)) := ⟨hsplit_m, by
    have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi μ (S := J) (T := {r})
      disjoint_compl_left).comp measurable_id (measurable_pi_apply (⟨r, rfl⟩ : ({r} : Set ℤ)))
    rw [hind.map_prod_eq_prod_map_map (Set.measurable_restrict _).aemeasurable
      (measurable_pi_apply r).aemeasurable, Measure.infinitePi_map_restrict',
      Measure.infinitePi_map_eval]⟩
  have hjoin_mp : MeasurePreserving join (Prest.prod (μ r)) P := ⟨hjoin_m, by
    have hjs : join ∘ split = id := by ext x i; by_cases h : i = r <;> simp [join, split, h]
    rw [← hsplit_mp.map_eq, Measure.map_map hjoin_m hsplit_m, hjs, Measure.map_id]⟩
  let mid : ((J → E) × E) × ((J → E) × E) → ((J → E) × E) × ((J → E) × E) :=
    fun p ↦ ((p.1.1, p.2.2), (p.2.1, p.1.2))
  have hmid_mp : MeasurePreserving mid ((Prest.prod (μ r)).prod (Prest.prod (μ r)))
      ((Prest.prod (μ r)).prod (Prest.prod (μ r))) := by
    rw [show mid = ((⇑MeasurableEquiv.prodAssoc.symm) ∘ Prod.map id (Prod.map id Prod.swap) ∘
        Prod.map id Prod.swap ∘ Prod.map id (⇑MeasurableEquiv.prodAssoc.symm) ∘
        ⇑MeasurableEquiv.prodAssoc) by ext ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ <;> rfl]
    exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (MeasureTheory.measurePreserving_prodAssoc Prest (μ r) (Prest.prod (μ r)))).comp
      (((MeasurePreserving.id Prest).prod ((MeasurePreserving.id (μ r)).prod
        (Measure.measurePreserving_swap (μ := μ r) (ν := Prest)))).comp
        (((MeasurePreserving.id Prest).prod
          (Measure.measurePreserving_swap (μ := (μ r).prod Prest) (ν := μ r))).comp
          (((MeasurePreserving.id Prest).prod (MeasurePreserving.symm MeasurableEquiv.prodAssoc
            (MeasureTheory.measurePreserving_prodAssoc (μ r) Prest (μ r)))).comp
            (MeasureTheory.measurePreserving_prodAssoc Prest (μ r) (Prest.prod (μ r))))))
  rw [show swapCoord (E := E) r = Prod.map join join ∘ mid ∘ Prod.map split split by
    ext ⟨x, y⟩ i <;> by_cases h : i = r <;> simp [swapCoord, mid, join, split, h]]
  exact (hjoin_mp.prod hjoin_mp).comp (hmid_mp.comp (hsplit_mp.prod hsplit_mp))

/-- `coupledCausalProcess G i k` has the same $L^m$ seminorm on the coupled product space as
`causalProcess G i` on `Measure.infinitePi μ`. -/
theorem eLpNorm_coupledCausalProcess_eq {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (μ : ℤ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (m : ℝ≥0∞) (i k : ℤ) :
    eLpNorm (coupledCausalProcess G i k) m ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) =
      eLpNorm (causalProcess G i) m (Measure.infinitePi μ) := by
  have hsm := (measurable_causalProcess hG i).aestronglyMeasurable (μ := Measure.infinitePi μ)
  by_cases hk : 0 ≤ k
  · rw [show coupledCausalProcess G i k = causalProcess G i ∘ (Prod.fst ∘ swapCoord (i - k)) by
      ext w; simp [hk, swapCoord]]
    exact eLpNorm_comp_measurePreserving hsm
      ((measurePreserving_fst (μ := Measure.infinitePi μ) (ν := Measure.infinitePi μ)).comp
        (measurePreserving_swapCoord μ (i - k)))
  · rw [show coupledCausalProcess G i k = causalProcess G i ∘ Prod.fst by ext w; simp [hk]]
    exact eLpNorm_comp_measurePreserving hsm
      (measurePreserving_fst (μ := Measure.infinitePi μ) (ν := Measure.infinitePi μ))

/-- Membership in $L^m$ transfers from `causalProcess G i` to `coupledCausalProcess G i k`. -/
theorem memLp_coupledCausalProcess {G : (ℕ → E) → ℝ} (hG : Measurable G)
    {μ : ℤ → Measure E} [∀ i, IsProbabilityMeasure (μ i)] {m : ℝ≥0∞} {i : ℤ}
    (hX : MemLp (causalProcess G i) m (Measure.infinitePi μ)) (k : ℤ) :
    MemLp (coupledCausalProcess G i k) m ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) := by
  change eLpNorm (coupledCausalProcess G i k) m _ < ∞
  rw [eLpNorm_coupledCausalProcess_eq hG μ m i k]; exact hX.eLpNorm_lt_top

/-- Real-valued $L^m$ triangle inequality for two $L^m$ functions ($1 \le m$). -/
theorem eLpNorm_toReal_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ≥0∞} (hm : 1 ≤ m) {U V : Ω → ℝ} (hU : MemLp U m P) (hV : MemLp V m P) :
    (eLpNorm (U + V) m P).toReal ≤ (eLpNorm U m P).toReal + (eLpNorm V m P).toReal :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hU.eLpNorm_ne_top, hV.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hm)).trans_eq (ENNReal.toReal_add hU.eLpNorm_ne_top hV.eLpNorm_ne_top)
/-- Real-valued $L^m$ triangle inequality for finite sums of $L^m$ functions ($1 \le m$). -/
theorem eLpNorm_toReal_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ≥0∞} (hm : 1 ≤ m) {s : Finset ι} {F : ι → Ω → ℝ} (hF : ∀ k ∈ s, MemLp (F k) m P) :
    (eLpNorm (∑ k ∈ s, F k) m P).toReal ≤ ∑ k ∈ s, (eLpNorm (F k) m P).toReal :=
  (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k hk ↦ (hF k hk).eLpNorm_ne_top)
    (eLpNorm_sum_le hm)).trans_eq (ENNReal.toReal_sum fun k hk ↦ (hF k hk).eLpNorm_ne_top)

/-- Triangle-inequality bound $\delta_{i, m}(G; k) \le 2 \|X_i\|_{L^m}$ for $1 \le m$. -/
theorem physDepCoeff_le_two_mul_eLpNorm {G : (ℕ → E) → ℝ} (hG : Measurable G)
    {μ : ℤ → Measure E} [∀ i, IsProbabilityMeasure (μ i)] {m : ℝ≥0∞} (hm : 1 ≤ m) {i : ℤ}
    (hX : MemLp (causalProcess G i) m (Measure.infinitePi μ)) (k : ℤ) :
    physDepCoeff G μ m i k ≤
      2 * (eLpNorm (causalProcess G i) m (Measure.infinitePi μ)).toReal := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ; set Q := P.prod P
  have h1 : MemLp (causalProcess G i ∘ Prod.fst) m Q :=
    hX.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
  have h2 : MemLp (coupledCausalProcess G i k) m Q := memLp_coupledCausalProcess hG hX k
  rw [physDepCoeff_def]
  refine ((ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (f := causalProcess G i ∘ Prod.fst) (g := coupledCausalProcess G i k)
      hm)).trans_eq (ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top)).trans_eq ?_
  rw [eLpNorm_comp_measurePreserving hX.aestronglyMeasurable
    (measurePreserving_fst (μ := P) (ν := P)), eLpNorm_coupledCausalProcess_eq hG μ m i k]; ring
/-- Uniform $L^m$ boundedness across `(i, j)` implies `BddAbove` of `physDepCoeff` at lag `k`. -/
theorem bddAbove_range_physDepCoeff_of_eLpNorm_le {ι : Type*} {g : ℤ → ι → (ℕ → E) → ℝ}
    {μ : ℤ → Measure E} [∀ i, IsProbabilityMeasure (μ i)] {m : ℝ≥0∞} (hm : 1 ≤ m)
    (hg : ∀ i j, Measurable (g i j)) {C : ℝ}
    (hbound : ∀ i j, MemLp (causalProcess (g i j) i) m (Measure.infinitePi μ) ∧
      (eLpNorm (causalProcess (g i j) i) m (Measure.infinitePi μ)).toReal ≤ C)
    (k : ℤ) : BddAbove (Set.range fun p : ℤ × ι ↦ physDepCoeff (g p.1 p.2) μ m p.1 k) :=
  ⟨2 * C, fun _ ⟨⟨i, j⟩, h⟩ ↦ h ▸ (physDepCoeff_le_two_mul_eLpNorm (hg i j) hm (hbound i j).1
    k).trans (mul_le_mul_of_nonneg_left (hbound i j).2 zero_le_two)⟩

/-- **Finite-lag conditional-expectation contraction.** For measurable `G`, `1 ≤ m`, and `1 ≤ s`,
$\|\mathbb{E}[X_i \mid \mathcal{F}_{i, s}] - \mathbb{E}[X_i \mid \mathcal{F}_{i, s - 1}]\|_{L^m}
\le \|X_i - X_i(s)\|_{L^m}$. -/
theorem eLpNorm_condExp_finiteLagSigma_sub_le_physDepCoeff {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)] {m : ℝ≥0∞} (hm : 1 ≤ m) (i : ℤ)
    {s : ℕ} (hs : 1 ≤ s) (hX_int : Integrable (causalProcess G i) (Measure.infinitePi μ)) :
    eLpNorm ((Measure.infinitePi μ)[causalProcess G i | finiteLagSigma E i s] -
        (Measure.infinitePi μ)[causalProcess G i | finiteLagSigma E i (s - 1)])
        m (Measure.infinitePi μ) ≤
      eLpNorm (fun w : (ℤ → E) × (ℤ → E) ↦ causalProcess G i w.1 - coupledCausalProcess G i (s : ℤ)
        w) m ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ; set Q := P.prod P
  set r : ℤ := i - (s : ℤ); have hr1 : i - ((s - 1 : ℕ) : ℤ) = r + 1 := by omega
  let X : (ℤ → E) → ℝ := causalProcess G i; let X₁ : (ℤ → E) × (ℤ → E) → ℝ := fun w ↦ X w.1
  let X₂ : (ℤ → E) × (ℤ → E) → ℝ := coupledCausalProcess G i (s : ℤ)
  let mf : ℕ → MeasurableSpace ((ℤ → E) × (ℤ → E)) :=
    fun k ↦ MeasurableSpace.comap Prod.fst (finiteLagSigma E i k)
  let mPast : Unit → MeasurableSpace (ℤ → E) :=
    fun _ ↦ TauCeti.Probability.blockSigma (fun t (x : ℤ → E) ↦ x t) (Set.Iio r)
  let mfut : Unit → MeasurableSpace ((ℤ → E) × (ℤ → E)) := fun _ ↦
    MeasurableSpace.comap Prod.fst (mPast ()) ⊔ MeasurableSpace.comap Prod.snd inferInstance
  have hswap := measurePreserving_swapCoord μ r
  have hX₂_eq : X₂ = fun w ↦ X₁ (swapCoord r w) := by ext w; simp [X₂, X₁, X, swapCoord, r]
  have hX₁_int : Integrable X₁ Q := hX_int.comp_fst P
  have hX₂_int : Integrable X₂ Q := hX₂_eq.symm ▸ hswap.integrable_comp_of_integrable hX₁_int
  have hmf_le : ∀ k : ℕ, mf k ≤ (inferInstance : MeasurableSpace ((ℤ → E) × (ℤ → E))) := fun k ↦
    (measurable_fst.mono le_rfl (finiteLagSigma_le E i k)).comap_le
  have hm₃_le : mfut () ≤ (inferInstance : MeasurableSpace ((ℤ → E) × (ℤ → E))) :=
    sup_le ((measurable_fst.mono le_rfl
      (TauCeti.Probability.blockSigma_le _ fun t _ ↦ measurable_pi_apply t)).comap_le)
      measurable_snd.comap_le
  have hsetInt_fst : ∀ (f : (ℤ → E) → ℝ) (A : Set (ℤ → E)),
      ∫ w in Prod.fst ⁻¹' A, f w.1 ∂Q = ∫ x in A, f x ∂P := fun f A ↦ by
    rw [show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (ℤ → E)) by ext ⟨x, y⟩; simp,
      show (fun w : (ℤ → E) × (ℤ → E) ↦ f w.1) = fun w ↦ f w.1 * (1 : ℝ) by ext w; simp,
      setIntegral_prod_mul (f := f) (g := fun _ : ℤ → E ↦ (1 : ℝ))]; simp
  have hcond_fst : Q[X₁ | mf s] =ᵐ[Q] fun w ↦ P[X | finiteLagSigma E i s] w.1 :=
    (ae_eq_condExp_of_forall_setIntegral_eq (hmf_le s) hX₁_int
      (fun _ _ _ ↦ (integrable_condExp.comp_fst P).integrableOn) (fun _ ⟨A, hA, hAs⟩ _ ↦ by
        subst hAs; rw [hsetInt_fst, hsetInt_fst]
        exact setIntegral_condExp (finiteLagSigma_le E i s) hX_int hA)
      (stronglyMeasurable_condExp.comp_measurable
        (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
  have hind₂₃ : Indep (mf s) (mfut ()) Q := by
    have hind_P : Indep (finiteLagSigma E i s) (mPast ()) P :=
      TauCeti.Probability.indep_blockSigma_of_disjoint
        (TauCeti.Probability.iIndepFun_eval_infinitePi μ) (fun t ↦ measurable_pi_apply t)
        (Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.1 ht2)
    let C : Set (Set ((ℤ → E) × (ℤ → E))) := {U | ∃ B D,
      MeasurableSet[mPast ()] B ∧ MeasurableSet D ∧ U = B ×ˢ D}
    have hm₃_gen : mfut () = MeasurableSpace.generateFrom C := le_antisymm (sup_le
      (fun _ ⟨B, hB, hU⟩ ↦ hU ▸ MeasurableSpace.measurableSet_generateFrom
        ⟨B, Set.univ, hB, MeasurableSet.univ, by ext ⟨x, y⟩; simp⟩)
      (fun _ ⟨D, hD, hU⟩ ↦ hU ▸ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, D, MeasurableSet.univ, hD, by ext ⟨x, y⟩; simp⟩))
      (MeasurableSpace.generateFrom_le fun _ ⟨B, D, hB, hD, hU⟩ ↦ hU ▸ by
        simpa [Set.prod_eq] using ((le_sup_left : MeasurableSpace.comap
          (Prod.fst : (ℤ → E) × (ℤ → E) → ℤ → E) (mPast ()) ≤ mfut ()) _ ⟨B, hB, rfl⟩).inter
          ((le_sup_right : MeasurableSpace.comap (Prod.snd : (ℤ → E) × (ℤ → E) → ℤ → E)
            inferInstance ≤ mfut ()) _ ⟨D, hD, rfl⟩))
    refine IndepSets.indep (hmf_le s) hm₃_le (p1 := {U | MeasurableSet[mf s] U})
      (fun _ hU _ hV _ ↦ MeasurableSet.inter (m := mf s) hU hV)
      (by rintro _ ⟨B₁, D₁, hB₁, hD₁, rfl⟩ _ ⟨B₂, D₂, hB₂, hD₂, rfl⟩ _
          exact ⟨B₁ ∩ B₂, D₁ ∩ D₂, hB₁.inter hB₂, hD₁.inter hD₂, Set.prod_inter_prod⟩)
      (@MeasurableSpace.generateFrom_measurableSet _ (mf s)).symm hm₃_gen ?_
    rw [IndepSets_iff]; rintro _ _ ⟨A, hA, rfl⟩ ⟨B, D, hB, hD, rfl⟩
    rw [show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (ℤ → E)) by ext ⟨x, y⟩; simp,
      Set.prod_inter_prod, Set.univ_inter, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one, ← mul_assoc, (Indep_iff _ _ P).mp hind_P A B hA hB]
  have hX₂_meas : StronglyMeasurable[mf (s - 1) ⊔ mfut ()] X₂ := by
    rw [show X₂ = fun w ↦ G (fun k : ℕ ↦ Function.update w.1 r (w.2 r) (i - (k : ℤ))) by
      ext w; simp [X₂, causalProcess_apply, r]]
    refine (hG.comp ((@measurable_pi_iff ((ℤ → E) × (ℤ → E)) ℕ (fun _ ↦ E)
        (mf (s - 1) ⊔ mfut ()) _ _).mpr fun k ↦ ?_)).stronglyMeasurable
    by_cases hkr : i - (k : ℤ) = r
    · rw [show (fun w : (ℤ → E) × (ℤ → E) ↦ Function.update w.1 r (w.2 r) (i - (k : ℤ))) =
          fun w ↦ w.2 r by ext w; rw [hkr, Function.update_self]]
      exact ((measurable_pi_apply r : Measurable fun x : ℤ → E ↦ x r).comp
        (Measurable.of_comap_le le_rfl)).mono (le_sup_right.trans le_sup_right) le_rfl
    · rw [show (fun w : (ℤ → E) × (ℤ → E) ↦ Function.update w.1 r (w.2 r) (i - (k : ℤ))) =
          fun w ↦ w.1 (i - (k : ℤ)) by ext w; exact Function.update_of_ne hkr _ _]
      rcases lt_or_gt_of_ne hkr with hlt | hgt
      · exact ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun t (x : ℤ → E) ↦ x t)
            (S := Set.Iio r) hlt).comp (Measurable.of_comap_le le_rfl)).mono
          (le_sup_left.trans le_sup_right) le_rfl
      · exact ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun t (x : ℤ → E) ↦ x t)
            (S := Set.Icc (i - ((s - 1 : ℕ) : ℤ)) i) (by rw [hr1]; exact ⟨by omega, by omega⟩)).comp
          (Measurable.of_comap_le le_rfl)).mono le_sup_left le_rfl
  have hcond_X₂_m₁ : Q[X₂ | mf (s - 1)] =ᵐ[Q] fun w ↦ P[X | finiteLagSigma E i (s - 1)] w.1 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (hmf_le (s - 1)) hX₂_int
      (fun _ _ _ ↦ (integrable_condExp.comp_fst P).integrableOn) ?_
      (stronglyMeasurable_condExp.comp_measurable
        (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
    rintro _ ⟨A, hA, rfl⟩ _
    have hA_fix : swapCoord r ⁻¹' (Prod.fst ⁻¹' A) = Prod.fst ⁻¹' A := by
      rw [finiteLagSigma_def, TauCeti.Probability.blockSigma_eq_comap_restrict] at hA
      rcases hA with ⟨B, _, rfl⟩; ext ⟨x, y⟩; simp only [Set.mem_preimage, swapCoord]
      rw [show (fun t : {u : ℤ // u ∈ Set.Icc (i - ((s - 1 : ℕ) : ℤ)) i} ↦
            Function.update x r (y r) t.1) = fun t ↦ x t.1 by
        ext ⟨t, ht⟩; dsimp only; have ht1 : r + 1 ≤ t := hr1 ▸ ht.1
        exact Function.update_of_ne (by omega) _ _]
    have hX₂_setInt : ∫ w in Prod.fst ⁻¹' A, X₂ w ∂Q = ∫ w in Prod.fst ⁻¹' A, X₁ w ∂Q := by
      rw [show ∫ w in Prod.fst ⁻¹' A, X₂ w ∂Q = ∫ w in swapCoord r ⁻¹' (Prod.fst ⁻¹' A),
        X₁ (swapCoord r w) ∂Q by rw [hA_fix, hX₂_eq]]
      exact hswap.setIntegral_preimage_emb (measurableEmbedding_swapCoord r) X₁ _
    rw [hX₂_setInt, hsetInt_fst, hsetInt_fst]
    exact setIntegral_condExp (finiteLagSigma_le E i (s - 1)) hX_int hA
  have hcond_diff : Q[X₁ - X₂ | mf s] =ᵐ[Q]
      fun w ↦ P[X | finiteLagSigma E i s] w.1 - P[X | finiteLagSigma E i (s - 1)] w.1 := by
    have hcond_X₂ := (hind₂₃.condExp_eq_of_le_of_stronglyMeasurable_sup
      (MeasurableSpace.comap_mono (finiteLagSigma_mono E i (Nat.sub_le s 1))) (hmf_le s) hm₃_le
      hX₂_meas hX₂_int).trans hcond_X₂_m₁
    filter_upwards [condExp_sub hX₁_int hX₂_int (mf s), hcond_fst, hcond_X₂] with w h0 h1 h2
    simp only [Pi.sub_apply, h0, h1, h2]
  calc eLpNorm (P[X | finiteLagSigma E i s] - P[X | finiteLagSigma E i (s - 1)]) m P
      = eLpNorm (Q[X₁ - X₂ | mf s]) m Q := by
        rw [eLpNorm_congr_ae hcond_diff]
        exact (eLpNorm_comp_measurePreserving
          (((stronglyMeasurable_condExp.mono (finiteLagSigma_le E i s)).sub
            (stronglyMeasurable_condExp.mono (finiteLagSigma_le E i (s - 1)))).aestronglyMeasurable)
          (measurePreserving_fst (μ := P) (ν := P))).symm
    _ ≤ eLpNorm (X₁ - X₂) m Q := eLpNorm_condExp_le_eLpNorm (X₁ - X₂) hm

/-- **Upward $L^m$ convergence of finite-lag conditional expectations.** -/
theorem tendsto_eLpNorm_condExp_finiteLagSigma {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)] {m : ℝ≥0∞} (hm1 : 1 ≤ m) (hmtop : m ≠ ∞)
    (i : ℤ) (hX : MemLp (causalProcess G i) m (Measure.infinitePi μ)) :
    Tendsto (fun s : ℕ ↦ eLpNorm ((Measure.infinitePi μ)[causalProcess G i | finiteLagSigma E i s] -
      causalProcess G i) m (Measure.infinitePi μ)) atTop (𝓝 0) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → E)) :=
    { seq := finiteLagSigma E i, mono' := finiteLagSigma_mono E i, le' := finiteLagSigma_le E i }
  have htop : (Measure.infinitePi μ)[causalProcess G i | ⨆ s : ℕ, ℱ s] = causalProcess G i := by
    rw [show (⨆ s : ℕ, ℱ s) = innovationFiltration E i from
      iSup_finiteLagSigma_eq_innovationFiltration E i]
    exact condExp_of_stronglyMeasurable (innovationFiltration_le E i)
      (measurable_innovationFiltration_causalProcess hG i).stronglyMeasurable (hX.integrable hm1)
  simpa only [ℱ, htop] using hX.tendsto_eLpNorm_condExp (ℱ := ℱ) hmtop

/-- Single-variable $L^m$ tail approximation bound:
$\|X_i - \mathbb{E}[X_i \mid \mathcal{F}_{i, s}]\|_{L^m} \le \sum_{k = 0}^\infty \delta(s + 1 + k)$.
-/
theorem eLpNorm_causalProcess_sub_condExp_le {G : (ℕ → E) → ℝ} (hG : Measurable G)
    (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)] {m : ℝ≥0∞} (hm1 : 1 ≤ m) (hmtop : m ≠ ∞)
    (i : ℤ) (s : ℕ) (hX : MemLp (causalProcess G i) m (Measure.infinitePi μ))
    {δ : ℕ → ℝ} (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable (fun k : ℕ ↦ δ (s + 1 + k)))
    (hδ_bound : ∀ k : ℕ, physDepCoeff G μ m i ((s + 1 + k : ℕ) : ℤ) ≤ δ (s + 1 + k)) :
    (eLpNorm (causalProcess G i -
        (Measure.infinitePi μ)[causalProcess G i | finiteLagSigma E i s])
        m (Measure.infinitePi μ)).toReal ≤ ∑' k : ℕ, δ (s + 1 + k) := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ; let X := causalProcess G i
  let W : ℕ → (ℤ → E) → ℝ := fun r ↦ P[X | finiteLagSigma E i r]
  have hW_mem : ∀ r : ℕ, MemLp (W r) m P := fun r ↦ hX.condExp hm1
  have hN_le : ∀ N : ℕ, (eLpNorm (W (N + s) - W s) m P).toReal ≤
      ∑ k ∈ Finset.range N, δ (s + 1 + k) := fun N ↦ by
    rw [show W (N + s) - W s = ∑ k ∈ Finset.range N, (W (s + 1 + k) - W (s + k)) by
      ext ω; simp only [Pi.sub_apply, Finset.sum_apply]
      have hsub := (Finset.sum_range_sub (fun k ↦ W (s + k) ω) N).symm
      rw [add_zero, add_comm s N] at hsub
      exact hsub.trans (Finset.sum_congr rfl fun k _ ↦ by congr 2; omega)]
    refine (eLpNorm_toReal_sum_le hm1 fun k _ ↦ (hW_mem _).sub (hW_mem _)).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)
    have hcon := eLpNorm_condExp_finiteLagSigma_sub_le_physDepCoeff hG μ hm1 i
      (s := s + 1 + k) (by omega) (hX.integrable hm1)
    rw [show s + 1 + k - 1 = s + k by omega] at hcon
    exact (ENNReal.toReal_mono (((hX.comp_measurePreserving (measurePreserving_fst (μ := P)
      (ν := P))).sub (memLp_coupledCausalProcess hG hX _)).eLpNorm_ne_top) hcon).trans
      (physDepCoeff_def G μ m i ((s + 1 + k : ℕ) : ℤ) ▸ hδ_bound k)
  have hlim_sub : Tendsto (fun N : ℕ ↦ (eLpNorm (W (N + s) - X) m P).toReal) atTop (𝓝 0) := by
    have h1 := (tendsto_eLpNorm_condExp_finiteLagSigma hG μ hm1 hmtop i hX).comp
      (tendsto_add_atTop_nat s)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine ge_of_tendsto' (by simpa only [zero_add] using hlim_sub.add_const _) fun N ↦ ?_
  have hle1 := eLpNorm_toReal_add_le hm1 (hX.sub (hW_mem (N + s))) ((hW_mem (N + s)).sub (hW_mem s))
  rw [show (X - W (N + s)) + (W (N + s) - W s) = X - W s by ext ω; simp,
    eLpNorm_sub_comm (f := X) (g := W (N + s))] at hle1
  have hle2 := (hN_le N).trans (hδ_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hδ_nn _)
  linarith

end ContractionAndConvergence

/-! ### Non-asymptotic Burkholder–Davis–Gundy moment bounds and covariance decay -/

section NonAsymptoticBDG

/-- Cauchy–Schwarz / Hölder $L^m \times L^m \to L^{m / 2}$ product bound for any $m > 0$:
`U * V` belongs to $L^{m / 2}(P)$ with $\|U V\|_{L^{m / 2}} \le \|U\|_{L^m} \|V\|_{L^m}$. -/
theorem eLpNorm_mul_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℝ} (hm : 0 < m)
    {U V : Ω → ℝ} (hU : MemLp U (ENNReal.ofReal m) P) (hV : MemLp V (ENNReal.ofReal m) P) :
    MemLp (fun ω ↦ U ω * V ω) (ENNReal.ofReal (m / 2)) P ∧
      (eLpNorm (fun ω ↦ U ω * V ω) (ENNReal.ofReal (m / 2)) P).toReal ≤
        (eLpNorm U (ENNReal.ofReal m) P).toReal * (eLpNorm V (ENNReal.ofReal m) P).toReal := by
  have hm2 : 0 < m / 2 := half_pos hm
  have hp0 : ENNReal.ofReal m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hm
  have hp20 : ENNReal.ofReal (m / 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hm2
  have hsm : AEStronglyMeasurable (fun ω ↦ U ω * V ω) P :=
    hU.aestronglyMeasurable.mul hV.aestronglyMeasurable
  have hholder : ∫⁻ ω, ‖U ω * V ω‖ₑ ^ (m / 2) ∂P ≤
      (∫⁻ ω, ‖U ω‖ₑ ^ m ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, ‖V ω‖ₑ ^ m ∂P) ^ (1 / 2 : ℝ) := by
    rw [show (fun ω ↦ ‖U ω * V ω‖ₑ ^ (m / 2)) = fun ω ↦ ‖U ω‖ₑ ^ (m / 2) * ‖V ω‖ₑ ^ (m / 2) by
      ext ω; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hm2.le]]
    have hpow (f : Ω → ℝ) : (fun ω ↦ (‖f ω‖ₑ ^ (m / 2)) ^ (2 : ℝ)) = fun ω ↦ ‖f ω‖ₑ ^ m := by
      ext ω; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
    simpa only [Pi.mul_apply, hpow] using ENNReal.lintegral_mul_le_Lp_mul_Lq P
      Real.HolderConjugate.two_two (hU.aestronglyMeasurable.eNorm.pow_const (m / 2))
      (hV.aestronglyMeasurable.eNorm.pow_const (m / 2))
  have heLp_le : eLpNorm (fun ω ↦ U ω * V ω) (ENNReal.ofReal (m / 2)) P ≤
      eLpNorm U (ENNReal.ofReal m) P * eLpNorm V (ENNReal.ofReal m) P := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp20 ENNReal.ofReal_ne_top hsm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hU.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hV.aestronglyMeasurable,
      ENNReal.toReal_ofReal hm2.le, ENNReal.toReal_ofReal hm.le]
    refine (ENNReal.rpow_le_rpow hholder (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (1 / (m / 2)) = 1 / m by field_simp [hm.ne']]
  exact ⟨lt_of_le_of_lt heLp_le (ENNReal.mul_lt_top hU.eLpNorm_lt_top hV.eLpNorm_lt_top),
    (ENNReal.toReal_mono (ENNReal.mul_ne_top hU.eLpNorm_ne_top hV.eLpNorm_ne_top)
      heLp_le).trans_eq ENNReal.toReal_mul⟩

/-- For $q > 0$ and $f \in L^q(P)$, $|f|^q$ is integrable and $\int |f|^q \, dP = \|f\|_{L^q}^q$. -/
theorem integral_rpow_eq_eLpNorm_toReal_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq : 0 < q) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal q) P) :
    Integrable (fun ω ↦ |f ω| ^ q) P ∧
      ∫ ω, |f ω| ^ q ∂P = ((eLpNorm f (ENNReal.ofReal q) P).toReal) ^ q := by
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hint := (integrable_norm_rpow_iff hf.aestronglyMeasurable hq0 ENNReal.ofReal_ne_top).mpr hf
  have heq := hf.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq.le] at hint heq
  refine ⟨by simpa only [Real.norm_eq_abs] using hint, ?_⟩
  have hnn : 0 ≤ ∫ ω, |f ω| ^ q ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have htoReal : (eLpNorm f (ENNReal.ofReal q) P).toReal = (∫ ω, |f ω| ^ q ∂P) ^ (1 / q) := by
    rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _)]; simp only [Real.norm_eq_abs, one_div]
  rw [htoReal, ← Real.rpow_mul hnn, one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma eLpNorm_martingale_le_bdg_sqrt_sum_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM0 : ∀ ω, M 0 ω = 0) {m : ℝ} (hm : 2 ≤ m) (n : ℕ)
    (hd : ∀ k ∈ Finset.range n, MemLp (fun ω ↦ M (k + 1) ω - M k ω) (ENNReal.ofReal m) P) :
    (eLpNorm (M n) (ENNReal.ofReal m) P).toReal ≤ (discreteBdgConst m) ^ (1 / m) * Real.sqrt
      (∑ k ∈ Finset.range n, ((eLpNorm (fun ω ↦ M (k + 1) ω - M k ω) (ENNReal.ofReal m)
        P).toReal) ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hofReal_m2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m / 2)
  have hsq (k : ℕ) (hk : k ∈ Finset.range n) :
      MemLp (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) (ENNReal.ofReal (m / 2)) P ∧
      (eLpNorm (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) (ENNReal.ofReal (m / 2)) P).toReal ≤
        ((eLpNorm (fun ω ↦ M (k + 1) ω - M k ω) (ENNReal.ofReal m) P).toReal) ^ 2 := by
    simpa only [← sq] using eLpNorm_mul_half_le hm0 (hd k hk) (hd k hk)
  have hM_mem : MemLp (M n) (ENNReal.ofReal m) P := by
    rw [show M n = ∑ k ∈ Finset.range n, fun ω ↦ M (k + 1) ω - M k ω by
      ext ω; simp only [Finset.sum_apply, Finset.sum_range_sub (fun k ↦ M k ω) n, hM0 ω, sub_zero]]
    exact memLp_finsetSum' (Finset.range n) hd
  have hqv_eq : quadraticVariation M n =
      ∑ k ∈ Finset.range n, fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 := by
    ext ω; simp only [quadraticVariation_def, Finset.sum_apply, Real.norm_eq_abs, sq_abs]
  have hqv_mem : MemLp (quadraticVariation M n) (ENNReal.ofReal (m / 2)) P := by
    rw [hqv_eq]; exact memLp_finsetSum' (Finset.range n) fun k hk ↦ (hsq k hk).1
  set Ssq : ℝ := ∑ k ∈ Finset.range n,
    ((eLpNorm (fun ω ↦ M (k + 1) ω - M k ω) (ENNReal.ofReal m) P).toReal) ^ 2
  have hqv_le : (eLpNorm (quadraticVariation M n) (ENNReal.ofReal (m / 2)) P).toReal ≤ Ssq := by
    rw [hqv_eq]; exact (eLpNorm_toReal_sum_le hofReal_m2 fun k hk ↦ (hsq k hk).1).trans
      (Finset.sum_le_sum fun k hk ↦ (hsq k hk).2)
  have hqv_int := integral_rpow_eq_eLpNorm_toReal_rpow (by linarith : 0 < m / 2) hqv_mem
  rw [show (fun ω ↦ |quadraticVariation M n ω| ^ (m / 2)) =
    fun ω ↦ quadraticVariation M n ω ^ (m / 2) by
    ext ω; rw [abs_of_nonneg (quadraticVariation_nonneg M n ω)]] at hqv_int
  have hpow_le : ((eLpNorm (M n) (ENNReal.ofReal m) P).toReal) ^ m ≤
      discreteBdgConst m * Ssq ^ (m / 2) := by
    rw [← (integral_rpow_eq_eLpNorm_toReal_rpow hm0 hM_mem).2]
    refine (hM.integral_abs_rpow_le_quadraticVariation (.of_forall hM0) (by linarith) n
      hqv_int.1).trans ?_; rw [hqv_int.2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hqv_le (by linarith)) (discreteBdgConst_pos m).le
  have hSsq_nn : 0 ≤ Ssq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1m := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg m) hpow_le
    (show 0 ≤ 1 / m by positivity)
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hm0.ne', Real.rpow_one,
    Real.mul_rpow (discreteBdgConst_pos m).le (Real.rpow_nonneg hSsq_nn _),
    ← Real.rpow_mul hSsq_nn, show m / 2 * (1 / m) = 1 / 2 by field_simp [hm0.ne'],
    ← Real.sqrt_eq_rpow] at h1m

variable {E : Type*} [MeasurableSpace E]

private lemma eLpNorm_sum_blockMartingale_le (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)]
    {S : Finset ℤ} {m : ℝ} (hm : 2 ≤ m) (offset : ℤ) (D : ℤ → (ℤ → E) → ℝ) (a : ℤ → ℝ)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hD_meas : ∀ i ∈ S, StronglyMeasurable[TauCeti.Probability.blockSigma
      (fun t (x : ℤ → E) ↦ x t) (Set.Ici (i - offset))] (D i))
    (hD_mem : ∀ i ∈ S, MemLp (D i) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (hD_zero : ∀ i ∈ S, (Measure.infinitePi μ)[D i | TauCeti.Probability.blockSigma
      (fun t (x : ℤ → E) ↦ x t) (Set.Ici (i - offset + 1))] =ᵐ[Measure.infinitePi μ] 0)
    (hD_le : ∀ i ∈ S, (eLpNorm (D i) (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤ B) :
    (eLpNorm (∑ i ∈ S, fun ω ↦ a i * D i ω) (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) * B := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [Real.sqrt_zero]
  set n : ℕ := S.card; have hn_pos : 0 < n := Finset.card_pos.mpr hSne
  let emb : Fin n ↪o ℤ := S.orderEmbOfFin rfl; let idx : Fin n → ℤ := fun k ↦ emb k.rev
  have hidx_mem : ∀ k : Fin n, idx k ∈ S := fun k ↦ Finset.orderEmbOfFin_mem S rfl k.rev
  have hidx_anti : ∀ k₁ k₂ : Fin n, k₁ < k₂ → idx k₂ < idx k₁ := fun _ _ h ↦
    emb.strictMono (Fin.rev_lt_rev.mpr h)
  have hsum_idx : ∀ f : ℤ → ℝ, ∑ k : Fin n, f (idx k) = ∑ i ∈ S, f i := fun f ↦
    Finset.sum_bij (fun (k : Fin n) _ ↦ idx k) (fun k _ ↦ hidx_mem k)
      (fun _ _ _ _ h ↦ Fin.rev_injective (emb.injective h)) (fun i hi ↦ by
        obtain ⟨k, rfl⟩ : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
        exact ⟨k.rev, Finset.mem_univ _, by simp [idx]⟩) (fun _ _ ↦ rfl)
  let c : ℕ → ℤ := fun k ↦ if h : k < n then idx ⟨k, h⟩ - offset + 1
    else idx ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ - offset
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [c]; by_cases h1 : k + 1 < n
    · have h0 : k < n := Nat.lt_of_succ_lt h1; rw [dite_eq_left h1, dite_eq_left h0]
      have := hidx_anti ⟨k, h0⟩ ⟨k + 1, h1⟩ (by simp [Fin.lt_def]); omega
    · by_cases h0 : k < n
      · rw [dite_eq_right h1, dite_eq_left h0]
        rw [show (⟨k, h0⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ from
          Fin.ext (show k = n - 1 by omega)]; omega
      · rw [dite_eq_right h1, dite_eq_right h0]
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → E)) :=
    { seq := fun k ↦ TauCeti.Probability.blockSigma (fun t (x : ℤ → E) ↦ x t) (Set.Ici (c k))
      mono' := fun _ _ h ↦ TauCeti.Probability.blockSigma_mono (Set.Ici_subset_Ici.mpr (hc_anti h))
      le' := fun _ ↦ TauCeti.Probability.blockSigma_le _ fun t _ ↦ measurable_pi_apply t }
  let d : ℕ → (ℤ → E) → ℝ := fun k ω ↦ if h : k < n then a (idx ⟨k, h⟩) * D (idx ⟨k, h⟩) ω else 0
  have hd_meas : ∀ k : ℕ, StronglyMeasurable[𝒢 (k + 1)] (d k) := fun k ↦ by
    by_cases hk : k < n
    · rw [show d k = fun ω ↦ a (idx ⟨k, hk⟩) * D (idx ⟨k, hk⟩) ω by ext ω; simp [d, hk]]
      have hcle : c (k + 1) ≤ idx ⟨k, hk⟩ - offset := by
        dsimp only [c]; by_cases h1 : k + 1 < n
        · rw [dite_eq_left h1]; have := hidx_anti ⟨k, hk⟩ ⟨k + 1, h1⟩ (by simp [Fin.lt_def]); omega
        · rw [dite_eq_right h1, show (⟨k, hk⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
            from Fin.ext (show k = n - 1 by omega)]
      exact ((hD_meas _ (hidx_mem ⟨k, hk⟩)).mono
        (TauCeti.Probability.blockSigma_mono (Set.Ici_subset_Ici.mpr hcle))).const_mul _
    · rw [show d k = 0 by ext ω; simp [d, hk]]; exact stronglyMeasurable_const
  have hd_memLp : ∀ k : ℕ, MemLp (d k) (ENNReal.ofReal m) P := fun k ↦ by
    by_cases hk : k < n
    · rw [show d k = fun ω ↦ a (idx ⟨k, hk⟩) * D (idx ⟨k, hk⟩) ω by ext ω; simp [d, hk]]
      exact (hD_mem _ (hidx_mem ⟨k, hk⟩)).const_mul _
    · rw [show d k = 0 by ext ω; simp [d, hk]]; exact MemLp.zero
  have hd_zero : ∀ k : ℕ, P[d k | 𝒢 k] =ᵐ[P] 0 := fun k ↦ by
    by_cases hk : k < n
    · rw [show d k = a (idx ⟨k, hk⟩) • D (idx ⟨k, hk⟩) by ext ω; simp [d, hk, smul_eq_mul]]
      have h𝒢k : 𝒢 k = TauCeti.Probability.blockSigma (fun t (x : ℤ → E) ↦ x t)
          (Set.Ici (idx ⟨k, hk⟩ - offset + 1)) := by
        change TauCeti.Probability.blockSigma _ (Set.Ici (c k)) = _; simp [c, hk]
      filter_upwards [condExp_smul (a (idx ⟨k, hk⟩)) (D (idx ⟨k, hk⟩)) (𝒢 k),
        h𝒢k ▸ hD_zero _ (hidx_mem ⟨k, hk⟩)] with ω h1 h2
      simp only [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply, mul_zero]
    · rw [show d k = 0 by ext ω; simp [d, hk], condExp_zero]
  let M : ℕ → (ℤ → E) → ℝ := fun r ω ↦ ∑ k ∈ Finset.range r, d k ω
  have hM : Martingale M 𝒢 P := martingale_of_condExp_sub_eq_zero_nat
    (fun r ↦ Finset.stronglyMeasurable_fun_sum (Finset.range r) fun k hk ↦
      (hd_meas k).mono (𝒢.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
    (fun r ↦ integrable_finsetSum (Finset.range r) fun k _ ↦ (hd_memLp k).integrable hm1)
    fun r ↦ by
      rw [show M (r + 1) - M r = d r by ext ω; simp [M, Finset.sum_range_succ]]; exact hd_zero r
  have hbdg := eLpNorm_martingale_le_bdg_sqrt_sum_sq hM (fun ω ↦ by simp [M]) hm n fun k _ ↦ by
    rw [show (fun ω ↦ M (k + 1) ω - M k ω) = d k by ext ω; simp [M, Finset.sum_range_succ]]
    exact hd_memLp k
  have hMn_eq : M n = ∑ i ∈ S, fun ω ↦ a i * D i ω := by
    ext ω; simp only [M, Finset.sum_apply]; rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ k : Fin n, d k.1 ω = ∑ k : Fin n, a (idx k) * D (idx k) ω :=
      Finset.sum_congr rfl fun k _ ↦ by simp [d, k.isLt]
    rw [h1, hsum_idx fun i ↦ a i * D i ω]
  have hsum_sq_le : ∑ k ∈ Finset.range n,
      ((eLpNorm (fun ω ↦ M (k + 1) ω - M k ω) (ENNReal.ofReal m) P).toReal) ^ 2 ≤
      (∑ i ∈ S, (a i) ^ 2) * B ^ 2 := by
    rw [← hsum_idx (fun i ↦ (a i) ^ 2), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show (fun ω ↦ M (k.1 + 1) ω - M k.1 ω) = a (idx k) • D (idx k) by
      ext ω; simp [M, Finset.sum_range_succ, d, k.isLt, smul_eq_mul]]
    have hsmul : (eLpNorm (a (idx k) • D (idx k)) (ENNReal.ofReal m) P).toReal ≤
        |a (idx k)| * B := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hD_le _ (hidx_mem k)) (abs_nonneg _)
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hsmul 2).trans_eq (by rw [mul_pow, sq_abs])
  rw [← hMn_eq]
  exact hbdg.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_sq_le)
    (Real.rpow_nonneg (discreteBdgConst_pos m).le _)).trans_eq (by
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hB_nn, mul_assoc]))

private lemma eLpNorm_sum_condExp_diff_slice_le (μ : ℤ → Measure E)
    [∀ r, IsProbabilityMeasure (μ r)] {g : ℤ → (ℕ → E) → ℝ} {S : Finset ℤ}
    (hg : ∀ i ∈ S, Measurable (g i)) {m : ℝ} (hm : 2 ≤ m)
    (hmem : ∀ i ∈ S, MemLp (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (a : ℤ → ℝ) {s : ℕ} (hs : 1 ≤ s) {δs : ℝ} (hδs_nn : 0 ≤ δs)
    (hδs : ∀ i ∈ S, physDepCoeff (g i) μ (ENNReal.ofReal m) i (s : ℤ) ≤ δs) :
    (eLpNorm (∑ i ∈ S, fun ω ↦ a i *
        ((Measure.infinitePi μ)[causalProcess (g i) i | finiteLagSigma E i s] ω -
         (Measure.infinitePi μ)[causalProcess (g i) i | finiteLagSigma E i (s - 1)] ω))
        (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) * δs := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  refine eLpNorm_sum_blockMartingale_le μ hm (s : ℤ)
    (fun i ↦ P[causalProcess (g i) i | finiteLagSigma E i s] -
      P[causalProcess (g i) i | finiteLagSigma E i (s - 1)]) a hδs_nn
    (fun i _ ↦ (stronglyMeasurable_condExp.sub
      (stronglyMeasurable_condExp.mono (finiteLagSigma_mono E i (Nat.sub_le s 1)))).mono
      (TauCeti.Probability.blockSigma_mono fun _ ht ↦ ht.1))
    (fun i hi ↦ ((hmem i hi).condExp hm1).sub ((hmem i hi).condExp hm1)) (fun i _ ↦ ?_)
    (fun i hi ↦ ?_)
  · let mb : Bool → MeasurableSpace (ℤ → E) := fun b ↦
      if b then TauCeti.Probability.blockSigma (fun t (x : ℤ → E) ↦ x t) (Set.Ici (i - (s : ℤ) + 1))
      else TauCeti.Probability.blockSigma (fun t (x : ℤ → E) ↦ x t) (Set.Iic (i - (s : ℤ)))
    have hm₁₂ : finiteLagSigma E i (s - 1) ≤ mb true := TauCeti.Probability.blockSigma_mono
      fun t ht ↦ by simp only [Set.mem_Icc] at ht; simp only [Set.mem_Ici]; omega
    have hm₂_le : mb true ≤ (inferInstance : MeasurableSpace (ℤ → E)) :=
      TauCeti.Probability.blockSigma_le _ fun t _ ↦ measurable_pi_apply t
    have hind : Indep (mb true) (mb false) P :=
      TauCeti.Probability.indep_blockSigma_of_disjoint
        (TauCeti.Probability.iIndepFun_eval_infinitePi μ) (fun t ↦ measurable_pi_apply t)
        (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
          simp only [Set.mem_Ici] at ht1; simp only [Set.mem_Iic] at ht2; omega)
    have hle_sup : finiteLagSigma E i s ≤ finiteLagSigma E i (s - 1) ⊔ mb false := by
      rw [finiteLagSigma_def, TauCeti.Probability.blockSigma_le_iff]; intro t ht
      simp only [Set.mem_Icc] at ht; by_cases htr : t ≤ i - (s : ℤ)
      · exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun u (x : ℤ → E) ↦ x u)
          (S := Set.Iic (i - (s : ℤ))) htr).mono le_sup_right le_rfl
      · exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun u (x : ℤ → E) ↦ x u)
          (S := Set.Icc (i - ((s - 1 : ℕ) : ℤ)) i) ⟨by omega, ht.2⟩).mono le_sup_left le_rfl
    have hW1 : P[P[causalProcess (g i) i | finiteLagSigma E i s] | mb true] =ᵐ[P]
        P[causalProcess (g i) i | finiteLagSigma E i (s - 1)] :=
      (hind.condExp_eq_of_le_of_stronglyMeasurable_sup hm₁₂ hm₂_le
        (TauCeti.Probability.blockSigma_le _ fun t _ ↦ measurable_pi_apply t)
        (stronglyMeasurable_condExp.mono hle_sup) integrable_condExp).trans
        (condExp_condExp_of_le (finiteLagSigma_mono E i (Nat.sub_le s 1)) (finiteLagSigma_le E i s))
    have hW2 : P[P[causalProcess (g i) i | finiteLagSigma E i (s - 1)] | mb true] =
        P[causalProcess (g i) i | finiteLagSigma E i (s - 1)] :=
      condExp_of_stronglyMeasurable hm₂_le (stronglyMeasurable_condExp.mono hm₁₂) integrable_condExp
    filter_upwards [condExp_sub (integrable_condExp (m := finiteLagSigma E i s) (μ := P)
      (f := causalProcess (g i) i)) (integrable_condExp (m := finiteLagSigma E i (s - 1)) (μ := P)
      (f := causalProcess (g i) i)) (mb true), hW1] with ω h1 h2
    change P[P[causalProcess (g i) i | finiteLagSigma E i s] -
      P[causalProcess (g i) i | finiteLagSigma E i (s - 1)] | mb true] ω = 0
    rw [h1, Pi.sub_apply, h2, hW2, sub_self]
  · have hcon := eLpNorm_condExp_finiteLagSigma_sub_le_physDepCoeff (hg i hi) μ hm1 i hs
      ((hmem i hi).integrable hm1)
    exact (ENNReal.toReal_mono ((((hmem i hi).comp_measurePreserving (measurePreserving_fst (μ := P)
      (ν := P))).sub (memLp_coupledCausalProcess (hg i hi) (hmem i hi) _)).eLpNorm_ne_top)
      hcon).trans (physDepCoeff_def (g i) μ (ENNReal.ofReal m) i (s : ℤ) ▸ hδs i hi)

private lemma eLpNorm_sum_condExp_zero_slice_le (μ : ℤ → Measure E)
    [∀ r, IsProbabilityMeasure (μ r)] {g : ℤ → (ℕ → E) → ℝ} {S : Finset ℤ} {m : ℝ} (hm : 2 ≤ m)
    (hmem : ∀ i ∈ S, MemLp (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (hmean : ∀ i ∈ S, ∫ ω, causalProcess (g i) i ω ∂Measure.infinitePi μ = 0)
    (a : ℤ → ℝ) {Mbound : ℝ} (hM_nn : 0 ≤ Mbound)
    (hM_bound : ∀ i ∈ S, (eLpNorm (causalProcess (g i) i) (ENNReal.ofReal m)
      (Measure.infinitePi μ)).toReal ≤ Mbound) :
    (eLpNorm (∑ i ∈ S, fun ω ↦ a i *
        (Measure.infinitePi μ)[causalProcess (g i) i | finiteLagSigma E i 0] ω)
        (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) * Mbound := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  refine eLpNorm_sum_blockMartingale_le μ hm 0
    (fun i ↦ P[causalProcess (g i) i | finiteLagSigma E i 0]) a hM_nn
    (fun i _ ↦ stronglyMeasurable_condExp.mono (TauCeti.Probability.blockSigma_mono fun _ ht ↦ by
      simp only [Set.mem_Icc, Nat.cast_zero, sub_zero] at ht; simp only [Set.mem_Ici, sub_zero]
      exact ht.1))
    (fun i hi ↦ (hmem i hi).condExp hm1) (fun i hi ↦ ?_)
    (fun i hi ↦ (ENNReal.toReal_mono (hmem i hi).eLpNorm_ne_top
      (eLpNorm_condExp_le_eLpNorm (causalProcess (g i) i) hm1)).trans (hM_bound i hi))
  have hind : Indep (TauCeti.Probability.blockSigma (fun t (x : ℤ → E) ↦ x t)
      (Set.Ici (i - 0 + 1))) (finiteLagSigma E i 0) P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint
      (TauCeti.Probability.iIndepFun_eval_infinitePi μ) (fun t ↦ measurable_pi_apply t)
      (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
        simp only [Set.mem_Ici] at ht1; simp only [Set.mem_Icc, Nat.cast_zero, sub_zero] at ht2
        omega)
  refine (hind.condExp_eq_of_le_of_stronglyMeasurable_sup bot_le
    (TauCeti.Probability.blockSigma_le _ fun t _ ↦ measurable_pi_apply t)
    (finiteLagSigma_le E i 0) (stronglyMeasurable_condExp.mono le_sup_right)
    integrable_condExp).trans ?_
  rw [condExp_bot]; filter_upwards with ω
  rw [integral_condExp (finiteLagSigma_le E i 0), hmean i hi]; rfl

/-- **Non-asymptotic Burkholder–Davis–Gundy moment bound for weighted sums of conditional
expectation remainders.** -/
theorem eLpNorm_sum_causalProcess_sub_condExp_le (μ : ℤ → Measure E)
    [∀ r, IsProbabilityMeasure (μ r)] {g : ℤ → (ℕ → E) → ℝ} {S : Finset ℤ}
    (hg : ∀ i ∈ S, Measurable (g i)) {m : ℝ} (hm : 2 ≤ m)
    (hmem : ∀ i ∈ S, MemLp (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (a : ℤ → ℝ) (s : ℕ) {δ : ℕ → ℝ} (hδ_nn : ∀ k, 0 ≤ δ k)
    (hδ_sum : Summable (fun k : ℕ ↦ δ (s + 1 + k)))
    (hδ_bound : ∀ i ∈ S, ∀ k : ℕ,
      physDepCoeff (g i) μ (ENNReal.ofReal m) i ((s + 1 + k : ℕ) : ℤ) ≤ δ (s + 1 + k)) :
    (eLpNorm (∑ i ∈ S, fun ω ↦ a i * (causalProcess (g i) i ω -
        (Measure.infinitePi μ)[causalProcess (g i) i | finiteLagSigma E i s] ω))
        (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) *
        ∑' k : ℕ, δ (s + 1 + k) := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  let W : ℤ → ℕ → (ℤ → E) → ℝ := fun i r ↦ P[causalProcess (g i) i | finiteLagSigma E i r]
  let Tsum : ℕ → (ℤ → E) → ℝ := fun N ↦ ∑ i ∈ S, fun ω ↦ a i * (W i (N + s) ω - W i s ω)
  let Rem : (ℤ → E) → ℝ := ∑ i ∈ S, fun ω ↦ a i * (causalProcess (g i) i ω - W i s ω)
  have hT_mem : ∀ N : ℕ, MemLp (Tsum N) (ENNReal.ofReal m) P := fun N ↦ memLp_finsetSum' S
    fun i hi ↦ (((hmem i hi).condExp hm1).sub ((hmem i hi).condExp hm1)).const_mul _
  have hRem_mem : MemLp Rem (ENNReal.ofReal m) P :=
    memLp_finsetSum' S fun i hi ↦ ((hmem i hi).sub ((hmem i hi).condExp hm1)).const_mul _
  have hT_le : ∀ N : ℕ, (eLpNorm (Tsum N) (ENNReal.ofReal m) P).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) *
        ∑ k ∈ Finset.range N, δ (s + 1 + k) := fun N ↦ by
    rw [show Tsum N = ∑ k ∈ Finset.range N, ∑ i ∈ S,
        fun ω ↦ a i * (W i (s + 1 + k) ω - W i (s + k) ω) by
      ext ω; simp only [Tsum, Finset.sum_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
      have hsub := (Finset.sum_range_sub (fun k ↦ W i (s + k) ω) N).symm
      rw [add_zero, add_comm s N] at hsub
      exact hsub.trans (Finset.sum_congr rfl fun k _ ↦ by congr 2; omega)]
    refine (eLpNorm_toReal_sum_le hm1 fun k _ ↦ memLp_finsetSum' S fun i hi ↦
      (((hmem i hi).condExp hm1).sub ((hmem i hi).condExp hm1)).const_mul (a i)).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [W, Pi.sub_apply, show s + 1 + k - 1 = s + k by omega] using
      eLpNorm_sum_condExp_diff_slice_le μ hg hm hmem a (s := s + 1 + k) (by omega)
        (hδ_nn _) (fun i hi ↦ hδ_bound i hi k)
  have hlim_diff : Tendsto (fun N : ℕ ↦ (eLpNorm (Tsum N - Rem) (ENNReal.ofReal m) P).toReal)
      atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ S,
        |a i| * (eLpNorm (W i (N + s) - causalProcess (g i) i) (ENNReal.ofReal m) P).toReal)
        atTop (𝓝 0) := by
      have h0 := tendsto_finsetSum S fun i hi ↦ by
        have h1 := (tendsto_eLpNorm_condExp_finiteLagSigma (hg i hi) μ hm1
          ENNReal.ofReal_ne_top i (hmem i hi)).comp (tendsto_add_atTop_nat s)
        simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
          ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).const_mul |a i|
      rwa [Finset.sum_const_zero] at h0
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun N ↦ ?_) hsum_tend
    rw [show Tsum N - Rem = ∑ i ∈ S, a i • (W i (N + s) - causalProcess (g i) i) by
      ext ω; simp only [Tsum, Rem, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    refine (eLpNorm_toReal_sum_le hm1 fun i hi ↦
      (((hmem i hi).condExp hm1).sub (hmem i hi)).const_smul (a i)).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
          ENNReal.toReal_ofReal (abs_nonneg _)])
  refine ge_of_tendsto' (by simpa only [zero_add] using hlim_diff.add_const _) fun N ↦ ?_
  have hle1 := eLpNorm_toReal_add_le hm1 (hRem_mem.sub (hT_mem N)) (hT_mem N)
  rw [show (Rem - Tsum N) + Tsum N = Rem by ext ω; simp,
    eLpNorm_sub_comm (f := Rem) (g := Tsum N)] at hle1
  have hle2 := (hT_le N).trans (mul_le_mul_of_nonneg_left
    (hδ_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hδ_nn _)
    (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le _) (Real.sqrt_nonneg _)))
  linarith

/-- **Non-asymptotic Burkholder–Davis–Gundy moment bound for weighted sums of mean-zero causal
processes.** -/
theorem eLpNorm_sum_causalProcess_le (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)]
    {g : ℤ → (ℕ → E) → ℝ} {S : Finset ℤ} (hg : ∀ i ∈ S, Measurable (g i)) {m : ℝ} (hm : 2 ≤ m)
    (hmem : ∀ i ∈ S, MemLp (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (hmean : ∀ i ∈ S, ∫ ω, causalProcess (g i) i ω ∂Measure.infinitePi μ = 0)
    (a : ℤ → ℝ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_bound : ∀ i ∈ S,
      (eLpNorm (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤ M)
    {δ : ℕ → ℝ} (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable (fun k : ℕ ↦ δ (k + 1)))
    (hδ_bound : ∀ i ∈ S, ∀ k : ℕ,
      physDepCoeff (g i) μ (ENNReal.ofReal m) i ((k + 1 : ℕ) : ℤ) ≤ δ (k + 1)) :
    (eLpNorm (∑ i ∈ S, fun ω ↦ a i * causalProcess (g i) i ω)
        (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) *
        (M + ∑' k : ℕ, δ (k + 1)) := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  let U : (ℤ → E) → ℝ := ∑ i ∈ S, fun ω ↦ a i * P[causalProcess (g i) i | finiteLagSigma E i 0] ω
  let V : (ℤ → E) → ℝ := ∑ i ∈ S, fun ω ↦ a i *
    (causalProcess (g i) i ω - P[causalProcess (g i) i | finiteLagSigma E i 0] ω)
  have hU_le := eLpNorm_sum_condExp_zero_slice_le μ hm hmem hmean a hM_nn hM_bound
  have hV_le := eLpNorm_sum_causalProcess_sub_condExp_le μ hg hm hmem a 0 hδ_nn
    (by simpa only [zero_add, add_comm 1] using hδ_sum)
    (fun i hi k ↦ by simpa only [zero_add, add_comm 1] using hδ_bound i hi k)
  simp only [zero_add, add_comm 1] at hV_le
  rw [show (∑ i ∈ S, fun ω ↦ a i * causalProcess (g i) i ω) = U + V by
    ext ω; simp only [U, V, Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]
  have hadd := eLpNorm_toReal_add_le hm1
    (show MemLp U (ENNReal.ofReal m) P from
      memLp_finsetSum' S fun i hi ↦ ((hmem i hi).condExp hm1).const_mul (a i))
    (show MemLp V (ENNReal.ofReal m) P from
      memLp_finsetSum' S fun i hi ↦ ((hmem i hi).sub ((hmem i hi).condExp hm1)).const_mul (a i))
  linarith

/-- **Non-asymptotic Burkholder–Davis–Gundy moment bound for weighted sums of finite-lag
conditional expectations.** -/
theorem eLpNorm_sum_condExp_causalProcess_le (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)]
    {g : ℤ → (ℕ → E) → ℝ} {S : Finset ℤ} (hg : ∀ i ∈ S, Measurable (g i)) {m : ℝ} (hm : 2 ≤ m)
    (hmem : ∀ i ∈ S, MemLp (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (hmean : ∀ i ∈ S, ∫ ω, causalProcess (g i) i ω ∂Measure.infinitePi μ = 0)
    (a : ℤ → ℝ) (s : ℕ) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_bound : ∀ i ∈ S,
      (eLpNorm (causalProcess (g i) i) (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤ M)
    {δ : ℕ → ℝ} (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable (fun k : ℕ ↦ δ (k + 1)))
    (hδ_bound : ∀ i ∈ S, ∀ k : ℕ,
      physDepCoeff (g i) μ (ENNReal.ofReal m) i ((k + 1 : ℕ) : ℤ) ≤ δ (k + 1)) :
    (eLpNorm (∑ i ∈ S, fun ω ↦ a i *
        (Measure.infinitePi μ)[causalProcess (g i) i | finiteLagSigma E i s] ω)
        (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) *
        (M + ∑' k : ℕ, δ (k + 1)) := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ m)
  let W : ℤ → ℕ → (ℤ → E) → ℝ := fun i r ↦ P[causalProcess (g i) i | finiteLagSigma E i r]
  let U : (ℤ → E) → ℝ := ∑ i ∈ S, fun ω ↦ a i * W i 0 ω
  let Dsum : (ℤ → E) → ℝ := ∑ k ∈ Finset.range s, ∑ i ∈ S, fun ω ↦ a i * (W i (k + 1) ω - W i k ω)
  have hslice_mem : ∀ k : ℕ,
      MemLp (∑ i ∈ S, fun ω ↦ a i * (W i (k + 1) ω - W i k ω)) (ENNReal.ofReal m) P := fun k ↦
    memLp_finsetSum' S fun i hi ↦
      (((hmem i hi).condExp hm1).sub ((hmem i hi).condExp hm1)).const_mul (a i)
  have hU_le := eLpNorm_sum_condExp_zero_slice_le μ hm hmem hmean a hM_nn hM_bound
  have hD_le : (eLpNorm Dsum (ENNReal.ofReal m) P).toReal ≤
      (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) *
        ∑' k : ℕ, δ (k + 1) := by
    refine (eLpNorm_toReal_sum_le hm1 fun k _ ↦ hslice_mem k).trans ((Finset.sum_le_sum (g :=
      fun k ↦ (discreteBdgConst m) ^ (1 / m) * Real.sqrt (∑ i ∈ S, (a i) ^ 2) * δ (k + 1))
      fun k _ ↦ ?_).trans ?_)
    · simpa only [Nat.add_sub_cancel] using eLpNorm_sum_condExp_diff_slice_le μ hg hm hmem a
        (s := k + 1) (Nat.succ_pos k) (hδ_nn _) (fun i hi ↦ hδ_bound i hi k)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hδ_sum.sum_le_tsum (Finset.range s) fun k _ ↦ hδ_nn _)
        (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos m).le _) (Real.sqrt_nonneg _))
  rw [show (∑ i ∈ S, fun ω ↦ a i * W i s ω) = U + Dsum by
    ext ω; simp only [U, Dsum, Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ W i k ω) s]; ring]
  have hadd := eLpNorm_toReal_add_le hm1
    (show MemLp U (ENNReal.ofReal m) P from
      memLp_finsetSum' S fun i hi ↦ ((hmem i hi).condExp hm1).const_mul (a i))
    (show MemLp Dsum (ENNReal.ofReal m) P from
      memLp_finsetSum' (Finset.range s) fun k _ ↦ hslice_mem k)
  linarith

/-- **Non-asymptotic autocovariance decay bound.** For $i_1 < i_2$ and $m \ge 2$,
$|\mathbb{E}[X_{i_1} X_{i_2}]| \le \|X_{i_1}\|_{L^m} \sum_{k = 0}^\infty \delta(i_2 - i_1 + k)$. -/
theorem abs_integral_mul_causalProcess_le (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)]
    {g₁ g₂ : (ℕ → E) → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {m : ℝ} (hm : 2 ≤ m)
    {i₁ i₂ : ℤ} (h12 : i₁ < i₂)
    (hmem₁ : MemLp (causalProcess g₁ i₁) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (hmem₂ : MemLp (causalProcess g₂ i₂) (ENNReal.ofReal m) (Measure.infinitePi μ))
    (hmean₁ : ∫ ω, causalProcess g₁ i₁ ω ∂Measure.infinitePi μ = 0) {M : ℝ}
    (hM : (eLpNorm (causalProcess g₁ i₁) (ENNReal.ofReal m) (Measure.infinitePi μ)).toReal ≤ M)
    {δ : ℕ → ℝ} (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable (fun k : ℕ ↦ δ ((i₂ - i₁).toNat + k)))
    (hδ_bound : ∀ k : ℕ, physDepCoeff g₂ μ (ENNReal.ofReal m) i₂ (((i₂ - i₁).toNat + k : ℕ) : ℤ) ≤
      δ ((i₂ - i₁).toNat + k)) :
    |∫ ω, causalProcess g₁ i₁ ω * causalProcess g₂ i₂ ω ∂Measure.infinitePi μ| ≤
      M * ∑' k : ℕ, δ ((i₂ - i₁).toNat + k) := by
  set P : Measure (ℤ → E) := Measure.infinitePi μ
  have hm2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hm
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := one_le_two.trans hm2
  set s : ℕ := (i₂ - i₁ - 1).toNat; have hs1 : s + 1 = (i₂ - i₁).toNat := by omega
  let X₁ := causalProcess g₁ i₁; let X₂ := causalProcess g₂ i₂
  let W : (ℤ → E) → ℝ := P[X₂ | finiteLagSigma E i₂ s]
  have hind : IndepFun X₁ W P := TauCeti.Probability.indepFun_of_measurable_blockSigma
    ((TauCeti.Probability.iIndepFun_eval_infinitePi μ).precomp Subtype.val_injective)
    (fun r _ ↦ measurable_pi_apply r) (Set.disjoint_left.mpr fun r hr1 hr2 ↦ by
      simp only [Set.mem_Iic] at hr1; simp only [Set.mem_Icc] at hr2; omega)
    (measurable_innovationFiltration_causalProcess hg₁ i₁) stronglyMeasurable_condExp.measurable
  have hX₁_L2 : MemLp X₁ 2 P := hmem₁.mono_exponent hm2
  have hW_L2 : MemLp W 2 P := (hmem₂.condExp hm1).mono_exponent hm2
  have hrem_L2 : MemLp (X₂ - W) 2 P := (hmem₂.mono_exponent hm2).sub hW_L2
  have hX₁W : ∫ ω, X₁ ω * W ω ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral hX₁_L2.aestronglyMeasurable
      hW_L2.aestronglyMeasurable, hmean₁, zero_mul]
  have hsub_int : ∫ ω, X₁ ω * X₂ ω ∂P = ∫ ω, X₁ ω * (X₂ ω - W ω) ∂P := by
    have h := integral_sub (hX₁_L2.integrable_mul (hmem₂.mono_exponent hm2))
      (hX₁_L2.integrable_mul hW_L2)
    simpa only [Pi.mul_apply, ← mul_sub, hX₁W, sub_zero] using h.symm
  have hprod := eLpNorm_mul_half_le two_pos (by simpa using hX₁_L2) (by simpa using hrem_L2)
  have hcs : |∫ ω, X₁ ω * (X₂ ω - W ω) ∂P| ≤
      (eLpNorm X₁ 2 P).toReal * (eLpNorm (X₂ - W) 2 P).toReal := by
    have h1 := (integral_rpow_eq_eLpNorm_toReal_rpow one_pos
      (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hprod.1)).2
    simp only [Real.rpow_one] at h1
    exact (abs_integral_le_integral_abs.trans_eq h1).trans (by
      simpa only [show (2 : ℝ) / 2 = 1 by norm_num, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
        using hprod.2)
  have h1_le : (eLpNorm X₁ 2 P).toReal ≤ M :=
    (ENNReal.toReal_mono hmem₁.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hm2)).trans hM
  have h2_le : (eLpNorm (X₂ - W) 2 P).toReal ≤ ∑' k : ℕ, δ ((i₂ - i₁).toNat + k) := by
    have hmono := ENNReal.toReal_mono (hmem₂.sub (hmem₂.condExp hm1)).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hm2 (f := X₂ - W))
    have htail := eLpNorm_causalProcess_sub_condExp_le hg₂ μ hm1 ENNReal.ofReal_ne_top i₂ s hmem₂
      hδ_nn (by simpa only [hs1] using hδ_sum) (fun k ↦ by simpa only [hs1] using hδ_bound k)
    simpa only [hs1] using hmono.trans htail
  rw [hsub_int]
  exact hcs.trans (mul_le_mul h1_le h2_le ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans h1_le))

end NonAsymptoticBDG

end Papers.arxiv_2110_14067
