module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2112_13007.DGFF

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Local Time, Weakly Self-Avoiding Gibbs Measure, and Effective Radius

This module formalizes the local time, self-repelling Gibbs measure $Q_{N,d,D,\beta,\gamma}$,
partition function $Z_{N,d,D,\beta,\gamma}$, and effective radius $R_N$ of Section 1.2
(`\eqref{l-time}`--`\eqref{eq:def-Q}`, `main.tex` lines 245--292) and the deterministic
$L^2$-expansion of local time (`\eqref{i-1-eq}`, `main.tex` lines 654--664) of Mueller and Neuman
(*The Effective Radius of Self Repelling Elastic Manifolds*, `arXiv:2112.13007`):

1. **Unit hypercube and local time (`\eqref{l-time}`)**: `unitBox`
   $[\mathbf{z} - \mathbf{1/2}, \mathbf{z} + \mathbf{1/2}]$, `localTime`
   $\ell_N(\mathbf{z}, \mathbf{u})$, Lebesgue volume $\mathrm{Vol}(\mathrm{unitBox}) = 1$,
   integrability, and the diagonal/off-diagonal expansion of
   $\int_{\mathbb{R}^D} \ell_N(\mathbf{y}, \mathbf{u})^2 \, d\mathbf{y}$ (`\eqref{i-1-eq}`).
2. **Self-repelling weight, partition function, and Gibbs measure
   (`\eqref{z-func}`--`\eqref{eq:def-Q}`)**: `selfRepellingWeight`
   $\mathcal{E}_{N,d,D,\gamma}$, `partitionFunction` $Z_{N,d,D,\beta,\gamma}$, positivity
   $0 < Z_N \le 1$, and `selfRepellingMeasure` $Q_{N,d,D,\beta,\gamma}$.
3. **Effective radius**: `effectiveRadius`
   $R_N(\mathbf{u}) = \max_{\mathbf{w}, \mathbf{z} \in S_N^d}
   \|\mathbf{u}(\mathbf{z}) - \mathbf{u}(\mathbf{w})\|$ with continuity, measurability, and
   coordinate-bound lemmas.

## Main declarations

* `Papers.arxiv_2112_13007.unitBox`, `Papers.arxiv_2112_13007.localTime`,
  `Papers.arxiv_2112_13007.integral_localTime_sq_eq`,
  `Papers.arxiv_2112_13007.integral_localTime_sq_le`: local time and its exact/upper-bound $L^2$
  decompositions (`\eqref{l-time}`, `\eqref{i-1-eq}`).
* `Papers.arxiv_2112_13007.selfRepellingWeight`, `Papers.arxiv_2112_13007.partitionFunction`,
  `Papers.arxiv_2112_13007.partitionFunction_pos`,
  `Papers.arxiv_2112_13007.selfRepellingMeasure`,
  `Papers.arxiv_2112_13007.selfRepellingMeasure_apply_eq`: weakly self-avoiding Gibbs measure
  $Q_{N,d,D,\beta,\gamma}$ (`\eqref{z-func}`, `\eqref{eq:def-Q}`).
* `Papers.arxiv_2112_13007.effectiveRadius`: effective radius $R_N$ of a discrete field.

## Source correspondence

* Section 1.2 (`\eqref{l-time}`--`\eqref{eq:def-Q}`, `main.tex` lines 245--292): `unitBox`,
  `localTime`, `selfRepellingWeight`, `partitionFunction`, `selfRepellingMeasure`,
  `effectiveRadius`.
* Section 3 (`\eqref{i-1-eq}`, `main.tex` lines 654--664): `integral_localTime_sq_eq`,
  `integral_localTime_sq_le`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-! ### 1. Unit Hypercube and Local Time -/

section LocalTime

/-- The closed unit hypercube `[z - 1/2, z + 1/2] ⊆ ℝ^D` centered at `z`. -/
def unitBox (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) : Set (EuclideanSpace ℝ (Fin D)) :=
  {y | ∀ i : Fin D, z.ofLp i - 1 / 2 ≤ y.ofLp i ∧ y.ofLp i ≤ z.ofLp i + 1 / 2}

/-- Definitional unfolding of `unitBox`. -/
theorem unitBox_def (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    unitBox D z = {y | ∀ i : Fin D, z.ofLp i - 1 / 2 ≤ y.ofLp i ∧ y.ofLp i ≤ z.ofLp i + 1 / 2} :=
  rfl

/-- Membership in `unitBox D z`. -/
@[simp, grind =]
theorem mem_unitBox_iff {D : ℕ} {z y : EuclideanSpace ℝ (Fin D)} :
    y ∈ unitBox D z ↔ ∀ i : Fin D, z.ofLp i - 1 / 2 ≤ y.ofLp i ∧ y.ofLp i ≤ z.ofLp i + 1 / 2 :=
  Iff.rfl

/-- Symmetry of membership in unit hypercubes: `y ∈ [z - 1/2, z + 1/2] ↔ z ∈ [y - 1/2, y + 1/2]`. -/
theorem mem_unitBox_symm {D : ℕ} {z y : EuclideanSpace ℝ (Fin D)} :
    y ∈ unitBox D z ↔ z ∈ unitBox D y := by
  simp only [mem_unitBox_iff]
  constructor <;> intro h i <;> obtain ⟨h1, h2⟩ := h i <;> constructor <;> linarith

/-- `unitBox D z` as preimage of `Set.Icc` under `WithLp.ofLp`. -/
theorem unitBox_eq_preimage_Icc (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    unitBox D z =
      WithLp.ofLp ⁻¹' Set.Icc (fun i : Fin D ↦ z.ofLp i - 1 / 2)
        (fun i : Fin D ↦ z.ofLp i + 1 / 2) := by
  ext y
  simp only [mem_unitBox_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

/-- Measurability of `unitBox D z`. -/
theorem measurableSet_unitBox (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    MeasurableSet (unitBox D z) := by
  rw [unitBox_eq_preimage_Icc]
  exact measurableSet_Icc.preimage
    (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).measurable

/-- Lebesgue measure of `unitBox D z` equals `1`. -/
@[simp]
theorem volume_unitBox (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) (unitBox D z) = 1 := by
  have hmp := PiLp.volume_preserving_toLp (ι := Fin D)
  have hmeas := measurableSet_unitBox D z
  have hpre :
      (WithLp.toLp 2) ⁻¹' (unitBox D z) =
        Set.Icc (fun i : Fin D ↦ z.ofLp i - 1 / 2) (fun i : Fin D ↦ z.ofLp i + 1 / 2) := by
    rw [unitBox_eq_preimage_Icc]
    ext p
    simp
  calc
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) (unitBox D z)
      = (MeasureTheory.volume : Measure (Fin D → ℝ)) ((WithLp.toLp 2) ⁻¹' (unitBox D z)) :=
        (hmp.measure_preimage hmeas.nullMeasurableSet).symm
    _ = (MeasureTheory.volume : Measure (Fin D → ℝ))
          (Set.Icc (fun i : Fin D ↦ z.ofLp i - 1 / 2) (fun i : Fin D ↦ z.ofLp i + 1 / 2)) := by
        rw [hpre]
    _ = 1 := by
        rw [Real.volume_Icc_pi]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hsub : (z.ofLp i + 1 / 2) - (z.ofLp i - 1 / 2) = 1 := by ring
        rw [hsub, ENNReal.ofReal_one]

/-- Real Lebesgue volume of `unitBox D z` equals `1`. -/
@[simp]
theorem volume_real_unitBox (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))).real (unitBox D z) = 1 := by
  simp [Measure.real]

/-- Intersection of two unit boxes as a preimage of `Set.Icc`. -/
private lemma unitBox_inter_eq_preimage_Icc (D : ℕ) (u v : EuclideanSpace ℝ (Fin D)) :
    unitBox D u ∩ unitBox D v =
      WithLp.ofLp ⁻¹'
        Set.Icc (fun i : Fin D ↦ max (u.ofLp i - 1 / 2) (v.ofLp i - 1 / 2))
          (fun i : Fin D ↦ min (u.ofLp i + 1 / 2) (v.ofLp i + 1 / 2)) := by
  ext y
  simp only [Set.mem_inter_iff, mem_unitBox_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
    max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨fun i ↦ ⟨(hu i).1, (hv i).1⟩, fun i ↦ ⟨(hu i).2, (hv i).2⟩⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨fun i ↦ ⟨(hlo i).1, (hhi i).1⟩, fun i ↦ ⟨(hlo i).2, (hhi i).2⟩⟩

/-- Exact real Lebesgue volume of the intersection of two unit boxes:
`Vol([u - 1/2, u + 1/2] ∩ [v - 1/2, v + 1/2]) = ∏ i, max (1 - |u_i - v_i|) 0`. -/
theorem volume_real_unitBox_inter (D : ℕ) (u v : EuclideanSpace ℝ (Fin D)) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))).real (unitBox D u ∩ unitBox D v) =
      ∏ i : Fin D, max (1 - |u.ofLp i - v.ofLp i|) 0 := by
  have hmp := PiLp.volume_preserving_toLp (ι := Fin D)
  have hmeas := (measurableSet_unitBox D u).inter (measurableSet_unitBox D v)
  have hpre :
      (WithLp.toLp 2) ⁻¹' (unitBox D u ∩ unitBox D v) =
        Set.Icc (fun i : Fin D ↦ max (u.ofLp i - 1 / 2) (v.ofLp i - 1 / 2))
          (fun i : Fin D ↦ min (u.ofLp i + 1 / 2) (v.ofLp i + 1 / 2)) := by
    rw [unitBox_inter_eq_preimage_Icc]
    ext p
    simp
  have hvol :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) (unitBox D u ∩ unitBox D v) =
        (MeasureTheory.volume : Measure (Fin D → ℝ))
          (Set.Icc (fun i : Fin D ↦ max (u.ofLp i - 1 / 2) (v.ofLp i - 1 / 2))
            (fun i : Fin D ↦ min (u.ofLp i + 1 / 2) (v.ofLp i + 1 / 2))) := by
    rw [← hpre]
    exact (hmp.measure_preimage hmeas.nullMeasurableSet).symm
  rw [Measure.real, hvol, Real.volume_Icc_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiff :
      min (u.ofLp i + 1 / 2) (v.ofLp i + 1 / 2) - max (u.ofLp i - 1 / 2) (v.ofLp i - 1 / 2) =
        1 - |u.ofLp i - v.ofLp i| := by
    rcases le_total (u.ofLp i) (v.ofLp i) with h | h
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
      ring
  rw [hdiff]
  exact ENNReal.toReal_ofReal'

/-- Upper bound on the intersection volume of two unit boxes in terms of coordinate proximity. -/
theorem volume_real_unitBox_inter_le_ite (D : ℕ) (u v : EuclideanSpace ℝ (Fin D)) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))).real (unitBox D u ∩ unitBox D v) ≤
      if ∀ i : Fin D, |u.ofLp i - v.ofLp i| ≤ 1 then 1 else 0 := by
  rw [volume_real_unitBox_inter]
  by_cases hall : ∀ i : Fin D, |u.ofLp i - v.ofLp i| ≤ 1
  · rw [ite_eq_left hall]
    have hterm : ∀ i : Fin D, max (1 - |u.ofLp i - v.ofLp i|) 0 ≤ 1 := fun i ↦ by
      have hi := hall i
      have habs : 0 ≤ |u.ofLp i - v.ofLp i| := abs_nonneg _
      exact max_le (by linarith) zero_le_one
    have hprod : (∏ i : Fin D, max (1 - |u.ofLp i - v.ofLp i|) 0) ≤ ∏ _i : Fin D, (1 : ℝ) := by
      refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
      simp only [Finset.prod_insert hi]
      exact mul_le_mul (hterm i) ih (Finset.prod_nonneg fun _ _ ↦ le_max_right _ _) zero_le_one
    exact hprod.trans_eq (by simp)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hzero : max (1 - |u.ofLp i₀ - v.ofLp i₀|) 0 = 0 := max_eq_right (by linarith)
    have hprod0 : (∏ i : Fin D, max (1 - |u.ofLp i - v.ofLp i|) 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    linarith

/-- Local time `\ell_N(z, u) = ∑_{x ∈ S_N^d} 1_{u(x) ∈ [z - 1/2, z + 1/2]}` (`\eqref{l-time}`). -/
def localTime (d D N : ℕ) (z : EuclideanSpace ℝ (Fin D)) (u : FieldSpace d D N) : ℝ :=
  ∑ x : CubePoint d N, (unitBox D z).indicator (fun _ ↦ (1 : ℝ)) (u x)

/-- Definitional unfolding of `localTime`. -/
theorem localTime_def (d D N : ℕ) (z : EuclideanSpace ℝ (Fin D)) (u : FieldSpace d D N) :
    localTime d D N z u = ∑ x : CubePoint d N, (unitBox D z).indicator (fun _ ↦ (1 : ℝ)) (u x) :=
  rfl

/-- Symmetric representation of `localTime` via `z ∈ [u(x) - 1/2, u(x) + 1/2]`. -/
theorem localTime_eq_sum_indicator (d D N : ℕ) (z : EuclideanSpace ℝ (Fin D))
    (u : FieldSpace d D N) :
    localTime d D N z u = ∑ x : CubePoint d N, (unitBox D (u x)).indicator (fun _ ↦ (1 : ℝ)) z := by
  rw [localTime_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : u x ∈ unitBox D z
  · have hz : z ∈ unitBox D (u x) := (mem_unitBox_symm).mp hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hz]
  · have hz : z ∉ unitBox D (u x) := fun h ↦ hx ((mem_unitBox_symm).mpr h)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hz]

/-- Cardinality form of `localTime`:
`ℓ_N(z, u) = #{x ∈ S_N^d : u(x) ∈ [z - 1/2, z + 1/2]}`. -/
theorem localTime_eq_card (d D N : ℕ) (z : EuclideanSpace ℝ (Fin D)) (u : FieldSpace d D N)
    [DecidablePred fun x : CubePoint d N ↦ u x ∈ unitBox D z] :
    localTime d D N z u =
      ((Finset.univ.filter fun x : CubePoint d N ↦ u x ∈ unitBox D z).card : ℝ) := by
  rw [localTime_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : u x ∈ unitBox D z <;> simp [hx]

/-- Nonnegativity of `localTime`. -/
theorem localTime_nonneg (d D N : ℕ) (z : EuclideanSpace ℝ (Fin D)) (u : FieldSpace d D N) :
    0 ≤ localTime d D N z u := by
  rw [localTime_def]
  exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Pointwise upper bound `localTime d D N z u ≤ (2 * N + 1) ^ d`. -/
theorem localTime_le_card (d D N : ℕ) (z : EuclideanSpace ℝ (Fin D)) (u : FieldSpace d D N) :
    localTime d D N z u ≤ ((2 * N + 1) ^ d : ℝ) := by
  classical
  rw [localTime_eq_card]
  have hc : (Finset.univ.filter fun x : CubePoint d N ↦ u x ∈ unitBox D z).card ≤ (2 * N + 1) ^ d :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hc

/-- Joint measurability of `(z, u) ↦ localTime d D N z u`. -/
theorem measurable_localTime_uncurry (d D N : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin D) × FieldSpace d D N ↦ localTime d D N p.1 p.2) := by
  simp only [localTime_def]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  let S : Set (EuclideanSpace ℝ (Fin D) × FieldSpace d D N) :=
    {p | p.2 x ∈ unitBox D p.1}
  have hset : MeasurableSet S := by
    have heq :
        S =
          ⋂ i : Fin D,
            ({p : EuclideanSpace ℝ (Fin D) × FieldSpace d D N |
                (p.1.ofLp i - 1 / 2) ≤ (p.2 x).ofLp i} ∩
             {p : EuclideanSpace ℝ (Fin D) × FieldSpace d D N |
                (p.2 x).ofLp i ≤ (p.1.ofLp i + 1 / 2)}) := by
      ext p
      simp [S, mem_unitBox_iff]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin D) × FieldSpace d D N ↦ p.1.ofLp i) :=
      ((continuous_apply i).comp
        ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp continuous_fst)).measurable
    have hm2 :
        Measurable (fun p : EuclideanSpace ℝ (Fin D) × FieldSpace d D N ↦ (p.2 x).ofLp i) :=
      ((continuous_apply i).comp
        ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
          ((continuous_apply x).comp continuous_snd))).measurable
    exact (measurableSet_le (hm1.sub measurable_const) hm2).inter
      (measurableSet_le hm2 (hm1.add measurable_const))
  have hind :
      (fun p : EuclideanSpace ℝ (Fin D) × FieldSpace d D N ↦
        (unitBox D p.1).indicator (fun _ ↦ (1 : ℝ)) (p.2 x)) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p
    by_cases hp : p.2 x ∈ unitBox D p.1
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ S from hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ S from hp)]
  rw [hind]
  exact measurable_const.indicator hset

/-- Measurability of `z ↦ localTime d D N z u`. -/
theorem measurable_localTime_left (d D N : ℕ) (u : FieldSpace d D N) :
    Measurable (fun z : EuclideanSpace ℝ (Fin D) ↦ localTime d D N z u) :=
  (measurable_localTime_uncurry d D N).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `u ↦ localTime d D N z u`. -/
theorem measurable_localTime_right (d D N : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    Measurable (fun u : FieldSpace d D N ↦ localTime d D N z u) :=
  (measurable_localTime_uncurry d D N).comp (measurable_const.prodMk measurable_id)

private lemma integrable_indicator_unitBox (D : ℕ) (v : EuclideanSpace ℝ (Fin D)) :
    Integrable ((unitBox D v).indicator (fun _ ↦ (1 : ℝ)))
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) :=
  (integrableOn_const (hs := by simp [volume_unitBox])).integrable_indicator
    (measurableSet_unitBox D v)

private lemma integrable_indicator_unitBox_inter (D : ℕ) (v w : EuclideanSpace ℝ (Fin D)) :
    Integrable ((unitBox D v ∩ unitBox D w).indicator (fun _ ↦ (1 : ℝ)))
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) := by
  have hm := (measurableSet_unitBox D v).inter (measurableSet_unitBox D w)
  have hfin :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) (unitBox D v ∩ unitBox D w) ≠
        ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_eq (volume_unitBox D v) |>.trans_lt
      ENNReal.one_lt_top).ne
  exact (integrableOn_const (hs := hfin)).integrable_indicator hm

/-- Integrability of `z ↦ localTime d D N z u`. -/
theorem integrable_localTime (d D N : ℕ) (u : FieldSpace d D N) :
    Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦ localTime d D N z u)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) := by
  simp_rw [localTime_eq_sum_indicator]
  refine Finset.induction_on Finset.univ (integrable_zero _ _ _) fun x s hx ih ↦ ?_
  simp only [Finset.sum_insert hx]
  exact (integrable_indicator_unitBox D (u x)).add ih

/-- Integrability of `z ↦ localTime d D N z u ^ 2`. -/
theorem integrable_localTime_sq (d D N : ℕ) (u : FieldSpace d D N) :
    Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦ localTime d D N z u ^ 2)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin D))) := by
  have heq :
      (fun z : EuclideanSpace ℝ (Fin D) ↦ localTime d D N z u ^ 2) =
        fun z ↦ ∑ p : CubePoint d N × CubePoint d N,
          (unitBox D (u p.1) ∩ unitBox D (u p.2)).indicator (fun _ ↦ (1 : ℝ)) z := by
    ext z
    rw [localTime_eq_sum_indicator, sq, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type (f := fun p : CubePoint d N × CubePoint d N ↦
        (unitBox D (u p.1)).indicator (fun _ ↦ (1 : ℝ)) z *
          (unitBox D (u p.2)).indicator (fun _ ↦ (1 : ℝ)) z)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : z ∈ unitBox D (u p.1) <;> by_cases h2 : z ∈ unitBox D (u p.2) <;>
      simp [h1, h2]
  rw [heq]
  refine Finset.induction_on Finset.univ (integrable_zero _ _ _) fun p s hp ih ↦ ?_
  simp only [Finset.sum_insert hp]
  exact (integrable_indicator_unitBox_inter D (u p.1) (u p.2)).add ih

/-- Exact total integral of local time: `∫ z, ℓ_N(z, u) dz = (2 N + 1)^d`. -/
theorem integral_localTime_eq (d D N : ℕ) (u : FieldSpace d D N) :
    (∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u) = ((2 * N + 1) ^ d : ℝ) := by
  simp_rw [localTime_eq_sum_indicator]
  have hsum :
      (∫ z : EuclideanSpace ℝ (Fin D),
        ∑ x : CubePoint d N, (unitBox D (u x)).indicator (fun _ ↦ (1 : ℝ)) z) =
      ∑ x : CubePoint d N,
        ∫ z : EuclideanSpace ℝ (Fin D), (unitBox D (u x)).indicator (fun _ ↦ (1 : ℝ)) z := by
    refine Finset.induction_on Finset.univ (by simp) fun x s hx ih ↦ ?_
    simp only [Finset.sum_insert hx]
    have hints :
        Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦
          ∑ y ∈ s, (unitBox D (u y)).indicator (fun _ ↦ (1 : ℝ)) z)
          MeasureTheory.volume :=
      Finset.induction_on s (integrable_zero _ _ _) fun y t hy iht ↦ by
        simp only [Finset.sum_insert hy]
        exact (integrable_indicator_unitBox D (u y)).add iht
    rw [integral_add (integrable_indicator_unitBox D (u x)) hints, ih]
  rw [hsum]
  have hterm : ∀ x : CubePoint d N,
      (∫ z : EuclideanSpace ℝ (Fin D), (unitBox D (u x)).indicator (fun _ ↦ (1 : ℝ)) z) = 1 :=
    fun x ↦ by
      rw [integral_indicator_const (1 : ℝ) (measurableSet_unitBox D (u x)), smul_eq_mul, mul_one,
        volume_real_unitBox]
  simp [hterm]

/-- Exact diagonal + off-diagonal expansion of `∫ z, ℓ_N(z, u)^2 dz` (`\eqref{i-1-eq}`). -/
theorem integral_localTime_sq_eq (d D N : ℕ) (u : FieldSpace d D N) :
    (∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2) =
      ((2 * N + 1) ^ d : ℝ) +
        ∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
          ∏ i : Fin D, max (1 - |(u p.1).ofLp i - (u p.2).ofLp i|) 0 := by
  have heq :
      (fun z : EuclideanSpace ℝ (Fin D) ↦ localTime d D N z u ^ 2) =
        fun z ↦ ∑ p : CubePoint d N × CubePoint d N,
          (unitBox D (u p.1) ∩ unitBox D (u p.2)).indicator (fun _ ↦ (1 : ℝ)) z := by
    ext z
    rw [localTime_eq_sum_indicator, sq, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type (f := fun p : CubePoint d N × CubePoint d N ↦
        (unitBox D (u p.1)).indicator (fun _ ↦ (1 : ℝ)) z *
          (unitBox D (u p.2)).indicator (fun _ ↦ (1 : ℝ)) z)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : z ∈ unitBox D (u p.1) <;> by_cases h2 : z ∈ unitBox D (u p.2) <;>
      simp [h1, h2]
  have hsum :
      (∫ z : EuclideanSpace ℝ (Fin D),
        ∑ p : CubePoint d N × CubePoint d N,
          (unitBox D (u p.1) ∩ unitBox D (u p.2)).indicator (fun _ ↦ (1 : ℝ)) z) =
      ∑ p : CubePoint d N × CubePoint d N,
        ∫ z : EuclideanSpace ℝ (Fin D),
          (unitBox D (u p.1) ∩ unitBox D (u p.2)).indicator (fun _ ↦ (1 : ℝ)) z := by
    refine Finset.induction_on Finset.univ (by simp) fun p s hp ih ↦ ?_
    simp only [Finset.sum_insert hp]
    have hints :
        Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦
          ∑ q ∈ s, (unitBox D (u q.1) ∩ unitBox D (u q.2)).indicator (fun _ ↦ (1 : ℝ)) z)
          MeasureTheory.volume :=
      Finset.induction_on s (integrable_zero _ _ _) fun q t hq iht ↦ by
        simp only [Finset.sum_insert hq]
        exact (integrable_indicator_unitBox_inter D (u q.1) (u q.2)).add iht
    rw [integral_add (integrable_indicator_unitBox_inter D (u p.1) (u p.2)) hints, ih]
  rw [heq, hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2), add_comm]
  congr 1
  · have hdiag :
        (∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ ¬ p.1 ≠ p.2),
          ∫ z : EuclideanSpace ℝ (Fin D),
            (unitBox D (u p.1) ∩ unitBox D (u p.2)).indicator (fun _ ↦ (1 : ℝ)) z) =
        ∑ _x : CubePoint d N, (1 : ℝ) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        have hp1_eq : p₁.1 = p₁.2 := by simpa using (Finset.mem_filter.mp hp₁).2
        have hp2_eq : p₂.1 = p₂.2 := by simpa using (Finset.mem_filter.mp hp₂).2
        ext <;> simp_all
      · intro x _
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩
      · intro p hp
        have hp_eq : p.1 = p.2 := by simpa using (Finset.mem_filter.mp hp).2
        rw [hp_eq, Set.inter_self,
          integral_indicator_const (1 : ℝ) (measurableSet_unitBox D (u p.2)), smul_eq_mul,
          mul_one, volume_real_unitBox]
    rw [hdiag]
    simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_indicator_const (1 : ℝ)
      ((measurableSet_unitBox D (u p.1)).inter (measurableSet_unitBox D (u p.2))),
      smul_eq_mul, mul_one, volume_real_unitBox_inter]

/-- Off-diagonal indicator upper bound on `∫ z, ℓ_N(z, u)^2 dz` (`\eqref{i-1-eq}`). -/
theorem integral_localTime_sq_le (d D N : ℕ) (u : FieldSpace d D N) :
    (∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2) ≤
      ((2 * N + 1) ^ d : ℝ) +
        ∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
          if ∀ i : Fin D, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1 then 1 else 0 := by
  rw [integral_localTime_sq_eq]
  gcongr with p _
  rw [← volume_real_unitBox_inter]
  exact volume_real_unitBox_inter_le_ite D (u p.1) (u p.2)

/-- Nonnegativity of `∫ z, ℓ_N(z, u)^2 dz`. -/
theorem integral_localTime_sq_nonneg (d D N : ℕ) (u : FieldSpace d D N) :
    0 ≤ ∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2 :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Measurability of `u ↦ ∫ z, ℓ_N(z, u)^2 dz`. -/
theorem measurable_integral_localTime_sq (d D N : ℕ) :
    Measurable
      (fun u : FieldSpace d D N ↦ ∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2) := by
  have heq :
      (fun u : FieldSpace d D N ↦ ∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2) =
        fun u ↦ ((2 * N + 1) ^ d : ℝ) +
          ∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
            ∏ i : Fin D, max (1 - |(u p.1).ofLp i - (u p.2).ofLp i|) 0 := by
    ext u
    exact integral_localTime_sq_eq d D N u
  rw [heq]
  refine measurable_const.add
    (Finset.measurable_sum _ fun p _ ↦ Finset.measurable_prod _ fun i _ ↦ ?_)
  have hm1 : Measurable (fun u : FieldSpace d D N ↦ (u p.1).ofLp i) :=
    ((continuous_apply i).comp
      ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
        (continuous_apply p.1))).measurable
  have hm2 : Measurable (fun u : FieldSpace d D N ↦ (u p.2).ofLp i) :=
    ((continuous_apply i).comp
      ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
        (continuous_apply p.2))).measurable
  exact ((measurable_const.sub (hm1.sub hm2).norm).max measurable_const)

end LocalTime

/-! ### 2. Weakly Self-Avoiding Gibbs Measure and Effective Radius -/

section SelfRepellingGibbs

/-- Boltzmann self-repelling weight
`ℰ_{N,d,D,γ}(u) = exp(-γ ∫ ℓ_N(y, u)^2 dy)` (`\eqref{z-func}`). -/
def selfRepellingWeight (d D N : ℕ) (γ : ℝ) (u : FieldSpace d D N) : ℝ :=
  Real.exp (-γ * ∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2)

/-- Definitional unfolding of `selfRepellingWeight`. -/
theorem selfRepellingWeight_def (d D N : ℕ) (γ : ℝ) (u : FieldSpace d D N) :
    selfRepellingWeight d D N γ u =
      Real.exp (-γ * ∫ z : EuclideanSpace ℝ (Fin D), localTime d D N z u ^ 2) :=
  rfl

/-- Strict positivity of `selfRepellingWeight`. -/
theorem selfRepellingWeight_pos (d D N : ℕ) (γ : ℝ) (u : FieldSpace d D N) :
    0 < selfRepellingWeight d D N γ u :=
  Real.exp_pos _

/-- Upper bound `selfRepellingWeight ≤ 1` for `0 ≤ γ`. -/
theorem selfRepellingWeight_le_one {d D N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (u : FieldSpace d D N) :
    selfRepellingWeight d D N γ u ≤ 1 := by
  rw [selfRepellingWeight_def, Real.exp_le_one_iff]
  have hint := integral_localTime_sq_nonneg d D N u
  nlinarith

/-- Measurability of `selfRepellingWeight d D N γ`. -/
theorem measurable_selfRepellingWeight (d D N : ℕ) (γ : ℝ) :
    Measurable (selfRepellingWeight d D N γ) :=
  Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_integral_localTime_sq d D N))

/-- Integrability of `selfRepellingWeight d D N γ` under any probability measure for `0 ≤ γ`. -/
theorem integrable_selfRepellingWeight {d D N : ℕ} {μ : Measure (FieldSpace d D N)}
    [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (selfRepellingWeight d D N γ) μ :=
  Integrable.of_bound (measurable_selfRepellingWeight d D N γ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (selfRepellingWeight_pos d D N γ u).le]
      exact selfRepellingWeight_le_one hγ u)

/-- Partition function `Z_{N,d,D,β,γ} = E^{P_N}[ℰ_{N,d,D,γ}]` (`\eqref{z-func}`). -/
def partitionFunction (d D N : ℕ) (β γ : ℝ) : ℝ :=
  ∫ u : FieldSpace d D N, selfRepellingWeight d D N γ u ∂(dgffMeasure d D N β)

/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def (d D N : ℕ) (β γ : ℝ) :
    partitionFunction d D N β γ =
      ∫ u : FieldSpace d D N, selfRepellingWeight d D N γ u ∂(dgffMeasure d D N β) :=
  rfl

/-- Upper bound `partitionFunction ≤ 1` for `0 ≤ γ`. -/
theorem partitionFunction_le_one {d D N : ℕ} (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    partitionFunction d D N β γ ≤ 1 := by
  rw [partitionFunction_def]
  calc
    (∫ u : FieldSpace d D N, selfRepellingWeight d D N γ u ∂(dgffMeasure d D N β))
      ≤ ∫ _u : FieldSpace d D N, (1 : ℝ) ∂(dgffMeasure d D N β) :=
        integral_mono (integrable_selfRepellingWeight hγ) (integrable_const 1)
          (selfRepellingWeight_le_one hγ)
    _ = 1 := by simp

/-- Strict positivity `0 < partitionFunction d D N β γ` for `0 ≤ γ`. -/
theorem partitionFunction_pos {d D N : ℕ} (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < partitionFunction d D N β γ := by
  rw [partitionFunction_def,
    integral_pos_iff_support_of_nonneg (fun u ↦ (selfRepellingWeight_pos d D N γ u).le)
      (integrable_selfRepellingWeight hγ)]
  have hsupp : Function.support (selfRepellingWeight d D N γ) = Set.univ := by
    ext u
    simp [(selfRepellingWeight_pos d D N γ u).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Weakly self-avoiding DGFF Gibbs measure `Q_{N,d,D,β,γ}` (`\eqref{eq:def-Q}`). -/
def selfRepellingMeasure (d D N : ℕ) (β γ : ℝ) : Measure (FieldSpace d D N) :=
  (dgffMeasure d D N β).withDensity (fun u ↦
    ENNReal.ofReal ((partitionFunction d D N β γ)⁻¹ * selfRepellingWeight d D N γ u))

/-- Definitional unfolding of `selfRepellingMeasure`. -/
theorem selfRepellingMeasure_def (d D N : ℕ) (β γ : ℝ) :
    selfRepellingMeasure d D N β γ =
      (dgffMeasure d D N β).withDensity (fun u ↦
        ENNReal.ofReal ((partitionFunction d D N β γ)⁻¹ * selfRepellingWeight d D N γ u)) :=
  rfl

/-- Evaluation of `selfRepellingMeasure d D N β γ` on measurable sets (`\eqref{eq:def-Q}`). -/
theorem selfRepellingMeasure_apply_eq {d D N : ℕ} (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {A : Set (FieldSpace d D N)} (hA : MeasurableSet A) :
    selfRepellingMeasure d D N β γ A =
      ENNReal.ofReal ((partitionFunction d D N β γ)⁻¹ *
        ∫ u in A, selfRepellingWeight d D N γ u ∂(dgffMeasure d D N β)) := by
  rw [selfRepellingMeasure_def, withDensity_apply _ hA]
  have hint :
      IntegrableOn (fun u ↦ (partitionFunction d D N β γ)⁻¹ * selfRepellingWeight d D N γ u) A
        (dgffMeasure d D N β) :=
    ((integrable_selfRepellingWeight hγ).const_mul _).integrableOn
  have hnn : 0 ≤ᶠ[ae ((dgffMeasure d D N β).restrict A)]
      fun u ↦ (partitionFunction d D N β γ)⁻¹ * selfRepellingWeight d D N γ u :=
    Filter.Eventually.of_forall fun u ↦
      mul_nonneg (inv_nonneg.mpr (partitionFunction_pos β hγ).le)
        (selfRepellingWeight_pos d D N γ u).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul]

/-- Real-valued probability `Q_{N,d,D,β,γ}(A)` for measurable `A` (`\eqref{eq:def-Q}`). -/
theorem selfRepellingMeasure_real_apply_eq {d D N : ℕ} (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {A : Set (FieldSpace d D N)} (hA : MeasurableSet A) :
    (selfRepellingMeasure d D N β γ).real A =
      (partitionFunction d D N β γ)⁻¹ *
        ∫ u in A, selfRepellingWeight d D N γ u ∂(dgffMeasure d D N β) := by
  rw [Measure.real, selfRepellingMeasure_apply_eq β hγ hA, ENNReal.toReal_ofReal]
  exact mul_nonneg (inv_nonneg.mpr (partitionFunction_pos β hγ).le)
    (setIntegral_nonneg hA fun u _ ↦ (selfRepellingWeight_pos d D N γ u).le)

/-- `selfRepellingMeasure d D N β γ` is a probability measure for `0 ≤ γ`. -/
theorem isProbabilityMeasure_selfRepellingMeasure {d D N : ℕ} (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (selfRepellingMeasure d D N β γ) where
  measure_univ := by
    rw [selfRepellingMeasure_apply_eq β hγ MeasurableSet.univ, setIntegral_univ,
      ← partitionFunction_def, inv_mul_cancel₀ (partitionFunction_pos β hγ).ne',
      ENNReal.ofReal_one]

/-- Upper bound `Q_N(A) ≤ Z_N^{-1} P_N(A)` since `0 < ℰ_N ≤ 1` (`\eqref{q-n-k}`). -/
theorem selfRepellingMeasure_real_le_inv_mul {d D N : ℕ} (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {A : Set (FieldSpace d D N)} (hA : MeasurableSet A) :
    (selfRepellingMeasure d D N β γ).real A ≤
      (partitionFunction d D N β γ)⁻¹ * (dgffMeasure d D N β).real A := by
  rw [selfRepellingMeasure_real_apply_eq β hγ hA]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (partitionFunction_pos β hγ).le)
  calc
    (∫ u in A, selfRepellingWeight d D N γ u ∂(dgffMeasure d D N β))
      ≤ ∫ _u in A, (1 : ℝ) ∂(dgffMeasure d D N β) :=
        setIntegral_mono_on (integrable_selfRepellingWeight hγ).integrableOn
          (integrable_const (1 : ℝ)).integrableOn hA fun u _ ↦ selfRepellingWeight_le_one hγ u
    _ = (dgffMeasure d D N β).real A := by simp

/-- Effective radius `R_N(u) = max_{w, z ∈ S_N^d} ‖u(z) - u(w)‖` (Section 1.2). -/
def effectiveRadius (d D N : ℕ) (u : FieldSpace d D N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : CubePoint d N × CubePoint d N ↦ ‖u p.1 - u p.2‖

/-- Definitional unfolding of `effectiveRadius`. -/
theorem effectiveRadius_def (d D N : ℕ) (u : FieldSpace d D N) :
    effectiveRadius d D N u =
      Finset.univ.sup' Finset.univ_nonempty fun p : CubePoint d N × CubePoint d N ↦
        ‖u p.1 - u p.2‖ :=
  rfl

/-- Nonnegativity of `effectiveRadius`. -/
theorem effectiveRadius_nonneg (d D N : ℕ) (u : FieldSpace d D N) :
    0 ≤ effectiveRadius d D N u := by
  rw [effectiveRadius_def]
  exact le_sup'_of_le _ (Finset.mem_univ (CubePoint.zero d N, CubePoint.zero d N)) (norm_nonneg _)

/-- Every pairwise Euclidean distance `‖u z - u w‖` is bounded by `effectiveRadius d D N u`. -/
theorem norm_sub_le_effectiveRadius (d D N : ℕ) (u : FieldSpace d D N) (z w : CubePoint d N) :
    ‖u z - u w‖ ≤ effectiveRadius d D N u := by
  rw [effectiveRadius_def]
  exact Finset.le_sup' (fun p : CubePoint d N × CubePoint d N ↦ ‖u p.1 - u p.2‖)
    (Finset.mem_univ (z, w))

/-- Every coordinate difference `|(u z)_i - (u w)_i|` is bounded by `effectiveRadius d D N u`. -/
theorem abs_coord_sub_le_effectiveRadius (d D N : ℕ) (u : FieldSpace d D N) (i : Fin D)
    (z w : CubePoint d N) :
    |(u z).ofLp i - (u w).ofLp i| ≤ effectiveRadius d D N u := by
  have hcoord : |(u z).ofLp i - (u w).ofLp i| = ‖(u z - u w).ofLp i‖ := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
  rw [hcoord]
  exact (PiLp.norm_apply_le (u z - u w) i).trans (norm_sub_le_effectiveRadius d D N u z w)

/-- Strict upper bound equivalence for `effectiveRadius`. -/
theorem effectiveRadius_lt_iff {d D N : ℕ} {u : FieldSpace d D N} {r : ℝ} :
    effectiveRadius d D N u < r ↔ ∀ z w : CubePoint d N, ‖u z - u w‖ < r := by
  rw [effectiveRadius_def, Finset.sup'_lt_iff]
  exact ⟨fun h z w ↦ h (z, w) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- Continuity of `effectiveRadius d D N`. -/
theorem continuous_effectiveRadius (d D N : ℕ) :
    Continuous (effectiveRadius d D N) := by
  have hgen :
      ∀ (s : Finset (CubePoint d N × CubePoint d N)) (hs : s.Nonempty),
        Continuous fun u : FieldSpace d D N ↦ s.sup' hs fun p ↦ ‖u p.1 - u p.2‖ := by
    intro s
    refine Finset.induction_on s (fun h ↦ by simp at h) fun p s hp ih _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ((continuous_apply p.1).sub (continuous_apply p.2)).norm
    · have heq :
          (fun u : FieldSpace d D N ↦
            (insert p s).sup' (Finset.insert_nonempty p s) fun q ↦ ‖u q.1 - u q.2‖) =
          fun u ↦ max ‖u p.1 - u p.2‖ (s.sup' hs fun q ↦ ‖u q.1 - u q.2‖) := by
        ext u
        rw [Finset.sup'_insert hs]
      rw [heq]
      exact (((continuous_apply p.1).sub (continuous_apply p.2)).norm).max (ih hs)
  exact hgen Finset.univ Finset.univ_nonempty

/-- Measurability of `effectiveRadius d D N`. -/
theorem measurable_effectiveRadius (d D N : ℕ) :
    Measurable (effectiveRadius d D N) :=
  (continuous_effectiveRadius d D N).measurable

end SelfRepellingGibbs

end Papers.arxiv_2112_13007
