module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2110_11119.SturmLiouvilleRegularity

/-!
# Classical Eigenfunction Properties, Ground-State Simplicity, and Lower Bound

This module records the classical $C^\infty([0, 1])$ regularity, homogeneous Neumann boundary
conditions, pointwise Sturm--Liouville differential equation, and integrated mean identity for
`eigenfunc V n`, proves ground-state simplicity $\mu_0 < \mu_1$, uniqueness of strictly positive
eigenfunctions in `posH1Set`, the sharp lower bound `groundMin V * spatialMean v₀ ≤
fourierCoeff V 0 v₀` on `posH1Set`, and a concrete smooth counterexample refuting the paper's
equality claim in `\label{c0}`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.11119».contDiffOn_eigenfunc`,
  `Papers.«arxiv-2110.11119».continuousOn_eigenfunc`,
  `Papers.«arxiv-2110.11119».derivWithin_eigenfunc_zero`,
  `Papers.«arxiv-2110.11119».derivWithin_eigenfunc_one`,
  `Papers.«arxiv-2110.11119».derivWithin_eigenfunc_eq_integral`,
  `Papers.«arxiv-2110.11119».secondDerivWithin_eigenfunc_sub_mul_eq`,
  `Papers.«arxiv-2110.11119».isSturmLiouvilleSolOn_eigenfunc`,
  `Papers.«arxiv-2110.11119».eigenval_mul_spatialMean_eigenfuncH1`,
  `Papers.«arxiv-2110.11119».spatialMean_eigenfuncH1_eq_div_eigenval`
* `Papers.«arxiv-2110.11119».groundMin`, `Papers.«arxiv-2110.11119».groundMin_pos`,
  `Papers.«arxiv-2110.11119».groundMin_mul_spatialMean_le_fourierCoeff_zero`,
  `Papers.«arxiv-2110.11119».fourierCoeff_zero_pos_of_mem_posH1Set`,
  `Papers.«arxiv-2110.11119».exists_pos_and_exists_neg_eigenfunc`,
  `Papers.«arxiv-2110.11119».eigenval_zero_lt_one`,
  `Papers.«arxiv-2110.11119».eq_eigenval_zero_and_smul_of_mem_posH1Set`,
  `Papers.«arxiv-2110.11119».fourierCoeff_zero_ne_groundMin_mul_spatialMean_one_add_sq`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.1.3 Eq. (8) `\label{vpH}`: classical smoothness, Neumann BCs, and Sturm--Liouville ODE.
* Section 4.1.3 `\label{e0>0}`, `\label{c0}`, `\label{steadyN}`, and Section 6.6 `\label{c0m0}`:
  ground-state minimum $m_0 > 0$, simplicity $\mu_0 < \mu_1$, positive eigenfunction uniqueness,
  and the lower bound $c_0(v_0) \ge m_0 \int_0^1 v_0$.

## Formalization notes

* Section 4.1.3, Eq. `\label{c0}` (`arXiv:2110.11119v1`) writes the equality
  $c_0(v_0) = m_0 \int_0^1 v_0(x)\,dx > 0$ for all $v_0 \in \mathcal{P}_+$, where
  $m_0 = \inf_{[0, 1]} e_0(x) > 0$. In general, since $e_0(x) \ge m_0$ on $[0, 1]$, one obtains
  the inequality $c_0(v_0) \ge m_0 \int_0^1 v_0(x)\,dx > 0$ (as used in Section 6.6,
  `\label{c0m0}`). Equality fails whenever $V$ is nonconstant on $[0, 1]$:
  `fourierCoeff_zero_ne_groundMin_mul_spatialMean_one_add_sq` proves that for
  $V(x) = 1 + x^2$ and $v_0 \equiv 1 \in \mathcal{P}_1 \subset \mathcal{P}_+$,
  $c_0(v_0) \ne m_0 \int_0^1 v_0(x)\,dx$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

open scoped Papers.arxiv_2110_11119

section ClassicalRegularity

private lemma weak_eigen_eigenfuncH1 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ)
    (w : H1UnitInterval) :
    schrodingerForm V hV (eigenfuncH1 V n) w =
      eigenval V n * ⟪TauCeti.W1p.value (eigenfuncH1 V n), TauCeti.W1p.value w⟫_ℝ := by
  simpa only [← eigenfuncL2_def] using schrodingerForm_eigenfuncH1 hV n w

/-- Smoothness `ContDiffOn ℝ ∞ (eigenfunc V n) (Icc 0 1)` for every eigenfunction. -/
theorem contDiffOn_eigenfunc {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    ContDiffOn ℝ ∞ (eigenfunc V n) (Icc (0 : ℝ) 1) := by
  rw [eigenfunc_def]
  exact (classical_regularity_of_weak_eigen hV (weak_eigen_eigenfuncH1 hV n)).1

/-- Continuity `ContinuousOn (eigenfunc V n) (Icc 0 1)` for every eigenfunction. -/
theorem continuousOn_eigenfunc {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    ContinuousOn (eigenfunc V n) (Icc (0 : ℝ) 1) :=
  (contDiffOn_eigenfunc hV n).continuousOn

/-- Homogeneous Neumann boundary condition `e_n'(0) = 0`. -/
theorem derivWithin_eigenfunc_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1) 0 = 0 := by
  rw [eigenfunc_def]
  exact (classical_regularity_of_weak_eigen hV (weak_eigen_eigenfuncH1 hV n)).2.1

/-- Homogeneous Neumann boundary condition `e_n'(1) = 0`. -/
theorem derivWithin_eigenfunc_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1) 1 = 0 := by
  rw [eigenfunc_def]
  exact (classical_regularity_of_weak_eigen hV (weak_eigen_eigenfuncH1 hV n)).2.2.1

/-- Integral formula for the first derivative of `eigenfunc V n`. -/
theorem derivWithin_eigenfunc_eq_integral {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1) x =
      ∫ ξ in (0 : ℝ)..x, (V ξ - eigenval V n) * eigenfunc V n ξ := by
  rw [eigenfunc_def]
  exact (classical_regularity_of_weak_eigen hV (weak_eigen_eigenfuncH1 hV n)).2.2.2.1 x hx

/-- Pointwise classical Sturm--Liouville eigenvalue equation on `[0, 1]`:
$e_n''(x) - V(x) e_n(x) = -\mu_n e_n(x)$. -/
theorem secondDerivWithin_eigenfunc_sub_mul_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
        V x * eigenfunc V n x =
      -(eigenval V n) * eigenfunc V n x := by
  rw [eigenfunc_def]
  exact (classical_regularity_of_weak_eigen hV (weak_eigen_eigenfuncH1 hV n)).2.2.2.2.2 x hx

/-- First-order Sturm--Liouville quasi-derivative system `ODE.IsSturmLiouvilleSolOn` on `[0, 1]`
for `(eigenfunc V n, derivWithin (eigenfunc V n) (Icc 0 1))`. -/
theorem isSturmLiouvilleSolOn_eigenfunc {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ)) (fun x ↦ eigenval V n - V x)
      (eigenfunc V n) (derivWithin (eigenfunc V n) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
  rw [eigenfunc_def]
  have h := (classical_regularity_of_weak_eigen hV (weak_eigen_eigenfuncH1 hV n)).2.2.2.2.1
  exact ODE.isSturmLiouvilleSolOn_iff.mpr fun x hx ↦
    ⟨zero_lt_one, by simpa only [div_one] using (h x hx).1,
      (h x hx).2.congr_deriv (by ring)⟩

/-- Integrated mean identity $\mu_n \int_0^1 e_n(\xi)\,d\xi = \int_0^1 V(\xi) e_n(\xi)\,d\xi$. -/
theorem eigenval_mul_spatialMean_eigenfuncH1 {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    eigenval V n * spatialMean (eigenfuncH1 V n) =
      ∫ ξ in (0 : ℝ)..1, V ξ * eigenfunc V n ξ := by
  have h : ∫ ξ in (0 : ℝ)..1, (V ξ - eigenval V n) * eigenfunc V n ξ = 0 := by
    rw [eigenfunc_def]
    exact primitive_eigen_eq_zero_at_one hV (weak_eigen_eigenfuncH1 hV n)
  have hc1 : IntervalIntegrable (fun ξ ↦ V ξ * eigenfunc V n ξ) volume 0 1 :=
    (hV.continuousOn.mul (continuousOn_eigenfunc hV n)).intervalIntegrable_of_Icc zero_le_one
  have hc2 : IntervalIntegrable (fun ξ ↦ eigenval V n * eigenfunc V n ξ) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_eigenfunc hV n)).intervalIntegrable_of_Icc zero_le_one
  have hsub : ∫ ξ in (0 : ℝ)..1, (V ξ - eigenval V n) * eigenfunc V n ξ =
      (∫ ξ in (0 : ℝ)..1, V ξ * eigenfunc V n ξ) -
      eigenval V n * ∫ ξ in (0 : ℝ)..1, eigenfunc V n ξ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rw [spatialMean_eq_intervalIntegral_evalH1, eigenfunc_def]
  rw [eigenfunc_def] at h hsub
  linarith [h, hsub]

/-- `L²(0, 1)` inner product form of the integrated mean identity. -/
theorem spatialMean_eigenfuncH1_eq_div_eigenval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (n : ℕ) :
    spatialMean (eigenfuncH1 V n) =
      fourierCoeffL2 V n (potentialL2 V hV.continuousOn) / eigenval V n := by
  rw [eq_div_iff (eigenval_pos hV n).ne', mul_comm, eigenval_mul_spatialMean_eigenfuncH1 hV n,
    fourierCoeffL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_l2OfContinuousOn V hV.continuousOn] with x hx
  rw [potentialL2_def, hx, mul_comm]

end ClassicalRegularity

section GroundState

/-- Ground-state minimum $m_0 = \inf_{x \in [0, 1]} e_0(x)$. -/
def groundMin (V : ℝ → ℝ) : ℝ := infH1 (eigenfuncH1 V 0)

/-- Unfolding identity for `groundMin`. -/
theorem groundMin_def (V : ℝ → ℝ) : groundMin V = infH1 (eigenfuncH1 V 0) := by rfl

/-- Strict positivity `0 < groundMin V` of the ground-state minimum on `[0, 1]`. -/
theorem groundMin_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) : 0 < groundMin V :=
  infH1_pos_of_mem_posH1Set (eigenfuncH1_zero_mem_posH1Set hV)

/-- Pointwise lower bound `groundMin V ≤ eigenfunc V 0 x` on `[0, 1]`. -/
theorem groundMin_le_eigenfunc_zero (V : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    groundMin V ≤ eigenfunc V 0 x := by
  rw [groundMin_def, eigenfunc_apply, Set.projIcc_of_mem zero_le_one hx]
  exact infH1_le_evalH1 (eigenfuncH1 V 0) ⟨x, hx⟩

/-- Strict positivity of the spatial mean `0 < spatialMean (eigenfuncH1 V 0)`. -/
theorem spatialMean_eigenfuncH1_zero_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    0 < spatialMean (eigenfuncH1 V 0) :=
  spatialMean_pos_of_mem_posH1Set (eigenfuncH1_zero_mem_posH1Set hV)

/-- Sharp lower bound `groundMin V * spatialMean v₀ ≤ fourierCoeff V 0 v₀` on `posH1Set`. -/
theorem groundMin_mul_spatialMean_le_fourierCoeff_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    groundMin V * spatialMean v₀ ≤ fourierCoeff V 0 v₀ := by
  rw [spatialMean_eq_intervalIntegral_evalH1, fourierCoeff_eq_intervalIntegral,
    ← intervalIntegral.integral_const_mul]
  have hc1 : IntervalIntegrable
      (fun x ↦ groundMin V * evalH1 v₀ (Set.projIcc 0 1 zero_le_one x)) volume 0 1 :=
    (continuous_const.mul ((evalH1 v₀).continuous.comp continuous_projIcc)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable
      (fun x ↦ eigenfunc V 0 x * evalH1 v₀ (Set.projIcc 0 1 zero_le_one x)) volume 0 1 :=
    ((continuousOn_eigenfunc hV 0).mul
      ((evalH1 v₀).continuous.comp continuous_projIcc).continuousOn).intervalIntegrable_of_Icc
        zero_le_one
  exact intervalIntegral.integral_mono_on zero_le_one hc1 hc2 fun x hx ↦
    mul_le_mul_of_nonneg_right (groundMin_le_eigenfunc_zero V hx) (hv₀ _).le

/-- Strict positivity `0 < fourierCoeff V 0 v₀` for every `v₀ ∈ posH1Set`. -/
theorem fourierCoeff_zero_pos_of_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) :
    0 < fourierCoeff V 0 v₀ :=
  (mul_pos (groundMin_pos hV) (spatialMean_pos_of_mem_posH1Set hv₀)).trans_le
    (groundMin_mul_spatialMean_le_fourierCoeff_zero hV hv₀)

/-- Lower bound `groundMin V ≤ fourierCoeff V 0 v₀` on `unitMeanPosH1Set`. -/
theorem groundMin_le_fourierCoeff_zero_of_mem_unitMeanPosH1Set {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) :
    groundMin V ≤ fourierCoeff V 0 v₀ := by
  have h := groundMin_mul_spatialMean_le_fourierCoeff_zero hV hv₀.1
  rwa [hv₀.2, mul_one] at h

/-- Every higher eigenfunction `eigenfunc V n` (`n ≠ 0`) changes sign on `(0, 1)`. -/
theorem exists_pos_and_exists_neg_eigenfunc {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {n : ℕ}
    (hn : n ≠ 0) :
    (∃ x ∈ Ioo (0 : ℝ) 1, 0 < eigenfunc V n x) ∧
    (∃ y ∈ Ioo (0 : ℝ) 1, eigenfunc V n y < 0) := by
  have horth : ∫ x in (0 : ℝ)..1, eigenfunc V 0 x * eigenfunc V n x = 0 := by
    have h := inner_eigenfuncL2_eq_zero hV hn.symm
    rw [← fourierCoeffL2_apply, fourierCoeffL2_eq_intervalIntegral] at h
    refine (Eq.trans ?_ h)
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_evalH1 (eigenfuncH1 V n)] with x hx
    simp only [eigenfuncL2_def, hx, eigenfunc_apply]
  have hne_zero_ioo : ∃ z ∈ Ioo (0 : ℝ) 1, eigenfunc V n z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero_icc : ∀ z ∈ Icc (0 : ℝ) 1, eigenfunc V n z = 0 :=
      EqOn.of_subset_closure hall (continuousOn_eigenfunc hV n) continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge
    exact eigenfuncH1_ne_zero hV n <| evalH1_injective <| by
      ext z
      simpa only [eigenfunc_apply, Set.projIcc_of_mem zero_le_one z.property, map_zero,
        ContinuousMap.zero_apply] using hzero_icc z.val z.property
  have hsign_contra : ∀ (c : ℝ), c ≠ 0 →
      (∀ x ∈ Ioo (0 : ℝ) 1, c * eigenfunc V n x ≤ 0) → False := by
    intro c hc hle_ioo
    have hle_icc : ∀ x ∈ Icc (0 : ℝ) 1, c * eigenfunc V n x ≤ 0 := by
      intro x hx; by_contra hgt
      have hmem : ∀ᶠ y in 𝓝[Ioo (0 : ℝ) 1] x, 0 < c * eigenfunc V n y :=
        ((continuousOn_const.mul (continuousOn_eigenfunc hV n)) x hx).eventually
          (Ioi_mem_nhds (not_le.mp hgt)) |>.filter_mono (nhdsWithin_mono x Ioo_subset_Icc_self)
      have : (𝓝[Ioo (0 : ℝ) 1] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hx)
      obtain ⟨y, hy_pos, hy_ioo⟩ := (hmem.and self_mem_nhdsWithin).exists
      linarith [hle_ioo y hy_ioo]
    obtain ⟨z, hz, hzne⟩ := hne_zero_ioo
    have hneg_z : c * eigenfunc V n z < 0 := lt_of_le_of_ne (hle_ioo z hz) (mul_ne_zero hc hzne)
    have hpos_int := intervalIntegral.integral_pos
      (f := fun x ↦ -(c * (eigenfunc V 0 x * eigenfunc V n x))) zero_lt_one
      ((continuousOn_const.mul ((continuousOn_eigenfunc hV 0).mul
        (continuousOn_eigenfunc hV n))).neg)
      (fun x hx ↦ by
        have hxI : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
        nlinarith [eigenfunc_zero_pos hV hxI, hle_icc x hxI])
      ⟨z, Ioo_subset_Icc_self hz, by
        nlinarith [eigenfunc_zero_pos hV (Ioo_subset_Icc_self hz), hneg_z]⟩
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, horth, mul_zero,
      neg_zero] at hpos_int
    exact lt_irrefl 0 hpos_int
  refine ⟨?_, ?_⟩
  · by_contra hno; push Not at hno
    exact hsign_contra 1 one_ne_zero fun x hx ↦ by simpa using hno x hx
  · by_contra hno; push Not at hno
    exact hsign_contra (-1) (by norm_num) fun x hx ↦ by linarith [hno x hx]

/-- Higher eigenfunctions (`n ≠ 0`) do not belong to `posH1Set`. -/
theorem eigenfuncH1_not_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {n : ℕ}
    (hn : n ≠ 0) : eigenfuncH1 V n ∉ posH1Set := by
  intro hmem
  obtain ⟨_, y, hy, hy_neg⟩ := exists_pos_and_exists_neg_eigenfunc hV hn
  have hy_pos : 0 < eigenfunc V n y := by
    simpa only [eigenfunc_apply, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)] using
      hmem ⟨y, Ioo_subset_Icc_self hy⟩
  linarith

/-- Simplicity of the ground eigenvalue: `eigenval V 0 < eigenval V 1`. -/
theorem eigenval_zero_lt_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    eigenval V 0 < eigenval V 1 := by
  refine lt_of_le_of_ne (monotone_eigenval hV (Nat.zero_le 1)) ?_
  intro heq
  set a : ℝ := eigenfunc V 1 0
  set b : ℝ := eigenfunc V 0 0
  have hb : b ≠ 0 := (eigenfunc_zero_pos hV (left_mem_Icc.2 zero_le_one)).ne'
  set w : H1UnitInterval := a • eigenfuncH1 V 0 - b • eigenfuncH1 V 1
  have hweak : ∀ v : H1UnitInterval,
      schrodingerForm V hV w v =
        eigenval V 0 * ⟪TauCeti.W1p.value w, TauCeti.W1p.value v⟫_ℝ := fun v ↦ by
    have hval : TauCeti.W1p.value w = a • eigenfuncL2 V 0 - b • eigenfuncL2 V 1 := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, map_smul, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, eigenfuncL2_def, eigenfuncL2_def]
    rw [hval, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      schrodingerForm_eigenfuncH1 hV 0 v, schrodingerForm_eigenfuncH1 hV 1 v, ← heq]
    ring
  let ew : ℝ → ℝ := fun x ↦ evalH1 w (Set.projIcc 0 1 zero_le_one x)
  obtain ⟨_, hbc0, _, _, hderiv, _⟩ := classical_regularity_of_weak_eigen hV hweak
  have hsl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ)) (fun x ↦ eigenval V 0 - V x)
      ew (derivWithin ew (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun x hx ↦
      ⟨zero_lt_one, by simpa only [div_one] using (hderiv x hx).1,
        (hderiv x hx).2.congr_deriv (by ring)⟩
  have hew0 : ew 0 = 0 := by
    simp only [ew, w, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ← eigenfunc_apply, a, b]; ring
  have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (continuousOn_const.sub hV.continuousOn) hsl (left_mem_Icc.2 zero_le_one) hew0 hbc0
  have hw0 : w = 0 := evalH1_injective <| by
    ext x
    simpa only [ew, Set.projIcc_of_mem zero_le_one x.property, map_zero,
      ContinuousMap.zero_apply] using (hzero x.val x.property).1
  have hc1 := congrArg (fourierCoeff V 1) hw0
  simp only [w, map_sub, map_smul, map_zero, smul_eq_mul,
    fourierCoeff_eigenfuncH1 hV 1 0, fourierCoeff_eigenfuncH1 hV 1 1,
    one_ne_zero, ite_false, ite_true, mul_zero, mul_one, zero_sub, neg_eq_zero] at hc1
  exact hb hc1

/-- Uniqueness of strictly positive eigenfunctions in `posH1Set`. -/
theorem eq_eigenval_zero_and_smul_of_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {s : H1UnitInterval} {μ : ℝ} (hs : s ∈ posH1Set)
    (heig : ∀ w : H1UnitInterval,
      schrodingerForm V hV s w = μ * ⟪TauCeti.W1p.value s, TauCeti.W1p.value w⟫_ℝ) :
    μ = eigenval V 0 ∧ s = fourierCoeff V 0 s • eigenfuncH1 V 0 := by
  have hc0_pos : 0 < fourierCoeff V 0 s := fourierCoeff_zero_pos_of_mem_posH1Set hV hs
  have htest : ∀ n : ℕ, (μ - eigenval V n) * fourierCoeff V n s = 0 := fun n ↦ by
    have h1 := heig (eigenfuncH1 V n)
    have h2 := schrodingerForm_eigenfuncH1 hV n s
    rw [schrodingerForm_symm hV s (eigenfuncH1 V n), h2, ← fourierCoeff_apply, ← eigenfuncL2_def,
      real_inner_comm (eigenfuncL2 V n) (TauCeti.W1p.value s), ← fourierCoeff_apply] at h1
    linarith
  have hμ : μ = eigenval V 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (htest 0)).resolve_right hc0_pos.ne')
  have hcn_zero : ∀ n : ℕ, n ≠ 0 → fourierCoeff V n s = 0 := fun n hn ↦ by
    have hlt : eigenval V 0 < eigenval V n :=
      (eigenval_zero_lt_one hV).trans_le (monotone_eigenval hV (Nat.one_le_iff_ne_zero.mpr hn))
    have h := htest n
    rw [hμ] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hlt.ne)
  refine ⟨hμ, (hasSum_fourierCoeff_smul_eigenfuncH1 hV s).unique
    (hasSum_single 0 fun n hn ↦ by rw [hcn_zero n hn, zero_smul])⟩

/-- Counterexample showing that exact equality in `c₀(v₀) = m₀ ∫₀¹ v₀` fails for nonconstant
potentials: for `V(x) = 1 + x²` and `v₀ ≡ 1 ∈ unitMeanPosH1Set ⊆ posH1Set`,
`fourierCoeff V 0 v₀ ≠ groundMin V * spatialMean v₀`. -/
theorem fourierCoeff_zero_ne_groundMin_mul_spatialMean_one_add_sq :
    fourierCoeff (fun x : ℝ ↦ 1 + x ^ 2) 0 (TauCeti.W1p.const 1) ≠
      groundMin (fun x : ℝ ↦ 1 + x ^ 2) * spatialMean (TauCeti.W1p.const 1) := by
  let V : ℝ → ℝ := fun x ↦ 1 + x ^ 2
  have hV : IsRegularPosPotential V := isRegularPosPotential_one_add_sq
  intro heq
  have hdiff_int : ∫ x in (0 : ℝ)..1, (eigenfunc V 0 x - groundMin V) = 0 := by
    have h1 : fourierCoeff V 0 (TauCeti.W1p.const 1) = ∫ x in (0 : ℝ)..1, eigenfunc V 0 x := by
      rw [fourierCoeff_eq_intervalIntegral]; simp
    have h2 : groundMin V * spatialMean (TauCeti.W1p.const 1) =
        ∫ _ in (0 : ℝ)..1, groundMin V := by simp
    rw [intervalIntegral.integral_sub
      ((continuousOn_eigenfunc hV 0).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, ← h1, ← h2, heq, sub_self]
  have hconst : ∀ x ∈ Icc (0 : ℝ) 1, eigenfunc V 0 x = groundMin V := by
    intro x hx; by_contra hne
    have hpos := intervalIntegral.integral_pos (f := fun t ↦ eigenfunc V 0 t - groundMin V)
      zero_lt_one ((continuousOn_eigenfunc hV 0).sub continuousOn_const)
      (fun t ht ↦ sub_nonneg.mpr (groundMin_le_eigenfunc_zero V (Ioc_subset_Icc_self ht)))
      ⟨x, hx, sub_pos.mpr (lt_of_le_of_ne (groundMin_le_eigenfunc_zero V hx) (Ne.symm hne))⟩
    linarith
  have hde0 : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (eigenfunc V 0) (Icc (0 : ℝ) 1) x = 0 :=
    fun x hx ↦
      ((hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (groundMin V)).congr
        hconst (hconst x hx)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hd2e0 : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin (eigenfunc V 0) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x = 0 :=
    fun x hx ↦
      ((hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)).congr hde0 (hde0 x hx)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
  have hode0 := secondDerivWithin_eigenfunc_sub_mul_eq hV 0 (left_mem_Icc.2 zero_le_one)
  have hode1 := secondDerivWithin_eigenfunc_sub_mul_eq hV 0 (right_mem_Icc.2 zero_le_one)
  rw [hd2e0 0 (left_mem_Icc.2 zero_le_one), hconst 0 (left_mem_Icc.2 zero_le_one), zero_sub]
    at hode0
  rw [hd2e0 1 (right_mem_Icc.2 zero_le_one), hconst 1 (right_mem_Icc.2 zero_le_one), zero_sub]
    at hode1
  have hm0 : groundMin V ≠ 0 := (groundMin_pos hV).ne'
  have hV0 : V 0 = eigenval V 0 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : (V 0 - eigenval V 0) * groundMin V = 0)).resolve_right hm0)
  have hV1 : V 1 = eigenval V 0 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : (V 1 - eigenval V 0) * groundMin V = 0)).resolve_right hm0)
  have h01 : V 0 = V 1 := hV0.trans hV1.symm
  norm_num [V] at h01

end GroundState

end Papers.arxiv_2110_11119
