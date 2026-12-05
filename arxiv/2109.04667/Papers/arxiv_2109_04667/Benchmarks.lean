module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing He, Jingwei Hu, and Zhennan Zhou, "A Structure Preserving Numerical Scheme for Fokker-Planck
Equations of Structured Neural Networks with Learning Rules", arXiv:2109.04667v2,
https://arxiv.org/abs/2109.04667v2 (also SIAM J. Sci. Comput., 2022,
https://doi.org/10.1137/21m1445600). Original paper copyright (c) 2021 the authors, licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/, provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2109_04667.Asymptotics
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Numerical Benchmarks, Hermite Basis Bridge, and Concrete Witnesses (arXiv:2109.04667v2)

Formalization of the concrete model configurations, initial/input data, Hermite orthonormal input
family, bounded firing interaction function, and concrete benchmark witnesses from Section 4
(eqs. (4.7)–(4.12)) of Qing He, Jingwei Hu, and Zhennan Zhou, *A Structure Preserving Numerical
Scheme for Fokker--Planck Equations of Structured Neural Networks with Learning Rules*
(`arXiv:2109.04667v2`, `update_2022Apr21.tex`):

1. **Section 4.1–4.2 inhibitory grids and initial/input data**: `benchInhibGrid`,
   `benchOOAGrid`, `benchAPGrid`, `benchInhibCoeffs`, `benchOOAGrid_geometry`,
   `benchAPGrid_geometry`, compactly supported nonnegative initial density `pInit` (eq. (4.7)),
   and positive Gaussian-type input `doublePeakInput` (eq. (4.8)).
2. **Section 4.3 Hermite basis bridge**: `hermiteInput` (eq. (4.9)), `hermiteInputPos`
   (eq. (4.11)), `inhibLearningK`, exact agreement of `TauCeti.hermiteFunction` with the paper's
   $\psi_0$, $\psi_1$, and three-term recursion (eq. (4.10), `hermitePsi_zero`, `hermitePsi_one`,
   `hermitePsi_rec`), and orthonormal completeness in $L^2(\mathbb{R})$ via
   `TauCeti.hermiteHilbertBasis`.
3. **Section 4.4 bounded excitatory firing rate**: `boundedSigma` (eq. (4.12)) for $k = 1$
   and $k = 3$, nonnegativity, strict upper bound $0 \le \sigma(\overline{N}) < k$ on
   $\overline{N} \ge 0$, and continuity on $[0, \infty)$.
4. **Joint benchmark witnesses**: concrete verification on computational grids that all hypotheses
   of mass conservation, positive 1D kernel, M-matrix monotonicity, and positivity preservation
   hold simultaneously (`bench_joint_witness`), together with quasi-steady and $v$-FI existence for
   bounded $\sigma(\overline{N}) = \overline{N} / (1 + \overline{N})$
   (`bench_excit_steady_witness`) and unique asymptotic-preserving convergence
   (`bench_const_sigma_ap_witness`).

## Main declarations

- `Papers.arxiv_2109_04667.benchInhibGrid`, `Papers.arxiv_2109_04667.benchOOAGrid`,
  `Papers.arxiv_2109_04667.benchAPGrid`, `Papers.arxiv_2109_04667.benchInhibCoeffs`,
  `Papers.arxiv_2109_04667.benchOOAGrid_geometry`, `Papers.arxiv_2109_04667.benchAPGrid_geometry`
- `Papers.arxiv_2109_04667.pInit`, `Papers.arxiv_2109_04667.pInit_nonneg`,
  `Papers.arxiv_2109_04667.doublePeakInput`, `Papers.arxiv_2109_04667.doublePeakInput_pos`
- `Papers.arxiv_2109_04667.hermiteInput`, `Papers.arxiv_2109_04667.hermiteInputPos`,
  `Papers.arxiv_2109_04667.inhibLearningK`, `Papers.arxiv_2109_04667.hermitePsi_zero`,
  `Papers.arxiv_2109_04667.hermitePsi_one`, `Papers.arxiv_2109_04667.hermitePsi_rec`,
  `Papers.arxiv_2109_04667.hermiteHilbertBasisL2`
- `Papers.arxiv_2109_04667.boundedSigma`, `Papers.arxiv_2109_04667.benchExcitSteadyCoeffs`,
  `Papers.arxiv_2109_04667.benchExcitUnsteadyCoeffs`,
  `Papers.arxiv_2109_04667.boundedSigma_nonneg`,
  `Papers.arxiv_2109_04667.boundedSigma_lt_of_nonneg`,
  `Papers.arxiv_2109_04667.continuousOn_boundedSigma`
- `Papers.arxiv_2109_04667.bench_joint_witness`,
  `Papers.arxiv_2109_04667.bench_excit_steady_witness`,
  `Papers.arxiv_2109_04667.bench_const_sigma_ap_witness`

## Source correspondence

From `arXiv:2109.04667v2` (`update_2022Apr21.tex`):
- Section 4.1: `benchInhibGrid`, `benchOOAGrid`, `benchOOAGrid_geometry`, `pInit`.
- Section 4.2 (eqs. (4.7)–(4.8)): `benchAPGrid`, `benchAPGrid_geometry`, `pInit`,
  `doublePeakInput`, `bench_const_sigma_ap_witness`.
- Section 4.3 (eqs. (4.9)–(4.10)): `hermiteInput`, `inhibLearningK`, `hermitePsi_zero`,
  `hermitePsi_one`, `hermitePsi_rec`, `hermiteHilbertBasisL2`.
- Section 4.4 (eqs. (4.11)–(4.12)): `hermiteInputPos`, `boundedSigma`, `benchExcitSteadyCoeffs`,
  `benchExcitUnsteadyCoeffs`, `bench_excit_steady_witness`, `bench_joint_witness`.

## Formalization notes

Section 4.3 prints candidate inputs as $\varphi_i(10w+5)+1$ in Figure 4 and $\psi_i(10w+5)+1$ in
text and eq. (4.9), both referring to `TauCeti.hermiteFunction`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04667

open Finset Matrix

/-! ### 1. Benchmark Grids, Initial Data, and Input Functions -/

section BenchmarksDefs

/-- Inhibitory computational grid on $[-4, 2] \times [-1.1, 0.1]$ with time step `dt`. -/
def benchInhibGrid (nv nw : ℕ) (dt : ℝ) : Grid nv nw :=
  ⟨-4, 2, -11 / 10, 1 / 10, dt⟩

/-- Definitional unfolding of `benchInhibGrid`. -/
theorem benchInhibGrid_def (nv nw : ℕ) (dt : ℝ) :
    benchInhibGrid nv nw dt = ⟨-4, 2, -11 / 10, 1 / 10, dt⟩ := rfl

/-- Order-of-accuracy reference grid on $[-4, 2] \times [-1.1, 0.1]$ with $n_v = 60$, $n_w = 120$,
and $\Delta t = 10^{-3}$. -/
def benchOOAGrid : Grid 60 120 :=
  benchInhibGrid 60 120 (1 / 1000)

/-- Definitional unfolding of `benchOOAGrid`. -/
theorem benchOOAGrid_def : benchOOAGrid = benchInhibGrid 60 120 (1 / 1000) := rfl

/-- Asymptotic-preserving test grid on $[-4, 2] \times [-1.1, 0.1]$ with $n_v = 60$, $n_w = 120$,
and $\Delta t = 5 \times 10^{-4}$. -/
def benchAPGrid : Grid 60 120 :=
  benchInhibGrid 60 120 (5 / 10000)

/-- Definitional unfolding of `benchAPGrid`. -/
theorem benchAPGrid_def : benchAPGrid = benchInhibGrid 60 120 (5 / 10000) := rfl

/-- Standard inhibitory coefficient bundle with $a = 1$ and $\sigma(\overline{N}) = \overline{N}$.
-/
def benchInhibCoeffs (eps : ℝ) (I K : ℝ → ℝ) : NnlifCoeffs :=
  ⟨1, eps, I, K, fun x ↦ x⟩

/-- Definitional unfolding of `benchInhibCoeffs`. -/
theorem benchInhibCoeffs_def (eps : ℝ) (I K : ℝ → ℝ) :
    benchInhibCoeffs eps I K = ⟨1, eps, I, K, fun x ↦ x⟩ := rfl

/-- Exact mesh spacings and reset point $v_{50} = 1 = V_R$ on `benchOOAGrid`. -/
theorem benchOOAGrid_geometry :
    benchOOAGrid.dv = 1 / 10 ∧ benchOOAGrid.dw = 1 / 100 ∧
      benchOOAGrid.vPoint ⟨50, by decide⟩ = 1 ∧ benchOOAGrid.dt = 1 / 1000 := by
  simp only [benchOOAGrid_def, benchInhibGrid_def, Grid.dv_def, Grid.dw_def, Grid.vPoint_def]
  norm_num

/-- Exact mesh spacings and reset point $v_{50} = 1 = V_R$ on `benchAPGrid`. -/
theorem benchAPGrid_geometry :
    benchAPGrid.dv = 1 / 10 ∧ benchAPGrid.dw = 1 / 100 ∧
      benchAPGrid.vPoint ⟨50, by decide⟩ = 1 := by
  simp only [benchAPGrid_def, benchInhibGrid_def, Grid.dv_def, Grid.dw_def, Grid.vPoint_def]
  norm_num

/-- Compactly supported benchmark initial density: $\sin^2(\pi v)\sin^2(\pi w)$ on
$(-1, 1) \times (-1, 0)$ and $0$ otherwise. -/
def pInit (v w : ℝ) : ℝ :=
  if -1 < w ∧ w < 0 ∧ -1 < v ∧ v < 1 then
    Real.sin (Real.pi * v) ^ 2 * Real.sin (Real.pi * w) ^ 2
  else 0

/-- Definitional unfolding of `pInit`. -/
theorem pInit_def (v w : ℝ) :
    pInit v w =
      if -1 < w ∧ w < 0 ∧ -1 < v ∧ v < 1 then
        Real.sin (Real.pi * v) ^ 2 * Real.sin (Real.pi * w) ^ 2
      else 0 := rfl

/-- Nonnegativity of `pInit` everywhere. -/
theorem pInit_nonneg (v w : ℝ) : 0 ≤ pInit v w := by
  rw [pInit_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Right Dirichlet boundary value `pInit 2 w = 0` at $v = V_F = 2$. -/
theorem pInit_at_vF (w : ℝ) : pInit 2 w = 0 := by
  rw [pInit_def, ite_eq_right (by intro h; linarith [h.2.2.2])]

/-- Unimodal Gaussian-type input $I(w) = (1/2) \exp(-(10w + 5)^2)$ centered at $w = -1/2$. -/
def doublePeakInput (w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-((10 * w + 5) ^ 2))

/-- Definitional unfolding of `doublePeakInput`. -/
theorem doublePeakInput_def (w : ℝ) :
    doublePeakInput w = (1 / 2 : ℝ) * Real.exp (-((10 * w + 5) ^ 2)) := rfl

/-- Strict positivity of `doublePeakInput`. -/
theorem doublePeakInput_pos (w : ℝ) : 0 < doublePeakInput w := by
  rw [doublePeakInput_def]
  positivity

end BenchmarksDefs

/-! ### 2. Hermite Basis Bridge (`TauCeti.hermiteFunction`) -/

section HermiteBridge

/-- Inhibitory recognition candidate input $\psi_i(10w + 5) + 1$ centered at $w = -1/2$. -/
def hermiteInput (i : ℕ) (w : ℝ) : ℝ :=
  TauCeti.hermiteFunction i (10 * w + 5) + 1

/-- Definitional unfolding of `hermiteInput`. -/
theorem hermiteInput_def (i : ℕ) (w : ℝ) :
    hermiteInput i w = TauCeti.hermiteFunction i (10 * w + 5) + 1 := rfl

/-- Excitatory recognition candidate input $\psi_i(10w - 5) + 1$ centered at $w = 1/2$. -/
def hermiteInputPos (i : ℕ) (w : ℝ) : ℝ :=
  TauCeti.hermiteFunction i (10 * w - 5) + 1

/-- Definitional unfolding of `hermiteInputPos`. -/
theorem hermiteInputPos_def (i : ℕ) (w : ℝ) :
    hermiteInputPos i w = TauCeti.hermiteFunction i (10 * w - 5) + 1 := rfl

/-- Inhibitory Hebbian learning strength $K(w) = -1$ for $w \le 0$ and $0$ for $w > 0$. -/
def inhibLearningK (w : ℝ) : ℝ :=
  if w ≤ 0 then -1 else 0

/-- Definitional unfolding of `inhibLearningK`. -/
theorem inhibLearningK_def (w : ℝ) : inhibLearningK w = if w ≤ 0 then -1 else 0 := rfl

/-- Explicit formula for the zeroth normalized Hermite function
`TauCeti.hermiteFunction 0 y = π ^ (-(1/4)) * exp (-(1/2) * y ^ 2)`. -/
theorem hermitePsi_zero (y : ℝ) :
    TauCeti.hermiteFunction 0 y = Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  rw [TauCeti.hermiteFunction_zero, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le]
  have h14 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
  have hexp : -(y ^ 2 / 2) = -(1 / 2 : ℝ) * y ^ 2 := by ring
  rw [h14, hexp, div_eq_mul_inv, mul_comm]

/-- Explicit formula for the first normalized Hermite function
`TauCeti.hermiteFunction 1 y = π ^ (-(1/4)) * √2 * y * exp (-(1/2) * y ^ 2)`. -/
theorem hermitePsi_one (y : ℝ) :
    TauCeti.hermiteFunction 1 y =
      Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 * y * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  rw [TauCeti.hermiteFunction_one, hermitePsi_zero]
  ring

/-- Three-term recurrence for normalized Hermite functions:
$\psi_{n+1}(y) = \sqrt{2/(n+1)}\,y\,\psi_n(y) - \sqrt{n/(n+1)}\,\psi_{n-1}(y)$. -/
theorem hermitePsi_rec (n : ℕ) (y : ℝ) :
    TauCeti.hermiteFunction (n + 1) y =
      Real.sqrt (2 / ((n : ℝ) + 1)) * y * TauCeti.hermiteFunction n y -
        Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n - 1) y := by
  have hmul := TauCeti.mul_hermiteFunction n y
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : Real.sqrt (((n : ℝ) + 1) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hinv1 : Real.sqrt (2 / ((n : ℝ) + 1)) = (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hinv2 : Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) =
      Real.sqrt ((n : ℝ) / 2) / Real.sqrt (((n : ℝ) + 1) / 2) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hn1.ne']
  rw [hinv1, hinv2]
  have hiso : Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y =
      y * TauCeti.hermiteFunction n y -
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y := by
    linarith [hmul]
  calc TauCeti.hermiteFunction (n + 1) y
      = (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ *
          (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y) := by
            field_simp [hsq]
    _ = (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ *
          (y * TauCeti.hermiteFunction n y -
            Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y) := by rw [hiso]
    _ = (Real.sqrt (((n : ℝ) + 1) / 2))⁻¹ * y * TauCeti.hermiteFunction n y -
          (Real.sqrt ((n : ℝ) / 2) / Real.sqrt (((n : ℝ) + 1) / 2)) *
            TauCeti.hermiteFunction (n - 1) y := by ring

/-- `TauCeti.hermiteHilbertBasis ℝ` certifies that `{TauCeti.hermiteFunction n}` forms a
complete orthonormal Hilbert basis of $L^2(\mathbb{R})$. -/
noncomputable def hermiteHilbertBasisL2 :
    HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
  TauCeti.hermiteHilbertBasis ℝ

/-- Definitional unfolding of `hermiteHilbertBasisL2`. -/
theorem hermiteHilbertBasisL2_def :
    hermiteHilbertBasisL2 = TauCeti.hermiteHilbertBasis ℝ := rfl

/-- The `n`-th basis vector of `hermiteHilbertBasisL2` is the $L^2$ class of
`TauCeti.hermiteFunction n`. -/
theorem coe_hermiteHilbertBasisL2 :
    ⇑hermiteHilbertBasisL2 = TauCeti.hermiteFunctionLp ℝ :=
  TauCeti.coe_hermiteHilbertBasis ℝ

end HermiteBridge

/-! ### 3. Bounded Firing Interaction $\sigma(\overline{N})$ -/

section BoundedSigma

/-- Saturated firing-rate interaction function $\sigma(\overline{N}) = k \overline{N} /
(1 + \overline{N})$. -/
def boundedSigma (k nbar : ℝ) : ℝ :=
  k * nbar / (1 + nbar)

/-- Definitional unfolding of `boundedSigma`. -/
theorem boundedSigma_def (k nbar : ℝ) : boundedSigma k nbar = k * nbar / (1 + nbar) := rfl

/-- Steady-state excitatory coefficient bundle ($a = 1$, $\varepsilon = 0.2$, $I \equiv 1$,
$K \equiv 1$, and $\sigma = \mathrm{boundedSigma}\ 1$). -/
def benchExcitSteadyCoeffs : NnlifCoeffs :=
  ⟨1, 1 / 5, fun _ ↦ 1, fun _ ↦ 1, boundedSigma 1⟩

/-- Definitional unfolding of `benchExcitSteadyCoeffs`. -/
theorem benchExcitSteadyCoeffs_def :
    benchExcitSteadyCoeffs = ⟨1, 1 / 5, fun _ ↦ 1, fun _ ↦ 1, boundedSigma 1⟩ := rfl

/-- Unsteady excitatory coefficient bundle ($a = 1$, $\varepsilon = 0.2$, $I \equiv 1$,
$K \equiv 1$, and $\sigma = \mathrm{boundedSigma}\ 3$). -/
def benchExcitUnsteadyCoeffs : NnlifCoeffs :=
  ⟨1, 1 / 5, fun _ ↦ 1, fun _ ↦ 1, boundedSigma 3⟩

/-- Definitional unfolding of `benchExcitUnsteadyCoeffs`. -/
theorem benchExcitUnsteadyCoeffs_def :
    benchExcitUnsteadyCoeffs = ⟨1, 1 / 5, fun _ ↦ 1, fun _ ↦ 1, boundedSigma 3⟩ := rfl

/-- Nonnegativity of `boundedSigma` for $k \ge 0$ and $\overline{N} \ge 0$. -/
theorem boundedSigma_nonneg {k nbar : ℝ} (hk : 0 ≤ k) (hnbar : 0 ≤ nbar) :
    0 ≤ boundedSigma k nbar := by
  rw [boundedSigma_def]
  exact div_nonneg (mul_nonneg hk hnbar) (by linarith)

/-- Strict upper bound `boundedSigma k nbar < k` for $k > 0$ and $\overline{N} \ge 0$. -/
theorem boundedSigma_lt_of_nonneg {k nbar : ℝ} (hk : 0 < k) (hnbar : 0 ≤ nbar) :
    boundedSigma k nbar < k := by
  rw [boundedSigma_def, div_lt_iff₀ (by linarith)]
  nlinarith [hk, hnbar]

/-- Continuity of `boundedSigma k` on $[0, \infty)$. -/
theorem continuousOn_boundedSigma (k : ℝ) :
    ContinuousOn (boundedSigma k) (Set.Ici 0) := by
  change ContinuousOn (fun x ↦ k * x / (1 + x)) (Set.Ici 0)
  refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
    (continuousOn_const.add continuousOn_id) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx
  linarith

end BoundedSigma

/-! ### 4. Concrete Benchmark Witnesses -/

section BenchmarkWitnesses

private def benchTestDensity (g : Grid 12 12) (i j : Fin 13) : ℝ :=
  if i = Fin.last 12 then 0 else pInit (g.vPoint i) (g.wPoint j) + 1 / 10

private lemma benchTestDensity_nonneg (g : Grid 12 12) (i j : Fin 13) :
    0 ≤ benchTestDensity g i j := by
  dsimp only [benchTestDensity]
  split_ifs
  · exact le_rfl
  · linarith [pInit_nonneg (g.vPoint i) (g.wPoint j)]

private lemma benchTestDensity_le (g : Grid 12 12) (i : Fin 12) (j : Fin 13) :
    benchTestDensity g i.castSucc j ≤ 11 / 10 := by
  have hne : i.castSucc ≠ Fin.last 12 := (Fin.castSucc_lt_last i).ne
  dsimp only [benchTestDensity]
  rw [ite_eq_right hne, pInit_def]
  split_ifs
  · have hs1 : Real.sin (Real.pi * g.vPoint i.castSucc) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hs2 : Real.sin (Real.pi * g.wPoint j) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    nlinarith [sq_nonneg (Real.sin (Real.pi * g.vPoint i.castSucc)),
      sq_nonneg (Real.sin (Real.pi * g.wPoint j))]
  · norm_num

private lemma benchTestDensity_firingRate_le {g : Grid 12 12} (hdv : g.dv = 1 / 2)
    {c : NnlifCoeffs} (ha : c.a = 1) (j : Fin 13) :
    firingRate g c (benchTestDensity g) j ≤ 11 / 5 := by
  rw [firingRate_def, hdv, ha, one_mul]
  linarith [benchTestDensity_le g (lastActiveIdx 12) j]

private lemma benchTestDensity_totalFiringRate_le {g : Grid 12 12} (hdv : g.dv = 1 / 2)
    (hdw : g.dw = 1 / 10) {c : NnlifCoeffs} (ha : c.a = 1) :
    totalFiringRate g c (benchTestDensity g) ≤ 3 := by
  rw [totalFiringRate_def, hdw]
  have hsum : ∑ j : Fin 13, firingRate g c (benchTestDensity g) j ≤ ∑ _j : Fin 13, (11 / 5 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ benchTestDensity_firingRate_le hdv ha j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private lemma benchInhib_wCFL {g : Grid 12 12} (hdv : g.dv = 1 / 2) (hdw : g.dw = 1 / 10)
    (hdt : g.dt = 5 / 10000) (hwMin : g.wMin = -11 / 10) {c : NnlifCoeffs} (ha : c.a = 1)
    (hK : c.K = inhibLearningK) (i : Fin 12) (j : Fin 13) :
    0 ≤ benchTestDensity g i.castSucc j - (g.dt / g.dw) *
      (schemeGodunovWFlux g c (benchTestDensity g) i j.succ -
        schemeGodunovWFlux g c (benchTestDensity g) i j.castSucc) := by
  have hdv_pos : 0 < g.dv := by linarith
  have hdw_pos : 0 < g.dw := by linarith
  have hdt_nn : 0 ≤ g.dt := by linarith
  have ha_nn : 0 ≤ c.a := by linarith
  have hfr_nn : ∀ j' : Fin 13, 0 ≤ firingRate g c (benchTestDensity g) j' := fun j' ↦
    firingRate_nonneg ha_nn hdv_pos.le (benchTestDensity_nonneg g _ j')
  have htfr_nn : 0 ≤ totalFiringRate g c (benchTestDensity g) :=
    totalFiringRate_nonneg ha_nn hdv_pos.le hdw_pos.le fun j' ↦ benchTestDensity_nonneg g _ j'
  have htfr_le := benchTestDensity_totalFiringRate_le hdv hdw ha
  have hw_bound : ∀ j' : Fin 13, |g.wPoint j'| ≤ 11 / 10 := fun j' ↦ by
    rw [Grid.wPoint_def, hdw, hwMin]
    have h0 : (0 : ℝ) ≤ j'.val := Nat.cast_nonneg _
    have h12 : (j'.val : ℝ) ≤ 12 := by exact_mod_cast Nat.lt_succ_iff.mp j'.isLt
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hK_bound : ∀ j' : Fin 13, |c.K (g.wPoint j')| ≤ 1 := fun j' ↦ by
    rw [hK, inhibLearningK_def]
    split_ifs <;> norm_num
  have hadv_bound : ∀ j' : Fin 13,
      |advectionCoeff g c (totalFiringRate g c (benchTestDensity g))
        (firingRate g c (benchTestDensity g)) j'| ≤ 10 := fun j' ↦ by
    rw [advectionCoeff_def]
    have h1 : |totalFiringRate g c (benchTestDensity g) *
        firingRate g c (benchTestDensity g) j' * c.K (g.wPoint j')| ≤ 3 * (11 / 5) * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg htfr_nn, abs_of_nonneg (hfr_nn j')]
      exact mul_le_mul (mul_le_mul htfr_le (benchTestDensity_firingRate_le hdv ha j')
        (hfr_nn j') (by norm_num)) (hK_bound j') (abs_nonneg _) (by norm_num)
    have htri := abs_sub
      (totalFiringRate g c (benchTestDensity g) * firingRate g c (benchTestDensity g) j' *
        c.K (g.wPoint j'))
      (g.wPoint j')
    linarith [htri, h1, hw_bound j']
  have hcfl_ratio : (g.dt / g.dw) * (2 * 10) ≤ 1 := by rw [hdt, hdw]; norm_num
  rw [schemeGodunovWFlux_def, schemeGodunovWFlux_def]
  exact wCFL_sufficient_of_bound hdt_nn hdw_pos
    (fun i' j' ↦ benchTestDensity_nonneg g i'.castSucc j') (by norm_num) hadv_bound hcfl_ratio i j

/-- On the inhibitory grid `g = benchInhibGrid 12 12 (5 / 10000)` ($V_{\min} = -4 < V_R = 1 <
V_F = 2$, $W_{\min} = -1.1 < W_{\max} = 0.1$, $r = 10 = n_v - 2$) with `c = benchInhibCoeffs (1/2)
doublePeakInput inhibLearningK` and positive active-cell density `p0` supported up to $v_{11}$,
the total firing rate is strictly positive, each column operator `schemeMatrixM` is an almost
nonsingular M-matrix, each implicit operator `vStepMatrix` is a nonsingular M-matrix, and there
exists a unique nonnegative mass-conserving $v$-SI step `p1`. -/
theorem bench_joint_witness :
    let g : Grid 12 12 := benchInhibGrid 12 12 (5 / 10000)
    let c : NnlifCoeffs := benchInhibCoeffs (1 / 2) doublePeakInput inhibLearningK
    let r : Fin 12 := ⟨10, by decide⟩
    let p0 : Fin 13 → Fin 13 → ℝ := fun i j ↦
      if i = Fin.last 12 then 0 else pInit (g.vPoint i) (g.wPoint j) + 1 / 10
    0 < g.dv ∧ 0 < g.dw ∧ 0 < g.dt ∧ 0 < c.eps ∧ 0 < c.a ∧
      g.vPoint r.castSucc = 1 ∧ 0 < totalFiringRate g c p0 ∧
      (∀ j, (schemeMatrixM g c r (totalFiringRate g c p0) j).IsAlmostNonsingularMMatrix) ∧
      (∀ j,
        (vStepMatrix g c (sgNodeWeights g c (totalFiringRate g c p0) j) r).IsNonsingularMMatrix) ∧
      ∃! p1 : Fin 13 → Fin 13 → ℝ,
        IsVSIStep g c r p0 p1 ∧ (∀ i j, 0 ≤ p1 i j) ∧ totalMass p1 = totalMass p0 := by
  dsimp only
  let g : Grid 12 12 := benchInhibGrid 12 12 (5 / 10000)
  let c : NnlifCoeffs := benchInhibCoeffs (1 / 2) doublePeakInput inhibLearningK
  let r : Fin 12 := ⟨10, by decide⟩
  have hdv : 0 < g.dv := Grid.dv_pos (by simp [g, benchInhibGrid_def]; norm_num)
  have hdw : 0 < g.dw := Grid.dw_pos (by simp [g, benchInhibGrid_def]; norm_num)
  have hdt : 0 < g.dt := by simp [g, benchInhibGrid_def]
  have heps : 0 < c.eps := by simp [c, benchInhibCoeffs_def]
  have ha : 0 < c.a := by simp [c, benchInhibCoeffs_def]
  have hdv_eq : g.dv = 1 / 2 := by simp [g, benchInhibGrid_def, Grid.dv_def]; norm_num
  have hdw_eq : g.dw = 1 / 10 := by simp [g, benchInhibGrid_def, Grid.dw_def]; norm_num
  have hvr : g.vPoint r.castSucc = 1 := by
    simp [g, r, benchInhibGrid_def, Grid.vPoint_def, Grid.dv_def]; norm_num
  have hfr_pos : 0 < totalFiringRate g c (benchTestDensity g) := by
    rw [totalFiringRate_def]
    refine mul_pos hdw (Finset.sum_pos' (fun j _ ↦
      firingRate_nonneg ha.le hdv.le (benchTestDensity_nonneg g _ j)) ⟨0, Finset.mem_univ _, ?_⟩)
    rw [firingRate_def, hdv_eq]
    have hc_a : c.a = 1 := rfl
    have hne : (lastActiveIdx 12).castSucc ≠ Fin.last 12 := (Fin.castSucc_lt_last _).ne
    have hp_pos : 0 < benchTestDensity g (lastActiveIdx 12).castSucc 0 := by
      dsimp only [benchTestDensity]
      rw [ite_eq_right hne]
      linarith [pInit_nonneg (g.vPoint (lastActiveIdx 12).castSucc) (g.wPoint 0)]
    rw [hc_a, one_mul]
    linarith [hp_pos]
  have hbc : ∀ j : Fin 13, benchTestDensity g (Fin.last 12) j = 0 := fun j ↦ by
    simp [benchTestDensity]
  refine ⟨hdv, hdw, hdt, heps, ha, hvr, hfr_pos, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [schemeMatrixM_def]
    exact matrixM_isAlmostNonsingularMMatrix (sgNodeWeights_pos g c _ j) r
  · exact vStepMatrix_isNonsingularMMatrix hdt.le heps ha.le (sgNodeWeights_pos g c _ j) r
  · obtain ⟨p1, hp1_si, hp1_uniq⟩ := existsUnique_isVSIStep hdv hdt heps ha.le r hbc
    have hp1_nn : ∀ i j, 0 ≤ p1 i j := isVSIStep_nonneg hdv hdt heps ha.le r hp1_si fun i j ↦
      benchInhib_wCFL hdv_eq hdw_eq rfl (by simp [g, benchInhibGrid_def]) rfl rfl i j
    have hp1_mass : totalMass p1 = totalMass (benchTestDensity g) :=
      totalMass_eq_of_isVSIStep hdt.ne' hp1_si
    exact ⟨p1, ⟨hp1_si, hp1_nn, hp1_mass⟩, fun q hq ↦ hp1_uniq q hq.1⟩

/-- On the excitatory grid `gPos = ⟨-4, 2, 0, 1, 5 / 10000⟩` with `c = benchExcitSteadyCoeffs`
($\sigma(\overline{N}) = \overline{N} / (1 + \overline{N})$, continuous on $[0, \infty)$), all
hypotheses of `exists_isDiscreteQuasiSteady` and `exists_isVFIStep_of_wCFL` hold simultaneously,
yielding nonnegative discrete quasi-steady and $v$-FI step solutions. -/
theorem bench_excit_steady_witness :
    let gPos : Grid 12 12 := ⟨-4, 2, 0, 1, 5 / 10000⟩
    let c : NnlifCoeffs := benchExcitSteadyCoeffs
    let r : Fin 12 := ⟨10, by decide⟩
    let H : Fin 13 → ℝ := fun _ ↦ 1
    let p0 : Fin 13 → Fin 13 → ℝ := fun i j ↦
      if i = Fin.last 12 then 0 else pInit (gPos.vPoint i) (gPos.wPoint j) + 1 / 10
    0 < gPos.dv ∧ 0 < gPos.dw ∧ 0 < gPos.dt ∧ 0 < c.eps ∧ 0 < c.a ∧
      gPos.vPoint r.castSucc = 1 ∧ 0 ≤ boundedSigma 1 1 ∧ boundedSigma 1 1 < 1 ∧
      (∃ P : Fin 13 → Fin 13 → ℝ,
        (∀ i j, 0 ≤ P i j) ∧ IsDiscreteQuasiSteady gPos c r H P) ∧
      (∃ pNext : Fin 13 → Fin 13 → ℝ,
        (∀ i j, 0 ≤ pNext i j) ∧ IsVFIStep gPos c r p0 pNext) := by
  dsimp only
  let gPos : Grid 12 12 := ⟨-4, 2, 0, 1, 5 / 10000⟩
  let c : NnlifCoeffs := benchExcitSteadyCoeffs
  let r : Fin 12 := ⟨10, by decide⟩
  have hdv : 0 < gPos.dv := Grid.dv_pos (by simp [gPos]; norm_num)
  have hdw : 0 < gPos.dw := Grid.dw_pos (by simp [gPos])
  have hdt : 0 < gPos.dt := by simp [gPos]
  have heps : 0 < c.eps := by simp [c, benchExcitSteadyCoeffs_def]
  have ha : 0 < c.a := by simp [c, benchExcitSteadyCoeffs_def]
  have hdv_eq : gPos.dv = 1 / 2 := by simp [gPos, Grid.dv_def]; norm_num
  have hdw_eq : gPos.dw = 1 / 12 := by simp [gPos, Grid.dw_def]
  have hvr : gPos.vPoint r.castSucc = 1 := by
    simp [gPos, r, Grid.vPoint_def, Grid.dv_def]; norm_num
  have hσ : ContinuousOn c.σ (Set.Ici 0) := continuousOn_boundedSigma 1
  have htfr_nn : 0 ≤ totalFiringRate gPos c (benchTestDensity gPos) :=
    totalFiringRate_nonneg ha.le hdv.le hdw.le fun j ↦ benchTestDensity_nonneg gPos _ j
  have htfr_le : totalFiringRate gPos c (benchTestDensity gPos) ≤ 3 := by
    rw [totalFiringRate_def, hdw_eq]
    have hsum : ∑ j : Fin 13, firingRate gPos c (benchTestDensity gPos) j ≤
        ∑ _j : Fin 13, (11 / 5 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ benchTestDensity_firingRate_le hdv_eq rfl j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  have hw_bound : ∀ j : Fin 13, |gPos.wPoint j| ≤ 1 := fun j ↦ by
    rw [Grid.wPoint_def, hdw_eq]
    have hwMin : gPos.wMin = 0 := rfl
    have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have h12 : (j.val : ℝ) ≤ 12 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    rw [hwMin]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hadv_bound : ∀ j : Fin 13,
      |advectionCoeff gPos c (totalFiringRate gPos c (benchTestDensity gPos))
        (firingRate gPos c (benchTestDensity gPos)) j| ≤ 8 := fun j ↦ by
    rw [advectionCoeff_def]
    have hcK : c.K (gPos.wPoint j) = 1 := rfl
    rw [hcK, mul_one]
    have hfr_nn := firingRate_nonneg ha.le hdv.le (benchTestDensity_nonneg gPos _ j)
    have hprod : |totalFiringRate gPos c (benchTestDensity gPos) *
        firingRate gPos c (benchTestDensity gPos) j| ≤ 3 * (11 / 5) := by
      rw [abs_mul, abs_of_nonneg htfr_nn, abs_of_nonneg hfr_nn]
      exact mul_le_mul htfr_le (benchTestDensity_firingRate_le hdv_eq rfl j) hfr_nn (by norm_num)
    have htri := abs_sub
      (totalFiringRate gPos c (benchTestDensity gPos) *
        firingRate gPos c (benchTestDensity gPos) j) (gPos.wPoint j)
    linarith [htri, hprod, hw_bound j]
  have hcfl_ratio : (gPos.dt / gPos.dw) * (2 * 8) ≤ 1 := by
    have hdt_eq : gPos.dt = 5 / 10000 := rfl
    rw [hdt_eq, hdw_eq]; norm_num
  have hbc : ∀ j : Fin 13, benchTestDensity gPos (Fin.last 12) j = 0 := fun j ↦ by
    simp [benchTestDensity]
  refine ⟨hdv, hdw, hdt, heps, ha, hvr, boundedSigma_nonneg zero_le_one zero_le_one,
    boundedSigma_lt_of_nonneg zero_lt_one zero_le_one,
    exists_isDiscreteQuasiSteady hdv hdw ha hσ r fun _ ↦ zero_le_one, ?_⟩
  refine exists_isVFIStep_of_wCFL hdv hdw hdt heps ha hσ r hbc fun i j ↦ ?_
  rw [schemeGodunovWFlux_def, schemeGodunovWFlux_def]
  exact wCFL_sufficient_of_bound hdt.le hdw
    (fun i' j' ↦ benchTestDensity_nonneg gPos i'.castSucc j') (by norm_num) hadv_bound
    hcfl_ratio i j

/-- On `benchInhibGrid 12 12 (5 / 10000)` with `doublePeakInput`, `inhibLearningK`, and constant
$\sigma \equiv 0$, the unique quasi-steady equilibrium condition and explicit $w$-CFL condition of
`vfiStep_tendsto_of_unique` hold simultaneously, yielding full $\varepsilon \to 0^+$ convergence
`Filter.Tendsto pEps (nhdsWithin 0 (Set.Ioi 0)) (nhds P)`. -/
theorem bench_const_sigma_ap_witness :
    let g : Grid 12 12 := benchInhibGrid 12 12 (5 / 10000)
    let c : NnlifCoeffs := ⟨1, 1 / 2, doublePeakInput, inhibLearningK, fun _ ↦ 0⟩
    let r : Fin 12 := ⟨10, by decide⟩
    let p0 : Fin 13 → Fin 13 → ℝ := fun i j ↦
      if i = Fin.last 12 then 0 else pInit (g.vPoint i) (g.wPoint j) + 1 / 10
    let pStar := wSplitUpdate g c p0
    let P : Fin 13 → Fin 13 → ℝ := fun i j ↦
      if hi : i.val < 12 then
        quasiSteadyCol (sgNodeWeights g c 0 j) r g.dv (weightDist g pStar j) ⟨i.val, hi⟩
      else 0
    let pEps (ε : ℝ) := vStepGridSol g { c with eps := ε } r (sgNodeWeights g c 0) pStar
    Filter.Tendsto pEps (nhdsWithin 0 (Set.Ioi 0)) (nhds P) := by
  dsimp only
  let g : Grid 12 12 := benchInhibGrid 12 12 (5 / 10000)
  let c : NnlifCoeffs := ⟨1, 1 / 2, doublePeakInput, inhibLearningK, fun _ ↦ 0⟩
  let r : Fin 12 := ⟨10, by decide⟩
  let p0 := benchTestDensity g
  let pStar := wSplitUpdate g c p0
  let pEps (ε : ℝ) := vStepGridSol g { c with eps := ε } r (sgNodeWeights g c 0) pStar
  have hdv : 0 < g.dv := Grid.dv_pos (by simp [g, benchInhibGrid_def]; norm_num)
  have hdw : 0 < g.dw := Grid.dw_pos (by simp [g, benchInhibGrid_def]; norm_num)
  have hdt : 0 < g.dt := by simp [g, benchInhibGrid_def]
  have ha : 0 < c.a := by norm_num [c]
  have hdv_eq : g.dv = 1 / 2 := by simp [g, benchInhibGrid_def, Grid.dv_def]; norm_num
  have hdw_eq : g.dw = 1 / 10 := by simp [g, benchInhibGrid_def, Grid.dw_def]; norm_num
  have hbc : ∀ j : Fin 13, p0 (Fin.last 12) j = 0 := fun j ↦ by simp [p0, benchTestDensity]
  have hsg_const : ∀ (nbar : ℝ) (j : Fin 13),
      sgNodeWeights g c nbar j = sgNodeWeights g c 0 j := fun nbar j ↦ by
    ext i; simp [sgNodeWeights_def, sgWeight_def, c]
  have hsg_eps : ∀ (ε nbar : ℝ) (j : Fin 13),
      sgNodeWeights g { c with eps := ε } nbar j = sgNodeWeights g c 0 j := fun ε nbar j ↦ by
    ext i; simp [sgNodeWeights_def, sgWeight_def, c]
  refine vfiStep_tendsto_of_unique hdv hdw hdt ha continuousOn_const r (p := p0)
    (fun ε hε ↦ ?_) (fun i j ↦ ?_) (fun Q hQ ↦ ?_)
  · rw [isVFIStep_iff, isSchemeStep_iff_exists_split hdt.ne' { c with eps := ε } r _ hbc]
    refine ⟨wSplitUpdate g { c with eps := ε } p0,
      isWSplitStep_wSplitUpdate hdt.ne' { c with eps := ε } p0, ?_⟩
    have hws_eq : wSplitUpdate g { c with eps := ε } p0 = pStar := by
      ext i j
      simp [pStar, wSplitUpdate_def, schemeGodunovWFlux_def, godunovWFlux_def, physWFlux_def,
        advectionCoeff_def, totalFiringRate_def, firingRate_def]
    rw [hws_eq]
    have hM_fun : ∀ x : ℝ,
        sgNodeWeights g { c with eps := ε } x = sgNodeWeights g c 0 :=
      fun x ↦ funext fun j ↦ hsg_eps ε x j
    rw [hM_fun]
    exact isVSplitStep_vStepGridSol (c := { c with eps := ε }) hdv hdt hε ha.le r
      (fun j i ↦ sgNodeWeights_pos g c 0 j i) pStar
  · exact benchInhib_wCFL hdv_eq hdw_eq rfl (by simp [g, benchInhibGrid_def]) rfl rfl i j
  · obtain ⟨hQ_bc, hQ_w, hQ_m⟩ := (isDiscreteQuasiSteady_iff_matrixEq hdv ha.ne' r _ Q).mp hQ
    ext i j
    by_cases hi : i.val < 12
    · let iAct : Fin 12 := ⟨i.val, hi⟩
      have hcast : iAct.castSucc = i := Fin.ext rfl
      have hM_eq : matrixM (sgNodeWeights g c 0 j) r *ᵥ (fun i' ↦ Q i'.castSucc j) = 0 := by
        have hMj : sgNodeWeights g c (totalFiringRate g c Q) j = sgNodeWeights g c 0 j :=
          hsg_const _ j
        have hq := hQ_m j
        rw [schemeMatrixM_def, hMj] at hq
        exact hq
      have hmass_eq : g.dv * ∑ i' : Fin 12, Q i'.castSucc j = weightDist g pStar j := by
        rw [← weightDist_def]
        exact hQ_w j
      have hcol := eq_quasiSteadyCol_of_mulVec_eq_zero (sgNodeWeights_pos g c 0 j) r hdv.ne'
        hM_eq hmass_eq
      rw [dite_eq_left hi]
      nth_rw 1 [← hcast]
      exact congrFun hcol iAct
    · have hilast : i = Fin.last 12 := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hilast
      rw [hQ_bc j, dite_eq_right (by simp)]

end BenchmarkWitnesses

end Papers.arxiv_2109_04667
