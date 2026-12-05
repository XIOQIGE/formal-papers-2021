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

public import Papers.arxiv_2109_04667.Conservation
public import Papers.arxiv_2109_04667.Positivity

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Nonlinear $v$-FI Existence, Quasi-Steady Equilibria, and Asymptotic-Preserving Limits

Formalization of Section 3.4 and Section 4.2 (eqs. (4.1)–(4.6)) of Qing He, Jingwei Hu, and
Zhennan Zhou, *A Structure Preserving Numerical Scheme for Fokker--Planck Equations of Structured
Neural Networks with Learning Rules* (`arXiv:2109.04667v2`, `update_2022Apr21.tex`):

1. **Discrete $v$-wise quasi-steady states (Section 4.2, eqs. (4.1)–(4.4))**: definition
   `IsDiscreteQuasiSteady`, equivalence with the nullspace problem
   `schemeMatrixM g c r nbar j *ᵥ P_{:,j} = 0` (eq. (4.5)), explicit rank-1
   column formula `quasiSteadyCol`, nonnegativity, and unconditional existence
   `exists_isDiscreteQuasiSteady` via the Intermediate Value Theorem on `[0, B]`.
2. **Nonlinear $v$-FI step existence (Section 2.3, eq. (2.17))**: continuity of the
   parameter-dependent M-matrix resolvent `(vStepMatrix g c (sgNodeWeights g c nbar j) r)⁻¹`,
   uniform mass bound on firing rates, and existence of a nonnegative $v$-FI step
   `exists_isVFIStep_of_wCFL` under the $w$-CFL condition.
3. **Discrete asymptotic-preserving limits as $\varepsilon \to 0^+$**:
   - Uniform invertibility `isUnit_matrixM_add_ones` of the column-sum-augmented matrix
     `matrixM M r + E`.
   - Quantitative $O(\varepsilon)$ convergence `vSplitStep_tendsto_quasiSteady` (and $v$-SI
     specialization `vsiStep_tendsto_delayed_quasiSteady` matching Section 3.4, eq. (3.12) and the
     $v$-SI saturation discussion in Section 4.2).
   - Uniform $O(\varepsilon)$ vanishing of the quasi-steady residual for $v$-FI families
     (`vfiStep_matrixM_residual_bound`), existence of convergent subsequences as
     $\varepsilon \to 0^+$ solving `IsDiscreteQuasiSteady` (`exists_subseq_vfiStep_tendsto`),
     and full filter convergence `vfiStep_tendsto_of_unique` when the quasi-steady equilibrium is
     unique (matching Section 3.4, eq. (3.11) and Section 4.2, eq. (4.6)).

## Main declarations

- `Papers.arxiv_2109_04667.IsDiscreteQuasiSteady`,
  `Papers.arxiv_2109_04667.isDiscreteQuasiSteady_iff_matrixEq`,
  `Papers.arxiv_2109_04667.quasiSteadyCol`,
  `Papers.arxiv_2109_04667.isDiscreteQuasiSteady_nonneg`,
  `Papers.arxiv_2109_04667.exists_isDiscreteQuasiSteady`
- `Papers.arxiv_2109_04667.vStepColSol`, `Papers.arxiv_2109_04667.vStepGridSol`,
  `Papers.arxiv_2109_04667.exists_isVFIStep_of_wCFL`
- `Papers.arxiv_2109_04667.isUnit_matrixM_add_ones`,
  `Papers.arxiv_2109_04667.vSplitStep_tendsto_quasiSteady`,
  `Papers.arxiv_2109_04667.vsiStep_tendsto_delayed_quasiSteady`,
  `Papers.arxiv_2109_04667.vfiStep_matrixM_residual_bound`,
  `Papers.arxiv_2109_04667.exists_subseq_vfiStep_tendsto`,
  `Papers.arxiv_2109_04667.vfiStep_tendsto_of_unique`

## Source correspondence

From `arXiv:2109.04667v2` (`update_2022Apr21.tex`):
- Section 3.4 (eqs. (3.11)–(3.12)) and Section 4.2 (eqs. (4.1)–(4.6)): `IsDiscreteQuasiSteady`,
  `exists_isDiscreteQuasiSteady`, `exists_isVFIStep_of_wCFL`, `vsiStep_tendsto_delayed_quasiSteady`,
  `vfiStep_matrixM_residual_bound`, `exists_subseq_vfiStep_tendsto`, `vfiStep_tendsto_of_unique`.
  Note that Section 4.2, eq. (4.4) prints $N_j^H = a P_{n_v - 1, j}^H / \Delta t$ (meant
  $\Delta v$, matching eq. (2.4) and eq. (4.5)).

## Formalization notes

The typographical $\Delta t \to \Delta v$ normalization in Section 4.2, eq. (4.4) is documented
above.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04667

open Filter Finset Matrix Topology

/-! ### 1. Discrete $v$-Wise Quasi-Steady States and Continuity of Weights -/

section QuasiSteady

variable {nv nw : ℕ}

/-- Discrete $v$-wise quasi-steady state for a prescribed weight marginal `H : Fin (nw + 1) → ℝ`:
boundary condition $P_{n_v, j} = 0$, marginal constraint `weightDist g P j = H j`, and vanishing
$v$-flux divergence $F_{i+1/2, j}^H - F_{i-1/2, j}^H = 0$. -/
def IsDiscreteQuasiSteady [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (H : Fin (nw + 1) → ℝ) (P : Fin (nv + 1) → Fin (nw + 1) → ℝ) : Prop :=
  (∀ j : Fin (nw + 1), P (Fin.last nv) j = 0) ∧
    (∀ j : Fin (nw + 1), weightDist g P j = H j) ∧
    ∀ (i : Fin nv) (j : Fin (nw + 1)),
      vFlux (sgNodeWeights g c (totalFiringRate g c P) j) g c.a r (firingRate g c P j)
          (fun i' ↦ P i'.castSucc j) i.succ -
        vFlux (sgNodeWeights g c (totalFiringRate g c P) j) g c.a r (firingRate g c P j)
          (fun i' ↦ P i'.castSucc j) i.castSucc = 0

/-- Definitional unfolding of `IsDiscreteQuasiSteady`. -/
theorem isDiscreteQuasiSteady_iff [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (H : Fin (nw + 1) → ℝ) (P : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsDiscreteQuasiSteady g c r H P ↔
      (∀ j : Fin (nw + 1), P (Fin.last nv) j = 0) ∧
        (∀ j : Fin (nw + 1), weightDist g P j = H j) ∧
        ∀ (i : Fin nv) (j : Fin (nw + 1)),
          vFlux (sgNodeWeights g c (totalFiringRate g c P) j) g c.a r (firingRate g c P j)
              (fun i' ↦ P i'.castSucc j) i.succ -
            vFlux (sgNodeWeights g c (totalFiringRate g c P) j) g c.a r (firingRate g c P j)
              (fun i' ↦ P i'.castSucc j) i.castSucc = 0 :=
  Iff.rfl

/-- Matrix equivalence for discrete quasi-steady states: under $\Delta v > 0$ and $a \ne 0$, `P`
satisfies `IsDiscreteQuasiSteady g c r H P` iff $P_{n_v, j} = 0$, `weightDist g P j = H j`, and
`schemeMatrixM g c r (totalFiringRate g c P) j *ᵥ P_{:, j} = 0`. -/
theorem isDiscreteQuasiSteady_iff_matrixEq [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv)
    {c : NnlifCoeffs} (ha : c.a ≠ 0) (r : Fin nv) (H : Fin (nw + 1) → ℝ)
    (P : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsDiscreteQuasiSteady g c r H P ↔
      (∀ j : Fin (nw + 1), P (Fin.last nv) j = 0) ∧
        (∀ j : Fin (nw + 1), weightDist g P j = H j) ∧
        ∀ j : Fin (nw + 1),
          schemeMatrixM g c r (totalFiringRate g c P) j *ᵥ (fun i ↦ P i.castSucc j) = 0 := by
  rw [isDiscreteQuasiSteady_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hdv0 : g.dv ≠ 0 := hdv.ne'
  constructor
  · intro h j
    ext i
    have hrow := smul_matrixM_mulVec_eq_vFlux_diff (sgNodeWeights g c (totalFiringRate g c P) j) g
      hdv c.a r (fun i' ↦ P i'.castSucc j) i
    rw [Pi.smul_apply, smul_eq_mul] at hrow
    have hflux := h i j
    rw [firingRate_def] at hflux
    rw [hflux, mul_zero, neg_zero] at hrow
    rw [schemeMatrixM_def, Pi.zero_apply]
    exact (mul_eq_zero.mp hrow).resolve_left ha
  · intro h i j
    have hrow := smul_matrixM_mulVec_eq_vFlux_diff (sgNodeWeights g c (totalFiringRate g c P) j) g
      hdv c.a r (fun i' ↦ P i'.castSucc j) i
    have hj := congrFun (h j) i
    rw [schemeMatrixM_def] at hj
    rw [Pi.smul_apply, smul_eq_mul, hj, Pi.zero_apply, mul_zero, zero_eq_neg] at hrow
    rw [firingRate_def]
    exact (mul_eq_zero.mp hrow).resolve_left hdv0

/-- Normalized column solution in `ker (matrixM M r)` with mass `(H_j / Δv) = ∑_i q_i`:
`quasiSteadyCol M r dv Hj = ((Hj / dv) / ∑ i, kernelVec M r i) • kernelVec M r`. -/
def quasiSteadyCol [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) (dv Hj : ℝ) : Fin nv → ℝ :=
  let q := kernelVec M r
  ((Hj / dv) / ∑ i : Fin nv, q i) • q

/-- Definitional unfolding of `quasiSteadyCol`. -/
theorem quasiSteadyCol_def [NeZero nv] (M : Fin nv → ℝ) (r : Fin nv) (dv Hj : ℝ) :
    quasiSteadyCol M r dv Hj =
      ((Hj / dv) / ∑ i : Fin nv, kernelVec M r i) • kernelVec M r := rfl

/-- Sum of `kernelVec` entries is at least `1` (hence strictly positive) whenever `M > 0`. -/
theorem one_le_sum_kernelVec [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv) :
    1 ≤ ∑ i : Fin nv, kernelVec M r i := by
  calc (1 : ℝ) = kernelVec M r (lastActiveIdx nv) := (kernelVec_last M r).symm
    _ ≤ ∑ i : Fin nv, kernelVec M r i :=
        Finset.single_le_sum (fun i _ ↦ (kernelVec_pos hM r i).le) (Finset.mem_univ _)

/-- `quasiSteadyCol` lies in `ker (matrixM M r)`. -/
theorem matrixM_mulVec_quasiSteadyCol [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) (dv Hj : ℝ) :
    matrixM M r *ᵥ quasiSteadyCol M r dv Hj = 0 := by
  rw [quasiSteadyCol_def, Matrix.mulVec_smul, matrixM_mulVec_kernelVec hM r, smul_zero]

/-- `quasiSteadyCol` is nonnegative when `0 < dv`, `0 ≤ Hj`, and `M > 0`. -/
theorem quasiSteadyCol_nonneg [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv)
    {dv Hj : ℝ} (hdv : 0 < dv) (hHj : 0 ≤ Hj) (i : Fin nv) :
    0 ≤ quasiSteadyCol M r dv Hj i := by
  rw [quasiSteadyCol_def, Pi.smul_apply, smul_eq_mul]
  have hsum : 0 < ∑ k : Fin nv, kernelVec M r k :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_kernelVec hM r)
  exact mul_nonneg (div_nonneg (div_nonneg hHj hdv.le) hsum.le) (kernelVec_pos hM r i).le

/-- Marginal mass recovery `dv * ∑ i, quasiSteadyCol M r dv Hj i = Hj` when `dv ≠ 0` and
`M > 0`. -/
theorem dv_mul_sum_quasiSteadyCol [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv)
    {dv : ℝ} (hdv : dv ≠ 0) (Hj : ℝ) :
    dv * ∑ i : Fin nv, quasiSteadyCol M r dv Hj i = Hj := by
  rw [quasiSteadyCol_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hsum : ∑ i : Fin nv, kernelVec M r i ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_sum_kernelVec hM r)).ne'
  field_simp [hdv, hsum]

/-- Any solution `x` to `matrixM M r *ᵥ x = 0` with `dv * ∑ i, x i = Hj` equals
`quasiSteadyCol M r dv Hj`. -/
theorem eq_quasiSteadyCol_of_mulVec_eq_zero [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) {dv : ℝ} (hdv : dv ≠ 0) {Hj : ℝ} {x : Fin nv → ℝ}
    (hx : matrixM M r *ᵥ x = 0) (hmass : dv * ∑ i : Fin nv, x i = Hj) :
    x = quasiSteadyCol M r dv Hj := by
  obtain ⟨c, rfl⟩ := (matrixM_mulVec_eq_zero_iff hM r x).mp hx
  rw [quasiSteadyCol_def]
  congr 1
  have hsum : ∑ i : Fin nv, kernelVec M r i ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_sum_kernelVec hM r)).ne'
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hmass
  field_simp [hdv, hsum]
  linarith [hmass]

/-- Every discrete $v$-wise quasi-steady state with $H \ge 0$, $\Delta v > 0$, $a \ne 0$ is
automatically entrywise nonnegative. -/
theorem isDiscreteQuasiSteady_nonneg [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv)
    {c : NnlifCoeffs} (ha : c.a ≠ 0) (r : Fin nv) {H : Fin (nw + 1) → ℝ}
    (hH : ∀ j, 0 ≤ H j) {P : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hqs : IsDiscreteQuasiSteady g c r H P) :
    ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)), 0 ≤ P i j := by
  obtain ⟨hbc, hmarg, hmat⟩ := (isDiscreteQuasiSteady_iff_matrixEq hdv ha r H P).mp hqs
  intro i j
  by_cases hi : i.val < nv
  · let iAct : Fin nv := ⟨i.val, hi⟩
    have hcast : iAct.castSucc = i := Fin.ext rfl
    have hM := sgNodeWeights_pos g c (totalFiringRate g c P) j
    have hm_j : matrixM (sgNodeWeights g c (totalFiringRate g c P) j) r *ᵥ
        (fun i' ↦ P i'.castSucc j) = 0 := by
      simpa [schemeMatrixM_def] using hmat j
    have hw_j : g.dv * ∑ i' : Fin nv, P i'.castSucc j = H j := by
      simpa [weightDist_def] using hmarg j
    have hcol := eq_quasiSteadyCol_of_mulVec_eq_zero hM r hdv.ne' hm_j hw_j
    rw [← hcast]
    change 0 ≤ (fun i' ↦ P i'.castSucc j) iAct
    have hi_eq : (fun i' ↦ P i'.castSucc j) iAct =
        quasiSteadyCol (sgNodeWeights g c (totalFiringRate g c P) j) r g.dv (H j) iAct :=
      congrFun hcol iAct
    rw [hi_eq]
    exact quasiSteadyCol_nonneg hM r hdv (hH j) iAct
  · have hilast : i = Fin.last nv := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hilast
    rw [hbc j]

/-- Continuity of `nbar ↦ sgWeight g c nbar i j` on `s` whenever `c.σ` is continuous on `s`. -/
theorem continuousOn_sgWeight (s : Set ℝ) (g : Grid nv nw) {c : NnlifCoeffs}
    (hσ : ContinuousOn c.σ s) (i : Fin (nv + 1)) (j : Fin (nw + 1)) :
    ContinuousOn (fun nbar : ℝ ↦ sgWeight g c nbar i j) s := by
  simp_rw [sgWeight_def]
  exact Real.continuous_exp.comp_continuousOn
    ((((continuousOn_const.add hσ).pow 2).div_const (2 * c.a)).neg)

/-- Continuity of `nbar ↦ sgWeight g c nbar i j` whenever `c.σ` is continuous. -/
theorem continuous_sgWeight (g : Grid nv nw) {c : NnlifCoeffs} (hσ : Continuous c.σ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) :
    Continuous (fun nbar : ℝ ↦ sgWeight g c nbar i j) :=
  continuousOn_univ.mp (continuousOn_sgWeight Set.univ g hσ.continuousOn i j)

/-- Continuity of `nbar ↦ sgNodeWeights g c nbar j i` on `s` whenever `c.σ` is continuous on `s`.
-/
theorem continuousOn_sgNodeWeights (s : Set ℝ) (g : Grid nv nw) {c : NnlifCoeffs}
    (hσ : ContinuousOn c.σ s) (j : Fin (nw + 1)) (i : Fin nv) :
    ContinuousOn (fun nbar : ℝ ↦ sgNodeWeights g c nbar j i) s := by
  simp_rw [sgNodeWeights_def]
  exact continuousOn_sgWeight s g hσ i.castSucc j

private lemma continuousOn_harmonicMean_weights (s : Set ℝ) (g : Grid nv nw) {c : NnlifCoeffs}
    (hσ : ContinuousOn c.σ s) (j : Fin (nw + 1)) (i₁ i₂ : Fin nv) :
    ContinuousOn (fun nbar : ℝ ↦
      harmonicMean (sgNodeWeights g c nbar j i₁) (sgNodeWeights g c nbar j i₂)) s := by
  simp_rw [harmonicMean_def]
  refine ((continuousOn_const.mul (continuousOn_sgNodeWeights s g hσ j i₁)).mul
    (continuousOn_sgNodeWeights s g hσ j i₂)).div
    ((continuousOn_sgNodeWeights s g hσ j i₁).add (continuousOn_sgNodeWeights s g hσ j i₂))
    fun x _ ↦ (add_pos (sgNodeWeights_pos g c x j i₁) (sgNodeWeights_pos g c x j i₂)).ne'

private lemma continuousOn_kernelVec_scheme_aux [NeZero nv] (s : Set ℝ) (g : Grid nv nw)
    {c : NnlifCoeffs} (hσ : ContinuousOn c.σ s) (j : Fin (nw + 1)) (r : Fin nv) :
    ∀ d : ℕ, d ≤ nv - 1 → ∀ i : Fin nv, i.val = nv - 1 - d →
      ContinuousOn (fun nbar : ℝ ↦ kernelVec (sgNodeWeights g c nbar j) r i) s
  | 0, _, i, hi => by
    have hilast : i = lastActiveIdx nv := Fin.ext (by simp [val_lastActiveIdx]; omega)
    subst hilast
    simp_rw [kernelVec_last]
    exact continuousOn_const
  | d + 1, hd, i, hi => by
    have hk : i.val + 1 < nv := by omega
    have hih := continuousOn_kernelVec_scheme_aux s g hσ j r d (by omega)
      ⟨i.val + 1, hk⟩ (by simp; omega)
    have heq :
        (fun nbar : ℝ ↦ kernelVec (sgNodeWeights g c nbar j) r i) =
          fun nbar : ℝ ↦
            (sgNodeWeights g c nbar j i / sgNodeWeights g c nbar j ⟨i.val + 1, hk⟩) *
              kernelVec (sgNodeWeights g c nbar j) r ⟨i.val + 1, hk⟩ +
            (if r.val ≤ i.val then
              sgNodeWeights g c nbar j i /
                harmonicMean (sgNodeWeights g c nbar j i)
                  (sgNodeWeights g c nbar j ⟨i.val + 1, hk⟩)
            else 0) := by
      funext nbar
      have hrec := kernelVec_succ (sgNodeWeights g c nbar j) r hk
      have hieq : (⟨i.val, by omega⟩ : Fin nv) = i := Fin.ext rfl
      rw [hieq] at hrec
      exact hrec
    rw [heq]
    have hratio :
        ContinuousOn (fun nbar : ℝ ↦
          sgNodeWeights g c nbar j i / sgNodeWeights g c nbar j ⟨i.val + 1, hk⟩) s :=
      (continuousOn_sgNodeWeights s g hσ j i).div
        (continuousOn_sgNodeWeights s g hσ j _) fun x _ ↦ (sgNodeWeights_pos g c x j _).ne'
    have hterm1 := hratio.mul hih
    by_cases hrk : r.val ≤ i.val
    · simp only [ite_eq_left hrk]
      have hhm :
          ContinuousOn (fun nbar : ℝ ↦
            sgNodeWeights g c nbar j i /
              harmonicMean (sgNodeWeights g c nbar j i)
                (sgNodeWeights g c nbar j ⟨i.val + 1, hk⟩)) s :=
        (continuousOn_sgNodeWeights s g hσ j i).div
          (continuousOn_harmonicMean_weights s g hσ j i _) fun x _ ↦
            (harmonicMean_pos (sgNodeWeights_pos g c x j _) (sgNodeWeights_pos g c x j _)).ne'
      exact hterm1.add hhm
    · simp only [ite_eq_right hrk]
      exact hterm1.add continuousOn_const

/-- Continuity of `nbar ↦ kernelVec (sgNodeWeights g c nbar j) r i` on `s` whenever `c.σ` is
continuous on `s`. -/
theorem continuousOn_kernelVec_scheme [NeZero nv] (s : Set ℝ) (g : Grid nv nw) {c : NnlifCoeffs}
    (hσ : ContinuousOn c.σ s) (j : Fin (nw + 1)) (r i : Fin nv) :
    ContinuousOn (fun nbar : ℝ ↦ kernelVec (sgNodeWeights g c nbar j) r i) s :=
  continuousOn_kernelVec_scheme_aux s g hσ j r (nv - 1 - i.val) (Nat.sub_le _ _) i
    (by have := NeZero.pos nv; omega)

/-- Continuity of `nbar ↦ kernelVec (sgNodeWeights g c nbar j) r i` whenever `c.σ` is
continuous. -/
theorem continuous_kernelVec_scheme [NeZero nv] (g : Grid nv nw) {c : NnlifCoeffs}
    (hσ : Continuous c.σ) (j : Fin (nw + 1)) (r i : Fin nv) :
    Continuous (fun nbar : ℝ ↦ kernelVec (sgNodeWeights g c nbar j) r i) :=
  continuousOn_univ.mp (continuousOn_kernelVec_scheme Set.univ g hσ.continuousOn j r i)

/-- **Existence and nonnegativity of discrete $v$-wise quasi-steady states**: for $\Delta v > 0$,
$\Delta w > 0$, $a > 0$, $\sigma$ continuous on $[0, \infty)$, and any nonnegative weight marginal
$H \ge 0$, there exists a nonnegative discrete $v$-wise quasi-steady density `P ≥ 0`. -/
theorem exists_isDiscreteQuasiSteady [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv)
    (hdw : 0 < g.dw) {c : NnlifCoeffs} (ha : 0 < c.a) (hσ : ContinuousOn c.σ (Set.Ici 0))
    (r : Fin nv) {H : Fin (nw + 1) → ℝ} (hH : ∀ j, 0 ≤ H j) :
    ∃ P : Fin (nv + 1) → Fin (nw + 1) → ℝ,
      (∀ i j, 0 ≤ P i j) ∧ IsDiscreteQuasiSteady g c r H P := by
  let qsGrid (nbar : ℝ) : Fin (nv + 1) → Fin (nw + 1) → ℝ := fun i j ↦
    if hi : i.val < nv then
      quasiSteadyCol (sgNodeWeights g c nbar j) r g.dv (H j) ⟨i.val, hi⟩
    else 0
  let F (nbar : ℝ) : ℝ := totalFiringRate g c (qsGrid nbar)
  have hqs_last (nbar : ℝ) (j : Fin (nw + 1)) : qsGrid nbar (Fin.last nv) j = 0 := by
    dsimp only [qsGrid]
    rw [dite_eq_right (by simp)]
  have hqs_cast (nbar : ℝ) (i : Fin nv) (j : Fin (nw + 1)) :
      qsGrid nbar i.castSucc j =
        quasiSteadyCol (sgNodeWeights g c nbar j) r g.dv (H j) i := by
    dsimp only [qsGrid]
    rw [dite_eq_left (Fin.val_castSucc i ▸ i.isLt)]
    rfl
  let B : ℝ := g.dw * ∑ j : Fin (nw + 1), c.a * (H j / g.dv) / g.dv
  have hB0 : 0 ≤ B := mul_nonneg hdw.le <| Finset.sum_nonneg fun j _ ↦
    div_nonneg (mul_nonneg ha.le (div_nonneg (hH j) hdv.le)) hdv.le
  have hF_nonneg (nbar : ℝ) : 0 ≤ F nbar := by
    refine totalFiringRate_nonneg ha.le hdv.le hdw.le fun j ↦ ?_
    rw [hqs_cast]
    exact quasiSteadyCol_nonneg (sgNodeWeights_pos g c nbar j) r hdv (hH j) _
  have hF_le (nbar : ℝ) : F nbar ≤ B := by
    dsimp only [F]
    rw [totalFiringRate_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hdw.le
    rw [firingRate_def, hqs_cast, quasiSteadyCol_def, Pi.smul_apply, smul_eq_mul, kernelVec_last,
      mul_one]
    have hsum_ge : 1 ≤ ∑ i : Fin nv, kernelVec (sgNodeWeights g c nbar j) r i :=
      one_le_sum_kernelVec (sgNodeWeights_pos g c nbar j) r
    have hdiv_le : (H j / g.dv) / ∑ i : Fin nv, kernelVec (sgNodeWeights g c nbar j) r i ≤
        H j / g.dv :=
      div_le_self (div_nonneg (hH j) hdv.le) hsum_ge
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le ha.le) hdv.le
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    simp_rw [F, totalFiringRate_def, firingRate_def, hqs_cast, quasiSteadyCol_def,
      Pi.smul_apply, smul_eq_mul, kernelVec_last, mul_one]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
    have hsum_cont : ContinuousOn (fun nbar : ℝ ↦
        ∑ i : Fin nv, kernelVec (sgNodeWeights g c nbar j) r i) (Set.Ici 0) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_kernelVec_scheme (Set.Ici 0) g hσ j r i
    have hcol_cont : ContinuousOn (fun nbar : ℝ ↦
        (H j / g.dv) / ∑ i : Fin nv, kernelVec (sgNodeWeights g c nbar j) r i) (Set.Ici 0) :=
      continuousOn_const.div hsum_cont fun x _ ↦
        (lt_of_lt_of_le zero_lt_one (one_le_sum_kernelVec (sgNodeWeights_pos g c x j) r)).ne'
    exact (continuousOn_const.mul hcol_cont).div_const g.dv
  have hsub_cont : ContinuousOn (fun nbar : ℝ ↦ F nbar - nbar) (Set.Icc 0 B) :=
    (hF_cont.sub continuousOn_id).mono Set.Icc_subset_Ici_self
  have h0 : 0 ≤ F 0 - 0 := by linarith [hF_nonneg 0]
  have hB : F B - B ≤ 0 := by linarith [hF_le B]
  obtain ⟨nbarStar, _, hnbar_eq⟩ := intermediate_value_Icc' hB0 hsub_cont ⟨hB, h0⟩
  have hfix : totalFiringRate g c (qsGrid nbarStar) = nbarStar := by linarith [hnbar_eq]
  refine ⟨qsGrid nbarStar, fun i j ↦ ?_, hqs_last nbarStar, fun j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hi : i.val < nv
    · let iAct : Fin nv := ⟨i.val, hi⟩
      have hcast : iAct.castSucc = i := Fin.ext rfl
      rw [← hcast, hqs_cast]
      exact quasiSteadyCol_nonneg (sgNodeWeights_pos g c nbarStar j) r hdv (hH j) iAct
    · have hilast : i = Fin.last nv := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hilast
      rw [hqs_last]
  · rw [weightDist_def]
    simp_rw [hqs_cast]
    exact dv_mul_sum_quasiSteadyCol (sgNodeWeights_pos g c nbarStar j) r hdv.ne' (H j)
  · have hrow := smul_matrixM_mulVec_eq_vFlux_diff (sgNodeWeights g c nbarStar j) g hdv c.a r
      (fun i' ↦ qsGrid nbarStar i'.castSucc j) i
    have hker : matrixM (sgNodeWeights g c nbarStar j) r *ᵥ
        (fun i' ↦ qsGrid nbarStar i'.castSucc j) = 0 := by
      have hfun : (fun i' ↦ qsGrid nbarStar i'.castSucc j) =
          quasiSteadyCol (sgNodeWeights g c nbarStar j) r g.dv (H j) :=
        funext fun i' ↦ hqs_cast nbarStar i' j
      rw [hfun]
      exact matrixM_mulVec_quasiSteadyCol (sgNodeWeights_pos g c nbarStar j) r g.dv (H j)
    rw [hker, smul_zero, Pi.zero_apply, zero_eq_neg] at hrow
    have hdiff0 :
        vFlux (sgNodeWeights g c nbarStar j) g c.a r
            (c.a * qsGrid nbarStar (lastActiveIdx nv).castSucc j / g.dv)
            (fun i' ↦ qsGrid nbarStar i'.castSucc j) i.succ -
          vFlux (sgNodeWeights g c nbarStar j) g c.a r
            (c.a * qsGrid nbarStar (lastActiveIdx nv).castSucc j / g.dv)
            (fun i' ↦ qsGrid nbarStar i'.castSucc j) i.castSucc = 0 :=
      (mul_eq_zero.mp hrow).resolve_left hdv.ne'
    simpa only [hfix, firingRate_def] using hdiff0

end QuasiSteady

/-! ### 2. Nonlinear $v$-FI Step Existence -/

section VFIExistence

variable {nv nw : ℕ}

/-- Linear $v$-step column solver `(vStepMatrix g c (M j) r)⁻¹ *ᵥ (c.eps • pStar_{:, j})`. -/
def vStepColSol [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (M : Fin nv → ℝ) (r : Fin nv)
    (pStarCol : Fin nv → ℝ) : Fin nv → ℝ :=
  (vStepMatrix g c M r)⁻¹ *ᵥ (c.eps • pStarCol)

/-- Definitional unfolding of `vStepColSol`. -/
theorem vStepColSol_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (M : Fin nv → ℝ)
    (r : Fin nv) (pStarCol : Fin nv → ℝ) :
    vStepColSol g c M r pStarCol = (vStepMatrix g c M r)⁻¹ *ᵥ (c.eps • pStarCol) := rfl

/-- Full grid solution of the linear $v$-step with zero right Dirichlet boundary value. -/
def vStepGridSol [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) : ℝ :=
  if hi : i.val < nv then
    vStepColSol g c (M j) r (fun i' ↦ pStar i'.castSucc j) ⟨i.val, hi⟩
  else 0

/-- Definitional unfolding of `vStepGridSol`. -/
theorem vStepGridSol_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) :
    vStepGridSol g c r M pStar i j =
      if hi : i.val < nv then
        vStepColSol g c (M j) r (fun i' ↦ pStar i'.castSucc j) ⟨i.val, hi⟩
      else 0 := rfl

@[simp, grind =]
theorem vStepGridSol_last [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ)
    (j : Fin (nw + 1)) :
    vStepGridSol g c r M pStar (Fin.last nv) j = 0 := by
  simp [vStepGridSol_def]

@[simp, grind =]
theorem vStepGridSol_castSucc [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ)
    (i : Fin nv) (j : Fin (nw + 1)) :
    vStepGridSol g c r M pStar i.castSucc j =
      vStepColSol g c (M j) r (fun i' ↦ pStar i'.castSucc j) i := by
  rw [vStepGridSol_def, dite_eq_left (Fin.val_castSucc i ▸ i.isLt)]
  rfl

/-- `vStepGridSol` solves `IsVSplitStep g c r M pStar` whenever $\Delta v > 0$, $\Delta t > 0$,
$\varepsilon > 0$, $a \ge 0$, and $M > 0$. -/
theorem isVSplitStep_vStepGridSol [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {M : Fin (nw + 1) → Fin nv → ℝ} (hM : ∀ j i, 0 < M j i)
    (pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsVSplitStep g c r M pStar (vStepGridSol g c r M pStar) := by
  refine (isVSplitStep_iff_matrixEq hdv hdt.ne' heps.ne' r M pStar
    (vStepGridSol g c r M pStar)).mpr ⟨vStepGridSol_last g c r M pStar, fun j ↦ ?_⟩
  have hdet : IsUnit (vStepMatrix g c (M j) r).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (vStepMatrix_isMonotone hdt.le heps ha (hM j) r).isUnit
  have hfun : (fun i : Fin nv ↦ vStepGridSol g c r M pStar i.castSucc j) =
      vStepColSol g c (M j) r (fun i' ↦ pStar i'.castSucc j) :=
    funext fun i ↦ vStepGridSol_castSucc g c r M pStar i j
  rw [hfun, vStepColSol_def, ← vStepMatrix_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma continuousOn_tridiagSG_scheme (s : Set ℝ) (g : Grid nv nw) {c : NnlifCoeffs}
    (hσ : ContinuousOn c.σ s) (j : Fin (nw + 1)) (i k : Fin nv) :
    ContinuousOn (fun nbar : ℝ ↦ tridiagSG (sgNodeWeights g c nbar j) i k) s := by
  simp_rw [tridiagSG_apply]
  by_cases hik : i = k
  · simp only [ite_eq_left hik]
    have hleft :
        ContinuousOn (fun nbar : ℝ ↦
          if hlo : 0 < i.val then
            harmonicMean (sgNodeWeights g c nbar j ⟨i.val - 1, by omega⟩)
              (sgNodeWeights g c nbar j i) / sgNodeWeights g c nbar j i
          else 0) s := by
      by_cases hlo : 0 < i.val
      · simp only [dite_eq_left hlo]
        exact (continuousOn_harmonicMean_weights s g hσ j _ i).div
          (continuousOn_sgNodeWeights s g hσ j i) fun x _ ↦
            (sgNodeWeights_pos g c x j i).ne'
      · simp only [dite_eq_right hlo]; exact continuousOn_const
    have hright :
        ContinuousOn (fun nbar : ℝ ↦
          if hhi : i.val + 1 < nv then
            harmonicMean (sgNodeWeights g c nbar j i)
              (sgNodeWeights g c nbar j ⟨i.val + 1, hhi⟩) / sgNodeWeights g c nbar j i
          else 0) s := by
      by_cases hhi : i.val + 1 < nv
      · simp only [dite_eq_left hhi]
        exact (continuousOn_harmonicMean_weights s g hσ j i _).div
          (continuousOn_sgNodeWeights s g hσ j i) fun x _ ↦
            (sgNodeWeights_pos g c x j i).ne'
      · simp only [dite_eq_right hhi]; exact continuousOn_const
    exact hleft.add hright
  · simp only [ite_eq_right hik]
    by_cases hs : k.val = i.val + 1
    · simp only [ite_eq_left hs]
      exact ((continuousOn_harmonicMean_weights s g hσ j i k).neg).div
        (continuousOn_sgNodeWeights s g hσ j k) fun x _ ↦ (sgNodeWeights_pos g c x j k).ne'
    · simp only [ite_eq_right hs]
      by_cases hp : i.val = k.val + 1
      · simp only [ite_eq_left hp]
        exact ((continuousOn_harmonicMean_weights s g hσ j k i).neg).div
          (continuousOn_sgNodeWeights s g hσ j k) fun x _ ↦ (sgNodeWeights_pos g c x j k).ne'
      · simp only [ite_eq_right hp]; exact continuousOn_const

private lemma continuousOn_vStepMatrix_inv [NeZero nv] (s : Set ℝ) {g : Grid nv nw}
    (hdt : 0 ≤ g.dt) {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a)
    (hσ : ContinuousOn c.σ s) (j : Fin (nw + 1)) (r : Fin nv) :
    ContinuousOn (fun nbar : ℝ ↦ (vStepMatrix g c (sgNodeWeights g c nbar j) r)⁻¹) s := by
  have hA : ContinuousOn (fun nbar : ℝ ↦ vStepMatrix g c (sgNodeWeights g c nbar j) r) s := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ ?_
    simp_rw [vStepMatrix_def, Matrix.add_apply, Matrix.smul_apply, matrixM_def, Matrix.add_apply,
      smul_eq_mul]
    exact continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_tridiagSG_scheme s g hσ j i k).add continuousOn_const))
  refine fun nbar hnbar ↦ ?_
  have hdet_ne : (vStepMatrix g c (sgNodeWeights g c nbar j) r).det ≠ 0 :=
    (vStepMatrix_isNonsingularMMatrix hdt heps ha (sgNodeWeights_pos g c nbar j) r).det_ne_zero
  have hinv_cont : ContinuousAt Ring.inverse (vStepMatrix g c (sgNodeWeights g c nbar j) r).det :=
    (continuousAt_inv₀ hdet_ne).congr (Eventually.of_forall fun y ↦ (Ring.inverse_eq_inv y).symm)
  exact ContinuousAt.comp_continuousWithinAt (g := Inv.inv)
    (continuousAt_matrix_inv (vStepMatrix g c (sgNodeWeights g c nbar j) r) hinv_cont)
    (hA nbar hnbar)

/-- **Existence and nonnegativity of nonlinear $v$-FI scheme steps**: under $\Delta v > 0$,
$\Delta w > 0$, $\Delta t > 0$, $\varepsilon > 0$, $a > 0$, $\sigma$ continuous on $[0, \infty)$,
boundary condition $p_{n_v, j} = 0$, and nonnegativity of the explicit $w$-step Godunov update on
active cells, there exists a nonnegative grid density `pNext ≥ 0` solving `IsVFIStep g c r p pNext`.
-/
theorem exists_isVFIStep_of_wCFL [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdw : 0 < g.dw)
    (hdt : 0 < g.dt) {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 < c.a)
    (hσ : ContinuousOn c.σ (Set.Ici 0)) (r : Fin nv) {p : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0)
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) :
    ∃ pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ,
      (∀ i j, 0 ≤ pNext i j) ∧ IsVFIStep g c r p pNext := by
  let pStar := wSplitUpdate g c p
  have hpStar_nonneg : ∀ (i : Fin nv) (j : Fin (nw + 1)), 0 ≤ pStar i.castSucc j := fun i j ↦ by
    dsimp only [pStar]
    rw [wSplitUpdate_castSucc]
    exact hcfl i j
  let sol (nbar : ℝ) := vStepGridSol g c r (sgNodeWeights g c nbar) pStar
  let F (nbar : ℝ) : ℝ := totalFiringRate g c (sol nbar)
  have hsol_vsplit (nbar : ℝ) : IsVSplitStep g c r (sgNodeWeights g c nbar) pStar (sol nbar) :=
    isVSplitStep_vStepGridSol hdv hdt heps ha.le r (sgNodeWeights_pos g c nbar) pStar
  have hsol_nonneg (nbar : ℝ) (i : Fin (nv + 1)) (j : Fin (nw + 1)) : 0 ≤ sol nbar i j :=
    isVSplitStep_nonneg hdv hdt heps ha.le r (sgNodeWeights_pos g c nbar) (hsol_vsplit nbar)
      hpStar_nonneg i j
  have hsol_col_sum (nbar : ℝ) (j : Fin (nw + 1)) :
      ∑ i : Fin nv, sol nbar i.castSucc j = ∑ i : Fin nv, pStar i.castSucc j :=
    sum_active_eq_of_isVSplitStep hdt.ne' (hsol_vsplit nbar) j
  let B : ℝ := g.dw * ∑ j : Fin (nw + 1), c.a * (∑ i : Fin nv, pStar i.castSucc j) / g.dv
  have hB0 : 0 ≤ B := mul_nonneg hdw.le <| Finset.sum_nonneg fun j _ ↦
    div_nonneg (mul_nonneg ha.le (Finset.sum_nonneg fun i _ ↦ hpStar_nonneg i j)) hdv.le
  have hF_nonneg (nbar : ℝ) : 0 ≤ F nbar :=
    totalFiringRate_nonneg ha.le hdv.le hdw.le fun j ↦ hsol_nonneg nbar _ j
  have hF_le (nbar : ℝ) : F nbar ≤ B := by
    dsimp only [F]
    rw [totalFiringRate_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hdw.le
    rw [firingRate_def]
    have hle_sum : sol nbar (lastActiveIdx nv).castSucc j ≤ ∑ i : Fin nv, pStar i.castSucc j := by
      rw [← hsol_col_sum nbar j]
      exact Finset.single_le_sum (fun i : Fin nv ↦ fun _ ↦ hsol_nonneg nbar i.castSucc j)
        (Finset.mem_univ _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_sum ha.le) hdv.le
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    simp_rw [F, totalFiringRate_def, firingRate_def, sol, vStepGridSol_castSucc, vStepColSol_def]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
    have hmat_inv := continuousOn_vStepMatrix_inv (Set.Ici 0) hdt.le heps ha.le hσ j r
    have hvec : ContinuousOn (fun nbar : ℝ ↦
        (vStepMatrix g c (sgNodeWeights g c nbar j) r)⁻¹ *ᵥ
          (c.eps • fun i' : Fin nv ↦ pStar i'.castSucc j)) (Set.Ici 0) :=
      (continuous_id.matrix_mulVec continuous_const).comp_continuousOn hmat_inv
    have hpt : ContinuousOn (fun nbar : ℝ ↦
        ((vStepMatrix g c (sgNodeWeights g c nbar j) r)⁻¹ *ᵥ
          (c.eps • fun i' : Fin nv ↦ pStar i'.castSucc j)) (lastActiveIdx nv)) (Set.Ici 0) :=
      (continuous_apply (lastActiveIdx nv)).comp_continuousOn hvec
    exact (continuousOn_const.mul hpt).div_const g.dv
  have hsub_cont : ContinuousOn (fun nbar : ℝ ↦ F nbar - nbar) (Set.Icc 0 B) :=
    (hF_cont.sub continuousOn_id).mono Set.Icc_subset_Ici_self
  have h0 : 0 ≤ F 0 - 0 := by linarith [hF_nonneg 0]
  have hB : F B - B ≤ 0 := by linarith [hF_le B]
  obtain ⟨nbarStar, _, hnbar_eq⟩ := intermediate_value_Icc' hB0 hsub_cont ⟨hB, h0⟩
  have hfix : totalFiringRate g c (sol nbarStar) = nbarStar := by linarith [hnbar_eq]
  refine ⟨sol nbarStar, hsol_nonneg nbarStar, ?_⟩
  rw [isVFIStep_iff, isSchemeStep_iff_exists_split hdt.ne' c r _ hbc]
  refine ⟨pStar, isWSplitStep_wSplitUpdate hdt.ne' c p, ?_⟩
  simpa only [hfix] using hsol_vsplit nbarStar

end VFIExistence

/-! ### 3. Asymptotic-Preserving ($\varepsilon \to 0^+$) Convergence Theorems -/

section AsymptoticPreserving

variable {nv nw : ℕ}

/-- All-ones $n \times n$ matrix `E_{i j} = 1` used to project out the zero-sum subspace. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional entry evaluation of `allOnesMatrix`. -/
theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) : allOnesMatrix n i j = 1 := rfl

/-- Action of `allOnesMatrix n` on a vector `x`: every entry equals `∑ j, x j`. -/
theorem allOnesMatrix_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (allOnesMatrix n *ᵥ x) i = ∑ j : Fin n, x j := by
  simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply]

/-- Augmenting `matrixM M r` by `allOnesMatrix nv` yields an invertible matrix whenever
`∀ i, 0 < M i`. -/
theorem isUnit_matrixM_add_ones [NeZero nv] {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv) :
    IsUnit (matrixM M r + allOnesMatrix nv) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (matrixM M r + allOnesMatrix nv).det ≠ 0 := by
    intro h0
    obtain ⟨x, hxne, hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum_rows : ∑ i : Fin nv, ((matrixM M r + allOnesMatrix nv) *ᵥ x) i = 0 := by
      simp [hBx]
    rw [Matrix.add_mulVec] at hsum_rows
    simp_rw [Pi.add_apply, Finset.sum_add_distrib, sum_matrixM_mulVec_eq_zero, zero_add,
      allOnesMatrix_mulVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_eq_zero] at hsum_rows
    have hnv : (nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nv)
    have hxsum : ∑ j : Fin nv, x j = 0 := hsum_rows.resolve_left hnv
    have hEx : allOnesMatrix nv *ᵥ x = 0 := by
      ext i
      rw [allOnesMatrix_mulVec_apply, hxsum, Pi.zero_apply]
    have hMx : matrixM M r *ᵥ x = 0 := by
      have := hBx
      rw [Matrix.add_mulVec, hEx, add_zero] at this
      exact this
    obtain ⟨c, rfl⟩ := (matrixM_mulVec_eq_zero_iff hM r x).mp hMx
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_eq_zero] at hxsum
    have hqsum : ∑ j : Fin nv, kernelVec M r j ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_sum_kernelVec hM r)).ne'
    have hc : c = 0 := hxsum.resolve_right hqsum
    apply hxne
    simp [hc]
  exact hdet.isUnit

/-- Helper: if `∀ j, 0 ≤ a j`, `0 ≤ b j`, and `∑ j, a j = ∑ j, b j`, then
`|a i - b i| ≤ ∑ j, a j` for every `i`. -/
private lemma abs_sub_le_sum_of_nonneg_of_sum_eq {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hsum : ∑ j, a j = ∑ j, b j) (i : ι) :
    |a i - b i| ≤ ∑ j, a j := by
  have hai : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)
  have hbi : b i ≤ ∑ j, a j := hsum ▸ Finset.single_le_sum (fun j _ ↦ hb j) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by linarith [ha i, hbi], by linarith [hai, hb i]⟩

/-- **Quantitative $O(\varepsilon)$ convergence of linear $v$-steps (`IsVSplitStep`) as
$\varepsilon \to 0^+$**: for fixed $\Delta v > 0$, $\Delta t > 0$, $a > 0$, positive weights
`M > 0`, and nonnegative `pStar ≥ 0`, the unique solution `pEps ε` to
`IsVSplitStep g { c with eps := ε } r M pStar (pEps ε)` converges at rate $O(\varepsilon)$ to
the $v$-wise quasi-steady distribution `pEq` with marginals `weightDist g pStar`. -/
theorem vSplitStep_tendsto_quasiSteady [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv)
    (hdt : 0 < g.dt) {c : NnlifCoeffs} (ha : 0 < c.a) (r : Fin nv)
    {M : Fin (nw + 1) → Fin nv → ℝ} (hM : ∀ j i, 0 < M j i)
    {pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hpStar : ∀ (i : Fin nv) (j : Fin (nw + 1)), 0 ≤ pStar i.castSucc j) :
    let pEq : Fin (nv + 1) → Fin (nw + 1) → ℝ := fun i j ↦
      if hi : i.val < nv then
        quasiSteadyCol (M j) r g.dv (weightDist g pStar j) ⟨i.val, hi⟩
      else 0
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ε : ℝ, 0 < ε → ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)),
        |vStepGridSol g { c with eps := ε } r M pStar i j - pEq i j| ≤ C * ε) ∧
      ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)),
        Tendsto (fun ε : ℝ ↦ vStepGridSol g { c with eps := ε } r M pStar i j)
          (𝓝[>] 0) (𝓝 (pEq i j)) := by
  dsimp only
  let κ : ℝ := c.a * g.dt / g.dv ^ 2
  have hκ : 0 < κ := div_pos (mul_pos ha hdt) (sq_pos_of_pos hdv)
  let Bmat (j : Fin (nw + 1)) : Matrix (Fin nv) (Fin nv) ℝ := matrixM (M j) r + allOnesMatrix nv
  let C : ℝ := ∑ j : Fin (nw + 1),
    ((∑ i₀ : Fin nv, ∑ k : Fin nv, |(Bmat j)⁻¹ i₀ k|) *
      (∑ k : Fin nv, pStar k.castSucc j)) / κ
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ div_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ hpStar k j)) hκ.le
  let pEq : Fin (nv + 1) → Fin (nw + 1) → ℝ := fun i j ↦
    if hi : i.val < nv then
      quasiSteadyCol (M j) r g.dv (weightDist g pStar j) ⟨i.val, hi⟩
    else 0
  have hbound : ∀ (ε : ℝ) (_ : 0 < ε) (i : Fin (nv + 1)) (j : Fin (nw + 1)),
      |vStepGridSol g { c with eps := ε } r M pStar i j - pEq i j| ≤ C * ε := by
    intro ε hε i j
    by_cases hi : i.val < nv
    · let iAct : Fin nv := ⟨i.val, hi⟩
      let xEps : Fin nv → ℝ := fun k ↦ vStepGridSol g { c with eps := ε } r M pStar k.castSucc j
      let xStar : Fin nv → ℝ := fun k ↦ pStar k.castSucc j
      let xEq : Fin nv → ℝ := quasiSteadyCol (M j) r g.dv (weightDist g pStar j)
      have hv_eps := isVSplitStep_vStepGridSol (c := { c with eps := ε })
        hdv hdt hε ha.le r hM pStar
      have hxEps_nonneg : ∀ k : Fin nv, 0 ≤ xEps k := fun k ↦
        isVSplitStep_nonneg (c := { c with eps := ε }) hdv hdt hε ha.le r hM hv_eps hpStar
          k.castSucc j
      have hxEps_sum : ∑ k : Fin nv, xEps k = ∑ k : Fin nv, xStar k :=
        sum_active_eq_of_isVSplitStep hdt.ne' hv_eps j
      have hxEq_sum : ∑ k : Fin nv, xEq k = ∑ k : Fin nv, xStar k := by
        have hm := dv_mul_sum_quasiSteadyCol (hM j) r hdv.ne' (weightDist g pStar j)
        rw [weightDist_def] at hm
        exact mul_left_cancel₀ hdv.ne' hm
      have herr_sum : ∑ k : Fin nv, (xEps k - xEq k) = 0 := by
        rw [Finset.sum_sub_distrib, hxEps_sum, hxEq_sum, sub_self]
      have hEx : allOnesMatrix nv *ᵥ (xEps - xEq) = 0 := by
        ext k
        rw [allOnesMatrix_mulVec_apply, Pi.zero_apply]
        simpa [Pi.sub_apply] using herr_sum
      have hmat_eps :
          (ε • (1 : Matrix (Fin nv) (Fin nv) ℝ) + κ • matrixM (M j) r) *ᵥ xEps = ε • xStar := by
        have hstep :=
          ((isVSplitStep_iff_matrixEq hdv hdt.ne' hε.ne' r M pStar _).mp hv_eps).2 j
        simpa [κ, xEps, xStar] using hstep
      have hMxEq : matrixM (M j) r *ᵥ xEq = 0 :=
        matrixM_mulVec_quasiSteadyCol (hM j) r g.dv (weightDist g pStar j)
      have hM_diff : matrixM (M j) r *ᵥ (xEps - xEq) = (ε / κ) • (xStar - xEps) := by
        rw [Matrix.mulVec_sub, hMxEq, sub_zero]
        have h1 : ε • xEps + κ • (matrixM (M j) r *ᵥ xEps) = ε • xStar := by
          simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hmat_eps
        ext k
        have hk := congrFun h1 k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hk ⊢
        field_simp [hκ.ne']
        linarith
      have hB_diff : Bmat j *ᵥ (xEps - xEq) = (ε / κ) • (xStar - xEps) := by
        rw [Matrix.add_mulVec, hEx, add_zero, hM_diff]
      have hBunit : IsUnit (Bmat j).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_matrixM_add_ones (hM j) r)
      have herr_eq : xEps - xEq = (ε / κ) • ((Bmat j)⁻¹ *ᵥ (xStar - xEps)) := by
        calc xEps - xEq
            = ((Bmat j)⁻¹ * Bmat j) *ᵥ (xEps - xEq) := by
                rw [Matrix.nonsing_inv_mul _ hBunit, Matrix.one_mulVec]
          _ = (Bmat j)⁻¹ *ᵥ (Bmat j *ᵥ (xEps - xEq)) :=
                (Matrix.mulVec_mulVec (xEps - xEq) (Bmat j)⁻¹ (Bmat j)).symm
          _ = (Bmat j)⁻¹ *ᵥ ((ε / κ) • (xStar - xEps)) := by rw [hB_diff]
          _ = (ε / κ) • ((Bmat j)⁻¹ *ᵥ (xStar - xEps)) := Matrix.mulVec_smul _ _ _
      have hi_eq : vStepGridSol g { c with eps := ε } r M pStar i j - pEq i j =
          (xEps - xEq) iAct := by
        have hcast : iAct.castSucc = i := Fin.ext rfl
        have hpEq_i : pEq i j = xEq iAct := by
          dsimp only [pEq]
          rw [dite_eq_left hi]
        rw [hpEq_i, ← hcast]
        rfl
      rw [hi_eq, herr_eq, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (div_pos hε hκ)]
      have hmul_vec_le : |((Bmat j)⁻¹ *ᵥ (xStar - xEps)) iAct| ≤
          (∑ i₀ : Fin nv, ∑ k : Fin nv, |(Bmat j)⁻¹ i₀ k|) * (∑ k : Fin nv, xStar k) := by
        calc |((Bmat j)⁻¹ *ᵥ (xStar - xEps)) iAct|
            = |∑ k : Fin nv, (Bmat j)⁻¹ iAct k * (xStar k - xEps k)| := by
                simp [Matrix.mulVec, dotProduct]
          _ ≤ ∑ k : Fin nv, |(Bmat j)⁻¹ iAct k * (xStar k - xEps k)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin nv, |(Bmat j)⁻¹ iAct k| * |xStar k - xEps k| := by
                simp_rw [abs_mul]
          _ ≤ ∑ k : Fin nv, |(Bmat j)⁻¹ iAct k| * (∑ m : Fin nv, xStar m) := by
                refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact abs_sub_le_sum_of_nonneg_of_sum_eq (fun m ↦ hpStar m j) hxEps_nonneg
                  hxEps_sum.symm k
          _ = (∑ k : Fin nv, |(Bmat j)⁻¹ iAct k|) * (∑ m : Fin nv, xStar m) := by
                rw [← Finset.sum_mul]
          _ ≤ (∑ i₀ : Fin nv, ∑ k : Fin nv, |(Bmat j)⁻¹ i₀ k|) * (∑ m : Fin nv, xStar m) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun m _ ↦ hpStar m j)
                exact Finset.single_le_sum
                  (fun i₀ _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg ((Bmat j)⁻¹ i₀ k))
                  (Finset.mem_univ iAct)
      have hCj_le : ((∑ i₀ : Fin nv, ∑ k : Fin nv, |(Bmat j)⁻¹ i₀ k|) *
          (∑ k : Fin nv, xStar k)) / κ ≤ C :=
        Finset.single_le_sum (f := fun j' ↦
          ((∑ i₀ : Fin nv, ∑ k : Fin nv, |(Bmat j')⁻¹ i₀ k|) *
            (∑ k : Fin nv, pStar k.castSucc j')) / κ)
          (fun j' _ ↦ div_nonneg (mul_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.sum_nonneg fun k _ ↦ hpStar k j')) hκ.le)
          (Finset.mem_univ j)
      calc (ε / κ) * |((Bmat j)⁻¹ *ᵥ (xStar - xEps)) iAct|
          ≤ (ε / κ) * ((∑ i₀ : Fin nv, ∑ k : Fin nv, |(Bmat j)⁻¹ i₀ k|) *
              (∑ k : Fin nv, xStar k)) := mul_le_mul_of_nonneg_left hmul_vec_le (div_pos hε hκ).le
        _ = (((∑ i₀ : Fin nv, ∑ k : Fin nv, |(Bmat j)⁻¹ i₀ k|) *
              (∑ k : Fin nv, xStar k)) / κ) * ε := by ring
        _ ≤ C * ε := mul_le_mul_of_nonneg_right hCj_le hε.le
    · have hilast : i = Fin.last nv := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hilast
      have hpEq_last : pEq (Fin.last nv) j = 0 := by
        dsimp only [pEq]
        rw [dite_eq_right (by simp)]
      rw [vStepGridSol_last, hpEq_last, sub_zero, abs_zero]
      exact mul_nonneg hC0 hε.le
  refine ⟨C, hC0, hbound, fun i j ↦ ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨δ / (C + 1), div_pos hδ (by linarith), fun {ε} hε_mem hdist ↦ ?_⟩
  have hε_pos : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hdist
  rw [Real.dist_eq]
  have hb := hbound ε hε_pos i j
  have hlt : C * ε < δ := by
    calc C * ε ≤ (C + 1) * ε := by nlinarith [hε_pos]
      _ < (C + 1) * (δ / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = δ := mul_div_cancel₀ δ (by linarith)
  exact hb.trans_lt hlt

/-- **$v$-SI asymptotic-preserving convergence**: under fixed $\Delta v > 0$, $\Delta t > 0$,
$a > 0$, and nonnegativity of the explicit $w$-step Godunov update on active cells, the $v$-SI
solution $p^{\mathrm{SI}; m+1}(\varepsilon)$ converges at rate $O(\varepsilon)$ as
$\varepsilon \to 0^+$ to the time-delayed $v$-wise quasi-steady state using $\overline{N}^m$ and
$H_j^{*m}$. -/
theorem vsiStep_tendsto_delayed_quasiSteady [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv)
    (hdt : 0 < g.dt) {c : NnlifCoeffs} (ha : 0 < c.a) (r : Fin nv)
    {p : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) :
    let pStar := wSplitUpdate g c p
    let nbarPrev := totalFiringRate g c p
    let pEq : Fin (nv + 1) → Fin (nw + 1) → ℝ := fun i j ↦
      if hi : i.val < nv then
        quasiSteadyCol (sgNodeWeights g c nbarPrev j) r g.dv (weightDist g pStar j) ⟨i.val, hi⟩
      else 0
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ε : ℝ, 0 < ε → ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)),
        |vStepGridSol g { c with eps := ε } r (sgNodeWeights g c nbarPrev) pStar i j -
          pEq i j| ≤ C * ε) ∧
      ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)),
        Tendsto (fun ε : ℝ ↦
          vStepGridSol g { c with eps := ε } r (sgNodeWeights g c nbarPrev) pStar i j)
          (𝓝[>] 0) (𝓝 (pEq i j)) := by
  refine vSplitStep_tendsto_quasiSteady hdv hdt ha r (sgNodeWeights_pos g c (totalFiringRate g c p))
    fun i j ↦ ?_
  rw [wSplitUpdate_castSucc]
  exact hcfl i j

private lemma totalFiringRate_with_eps [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (ε : ℝ)
    (q : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    totalFiringRate g { c with eps := ε } q = totalFiringRate g c q := by
  simp [totalFiringRate_def, firingRate_def]

private lemma wSplitUpdate_with_eps [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (ε : ℝ)
    (q : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    wSplitUpdate g { c with eps := ε } q = wSplitUpdate g c q := by
  ext i j
  simp [wSplitUpdate_def, schemeGodunovWFlux_def, godunovWFlux_def, physWFlux_def,
    advectionCoeff_def, totalFiringRate_def, firingRate_def]

private lemma schemeMatrixM_with_eps [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (ε : ℝ)
    (r : Fin nv) (nbar : ℝ) (j : Fin (nw + 1)) :
    schemeMatrixM g { c with eps := ε } r nbar j = schemeMatrixM g c r nbar j := by
  rw [schemeMatrixM_def, schemeMatrixM_def]
  congr 1

/-- Uniform $O(\varepsilon)$ quasi-steady residual bound for any nonnegative $v$-FI step solution
`pEps` with parameter `ε > 0`. -/
theorem vfiStep_matrixM_residual_bound [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv)
    (hdt : 0 < g.dt) {c : NnlifCoeffs} (ha : 0 < c.a) (r : Fin nv)
    {p pEps : Fin (nv + 1) → Fin (nw + 1) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfi : IsVFIStep g { c with eps := ε } r p pEps)
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) :
    let pStar := wSplitUpdate g c p
    ∀ (i : Fin nv) (j : Fin (nw + 1)),
      |(schemeMatrixM g c r (totalFiringRate g c pEps) j *ᵥ
          (fun i' ↦ pEps i'.castSucc j)) i| ≤
        (g.dv ^ 2 / (c.a * g.dt)) * (∑ k : Fin nv, pStar k.castSucc j) * ε := by
  dsimp only
  have hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0 := by
    rw [isVFIStep_iff] at hfi
    exact fun j ↦ (hfi.1 j).1
  have hpEps_nn : ∀ i j, 0 ≤ pEps i j := by
    refine isVFIStep_nonneg (c := { c with eps := ε }) hdv hdt hε ha.le r hfi fun i j ↦ ?_
    simpa [schemeGodunovWFlux_def, godunovWFlux_def, physWFlux_def, advectionCoeff_def,
      totalFiringRate_def, firingRate_def] using hcfl i j
  have hpStar_nn : ∀ (i : Fin nv) (j : Fin (nw + 1)), 0 ≤ wSplitUpdate g c p i.castSucc j :=
    fun i j ↦ by rw [wSplitUpdate_castSucc]; exact hcfl i j
  have hmat := ((isVFIStep_iff_matrixEq (c := { c with eps := ε }) hdv hdt.ne' hε.ne' r hbc).mp
    hfi).2
  intro i j
  have hj := congrFun (hmat j) i
  simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    totalFiringRate_with_eps, schemeMatrixM_with_eps, wSplitUpdate_with_eps] at hj
  have hrow_eq : (schemeMatrixM g c r (totalFiringRate g c pEps) j *ᵥ
      (fun i' ↦ pEps i'.castSucc j)) i =
      (g.dv ^ 2 / (c.a * g.dt)) * ε *
        (wSplitUpdate g c p i.castSucc j - pEps i.castSucc j) := by
    field_simp [ha.ne', hdt.ne', hdv.ne'] at hj ⊢
    linarith [hj]
  have hcol_sum : ∑ k : Fin nv, pEps k.castSucc j =
      ∑ k : Fin nv, wSplitUpdate g c p k.castSucc j := by
    rw [isVFIStep_iff, isSchemeStep_iff_exists_split hdt.ne' { c with eps := ε } r _ hbc] at hfi
    obtain ⟨pS, hw, hv⟩ := hfi
    have hpS_eq : ∀ k : Fin nv, pS k.castSucc j = wSplitUpdate g c p k.castSucc j := fun k ↦ by
      have h2 := hw.2 k j
      rw [wSplitUpdate_castSucc]
      have hflux_eq : ∀ q, schemeGodunovWFlux g { c with eps := ε } p k q =
          schemeGodunovWFlux g c p k q := fun q ↦ by
        simp [schemeGodunovWFlux_def, godunovWFlux_def, physWFlux_def, advectionCoeff_def,
          totalFiringRate_def, firingRate_def]
      have h1 : (pS k.castSucc j - p k.castSucc j) / g.dt =
          -((schemeGodunovWFlux g c p k j.succ -
            schemeGodunovWFlux g c p k j.castSucc) / g.dw) := by
        rw [← hflux_eq, ← hflux_eq]; linarith
      have hdt0 := hdt.ne'
      calc pS k.castSucc j
          = p k.castSucc j + g.dt * ((pS k.castSucc j - p k.castSucc j) / g.dt) := by
              field_simp [hdt0]; ring
        _ = p k.castSucc j - (g.dt / g.dw) *
              (schemeGodunovWFlux g c p k j.succ - schemeGodunovWFlux g c p k j.castSucc) := by
              rw [h1]; ring
    rw [sum_active_eq_of_isVSplitStep hdt.ne' hv j]
    exact Finset.sum_congr rfl fun k _ ↦ hpS_eq k
  have habs_diff : |wSplitUpdate g c p i.castSucc j - pEps i.castSucc j| ≤
      ∑ k : Fin nv, wSplitUpdate g c p k.castSucc j :=
    abs_sub_le_sum_of_nonneg_of_sum_eq (fun k ↦ hpStar_nn k j) (fun k ↦ hpEps_nn k.castSucc j)
      hcol_sum.symm i
  rw [hrow_eq, abs_mul, abs_of_pos (mul_pos (div_pos (sq_pos_of_pos hdv) (mul_pos ha hdt)) hε)]
  calc ((g.dv ^ 2 / (c.a * g.dt)) * ε) * |wSplitUpdate g c p i.castSucc j - pEps i.castSucc j|
      ≤ ((g.dv ^ 2 / (c.a * g.dt)) * ε) * ∑ k : Fin nv, wSplitUpdate g c p k.castSucc j :=
        mul_le_mul_of_nonneg_left habs_diff
          (mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg ha.le hdt.le)) hε.le)
    _ = (g.dv ^ 2 / (c.a * g.dt)) * (∑ k : Fin nv, wSplitUpdate g c p k.castSucc j) * ε := by
        ring

private lemma continuousOn_schemeMatrixM_mulVec [NeZero nv] {g : Grid nv nw}
    (hdv : 0 ≤ g.dv) (hdw : 0 ≤ g.dw) {c : NnlifCoeffs} (ha : 0 ≤ c.a)
    (hσ : ContinuousOn c.σ (Set.Ici 0)) (r : Fin nv) (j : Fin (nw + 1)) :
    ContinuousOn (fun q : Fin (nv + 1) → Fin (nw + 1) → ℝ ↦
      schemeMatrixM g c r (totalFiringRate g c q) j *ᵥ (fun i' ↦ q i'.castSucc j))
      {q | ∀ i j, 0 ≤ q i j} := by
  let S_nn : Set (Fin (nv + 1) → Fin (nw + 1) → ℝ) := {q | ∀ i j, 0 ≤ q i j}
  have hnbar : Continuous fun q : Fin (nv + 1) → Fin (nw + 1) → ℝ ↦
      totalFiringRate g c q := by
    simp_rw [totalFiringRate_def, firingRate_def]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    have hpt : Continuous fun q : Fin (nv + 1) → Fin (nw + 1) → ℝ ↦
        q (lastActiveIdx nv).castSucc k :=
      (continuous_apply k).comp (continuous_apply (lastActiveIdx nv).castSucc)
    exact (continuous_const.mul hpt).div_const g.dv
  have hmat : ContinuousOn (fun q : Fin (nv + 1) → Fin (nw + 1) → ℝ ↦
      schemeMatrixM g c r (totalFiringRate g c q) j) S_nn := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ ?_
    simp_rw [schemeMatrixM_def, matrixM_def, Matrix.add_apply]
    have hmaps : Set.MapsTo (totalFiringRate g c) S_nn (Set.Ici 0) :=
      fun q hq ↦ totalFiringRate_nonneg ha hdv hdw fun j' ↦ by exact hq _ j'
    exact ((continuousOn_tridiagSG_scheme (Set.Ici 0) g hσ j i k).comp
      (hnbar.continuousOn (s := S_nn)) hmaps).add continuousOn_const
  have hvec : ContinuousOn (fun q : Fin (nv + 1) → Fin (nw + 1) → ℝ ↦
      fun i' : Fin nv ↦ q i'.castSucc j) S_nn :=
    (continuous_pi fun i' ↦ (continuous_apply j).comp (continuous_apply i'.castSucc)).continuousOn
  exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hmat.prodMk hvec)

/-- **$v$-FI asymptotic-preserving limit-point theorem**: for any family `pEps ε` solving
`IsVFIStep g { c with eps := ε } r p (pEps ε)` (`ε > 0`) under nonnegativity of the explicit
$w$-step Godunov update, along any vanishing sequence `ε_k → 0⁺` there exists a subsequence
converging to a nonnegative discrete $v$-wise quasi-steady state `pLim` with marginals
`weightDist g (wSplitUpdate g c p)`. -/
theorem exists_subseq_vfiStep_tendsto [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv)
    (hdw : 0 < g.dw) (hdt : 0 < g.dt) {c : NnlifCoeffs} (ha : 0 < c.a)
    (hσ : ContinuousOn c.σ (Set.Ici 0)) (r : Fin nv) {p : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    {pEps : ℝ → Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hfi : ∀ ε : ℝ, 0 < ε → IsVFIStep g { c with eps := ε } r p (pEps ε))
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc))
    {εSeq : ℕ → ℝ} (hεPos : ∀ k, 0 < εSeq k) (hεLim : Tendsto εSeq atTop (𝓝 0)) :
    ∃ (pLim : Fin (nv + 1) → Fin (nw + 1) → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k ↦ pEps (εSeq (φ k))) atTop (𝓝 pLim) ∧
      (∀ i j, 0 ≤ pLim i j) ∧
      IsDiscreteQuasiSteady g c r (weightDist g (wSplitUpdate g c p)) pLim := by
  let pStar := wSplitUpdate g c p
  have hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0 := by
    have h1 := hfi 1 zero_lt_one
    rw [isVFIStep_iff] at h1
    exact fun j ↦ (h1.1 j).1
  have hpEps_nn : ∀ k i j, 0 ≤ pEps (εSeq k) i j := fun k ↦
    isVFIStep_nonneg (c := { c with eps := εSeq k }) hdv hdt (hεPos k) ha.le r
      (hfi (εSeq k) (hεPos k)) fun i j ↦ by
        simpa [schemeGodunovWFlux_def, godunovWFlux_def, physWFlux_def, advectionCoeff_def,
          totalFiringRate_def, firingRate_def] using hcfl i j
  have hmass_eq : ∀ k, totalMass (pEps (εSeq k)) = totalMass p := fun k ↦
    totalMass_eq_of_isVFIStep (c := { c with eps := εSeq k }) hdt.ne' (hfi (εSeq k) (hεPos k))
  let S : Set (Fin (nv + 1) → Fin (nw + 1) → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc 0 (totalMass p)
  have hS_bdd : Bornology.IsBounded S :=
    Bornology.isBounded_pi.mpr (Or.inr fun _ ↦
      Bornology.isBounded_pi.mpr (Or.inr fun _ ↦ Metric.isBounded_Icc 0 (totalMass p)))
  have hmem : ∀ k, pEps (εSeq k) ∈ S := fun k i _ j _ ↦ by
    refine ⟨hpEps_nn k i j, ?_⟩
    rw [← hmass_eq k, totalMass_def]
    have hrow : pEps (εSeq k) i j ≤ ∑ j' : Fin (nw + 1), pEps (εSeq k) i j' :=
      Finset.single_le_sum (fun j' _ ↦ hpEps_nn k i j') (Finset.mem_univ j)
    have hfull : ∑ j' : Fin (nw + 1), pEps (εSeq k) i j' ≤
        ∑ i' : Fin (nv + 1), ∑ j' : Fin (nw + 1), pEps (εSeq k) i' j' :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hpEps_nn k i' j')
        (Finset.mem_univ i)
    exact hrow.trans hfull
  obtain ⟨pLim, _, φ, hφ_mono, hφ_lim⟩ := tendsto_subseq_of_bounded hS_bdd hmem
  have hlim_ij (i : Fin (nv + 1)) (j : Fin (nw + 1)) :
      Tendsto (fun k ↦ pEps (εSeq (φ k)) i j) atTop (𝓝 (pLim i j)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hφ_lim) i)) j
  have hpLim_nn : ∀ i j, 0 ≤ pLim i j := fun i j ↦
    ge_of_tendsto (hlim_ij i j) (Eventually.of_forall fun k ↦ hpEps_nn (φ k) i j)
  refine ⟨pLim, φ, hφ_mono, hφ_lim, hpLim_nn, ?_⟩
  refine (isDiscreteQuasiSteady_iff_matrixEq hdv ha.ne' r _ pLim).mpr ⟨fun j ↦ ?_, fun j ↦ ?_,
      fun j ↦ ?_⟩
  · have hconst : (fun k ↦ pEps (εSeq (φ k)) (Fin.last nv) j) = fun _ ↦ 0 := by
      funext k
      exact ((isVFIStep_iff g { c with eps := εSeq (φ k) } r p (pEps (εSeq (φ k)))).mp
        (hfi (εSeq (φ k)) (hεPos (φ k)))).1 j |>.2
    have h0 := hlim_ij (Fin.last nv) j
    rw [hconst] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  · have hweight_const (k : ℕ) : weightDist g (pEps (εSeq (φ k))) j = weightDist g pStar j := by
      have hk := hfi (εSeq (φ k)) (hεPos (φ k))
      rw [isVFIStep_iff, isSchemeStep_iff_exists_split hdt.ne' { c with eps := εSeq (φ k) } r
        _ hbc] at hk
      obtain ⟨pS, hw, hv⟩ := hk
      have hpS_col : ∀ i : Fin nv, pS i.castSucc j = pStar i.castSucc j := fun i ↦ by
        have h2 := hw.2 i j
        dsimp only [pStar]
        rw [wSplitUpdate_castSucc]
        have hflux_eq : ∀ q, schemeGodunovWFlux g { c with eps := εSeq (φ k) } p i q =
            schemeGodunovWFlux g c p i q := fun q ↦ by
          simp [schemeGodunovWFlux_def, godunovWFlux_def, physWFlux_def, advectionCoeff_def,
            totalFiringRate_def, firingRate_def]
        have h1 : (pS i.castSucc j - p i.castSucc j) / g.dt =
            -((schemeGodunovWFlux g c p i j.succ -
              schemeGodunovWFlux g c p i j.castSucc) / g.dw) := by
          rw [← hflux_eq, ← hflux_eq]; linarith
        have hdt0 := hdt.ne'
        calc pS i.castSucc j
            = p i.castSucc j + g.dt * ((pS i.castSucc j - p i.castSucc j) / g.dt) := by
                field_simp [hdt0]; ring
          _ = p i.castSucc j - (g.dt / g.dw) *
                (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) := by
                rw [h1]; ring
      rw [weightDist_eq_of_isVSplitStep hdt.ne' hv j, weightDist_def, weightDist_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hpS_col i
    have hw_lim : Tendsto (fun k ↦ weightDist g (pEps (εSeq (φ k))) j) atTop
        (𝓝 (weightDist g pLim j)) := by
      simp_rw [weightDist_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦ hlim_ij i.castSucc j)
    simp_rw [hweight_const] at hw_lim
    exact tendsto_nhds_unique hw_lim tendsto_const_nhds
  · have hres_lim : Tendsto (fun k ↦
        schemeMatrixM g c r (totalFiringRate g c (pEps (εSeq (φ k)))) j *ᵥ
          (fun i' ↦ pEps (εSeq (φ k)) i'.castSucc j))
        atTop (𝓝 (schemeMatrixM g c r (totalFiringRate g c pLim) j *ᵥ
          (fun i' ↦ pLim i'.castSucc j))) :=
      ((continuousOn_schemeMatrixM_mulVec hdv.le hdw.le ha.le hσ r j) pLim hpLim_nn).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
          (Eventually.of_forall fun k ↦ hpEps_nn (φ k)))
    have hres_zero : Tendsto (fun k ↦
        schemeMatrixM g c r (totalFiringRate g c (pEps (εSeq (φ k)))) j *ᵥ
          (fun i' ↦ pEps (εSeq (φ k)) i'.castSucc j)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      have hres_b (k : ℕ) := vfiStep_matrixM_residual_bound hdv hdt ha r (hεPos (φ k))
        (hfi (εSeq (φ k)) (hεPos (φ k))) hcfl i j
      have hupper : Tendsto (fun k ↦
          (g.dv ^ 2 / (c.a * g.dt)) * (∑ m : Fin nv, pStar m.castSucc j) * εSeq (φ k))
          atTop (𝓝 0) := by
        have hsub : Tendsto (εSeq ∘ φ) atTop (𝓝 0) := hεLim.comp hφ_mono.tendsto_atTop
        simpa [mul_zero] using tendsto_const_nhds.mul hsub
      have hlower : Tendsto (fun k ↦
          -((g.dv ^ 2 / (c.a * g.dt)) * (∑ m : Fin nv, pStar m.castSucc j) * εSeq (φ k)))
          atTop (𝓝 0) := by
        simpa only [neg_zero] using hupper.neg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
        (Eventually.of_forall fun k ↦ neg_le_of_abs_le (hres_b k))
        (Eventually.of_forall fun k ↦ le_trans (le_abs_self _) (hres_b k))
    exact tendsto_nhds_unique hres_lim hres_zero

/-- **Full $\varepsilon \to 0^+$ asymptotic-preserving convergence under uniqueness**: when the
discrete $v$-wise quasi-steady state `P` for `H = weightDist g (wSplitUpdate g c p)` is unique,
any $v$-FI family `pEps ε` converges to `P` as $\varepsilon \to 0^+$. -/
theorem vfiStep_tendsto_of_unique [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdw : 0 < g.dw)
    (hdt : 0 < g.dt) {c : NnlifCoeffs} (ha : 0 < c.a) (hσ : ContinuousOn c.σ (Set.Ici 0))
    (r : Fin nv) {p P : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    {pEps : ℝ → Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hfi : ∀ ε : ℝ, 0 < ε → IsVFIStep g { c with eps := ε } r p (pEps ε))
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc))
    (huniq : ∀ Q : Fin (nv + 1) → Fin (nw + 1) → ℝ,
      IsDiscreteQuasiSteady g c r (weightDist g (wSplitUpdate g c p)) Q → Q = P) :
    Tendsto pEps (𝓝[>] 0) (𝓝 P) := by
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hbad⟩ := hnot
  have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ dist ε 0 < 1 / ((k : ℝ) + 1) ∧ δ ≤ dist (pEps ε) P :=
    fun k ↦ hbad (1 / ((k : ℝ) + 1)) (by positivity)
  choose εSeq hεPos hεDist hbad_dist using hex
  have hεLim : Tendsto εSeq atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (hεDist k).trans (hle.trans_lt hN)
  obtain ⟨pLim, φ, hφ_mono, hφ_lim, _, hqs⟩ :=
    exists_subseq_vfiStep_tendsto hdv hdw hdt ha hσ r hfi hcfl hεPos hεLim
  have hpLim_eq : pLim = P := huniq pLim hqs
  subst hpLim_eq
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨K, hK⟩ := hφ_lim δ hδ
  have hk1 := hK K le_rfl
  have hk2 := hbad_dist (φ K)
  linarith

end AsymptoticPreserving

end Papers.arxiv_2109_04667
