module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2102_11980.Defs
public import Papers.arxiv_2102_11980.ExactPenalization
public import Papers.arxiv_2102_11980.ReverseNormCuts

/-!
# An ADMM-Based Method with Augmented Lagrangian Cuts

Formalization of Section 4 ("An ADMM-Based Method") from Kaizhao Sun, Mou Sun, and Wotao Yin,
"Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs"
(`arXiv:2102.11980`, 2021-02-23), proved under standard Lean axioms.

## Main declarations

- **Algorithm 4.1 (`\label{alg: admm}`)**: `admmCutMax`, `IsADMMSeq`, `isADMMSeq_iff`,
  `exists_isADMMSeq`, `IsADMMSeq.z_step_epigraph_iff`.
- **Dual assumptions & projected update example (`\label{assumption: admm1}`, Eqs. (4.4)–(4.5))**:
  `IsADMMDualAssumption`, `isADMMDualAssumption_iff`, `boxClamp`,
  `projectedUpdate_geom_isADMMDualAssumption`, `projectedUpdate_const_isADMMDualAssumption`,
  `exists_projectedUpdate_isADMMDualAssumption`.
- **Convergence (`\label{thm: admm convergence}`)**: `admm_lower_bound_tendsto_optVal`,
  `admm_cluster_valueFun_eq`, `admm_cluster_isPrimalOptimal`, `exists_admm_clusterPt`.
- **Complexity & finite convergence (`\label{thm: admm_complexity}`,
  `\label{thm: admm finite convergence}`)**: `admm_complexity`, `admm_finite_convergence`,
  `admm_lower_upper_bounds`.

## Source correspondence

- `S4_ADMM.tex`:
  - `\label{alg: admm}` (Algorithm 4.1), Eqs. (4.1)–(4.2): `admmCutMax`, `IsADMMSeq`,
    `exists_isADMMSeq`.
  - `\label{assumption: admm1}` (Assumption 4.2): `IsADMMDualAssumption`.
  - Eqs. (4.4)–(4.5): `boxClamp`, `projectedUpdate_geom_isADMMDualAssumption`,
    `projectedUpdate_const_isADMMDualAssumption`, `exists_projectedUpdate_isADMMDualAssumption`.
  - `\label{thm: admm convergence}` (Theorem 4.4): `admm_lower_bound_tendsto_optVal`,
    `admm_cluster_valueFun_eq`, `admm_cluster_isPrimalOptimal`, `exists_admm_clusterPt`.
  - `\label{thm: admm_complexity}` (Theorem 4.5), Eqs. (4.7)–(4.8): `admm_complexity`.
  - `\label{thm: admm finite convergence}` (Theorem 4.7): `admm_finite_convergence`.
  - Valid lower/upper bounds remark: `admm_lower_upper_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_11980

open Optimization
open scoped Matrix

section LocalHelpers

private lemma continuous_mulVec_local {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous fun x : n → ℝ ↦ A *ᵥ x :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const : Continuous fun _ : n → ℝ ↦ A i j).mul (continuous_apply j)

private lemma continuous_dotProduct_const_local {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous fun x : n → ℝ ↦ c ⬝ᵥ x :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)

private lemma continuous_alRelax_inner_local {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : Fin d → ℝ) (mu : Fin m → ℝ) (beta : ℝ) :
    Continuous fun x : Fin n → ℝ ↦ P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
      beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by
  have h1 : Continuous fun x : Fin n → ℝ ↦ P.aReal *ᵥ x + P.bReal *ᵥ z :=
    (continuous_mulVec_local P.aReal).add continuous_const
  exact ((continuous_dotProduct_const_local P.cReal).add
    ((continuous_dotProduct_const_local mu).comp h1)).add
    (continuous_const.mul (continuous_l1Norm.comp h1))

private lemma continuous_residual_prod_local {m n d : ℕ} (P : TwoBlockMILP m n d) :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.residual p.1 p.2 := by
  simp_rw [P.residual_def]
  exact ((continuous_mulVec_local P.aReal).comp continuous_fst).add
    ((continuous_mulVec_local P.bReal).comp continuous_snd)

private lemma continuous_obj_prod_local {m n d : ℕ} (P : TwoBlockMILP m n d) :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.obj p.1 p.2 := by
  simp_rw [P.obj_def]
  exact ((continuous_dotProduct_const_local P.cReal).comp continuous_fst).add
    ((continuous_dotProduct_const_local P.gReal).comp continuous_snd)

private lemma continuous_alFun_primal_local {m n d : ℕ} (P : TwoBlockMILP m n d)
    (lam : Fin m → ℝ) (rho : ℝ) :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.alFun p.1 p.2 lam rho := by
  simp_rw [P.alFun_def]
  exact (continuous_obj_prod_local P |>.add
    ((continuous_dotProduct_const_local lam).comp (continuous_residual_prod_local P))).add
    (continuous_const.mul (continuous_l1Norm.comp (continuous_residual_prod_local P)))

private lemma alFun_zero_le_alRelax_inner {m n d : ℕ} (P : TwoBlockMILP m n d)
    (x : Fin n → ℝ) (z : Fin d → ℝ) {mu : Fin m → ℝ} {beta rhoUnder : ℝ}
    (hlow : rhoUnder ≤ beta - ‖mu‖) :
    P.cReal ⬝ᵥ x + rhoUnder * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) ≤
      P.cReal ⬝ᵥ x + mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) +
        beta * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) := by
  have hholder : -(‖mu‖ * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)) ≤
      mu ⬝ᵥ (P.aReal *ᵥ x + P.bReal *ᵥ z) :=
    (abs_le.mp (abs_dotProduct_le_norm_mul_l1Norm mu _)).1
  have hmul : rhoUnder * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) ≤
      (beta - ‖mu‖) * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) :=
    mul_le_mul_of_nonneg_right hlow (l1Norm_nonneg _)
  linarith

private lemma penaltyValueFun_le_alRelaxFun {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (z : Fin d → ℝ)
    {mu : Fin m → ℝ} {beta rhoUnder : ℝ} (hlow : rhoUnder ≤ beta - ‖mu‖) :
    P.penaltyValueFun rhoUnder z ≤ P.alRelaxFun z mu beta := by
  obtain ⟨x, hx, hval⟩ := P.alRelaxFun_attained hX hXc z mu beta
  rw [P.penaltyValueFun_apply, ← hval]
  have hle := P.valueFun_le_of_mem hXc hx z 0 rhoUnder
  rw [Matrix.mulVec_zero, add_zero] at hle
  exact hle.trans (alFun_zero_le_alRelax_inner P x z hlow)

private lemma penaltyValueFun_mono_rho {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (z : Fin d → ℝ) {rho₁ rho₂ : ℝ}
    (hle : rho₁ ≤ rho₂) : P.penaltyValueFun rho₁ z ≤ P.penaltyValueFun rho₂ z := by
  obtain ⟨x, hx, hval⟩ := P.valueFun_attained hX hXc z 0 rho₂
  rw [P.penaltyValueFun_apply, P.penaltyValueFun_apply, ← hval]
  have h1 := P.valueFun_le_of_mem hXc hx z 0 rho₁
  have hmul : rho₁ * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) ≤
      rho₂ * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z) :=
    mul_le_mul_of_nonneg_right hle (l1Norm_nonneg _)
  linarith

private lemma optVal_le_add_penaltyValueFun {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {rho : ℝ} (hExact : P.PairSupportsExactPenalization 0 rho)
    {z : Fin d → ℝ} (hz : z ∈ P.Z) :
    P.optVal ≤ P.gReal ⬝ᵥ z + P.penaltyValueFun rho z := by
  obtain ⟨x, hx, hval⟩ := P.valueFun_attained (P.nonempty_X hA) hA.compact_X z 0 rho
  have hdual : P.alDualFun 0 rho = P.optVal :=
    P.alDualFun_eq_optVal_of_pairSupportsExactPenalization hA hExact
  have hal := P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx hz 0 rho
  rw [hdual, P.alFun_def, P.obj_def, P.residual_def, zero_dotProduct, add_zero] at hal
  rw [Matrix.mulVec_zero, add_zero] at hval
  rw [P.penaltyValueFun_apply, ← hval]
  linarith

private lemma sub_obj_le_diam {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {x : Fin n → ℝ} (hx : x ∈ P.X) {z : Fin d → ℝ} (hz : z ∈ P.Z) :
    P.optVal - P.obj x z ≤ l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z := by
  obtain ⟨xStar, zStar, hopt⟩ := P.exists_isPrimalOptimal hA
  have hStarObj : P.obj xStar zStar = P.optVal :=
    ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hopt).2
  have hsplit : P.optVal - P.obj x z = P.cReal ⬝ᵥ (xStar - x) + P.gReal ⬝ᵥ (zStar - z) := by
    rw [← hStarObj, P.obj_def, P.obj_def, dotProduct_sub, dotProduct_sub]; ring
  rw [hsplit]
  exact add_le_add
    (dotProduct_sub_le_l1Norm_mul_diamLinfty hA.compact_X.isBounded P.cReal hopt.mem_X hx)
    (dotProduct_sub_le_l1Norm_mul_diamLinfty hA.compact_Z.isBounded P.gReal hopt.mem_Z hz)

private lemma mapClusterPt_of_tendsto_strictMono {α : Type*} [TopologicalSpace α]
    {u : ℕ → α} {a : α} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (fun j ↦ u (φ j)) Filter.atTop (nhds a)) :
    MapClusterPt a Filter.atTop u := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually hs)
  exact ⟨φ (max N M), (le_max_left N M).trans (hφ.id_le (max N M)), hM _ (le_max_right N M)⟩

end LocalHelpers

/-! ### 1. Algorithm 4.1: Cutting-Plane Lower Approximation and ADMM Sequences -/

section AlgorithmDefs

/-- Pointwise supremum `max_{j ∈ [1, k]} \tilde{r}(w; z^{j-1}, \mu^j, \beta^j)` of accumulated
augmented Lagrangian cuts in the ADMM `z`-subproblem, totalized to `0` when `k = 0`. -/
noncomputable def admmCutMax {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) (k : ℕ) (w : Fin d → ℝ) : ℝ :=
  if h : (Finset.Icc 1 k).Nonempty then
    (Finset.Icc 1 k).sup' h (fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w)
  else 0

lemma admmCutMax_def {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) (k : ℕ) (w : Fin d → ℝ) :
    admmCutMax P z mu beta k w =
      if h : (Finset.Icc 1 k).Nonempty then
        (Finset.Icc 1 k).sup' h (fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w)
      else 0 := by rfl

@[simp, grind =] lemma admmCutMax_zero {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) (w : Fin d → ℝ) :
    admmCutMax P z mu beta 0 w = 0 := by
  simp [admmCutMax_def]

lemma admmCutMax_of_pos {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (w : Fin d → ℝ) : admmCutMax P z mu beta k w =
      (Finset.Icc 1 k).sup' (Finset.nonempty_Icc.mpr hk)
        (fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w) := by
  have hne : (Finset.Icc 1 k).Nonempty := Finset.nonempty_Icc.mpr hk
  simp [admmCutMax_def, hne]

/-- Each active augmented Lagrangian cut `j ∈ [1, k]` bounds `admmCutMax` from below. -/
theorem alCut_le_admmCutMax {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (w : Fin d → ℝ) :
    P.alCut (z (j - 1)) (mu j) (beta j) w ≤ admmCutMax P z mu beta k w := by
  rw [admmCutMax_of_pos P z mu beta (hj.trans hjk)]
  exact Finset.le_sup' (fun i ↦ P.alCut (z (i - 1)) (mu i) (beta i) w)
    (Finset.mem_Icc.mpr ⟨hj, hjk⟩)

/-- Upper-bound characterization of `admmCutMax` for `1 ≤ k`. -/
theorem admmCutMax_le_iff {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {w : Fin d → ℝ} {a : ℝ} : admmCutMax P z mu beta k w ≤ a ↔
      ∀ j, 1 ≤ j → j ≤ k → P.alCut (z (j - 1)) (mu j) (beta j) w ≤ a := by
  rw [admmCutMax_of_pos P z mu beta hk, Finset.sup'_le_iff]
  simp only [Finset.mem_Icc, and_imp]

/-- Lower-bound characterization of `admmCutMax` for `1 ≤ k`. -/
theorem le_admmCutMax_iff {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {w : Fin d → ℝ} {a : ℝ} : a ≤ admmCutMax P z mu beta k w ↔
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ a ≤ P.alCut (z (j - 1)) (mu j) (beta j) w := by
  rw [admmCutMax_of_pos P z mu beta hk, Finset.le_sup'_iff]
  simp only [Finset.mem_Icc, and_assoc]

/-- Monotonicity of `admmCutMax` in the iteration index `1 ≤ k₁ ≤ k₂`. -/
theorem admmCutMax_mono {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) (w : Fin d → ℝ) :
    admmCutMax P z mu beta k₁ w ≤ admmCutMax P z mu beta k₂ w :=
  (admmCutMax_le_iff P z mu beta hk₁).mpr fun _ hj1 hj2 ↦
    alCut_le_admmCutMax P z mu beta hj1 (hj2.trans hle) w

private lemma continuous_sup'_alCut {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ)
    {S : Finset ℕ} (hS : S.Nonempty) :
    Continuous fun w ↦ S.sup' hS (fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using P.continuous_alCut (z (a - 1)) (mu a) (beta a)
  | cons a s ha hs ih =>
    rw [show (fun w ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
        (fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w)) = fun w ↦
          max (P.alCut (z (a - 1)) (mu a) (beta a) w)
            (s.sup' hs (fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w)) from
      funext fun w ↦ Finset.sup'_cons (H := hs)
        (f := fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w)]
    exact (P.continuous_alCut (z (a - 1)) (mu a) (beta a)).max ih

/-- Continuity of `w ↦ admmCutMax P z mu beta k w` for every `k : ℕ`. -/
theorem continuous_admmCutMax {m n d : ℕ} (P : TwoBlockMILP m n d)
    (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) (k : ℕ) :
    Continuous (admmCutMax P z mu beta k) := by
  by_cases hk : 1 ≤ k
  · rw [show admmCutMax P z mu beta k = fun w ↦
        (Finset.Icc 1 k).sup' (Finset.nonempty_Icc.mpr hk)
          (fun j ↦ P.alCut (z (j - 1)) (mu j) (beta j) w) from
      funext fun w ↦ admmCutMax_of_pos P z mu beta hk w]
    exact continuous_sup'_alCut P z mu beta _
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [show admmCutMax P z mu beta 0 = fun _ ↦ 0 from funext fun w ↦ admmCutMax_zero P z mu beta w]
    exact continuous_const

/-- Upper bound `admmCutMax ≤ P.penaltyValueFun rhoBar` when every active `(mu j, beta j)` lies
in `dualConstraintSet m rhoBar`. -/
theorem admmCutMax_le_penaltyValueFun {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (z : ℕ → Fin d → ℝ)
    (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) {rhoBar : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hdual : ∀ j, 1 ≤ j → j ≤ k → (mu j, beta j) ∈ dualConstraintSet m rhoBar)
    (w : Fin d → ℝ) : admmCutMax P z mu beta k w ≤ P.penaltyValueFun rhoBar w :=
  (admmCutMax_le_iff P z mu beta hk).mpr fun j hj1 hj2 ↦
    P.alCut_le_penaltyValueFun hX hXc (z (j - 1)) w (hdual j hj1 hj2)

/-- Trajectory predicate for single-loop ADMM using augmented Lagrangian cuts: `z 0 ∈ P.Z`,
positive penalties `beta k > 0`, and optimality of `x k`, `z k`, and `t k` at every step
`k ≥ 1`. -/
structure IsADMMSeq {m n d : ℕ} (P : TwoBlockMILP m n d) (x : ℕ → Fin n → ℝ)
    (z : ℕ → Fin d → ℝ) (t : ℕ → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) : Prop where
  /-- Initial point `z 0` lies in `P.Z`. -/
  z0_mem : z 0 ∈ P.Z
  /-- Penalty parameters `beta k` are strictly positive for all `k ≥ 1`. -/
  beta_pos : ∀ k ≥ 1, 0 < beta k
  /-- At step `k ≥ 1`, `x k ∈ P.X` solves the `x`-subproblem with `z (k - 1)`, `mu k`, `beta k`. -/
  x_step : ∀ k ≥ 1, x k ∈ P.X ∧ ∀ x' ∈ P.X,
    P.cReal ⬝ᵥ x k + mu k ⬝ᵥ (P.aReal *ᵥ x k + P.bReal *ᵥ z (k - 1)) +
        beta k * l1Norm (P.aReal *ᵥ x k + P.bReal *ᵥ z (k - 1)) ≤
      P.cReal ⬝ᵥ x' + mu k ⬝ᵥ (P.aReal *ᵥ x' + P.bReal *ᵥ z (k - 1)) +
        beta k * l1Norm (P.aReal *ᵥ x' + P.bReal *ᵥ z (k - 1))
  /-- At step `k ≥ 1`, `z k ∈ P.Z` minimizes `gᵀ z' + admmCutMax ... k z'` over `P.Z`. -/
  z_step : ∀ k ≥ 1, z k ∈ P.Z ∧ ∀ z' ∈ P.Z,
    P.gReal ⬝ᵥ z k + admmCutMax P z mu beta k (z k) ≤
      P.gReal ⬝ᵥ z' + admmCutMax P z mu beta k z'
  /-- Epigraph variable `t k` equals `admmCutMax P z mu beta k (z k)` for `k ≥ 1`. -/
  t_eq : ∀ k ≥ 1, t k = admmCutMax P z mu beta k (z k)

/-- Equivalence characterization of `IsADMMSeq`. -/
@[simp, grind =] lemma isADMMSeq_iff {m n d : ℕ} {P : TwoBlockMILP m n d}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} : IsADMMSeq P x z t mu beta ↔
      z 0 ∈ P.Z ∧
      (∀ k ≥ 1, 0 < beta k) ∧
      (∀ k ≥ 1, x k ∈ P.X ∧ ∀ x' ∈ P.X,
        P.cReal ⬝ᵥ x k + mu k ⬝ᵥ (P.aReal *ᵥ x k + P.bReal *ᵥ z (k - 1)) +
            beta k * l1Norm (P.aReal *ᵥ x k + P.bReal *ᵥ z (k - 1)) ≤
          P.cReal ⬝ᵥ x' + mu k ⬝ᵥ (P.aReal *ᵥ x' + P.bReal *ᵥ z (k - 1)) +
            beta k * l1Norm (P.aReal *ᵥ x' + P.bReal *ᵥ z (k - 1))) ∧
      (∀ k ≥ 1, z k ∈ P.Z ∧ ∀ z' ∈ P.Z,
        P.gReal ⬝ᵥ z k + admmCutMax P z mu beta k (z k) ≤
          P.gReal ⬝ᵥ z' + admmCutMax P z mu beta k z') ∧
      (∀ k ≥ 1, t k = admmCutMax P z mu beta k (z k)) :=
  ⟨fun h ↦ ⟨h.z0_mem, h.beta_pos, h.x_step, h.z_step, h.t_eq⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsADMMSeq

variable {m n d : ℕ} {P : TwoBlockMILP m n d} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
  {t : ℕ → ℝ} {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ}

/-- Every iterate `z k` (`k : ℕ`) belongs to `P.Z`. -/
theorem mem_Z (h : IsADMMSeq P x z t mu beta) (k : ℕ) : z k ∈ P.Z := by
  rcases k with _ | k
  · exact h.z0_mem
  · exact (h.z_step (k + 1) (by omega)).1

/-- Every iterate `x k` (`k ≥ 1`) belongs to `P.X`. -/
theorem mem_X (h : IsADMMSeq P x z t mu beta) {k : ℕ} (hk : 1 ≤ k) : x k ∈ P.X :=
  (h.x_step k hk).1

/-- At step `k ≥ 1`, `x k` attains `P.alRelaxFun (z (k - 1)) (mu k) (beta k)`. -/
theorem alRelaxFun_eq_x_step (h : IsADMMSeq P x z t mu beta) (hX : P.X.Nonempty)
    (hXc : IsCompact P.X) {k : ℕ} (hk : 1 ≤ k) :
    P.cReal ⬝ᵥ x k + mu k ⬝ᵥ (P.aReal *ᵥ x k + P.bReal *ᵥ z (k - 1)) +
        beta k * l1Norm (P.aReal *ᵥ x k + P.bReal *ᵥ z (k - 1)) =
      P.alRelaxFun (z (k - 1)) (mu k) (beta k) :=
  le_antisymm
    (P.le_alRelaxFun_of_forall hX fun x' hx' ↦ (h.x_step k hk).2 x' hx')
    (P.alRelaxFun_le_of_mem hXc (h.mem_X hk) (z (k - 1)) (mu k) (beta k))

/-- Equivalence between the epigraph formulation of the `z`-subproblem and `z_step`/`t_eq`. -/
theorem z_step_epigraph_iff (h : IsADMMSeq P x z t mu beta) {k : ℕ} (hk : 1 ≤ k) :
    (∀ z' ∈ P.Z, ∀ t' : ℝ,
      (∀ j, 1 ≤ j → j ≤ k → P.alCut (z (j - 1)) (mu j) (beta j) z' ≤ t') →
      P.gReal ⬝ᵥ z k + t k ≤ P.gReal ⬝ᵥ z' + t') ↔
      (∀ z' ∈ P.Z, P.gReal ⬝ᵥ z k + admmCutMax P z mu beta k (z k) ≤
        P.gReal ⬝ᵥ z' + admmCutMax P z mu beta k z') := by
  rw [h.t_eq k hk]
  constructor
  · intro hepi z' hz'
    exact hepi z' hz' (admmCutMax P z mu beta k z') fun j hj1 hj2 ↦
      alCut_le_admmCutMax P z mu beta hj1 hj2 z'
  · intro hzstep z' hz' t' ht'
    have hle : admmCutMax P z mu beta k z' ≤ t' := (admmCutMax_le_iff P z mu beta hk).mpr ht'
    linarith [hzstep z' hz']

end IsADMMSeq

section TrajectoryConstruction

private noncomputable def admmPickX {m n d : ℕ} (P : TwoBlockMILP m n d) (hXc : IsCompact P.X)
    (hXne : P.X.Nonempty) (zPrev : Fin d → ℝ) (muk : Fin m → ℝ) (betak : ℝ) : Fin n → ℝ :=
  Classical.choose
    (hXc.exists_isMinOn hXne (continuous_alRelax_inner_local P zPrev muk betak).continuousOn)

private lemma admmPickX_spec {m n d : ℕ} (P : TwoBlockMILP m n d) (hXc : IsCompact P.X)
    (hXne : P.X.Nonempty) (zPrev : Fin d → ℝ) (muk : Fin m → ℝ) (betak : ℝ) :
    let xk := admmPickX P hXc hXne zPrev muk betak
    xk ∈ P.X ∧ ∀ x' ∈ P.X, P.cReal ⬝ᵥ xk + muk ⬝ᵥ (P.aReal *ᵥ xk + P.bReal *ᵥ zPrev) +
        betak * l1Norm (P.aReal *ᵥ xk + P.bReal *ᵥ zPrev) ≤
      P.cReal ⬝ᵥ x' + muk ⬝ᵥ (P.aReal *ᵥ x' + P.bReal *ᵥ zPrev) +
        betak * l1Norm (P.aReal *ᵥ x' + P.bReal *ᵥ zPrev) :=
  Classical.choose_spec
    (hXc.exists_isMinOn hXne (continuous_alRelax_inner_local P zPrev muk betak).continuousOn)

private noncomputable def admmPickZ {m n d : ℕ} (P : TwoBlockMILP m n d) (hZc : IsCompact P.Z)
    (hZne : P.Z.Nonempty) (zPrev : ℕ → Fin d → ℝ) (muPrev : ℕ → Fin m → ℝ)
    (betaPrev : ℕ → ℝ) (k : ℕ) : Fin d → ℝ :=
  Classical.choose (hZc.exists_isMinOn hZne
    ((continuous_dotProduct_const_local P.gReal).add
      (continuous_admmCutMax P zPrev muPrev betaPrev k)).continuousOn)

private lemma admmPickZ_spec {m n d : ℕ} (P : TwoBlockMILP m n d) (hZc : IsCompact P.Z)
    (hZne : P.Z.Nonempty) (zPrev : ℕ → Fin d → ℝ) (muPrev : ℕ → Fin m → ℝ)
    (betaPrev : ℕ → ℝ) (k : ℕ) :
    let zk := admmPickZ P hZc hZne zPrev muPrev betaPrev k
    zk ∈ P.Z ∧ ∀ z' ∈ P.Z, P.gReal ⬝ᵥ zk + admmCutMax P zPrev muPrev betaPrev k zk ≤
      P.gReal ⬝ᵥ z' + admmCutMax P zPrev muPrev betaPrev k z' :=
  Classical.choose_spec (hZc.exists_isMinOn hZne
    ((continuous_dotProduct_const_local P.gReal).add
      (continuous_admmCutMax P zPrev muPrev betaPrev k)).continuousOn)

private noncomputable def admmRec {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) (hXne : P.X.Nonempty) (hZc : IsCompact P.Z) (hZne : P.Z.Nonempty)
    (z₀ : Fin d → ℝ) (mu₁ : Fin m → ℝ) (beta₁ : ℝ)
    (updMu : ℕ → (Fin n → ℝ) → (Fin d → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (updBeta : ℕ → ℝ → ℝ) : ℕ → (Fin n → ℝ) × (Fin d → ℝ) × (Fin m → ℝ) × ℝ
  | 0 => (hXne.some, z₀, mu₁, beta₁)
  | k + 1 =>
    let prev := admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta k
    let zPrev : ℕ → Fin d → ℝ := fun i ↦
      if _ : i ≤ k then (admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta i).2.1 else z₀
    let muPrev : ℕ → Fin m → ℝ := fun i ↦
      if _ : i ≤ k + 1 then
        (admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta (i - 1)).2.2.1
      else mu₁
    let betaPrev : ℕ → ℝ := fun i ↦
      if _ : i ≤ k + 1 then
        (admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta (i - 1)).2.2.2
      else beta₁
    let xNew := admmPickX P hXc hXne prev.2.1 prev.2.2.1 prev.2.2.2
    let zNew := admmPickZ P hZc hZne zPrev muPrev betaPrev (k + 1)
    (xNew, zNew, updMu (k + 1) xNew zNew prev.2.2.1 prev.2.2.2, updBeta (k + 1) prev.2.2.2)
termination_by k => k
decreasing_by all_goals omega

private lemma admmRec_zero {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) (hXne : P.X.Nonempty) (hZc : IsCompact P.Z) (hZne : P.Z.Nonempty)
    (z₀ : Fin d → ℝ) (mu₁ : Fin m → ℝ) (beta₁ : ℝ)
    (updMu : ℕ → (Fin n → ℝ) → (Fin d → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (updBeta : ℕ → ℝ → ℝ) :
    admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta 0 = (hXne.some, z₀, mu₁, beta₁) := by
  rw [admmRec]

private lemma admmRec_succ {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) (hXne : P.X.Nonempty) (hZc : IsCompact P.Z) (hZne : P.Z.Nonempty)
    (z₀ : Fin d → ℝ) (mu₁ : Fin m → ℝ) (beta₁ : ℝ)
    (updMu : ℕ → (Fin n → ℝ) → (Fin d → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (updBeta : ℕ → ℝ → ℝ) (k : ℕ) :
    admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta (k + 1) =
      let prev := admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta k
      let zPrev : ℕ → Fin d → ℝ := fun i ↦
        if _ : i ≤ k then (admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta i).2.1 else z₀
      let muPrev : ℕ → Fin m → ℝ := fun i ↦
        if _ : i ≤ k + 1 then
          (admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta (i - 1)).2.2.1
        else mu₁
      let betaPrev : ℕ → ℝ := fun i ↦
        if _ : i ≤ k + 1 then
          (admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta (i - 1)).2.2.2
        else beta₁
      let xNew := admmPickX P hXc hXne prev.2.1 prev.2.2.1 prev.2.2.2
      let zNew := admmPickZ P hZc hZne zPrev muPrev betaPrev (k + 1)
      (xNew, zNew, updMu (k + 1) xNew zNew prev.2.2.1 prev.2.2.2, updBeta (k + 1) prev.2.2.2) := by
  rw [admmRec]

private lemma admmCutMax_congr {m n d : ℕ} (P : TwoBlockMILP m n d)
    {z₁ z₂ : ℕ → Fin d → ℝ} {mu₁ mu₂ : ℕ → Fin m → ℝ} {beta₁ beta₂ : ℕ → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hz : ∀ j, 1 ≤ j → j ≤ k → z₁ (j - 1) = z₂ (j - 1))
    (hmu : ∀ j, 1 ≤ j → j ≤ k → mu₁ j = mu₂ j)
    (hbeta : ∀ j, 1 ≤ j → j ≤ k → beta₁ j = beta₂ j) (w : Fin d → ℝ) :
    admmCutMax P z₁ mu₁ beta₁ k w = admmCutMax P z₂ mu₂ beta₂ k w := by
  refine le_antisymm ?_ ?_
  · rw [admmCutMax_le_iff P z₁ mu₁ beta₁ hk]
    intro j hj1 hj2; rw [hz j hj1 hj2, hmu j hj1 hj2, hbeta j hj1 hj2]
    exact alCut_le_admmCutMax P z₂ mu₂ beta₂ hj1 hj2 w
  · rw [admmCutMax_le_iff P z₂ mu₂ beta₂ hk]
    intro j hj1 hj2; rw [← hz j hj1 hj2, ← hmu j hj1 hj2, ← hbeta j hj1 hj2]
    exact alCut_le_admmCutMax P z₁ mu₁ beta₁ hj1 hj2 w

private lemma admmRec_build {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) (hXne : P.X.Nonempty) (hZc : IsCompact P.Z) (hZne : P.Z.Nonempty)
    {z₀ : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) (mu₁ : Fin m → ℝ) (beta₁ : ℝ)
    (updMu : ℕ → (Fin n → ℝ) → (Fin d → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (updBeta : ℕ → ℝ → ℝ)
    (hbeta_pos : ∀ k ≥ 1,
      0 < (admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta (k - 1)).2.2.2) :
    let seq := admmRec P hXc hXne hZc hZne z₀ mu₁ beta₁ updMu updBeta
    let x : ℕ → Fin n → ℝ := fun k ↦ (seq k).1
    let z : ℕ → Fin d → ℝ := fun k ↦ (seq k).2.1
    let mu : ℕ → Fin m → ℝ := fun k ↦ (seq (k - 1)).2.2.1
    let beta : ℕ → ℝ := fun k ↦ (seq (k - 1)).2.2.2
    let t : ℕ → ℝ := fun k ↦ admmCutMax P z mu beta k (z k)
    z 0 = z₀ ∧ mu 1 = mu₁ ∧ beta 1 = beta₁ ∧ IsADMMSeq P x z t mu beta ∧
      (∀ k ≥ 1, mu (k + 1) = updMu k (x k) (z k) (mu k) (beta k)) ∧
      (∀ k ≥ 1, beta (k + 1) = updBeta k (beta k)) := by
  intro seq x z mu beta t
  have hz0 : z 0 = z₀ := by dsimp only [z, seq]; rw [admmRec_zero]
  have hmu1 : mu 1 = mu₁ := by dsimp only [mu, seq]; rw [Nat.sub_self, admmRec_zero]
  have hbeta1 : beta 1 = beta₁ := by dsimp only [beta, seq]; rw [Nat.sub_self, admmRec_zero]
  refine ⟨hz0, hmu1, hbeta1, ⟨hz0.symm ▸ hz₀, hbeta_pos, ?_, ?_, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp only [x, z, mu, beta, seq]
    rw [Nat.add_sub_cancel, admmRec_succ]
    exact admmPickX_spec P hXc hXne (seq m).2.1 (seq m).2.2.1 (seq m).2.2.2
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hspec := admmPickZ_spec P hZc hZne
      (fun i ↦ if _ : i ≤ m then (seq i).2.1 else z₀)
      (fun i ↦ if _ : i ≤ m + 1 then (seq (i - 1)).2.2.1 else mu₁)
      (fun i ↦ if _ : i ≤ m + 1 then (seq (i - 1)).2.2.2 else beta₁) (m + 1)
    have hcut : ∀ w, admmCutMax P (fun i ↦ if _ : i ≤ m then (seq i).2.1 else z₀)
        (fun i ↦ if _ : i ≤ m + 1 then (seq (i - 1)).2.2.1 else mu₁)
        (fun i ↦ if _ : i ≤ m + 1 then (seq (i - 1)).2.2.2 else beta₁) (m + 1) w =
        admmCutMax P z mu beta (m + 1) w := fun w ↦
      admmCutMax_congr P (by omega)
        (fun j _ hj2 ↦ by dsimp only [z]; split_ifs <;> first | rfl | omega)
        (fun j _ hj2 ↦ by dsimp only [mu]; split_ifs; rfl)
        (fun j _ hj2 ↦ by dsimp only [beta]; split_ifs; rfl) w
    dsimp only [seq] at hspec hcut
    simp_rw [hcut] at hspec
    dsimp only [z, seq]
    rw [admmRec_succ]
    exact hspec
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp only [x, z, mu, beta, seq]
    simp only [Nat.add_sub_cancel]
    rw [admmRec_succ]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp only [beta, seq]
    simp only [Nat.add_sub_cancel]
    rw [admmRec_succ]

end TrajectoryConstruction

/-- Existence of an ADMM trajectory `IsADMMSeq` for any initial point `z₀ ∈ P.Z` and arbitrary
positive dual/penalty schedules `(mu, beta)` when `P.X` and `P.Z` are nonempty and compact. -/
theorem exists_isADMMSeq {m n d : ℕ} (P : TwoBlockMILP m n d) (hXne : P.X.Nonempty)
    (hXc : IsCompact P.X) (hZc : IsCompact P.Z) {z₀ : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z)
    (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) (hbeta : ∀ k ≥ 1, 0 < beta k) :
    ∃ x z t, z 0 = z₀ ∧ IsADMMSeq P x z t mu beta := by
  have hZne : P.Z.Nonempty := ⟨z₀, hz₀⟩
  let updMu : ℕ → (Fin n → ℝ) → (Fin d → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ :=
    fun k _ _ _ _ ↦ mu (k + 1)
  let updBeta : ℕ → ℝ → ℝ := fun k _ ↦ beta (k + 1)
  let seq := admmRec P hXc hXne hZc hZne z₀ (mu 1) (beta 1) updMu updBeta
  have hbeta_eq : ∀ k ≥ 1, (seq (k - 1)).2.2.2 = beta k := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases j with
    | zero => dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_zero]
    | succ j => dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_succ]
  have hmu_eq : ∀ k ≥ 1, (seq (k - 1)).2.2.1 = mu k := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases j with
    | zero => dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_zero]
    | succ j => dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_succ]
  have hbuild := admmRec_build P hXc hXne hZc hZne hz₀ (mu 1) (beta 1) updMu updBeta
    (fun k hk ↦ hbeta_eq k hk ▸ hbeta k hk)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1,
    fun k ↦ admmCutMax P (fun i ↦ (seq i).2.1) mu beta k (seq k).2.1, hbuild.1, ?_⟩
  have hb := hbuild.2.2.2.1
  have hcut : ∀ k w, 1 ≤ k →
      admmCutMax P (fun i ↦ (seq i).2.1) (fun i ↦ (seq (i - 1)).2.2.1)
        (fun i ↦ (seq (i - 1)).2.2.2) k w = admmCutMax P (fun i ↦ (seq i).2.1) mu beta k w :=
    fun k w hk ↦ admmCutMax_congr P hk (fun _ _ _ ↦ rfl)
      (fun j hj1 _ ↦ hmu_eq j hj1) (fun j hj1 _ ↦ hbeta_eq j hj1) w
  dsimp only [seq] at hmu_eq hbeta_eq hcut
  refine ⟨hb.z0_mem, hbeta, fun k hk ↦ ?_, fun k hk ↦ ?_, fun _ _ ↦ rfl⟩
  · simpa [seq, hmu_eq k hk, hbeta_eq k hk] using hb.x_step k hk
  · simpa [seq, hcut _ _ hk] using hb.z_step k hk

end AlgorithmDefs

/-! ### 2. Assumption 4.2 on Dual Variables and Projected Update Examples -/

section DualAssumptions

/-- Dual/penalty regularity condition for ADMM: `0 < rhoUnder` supports exact penalization at
multiplier `0`, `rhoUnder ≤ beta k - ‖mu k‖` for all sufficiently large `k`, and
`beta k + ‖mu k‖ ≤ rhoBar` for all `k ≥ 1`. -/
structure IsADMMDualAssumption {m n d : ℕ} (P : TwoBlockMILP m n d)
    (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ) (rhoUnder rhoBar : ℝ) : Prop where
  /-- Lower penalty threshold `rhoUnder` is positive. -/
  rhoUnder_pos : 0 < rhoUnder
  /-- `(0, rhoUnder)` supports exact penalization for `P`. -/
  exact_pen : P.PairSupportsExactPenalization 0 rhoUnder
  /-- Upper dual-norm penalty bound `rhoBar` is positive. -/
  rhoBar_pos : 0 < rhoBar
  /-- Eventually `beta k - ‖mu k‖ ≥ rhoUnder` for all `k ≥ K₀`. -/
  eventually_lower : ∃ K₀ ≥ 1, ∀ k ≥ K₀, rhoUnder ≤ beta k - ‖mu k‖
  /-- Uniform bound `beta k + ‖mu k‖ ≤ rhoBar` for all `k ≥ 1`. -/
  upper_bound : ∀ k ≥ 1, beta k + ‖mu k‖ ≤ rhoBar

/-- Equivalence characterization of `IsADMMDualAssumption`. -/
@[simp, grind =] lemma isADMMDualAssumption_iff {m n d : ℕ} {P : TwoBlockMILP m n d}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ} :
    IsADMMDualAssumption P mu beta rhoUnder rhoBar ↔
      0 < rhoUnder ∧ P.PairSupportsExactPenalization 0 rhoUnder ∧ 0 < rhoBar ∧
      (∃ K₀ ≥ 1, ∀ k ≥ K₀, rhoUnder ≤ beta k - ‖mu k‖) ∧
      (∀ k ≥ 1, beta k + ‖mu k‖ ≤ rhoBar) :=
  ⟨fun h ↦ ⟨h.rhoUnder_pos, h.exact_pen, h.rhoBar_pos, h.eventually_lower, h.upper_bound⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsADMMDualAssumption

variable {m n d : ℕ} {P : TwoBlockMILP m n d} {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ}
  {rhoUnder rhoBar : ℝ}

/-- Under `IsADMMDualAssumption`, `rhoUnder ≤ rhoBar`. -/
theorem rhoUnder_le_rhoBar (h : IsADMMDualAssumption P mu beta rhoUnder rhoBar) :
    rhoUnder ≤ rhoBar := by
  obtain ⟨K₀, hK₀1, hK₀⟩ := h.eventually_lower
  have h1 := hK₀ K₀ le_rfl; have h2 := h.upper_bound K₀ hK₀1; have hn : 0 ≤ ‖mu K₀‖ := norm_nonneg _
  linarith

/-- Under `P.IsAssumption21` and `IsADMMDualAssumption`, `(0, rhoBar)` also supports exact
penalization. -/
theorem pairSupportsExactPenalization_rhoBar (h : IsADMMDualAssumption P mu beta rhoUnder rhoBar)
    (hA : P.IsAssumption21) : P.PairSupportsExactPenalization 0 rhoBar :=
  P.pairSupportsExactPenalization_of_le hA h.exact_pen h.rhoUnder_le_rhoBar

/-- Every active dual/penalty pair `(mu k, beta k)` (`k ≥ 1`) with `0 ≤ beta k` lies in
`dualConstraintSet m rhoBar`. -/
theorem dualConstraintSet_mem (h : IsADMMDualAssumption P mu beta rhoUnder rhoBar) {k : ℕ}
    (hk : 1 ≤ k) (hbeta : 0 ≤ beta k) : (mu k, beta k) ∈ dualConstraintSet m rhoBar :=
  ⟨hbeta, h.upper_bound k hk⟩

end IsADMMDualAssumption

/-- Componentwise projection (clamping) onto the hypercube `[muLo, muHi] ⊆ ℝᵐ`. -/
def boxClamp {m : ℕ} (muLo muHi v : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ max (muLo i) (min (muHi i) (v i))

lemma boxClamp_def {m : ℕ} (muLo muHi v : Fin m → ℝ) :
    boxClamp muLo muHi v = fun i ↦ max (muLo i) (min (muHi i) (v i)) := by rfl

@[simp, grind =] lemma boxClamp_apply {m : ℕ} (muLo muHi v : Fin m → ℝ) (i : Fin m) :
    boxClamp muLo muHi v i = max (muLo i) (min (muHi i) (v i)) := by rfl

/-- When `muLo ≤ muHi` componentwise, `boxClamp muLo muHi v` lies in `[muLo, muHi]`. -/
theorem mem_box_boxClamp {m : ℕ} (muLo muHi v : Fin m → ℝ) (hbox : ∀ i, muLo i ≤ muHi i)
    (i : Fin m) : muLo i ≤ boxClamp muLo muHi v i ∧ boxClamp muLo muHi v i ≤ muHi i := by
  rw [boxClamp_apply]; exact ⟨le_max_left _ _, max_le (hbox i) (min_le_left _ _)⟩

/-- For `muLo ≤ muHi`, `‖boxClamp muLo muHi v‖ ≤ max ‖muLo‖ ‖muHi‖`. -/
theorem norm_boxClamp_le {m : ℕ} (muLo muHi v : Fin m → ℝ) (hbox : ∀ i, muLo i ≤ muHi i) :
    ‖boxClamp muLo muHi v‖ ≤ max ‖muLo‖ ‖muHi‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i ↦ ?_
  obtain ⟨hlo, hhi⟩ := mem_box_boxClamp muLo muHi v hbox i
  have h1 : |muLo i| ≤ ‖muLo‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm muLo i
  have h2 : |muHi i| ≤ ‖muHi‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm muHi i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(abs_le.mp h1).1, le_max_left ‖muLo‖ ‖muHi‖],
    by linarith [(abs_le.mp h2).2, le_max_right ‖muLo‖ ‖muHi‖]⟩

/-- Verification of `IsADMMDualAssumption` for box-projected dual updates with geometric penalty
growth `beta (k + 1) = min betaBar (gamma * beta k)` (`1 < gamma`). -/
theorem projectedUpdate_geom_isADMMDualAssumption {m n d : ℕ} (P : TwoBlockMILP m n d)
    (x : ℕ → Fin n → ℝ) (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ)
    (muLo muHi : Fin m → ℝ) {rhoUnder betaBar gamma : ℝ} (hrhoUnder : 0 < rhoUnder)
    (hExact : P.PairSupportsExactPenalization 0 rhoUnder) (hbox : ∀ i, muLo i ≤ muHi i)
    (hbetaBar : rhoUnder + max ‖muLo‖ ‖muHi‖ ≤ betaBar)
    (hbeta1_pos : 0 < beta 1) (hbeta1_le : beta 1 ≤ betaBar) (hgamma : 1 < gamma)
    (hmu_upd : ∀ k ≥ 1, mu (k + 1) = boxClamp muLo muHi (mu k + beta k • P.residual (x k) (z k)))
    (hbeta_upd : ∀ k ≥ 1, beta (k + 1) = min betaBar (gamma * beta k)) :
    IsADMMDualAssumption P mu beta rhoUnder (betaBar + max ‖mu 1‖ (max ‖muLo‖ ‖muHi‖)) := by
  have hmax_nn : 0 ≤ max ‖muLo‖ ‖muHi‖ := le_max_of_le_left (norm_nonneg _)
  have hbetaBar_pos : 0 < betaBar := by linarith
  have hformula : ∀ k : ℕ, 1 ≤ k → beta k = min betaBar (gamma ^ (k - 1) * beta 1) := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction j with
    | zero => simpa using (min_eq_right hbeta1_le).symm
    | succ j ih =>
      rw [hbeta_upd (j + 1) (by omega), ih (by omega),
        mul_min_of_nonneg betaBar _ (by linarith), ← min_assoc,
        min_eq_left (le_mul_of_one_le_left hbetaBar_pos.le hgamma.le)]
      congr 1; simp only [Nat.add_sub_cancel, pow_succ']; ring
  have hpow : Filter.Tendsto (fun n : ℕ ↦ gamma ^ n * beta 1) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hgamma).atTop_mul_const hbeta1_pos
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hpow betaBar).exists_forall_of_atTop
  refine ⟨hrhoUnder, hExact, by positivity, ⟨max 2 (N + 1), by omega, fun k hk ↦ ?_⟩,
    fun k hk ↦ ?_⟩
  · have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
    have hkN : N ≤ k - 1 := by have : N + 1 ≤ k := le_trans (le_max_right _ _) hk; omega
    have hbk : beta k = betaBar := (hformula k (by omega)).trans (min_eq_left (hN (k - 1) hkN))
    have hmk : ‖mu k‖ ≤ max ‖muLo‖ ‖muHi‖ := by
      obtain ⟨j, hj, rfl⟩ : ∃ j ≥ 1, k = j + 1 := ⟨k - 1, by omega, by omega⟩
      rw [hmu_upd j hj]; exact norm_boxClamp_le muLo muHi _ hbox
    linarith
  · have hbk : beta k ≤ betaBar := (hformula k hk).symm ▸ min_le_left _ _
    have hmk : ‖mu k‖ ≤ max ‖mu 1‖ (max ‖muLo‖ ‖muHi‖) := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · exact le_max_left _ _
      · obtain ⟨j, hj, rfl⟩ : ∃ j ≥ 1, k = j + 1 := ⟨k - 1, by omega, by omega⟩
        rw [hmu_upd j hj]; exact (norm_boxClamp_le muLo muHi _ hbox).trans (le_max_right _ _)
    linarith

/-- Verification of `IsADMMDualAssumption` for box-projected dual updates with constant penalty
`beta (k + 1) = betaBar`. -/
theorem projectedUpdate_const_isADMMDualAssumption {m n d : ℕ} (P : TwoBlockMILP m n d)
    (x : ℕ → Fin n → ℝ) (z : ℕ → Fin d → ℝ) (mu : ℕ → Fin m → ℝ) (beta : ℕ → ℝ)
    (muLo muHi : Fin m → ℝ) {rhoUnder betaBar : ℝ} (hrhoUnder : 0 < rhoUnder)
    (hExact : P.PairSupportsExactPenalization 0 rhoUnder) (hbox : ∀ i, muLo i ≤ muHi i)
    (hbetaBar : rhoUnder + max ‖muLo‖ ‖muHi‖ ≤ betaBar) (hbeta1_le : beta 1 ≤ betaBar)
    (hmu_upd : ∀ k ≥ 1, mu (k + 1) = boxClamp muLo muHi (mu k + beta k • P.residual (x k) (z k)))
    (hbeta_upd : ∀ k ≥ 1, beta (k + 1) = betaBar) :
    IsADMMDualAssumption P mu beta rhoUnder (betaBar + max ‖mu 1‖ (max ‖muLo‖ ‖muHi‖)) := by
  have hmax_nn : 0 ≤ max ‖muLo‖ ‖muHi‖ := le_max_of_le_left (norm_nonneg _)
  have hbetaBar_pos : 0 < betaBar := by linarith
  refine ⟨hrhoUnder, hExact, by positivity, ⟨2, by omega, fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ : ∃ j ≥ 1, k = j + 1 := ⟨k - 1, by omega, by omega⟩
    have hbk := hbeta_upd j hj
    have hmk : ‖mu (j + 1)‖ ≤ max ‖muLo‖ ‖muHi‖ := by
      rw [hmu_upd j hj]; exact norm_boxClamp_le muLo muHi _ hbox
    linarith
  · have hbk : beta k ≤ betaBar := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · exact hbeta1_le
      · obtain ⟨j, hj, rfl⟩ : ∃ j ≥ 1, k = j + 1 := ⟨k - 1, by omega, by omega⟩
        rw [hbeta_upd j hj]
    have hmk : ‖mu k‖ ≤ max ‖mu 1‖ (max ‖muLo‖ ‖muHi‖) := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · exact le_max_left _ _
      · obtain ⟨j, hj, rfl⟩ : ∃ j ≥ 1, k = j + 1 := ⟨k - 1, by omega, by omega⟩
        rw [hmu_upd j hj]; exact (norm_boxClamp_le muLo muHi _ hbox).trans (le_max_right _ _)
    linarith

/-- Joint existence of an `IsADMMSeq` trajectory satisfying box-projected dual updates and
`IsADMMDualAssumption` for both the geometric (`1 < gamma`) and constant (`beta (k + 1) = betaBar`)
penalty schedules. -/
theorem exists_projectedUpdate_isADMMDualAssumption {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {z₀ : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) (muLo muHi mu₁ : Fin m → ℝ)
    (hbox : ∀ i, muLo i ≤ muHi i) {rhoUnder betaBar beta₁ gamma : ℝ} (hrhoUnder : 0 < rhoUnder)
    (hExact : P.PairSupportsExactPenalization 0 rhoUnder)
    (hbetaBar : rhoUnder + max ‖muLo‖ ‖muHi‖ ≤ betaBar)
    (hbeta1_pos : 0 < beta₁) (hbeta1_le : beta₁ ≤ betaBar) (hgamma : 1 < gamma) :
    let rhoBar := betaBar + max ‖mu₁‖ (max ‖muLo‖ ‖muHi‖)
    (∃ x z t mu beta, z 0 = z₀ ∧ mu 1 = mu₁ ∧ beta 1 = beta₁ ∧ IsADMMSeq P x z t mu beta ∧
      (∀ k ≥ 1, mu (k + 1) = boxClamp muLo muHi (mu k + beta k • P.residual (x k) (z k))) ∧
      (∀ k ≥ 1, beta (k + 1) = min betaBar (gamma * beta k)) ∧
      IsADMMDualAssumption P mu beta rhoUnder rhoBar) ∧
    (∃ x z t mu beta, z 0 = z₀ ∧ mu 1 = mu₁ ∧ beta 1 = beta₁ ∧ IsADMMSeq P x z t mu beta ∧
      (∀ k ≥ 1, mu (k + 1) = boxClamp muLo muHi (mu k + beta k • P.residual (x k) (z k))) ∧
      (∀ k ≥ 1, beta (k + 1) = betaBar) ∧
      IsADMMDualAssumption P mu beta rhoUnder rhoBar) := by
  have hXne := P.nonempty_X hA
  have hZne : P.Z.Nonempty := ⟨z₀, hz₀⟩
  have hmax_nn : 0 ≤ max ‖muLo‖ ‖muHi‖ := le_max_of_le_left (norm_nonneg _)
  have hbetaBar_pos : 0 < betaBar := by linarith
  let updMu : ℕ → (Fin n → ℝ) → (Fin d → ℝ) → (Fin m → ℝ) → ℝ → Fin m → ℝ :=
    fun _ xk zk muk betak ↦ boxClamp muLo muHi (muk + betak • P.residual xk zk)
  constructor
  · let updBeta : ℕ → ℝ → ℝ := fun _ betak ↦ min betaBar (gamma * betak)
    let seq := admmRec P hA.compact_X hXne hA.compact_Z hZne z₀ mu₁ beta₁ updMu updBeta
    have hpos : ∀ k ≥ 1, 0 < (seq (k - 1)).2.2.2 := by
      intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      induction j with
      | zero => dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_zero]; exact hbeta1_pos
      | succ j ih =>
        dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_succ]
        exact lt_min hbetaBar_pos (mul_pos (zero_lt_one.trans hgamma) (ih (by omega)))
    obtain ⟨hz0, hmu1, hbeta1, hseq, hmuupd, hbetaupd⟩ :=
      admmRec_build P hA.compact_X hXne hA.compact_Z hZne hz₀ mu₁ beta₁ updMu updBeta hpos
    have hbl : (fun k ↦ (seq (k - 1)).2.2.2) 1 ≤ betaBar := by
      dsimp only [seq]; rw [Nat.sub_self, admmRec_zero]; exact hbeta1_le
    refine ⟨_, _, _, _, _, hz0, hmu1, hbeta1, hseq, hmuupd, hbetaupd, ?_⟩
    have hda := projectedUpdate_geom_isADMMDualAssumption P
      (fun k ↦ (seq k).1) (fun k ↦ (seq k).2.1)
      (fun k ↦ (seq (k - 1)).2.2.1) (fun k ↦ (seq (k - 1)).2.2.2)
      muLo muHi hrhoUnder hExact hbox hbetaBar (hpos 1 le_rfl) hbl hgamma hmuupd hbetaupd
    have hmu1' : (seq (1 - 1)).2.2.1 = mu₁ := by
      dsimp only [seq]; rw [Nat.sub_self, admmRec_zero]
    rwa [hmu1'] at hda
  · let updBeta : ℕ → ℝ → ℝ := fun _ _ ↦ betaBar
    let seq := admmRec P hA.compact_X hXne hA.compact_Z hZne z₀ mu₁ beta₁ updMu updBeta
    have hpos : ∀ k ≥ 1, 0 < (seq (k - 1)).2.2.2 := by
      intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      cases j with
      | zero => dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_zero]; exact hbeta1_pos
      | succ j => dsimp only [seq]; rw [Nat.add_sub_cancel, admmRec_succ]; exact hbetaBar_pos
    obtain ⟨hz0, hmu1, hbeta1, hseq, hmuupd, hbetaupd⟩ :=
      admmRec_build P hA.compact_X hXne hA.compact_Z hZne hz₀ mu₁ beta₁ updMu updBeta hpos
    have hbl : (fun k ↦ (seq (k - 1)).2.2.2) 1 ≤ betaBar := by
      dsimp only [seq]; rw [Nat.sub_self, admmRec_zero]; exact hbeta1_le
    refine ⟨_, _, _, _, _, hz0, hmu1, hbeta1, hseq, hmuupd, hbetaupd, ?_⟩
    have hda := projectedUpdate_const_isADMMDualAssumption P
      (fun k ↦ (seq k).1) (fun k ↦ (seq k).2.1)
      (fun k ↦ (seq (k - 1)).2.2.1) (fun k ↦ (seq (k - 1)).2.2.2)
      muLo muHi hrhoUnder hExact hbox hbetaBar hbl hmuupd hbetaupd
    have hmu1' : (seq (1 - 1)).2.2.1 = mu₁ := by
      dsimp only [seq]; rw [Nat.sub_self, admmRec_zero]
    rwa [hmu1'] at hda

end DualAssumptions

/-! ### 3. Convergence of Algorithm 4.1 (Theorem 4.4) -/

section Convergence

private lemma admm_lower_bound_monotone {m n d : ℕ} {P : TwoBlockMILP m n d}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} (hSeq : IsADMMSeq P x z t mu beta) :
    MonotoneOn (fun k ↦ P.gReal ⬝ᵥ z k + t k) (Set.Ici 1) := by
  have hstep : ∀ k ≥ 1, P.gReal ⬝ᵥ z k + t k ≤ P.gReal ⬝ᵥ z (k + 1) + t (k + 1) := by
    intro k hk
    rw [hSeq.t_eq k hk, hSeq.t_eq (k + 1) (by omega)]
    have hz := (hSeq.z_step k hk).2 (z (k + 1)) (hSeq.mem_Z (k + 1))
    have hmono := admmCutMax_mono P z mu beta hk (Nat.le_succ k) (z (k + 1))
    linarith
  intro j hj k _ hjk
  have hj1 : 1 ≤ j := hj
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (ih (hj1.trans hjk)).trans (hstep k (hj1.trans hjk))

private lemma admm_lower_bound_le_optVal {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar) {k : ℕ} (hk : 1 ≤ k) :
    P.gReal ⬝ᵥ z k + t k ≤ P.optVal := by
  obtain ⟨xStar, zStar, hopt⟩ := P.exists_isPrimalOptimal hA
  have hzstep := (hSeq.z_step k hk).2 zStar hopt.mem_Z
  have hcut : admmCutMax P z mu beta k zStar ≤ P.penaltyValueFun rhoBar zStar :=
    admmCutMax_le_penaltyValueFun P (P.nonempty_X hA) hA.compact_X z mu beta hk
      (fun j hj1 _ ↦ hDual.dualConstraintSet_mem hj1 (hSeq.beta_pos j hj1).le) zStar
  have hpen : P.penaltyValueFun rhoBar zStar ≤ P.cReal ⬝ᵥ xStar := by
    have hle := P.valueFun_le_of_mem hA.compact_X hopt.mem_X zStar 0 rhoBar
    have hres : P.aReal *ᵥ xStar + P.bReal *ᵥ zStar = 0 := hopt.residual_eq
    simpa [P.penaltyValueFun_apply, hres] using hle
  have hStarObj : P.cReal ⬝ᵥ xStar + P.gReal ⬝ᵥ zStar = P.optVal :=
    ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hopt).2
  rw [hSeq.t_eq k hk]
  linarith

private lemma admm_x_succ_pen_le {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar)
    {k : ℕ} (hlow : rhoUnder ≤ beta (k + 1) - ‖mu (k + 1)‖) :
    P.obj (x (k + 1)) (z k) + rhoUnder * l1Norm (P.residual (x (k + 1)) (z k)) ≤
      P.gReal ⬝ᵥ z k + P.penaltyValueFun rhoBar (z k) := by
  have hXne := P.nonempty_X hA
  have h1 := alFun_zero_le_alRelax_inner P (x (k + 1)) (z k) hlow
  have h2 := hSeq.alRelaxFun_eq_x_step hXne hA.compact_X (k := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h2
  have h3 : P.alRelaxFun (z k) (mu (k + 1)) (beta (k + 1)) ≤ P.penaltyValueFun rhoBar (z k) :=
    P.alRelaxFun_le_penaltyValueFun hXne hA.compact_X (z k)
      (hDual.dualConstraintSet_mem (by omega) (hSeq.beta_pos (k + 1) (by omega)).le)
  rw [P.obj_def, P.residual_def]
  linarith

private lemma admm_subseq_penalty_le_lim {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar) {zStar : Fin d → ℝ} {pBar : ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_lim : Filter.Tendsto (fun j ↦ z (φ j)) Filter.atTop (nhds zStar))
    (hv_lim : Filter.Tendsto (fun k ↦ P.gReal ⬝ᵥ z k + t k) Filter.atTop (nhds pBar)) :
    P.gReal ⬝ᵥ zStar + P.penaltyValueFun rhoUnder zStar ≤ pBar := by
  obtain ⟨K₀, hK₀1, hK₀⟩ := hDual.eventually_lower
  have hXne := P.nonempty_X hA
  have hineq : ∀ j ≥ K₀ + 1,
      P.gReal ⬝ᵥ z (φ j) + P.penaltyValueFun rhoUnder (z (φ (j - 1))) -
          rhoBar * matrixL1OpNorm P.bReal * l1Norm (z (φ j) - z (φ (j - 1))) ≤
        P.gReal ⬝ᵥ z (φ j) + t (φ j) := by
    intro j hj
    have hj_prev : φ (j - 1) < φ j := hφ (by omega)
    let idx := φ (j - 1) + 1
    have hidx_le : idx ≤ φ j := hj_prev
    have hidx_ge : K₀ ≤ idx := by
      have hid : j - 1 ≤ φ (j - 1) := hφ.id_le (j - 1)
      dsimp only [idx]; omega
    have hidx1 : 1 ≤ idx := hK₀1.trans hidx_ge
    have hcut := alCut_le_admmCutMax P z mu beta hidx1 hidx_le (z (φ j))
    rw [← hSeq.t_eq (φ j) (hidx1.trans hidx_le)] at hcut
    simp only [idx, Nat.add_sub_cancel] at hcut
    have hpen := penaltyValueFun_le_alRelaxFun P hXne hA.compact_X
      (z (φ (j - 1))) (hK₀ idx hidx_ge)
    have hdot : -(‖mu idx‖ * l1Norm (P.bReal *ᵥ (z (φ j) - z (φ (j - 1))))) ≤
        mu idx ⬝ᵥ (P.bReal *ᵥ (z (φ j) - z (φ (j - 1)))) :=
      (abs_le.mp (abs_dotProduct_le_norm_mul_l1Norm (mu idx) _)).1
    have hl1_mul : (beta idx + ‖mu idx‖) * l1Norm (P.bReal *ᵥ (z (φ j) - z (φ (j - 1)))) ≤
        rhoBar * matrixL1OpNorm P.bReal * l1Norm (z (φ j) - z (φ (j - 1))) := by
      calc (beta idx + ‖mu idx‖) * l1Norm (P.bReal *ᵥ (z (φ j) - z (φ (j - 1))))
          ≤ rhoBar * l1Norm (P.bReal *ᵥ (z (φ j) - z (φ (j - 1)))) :=
            mul_le_mul_of_nonneg_right (hDual.upper_bound idx hidx1) (l1Norm_nonneg _)
        _ ≤ rhoBar * (matrixL1OpNorm P.bReal * l1Norm (z (φ j) - z (φ (j - 1)))) :=
            mul_le_mul_of_nonneg_left (l1Norm_mulVec_le P.bReal _) hDual.rhoBar_pos.le
        _ = rhoBar * matrixL1OpNorm P.bReal * l1Norm (z (φ j) - z (φ (j - 1))) := by ring
    rw [P.alCut_def] at hcut; linarith
  have hz_prev_lim : Filter.Tendsto (fun j ↦ z (φ (j - 1))) Filter.atTop (nhds zStar) :=
    hz_lim.comp (Filter.tendsto_sub_atTop_nat 1)
  have hg_lim := (continuous_dotProduct_const_local P.gReal).continuousAt.tendsto.comp hz_lim
  have hpen_lim :=
    (P.continuous_valueFun hXne hA.compact_X 0 rhoUnder).continuousAt.tendsto.comp hz_prev_lim
  have hdiff_lim : Filter.Tendsto
      (fun j ↦ rhoBar * matrixL1OpNorm P.bReal * l1Norm (z (φ j) - z (φ (j - 1))))
      Filter.atTop (nhds 0) := by
    have hsub := hz_lim.sub hz_prev_lim; rw [sub_self] at hsub
    simpa [l1Norm_zero, mul_zero] using
      (continuous_l1Norm.continuousAt.tendsto.comp hsub).const_mul (rhoBar * matrixL1OpNorm P.bReal)
  have hlhs_lim : Filter.Tendsto
      (fun j ↦ P.gReal ⬝ᵥ z (φ j) + P.penaltyValueFun rhoUnder (z (φ (j - 1))) -
        rhoBar * matrixL1OpNorm P.bReal * l1Norm (z (φ j) - z (φ (j - 1))))
      Filter.atTop (nhds (P.gReal ⬝ᵥ zStar + P.penaltyValueFun rhoUnder zStar)) := by
    simpa using (hg_lim.add hpen_lim).sub hdiff_lim
  exact le_of_tendsto_of_tendsto hlhs_lim (hv_lim.comp hφ.tendsto_atTop)
    ((Filter.eventually_ge_atTop (K₀ + 1)).mono fun j hj ↦ hineq j hj)

/-- Monotone convergence of ADMM cutting-plane lower bounds: under `P.IsAssumption21`,
`IsADMMSeq`, and `IsADMMDualAssumption`, the lower bound sequence `gᵀ z k + t k` increases
monotonically on `k ≥ 1`, never exceeds `P.optVal`, and converges to `P.optVal`. -/
theorem admm_lower_bound_tendsto_optVal {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar) :
    MonotoneOn (fun k ↦ P.gReal ⬝ᵥ z k + t k) (Set.Ici 1) ∧
    (∀ k ≥ 1, P.gReal ⬝ᵥ z k + t k ≤ P.optVal) ∧
    Filter.Tendsto (fun k ↦ P.gReal ⬝ᵥ z k + t k) Filter.atTop (nhds P.optVal) := by
  have hmono_on := admm_lower_bound_monotone hSeq
  have hle_opt : ∀ k ≥ 1, P.gReal ⬝ᵥ z k + t k ≤ P.optVal :=
    fun k hk ↦ admm_lower_bound_le_optVal hA hSeq hDual hk
  let u : ℕ → ℝ := fun n ↦ P.gReal ⬝ᵥ z (n + 1) + t (n + 1)
  have hu_mono : Monotone u := fun a b hab ↦ hmono_on (by simp) (by simp) (by omega)
  have hu_bdd : BddAbove (Set.range u) :=
    ⟨P.optVal, by rintro _ ⟨n, rfl⟩; exact hle_opt _ (by omega)⟩
  have hv_lim : Filter.Tendsto (fun k ↦ P.gReal ⬝ᵥ z k + t k) Filter.atTop (nhds (⨆ n, u n)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup hu_mono hu_bdd)
  obtain ⟨zStar, hzStar, φ, hφ, hz_lim⟩ := hA.compact_Z.tendsto_subseq (fun k ↦ hSeq.mem_Z k)
  have heq : ⨆ n, u n = P.optVal := le_antisymm (ciSup_le fun n ↦ hle_opt (n + 1) (by omega))
    ((optVal_le_add_penaltyValueFun P hA hDual.exact_pen hzStar).trans
      (admm_subseq_penalty_le_lim hA hSeq hDual hφ hz_lim hv_lim))
  rw [heq] at hv_lim
  exact ⟨hmono_on, hle_opt, hv_lim⟩

/-- Penalty value optimality at `z`-cluster points: under `P.IsAssumption21`, `IsADMMSeq`, and
`IsADMMDualAssumption`, any cluster point `zStar` of `z` lies in `P.Z` and satisfies
`P.optVal = gᵀ zStar + R_{rhoUnder}(zStar) = gᵀ zStar + R_{rhoBar}(zStar)`. -/
theorem admm_cluster_valueFun_eq {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar)
    {zStar : Fin d → ℝ} (hzStar : MapClusterPt zStar Filter.atTop z) :
    zStar ∈ P.Z ∧
    P.optVal = P.gReal ⬝ᵥ zStar + P.penaltyValueFun rhoUnder zStar ∧
    P.optVal = P.gReal ⬝ᵥ zStar + P.penaltyValueFun rhoBar zStar := by
  obtain ⟨φ, hφ, hconv⟩ := hzStar.tendsto_subseq
  have hz_mem : zStar ∈ P.Z := hA.compact_Z.isClosed.mem_of_tendsto hconv
    (Filter.Eventually.of_forall fun j ↦ hSeq.mem_Z (φ j))
  have heq_under : P.optVal = P.gReal ⬝ᵥ zStar + P.penaltyValueFun rhoUnder zStar := le_antisymm
    (optVal_le_add_penaltyValueFun P hA hDual.exact_pen hz_mem)
    (admm_subseq_penalty_le_lim hA hSeq hDual hφ hconv
      (admm_lower_bound_tendsto_optVal hA hSeq hDual).2.2)
  obtain ⟨xUnder, hxUnder, hvalUnder⟩ :=
    P.valueFun_attained (P.nonempty_X hA) hA.compact_X zStar 0 rhoUnder
  rw [Matrix.mulVec_zero, add_zero] at hvalUnder
  have hdual := P.alDualFun_eq_optVal_of_pairSupportsExactPenalization hA hDual.exact_pen
  have hxUnder_opt : P.IsPrimalOptimal xUnder zStar := by
    rw [← TwoBlockMILP.mem_primalArgmin_iff,
      TwoBlockMILP.pairSupportsExactPenalization_iff.mp hDual.exact_pen,
      TwoBlockMILP.mem_alArgmin_iff]
    refine ⟨hxUnder, hz_mem, fun x' hx' z' hz' ↦ ?_⟩
    have hal_eq : P.alFun xUnder zStar 0 rhoUnder = P.optVal := by
      rw [P.alFun_def, P.obj_def, P.residual_def, zero_dotProduct, add_zero]
      linarith [hvalUnder, P.penaltyValueFun_apply rhoUnder zStar]
    rw [hal_eq, ← hdual]
    exact P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx' hz' 0 rhoUnder
  have hopt_obj : P.obj xUnder zStar = P.optVal :=
    ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hxUnder_opt).2
  have hpen_bar_ge := penaltyValueFun_mono_rho P (P.nonempty_X hA) hA.compact_X zStar
    hDual.rhoUnder_le_rhoBar
  have hpen_bar_le : P.penaltyValueFun rhoBar zStar ≤ P.cReal ⬝ᵥ xUnder := by
    have hle := P.valueFun_le_of_mem hA.compact_X hxUnder zStar 0 rhoBar
    simpa [P.penaltyValueFun_apply, ← P.residual_def, hxUnder_opt.residual_eq] using hle
  rw [P.obj_def] at hopt_obj
  exact ⟨hz_mem, heq_under, by linarith⟩

/-- Existence of a cluster point `(xStar, zStar)` of `(x (k + 1), z k)` under compactness. -/
theorem exists_admm_clusterPt {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} (hSeq : IsADMMSeq P x z t mu beta) :
    ∃ xStar zStar, MapClusterPt (xStar, zStar) Filter.atTop (fun k ↦ (x (k + 1), z k)) := by
  have hmem : ∀ k : ℕ, (x (k + 1), z k) ∈ P.X ×ˢ P.Z :=
    fun k ↦ ⟨hSeq.mem_X (k := k + 1) (by omega), hSeq.mem_Z k⟩
  obtain ⟨⟨xStar, zStar⟩, _, φ, hφ, hlim⟩ := (hA.compact_X.prod hA.compact_Z).tendsto_subseq hmem
  exact ⟨xStar, zStar, mapClusterPt_of_tendsto_strictMono hφ hlim⟩

/-- Primal optimality of ADMM cluster points: under `P.IsAssumption21`, `IsADMMSeq`, and
`IsADMMDualAssumption`, every cluster point `(xStar, zStar)` of `{(x (k + 1), z k)}` is a primal
optimal solution of `P`. -/
theorem admm_cluster_isPrimalOptimal {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar)
    {xStar : Fin n → ℝ} {zStar : Fin d → ℝ}
    (hxz : MapClusterPt (xStar, zStar) Filter.atTop (fun k ↦ (x (k + 1), z k))) :
    P.IsPrimalOptimal xStar zStar := by
  obtain ⟨φ, hφ, hconv⟩ := hxz.tendsto_subseq
  have hx_lim := continuous_fst.continuousAt.tendsto.comp hconv
  have hz_lim := continuous_snd.continuousAt.tendsto.comp hconv
  have hxStar : xStar ∈ P.X := hA.compact_X.isClosed.mem_of_tendsto hx_lim
    (Filter.Eventually.of_forall fun j ↦ hSeq.mem_X (k := φ j + 1) (by omega))
  have hzStar : zStar ∈ P.Z := hA.compact_Z.isClosed.mem_of_tendsto hz_lim
    (Filter.Eventually.of_forall fun j ↦ hSeq.mem_Z (φ j))
  have hval := admm_cluster_valueFun_eq hA hSeq hDual (mapClusterPt_of_tendsto_strictMono hφ hz_lim)
  obtain ⟨K₀, _, hK₀⟩ := hDual.eventually_lower
  have hineq : ∀ j ≥ K₀, P.alFun (x (φ j + 1)) (z (φ j)) 0 rhoUnder ≤
      P.gReal ⬝ᵥ z (φ j) + P.penaltyValueFun rhoBar (z (φ j)) := by
    intro j hj
    have hidx_ge : K₀ ≤ φ j + 1 := hj.trans ((hφ.id_le j).trans (Nat.le_succ _))
    simpa [P.alFun_def, zero_dotProduct, add_zero] using
      admm_x_succ_pen_le hA hSeq hDual (hK₀ (φ j + 1) hidx_ge)
  have hlhs_lim := (continuous_alFun_primal_local P 0 rhoUnder).continuousAt.tendsto.comp hconv
  have hrhs_lim := ((continuous_dotProduct_const_local P.gReal).add
    (P.continuous_valueFun (P.nonempty_X hA) hA.compact_X 0 rhoBar)).continuousAt.tendsto.comp
    hz_lim
  have hal_le : P.alFun xStar zStar 0 rhoUnder ≤ P.optVal := by
    rw [hval.2.2]
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      ((Filter.eventually_ge_atTop K₀).mono fun j hj ↦ hineq j hj)
  have hdual := P.alDualFun_eq_optVal_of_pairSupportsExactPenalization hA hDual.exact_pen
  rw [← TwoBlockMILP.mem_primalArgmin_iff,
    TwoBlockMILP.pairSupportsExactPenalization_iff.mp hDual.exact_pen,
    TwoBlockMILP.mem_alArgmin_iff]
  exact ⟨hxStar, hzStar, fun x' hx' z' hz' ↦
    hal_le.trans (hdual ▸ P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx' hz' 0 rhoUnder)⟩

end Convergence

/-! ### 4. Iteration Complexity (Theorem 4.5), Finite Convergence (Theorem 4.7), and Bounds -/

section ComplexityAndFiniteConvergence

private lemma admm_pair_gap_le {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar)
    (hlowAll : ∀ k ≥ 1, rhoUnder ≤ beta k - ‖mu k‖) {i j : ℕ} (hij : i < j) :
    max (P.optVal - (P.gReal ⬝ᵥ z j + t j))
        (P.gReal ⬝ᵥ z j + P.penaltyValueFun rhoUnder (z j) - P.optVal) ≤
      (rhoUnder + rhoBar) * matrixL1OpNorm P.bReal * l1Norm (z j - z i) := by
  have hj1 : 1 ≤ j := by omega
  have hlo := admm_lower_bound_le_optVal hA hSeq hDual hj1
  have hhi := optVal_le_add_penaltyValueFun P hA hDual.exact_pen (hSeq.mem_Z j)
  have hmax_le : max (P.optVal - (P.gReal ⬝ᵥ z j + t j))
      (P.gReal ⬝ᵥ z j + P.penaltyValueFun rhoUnder (z j) - P.optVal) ≤
      P.penaltyValueFun rhoUnder (z j) - t j := max_le (by linarith) (by linarith)
  have hcut := alCut_le_admmCutMax P z mu beta (j := i + 1) (by omega) hij (z j)
  rw [← hSeq.t_eq j hj1] at hcut
  simp only [Nat.add_sub_cancel] at hcut
  have hpen := penaltyValueFun_le_alRelaxFun P (P.nonempty_X hA) hA.compact_X
    (z i) (hlowAll (i + 1) (by omega))
  have hdot : -(‖mu (i + 1)‖ * l1Norm (P.bReal *ᵥ (z j - z i))) ≤
      mu (i + 1) ⬝ᵥ (P.bReal *ᵥ (z j - z i)) :=
    (abs_le.mp (abs_dotProduct_le_norm_mul_l1Norm (mu (i + 1)) _)).1
  have hlip : P.penaltyValueFun rhoUnder (z j) - P.penaltyValueFun rhoUnder (z i) ≤
      rhoUnder * matrixL1OpNorm P.bReal * l1Norm (z j - z i) := by
    simpa [P.penaltyValueFun_apply] using (le_abs_self _).trans
      (P.valueFun_lipschitz (P.nonempty_X hA) hA.compact_X (z j) (z i) 0 hDual.rhoUnder_pos.le)
  have hbar_mul : (beta (i + 1) + ‖mu (i + 1)‖) * l1Norm (P.bReal *ᵥ (z j - z i)) ≤
      rhoBar * matrixL1OpNorm P.bReal * l1Norm (z j - z i) := by
    calc (beta (i + 1) + ‖mu (i + 1)‖) * l1Norm (P.bReal *ᵥ (z j - z i))
        ≤ rhoBar * l1Norm (P.bReal *ᵥ (z j - z i)) :=
          mul_le_mul_of_nonneg_right (hDual.upper_bound (i + 1) (by omega)) (l1Norm_nonneg _)
      _ ≤ rhoBar * (matrixL1OpNorm P.bReal * l1Norm (z j - z i)) :=
          mul_le_mul_of_nonneg_left (l1Norm_mulVec_le P.bReal _) hDual.rhoBar_pos.le
      _ = rhoBar * matrixL1OpNorm P.bReal * l1Norm (z j - z i) := by ring
  rw [P.alCut_def] at hcut
  linarith

private lemma admm_xHat_isEpsSolution {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {zK : Fin d → ℝ} (hzK : zK ∈ P.Z) {rhoUnder eps : ℝ}
    (hrhoUnder : 0 < rhoUnder) (hExactPrev : P.PairSupportsExactPenalization 0 (rhoUnder - 1))
    (hgap : P.gReal ⬝ᵥ zK + P.penaltyValueFun rhoUnder zK - P.optVal ≤ eps)
    {xHat : Fin n → ℝ} (hxHat : xHat ∈ P.X)
    (hatt : P.cReal ⬝ᵥ xHat + rhoUnder * l1Norm (P.aReal *ᵥ xHat + P.bReal *ᵥ zK) =
      P.penaltyValueFun rhoUnder zK) : P.IsEpsSolution xHat zK eps := by
  have hobj_pen : P.obj xHat zK + rhoUnder * l1Norm (P.residual xHat zK) ≤ P.optVal + eps := by
    rw [P.obj_def, P.residual_def]; linarith
  have hobj_le : P.obj xHat zK ≤ P.optVal + eps := by
    linarith [mul_nonneg hrhoUnder.le (l1Norm_nonneg (P.residual xHat zK))]
  have hdual_prev := P.alDualFun_eq_optVal_of_pairSupportsExactPenalization hA hExactPrev
  have hlow_prev : P.optVal ≤ P.obj xHat zK + (rhoUnder - 1) * l1Norm (P.residual xHat zK) := by
    have hal := P.alDualFun_le_alFun hA.compact_X hA.compact_Z hxHat hzK 0 (rhoUnder - 1)
    rwa [hdual_prev, P.alFun_def, zero_dotProduct, add_zero] at hal
  exact ⟨hxHat, hzK, hobj_le, by linarith⟩

/-- Iteration complexity of single-loop ADMM with augmented Lagrangian cuts: within at most
`(1 + 2 * (rhoUnder + rhoBar) * ‖B‖₁ * R / eps) ^ d` iterations, an iterate `K ≥ 1` achieves
lower/penalty value gaps at most `eps`, yielding an `eps`-solution via any `x`-minimizer of
`R_{rhoUnder}(z K)` and direct residual/objective bounds on `(x (K + 1), z K)` under diameter
scaling. -/
theorem admm_complexity {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar)
    (hrho1 : 1 < rhoUnder)
    (hExactPrev : P.PairSupportsExactPenalization 0 (rhoUnder - 1))
    (hlowAll : ∀ k ≥ 1, rhoUnder ≤ beta k - ‖mu k‖)
    {zCenter : Fin d → ℝ} {R eps : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zCenter R) (heps : 0 < eps) :
    ∃ K : ℕ, 1 ≤ K ∧
      (K : ℝ) ≤ (1 + 2 * (rhoUnder + rhoBar) * matrixL1OpNorm P.bReal * R / eps) ^ d ∧
      P.optVal - (P.gReal ⬝ᵥ z K + t K) ≤ eps ∧
      P.gReal ⬝ᵥ z K + P.penaltyValueFun rhoUnder (z K) - P.optVal ≤ eps ∧
      (∃ xHat ∈ P.X,
        P.cReal ⬝ᵥ xHat + rhoUnder * l1Norm (P.aReal *ᵥ xHat + P.bReal *ᵥ z K) =
          P.penaltyValueFun rhoUnder (z K) ∧ P.IsEpsSolution xHat (z K) eps) ∧
      (∀ xHat ∈ P.X,
        P.cReal ⬝ᵥ xHat + rhoUnder * l1Norm (P.aReal *ᵥ xHat + P.bReal *ᵥ z K) =
          P.penaltyValueFun rhoUnder (z K) → P.IsEpsSolution xHat (z K) eps) ∧
      (2 * (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps ≤
          rhoUnder →
        rhoBar ≤ (3 / 2 : ℝ) * rhoUnder - 1 →
        l1Norm (P.residual (x (K + 1)) (z K)) ≤ eps ∧
          P.obj (x (K + 1)) (z K) ≤ P.optVal + eps + l1Norm P.cReal * diamLinfty P.X) := by
  have hXne := P.nonempty_X hA
  have hrhoUnder_pos : 0 < rhoUnder := zero_lt_one.trans hrho1
  have hpart1_2 : ∀ K : ℕ, 1 ≤ K →
      P.gReal ⬝ᵥ z K + P.penaltyValueFun rhoUnder (z K) - P.optVal ≤ eps →
      (∃ xHat ∈ P.X,
        P.cReal ⬝ᵥ xHat + rhoUnder * l1Norm (P.aReal *ᵥ xHat + P.bReal *ᵥ z K) =
          P.penaltyValueFun rhoUnder (z K) ∧ P.IsEpsSolution xHat (z K) eps) ∧
      (∀ xHat ∈ P.X,
        P.cReal ⬝ᵥ xHat + rhoUnder * l1Norm (P.aReal *ᵥ xHat + P.bReal *ᵥ z K) =
          P.penaltyValueFun rhoUnder (z K) → P.IsEpsSolution xHat (z K) eps) ∧
      (2 * (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps ≤
          rhoUnder →
        rhoBar ≤ (3 / 2 : ℝ) * rhoUnder - 1 →
        l1Norm (P.residual (x (K + 1)) (z K)) ≤ eps ∧
          P.obj (x (K + 1)) (z K) ≤ P.optVal + eps + l1Norm P.cReal * diamLinfty P.X) := by
    intro K _ hgap
    obtain ⟨xHat0, hxHat0, hatt0⟩ := P.valueFun_attained hXne hA.compact_X (z K) 0 rhoUnder
    rw [Matrix.mulVec_zero, add_zero, ← P.penaltyValueFun_apply] at hatt0
    have hforall : ∀ xHat ∈ P.X,
        P.cReal ⬝ᵥ xHat + rhoUnder * l1Norm (P.aReal *ᵥ xHat + P.bReal *ᵥ z K) =
          P.penaltyValueFun rhoUnder (z K) → P.IsEpsSolution xHat (z K) eps :=
      fun xHat hxHat hatt ↦ admm_xHat_isEpsSolution hA (hSeq.mem_Z K) hrhoUnder_pos
        hExactPrev hgap hxHat hatt
    have hxHat0_sol := hforall xHat0 hxHat0 hatt0
    refine ⟨⟨xHat0, hxHat0, hatt0, hxHat0_sol⟩, hforall, fun hdiam hrhoBar ↦ ?_⟩
    have hpen_bar : P.penaltyValueFun rhoBar (z K) ≤
        P.penaltyValueFun rhoUnder (z K) + (rhoBar - rhoUnder) * eps := by
      have h1 := P.valueFun_le_of_mem hA.compact_X hxHat0 (z K) 0 rhoBar
      rw [Matrix.mulVec_zero, add_zero, ← P.penaltyValueFun_apply] at h1
      have hres_le : l1Norm (P.aReal *ᵥ xHat0 + P.bReal *ᵥ z K) ≤ eps := by
        simpa [P.residual_def] using hxHat0_sol.residual_le
      linarith [mul_le_mul_of_nonneg_left hres_le (sub_nonneg.mpr hDual.rhoUnder_le_rhoBar)]
    have hxK1_mem : x (K + 1) ∈ P.X := hSeq.mem_X (k := K + 1) (by omega)
    have hkey := admm_x_succ_pen_le hA hSeq hDual (hlowAll (K + 1) (by omega))
    have hres_K1 : l1Norm (P.residual (x (K + 1)) (z K)) ≤ eps := by
      have hobj_diff := sub_obj_le_diam P hA hxK1_mem (hSeq.mem_Z K)
      have hdiam_mul : l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z ≤
          rhoUnder * eps / 2 := by
        have := mul_le_mul_of_nonneg_right hdiam heps.le
        rw [div_mul_cancel₀ _ heps.ne'] at this; linarith
      have hbar_mul : (rhoBar + 1 - rhoUnder) * eps ≤ rhoUnder * eps / 2 := by
        have h1 : rhoBar + 1 - rhoUnder ≤ rhoUnder / 2 := by linarith
        nlinarith
      exact (mul_le_mul_iff_right₀ hrhoUnder_pos).mp (by linarith)
    have hobj_K1 : P.obj (x (K + 1)) (z K) ≤
        P.optVal + eps + l1Norm P.cReal * diamLinfty P.X := by
      have hhat_obj : P.cReal ⬝ᵥ xHat0 + P.gReal ⬝ᵥ z K ≤ P.optVal + eps := by
        have hnn := mul_nonneg hrhoUnder_pos.le
          (l1Norm_nonneg (P.aReal *ᵥ xHat0 + P.bReal *ᵥ z K))
        linarith
      have hc_diff := dotProduct_sub_le_l1Norm_mul_diamLinfty hA.compact_X.isBounded
        P.cReal hxK1_mem hxHat0
      rw [P.obj_def]; rw [dotProduct_sub] at hc_diff; linarith
    exact ⟨hres_K1, hobj_K1⟩
  rcases eq_or_lt_of_le (matrixL1OpNorm_nonneg P.bReal) with hB0 | hBpos
  · have hpair := admm_pair_gap_le hA hSeq hDual hlowAll (i := 0) (j := 1) Nat.zero_lt_one
    rw [← hB0, mul_zero, zero_mul] at hpair
    have hgap1 := (le_max_left _ _).trans (hpair.trans heps.le)
    have hgap2 := (le_max_right _ _).trans (hpair.trans heps.le)
    obtain ⟨hp1a, hp1b, hp2⟩ := hpart1_2 1 le_rfl hgap2
    exact ⟨1, le_rfl, by simp [← hB0], hgap1, hgap2, hp1a, hp1b, hp2⟩
  · classical
    have hex : ∃ k : ℕ, 1 ≤ k ∧
        max (P.optVal - (P.gReal ⬝ᵥ z k + t k))
          (P.gReal ⬝ᵥ z k + P.penaltyValueFun rhoUnder (z k) - P.optVal) ≤ eps := by
      obtain ⟨zStar, _, φ, hφ, hz_lim⟩ := hA.compact_Z.tendsto_subseq (fun k ↦ hSeq.mem_Z k)
      have hval := admm_cluster_valueFun_eq hA hSeq hDual
        (mapClusterPt_of_tendsto_strictMono hφ hz_lim)
      have hv_lim := (admm_lower_bound_tendsto_optVal hA hSeq hDual).2.2.comp hφ.tendsto_atTop
      have hpen_lim : Filter.Tendsto
          (fun j ↦ P.gReal ⬝ᵥ z (φ j) + P.penaltyValueFun rhoUnder (z (φ j)))
          Filter.atTop (nhds P.optVal) := by
        rw [hval.2.1]
        exact ((continuous_dotProduct_const_local P.gReal).add
          (P.continuous_valueFun hXne hA.compact_X 0 rhoUnder)).continuousAt.tendsto.comp hz_lim
      have hev1 := (tendsto_const_nhds.sub hv_lim).eventually
        (by rw [sub_self]; exact Iic_mem_nhds heps)
      have hev2 := (hpen_lim.sub tendsto_const_nhds).eventually
        (by rw [sub_self]; exact Iic_mem_nhds heps)
      obtain ⟨j, hj1, h1, h2⟩ := ((Filter.eventually_ge_atTop 1).and (hev1.and hev2)).exists
      exact ⟨φ j, hj1.trans (hφ.id_le j), max_le h1 h2⟩
    let K : ℕ := Nat.find hex
    have hK_spec := Nat.find_spec hex
    have hK_min : ∀ j < K, ¬ (1 ≤ j ∧
        max (P.optVal - (P.gReal ⬝ᵥ z j + t j))
          (P.gReal ⬝ᵥ z j + P.penaltyValueFun rhoUnder (z j) - P.optVal) ≤ eps) :=
      fun j hj ↦ Nat.find_min hex hj
    let L : ℝ := (rhoUnder + rhoBar) * matrixL1OpNorm P.bReal
    have hL : 0 < L := mul_pos (add_pos hDual.rhoUnder_pos hDual.rhoBar_pos) hBpos
    have hsep : ∀ i < K, ∀ j < K, i ≠ j → eps / L < l1Norm (z i - z j) := by
      intro i hi j hj hij
      wlog hlt : i < j generalizing i j
      · rw [l1Norm_sub_comm]
        exact this j hj i hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
      by_contra hle; push Not at hle
      have hle_eps : L * l1Norm (z j - z i) ≤ eps := by
        rw [l1Norm_sub_comm]
        exact (mul_le_mul_of_nonneg_left hle hL.le).trans_eq (mul_div_cancel₀ eps hL.ne')
      exact hK_min j hj ⟨by omega, (admm_pair_gap_le hA hSeq hDual hlowAll hlt).trans hle_eps⟩
    have hcard := card_le_of_pairwise_l1_dist_gt hR hsub heps hL (fun i _ ↦ hSeq.mem_Z i) hsep
    have hgap2 := (le_max_right _ _).trans hK_spec.2
    obtain ⟨hp1a, hp1b, hp2⟩ := hpart1_2 K hK_spec.1 hgap2
    exact ⟨K, hK_spec.1, by simpa [L, mul_assoc] using hcard,
      (le_max_left _ _).trans hK_spec.2, hgap2, hp1a, hp1b, hp2⟩

/-- Finite convergence of single-loop ADMM to an `eps`-solution: under `P.IsAssumption21`,
`IsADMMSeq`, `IsADMMDualAssumption`, `0 < eps`, and
`(‖c‖₁ D_∞(X) + ‖g‖₁ D_∞(Z)) / eps + 1 ≤ rhoUnder`, there exists `K ≥ 1` such that
`(x (K + 1), z K)` is an `eps`-solution of `P`. -/
theorem admm_finite_convergence {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar)
    {eps : ℝ} (heps : 0 < eps)
    (hrho : (l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z) / eps + 1 ≤
      rhoUnder) :
    ∃ K ≥ 1, P.IsEpsSolution (x (K + 1)) (z K) eps := by
  obtain ⟨zStar, _, φ, hφ, hz_lim⟩ := hA.compact_Z.tendsto_subseq (fun k ↦ hSeq.mem_Z k)
  have hval := admm_cluster_valueFun_eq hA hSeq hDual (mapClusterPt_of_tendsto_strictMono hφ hz_lim)
  have hpen_lim : Filter.Tendsto
      (fun j ↦ P.gReal ⬝ᵥ z (φ j) + P.penaltyValueFun rhoBar (z (φ j)))
      Filter.atTop (nhds P.optVal) := by
    rw [hval.2.2]
    exact ((continuous_dotProduct_const_local P.gReal).add
      (P.continuous_valueFun (P.nonempty_X hA) hA.compact_X 0 rhoBar)).continuousAt.tendsto.comp
      hz_lim
  obtain ⟨K₀, _, hK₀⟩ := hDual.eventually_lower
  have hev := hpen_lim.eventually (Iic_mem_nhds (lt_add_of_pos_right P.optVal heps))
  obtain ⟨j, hj_ge, hj_le⟩ := ((Filter.eventually_ge_atTop (max 1 K₀)).and hev).exists
  let K := φ j
  have hK1 : 1 ≤ K := (le_max_left 1 K₀).trans (hj_ge.trans (hφ.id_le j))
  have hK0 : K₀ ≤ K + 1 :=
    (le_max_right 1 K₀).trans ((hj_ge.trans (hφ.id_le j)).trans (Nat.le_succ K))
  have hxK1 : x (K + 1) ∈ P.X := hSeq.mem_X (k := K + 1) (by omega)
  have hkey : P.obj (x (K + 1)) (z K) + rhoUnder * l1Norm (P.residual (x (K + 1)) (z K)) ≤
      P.optVal + eps :=
    (admm_x_succ_pen_le hA hSeq hDual (hK₀ (K + 1) hK0)).trans hj_le
  have hobj_le : P.obj (x (K + 1)) (z K) ≤ P.optVal + eps := by
    linarith [mul_nonneg hDual.rhoUnder_pos.le (l1Norm_nonneg (P.residual (x (K + 1)) (z K)))]
  have hres_le : l1Norm (P.residual (x (K + 1)) (z K)) ≤ eps := by
    have hobj_diff := sub_obj_le_diam P hA hxK1 (hSeq.mem_Z K)
    have hdiam_mul : l1Norm P.cReal * diamLinfty P.X + l1Norm P.gReal * diamLinfty P.Z + eps ≤
        rhoUnder * eps := by
      have := mul_le_mul_of_nonneg_right hrho heps.le
      rwa [add_mul, div_mul_cancel₀ _ heps.ne', one_mul] at this
    exact (mul_le_mul_iff_right₀ hDual.rhoUnder_pos).mp (by linarith)
  exact ⟨K, hK1, hxK1, hSeq.mem_Z K, hobj_le, hres_le⟩

/-- Lower and upper primal objective bounds along ADMM iterates: for every `k ≥ 1`,
`gᵀ z k + t k ≤ P.optVal`, and whenever `(x (k + 1), z k)` is coupling-feasible,
`P.optVal ≤ P.obj (x (k + 1)) (z k)`. -/
theorem admm_lower_upper_bounds {m n d : ℕ} {P : TwoBlockMILP m n d}
    (hA : P.IsAssumption21) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {t : ℕ → ℝ}
    {mu : ℕ → Fin m → ℝ} {beta : ℕ → ℝ} {rhoUnder rhoBar : ℝ}
    (hSeq : IsADMMSeq P x z t mu beta)
    (hDual : IsADMMDualAssumption P mu beta rhoUnder rhoBar) :
    ∀ k ≥ 1, P.gReal ⬝ᵥ z k + t k ≤ P.optVal ∧
      ((x (k + 1), z k) ∈ P.CouplingFeasible → P.optVal ≤ P.obj (x (k + 1)) (z k)) :=
  fun k hk ↦ ⟨admm_lower_bound_le_optVal hA hSeq hDual (k := k) hk,
    fun hf ↦ P.optVal_le_of_feasible hA hf⟩

end ComplexityAndFiniteConvergence

end Papers.arxiv_2102_11980
