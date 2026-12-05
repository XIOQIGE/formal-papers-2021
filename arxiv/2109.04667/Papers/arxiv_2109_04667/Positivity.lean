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

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple
public import Papers.arxiv_2109_04667.MatrixM

/-!
# M-Matrix Monotonicity and Unconditional $v$-Wise Positivity Preservation (arXiv:2109.04667v2)

Formalization of Section 3.3 (Lemma 2, Lemma 3, Theorem 2, eqs. (3.5)–(3.6)) of Qing He,
Jingwei Hu, and Zhennan Zhou, *A Structure Preserving Numerical Scheme for Fokker--Planck Equations
of Structured Neural Networks with Learning Rules* (`arXiv:2109.04667v2`, `update_2022Apr21.tex`):

1. **Plemmons M-matrix criterion (Lemma 2)**: every semi-positive Z-matrix
   (`A.IsZMatrix` with `∃ v > 0, A *ᵥ v > 0`, Plemmons F16) is a nonsingular M-matrix and
   monotone (`A⁻¹ ≥ 0`, `A *ᵥ x ≥ 0 → x ≥ 0`, Plemmons K33), proved via
   `PaperLib.LinearAlgebra.Matrix.SmallGain` and
   `PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple`, together with the full
   four-way equivalence `tfae_isNonsingularMMatrix_of_isZMatrix`.
2. **$v$-step M-matrix well-posedness and monotonicity (Lemma 3, eq. (3.5))**: the implicit
   step matrix `vStepMatrix g c M r = c.eps • 1 + (c.a * g.dt / g.dv ^ 2) • matrixM M r` is a
   nonsingular M-matrix and monotone for all $\varepsilon > 0$, $a \ge 0$, $\Delta t \ge 0$,
   $\Delta v > 0$, and positive weights `M` (using `kernelVec M r` from Lemma 1 as positive
   witness). Consequently, `IsVSplitStep` admits a unique solution that is nonnegative whenever
   $p^* \ge 0$.
3. **Positivity-preserving scheme theorem (Theorem 2, eq. (3.6))**: any scheme step
   `IsSchemeStep` (and specifically both `IsVSIStep` and `IsVFIStep`) preserves nonnegativity
   whenever the explicit $w$-wise Godunov update eq. (3.6) is nonnegative—with **no**
   restriction on $\Delta t / (\Delta v)^2$ or $\varepsilon$. An explicit sufficient $w$-CFL bound
   `wCFL_sufficient_of_bound` and multi-step induction `isVSIStep_seq_nonneg` are also established.

## Main declarations

- `Papers.arxiv_2109_04667.isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos`
- `Papers.arxiv_2109_04667.isNonsingularMMatrix_and_isMonotone_of_exists_pos_mulVec_pos`,
  `Papers.arxiv_2109_04667.tfae_isNonsingularMMatrix_of_isZMatrix`
- `Papers.arxiv_2109_04667.vStepMatrix`, `Papers.arxiv_2109_04667.vStepMatrix_def`,
  `Papers.arxiv_2109_04667.vStepMatrix_isNonsingularMMatrix`,
  `Papers.arxiv_2109_04667.vStepMatrix_isMonotone`
- `Papers.arxiv_2109_04667.existsUnique_isVSplitStep`,
  `Papers.arxiv_2109_04667.isVSplitStep_nonneg`, `Papers.arxiv_2109_04667.isVSplitStep_le`
- `Papers.arxiv_2109_04667.isSchemeStep_nonneg`,
  `Papers.arxiv_2109_04667.existsUnique_isVSIStep`,
  `Papers.arxiv_2109_04667.isVSIStep_nonneg`, `Papers.arxiv_2109_04667.isVFIStep_nonneg`
- `Papers.arxiv_2109_04667.wCFL_sufficient_of_bound`,
  `Papers.arxiv_2109_04667.isVSIStep_seq_nonneg`

## Source correspondence

From `arXiv:2109.04667v2` (`update_2022Apr21.tex`):
- Section 3.3:
  - Lemma 2 (Plemmons F16 $\iff$ K33):
    `isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos`,
    `isNonsingularMMatrix_and_isMonotone_of_exists_pos_mulVec_pos`,
    `tfae_isNonsingularMMatrix_of_isZMatrix`.
  - Lemma 3 (eq. (3.5)): `vStepMatrix`, `vStepMatrix_isNonsingularMMatrix`,
    `vStepMatrix_isMonotone`, `existsUnique_isVSplitStep`, `isVSplitStep_nonneg`.
  - Theorem 2 (eq. (3.6)): `isSchemeStep_nonneg`, `existsUnique_isVSIStep`,
    `isVSIStep_nonneg`, `isVFIStep_nonneg`, `wCFL_sufficient_of_bound`, `isVSIStep_seq_nonneg`.

## Formalization notes

Lemma 3 and Theorem 2 use the repaired additive matrix `matrixM` from
`Papers.arxiv_2109_04667.MatrixM`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04667

open Finset Matrix

/-! ### 1. Semi-Positive Z-Matrix Characterization (Lemma 2) -/

section PlemmonsLemma

section DiagPos

variable {ι : Type*} [Fintype ι]

/-- Any semi-positive Z-matrix (`∃ v > 0, A *ᵥ v > 0`) has strictly positive diagonal entries. -/
theorem diag_pos_of_isZMatrix_of_exists_pos_mulVec_pos {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (hpos : ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A *ᵥ v) i) (i : ι) : 0 < A i i := by
  classical
  obtain ⟨v, hv, hAv⟩ := hpos
  have hsplit : (A *ᵥ v) i = A i i * v i + ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, A i j * v j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hij) (hv j).le
  have hprod : 0 < A i i * v i := by linarith [hAv i, hsplit, hoff]
  exact pos_of_mul_pos_left hprod (hv i).le

end DiagPos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Semi-positivity implies nonsingular M-matrix**: if `A` is a Z-matrix and there exists
`v > 0` with `A *ᵥ v > 0`, then `A.IsNonsingularMMatrix`. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hpos : ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A *ᵥ v) i) :
    A.IsNonsingularMMatrix := by
  obtain ⟨v, hv, hAv⟩ := hpos
  let γ : ℝ := 1 + ∑ i : ι, max (A i i) 0
  have hγ : 0 < γ := by
    have hsum : 0 ≤ ∑ i : ι, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hγ_gt : ∀ i : ι, A i i < γ := fun i ↦ by
    have hle : A i i ≤ ∑ j : ι, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  let L : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) - A
  have hL : L.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    change 0 ≤ γ * (1 : Matrix ι ι ℝ) i j - A i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hγ_gt i)).le
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]
      exact hZ.offDiag_nonpos hij
  have hLv : ∀ i : ι, (L *ᵥ v) i < γ * v i := fun i ↦ by
    have h1 : (L *ᵥ v) i = γ * v i - (A *ᵥ v) i := by
      simp [L, sub_mulVec, smul_mulVec, one_mulVec]
    linarith [hAv i, h1]
  have hρ : Matrix.perronRoot L < γ := Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hL hγ hv hLv
  exact ⟨γ, L, hγ.le, hL, hρ, by ext i j; simp [L]⟩

/-- **Semi-positive Z-matrix monotonicity**: if `A` is a Z-matrix and there exists `v > 0` with
`A *ᵥ v > 0`, then `A` is a nonsingular M-matrix and monotone (`A *ᵥ x ≥ 0 → x ≥ 0`). -/
theorem isNonsingularMMatrix_and_isMonotone_of_exists_pos_mulVec_pos {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hpos : ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A *ᵥ v) i) :
    A.IsNonsingularMMatrix ∧ A.IsMonotone ∧
      ∀ x : ι → ℝ, (∀ i, 0 ≤ (A *ᵥ x) i) → ∀ i, 0 ≤ x i := by
  have hns : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos hZ hpos
  have hmono : A.IsMonotone := hns.isMonotone
  exact ⟨hns, hmono, fun x hx i ↦ hmono.nonneg_of_mulVec_nonneg hx i⟩

/-- **Four-way nonsingular M-matrix equivalence**: for a real Z-matrix `A`, nonsingular M-matrix
status, matrix monotonicity, semi-positivity (`∃ v > 0, A *ᵥ v > 0`), and inverse-positivity
(`∀ x, 0 ≤ A *ᵥ x → 0 ≤ x`) are equivalent. -/
theorem tfae_isNonsingularMMatrix_of_isZMatrix {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    List.TFAE
      [ A.IsNonsingularMMatrix,
        A.IsMonotone,
        ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, 0 < (A *ᵥ v) i,
        ∀ x : ι → ℝ, (∀ i, 0 ≤ (A *ᵥ x) i) → ∀ i, 0 ≤ x i ] := by
  tfae_have 1 → 2 := fun h ↦ h.isMonotone
  tfae_have 2 → 4 := fun h x hx i ↦ h.nonneg_of_mulVec_nonneg hx i
  tfae_have 4 → 2 := by
    intro hinv
    rw [Matrix.isMonotone_iff_forall_mulVec_nonneg]
    refine ⟨?_, hinv⟩
    have hdet : A.det ≠ 0 := by
      intro h0
      obtain ⟨x, hxne, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hx0 : ∀ i, 0 ≤ x i := hinv x (fun i ↦ by simp [hAx])
      have hxneg : ∀ i, 0 ≤ (-x) i := hinv (-x) (fun i ↦ by simp [mulVec_neg, hAx])
      apply hxne
      ext i
      have h1 := hx0 i
      have h2 := hxneg i
      simp only [Pi.neg_apply, neg_nonneg] at h2
      exact le_antisymm h2 h1
    exact (Matrix.isUnit_iff_isUnit_det A).mpr hdet.isUnit
  tfae_have 2 → 1 := fun h ↦
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isMonotone.mpr ⟨hZ, h⟩
  tfae_have 1 → 3 := by
    intro hns
    obtain ⟨α, L, _, hL, hρ, rfl⟩ := hns
    refine ⟨Matrix.perronWeight L α, Matrix.perronWeight_pos hL hρ, fun i ↦ ?_⟩
    have hmul : (α • (1 : Matrix ι ι ℝ) - L) *ᵥ Matrix.perronWeight L α = fun _ ↦ 1 := by
      have hLw := congrFun (Matrix.mulVec_perronWeight hρ)
      ext k
      have hk := hLw k
      simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        at hk ⊢
      linarith
    simp [hmul]
  tfae_have 3 → 1 := fun hpos ↦ isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos hZ hpos
  tfae_finish

end PlemmonsLemma

/-! ### 2. Implicit $v$-Step Matrix Well-Posedness and Positivity (Lemma 3) -/

section VStepPositivity

variable {nv nw : ℕ}

/-- Implicit $v$-step linear operator matrix
$\varepsilon \boldsymbol{I} + \frac{a \Delta t}{(\Delta v)^2} \boldsymbol{M}$. -/
def vStepMatrix [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (M : Fin nv → ℝ) (r : Fin nv) :
    Matrix (Fin nv) (Fin nv) ℝ :=
  c.eps • (1 : Matrix (Fin nv) (Fin nv) ℝ) + (c.a * g.dt / g.dv ^ 2) • matrixM M r

/-- Definitional unfolding of `vStepMatrix`. -/
theorem vStepMatrix_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (M : Fin nv → ℝ)
    (r : Fin nv) :
    vStepMatrix g c M r =
      c.eps • (1 : Matrix (Fin nv) (Fin nv) ℝ) + (c.a * g.dt / g.dv ^ 2) • matrixM M r := rfl

/-- `vStepMatrix g c M r` is a Z-matrix whenever $a \ge 0$, $\Delta t \ge 0$, and $M \ge 0$. -/
theorem vStepMatrix_isZMatrix [NeZero nv] {g : Grid nv nw} (hdt : 0 ≤ g.dt) {c : NnlifCoeffs}
    (ha : 0 ≤ c.a) {M : Fin nv → ℝ} (hM : ∀ i, 0 ≤ M i) (r : Fin nv) :
    (vStepMatrix g c M r).IsZMatrix := by
  rw [vStepMatrix_def, Matrix.isZMatrix_iff]
  intro i j hij
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_add,
    Matrix.smul_apply, smul_eq_mul]
  have hcoef : 0 ≤ c.a * g.dt / g.dv ^ 2 := div_nonneg (mul_nonneg ha hdt) (sq_nonneg g.dv)
  exact mul_nonpos_of_nonneg_of_nonpos hcoef ((matrixM_isZMatrix hM r).offDiag_nonpos hij)

/-- Action of `vStepMatrix` on the kernel vector `kernelVec M r`:
`vStepMatrix g c M r *ᵥ kernelVec M r = c.eps • kernelVec M r`. -/
theorem vStepMatrix_mulVec_kernelVec [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i) (r : Fin nv) :
    vStepMatrix g c M r *ᵥ kernelVec M r = c.eps • kernelVec M r := by
  rw [vStepMatrix_def, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    matrixM_mulVec_kernelVec hM r, smul_zero, add_zero]

/-- **M-matrix property of the $v$-step operator**: for $\varepsilon > 0$, $a \ge 0$,
$\Delta t \ge 0$, and strictly positive weights $M > 0$, `vStepMatrix g c M r` is a nonsingular
M-matrix. -/
theorem vStepMatrix_isNonsingularMMatrix [NeZero nv] {g : Grid nv nw} (hdt : 0 ≤ g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) :
    (vStepMatrix g c M r).IsNonsingularMMatrix := by
  refine isNonsingularMMatrix_of_isZMatrix_of_exists_pos_mulVec_pos
    (vStepMatrix_isZMatrix hdt ha (fun i ↦ (hM i).le) r)
    ⟨kernelVec M r, kernelVec_pos hM r, fun i ↦ ?_⟩
  rw [vStepMatrix_mulVec_kernelVec g c hM r, Pi.smul_apply, smul_eq_mul]
  exact mul_pos heps (kernelVec_pos hM r i)

/-- Monotonicity (invertibility with entrywise nonnegative inverse) of `vStepMatrix g c M r`. -/
theorem vStepMatrix_isMonotone [NeZero nv] {g : Grid nv nw} (hdt : 0 ≤ g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) {M : Fin nv → ℝ} (hM : ∀ i, 0 < M i)
    (r : Fin nv) :
    (vStepMatrix g c M r).IsMonotone :=
  (vStepMatrix_isNonsingularMMatrix hdt heps ha hM r).isMonotone

/-- Unique solvability of the implicit $v$-step `IsVSplitStep` for any right-hand side `pStar`,
independent of $\Delta t / (\Delta v)^2$ and $\varepsilon > 0$. -/
theorem existsUnique_isVSplitStep [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {M : Fin (nw + 1) → Fin nv → ℝ} (hM : ∀ j i, 0 < M j i)
    (pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    ∃! pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ, IsVSplitStep g c r M pStar pNext := by
  let colSol : Fin (nw + 1) → Fin nv → ℝ := fun j ↦
    (vStepMatrix g c (M j) r)⁻¹ *ᵥ (c.eps • fun i ↦ pStar i.castSucc j)
  let pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ := fun i j ↦
    if hi : i.val < nv then colSol j ⟨i.val, hi⟩ else 0
  have hcol_eq : ∀ j, vStepMatrix g c (M j) r *ᵥ colSol j =
      c.eps • (fun i ↦ pStar i.castSucc j) := fun j ↦ by
    have hdet : IsUnit (vStepMatrix g c (M j) r).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (vStepMatrix_isMonotone hdt.le heps ha (hM j) r).isUnit
    dsimp only [colSol]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hpNext_last : ∀ j, pNext (Fin.last nv) j = 0 := fun j ↦ by
    dsimp only [pNext]
    rw [dite_eq_right (by simp)]
  have hpNext_cast : ∀ (j : Fin (nw + 1)) (i : Fin nv), pNext i.castSucc j = colSol j i :=
    fun j i ↦ by
      dsimp only [pNext]
      rw [dite_eq_left (Fin.val_castSucc i ▸ i.isLt)]
      rfl
  refine ⟨pNext, ?_, fun q hq ↦ ?_⟩
  · refine (isVSplitStep_iff_matrixEq hdv hdt.ne' heps.ne' r M pStar pNext).mpr
      ⟨hpNext_last, fun j ↦ ?_⟩
    have hfun : (fun i : Fin nv ↦ pNext i.castSucc j) = colSol j :=
      funext fun i ↦ hpNext_cast j i
    rw [hfun]
    exact hcol_eq j
  · obtain ⟨hq_last, hq_mat⟩ :=
      (isVSplitStep_iff_matrixEq hdv hdt.ne' heps.ne' r M pStar q).mp hq
    ext i j
    by_cases hi : i.val < nv
    · let iAct : Fin nv := ⟨i.val, hi⟩
      have hcast : iAct.castSucc = i := Fin.ext rfl
      have hmono := vStepMatrix_isMonotone hdt.le heps ha (hM j) r
      have hinj : (fun i' : Fin nv ↦ q i'.castSucc j) = colSol j := by
        refine (hmono.existsUnique_mulVec_eq (c.eps • fun i' ↦ pStar i'.castSucc j)).unique
          ?_ (hcol_eq j)
        exact hq_mat j
      rw [← hcast, hpNext_cast j iAct]
      exact congrFun hinj iAct
    · have hilast : i = Fin.last nv := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hilast
      rw [hq_last j, hpNext_last j]

/-- **Nonnegativity preservation of the implicit $v$-step**: for $\varepsilon > 0$, $a \ge 0$,
$\Delta t > 0$, $\Delta v > 0$, and positive weights $M > 0$, any solution `pNext` to
`IsVSplitStep g c r M pStar pNext` with `pStar ≥ 0` on active cells satisfies `pNext ≥ 0` on all
grid cells. -/
theorem isVSplitStep_nonneg [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {M : Fin (nw + 1) → Fin nv → ℝ} (hM : ∀ j i, 0 < M j i)
    {pStar pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hv : IsVSplitStep g c r M pStar pNext)
    (hpStar : ∀ (i : Fin nv) (j : Fin (nw + 1)), 0 ≤ pStar i.castSucc j) :
    ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)), 0 ≤ pNext i j := by
  obtain ⟨hbc, hmat⟩ :=
    (isVSplitStep_iff_matrixEq hdv hdt.ne' heps.ne' r M pStar pNext).mp hv
  intro i j
  by_cases hi : i.val < nv
  · let iAct : Fin nv := ⟨i.val, hi⟩
    have hcast : iAct.castSucc = i := Fin.ext rfl
    have hmono := vStepMatrix_isMonotone hdt.le heps ha (hM j) r
    have hsol := hmono.nonneg_of_mulVec_eq (hmat j) fun i' ↦ by
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg heps.le (hpStar i' j)
    rw [← hcast]
    exact hsol iAct
  · have hilast : i = Fin.last nv := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hilast
    rw [hbc j]

/-- Monotone comparison principle for `IsVSplitStep`: `pStar₁ ≤ pStar₂` on active cells implies
`pNext₁ ≤ pNext₂` everywhere. -/
theorem isVSplitStep_le [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {M : Fin (nw + 1) → Fin nv → ℝ} (hM : ∀ j i, 0 < M j i)
    {pStar₁ pStar₂ pNext₁ pNext₂ : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hv₁ : IsVSplitStep g c r M pStar₁ pNext₁) (hv₂ : IsVSplitStep g c r M pStar₂ pNext₂)
    (hle : ∀ (i : Fin nv) (j : Fin (nw + 1)), pStar₁ i.castSucc j ≤ pStar₂ i.castSucc j) :
    ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)), pNext₁ i j ≤ pNext₂ i j := by
  obtain ⟨hbc₁, hmat₁⟩ :=
    (isVSplitStep_iff_matrixEq hdv hdt.ne' heps.ne' r M pStar₁ pNext₁).mp hv₁
  obtain ⟨hbc₂, hmat₂⟩ :=
    (isVSplitStep_iff_matrixEq hdv hdt.ne' heps.ne' r M pStar₂ pNext₂).mp hv₂
  intro i j
  by_cases hi : i.val < nv
  · let iAct : Fin nv := ⟨i.val, hi⟩
    have hcast : iAct.castSucc = i := Fin.ext rfl
    have hmono := vStepMatrix_isMonotone hdt.le heps ha (hM j) r
    have hmul_le :
        vStepMatrix g c (M j) r *ᵥ (fun i' ↦ pNext₁ i'.castSucc j) ≤
          vStepMatrix g c (M j) r *ᵥ (fun i' ↦ pNext₂ i'.castSucc j) := by
      rw [vStepMatrix_def, hmat₁ j, hmat₂ j]
      intro i'
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hle i' j) heps.le
    rw [← hcast]
    exact hmono.le_of_mulVec_le hmul_le iAct
  · have hilast : i = Fin.last nv := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hilast
    rw [hbc₁ j, hbc₂ j]

end VStepPositivity

/-! ### 3. Unconditional $v$-Wise Positivity Preservation and $w$-CFL Condition -/

section TheoremTwo

variable {nv nw : ℕ}

/-- **Unconditional $v$-wise positivity preservation**: under $\Delta v > 0$, $\Delta t > 0$,
$\varepsilon > 0$, $a \ge 0$, and positive weights $M > 0$, any scheme step
`IsSchemeStep g c r M p pNext` whose explicit $w$-step Godunov update is nonnegative on active
cells produces `pNext ≥ 0` across all grid cells—with no constraint on $\Delta t / (\Delta v)^2$
or $\varepsilon$. -/
theorem isSchemeStep_nonneg [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {M : Fin (nw + 1) → Fin nv → ℝ} (hM : ∀ j i, 0 < M j i)
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hscheme : IsSchemeStep g c r M p pNext)
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) :
    ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)), 0 ≤ pNext i j := by
  obtain ⟨pStar, hw, hv⟩ :=
    (isSchemeStep_iff_exists_split hdt.ne' c r M (fun j ↦ (hscheme.1 j).1)).mp hscheme
  refine isVSplitStep_nonneg hdv hdt heps ha r hM hv fun i j ↦ ?_
  have hw_eq := hw.2 i j
  have hpStar_eq : pStar i.castSucc j = p i.castSucc j - (g.dt / g.dw) *
      (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) := by
    have h1 : (pStar i.castSucc j - p i.castSucc j) / g.dt =
        -((schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) / g.dw) := by
      linarith
    have hdt0 := hdt.ne'
    calc pStar i.castSucc j
        = p i.castSucc j + g.dt * ((pStar i.castSucc j - p i.castSucc j) / g.dt) := by
            field_simp [hdt0]; ring
      _ = p i.castSucc j - (g.dt / g.dw) *
            (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) := by
            rw [h1]; ring
  rw [hpStar_eq]
  exact hcfl i j

/-- Unique existence of the $v$-SI scheme step for any input `p` satisfying the right boundary
condition $p_{n_v, j} = 0$. -/
theorem existsUnique_isVSIStep [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {p : Fin (nv + 1) → Fin (nw + 1) → ℝ} (hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0) :
    ∃! pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ, IsVSIStep g c r p pNext := by
  obtain ⟨pNext, hv, huniq⟩ := existsUnique_isVSplitStep hdv hdt heps ha r
    (sgNodeWeights_pos g c (totalFiringRate g c p)) (wSplitUpdate g c p)
  refine ⟨pNext, ?_, fun q hq ↦ ?_⟩
  · dsimp only
    rw [isVSIStep_iff, isSchemeStep_iff_exists_split hdt.ne' c r _ hbc]
    exact ⟨wSplitUpdate g c p, isWSplitStep_wSplitUpdate hdt.ne' c p, hv⟩
  · dsimp only at hq
    rw [isVSIStep_iff, isSchemeStep_iff_exists_split hdt.ne' c r _ hbc] at hq
    obtain ⟨pStar, hw, hvq⟩ := hq
    have hpStar : pStar = wSplitUpdate g c p := by
      ext i j
      by_cases hi : i.val < nv
      · let iAct : Fin nv := ⟨i.val, hi⟩
        have hcast : iAct.castSucc = i := Fin.ext rfl
        rw [← hcast, wSplitUpdate_castSucc]
        have h2 := hw.2 iAct j
        have h1 : (pStar iAct.castSucc j - p iAct.castSucc j) / g.dt =
            -((schemeGodunovWFlux g c p iAct j.succ -
              schemeGodunovWFlux g c p iAct j.castSucc) / g.dw) := by linarith
        have hdt0 := hdt.ne'
        calc pStar iAct.castSucc j
            = p iAct.castSucc j + g.dt * ((pStar iAct.castSucc j - p iAct.castSucc j) / g.dt) := by
                field_simp [hdt0]; ring
          _ = p iAct.castSucc j - (g.dt / g.dw) *
                (schemeGodunovWFlux g c p iAct j.succ -
                  schemeGodunovWFlux g c p iAct j.castSucc) := by
                rw [h1]; ring
      · have hilast : i = Fin.last nv := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hilast
        rw [hw.1 j, wSplitUpdate_last]
    subst hpStar
    exact huniq q hvq

/-- Positivity preservation for the $v$-SI scheme whenever the explicit $w$-step Godunov update is
nonnegative on active cells. -/
theorem isVSIStep_nonneg [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ} (hsi : IsVSIStep g c r p pNext)
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) :
    ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)), 0 ≤ pNext i j := by
  rw [isVSIStep_iff] at hsi
  exact isSchemeStep_nonneg hdv hdt heps ha r
    (sgNodeWeights_pos g c (totalFiringRate g c p)) hsi hcfl

/-- Positivity preservation for the $v$-FI scheme: any solution of `IsVFIStep` is nonnegative
whenever the explicit $w$-step Godunov update is nonnegative on active cells. -/
theorem isVFIStep_nonneg [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdt : 0 < g.dt)
    {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ} (hfi : IsVFIStep g c r p pNext)
    (hcfl : ∀ (i : Fin nv) (j : Fin (nw + 1)),
      0 ≤ p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc)) :
    ∀ (i : Fin (nv + 1)) (j : Fin (nw + 1)), 0 ≤ pNext i j := by
  rw [isVFIStep_iff] at hfi
  exact isSchemeStep_nonneg hdv hdt heps ha r
    (sgNodeWeights_pos g c (totalFiringRate g c pNext)) hfi hcfl

private lemma physWFlux_abs_bound {g : Grid nv nw} {c : NnlifCoeffs} {nbar : ℝ}
    {N : Fin (nw + 1) → ℝ} {p : Fin (nv + 1) → Fin (nw + 1) → ℝ} {i : Fin nv}
    {j : Fin (nw + 1)} {B : ℝ} (hB : |advectionCoeff g c nbar N j| ≤ B)
    (hp : 0 ≤ p i.castSucc j) :
    -B * p i.castSucc j ≤ physWFlux g c nbar N p i j ∧
      physWFlux g c nbar N p i j ≤ B * p i.castSucc j := by
  rw [physWFlux_def]
  have habs := abs_le.mp hB
  exact ⟨by nlinarith [habs.1, hp], by nlinarith [habs.2, hp]⟩

/-- **Explicit $w$-wise CFL sufficiency**: if $p_{i, j} \ge 0$, every $w$-advection velocity
$|\overline{N} N_j K(w_j) - w_j| \le B$, and $2 B \Delta t / \Delta w \le 1$, then the explicit
$w$-step Godunov update is nonnegative for every active cell `(i, j)`. -/
theorem wCFL_sufficient_of_bound {g : Grid nv nw} (hdt : 0 ≤ g.dt) (hdw : 0 < g.dw)
    {c : NnlifCoeffs} {nbar : ℝ} {N : Fin (nw + 1) → ℝ}
    {p : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hp : ∀ (i : Fin nv) (j : Fin (nw + 1)), 0 ≤ p i.castSucc j)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j : Fin (nw + 1), |advectionCoeff g c nbar N j| ≤ B)
    (hcfl : (g.dt / g.dw) * (2 * B) ≤ 1) (i : Fin nv) (j : Fin (nw + 1)) :
    0 ≤ p i.castSucc j - (g.dt / g.dw) *
      (godunovWFlux g c nbar N p i j.succ - godunovWFlux g c nbar N p i j.castSucc) := by
  have hupper : godunovWFlux g c nbar N p i j.succ ≤ B * p i.castSucc j := by
    by_cases hlast : j.val = nw
    · have hj : j.succ = Fin.last (nw + 1) := Fin.ext (by simp [hlast])
      rw [hj, godunovWFlux_last]
      exact mul_nonneg hB0 (hp i j)
    · have hj_lt : j.val < nw := by omega
      let j' : Fin nw := ⟨j.val, hj_lt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have hsucc : j.succ = j'.castSucc.succ := Fin.ext rfl
      rw [hsucc, godunovWFlux_interior, hcast]
      have hLj : physWFlux g c nbar N p i j ≤ B * p i.castSucc j :=
        (physWFlux_abs_bound (hB j) (hp i j)).2
      have hRj : physWFlux g c nbar N p i j'.succ ≤ B * p i.castSucc j'.succ :=
        (physWFlux_abs_bound (hB j'.succ) (hp i j'.succ)).2
      by_cases hcmp : p i.castSucc j ≤ p i.castSucc j'.succ
      · rw [ite_eq_left hcmp]
        exact (min_le_left _ _).trans hLj
      · rw [ite_eq_right hcmp]
        have hR' : physWFlux g c nbar N p i j'.succ ≤ B * p i.castSucc j :=
          hRj.trans (mul_le_mul_of_nonneg_left (not_le.mp hcmp).le hB0)
        exact max_le hLj hR'
  have hlower : -B * p i.castSucc j ≤ godunovWFlux g c nbar N p i j.castSucc := by
    by_cases hz : j.val = 0
    · have hj : j.castSucc = 0 := Fin.ext (by simp [hz])
      rw [hj, godunovWFlux_zero]
      nlinarith [hB0, hp i j]
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hz
      let j' : Fin nw := ⟨j.val - 1, by omega⟩
      have hsucc : j'.succ = j := Fin.ext (by simp [j']; omega)
      have hcast : j.castSucc = j'.castSucc.succ := Fin.ext (by simp [j']; omega)
      rw [hcast, godunovWFlux_interior, hsucc]
      have hLj : -B * p i.castSucc j'.castSucc ≤ physWFlux g c nbar N p i j'.castSucc :=
        (physWFlux_abs_bound (hB j'.castSucc) (hp i j'.castSucc)).1
      have hRj : -B * p i.castSucc j ≤ physWFlux g c nbar N p i j :=
        (physWFlux_abs_bound (hB j) (hp i j)).1
      by_cases hcmp : p i.castSucc j'.castSucc ≤ p i.castSucc j
      · rw [ite_eq_left hcmp]
        have hL' : -B * p i.castSucc j ≤ physWFlux g c nbar N p i j'.castSucc :=
          (by nlinarith [hB0, hcmp] : -B * p i.castSucc j ≤ -B * p i.castSucc j'.castSucc).trans hLj
        exact le_min hL' hRj
      · rw [ite_eq_right hcmp]
        exact hRj.trans (le_max_right _ _)
  have hdiff : godunovWFlux g c nbar N p i j.succ - godunovWFlux g c nbar N p i j.castSucc ≤
      2 * B * p i.castSucc j := by
    linarith [hupper, hlower]
  have hratio : 0 ≤ g.dt / g.dw := div_nonneg hdt hdw.le
  have hstep : (g.dt / g.dw) *
      (godunovWFlux g c nbar N p i j.succ - godunovWFlux g c nbar N p i j.castSucc) ≤
      (g.dt / g.dw) * (2 * B * p i.castSucc j) :=
    mul_le_mul_of_nonneg_left hdiff hratio
  have hprod : (g.dt / g.dw) * (2 * B * p i.castSucc j) ≤ p i.castSucc j := by
    have hassoc : (g.dt / g.dw) * (2 * B * p i.castSucc j) =
        ((g.dt / g.dw) * (2 * B)) * p i.castSucc j := by ring
    rw [hassoc]
    calc ((g.dt / g.dw) * (2 * B)) * p i.castSucc j
        ≤ 1 * p i.castSucc j := mul_le_mul_of_nonneg_right hcfl (hp i j)
      _ = p i.castSucc j := one_mul _
  linarith [hstep, hprod]

/-- **Multi-step positivity invariance for the $v$-SI scheme**: if `p 0 ≥ 0`, every time step
satisfies `IsVSIStep` and the $w$-wise CFL bound `2 * B_m * dt / dw ≤ 1`, then `p m ≥ 0` for
every time layer `m : ℕ`. -/
theorem isVSIStep_seq_nonneg [NeZero nv] {g : Grid nv nw} (hdv : 0 < g.dv) (hdw : 0 < g.dw)
    (hdt : 0 < g.dt) {c : NnlifCoeffs} (heps : 0 < c.eps) (ha : 0 ≤ c.a) (r : Fin nv)
    {p : ℕ → Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hp0 : ∀ i j, 0 ≤ p 0 i j)
    (hseq : ∀ m : ℕ, IsVSIStep g c r (p m) (p (m + 1)))
    {B : ℕ → ℝ} (hB0 : ∀ m, 0 ≤ B m)
    (hB : ∀ m j, |advectionCoeff g c (totalFiringRate g c (p m)) (firingRate g c (p m)) j| ≤ B m)
    (hcfl : ∀ m, (g.dt / g.dw) * (2 * B m) ≤ 1) :
    ∀ m i j, 0 ≤ p m i j := by
  intro m
  induction m with
  | zero => exact hp0
  | succ m ih =>
    refine isVSIStep_nonneg hdv hdt heps ha r (hseq m) fun i j ↦ ?_
    rw [schemeGodunovWFlux_def, schemeGodunovWFlux_def]
    exact wCFL_sufficient_of_bound hdt.le hdw (fun i' j' ↦ ih i'.castSucc j')
      (hB0 m) (hB m) (hcfl m) i j

end TheoremTwo

end Papers.arxiv_2109_04667
