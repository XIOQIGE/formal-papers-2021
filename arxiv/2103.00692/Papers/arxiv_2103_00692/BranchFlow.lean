module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Ranjan Jha, Anamika Dubey,
   "Network-Level Optimization for Unbalanced Power Distribution System: Approximation and
   Relaxation", arXiv:2103.00692v1, https://arxiv.org/abs/2103.00692v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.PenaltyModel
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2103_00692.Network

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Exact Matrix BFM, Approximate Linear-Quadratic BFM, and CVR D-OPF

Formalizes Sections II-A, II-B, and III of Rahul Ranjan Jha and Anamika Dubey,
*Network-Level Optimization for Unbalanced Power Distribution System: Approximation and Relaxation*
(`arXiv:2103.00692v1`, 2021-02-28):

1. **Exact three-phase matrix branch flow model (Section II-A)**: lifted $6 \times 6$ Hermitian
   rank-1 PSD block matrix `liftedBranchMatrix`, matrix BFM system `IsExactMatrixBFM` (`(1)`–`(4)`),
   Ohm–Kirchhoff circuit equivalence (`isExactMatrixBFM_of_ohmKirchhoff`), exact polar identities,
   and the `36(n - 1)` branch scalar variable count (`matrixBFM_real_dim_per_branch`).
2. **Approximate per-phase linear-quadratic BFM and CVR D-OPF (Sections II-B and III)**: CVR load
   models (`cvrLoadP`, `cvrLoadQ`), affine active/reactive power balance and voltage-drop equations
   (`(5)`–`(7)`), quadratic power-current and cross-current gaps (`(8)`–`(9)`), substation active
   power objective (`(10)`), compact operational box bounds (`(13)`–`(16)`), `ContDiff ℝ 1`
   smoothness, and compactness of `nlpFeasibleSet`.

## Main declarations

- `Papers.arxiv_2103_00692.liftedBranchMatrix`,
  `Papers.arxiv_2103_00692.liftedBranchMatrix_posSemidef_and_rank_le_one`,
  `Papers.arxiv_2103_00692.IsOhmKirchhoffFlow`,
  `Papers.arxiv_2103_00692.IsExactMatrixBFM`,
  `Papers.arxiv_2103_00692.isExactMatrixBFM_of_ohmKirchhoff`,
  `Papers.arxiv_2103_00692.polar_diag_power_sq`,
  `Papers.arxiv_2103_00692.polar_diag_impedance_current`,
  `Papers.arxiv_2103_00692.polar_impedance_current_impedanceH_diag`.
- `Papers.arxiv_2103_00692.cvrLoadP`, `Papers.arxiv_2103_00692.cvrLoadQ`,
  `Papers.arxiv_2103_00692.activeBalanceResidual`,
  `Papers.arxiv_2103_00692.reactiveBalanceResidual`,
  `Papers.arxiv_2103_00692.voltageDropResidual`,
  `Papers.arxiv_2103_00692.branchPowerGap`,
  `Papers.arxiv_2103_00692.branchCrossGap`,
  `Papers.arxiv_2103_00692.cvrObjective`, `Papers.arxiv_2103_00692.cvrObjectiveCLM`,
  `Papers.arxiv_2103_00692.opfLower`, `Papers.arxiv_2103_00692.opfUpper`,
  `Papers.arxiv_2103_00692.IsOperationalFeasible`,
  `Papers.arxiv_2103_00692.IsLinearPowerFlowFeasible`,
  `Papers.arxiv_2103_00692.IsNLPFeasible`,
  `Papers.arxiv_2103_00692.isNLPFeasible_iff_operational`,
  `Papers.arxiv_2103_00692.nlpFeasibleSet`,
  `Papers.arxiv_2103_00692.isCompact_nlpFeasibleSet`.

## Source correspondence

Anchored to `main.tex`:
- Section II-A (Equations `(1)`–`(4)`, lines 147–185): `liftedBranchMatrix`,
  `IsExactMatrixBFM`, `IsOhmKirchhoffFlow`, `liftedBranchMatrix_posSemidef_and_rank_le_one`,
  `isExactMatrixBFM_of_ohmKirchhoff`.
- Section II-B (Equations `(5)`–`(9)`, lines 188–246): `activeBalanceResidual`,
  `reactiveBalanceResidual`, `voltageDropResidual`, `branchPowerGap`, `branchCrossGap`,
  `polar_diag_power_sq`, `matrixBFM_real_dim_per_branch`.
- Section III (Equations `(10)`–`(16)`, lines 248–280): `cvrObjective`, `cvrLoadP`,
  `cvrLoadQ`, `opfLower`, `opfUpper`, `IsOperationalFeasible`, `IsNLPFeasible`,
  `isNLPFeasible_iff_operational`, `nlpFeasibleSet`, `isCompact_nlpFeasibleSet`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_2103_00692/WitnessesAndErrata.lean` for
formal counterexamples regarding the bus index `s_{DG,i}` in equation `(2)` (line 158), the
`\sin(\delta_{ij}^{pq})` sign in `(5)`–`(6)` (lines 218–219), and `(z_{ij}^{pq})^2` as well as
the factor of `2` on ordered pairs `q_1 \ne q_2` in `(7)` (lines 223–224).
-/

@[expose] public section

open Filter Set Finset
open scoped Topology BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2103_00692

/-! ### 1. Exact Three-Phase Matrix Branch Flow Model (Section II-A) -/

section MatrixBFM

/-- Lifted $6 \times 6$ Hermitian block matrix `[[v_i, S_{ij}], [S_{ij}^H, l_{ij}]]` associated
with branch `(i, j)` in the matrix branch flow model. -/
def liftedBranchMatrix (vᵢ Sᵢⱼ lᵢⱼ : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks vᵢ Sᵢⱼ Sᵢⱼᴴ lᵢⱼ

lemma liftedBranchMatrix_def (vᵢ Sᵢⱼ lᵢⱼ : Matrix (Fin 3) (Fin 3) ℂ) :
    liftedBranchMatrix vᵢ Sᵢⱼ lᵢⱼ = Matrix.fromBlocks vᵢ Sᵢⱼ Sᵢⱼᴴ lᵢⱼ := rfl

/-- Outer product `[V_i; I_{ij}] [V_i; I_{ij}]^H` equals `liftedBranchMatrix` of the block outer
products `V_i V_i^H`, `V_i I_{ij}^H`, `I_{ij} I_{ij}^H`. -/
theorem liftedBranchMatrix_eq_outer {Vᵢ Iᵢⱼ : Fin 3 → ℂ} :
    liftedBranchMatrix (Matrix.vecMulVec Vᵢ (star Vᵢ)) (Matrix.vecMulVec Vᵢ (star Iᵢⱼ))
        (Matrix.vecMulVec Iᵢⱼ (star Iᵢⱼ)) =
      Matrix.vecMulVec (Sum.elim Vᵢ Iᵢⱼ) (star (Sum.elim Vᵢ Iᵢⱼ)) := by
  ext a b
  rcases a with p | p <;> rcases b with q | q <;>
    simp [liftedBranchMatrix_def, Matrix.vecMulVec_apply]

/-- Any matrix satisfying the rank-1 outer product relation is Hermitian positive semidefinite
(`Matrix.PosSemidef`) of rank at most `1`. -/
theorem liftedBranchMatrix_posSemidef_and_rank_le_one (Vᵢ Iᵢⱼ : Fin 3 → ℂ) :
    (Matrix.vecMulVec (Sum.elim Vᵢ Iᵢⱼ) (star (Sum.elim Vᵢ Iᵢⱼ))).PosSemidef ∧
      (Matrix.vecMulVec (Sum.elim Vᵢ Iᵢⱼ) (star (Sum.elim Vᵢ Iᵢⱼ))).rank ≤ 1 :=
  ⟨Matrix.posSemidef_vecMulVec_self_star (Sum.elim Vᵢ Iᵢⱼ),
   Matrix.rank_vecMulVec_le (Sum.elim Vᵢ Iᵢⱼ) (star (Sum.elim Vᵢ Iᵢⱼ))⟩

/-- Exact complex Ohm and Kirchhoff circuit equations for a three-phase radial distribution
network with bus voltages `Vbus`, branch currents `Ibranch`, complex nodal demands `sL`, and
complex DG generation `sDG`. -/
def IsOhmKirchhoffFlow {V : Type*} [Finite V] (net : RadialDistNetwork V)
    (Vbus : V → Fin 3 → ℂ) (Ibranch : Branch net → Fin 3 → ℂ)
    (sL sDG : V → Fin 3 → ℂ) : Prop :=
  (∀ e : Branch net,
    Vbus e.parent - Vbus e.child = (net.impedance e.parent e.child).mulVec (Ibranch e)) ∧
  (∀ e : Branch net, ∀ p : Fin 3,
    Vbus e.child p * star (Ibranch e p) - sL e.child p + sDG e.child p =
      ∑ e' ∈ outBranches net e.child, Vbus e.child p * star (Ibranch e' p))

/-- Exact matrix Branch Flow Model (BFM) equations `(1)`–`(4)` for lifted variables
`(v, S, l)` and complex nodal vectors `(Vbus, Ibranch)` on `net`, using receiving-bus DG
injection `sDG e.child` in `(2)` consistent with `(5)`–`(6)`. -/
def IsExactMatrixBFM {V : Type*} [Finite V] (net : RadialDistNetwork V)
    (Vbus : V → Fin 3 → ℂ) (Ibranch : Branch net → Fin 3 → ℂ)
    (v : V → Matrix (Fin 3) (Fin 3) ℂ) (S l : Branch net → Matrix (Fin 3) (Fin 3) ℂ)
    (sL sDG : V → Fin 3 → ℂ) : Prop :=
  (∀ e : Branch net,
    v e.parent = v e.child + (S e * Matrix.conjTranspose (net.impedance e.parent e.child) +
      net.impedance e.parent e.child * (S e)ᴴ) -
      net.impedance e.parent e.child * l e *
        Matrix.conjTranspose (net.impedance e.parent e.child)) ∧
  (∀ e : Branch net,
    Matrix.diag (S e - net.impedance e.parent e.child * l e) - sL e.child + sDG e.child =
      ∑ e' ∈ outBranches net e.child, Matrix.diag (S e')) ∧
  (∀ e : Branch net,
    liftedBranchMatrix (v e.parent) (S e) (l e) =
      Matrix.vecMulVec (Sum.elim (Vbus e.parent) (Ibranch e))
        (star (Sum.elim (Vbus e.parent) (Ibranch e)))) ∧
  (∀ e : Branch net,
    (liftedBranchMatrix (v e.parent) (S e) (l e)).PosSemidef ∧
      (liftedBranchMatrix (v e.parent) (S e) (l e)).rank ≤ 1)

private lemma mulVec_vecMulVec_star {n : Type*} [Fintype n] (Z : Matrix n n ℂ) (u w : n → ℂ) :
    Z * Matrix.vecMulVec u (star w) = Matrix.vecMulVec (Z.mulVec u) (star w) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma vecMulVec_star_mul_conjTranspose {n : Type*} [Fintype n] (Z : Matrix n n ℂ)
    (u w : n → ℂ) :
    Matrix.vecMulVec u (star w) * Matrix.conjTranspose Z =
      Matrix.vecMulVec u (star (Z.mulVec w)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Every physical Ohm–Kirchhoff complex power flow induces an exact solution of the matrix BFM
system `(1)`–`(4)` via `v_i = V_i V_i^H`, `S_{ij} = V_i I_{ij}^H`, `l_{ij} = I_{ij} I_{ij}^H`. -/
theorem isExactMatrixBFM_of_ohmKirchhoff {V : Type*} [Finite V] {net : RadialDistNetwork V}
    {Vbus : V → Fin 3 → ℂ} {Ibranch : Branch net → Fin 3 → ℂ} {sL sDG : V → Fin 3 → ℂ}
    (hflow : IsOhmKirchhoffFlow net Vbus Ibranch sL sDG) :
    let v : V → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ Matrix.vecMulVec (Vbus i) (star (Vbus i))
    let S : Branch net → Matrix (Fin 3) (Fin 3) ℂ := fun e ↦
      Matrix.vecMulVec (Vbus e.parent) (star (Ibranch e))
    let l : Branch net → Matrix (Fin 3) (Fin 3) ℂ := fun e ↦
      Matrix.vecMulVec (Ibranch e) (star (Ibranch e))
    IsExactMatrixBFM net Vbus Ibranch v S l sL sDG := by
  intro v S l
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun _ ↦ liftedBranchMatrix_eq_outer, fun e ↦ ?_⟩
  · have hohm :
        Vbus e.child = Vbus e.parent - (net.impedance e.parent e.child).mulVec (Ibranch e) :=
      eq_sub_of_add_eq' ((eq_add_of_sub_eq (hflow.1 e)).symm)
    set Z := net.impedance e.parent e.child
    set Vi := Vbus e.parent
    set Iij := Ibranch e
    have hvj : v e.child =
        Matrix.vecMulVec Vi (star Vi) - Matrix.vecMulVec Vi (star (Z.mulVec Iij)) -
          Matrix.vecMulVec (Z.mulVec Iij) (star Vi) +
          Matrix.vecMulVec (Z.mulVec Iij) (star (Z.mulVec Iij)) := by
      dsimp only [v]
      rw [hohm]
      ext p q
      simp only [Matrix.vecMulVec_apply, Pi.sub_apply, star_sub, Matrix.sub_apply, Matrix.add_apply]
      ring
    have hSzH : S e * Matrix.conjTranspose Z = Matrix.vecMulVec Vi (star (Z.mulVec Iij)) := by
      dsimp only [S]; exact vecMulVec_star_mul_conjTranspose Z Vi Iij
    have hZSH : Z * (S e)ᴴ = Matrix.vecMulVec (Z.mulVec Iij) (star Vi) := by
      dsimp only [S]
      have hSH : (Matrix.vecMulVec Vi (star Iij))ᴴ = Matrix.vecMulVec Iij (star Vi) := by
        ext p q; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [hSH]
      exact mulVec_vecMulVec_star Z Iij Vi
    have hZlZH : Z * l e * Matrix.conjTranspose Z =
        Matrix.vecMulVec (Z.mulVec Iij) (star (Z.mulVec Iij)) := by
      dsimp only [l]
      rw [mulVec_vecMulVec_star Z Iij Iij, vecMulVec_star_mul_conjTranspose Z (Z.mulVec Iij) Iij]
    rw [hvj, hSzH, hZSH, hZlZH]
    ext p q
    simp only [v, Matrix.add_apply, Matrix.sub_apply]
    ring
  · ext p
    have hSZ : (S e - net.impedance e.parent e.child * l e).diag p =
        Vbus e.child p * star (Ibranch e p) := by
      have hohm : Vbus e.child =
          Vbus e.parent - (net.impedance e.parent e.child).mulVec (Ibranch e) :=
        eq_sub_of_add_eq' ((eq_add_of_sub_eq (hflow.1 e)).symm)
      have hZl : net.impedance e.parent e.child * l e =
          Matrix.vecMulVec ((net.impedance e.parent e.child).mulVec (Ibranch e))
            (star (Ibranch e)) :=
        mulVec_vecMulVec_star (net.impedance e.parent e.child) (Ibranch e) (Ibranch e)
      simp only [Matrix.diag_apply, Matrix.sub_apply, S, hZl, Matrix.vecMulVec_apply,
        Pi.star_apply]
      rw [hohm, Pi.sub_apply]
      ring
    have hsum : (∑ e' ∈ outBranches net e.child, (S e').diag) p =
        ∑ e' ∈ outBranches net e.child, Vbus e.child p * star (Ibranch e' p) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have hep : e'.parent = e.child := mem_outBranches_iff.mp he'
      dsimp only [Branch.parent_def] at hep
      simp [S, Matrix.diag_apply, Matrix.vecMulVec_apply, hep]
    simp only [Pi.add_apply, Pi.sub_apply, hSZ, hsum]
    exact hflow.2 e p
  · rw [liftedBranchMatrix_eq_outer]
    exact liftedBranchMatrix_posSemidef_and_rank_le_one (Vbus e.parent) (Ibranch e)

/-- Polar identity for diagonal apparent power: `Re(S_{ij}^{pp})^2 + Im(S_{ij}^{pp})^2 =
|V_i^p|^2 |I_{ij}^p|^2`. -/
theorem polar_diag_power_sq (vMag iMag θ δ : ℝ) :
    let Vp : ℂ := (vMag : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let Ip : ℂ := (iMag : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)
    let Spp : ℂ := Vp * star Ip
    Spp.re ^ 2 + Spp.im ^ 2 = vMag ^ 2 * iMag ^ 2 := by
  intro Vp Ip Spp
  have hnorm : Complex.normSq Spp = Complex.normSq Vp * Complex.normSq Ip := by
    dsimp [Spp]
    rw [← Complex.star_def, map_mul Complex.normSq Vp (star Ip), Complex.star_def,
      Complex.normSq_conj]
  have hV : Complex.normSq Vp = vMag ^ 2 := by
    dsimp [Vp]
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hI : Complex.normSq Ip = iMag ^ 2 := by
    dsimp [Ip]
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hS : Complex.normSq Spp = Spp.re ^ 2 + Spp.im ^ 2 := by
    rw [Complex.normSq_apply, sq, sq]
  rw [← hS, hnorm, hV, hI]

/-- Exact real and imaginary parts of `z_{ij}^{pq} * (I_{ij}^q * star (I_{ij}^p))` in terms of
`δ_{ij}^{pq} = δ_{ij}^p - δ_{ij}^q` and `l_{ij}^{pq} = |I_{ij}^p| |I_{ij}^q|`. -/
theorem polar_diag_impedance_current (r x iMagP iMagQ δp δq : ℝ) :
    let z : ℂ := ⟨r, x⟩
    let Ip : ℂ := (iMagP : ℂ) * Complex.exp ((δp : ℂ) * Complex.I)
    let Iq : ℂ := (iMagQ : ℂ) * Complex.exp ((δq : ℂ) * Complex.I)
    let δpq : ℝ := δp - δq
    let lpq : ℝ := iMagP * iMagQ
    (z * (Iq * star Ip)).re = lpq * (r * Real.cos δpq + x * Real.sin δpq) ∧
      (z * (Iq * star Ip)).im = lpq * (x * Real.cos δpq - r * Real.sin δpq) := by
  intro z Ip Iq δpq lpq
  have hconj : star (Complex.exp ((δp : ℂ) * Complex.I)) =
      Complex.exp (((-δp : ℝ) : ℂ) * Complex.I) := by
    change starRingEnd ℂ (Complex.exp ((δp : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      Complex.ofReal_neg, neg_mul]
  have hexp : Iq * star Ip =
      (lpq : ℂ) * Complex.exp (((-δpq : ℝ) : ℂ) * Complex.I) := by
    dsimp [Ip, Iq, lpq, δpq]
    rw [← Complex.star_def, star_mul, mul_comm (star (Complex.exp ((δp : ℂ) * Complex.I))) _,
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hconj]
    have hexp_mul : Complex.exp ((δq : ℂ) * Complex.I) *
        Complex.exp (((-δp : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(δp - δq) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (iMagQ : ℂ) * Complex.exp ((δq : ℂ) * Complex.I) *
          ((iMagP : ℂ) * Complex.exp (((-δp : ℝ) : ℂ) * Complex.I))
          = ((iMagP * iMagQ : ℝ) : ℂ) * (Complex.exp ((δq : ℂ) * Complex.I) *
              Complex.exp (((-δp : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = ((iMagP * iMagQ : ℝ) : ℂ) * Complex.exp (((-(δp - δq) : ℝ) : ℂ) * Complex.I) := by
          rw [hexp_mul]
  rw [hexp]
  have hcis : Complex.exp (((-δpq : ℝ) : ℂ) * Complex.I) =
      (Real.cos δpq : ℂ) - (Real.sin δpq : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hcis]
  constructor <;> simp [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- Exact reality of `z_{ij}^{pq} * l_{ij}^{qq} * (z_{ij}^{pq})^*` in
`(z_{ij} l_{ij} z_{ij}^H)_{pp}`: it equals `|z_{ij}^{pq}|^2 l_{ij}^{qq}`. -/
theorem polar_impedance_current_impedanceH_diag (z : ℂ) (lqq : ℝ) :
    z * (lqq : ℂ) * star z = ((Complex.normSq z * lqq : ℝ) : ℂ) := by
  have hmul : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  calc
    z * (lqq : ℂ) * star z = (z * star z) * (lqq : ℂ) := by ring
    _ = (Complex.normSq z : ℂ) * (lqq : ℂ) := by rw [hmul]
    _ = ((Complex.normSq z * lqq : ℝ) : ℂ) := by push_cast; ring

/-- Real scalar dimension count of the matrix BFM `(v_i, S_{ij}, l_{ij})` across all branches
`e : Branch net`: each $3 \times 3$ Hermitian matrix `v_i` or `l_{ij}` has `3 + 3 × 2 = 9` real
degrees of freedom and each $3 \times 3$ complex matrix `S_{ij}` has `3 × 3 × 2 = 18` real degrees
of freedom, totaling `36 * (Fintype.card V - 1)` real scalar variables. -/
theorem matrixBFM_real_dim_per_branch {V : Type*} [Fintype V] (net : RadialDistNetwork V) :
    Fintype.card (Branch net ×
      ((Fin 3 ⊕ {pq : Fin 3 × Fin 3 // pq.1 < pq.2} × Fin 2) ⊕
        (Fin 3 × Fin 3 × Fin 2) ⊕
        (Fin 3 ⊕ {pq : Fin 3 × Fin 3 // pq.1 < pq.2} × Fin 2))) =
      36 * (Fintype.card V - 1) := by
  have hpair : Fintype.card {pq : Fin 3 × Fin 3 // pq.1 < pq.2} = 3 := by decide
  rw [Fintype.card_prod, card_branch_eq_card_sub_one net]
  simp [Fintype.card_sum, Fintype.card_prod, hpair]
  ring

end MatrixBFM

/-! ### 2. Per-Phase Linear-Quadratic BFM and CVR D-OPF Formulation (Sections II-B and III) -/

section PerPhaseDOPF

variable {V : Type*} (net : RadialDistNetwork V)

/-- CVR voltage-dependent active power load
`p_{L,i}^p = p_{i,0}^p + CVR_p (p_{i,0}^p / 2)(v - 1)`. -/
noncomputable def cvrLoadP (i : V) (p : Fin 3) (v : ℝ) : ℝ :=
  net.pLoadNominal i p + net.cvrP * (net.pLoadNominal i p / 2) * (v - 1)

lemma cvrLoadP_def (i : V) (p : Fin 3) (v : ℝ) :
    cvrLoadP net i p v =
      net.pLoadNominal i p + net.cvrP * (net.pLoadNominal i p / 2) * (v - 1) := rfl

/-- CVR voltage-dependent reactive power load
`q_{L,i}^p = q_{i,0}^p + CVR_q (q_{i,0}^p / 2)(v - 1)`. -/
noncomputable def cvrLoadQ (i : V) (p : Fin 3) (v : ℝ) : ℝ :=
  net.qLoadNominal i p + net.cvrQ * (net.qLoadNominal i p / 2) * (v - 1)

lemma cvrLoadQ_def (i : V) (p : Fin 3) (v : ℝ) :
    cvrLoadQ net i p v =
      net.qLoadNominal i p + net.cvrQ * (net.qLoadNominal i p / 2) * (v - 1) := rfl

/-- Residual of per-phase active power balance `(5)` at branch `e = (i, j)`, phase `p ∈ Φ_j`. -/
noncomputable def activeBalanceResidual [Finite V] (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) : ℝ :=
  let i := e.parent
  let j := e.child
  let _ := Classical.propDecidable
  PProj e p hp x -
    ∑ hq : {q : Fin 3 // q ∈ net.phases j},
      lCrossProj e p hq.1 hp hq.2 x *
        ((net.impedance i j p hq.1).re * Real.cos (net.currentAngleDiff i j p hq.1) +
          (net.impedance i j p hq.1).im * Real.sin (net.currentAngleDiff i j p hq.1)) -
    (∑ he' : {e' : Branch net // e' ∈ outBranches net j ∧ p ∈ net.phases e'.child},
      PProj he'.1 p he'.2.2 x) -
    cvrLoadP net j p (vProj j p hp x) + net.pDG j p

lemma activeBalanceResidual_def [Finite V] (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) :
    activeBalanceResidual net e p hp x =
      let i := e.parent
      let j := e.child
      let _ := Classical.propDecidable
      PProj e p hp x -
        ∑ hq : {q : Fin 3 // q ∈ net.phases j},
          lCrossProj e p hq.1 hp hq.2 x *
            ((net.impedance i j p hq.1).re * Real.cos (net.currentAngleDiff i j p hq.1) +
              (net.impedance i j p hq.1).im * Real.sin (net.currentAngleDiff i j p hq.1)) -
        (∑ he' : {e' : Branch net // e' ∈ outBranches net j ∧ p ∈ net.phases e'.child},
          PProj he'.1 p he'.2.2 x) -
        cvrLoadP net j p (vProj j p hp x) + net.pDG j p := rfl

/-- Residual of per-phase reactive power balance `(6)` at branch `e = (i, j)`, phase `p ∈ Φ_j`. -/
noncomputable def reactiveBalanceResidual [Finite V] (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) : ℝ :=
  let i := e.parent
  let j := e.child
  let _ := Classical.propDecidable
  QProj e p hp x -
    ∑ hq : {q : Fin 3 // q ∈ net.phases j},
      lCrossProj e p hq.1 hp hq.2 x *
        ((net.impedance i j p hq.1).im * Real.cos (net.currentAngleDiff i j p hq.1) -
          (net.impedance i j p hq.1).re * Real.sin (net.currentAngleDiff i j p hq.1)) -
    (∑ he' : {e' : Branch net // e' ∈ outBranches net j ∧ p ∈ net.phases e'.child},
      QProj he'.1 p he'.2.2 x) -
    cvrLoadQ net j p (vProj j p hp x) + qDGProj j p hp x

lemma reactiveBalanceResidual_def [Finite V] (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) :
    reactiveBalanceResidual net e p hp x =
      let i := e.parent
      let j := e.child
      let _ := Classical.propDecidable
      QProj e p hp x -
        ∑ hq : {q : Fin 3 // q ∈ net.phases j},
          lCrossProj e p hq.1 hp hq.2 x *
            ((net.impedance i j p hq.1).im * Real.cos (net.currentAngleDiff i j p hq.1) -
              (net.impedance i j p hq.1).re * Real.sin (net.currentAngleDiff i j p hq.1)) -
        (∑ he' : {e' : Branch net // e' ∈ outBranches net j ∧ p ∈ net.phases e'.child},
          QProj he'.1 p he'.2.2 x) -
        cvrLoadQ net j p (vProj j p hp x) + qDGProj j p hp x := rfl

/-- Residual of per-phase voltage drop `(7)` at branch `e = (i, j)`, phase `p ∈ Φ_j`. -/
noncomputable def voltageDropResidual (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) : ℝ :=
  let i := e.parent
  let j := e.child
  let hp_parent : p ∈ net.phases i := net.phases_mono e.adj hp
  vProj i p hp_parent x - vProj j p hp x -
    (∑ hq : {q : Fin 3 // q ∈ net.phases j},
      2 * (flowReCLM e p hq.1 hq.2 x * (net.impedance i j p hq.1).re +
        flowImCLM e p hq.1 hq.2 x * (net.impedance i j p hq.1).im)) +
    (∑ hq : {q : Fin 3 // q ∈ net.phases j},
      Complex.normSq (net.impedance i j p hq.1) * lDiagProj e hq.1 hq.2 x) +
    (∑ hq₁ : {q₁ : Fin 3 // q₁ ∈ net.phases j},
      ∑ hq₂ : {q₂ : Fin 3 // q₂ ∈ net.phases j},
        if hq₁.1 = hq₂.1 then 0 else
          lCrossProj e hq₁.1 hq₂.1 hq₁.2 hq₂.2 x *
            (net.impedance i j p hq₁.1 *
              Complex.exp (((net.currentAngleDiff i j hq₁.1 hq₂.1 : ℝ) : ℂ) * Complex.I) *
              star (net.impedance i j p hq₂.1)).re)

lemma voltageDropResidual_def (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) :
    voltageDropResidual net e p hp x =
      let i := e.parent
      let j := e.child
      let hp_parent : p ∈ net.phases i := net.phases_mono e.adj hp
      vProj i p hp_parent x - vProj j p hp x -
        (∑ hq : {q : Fin 3 // q ∈ net.phases j},
          2 * (flowReCLM e p hq.1 hq.2 x * (net.impedance i j p hq.1).re +
            flowImCLM e p hq.1 hq.2 x * (net.impedance i j p hq.1).im)) +
        (∑ hq : {q : Fin 3 // q ∈ net.phases j},
          Complex.normSq (net.impedance i j p hq.1) * lDiagProj e hq.1 hq.2 x) +
        (∑ hq₁ : {q₁ : Fin 3 // q₁ ∈ net.phases j},
          ∑ hq₂ : {q₂ : Fin 3 // q₂ ∈ net.phases j},
            if hq₁.1 = hq₂.1 then 0 else
              lCrossProj e hq₁.1 hq₂.1 hq₁.2 hq₂.2 x *
                (net.impedance i j p hq₁.1 *
                  Complex.exp (((net.currentAngleDiff i j hq₁.1 hq₂.1 : ℝ) : ℂ) * Complex.I) *
                  star (net.impedance i j p hq₂.1)).re) := rfl

/-- Quadratic power-current feasibility gap `e_{ij}^{pp}(x) = (P_{ij}^{pp})^2 + (Q_{ij}^{pp})^2 -
v_i^p l_{ij}^{pp}` from `(8)` and `(26)`. -/
noncomputable def branchPowerGap (e : Branch net) (p : Fin 3)
    (hp : p ∈ net.phases e.child) (x : DistOPFVec net) : ℝ :=
  (PProj e p hp x) ^ 2 + (QProj e p hp x) ^ 2 -
    vProj e.parent p (net.phases_mono e.adj hp) x * lDiagProj e p hp x

lemma branchPowerGap_def (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    (x : DistOPFVec net) :
    branchPowerGap net e p hp x =
      (PProj e p hp x) ^ 2 + (QProj e p hp x) ^ 2 -
        vProj e.parent p (net.phases_mono e.adj hp) x * lDiagProj e p hp x := rfl

/-- Quadratic off-diagonal current feasibility gap `e_{ij}^{pq}(x) = (l_{ij}^{pq})^2 -
l_{ij}^{pp} l_{ij}^{qq}` from `(9)` and `(27)`. -/
noncomputable def branchCrossGap (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) (x : DistOPFVec net) : ℝ :=
  (lCrossProj e p q hp hq x) ^ 2 - lDiagProj e p hp x * lDiagProj e q hq x

lemma branchCrossGap_def (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) (x : DistOPFVec net) :
    branchCrossGap net e p q hp hq x =
      (lCrossProj e p q hp hq x) ^ 2 - lDiagProj e p hp x * lDiagProj e q hq x := rfl

/-- Substation active power consumption objective `(10)`: `∑_{p ∈ Φ_j, s → j} P_{sj}^{pp}`. -/
noncomputable def cvrObjective [Finite V] (x : DistOPFVec net) : ℝ :=
  ∑ he : {e : Branch net // e ∈ substationBranches net},
    ∑ hp : {p : Fin 3 // p ∈ net.phases he.1.child},
      PProj he.1 hp.1 hp.2 x

lemma cvrObjective_def [Finite V] (x : DistOPFVec net) :
    cvrObjective net x =
      ∑ he : {e : Branch net // e ∈ substationBranches net},
        ∑ hp : {p : Fin 3 // p ∈ net.phases he.1.child},
          PProj he.1 hp.1 hp.2 x := rfl

/-- Continuous linear map realizing `cvrObjective net`. -/
noncomputable def cvrObjectiveCLM [Finite V] : DistOPFVec net →L[ℝ] ℝ :=
  ∑ he : {e : Branch net // e ∈ substationBranches net},
    ∑ hp : {p : Fin 3 // p ∈ net.phases he.1.child},
      PProj he.1 hp.1 hp.2

lemma cvrObjective_eq_clm [Finite V] (x : DistOPFVec net) :
    cvrObjective net x = cvrObjectiveCLM net x := by
  simp [cvrObjective_def, cvrObjectiveCLM]

/-- Lower box bounds `l` for `DistOPFIdx net` encoding `(13)`–`(16)` and current nonnegativity. -/
noncomputable def opfLower : DistOPFIdx net → ℝ
  | .qDG i p _ => -Real.sqrt ((net.sDGRated i p) ^ 2 - (net.pDG i p) ^ 2)
  | .v _ _ _ => net.vMin ^ 2
  | .P e _ _ => -(net.vMax * net.iRated e.parent e.child)
  | .Q e _ _ => -(net.vMax * net.iRated e.parent e.child)
  | .lDiag _ _ _ => 0
  | .lCross _ _ _ _ _ _ => 0

@[simp] lemma opfLower_qDG (i : V) (p : Fin 3) (hp : p ∈ net.phases i) :
    opfLower net (.qDG i p hp) = -Real.sqrt ((net.sDGRated i p) ^ 2 - (net.pDG i p) ^ 2) := rfl

@[simp] lemma opfLower_v (i : V) (p : Fin 3) (hp : p ∈ net.phases i) :
    opfLower net (.v i p hp) = net.vMin ^ 2 := rfl

@[simp] lemma opfLower_P (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    opfLower net (.P e p hp) = -(net.vMax * net.iRated e.parent e.child) := rfl

@[simp] lemma opfLower_Q (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    opfLower net (.Q e p hp) = -(net.vMax * net.iRated e.parent e.child) := rfl

@[simp] lemma opfLower_lDiag (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    opfLower net (.lDiag e p hp) = 0 := rfl

@[simp] lemma opfLower_lCross (e : Branch net) (p q : Fin 3) (hpq : p < q)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) :
    opfLower net (.lCross e p q hpq hp hq) = 0 := rfl

/-- Upper box bounds `u` for `DistOPFIdx net` encoding `(13)`–`(16)` and implied flow bounds. -/
noncomputable def opfUpper : DistOPFIdx net → ℝ
  | .qDG i p _ => Real.sqrt ((net.sDGRated i p) ^ 2 - (net.pDG i p) ^ 2)
  | .v _ _ _ => net.vMax ^ 2
  | .P e _ _ => net.vMax * net.iRated e.parent e.child
  | .Q e _ _ => net.vMax * net.iRated e.parent e.child
  | .lDiag e _ _ => (net.iRated e.parent e.child) ^ 2
  | .lCross e _ _ _ _ _ => (net.iRated e.parent e.child) ^ 2

@[simp] lemma opfUpper_qDG (i : V) (p : Fin 3) (hp : p ∈ net.phases i) :
    opfUpper net (.qDG i p hp) = Real.sqrt ((net.sDGRated i p) ^ 2 - (net.pDG i p) ^ 2) := rfl

@[simp] lemma opfUpper_v (i : V) (p : Fin 3) (hp : p ∈ net.phases i) :
    opfUpper net (.v i p hp) = net.vMax ^ 2 := rfl

@[simp] lemma opfUpper_P (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    opfUpper net (.P e p hp) = net.vMax * net.iRated e.parent e.child := rfl

@[simp] lemma opfUpper_Q (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    opfUpper net (.Q e p hp) = net.vMax * net.iRated e.parent e.child := rfl

@[simp] lemma opfUpper_lDiag (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    opfUpper net (.lDiag e p hp) = (net.iRated e.parent e.child) ^ 2 := rfl

@[simp] lemma opfUpper_lCross (e : Branch net) (p q : Fin 3) (hpq : p < q)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) :
    opfUpper net (.lCross e p q hpq hp hq) = (net.iRated e.parent e.child) ^ 2 := rfl

@[simp] lemma opfLower_le_opfUpper (idx : DistOPFIdx net) :
    opfLower net idx ≤ opfUpper net idx := by
  cases idx with
  | qDG i p _ =>
    simp only [opfLower_qDG, opfUpper_qDG]
    linarith [Real.sqrt_nonneg ((net.sDGRated i p) ^ 2 - (net.pDG i p) ^ 2)]
  | v _ _ _ =>
    simp only [opfLower_v, opfUpper_v]
    exact (sq_le_sq₀ net.vMin_pos.le (net.vMin_pos.le.trans net.vMin_le_vMax)).mpr net.vMin_le_vMax
  | P e _ _ =>
    simp only [opfLower_P, opfUpper_P]
    have hnn : 0 ≤ net.vMax * net.iRated e.parent e.child :=
      mul_nonneg (net.vMin_pos.le.trans net.vMin_le_vMax) (net.iRated_nonneg _ _)
    linarith
  | Q e _ _ =>
    simp only [opfLower_Q, opfUpper_Q]
    have hnn : 0 ≤ net.vMax * net.iRated e.parent e.child :=
      mul_nonneg (net.vMin_pos.le.trans net.vMin_le_vMax) (net.iRated_nonneg _ _)
    linarith
  | lDiag e _ _ =>
    simp only [opfLower_lDiag, opfUpper_lDiag]
    exact sq_nonneg _
  | lCross e _ _ _ _ _ =>
    simp only [opfLower_lCross, opfUpper_lCross]
    exact sq_nonneg _

theorem v_pos_of_mem_feasibleBox {x : DistOPFVec net}
    (hx : x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net))
    (i : V) (p : Fin 3) (hp : p ∈ net.phases i) : 0 < vProj i p hp x := by
  have hv := (hx (.v i p hp)).1
  simp only [opfLower_v] at hv
  exact lt_of_lt_of_le (sq_pos_of_pos net.vMin_pos) hv

theorem lDiag_nonneg_of_mem_feasibleBox {x : DistOPFVec net}
    (hx : x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net))
    (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) : 0 ≤ lDiagProj e p hp x :=
  (hx (.lDiag e p hp)).1

theorem lCross_nonneg_of_mem_feasibleBox {x : DistOPFVec net}
    (hx : x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net))
    (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) :
    0 ≤ lCrossProj e p q hp hq x := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rw [lCrossProj_apply_lt e hpq hp hq]; exact (hx (.lCross e p q hpq hp hq)).1
  · rw [lCrossProj_self]; exact lDiag_nonneg_of_mem_feasibleBox net hx e p hp
  · rw [lCrossProj_symm, lCrossProj_apply_lt e hqp hq hp]
    exact (hx (.lCross e q p hqp hq hp)).1

/-- Operational limit constraints `(13)`–`(16)` plus nonnegativity of squared current variables. -/
def IsOperationalFeasible (x : DistOPFVec net) : Prop :=
  (∀ (i : V) (p : Fin 3) (hp : p ∈ net.phases i),
    -Real.sqrt ((net.sDGRated i p) ^ 2 - (net.pDG i p) ^ 2) ≤ qDGProj i p hp x ∧
      qDGProj i p hp x ≤ Real.sqrt ((net.sDGRated i p) ^ 2 - (net.pDG i p) ^ 2)) ∧
  (∀ (i : V) (p : Fin 3) (hp : p ∈ net.phases i),
    net.vMin ^ 2 ≤ vProj i p hp x ∧ vProj i p hp x ≤ net.vMax ^ 2) ∧
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    0 ≤ lDiagProj e p hp x ∧ lDiagProj e p hp x ≤ (net.iRated e.parent e.child) ^ 2) ∧
  (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
    0 ≤ lCrossProj e p q hp hq x)

theorem isOperationalFeasible_of_mem_feasibleBox {x : DistOPFVec net}
    (hx : x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net)) :
    IsOperationalFeasible net x :=
  ⟨fun i p hp ↦ hx (.qDG i p hp), fun i p hp ↦ hx (.v i p hp),
   fun e p hp ↦ hx (.lDiag e p hp),
   fun e p q hp hq ↦ lCross_nonneg_of_mem_feasibleBox net hx e p q hp hq⟩

theorem mem_feasibleBox_of_operational_of_cone {x : DistOPFVec net}
    (hop : IsOperationalFeasible net x)
    (hcone1 : ∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
      branchPowerGap net e p hp x ≤ 0)
    (hcone2 : ∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child)
      (hq : q ∈ net.phases e.child), branchCrossGap net e p q hp hq x ≤ 0) :
    x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net) := by
  intro idx
  cases idx with
  | qDG i p hp => exact hop.1 i p hp
  | v i p hp => exact hop.2.1 i p hp
  | P e p hp =>
    have hgap := hcone1 e p hp
    rw [branchPowerGap_def] at hgap
    have hv := (hop.2.1 e.parent p (net.phases_mono e.adj hp)).2
    have hl0 := (hop.2.2.1 e p hp).1
    have hl := (hop.2.2.1 e p hp).2
    have hvmax0 : 0 ≤ net.vMax := net.vMin_pos.le.trans net.vMin_le_vMax
    have hprod : vProj e.parent p (net.phases_mono e.adj hp) x * lDiagProj e p hp x ≤
        (net.vMax * net.iRated e.parent e.child) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul hv hl hl0 (sq_nonneg _)
    have hPsq : (PProj e p hp x) ^ 2 ≤ (net.vMax * net.iRated e.parent e.child) ^ 2 := by
      linarith [sq_nonneg (QProj e p hp x)]
    have habs : |PProj e p hp x| ≤ net.vMax * net.iRated e.parent e.child :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hvmax0 (net.iRated_nonneg _ _))).mp
        (by simpa [sq_abs] using hPsq)
    exact abs_le.mp habs
  | Q e p hp =>
    have hgap := hcone1 e p hp
    rw [branchPowerGap_def] at hgap
    have hv := (hop.2.1 e.parent p (net.phases_mono e.adj hp)).2
    have hl0 := (hop.2.2.1 e p hp).1
    have hl := (hop.2.2.1 e p hp).2
    have hvmax0 : 0 ≤ net.vMax := net.vMin_pos.le.trans net.vMin_le_vMax
    have hprod : vProj e.parent p (net.phases_mono e.adj hp) x * lDiagProj e p hp x ≤
        (net.vMax * net.iRated e.parent e.child) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul hv hl hl0 (sq_nonneg _)
    have hQsq : (QProj e p hp x) ^ 2 ≤ (net.vMax * net.iRated e.parent e.child) ^ 2 := by
      linarith [sq_nonneg (PProj e p hp x)]
    have habs : |QProj e p hp x| ≤ net.vMax * net.iRated e.parent e.child :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hvmax0 (net.iRated_nonneg _ _))).mp
        (by simpa [sq_abs] using hQsq)
    exact abs_le.mp habs
  | lDiag e p hp => exact hop.2.2.1 e p hp
  | lCross e p q hpq hp hq =>
    have h0 := hop.2.2.2 e p q hp hq
    rw [lCrossProj_apply_lt e hpq hp hq] at h0
    have hgap := hcone2 e p q hp hq
    rw [branchCrossGap_def, lCrossProj_apply_lt e hpq hp hq] at hgap
    have hlp := (hop.2.2.1 e p hp).2
    have hlq0 := (hop.2.2.1 e q hq).1
    have hlq := (hop.2.2.1 e q hq).2
    have hprod : lDiagProj e p hp x * lDiagProj e q hq x ≤
        ((net.iRated e.parent e.child) ^ 2) ^ 2 := by
      rw [sq]; exact mul_le_mul hlp hlq hlq0 (sq_nonneg _)
    have hsq : (x (.lCross e p q hpq hp hq)) ^ 2 ≤ ((net.iRated e.parent e.child) ^ 2) ^ 2 := by
      linarith
    exact ⟨h0, (sq_le_sq₀ h0 (sq_nonneg _)).mp hsq⟩

/-- Linear power flow equations `(5)`–`(7)` with CVR loads `(11)`–`(12)`. -/
def IsLinearPowerFlowFeasible [Finite V] (x : DistOPFVec net) : Prop :=
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    activeBalanceResidual net e p hp x = 0) ∧
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    reactiveBalanceResidual net e p hp x = 0) ∧
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    voltageDropResidual net e p hp x = 0)

@[simp] lemma isLinearPowerFlowFeasible_iff [Finite V] (x : DistOPFVec net) :
    IsLinearPowerFlowFeasible net x ↔
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        activeBalanceResidual net e p hp x = 0) ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        reactiveBalanceResidual net e p hp x = 0) ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        voltageDropResidual net e p hp x = 0) := .rfl

/-- Full NLP feasibility for the three-phase CVR D-OPF problem `(5)`–`(16)`. -/
def IsNLPFeasible [Finite V] (x : DistOPFVec net) : Prop :=
  IsLinearPowerFlowFeasible net x ∧
  (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
    branchPowerGap net e p hp x = 0) ∧
  (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
    branchCrossGap net e p q hp hq x = 0) ∧
  x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net)

@[simp] lemma isNLPFeasible_iff [Finite V] (x : DistOPFVec net) :
    IsNLPFeasible net x ↔
      IsLinearPowerFlowFeasible net x ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        branchPowerGap net e p hp x = 0) ∧
      (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
        branchCrossGap net e p q hp hq x = 0) ∧
      x ∈ Optimization.feasibleBox (opfLower net) (opfUpper net) := .rfl

theorem isNLPFeasible_iff_operational [Finite V] (x : DistOPFVec net) :
    IsNLPFeasible net x ↔
      IsLinearPowerFlowFeasible net x ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        branchPowerGap net e p hp x = 0) ∧
      (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child)
        (hq : q ∈ net.phases e.child), branchCrossGap net e p q hp hq x = 0) ∧
      IsOperationalFeasible net x :=
  ⟨fun ⟨hlpf, hg1, hg2, hbox⟩ ↦ ⟨hlpf, hg1, hg2, isOperationalFeasible_of_mem_feasibleBox net hbox⟩,
   fun ⟨hlpf, hg1, hg2, hop⟩ ↦ ⟨hlpf, hg1, hg2, mem_feasibleBox_of_operational_of_cone net hop
     (fun e p hp ↦ (hg1 e p hp).le) (fun e p q hp hq ↦ (hg2 e p q hp hq).le)⟩⟩

/-- Set of all NLP-feasible points in `DistOPFVec net`. -/
def nlpFeasibleSet [Finite V] : Set (DistOPFVec net) := {x | IsNLPFeasible net x}

@[simp, grind =] lemma mem_nlpFeasibleSet_iff [Finite V] {x : DistOPFVec net} :
    x ∈ nlpFeasibleSet net ↔ IsNLPFeasible net x := .rfl

/-! ### 3. Smoothness (`ContDiff ℝ 1`) and Compactness of the NLP Feasible Set -/

theorem contDiff_cvrObjective [Finite V] :
    ContDiff ℝ 1 (cvrObjective net) := by
  rw [show cvrObjective net = fun x ↦ cvrObjectiveCLM net x by
    ext x; exact cvrObjective_eq_clm net x]
  exact (cvrObjectiveCLM net).contDiff

theorem contDiff_activeBalanceResidual [Finite V]
    (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    ContDiff ℝ 1 (activeBalanceResidual net e p hp) := by
  unfold activeBalanceResidual cvrLoadP
  fun_prop

theorem contDiff_reactiveBalanceResidual [Finite V]
    (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    ContDiff ℝ 1 (reactiveBalanceResidual net e p hp) := by
  unfold reactiveBalanceResidual cvrLoadQ
  fun_prop

/-- Continuous linear functional representing `voltageDropResidual`. -/
noncomputable def voltageDropCLM (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    DistOPFVec net →L[ℝ] ℝ :=
  let i := e.parent
  let j := e.child
  let hp_parent : p ∈ net.phases i := net.phases_mono e.adj hp
  vProj i p hp_parent - vProj j p hp -
    (∑ hq : {q : Fin 3 // q ∈ net.phases j},
      ((2 * (net.impedance i j p hq.1).re) • flowReCLM e p hq.1 hq.2 +
        (2 * (net.impedance i j p hq.1).im) • flowImCLM e p hq.1 hq.2)) +
    (∑ hq : {q : Fin 3 // q ∈ net.phases j},
      Complex.normSq (net.impedance i j p hq.1) • lDiagProj e hq.1 hq.2) +
    (∑ hq₁ : {q₁ : Fin 3 // q₁ ∈ net.phases j},
      ∑ hq₂ : {q₂ : Fin 3 // q₂ ∈ net.phases j},
        if hq₁.1 = hq₂.1 then 0 else
          (net.impedance i j p hq₁.1 *
            Complex.exp (((net.currentAngleDiff i j hq₁.1 hq₂.1 : ℝ) : ℂ) * Complex.I) *
            star (net.impedance i j p hq₂.1)).re •
              lCrossProj e hq₁.1 hq₂.1 hq₁.2 hq₂.2)

lemma voltageDropResidual_eq_clm (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    (x : DistOPFVec net) :
    voltageDropResidual net e p hp x = voltageDropCLM net e p hp x := by
  simp only [voltageDropResidual, voltageDropCLM, add_apply, sub_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun hq _ ↦ by ring
  · refine Finset.sum_congr rfl fun hq₁ _ ↦ Finset.sum_congr rfl fun hq₂ _ ↦ ?_
    by_cases h : hq₁.1 = hq₂.1 <;> simp [h, mul_comm]

theorem contDiff_voltageDropResidual [Finite V]
    (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    ContDiff ℝ 1 (voltageDropResidual net e p hp) := by
  rw [show voltageDropResidual net e p hp = fun x ↦ voltageDropCLM net e p hp x by
    ext x; exact voltageDropResidual_eq_clm net e p hp x]
  exact (voltageDropCLM net e p hp).contDiff

theorem contDiff_branchPowerGap [Finite V]
    (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    ContDiff ℝ 1 (branchPowerGap net e p hp) := by
  unfold branchPowerGap
  fun_prop

theorem contDiff_branchCrossGap [Finite V]
    (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) :
    ContDiff ℝ 1 (branchCrossGap net e p q hp hq) := by
  unfold branchCrossGap
  fun_prop

theorem isClosed_isLinearPowerFlowFeasible [Finite V] :
    IsClosed {x : DistOPFVec net | IsLinearPowerFlowFeasible net x} := by
  have heq : {x : DistOPFVec net | IsLinearPowerFlowFeasible net x} =
      (⋂ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        {x | activeBalanceResidual net e p hp x = 0}) ∩
      (⋂ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        {x | reactiveBalanceResidual net e p hp x = 0}) ∩
      (⋂ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        {x | voltageDropResidual net e p hp x = 0}) := by
    ext x; simp [IsLinearPowerFlowFeasible, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun e ↦ isClosed_iInter fun p ↦ isClosed_iInter fun hp ↦
      isClosed_eq (contDiff_activeBalanceResidual net e p hp).continuous continuous_const).inter
    (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦ isClosed_iInter fun hp ↦
      isClosed_eq (contDiff_reactiveBalanceResidual net e p hp).continuous
        continuous_const)).inter
    (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦ isClosed_iInter fun hp ↦
      isClosed_eq (contDiff_voltageDropResidual net e p hp).continuous continuous_const)

theorem isClosed_nlpFeasibleSet [Finite V] : IsClosed (nlpFeasibleSet net) := by
  have heq : nlpFeasibleSet net =
      {x : DistOPFVec net | IsLinearPowerFlowFeasible net x} ∩
      (⋂ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        {x | branchPowerGap net e p hp x = 0}) ∩
      (⋂ (e : Branch net) (p : Fin 3) (q : Fin 3) (hp : p ∈ net.phases e.child)
        (hq : q ∈ net.phases e.child), {x | branchCrossGap net e p q hp hq x = 0}) ∩
      Optimization.feasibleBox (opfLower net) (opfUpper net) := by
    ext x; simp [nlpFeasibleSet, IsNLPFeasible, and_assoc]
  rw [heq]
  exact (((isClosed_isLinearPowerFlowFeasible net).inter
    (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦ isClosed_iInter fun hp ↦
      isClosed_eq (contDiff_branchPowerGap net e p hp).continuous continuous_const)).inter
    (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
      isClosed_iInter fun hp ↦ isClosed_iInter fun hq ↦
      isClosed_eq (contDiff_branchCrossGap net e p q hp hq).continuous
        continuous_const)).inter
    (Optimization.isClosed_feasibleBox _ _)

/-- Compactness of `nlpFeasibleSet net` in `DistOPFVec net`. -/
theorem isCompact_nlpFeasibleSet [Finite V] : IsCompact (nlpFeasibleSet net) :=
  (Optimization.isCompact_feasibleBox (opfLower net) (opfUpper net)).of_isClosed_subset
    (isClosed_nlpFeasibleSet net) fun _ hx ↦ hx.2.2.2

end PerPhaseDOPF

end Papers.arxiv_2103_00692
