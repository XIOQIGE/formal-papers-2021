module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Guyard, Cédric Herzet, Clément Elvira,
   "Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the
   solution support", arXiv:2110.07281, https://arxiv.org/abs/2110.07281. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07281.SafeRelaxing
public import Papers.arxiv_2110_07281.SafeScreening

/-!
# Screen & Relax: Combined Safe Support Reduction for Non-Negative Elastic-Net

This module formalizes the combined Screen & Relax reduction combining safe zero-index screening
sets `I` and safe strictly-positive relaxing sets `J`, the equivalence with the partially
screened-and-relaxed primal problem, the reduced weighted Elastic-Net subproblem on `(I ∪ J)ᶜ`,
closed-form recovery of `x⋆_J` and `x⋆_I`, the exact-support linear-algebraic collapse when
`I ∪ J = univ`, and a concrete non-degenerate 3-dimensional witness.

## Main declarations

* `Papers.arxiv_2110_07281.srIdentifiedSet`,
  `Papers.arxiv_2110_07281.disjoint_of_isSafeScreeningSet_of_isSafeRelaxingSet`,
  `Papers.arxiv_2110_07281.IsScreenRelaxPrimalMinimizer`,
  `Papers.arxiv_2110_07281.isScreenRelaxPrimalMinimizer_iff_eq_primalMinimizer`: combined
  identified index set, disjointness, and partially constrained primal equivalence.
* `Papers.arxiv_2110_07281.screenRelaxReduced_minimizer_eq`,
  `Papers.arxiv_2110_07281.primalMinimizer_screenRelax_coupling`,
  `Papers.arxiv_2110_07281.screenRelaxReduced_zero_eq`,
  `Papers.arxiv_2110_07281.primalMinimizer_eq_blockLift_screenRelax`: reduced weighted
  subproblem on `(I ∪ J)ᶜ` and full reconstruction of `x⋆`.
* `Papers.arxiv_2110_07281.primalMinimizer_eq_relaxVec_of_compl_eq_empty`,
  `Papers.arxiv_2110_07281.screenRelax_exact_identification_reduces_to_activeSupport`: linear
  algebra collapse to `(A_{J⋆}ᵀ A_{J⋆} + ε I)⁻¹ (A_{J⋆}ᵀ y - λ_{J⋆})` when `(I ∪ J)ᶜ = ∅`.

## Source correspondence

Read against `arXiv:2110.07281` (`sections/screen_relax.tex`):

* `K = I ∪ J`: `Papers.arxiv_2110_07281.srIdentifiedSet`,
  `Papers.arxiv_2110_07281.disjoint_of_isSafeScreeningSet_of_isSafeRelaxingSet`,
  `Papers.arxiv_2110_07281.IsScreenRelaxPrimalMinimizer`,
  `Papers.arxiv_2110_07281.isScreenRelaxPrimalMinimizer_iff_eq_primalMinimizer`.
* `\label{eq: screen-relax reduced problem A}`,
  `\label{eq: screen-relax reduced problem C}` (`sections/screen_relax.tex`):
  `Papers.arxiv_2110_07281.screenRelaxReduced_minimizer_eq`,
  `Papers.arxiv_2110_07281.primalMinimizer_screenRelax_coupling`,
  `Papers.arxiv_2110_07281.screenRelaxReduced_zero_eq`,
  `Papers.arxiv_2110_07281.primalMinimizer_eq_blockLift_screenRelax`.
* Exact support identification reducing `\label{eq: screen-relax reduced problem B}` to
  `\label{eq:pvopt nonzero}` (`sections/screen_relax.tex:35-36`):
  `Papers.arxiv_2110_07281.primalMinimizer_eq_relaxVec_of_compl_eq_empty`,
  `Papers.arxiv_2110_07281.screenRelax_exact_identification_reduces_to_activeSupport`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2110_07281

/-! ### 1. Identified index set, disjointness, and combined constrained problem -/

section IdentifiedSetDefs

variable {n : Type*}

/-- Combined identified index set `K = I ∪ J` of components known to be zero (`I`) or strictly
positive (`J`). -/
def srIdentifiedSet [DecidableEq n] (I J : Finset n) : Finset n :=
  I ∪ J

/-- Definitional equation for `srIdentifiedSet`. -/
theorem srIdentifiedSet_def [DecidableEq n] (I J : Finset n) :
    srIdentifiedSet I J = I ∪ J :=
  rfl

@[simp, grind =]
theorem mem_srIdentifiedSet_iff [DecidableEq n] {I J : Finset n} {k : n} :
    k ∈ srIdentifiedSet I J ↔ k ∈ I ∨ k ∈ J :=
  Finset.mem_union

end IdentifiedSetDefs

section IdentifiedSet

variable {n : Type*} [Fintype n]

theorem mem_compl_srIdentifiedSet_iff [DecidableEq n] {I J : Finset n} {k : n} :
    k ∈ (srIdentifiedSet I J)ᶜ ↔ k ∉ I ∧ k ∉ J := by
  simp [srIdentifiedSet]

theorem disjoint_right_compl_srIdentifiedSet [DecidableEq n] (I J : Finset n) :
    Disjoint J (srIdentifiedSet I J)ᶜ := by
  rw [Finset.disjoint_right]
  intro k hk hkJ
  exact (mem_compl_srIdentifiedSet_iff.mp hk).2 hkJ

theorem disjoint_left_compl_srIdentifiedSet [DecidableEq n] (I J : Finset n) :
    Disjoint I (srIdentifiedSet I J)ᶜ := by
  rw [Finset.disjoint_right]
  intro k hk hkI
  exact (mem_compl_srIdentifiedSet_iff.mp hk).1 hkI

end IdentifiedSet

section ConstrainedProblem

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Any safe screening set `I` and safe relaxing set `J` are disjoint. -/
theorem disjoint_of_isSafeScreeningSet_of_isSafeRelaxingSet {A : Matrix m n ℝ}
    {y : EuclideanSpace ℝ m} {lam : EuclideanSpace ℝ n} {eps : ℝ} {I J : Finset n}
    (hI : IsSafeScreeningSet A y lam eps I) (hJ : IsSafeRelaxingSet A y lam eps J) :
    Disjoint I J := by
  rw [Finset.disjoint_left]
  intro k hkI hkJ
  have h0 : primalMinimizer A y lam eps k = 0 := hI k hkI
  have hpos : 0 < primalMinimizer A y lam eps k := hJ k hkJ
  linarith

/-- Constrained minimization predicate combining screening on `I` (`x_I = 0`) and relaxing on `J`
(`x_J ∈ ℝ^{|J|}`), retaining nonnegativity only on `(I ∪ J)ᶜ`. -/
def IsScreenRelaxPrimalMinimizer [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) (I J : Finset n) (x : EuclideanSpace ℝ n) : Prop :=
  (∀ k ∉ srIdentifiedSet I J, 0 ≤ x k) ∧ (∀ i ∈ I, x i = 0) ∧
    ∀ z : EuclideanSpace ℝ n, (∀ k ∉ srIdentifiedSet I J, 0 ≤ z k) → (∀ i ∈ I, z i = 0) →
      primalObj A y lam eps x ≤ primalObj A y lam eps z

/-- Definitional equation for `IsScreenRelaxPrimalMinimizer`. -/
theorem isScreenRelaxPrimalMinimizer_def [DecidableEq n] (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n) (eps : ℝ) (I J : Finset n)
    (x : EuclideanSpace ℝ n) :
    IsScreenRelaxPrimalMinimizer A y lam eps I J x =
      ((∀ k ∉ srIdentifiedSet I J, 0 ≤ x k) ∧ (∀ i ∈ I, x i = 0) ∧
        ∀ z : EuclideanSpace ℝ n, (∀ k ∉ srIdentifiedSet I J, 0 ≤ z k) → (∀ i ∈ I, z i = 0) →
          primalObj A y lam eps x ≤ primalObj A y lam eps z) :=
  rfl

@[simp, grind =]
theorem isScreenRelaxPrimalMinimizer_iff [DecidableEq n] {A : Matrix m n ℝ}
    {y : EuclideanSpace ℝ m} {lam : EuclideanSpace ℝ n} {eps : ℝ} {I J : Finset n}
    {x : EuclideanSpace ℝ n} :
    IsScreenRelaxPrimalMinimizer A y lam eps I J x ↔
      (∀ k ∉ srIdentifiedSet I J, 0 ≤ x k) ∧ (∀ i ∈ I, x i = 0) ∧
        ∀ z : EuclideanSpace ℝ n, (∀ k ∉ srIdentifiedSet I J, 0 ≤ z k) → (∀ i ∈ I, z i = 0) →
          primalObj A y lam eps x ≤ primalObj A y lam eps z :=
  Iff.rfl

omit [Fintype m] [Fintype n] in
private lemma notMem_J_nonneg_of_screenRelax [DecidableEq n] {I J : Finset n}
    {z : EuclideanSpace ℝ n} (hc : ∀ k ∉ srIdentifiedSet I J, 0 ≤ z k) (hzI : ∀ i ∈ I, z i = 0) :
    ∀ k ∉ J, 0 ≤ z k := by
  intro k hkJ
  by_cases hkI : k ∈ I
  · exact (hzI k hkI).ge
  · exact hc k (by simp [srIdentifiedSet, hkI, hkJ])

/-- Equivalence between `(P)` and minimizing `P(x)` subject to `x_{(I ∪ J)ᶜ} ≥ 0` and `x_I = 0`
whenever `I` is a safe screening set and `J` is a safe relaxing set. -/
theorem isScreenRelaxPrimalMinimizer_iff_eq_primalMinimizer [DecidableEq n] (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) {I J : Finset n} (hI : IsSafeScreeningSet A y lam eps I)
    (hJ : IsSafeRelaxingSet A y lam eps J) (x : EuclideanSpace ℝ n) :
    IsScreenRelaxPrimalMinimizer A y lam eps I J x ↔ x = primalMinimizer A y lam eps := by
  let xOpt := primalMinimizer A y lam eps
  have hxOpt_rel : IsRelaxedPrimalMinimizer A y lam eps J xOpt :=
    (isRelaxedPrimalMinimizer_iff_eq_primalMinimizer A y hlam heps hJ xOpt).mpr rfl
  have hxOpt_sr : IsScreenRelaxPrimalMinimizer A y lam eps I J xOpt :=
    ⟨fun k _ ↦ primalMinimizer_nonneg A y lam eps k, hI, fun z hz hc ↦
      hxOpt_rel.2 z (notMem_J_nonneg_of_screenRelax hz hc)⟩
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hxOpt_sr⟩
  have hx_compl : ∀ k ∉ J, 0 ≤ x k := notMem_J_nonneg_of_screenRelax hx.1 hx.2.1
  have hP_le1 : primalObj A y lam eps x ≤ primalObj A y lam eps xOpt :=
    hx.2.2 xOpt (fun k _ ↦ primalMinimizer_nonneg A y lam eps k) hI
  rw [← isRelaxedPrimalMinimizer_iff_eq_primalMinimizer A y hlam heps hJ x,
    isRelaxedPrimalMinimizer_iff]
  exact ⟨hx_compl, fun z hz ↦ hP_le1.trans (hxOpt_rel.2 z hz)⟩

end ConstrainedProblem

/-! ### 2. Screen & Relax reduced subproblem and solution recovery -/

section ScreenRelaxReduction

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma primalMinimizer_eq_zero_of_notMem_of_notMem_compl (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n) (eps : ℝ) {I J : Finset n}
    (hI : IsSafeScreeningSet A y lam eps I) {k : n} (hkJ : k ∉ J)
    (hkR : k ∉ (srIdentifiedSet I J)ᶜ) :
    primalMinimizer A y lam eps k = 0 := by
  have hkK : k ∈ srIdentifiedSet I J := by
    by_contra hk
    exact hkR (Finset.mem_compl.mpr hk)
  rcases mem_srIdentifiedSet_iff.mp hkK with hkI | hkJ'
  · exact hI k hkI
  · exact (hkJ hkJ').elim

/-- Section 5 reduced weighted Elastic-Net subproblem on `(I ∪ J)ᶜ`:
`x⋆_{(I ∪ J)ᶜ}` uniquely minimizes `weightedPrimalObj` with `(A_r, y_r, λ_r, ε, M)`. -/
theorem screenRelaxReduced_minimizer_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {I J : Finset n} (hI : IsSafeScreeningSet A y lam eps I)
    (hJ : IsSafeRelaxingSet A y lam eps J) :
    let R := (srIdentifiedSet I J)ᶜ
    restrictVec (primalMinimizer A y lam eps) R =
      weightedPrimalMinimizer (reducedDict A eps J R) (reducedObs A y lam eps J)
        (reducedLam A y lam eps J R) eps (reducedMetric A eps J R) := by
  intro R
  exact reduced_minimizer_eq A y hlam heps (disjoint_right_compl_srIdentifiedSet I J) hJ
    fun _ hkJ hkR ↦ primalMinimizer_eq_zero_of_notMem_of_notMem_compl A y lam eps hI hkJ hkR

/-- Section 5 affine recovery on `J`: `x⋆_J = B x⋆_{(I ∪ J)ᶜ} + b`. -/
theorem primalMinimizer_screenRelax_coupling (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {I J : Finset n} (hI : IsSafeScreeningSet A y lam eps I)
    (hJ : IsSafeRelaxingSet A y lam eps J) :
    let R := (srIdentifiedSet I J)ᶜ
    restrictVec (primalMinimizer A y lam eps) J =
      WithLp.toLp 2 (relaxMat A eps J R *ᵥ
        (restrictVec (primalMinimizer A y lam eps) R).ofLp) + relaxVec A y lam eps J := by
  intro R
  exact primalMinimizer_block_coupling A y hlam heps
    (disjoint_right_compl_srIdentifiedSet I J) hJ
    fun _ hkJ hkR ↦ primalMinimizer_eq_zero_of_notMem_of_notMem_compl A y lam eps hI hkJ hkR

omit [DecidableEq n] in
/-- Section 5 zero-coordinate recovery on `I`: `x⋆_I = 0`. -/
theorem screenRelaxReduced_zero_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) {I : Finset n}
    (hI : IsSafeScreeningSet A y lam eps I) :
    restrictVec (primalMinimizer A y lam eps) I = 0 :=
  screenReduced_zero_eq A y lam eps hI

/-- Full reconstruction of `x⋆` from the Screen & Relax reduced minimizer `xr` on
`R = (I ∪ J)ᶜ`. -/
theorem primalMinimizer_eq_blockLift_screenRelax (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {I J : Finset n} (hI : IsSafeScreeningSet A y lam eps I)
    (hJ : IsSafeRelaxingSet A y lam eps J) :
    let R := (srIdentifiedSet I J)ᶜ
    let xr := weightedPrimalMinimizer (reducedDict A eps J R) (reducedObs A y lam eps J)
      (reducedLam A y lam eps J R) eps (reducedMetric A eps J R)
    primalMinimizer A y lam eps =
      blockLift J R
        (WithLp.toLp 2 (relaxMat A eps J R *ᵥ xr.ofLp) + relaxVec A y lam eps J) xr := by
  intro R xr
  have hR := screenRelaxReduced_minimizer_eq A y hlam heps hI hJ
  have hJ_eq := primalMinimizer_screenRelax_coupling A y hlam heps hI hJ
  dsimp only [xr, R] at hR hJ_eq ⊢
  rw [← hR, ← hJ_eq]
  exact (blockLift_restrictVec_of_zero (disjoint_right_compl_srIdentifiedSet I J)
    fun _ hkJ hkR ↦ primalMinimizer_eq_zero_of_notMem_of_notMem_compl A y lam eps hI hkJ hkR).symm

end ScreenRelaxReduction

/-! ### 3. Exact support identification collapse to linear algebra -/

section ExactIdentification

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- When `I ∪ J = Finset.univ` for safe sets `I` and `J`, `J` equals `activeSupport A y lam eps`
and `I` equals its complement. -/
theorem activeSupport_eq_of_union_eq_univ (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) {I J : Finset n}
    (hI : IsSafeScreeningSet A y lam eps I) (hJ : IsSafeRelaxingSet A y lam eps J)
    (hcov : srIdentifiedSet I J = Finset.univ) :
    J = activeSupport A y lam eps ∧ I = (activeSupport A y lam eps)ᶜ := by
  have hJ_eq : J = activeSupport A y lam eps := by
    ext k
    rw [mem_activeSupport_iff]
    constructor
    · exact hJ k
    · intro hpos
      have hk : k ∈ srIdentifiedSet I J := by rw [hcov]; exact Finset.mem_univ k
      rcases mem_srIdentifiedSet_iff.mp hk with hkI | hkJ
      · have h0 := hI k hkI
        linarith
      · exact hkJ
  have hI_eq : I = (activeSupport A y lam eps)ᶜ := by
    have hdisj : Disjoint I J := disjoint_of_isSafeScreeningSet_of_isSafeRelaxingSet hI hJ
    ext k
    rw [Finset.mem_compl, ← hJ_eq]
    constructor
    · exact fun hkI hkJ ↦ Finset.disjoint_left.mp hdisj hkI hkJ
    · intro hkJ
      have hk : k ∈ srIdentifiedSet I J := by rw [hcov]; exact Finset.mem_univ k
      exact (mem_srIdentifiedSet_iff.mp hk).resolve_right hkJ
  exact ⟨hJ_eq, hI_eq⟩

/-- When `(I ∪ J)ᶜ = ∅`, the coupling term `B x⋆_R` vanishes and `x⋆_J = relaxVec A y lam eps J`. -/
theorem primalMinimizer_eq_relaxVec_of_compl_eq_empty (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {I J : Finset n} (hI : IsSafeScreeningSet A y lam eps I)
    (hJ : IsSafeRelaxingSet A y lam eps J) (hcompl : (srIdentifiedSet I J)ᶜ = ∅) :
    restrictVec (primalMinimizer A y lam eps) J = relaxVec A y lam eps J ∧
      primalMinimizer A y lam eps = blockLift J ∅ (relaxVec A y lam eps J) 0 := by
  have hcoup := primalMinimizer_screenRelax_coupling A y hlam heps hI hJ
  dsimp only at hcoup
  have hR_zero : restrictVec (primalMinimizer A y lam eps) (srIdentifiedSet I J)ᶜ = 0 := by
    ext ⟨k, hk⟩
    rw [hcompl] at hk
    exact (Finset.notMem_empty k hk).elim
  rw [hR_zero, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, zero_add] at hcoup
  have hfull : primalMinimizer A y lam eps = blockLift J ∅ (relaxVec A y lam eps J) 0 := by
    have hzero : ∀ k, k ∉ J → k ∉ (∅ : Finset n) → primalMinimizer A y lam eps k = 0 := by
      intro k hkJ _
      have hkK : k ∈ srIdentifiedSet I J := by
        by_contra hk
        have : k ∈ (∅ : Finset n) := by rw [← hcompl]; exact Finset.mem_compl.mpr hk
        exact Finset.notMem_empty k this
      rcases mem_srIdentifiedSet_iff.mp hkK with hkI | hkJ'
      · exact hI k hkI
      · exact (hkJ hkJ').elim
    have hbl := blockLift_restrictVec_of_zero (Finset.disjoint_empty_right J) hzero
    rw [hcoup] at hbl
    have h0_eq : restrictVec (primalMinimizer A y lam eps) (∅ : Finset n) = 0 := by
      ext ⟨k, hk⟩
      exact (Finset.notMem_empty k hk).elim
    rw [h0_eq] at hbl
    exact hbl.symm
  exact ⟨hcoup, hfull⟩

/-- When `I ∪ J = Finset.univ`, `J = activeSupport A y lam eps` and the Screen & Relax coupling
reduces directly to the exact closed-form linear system on the active support. -/
theorem screenRelax_exact_identification_reduces_to_activeSupport (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n) (eps : ℝ)
    {I J : Finset n} (hI : IsSafeScreeningSet A y lam eps I)
    (hJ : IsSafeRelaxingSet A y lam eps J) (hcov : srIdentifiedSet I J = Finset.univ) :
    J = activeSupport A y lam eps ∧
      (relaxVec A y lam eps J).ofLp =
        ((restrictCols A J)ᵀ * restrictCols A J + eps • (1 : Matrix ↥J ↥J ℝ))⁻¹ *ᵥ
          ((restrictCols A J)ᵀ *ᵥ y.ofLp - (restrictVec lam J).ofLp) := by
  have hact := activeSupport_eq_of_union_eq_univ A y lam eps hI hJ hcov
  refine ⟨hact.1, ?_⟩
  simp only [relaxVec_ofLp, relaxHessian_apply]

end ExactIdentification

/-! ### 4. Concrete non-vacuous witness with nonempty `I`, `J`, and `(I ∪ J)ᶜ` -/

section Nonvacuity

/-- Non-vacuous 3-dimensional witness on the unit-atom dictionary `I₃` with `y = (3, 1, 2)`,
`λ = (1, 2, 1)`, `ε = 1`: `x⋆ = (1, 0, 1/2)`, so `J = {0}`, `I = {1}`, and `R = {2}` are all
nonempty and the Screen & Relax reduction recovers `x⋆` cleanly. -/
theorem screenRelax_nonvacuous_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 1, 2]
    let lam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 1]
    let eps : ℝ := 1
    let I : Finset (Fin 3) := {1}
    let J : Finset (Fin 3) := {0}
    let R := (srIdentifiedSet I J)ᶜ
    (0 ≤ lam ∧ 0 < eps ∧ ∀ l, ‖colAtom A l‖ = 1) ∧
      IsSafeScreeningSet A y lam eps I ∧ IsSafeRelaxingSet A y lam eps J ∧
      (I.Nonempty ∧ J.Nonempty ∧ R.Nonempty) ∧
      primalMinimizer A y lam eps =
        blockLift J R
          (WithLp.toLp 2 (relaxMat A eps J R *ᵥ
            (weightedPrimalMinimizer (reducedDict A eps J R) (reducedObs A y lam eps J)
              (reducedLam A y lam eps J R) eps (reducedMetric A eps J R)).ofLp) +
            relaxVec A y lam eps J)
          (weightedPrimalMinimizer (reducedDict A eps J R) (reducedObs A y lam eps J)
            (reducedLam A y lam eps J R) eps (reducedMetric A eps J R)) := by
  intro A y lam eps I J R
  have hlam : 0 ≤ lam := by
    intro l
    fin_cases l <;> norm_num [lam]
  have heps : 0 < eps := by norm_num [eps]
  have hunit : ∀ l : Fin 3, ‖colAtom A l‖ = 1 := by
    intro l
    rw [EuclideanSpace.norm_eq]
    fin_cases l <;> norm_num [A, colAtom_apply, Fin.sum_univ_three]
  let xW : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1 / 2]
  let uW : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 3 / 2]
  have hkkt :
      IsPrimalMinimizer A y lam eps xW ∧ IsDualMaximizer A y lam eps uW := by
    rw [isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps]
    refine ⟨?_, ?_⟩
    · ext l
      fin_cases l <;> norm_num [A, y, xW, uW]
    · ext l
      fin_cases l <;> norm_num [A, lam, eps, xW, uW, posPart_apply]
  have hx_eq : primalMinimizer A y lam eps = xW :=
    ((eq_primalMinimizer_iff A y hlam heps).mp hkkt.1).symm
  have hI : IsSafeScreeningSet A y lam eps I := by
    intro i hi
    simp only [I, Finset.mem_singleton] at hi
    subst hi
    rw [hx_eq]
    norm_num [xW]
  have hJ : IsSafeRelaxingSet A y lam eps J := by
    intro j hj
    simp only [J, Finset.mem_singleton] at hj
    subst hj
    rw [hx_eq]
    norm_num [xW]
  have hR_ne : R.Nonempty := ⟨2, by simp [R, srIdentifiedSet, I, J]⟩
  refine ⟨⟨hlam, heps, hunit⟩, hI, hJ, ⟨⟨1, by simp [I]⟩, ⟨0, by simp [J]⟩, hR_ne⟩, ?_⟩
  exact primalMinimizer_eq_blockLift_screenRelax A y hlam heps hI hJ

end Nonvacuity

end Papers.arxiv_2110_07281
