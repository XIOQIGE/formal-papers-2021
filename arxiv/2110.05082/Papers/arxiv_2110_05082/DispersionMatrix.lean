module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly A. Krasikov, Andrey V. Nesterov,
   "Computational aspects of finding a solution asymptotics for a singularly perturbed system of
   differential equations", arXiv:2110.05082, https://arxiv.org/abs/2110.05082. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GroupInverse

/-!
# General Dispersion Matrix and Hyperplane Pseudo-Inverses

Formalizes Section 1 of Krasikov and Nesterov (`arXiv:2110.05082v1`,
`210111_CMMF_LLNCS_eng_preprint.tex`, lines 91–122) for an
arbitrary number of equations $n$ and spatial variables $K$:

1. **Biorthogonal null pairs and hyperplane pseudo-inverses**: characterizations of
   `IsBiorthogonalNullPair` ($A h_1 = 0$, $A^{\mathsf{T}} h_1^* = 0$, $h_1 \cdot h_1^* = 1$) and
   `IsHyperplaneInverse` ($A (G y) = y$ whenever $y \cdot h_1^* = 0$), exact range and kernel
   identifications $\mathrm{range}(A) = (h_1^*)^\perp$ and $\ker(A) = \mathrm{span}\{h_1\}$, the
   general affine solution parametrization $A x = y \iff \exists C, x = G y + C h_1$, and canonical
   bridges proving `IsGroupInvertible A` and that both `drazinInverse A` and `A.pinv` satisfy
   `IsHyperplaneInverse`.
2. **Dispersion matrix $M$ ((6)–(7))**: drift velocities
   $v_i = (D_i h_1) \cdot h_1^*$, shifted matrices $\Psi_i = D_i - v_i I$, symmetrized dispersion
   entries $M_{ij} = \tfrac{1}{2} ((\Psi_i G \Psi_j + \Psi_j G \Psi_i) h_1) \cdot h_1^*$,
   symmetry $M^{\mathsf{T}} = M$, independence of the choice of hyperplane pseudo-inverse $G$, and
   quadratic-form collapse $\zeta \cdot (M \zeta) = ((\Psi(\zeta) G \Psi(\zeta)) h_1) \cdot h_1^*$.

## Main declarations

* `Papers.arxiv_2110_05082.IsBiorthogonalNullPair`,
  `Papers.arxiv_2110_05082.IsHyperplaneInverse`,
  `Papers.arxiv_2110_05082.mulVec_eq_iff_of_isHyperplaneInverse`,
  `Papers.arxiv_2110_05082.IsBiorthogonalNullPair.isGroupInvertible`,
  `Papers.arxiv_2110_05082.IsBiorthogonalNullPair.isHyperplaneInverse_drazinInverse`,
  `Papers.arxiv_2110_05082.IsBiorthogonalNullPair.isHyperplaneInverse_pinv`.
* `Papers.arxiv_2110_05082.driftVelocity`, `Papers.arxiv_2110_05082.shiftedTransportMatrix`,
  `Papers.arxiv_2110_05082.dispersionMatrix`, `Papers.arxiv_2110_05082.dispersionForm`,
  `Papers.arxiv_2110_05082.dispersionMatrix_eq_of_isHyperplaneInverse`,
  `Papers.arxiv_2110_05082.dispersionForm_dispersionMatrix_eq`.

## Source correspondence

Anchored to `210111_CMMF_LLNCS_eng_preprint.tex`
(`arXiv:2110.05082v1`):
* Section 1, lines 91–94 and 121: `Papers.arxiv_2110_05082.IsBiorthogonalNullPair`,
  `Papers.arxiv_2110_05082.IsHyperplaneInverse`,
  `Papers.arxiv_2110_05082.mulVec_eq_iff_of_isHyperplaneInverse`.
* Section 1, (4) (line 106), (6)–(7) (lines 116–121), and quadratic
  form $\vartheta(\bar\zeta)$ (line 122):
  `Papers.arxiv_2110_05082.driftVelocity`,
  `Papers.arxiv_2110_05082.shiftedTransportMatrix`,
  `Papers.arxiv_2110_05082.dispersionMatrix`, `Papers.arxiv_2110_05082.dispersionForm`,
  `Papers.arxiv_2110_05082.dispersionMatrix_eq_of_isHyperplaneInverse`,
  `Papers.arxiv_2110_05082.dispersionForm_dispersionMatrix_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_05082

open Matrix

/-! ### 1. Biorthogonal null pairs and hyperplane pseudo-inverses -/

section HyperplaneInverse

variable {ν : Type*} [Fintype ν]

/-- A pair `(h₁, h₁s)` of right and left nullvectors of `A` satisfying the biorthogonality
normalization `h₁ ⬝ᵥ h₁s = 1`. -/
@[expose, nolint defsWithUnderscore]
def IsBiorthogonalNullPair (A : Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) : Prop :=
  A *ᵥ h₁ = 0 ∧ Aᵀ *ᵥ h₁s = 0 ∧ h₁ ⬝ᵥ h₁s = 1

theorem isBiorthogonalNullPair_def (A : Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) :
    IsBiorthogonalNullPair A h₁ h₁s ↔
      A *ᵥ h₁ = 0 ∧ Aᵀ *ᵥ h₁s = 0 ∧ h₁ ⬝ᵥ h₁s = 1 := Iff.rfl

@[grind =]
theorem isBiorthogonalNullPair_iff {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ} :
    IsBiorthogonalNullPair A h₁ h₁s ↔
      A *ᵥ h₁ = 0 ∧ Aᵀ *ᵥ h₁s = 0 ∧ h₁ ⬝ᵥ h₁s = 1 := Iff.rfl

theorem IsBiorthogonalNullPair.mulVec_right {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsBiorthogonalNullPair A h₁ h₁s) : A *ᵥ h₁ = 0 := h.1

theorem IsBiorthogonalNullPair.transpose_mulVec_left {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsBiorthogonalNullPair A h₁ h₁s) : Aᵀ *ᵥ h₁s = 0 := h.2.1

theorem IsBiorthogonalNullPair.dotProduct_eq_one {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsBiorthogonalNullPair A h₁ h₁s) : h₁ ⬝ᵥ h₁s = 1 := h.2.2

theorem IsBiorthogonalNullPair.right_ne_zero {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsBiorthogonalNullPair A h₁ h₁s) : h₁ ≠ 0 := by
  intro h0
  have hone : (0 : ℝ) = 1 := by simpa [h0] using h.dotProduct_eq_one
  exact zero_ne_one hone

theorem IsBiorthogonalNullPair.left_ne_zero {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsBiorthogonalNullPair A h₁ h₁s) : h₁s ≠ 0 := by
  intro h0
  have hone : (0 : ℝ) = 1 := by simpa [h0] using h.dotProduct_eq_one
  exact zero_ne_one hone

/-- Every vector in the column space of `A` is orthogonal to `h₁s`. -/
theorem IsBiorthogonalNullPair.dotProduct_mulVec_eq_zero {A : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (h : IsBiorthogonalNullPair A h₁ h₁s) (x : ν → ℝ) :
    (A *ᵥ x) ⬝ᵥ h₁s = 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    h.transpose_mulVec_left, zero_dotProduct]

/-- A matrix `G` is a hyperplane pseudo-inverse (solver) of `A` with respect to `h₁s` if
`A *ᵥ (G *ᵥ y) = y` for every `y` orthogonal to `h₁s`. -/
@[expose, nolint defsWithUnderscore]
def IsHyperplaneInverse (A : Matrix ν ν ℝ) (h₁s : ν → ℝ) (G : Matrix ν ν ℝ) : Prop :=
  ∀ y : ν → ℝ, y ⬝ᵥ h₁s = 0 → A *ᵥ (G *ᵥ y) = y

theorem isHyperplaneInverse_def (A : Matrix ν ν ℝ) (h₁s : ν → ℝ) (G : Matrix ν ν ℝ) :
    IsHyperplaneInverse A h₁s G ↔
      ∀ y : ν → ℝ, y ⬝ᵥ h₁s = 0 → A *ᵥ (G *ᵥ y) = y := Iff.rfl

@[grind =]
theorem isHyperplaneInverse_iff {A : Matrix ν ν ℝ} {h₁s : ν → ℝ} {G : Matrix ν ν ℝ} :
    IsHyperplaneInverse A h₁s G ↔
      ∀ y : ν → ℝ, y ⬝ᵥ h₁s = 0 → A *ᵥ (G *ᵥ y) = y := Iff.rfl

theorem IsHyperplaneInverse.mulVec_eq {A : Matrix ν ν ℝ} {h₁s : ν → ℝ} {G : Matrix ν ν ℝ}
    (hG : IsHyperplaneInverse A h₁s G) {y : ν → ℝ} (hy : y ⬝ᵥ h₁s = 0) :
    A *ᵥ (G *ᵥ y) = y :=
  hG y hy

private noncomputable def dotRightLin (h₁s : ν → ℝ) : (ν → ℝ) →ₗ[ℝ] ℝ where
  toFun y := y ⬝ᵥ h₁s
  map_add' x y := add_dotProduct x y h₁s
  map_smul' c x := smul_dotProduct c x h₁s

/-- Range characterization: when `(h₁, h₁s)` is a biorthogonal null pair and `A` admits a
hyperplane pseudo-inverse `G`, `Set.range A.mulVec = {y | y ⬝ᵥ h₁s = 0}`. -/
theorem range_mulVec_eq_ker_dotProduct {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G) :
    Set.range A.mulVec = {y : ν → ℝ | y ⬝ᵥ h₁s = 0} := by
  ext y
  change (∃ x, A *ᵥ x = y) ↔ y ⬝ᵥ h₁s = 0
  refine ⟨?_, fun hy ↦ ⟨G *ᵥ y, hG.mulVec_eq hy⟩⟩
  rintro ⟨x, rfl⟩
  exact hpair.dotProduct_mulVec_eq_zero x

/-- Kernel characterization: when `(h₁, h₁s)` is a biorthogonal null pair and `A` admits a
hyperplane pseudo-inverse `G`, `LinearMap.ker A.mulVecLin = Submodule.span ℝ {h₁}`. -/
theorem ker_mulVecLin_eq_span {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G) :
    LinearMap.ker A.mulVecLin = Submodule.span ℝ {h₁} := by
  have hle : Submodule.span ℝ {h₁} ≤ LinearMap.ker A.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact hpair.mulVec_right
  have hrange : LinearMap.range A.mulVecLin = LinearMap.ker (dotRightLin h₁s) := by
    ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    exact Set.ext_iff.mp (range_mulVec_eq_ker_dotProduct hpair hG) y
  have hsurj : LinearMap.range (dotRightLin h₁s) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • h₁, ?_⟩
    simp only [dotRightLin, LinearMap.coe_mk, AddHom.coe_mk, smul_dotProduct, smul_eq_mul,
      hpair.dotProduct_eq_one, mul_one]
  have hdot_rn := (dotRightLin h₁s).finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi ℝ] at hdot_rn
  have hA_rn := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hrange, Module.finrank_pi ℝ] at hA_rn
  have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by omega
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {h₁}) = 1 :=
    finrank_span_singleton hpair.right_ne_zero
  exact (Submodule.eq_of_le_of_finrank_eq hle (hspan_dim.trans hker_dim.symm)).symm

/-- **Hyperplane pseudo-inverse parametrization (`line 121` of `arXiv:2110.05082v1`)**:
for any `y` orthogonal to `h₁s`, the general solution of `A *ᵥ x = y` is `x = G *ᵥ y + C • h₁`. -/
theorem mulVec_eq_iff_of_isHyperplaneInverse {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    {x y : ν → ℝ} (hy : y ⬝ᵥ h₁s = 0) :
    A *ᵥ x = y ↔ ∃ c : ℝ, x = G *ᵥ y + c • h₁ := by
  constructor
  · intro hx
    have hdiff : x - G *ᵥ y ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hx, hG.mulVec_eq hy,
        sub_self]
    rw [ker_mulVecLin_eq_span hpair hG, Submodule.mem_span_singleton] at hdiff
    rcases hdiff with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    calc x = G *ᵥ y + (x - G *ᵥ y) := (add_sub_cancel (G *ᵥ y) x).symm
      _ = G *ᵥ y + c • h₁ := by rw [hc]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_add, hG.mulVec_eq hy, Matrix.mulVec_smul, hpair.mulVec_right, smul_zero,
      add_zero]

/-- Any matrix `A` admitting a biorthogonal null pair `(h₁, h₁s)` and a hyperplane pseudo-inverse
`G` is group invertible (`IsGroupInvertible A`). -/
theorem IsBiorthogonalNullPair.isGroupInvertible [DecidableEq ν] {A G : Matrix ν ν ℝ}
    {h₁ h₁s : ν → ℝ} (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) :
    IsGroupInvertible A := by
  rw [Matrix.isGroupInvertible_iff_rank_eq_rank_sq]
  apply le_antisymm _ (Matrix.rank_mul_le_left A A)
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range (A * A).mulVecLin)
  refine Submodule.finrank_mono ?_
  rintro y ⟨x, rfl⟩
  let x' : ν → ℝ := x - (x ⬝ᵥ h₁s) • h₁
  have hx' : x' ⬝ᵥ h₁s = 0 := by
    simp only [x', sub_dotProduct, smul_dotProduct, smul_eq_mul, hpair.dotProduct_eq_one, mul_one,
      sub_self]
  refine ⟨G *ᵥ x', ?_⟩
  change (A * A) *ᵥ (G *ᵥ x') = A *ᵥ x
  rw [← Matrix.mulVec_mulVec, hG.mulVec_eq hx']
  simp only [x', Matrix.mulVec_sub, Matrix.mulVec_smul, hpair.mulVec_right, smul_zero, sub_zero]

/-- The canonical group/Drazin inverse `drazinInverse A` satisfies `IsHyperplaneInverse A h₁s`. -/
theorem IsBiorthogonalNullPair.isHyperplaneInverse_drazinInverse [DecidableEq ν]
    {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ} (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) :
    IsHyperplaneInverse A h₁s (drazinInverse A) := by
  have hgrp : IsGroupInvertible A := hpair.isGroupInvertible hG
  intro y hy
  exact hgrp.mulVec_drazinInverse_mulVec_of_mem_range ⟨G *ᵥ y, hG.mulVec_eq hy⟩

/-- The canonical Moore–Penrose pseudoinverse `A.pinv` satisfies `IsHyperplaneInverse A h₁s`. -/
theorem IsBiorthogonalNullPair.isHyperplaneInverse_pinv
    {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ} (_hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hG : IsHyperplaneInverse A h₁s G) :
    IsHyperplaneInverse A h₁s A.pinv := by
  classical
  intro y hy
  exact ((Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.exists_mulVec_eq_iff).mp
    ⟨G *ᵥ y, hG.mulVec_eq hy⟩

end HyperplaneInverse

/-! ### 2. General dispersion matrix, G-independence, and quadratic form -/

section DispersionMatrix

variable {ν κ : Type*} [Fintype ν]

/-- Drift velocity `v_i = (D_i h₁) · h₁*` ((4) of `arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
def driftVelocity (D : κ → Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) (i : κ) : ℝ :=
  (D i *ᵥ h₁) ⬝ᵥ h₁s

theorem driftVelocity_def (D : κ → Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) (i : κ) :
    driftVelocity D h₁ h₁s i = (D i *ᵥ h₁) ⬝ᵥ h₁s := rfl

/-- Shifted transport matrix `Ψ_i = D_i - v_i I` (`line 121` of `arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
def shiftedTransportMatrix [DecidableEq ν] (D : κ → Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) (i : κ) : Matrix ν ν ℝ :=
  D i - driftVelocity D h₁ h₁s i • (1 : Matrix ν ν ℝ)

theorem shiftedTransportMatrix_def [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ)
    (i : κ) :
    shiftedTransportMatrix D h₁ h₁s i = D i - driftVelocity D h₁ h₁s i • (1 : Matrix ν ν ℝ) := rfl

@[simp, grind =]
theorem shiftedTransportMatrix_mulVec_dotProduct [DecidableEq ν]
    (D : κ → Matrix ν ν ℝ) {h₁ h₁s : ν → ℝ} (hh : h₁ ⬝ᵥ h₁s = 1) (i : κ) :
    (shiftedTransportMatrix D h₁ h₁s i *ᵥ h₁) ⬝ᵥ h₁s = 0 := by
  rw [shiftedTransportMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, hh, mul_one, driftVelocity_def, sub_self]

@[simp, grind =]
theorem transpose_shiftedTransportMatrix_mulVec_dotProduct [DecidableEq ν]
    (D : κ → Matrix ν ν ℝ) {h₁ h₁s : ν → ℝ} (hh : h₁ ⬝ᵥ h₁s = 1) (i : κ) :
    ((shiftedTransportMatrix D h₁ h₁s i)ᵀ *ᵥ h₁s) ⬝ᵥ h₁ = 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, shiftedTransportMatrix_mulVec_dotProduct D hh i]

/-- General `K × K` asymptotic dispersion matrix ((6)–(7) of
`arXiv:2110.05082v1`):
`M_{ij} = ((Ψ_i G Ψ_j + Ψ_j G Ψ_i) h₁ · h₁*) / 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dispersionMatrix [DecidableEq ν] (D : κ → Matrix ν ν ℝ)
    (G : Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    (((shiftedTransportMatrix D h₁ h₁s i * G * shiftedTransportMatrix D h₁ h₁s j +
        shiftedTransportMatrix D h₁ h₁s j * G * shiftedTransportMatrix D h₁ h₁s i) *ᵥ h₁) ⬝ᵥ
      h₁s) / 2

theorem dispersionMatrix_def [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) :
    dispersionMatrix D G h₁ h₁s = Matrix.of fun i j ↦
      (((shiftedTransportMatrix D h₁ h₁s i * G * shiftedTransportMatrix D h₁ h₁s j +
          shiftedTransportMatrix D h₁ h₁s j * G * shiftedTransportMatrix D h₁ h₁s i) *ᵥ h₁) ⬝ᵥ
        h₁s) / 2 := rfl

@[simp, grind =]
theorem dispersionMatrix_apply [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) (i j : κ) :
    dispersionMatrix D G h₁ h₁s i j =
      (((shiftedTransportMatrix D h₁ h₁s i * G * shiftedTransportMatrix D h₁ h₁s j +
          shiftedTransportMatrix D h₁ h₁s j * G * shiftedTransportMatrix D h₁ h₁s i) *ᵥ h₁) ⬝ᵥ
        h₁s) / 2 := rfl

/-- Diagonal dispersion formula ((6)): `M_{ii} = (Ψ_i G Ψ_i h₁) · h₁*`. -/
theorem dispersionMatrix_diag [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) (i : κ) :
    dispersionMatrix D G h₁ h₁s i i =
      ((shiftedTransportMatrix D h₁ h₁s i * G * shiftedTransportMatrix D h₁ h₁s i) *ᵥ h₁) ⬝ᵥ
        h₁s := by
  rw [dispersionMatrix_apply, Matrix.add_mulVec, add_dotProduct]
  ring

@[simp, grind =]
theorem transpose_dispersionMatrix [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) :
    (dispersionMatrix D G h₁ h₁s)ᵀ = dispersionMatrix D G h₁ h₁s := by
  ext i j
  simp only [Matrix.transpose_apply, dispersionMatrix_apply, add_comm]

theorem isHermitian_dispersionMatrix [DecidableEq ν] (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ)
    (h₁ h₁s : ν → ℝ) :
    (dispersionMatrix D G h₁ h₁s).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_dispersionMatrix]

private lemma shifted_bilinear_eq_of_isHyperplaneInverse [DecidableEq ν]
    {A G₁ G₂ : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hG₁ : IsHyperplaneInverse A h₁s G₁) (hG₂ : IsHyperplaneInverse A h₁s G₂)
    (D : κ → Matrix ν ν ℝ) (i j : κ) :
    ((shiftedTransportMatrix D h₁ h₁s i * G₁ * shiftedTransportMatrix D h₁ h₁s j) *ᵥ h₁) ⬝ᵥ h₁s =
      ((shiftedTransportMatrix D h₁ h₁s i * G₂ * shiftedTransportMatrix D h₁ h₁s j) *ᵥ h₁) ⬝ᵥ
        h₁s := by
  let Ψ := shiftedTransportMatrix D h₁ h₁s
  let w := Ψ j *ᵥ h₁
  have hw_orth : w ⬝ᵥ h₁s = 0 :=
    shiftedTransportMatrix_mulVec_dotProduct D hpair.dotProduct_eq_one j
  have hdiff_ker : G₁ *ᵥ w - G₂ *ᵥ w ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hG₁.mulVec_eq hw_orth,
      hG₂.mulVec_eq hw_orth, sub_self]
  rw [ker_mulVecLin_eq_span hpair hG₁, Submodule.mem_span_singleton] at hdiff_ker
  rcases hdiff_ker with ⟨c, hc⟩
  have hadj : ∀ G : Matrix ν ν ℝ,
      ((Ψ i * G * Ψ j) *ᵥ h₁) ⬝ᵥ h₁s = (G *ᵥ w) ⬝ᵥ ((Ψ i)ᵀ *ᵥ h₁s) := fun G ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hadj G₁, hadj G₂, ← sub_eq_zero, ← sub_dotProduct, ← hc, smul_dotProduct, smul_eq_mul,
    dotProduct_comm h₁ ((Ψ i)ᵀ *ᵥ h₁s),
    transpose_shiftedTransportMatrix_mulVec_dotProduct D hpair.dotProduct_eq_one i, mul_zero]

/-- **Universal hyperplane-solver invariance**: for any `n` and `K`, `dispersionMatrix D G h₁ h₁s`
is independent of the choice of hyperplane pseudo-inverse `G` satisfying `IsHyperplaneInverse`. -/
theorem dispersionMatrix_eq_of_isHyperplaneInverse [DecidableEq ν]
    {A G₁ G₂ : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s)
    (hG₁ : IsHyperplaneInverse A h₁s G₁) (hG₂ : IsHyperplaneInverse A h₁s G₂)
    (D : κ → Matrix ν ν ℝ) :
    dispersionMatrix D G₁ h₁ h₁s = dispersionMatrix D G₂ h₁ h₁s := by
  ext i j
  simp only [dispersionMatrix_apply, Matrix.add_mulVec, add_dotProduct]
  rw [shifted_bilinear_eq_of_isHyperplaneInverse hpair hG₁ hG₂ D i j,
    shifted_bilinear_eq_of_isHyperplaneInverse hpair hG₁ hG₂ D j i]

/-- Every hyperplane pseudo-inverse `G` gives the exact same `dispersionMatrix` as
`drazinInverse A`. -/
theorem dispersionMatrix_eq_drazinInverse [DecidableEq ν] {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ) :
    dispersionMatrix D G h₁ h₁s = dispersionMatrix D (drazinInverse A) h₁ h₁s :=
  dispersionMatrix_eq_of_isHyperplaneInverse hpair hG
    (hpair.isHyperplaneInverse_drazinInverse hG) D

/-- Every hyperplane pseudo-inverse `G` gives the exact same `dispersionMatrix` as `A.pinv`. -/
theorem dispersionMatrix_eq_pinv [DecidableEq ν] {A G : Matrix ν ν ℝ} {h₁ h₁s : ν → ℝ}
    (hpair : IsBiorthogonalNullPair A h₁ h₁s) (hG : IsHyperplaneInverse A h₁s G)
    (D : κ → Matrix ν ν ℝ) :
    dispersionMatrix D G h₁ h₁s = dispersionMatrix D A.pinv h₁ h₁s :=
  dispersionMatrix_eq_of_isHyperplaneInverse hpair hG (hpair.isHyperplaneInverse_pinv hG) D

/-- Quadratic form `ϑ(ζ) = ∑_{i,j} M_{ij} ζ_i ζ_j` (`line 122` of `arXiv:2110.05082v1`). -/
@[expose, nolint defsWithUnderscore]
def dispersionForm [Fintype κ] (M : Matrix κ κ ℝ) (ζ : κ → ℝ) : ℝ :=
  ζ ⬝ᵥ (M *ᵥ ζ)

theorem dispersionForm_def [Fintype κ] (M : Matrix κ κ ℝ) (ζ : κ → ℝ) :
    dispersionForm M ζ = ζ ⬝ᵥ (M *ᵥ ζ) := rfl

theorem dispersionForm_eq_sum [Fintype κ] (M : Matrix κ κ ℝ) (ζ : κ → ℝ) :
    dispersionForm M ζ = ∑ i : κ, ∑ j : κ, M i j * ζ i * ζ j := by
  simp only [dispersionForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Collapse of the dispersion quadratic form onto the single combined shifted transport matrix
`Ψ(ζ) = ∑ i, ζ_i Ψ_i`. -/
theorem dispersionForm_dispersionMatrix_eq [Fintype κ] [DecidableEq ν]
    (D : κ → Matrix ν ν ℝ) (G : Matrix ν ν ℝ) (h₁ h₁s : ν → ℝ) (ζ : κ → ℝ) :
    dispersionForm (dispersionMatrix D G h₁ h₁s) ζ =
      (((∑ i : κ, ζ i • shiftedTransportMatrix D h₁ h₁s i) * G *
        (∑ j : κ, ζ j • shiftedTransportMatrix D h₁ h₁s j)) *ᵥ h₁) ⬝ᵥ h₁s := by
  let Ψ := shiftedTransportMatrix D h₁ h₁s
  let b : κ → κ → ℝ := fun i j ↦ ((Ψ i * G * Ψ j) *ᵥ h₁) ⬝ᵥ h₁s
  have hL : dispersionForm (dispersionMatrix D G h₁ h₁s) ζ =
      ∑ i : κ, ∑ j : κ, ((b i j + b j i) / 2) * ζ i * ζ j := by
    rw [dispersionForm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dispersionMatrix_apply, Matrix.add_mulVec, add_dotProduct, b, Ψ]
  have hswap : (∑ i : κ, ∑ j : κ, b j i * ζ i * ζ j) =
      ∑ i : κ, ∑ j : κ, b i j * ζ i * ζ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hhalf : (∑ i : κ, ∑ j : κ, ((b i j + b j i) / 2) * ζ i * ζ j) =
      ∑ i : κ, ∑ j : κ, b i j * ζ i * ζ j := by
    have hsplit : ∀ i j : κ, ((b i j + b j i) / 2) * ζ i * ζ j =
        (b i j * ζ i * ζ j + b j i * ζ i * ζ j) / 2 := fun _ _ ↦ by ring
    simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib, hswap, ← two_mul]
    ring
  have hR : (((∑ i : κ, ζ i • Ψ i) * G * (∑ j : κ, ζ j • Ψ j)) *ᵥ h₁) ⬝ᵥ h₁s =
      ∑ i : κ, ∑ j : κ, b i j * ζ i * ζ j := by
    simp_rw [Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sum_mulVec, Matrix.smul_mulVec, sum_dotProduct, smul_dotProduct, smul_eq_mul, b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hL.trans (hhalf.trans hR.symm)

end DispersionMatrix

end Papers.arxiv_2110_05082

