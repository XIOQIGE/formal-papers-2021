module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.CharacterDecomposition
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Planar Point Groups, Table 1 Character Counts, Planar Bounds, and Appendix Proposition 1

This module formalizes Section 2.4 (lines 449--505) and Appendix Proposition 1 (``,
lines 2449--2472) of Schulze, Millar, Mazurek, and Baker (`arXiv:2108.06620v1`):

* **2D point-group representations**: plane rotations `rotPlane` and reflections `reflPlane`,
  dihedral representations `dihedralPlaneRep` ($\mathcal{C}_{nv}$ on `DihedralGroup n`, with
  $\mathcal{C}_s = \mathcal{C}_{1v}$), cyclic representations `cyclicPlaneRep` ($\mathcal{C}_n$ on
  `Multiplicative (ZMod n)`), and subgroup homomorphisms `reflSubgroupHom` ($\mathcal{C}_s
  \hookrightarrow \mathcal{C}_{nv}$) and `c2vToC4vHom` ($\mathcal{C}_{2v} \hookrightarrow
  \mathcal{C}_{4v}$).
* **Table 1 (``) character counts**: unshifted vertex and bar counts
  `fixedVertexCount` ($v_c, v_\sigma$) and `fixedEdgeCount` ($e_2, e_\sigma$), together with exact
  evaluations of $\Gamma(m) - \Gamma(s)$ at $E$, $C_{n > 2}$, $C_2$, and $\sigma$.
* **Planar geometric bounds on $v_c$, $e_2$, and $e_n$**: `fixedVertexCount_le_one_of_rotPlane`
  ($v_c \in \{0, 1\}$), `fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one` ($v_c + e_2 \le 1$),
  `fixedEdgeCount_rotPlane_eq_zero` ($e_n = 0$ for $|\cos \theta| \ne 1$), and
  `fixedEdgeCount_halfTurn_eq_zero_of_comm_rot` ($e_2 = 0$ when $C_2$ commutes with $C_{n \ge 3}$).
* **Appendix Proposition 1 (``)**: `sum_rootOfUnity_pow_mul_cos_eq` for $n \ge 3$,
  the $n = 2, t = 1$ boundary counterexample `sum_rootOfUnity_pow_mul_cos_two_counterexample`
  (where the sum equals $2 \ne 2/2 = 1$), and the sharp all-$n$ identity
  `sum_rootOfUnity_pow_mul_cos_general`.

## Main declarations

* `Papers.arxiv_2108_06620.rotPlane`, `Papers.arxiv_2108_06620.reflPlane`,
  `Papers.arxiv_2108_06620.dihedralPlaneRep`, `Papers.arxiv_2108_06620.cyclicPlaneRep`,
  `Papers.arxiv_2108_06620.reflSubgroupHom`, `Papers.arxiv_2108_06620.c2vToC4vHom`.
* `Papers.arxiv_2108_06620.fixedVertexCount`, `Papers.arxiv_2108_06620.fixedEdgeCount`,
  `Papers.arxiv_2108_06620.symmetry_extended_maxwell_one`,
  `Papers.arxiv_2108_06620.symmetry_extended_maxwell_rotPlane`,
  `Papers.arxiv_2108_06620.symmetry_extended_maxwell_halfTurn`,
  `Papers.arxiv_2108_06620.symmetry_extended_maxwell_reflPlane`.
* `Papers.arxiv_2108_06620.fixedVertexCount_le_one_of_rotPlane`,
  `Papers.arxiv_2108_06620.fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one`,
  `Papers.arxiv_2108_06620.fixedEdgeCount_rotPlane_eq_zero`,
  `Papers.arxiv_2108_06620.fixedEdgeCount_halfTurn_eq_zero_of_comm_rot`.
* `Papers.arxiv_2108_06620.sum_rootOfUnity_pow_mul_cos_eq`,
  `Papers.arxiv_2108_06620.sum_rootOfUnity_pow_mul_cos_two_counterexample`,
  `Papers.arxiv_2108_06620.sum_rootOfUnity_pow_mul_cos_general`.

## Source correspondence

* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`):
  - Section 2.4 and Table 1 (``, lines 449--505): `dihedralPlaneRep`,
    `cyclicPlaneRep`, `fixedVertexCount`, `fixedEdgeCount`, `symmetry_extended_maxwell_one`,
    `symmetry_extended_maxwell_rotPlane`, `symmetry_extended_maxwell_halfTurn`,
    `symmetry_extended_maxwell_reflPlane`, `fixedVertexCount_le_one_of_rotPlane`,
    `fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one`, `fixedEdgeCount_rotPlane_eq_zero`.
  - Appendix Proposition 1 (``, lines 2453--2472):
    `sum_rootOfUnity_pow_mul_cos_eq`, `sum_rootOfUnity_pow_mul_cos_two_counterexample`,
    `sum_rootOfUnity_pow_mul_cos_general`.

## Formalization Notes

* Appendix Proposition 1 (``, lines 2453--2457 of `arXiv:2108.06620v1`) states
  without restricting $n$ that for $t \in \{1, \dots, n - 1\}$ and $\epsilon = e^{2\pi i / n}$,
  $\sum_{j=0}^{n-1} \epsilon^{tj} \cos(2\pi j / n) = n / 2$ if $t = 1$ or $t = n - 1$, and $0$
  otherwise. In Section 3.3 where Proposition 1 is invoked, $n \ge 3$ holds and the formula is
  valid (`sum_rootOfUnity_pow_mul_cos_eq`); at $n = 2, t = 1$, however, $t = 1 = n - 1$ coincide
  (and $1 - \epsilon^2 = 0$ in line 2468), so the sum equals $2 \ne 2 / 2 = 1$
  (`sum_rootOfUnity_pow_mul_cos_two_counterexample`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry
open scoped InnerProductSpace Matrix

/-! ### Plane rotations, reflections, and 2D point-group representations -/

section PlaneIsometries

/-- Counterclockwise rotation of $\mathbb{R}^2$ by angle $\theta$:
$(x_0, x_1) \mapsto (\cos\theta\,x_0 - \sin\theta\,x_1, \sin\theta\,x_0 + \cos\theta\,x_1)$. -/
noncomputable def rotPlane (θ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by ext c; fin_cases c <;> simp <;> ring
  map_smul' r x := by ext c; fin_cases c <;> simp <;> ring

@[simp]
theorem rotPlane_apply_zero (θ : ℝ) (x : Plane) :
    rotPlane θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by rfl

@[simp]
theorem rotPlane_apply_one (θ : ℝ) (x : Plane) :
    rotPlane θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

/-- Orthogonal reflection of $\mathbb{R}^2$ with angle parameter $\theta$:
$(x_0, x_1) \mapsto (-\cos\theta\,x_0 + \sin\theta\,x_1, \sin\theta\,x_0 + \cos\theta\,x_1)$.
At $\theta = 0$ this is reflection across the vertical axis $x_0 = 0$; at $\theta = \pi$ this is
reflection across the horizontal axis $x_1 = 0$. -/
noncomputable def reflPlane (θ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[-Real.cos θ * x 0 + Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by ext c; fin_cases c <;> simp <;> ring
  map_smul' r x := by ext c; fin_cases c <;> simp <;> ring

@[simp]
theorem reflPlane_apply_zero (θ : ℝ) (x : Plane) :
    reflPlane θ x 0 = -Real.cos θ * x 0 + Real.sin θ * x 1 := by rfl

@[simp]
theorem reflPlane_apply_one (θ : ℝ) (x : Plane) :
    reflPlane θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by rfl

@[simp]
theorem rotPlane_zero : rotPlane 0 = LinearMap.id := by ext x c; fin_cases c <;> simp

theorem rotPlane_pi : rotPlane Real.pi = -LinearMap.id := by ext x c; fin_cases c <;> simp

theorem rotPlane_comp_rotPlane (α β : ℝ) : rotPlane α ∘ₗ rotPlane β = rotPlane (α + β) := by
  ext x c; fin_cases c <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem rotPlane_comp_reflPlane (α β : ℝ) : rotPlane α ∘ₗ reflPlane β = reflPlane (β - α) := by
  ext x c; fin_cases c <;> simp [Real.cos_sub, Real.sin_sub] <;> ring

theorem reflPlane_comp_rotPlane (α β : ℝ) : reflPlane α ∘ₗ rotPlane β = reflPlane (α + β) := by
  ext x c; fin_cases c <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem reflPlane_comp_reflPlane (α β : ℝ) : reflPlane α ∘ₗ reflPlane β = rotPlane (β - α) := by
  ext x c; fin_cases c <;> simp [Real.cos_sub, Real.sin_sub] <;> ring

theorem rotPlane_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    rotPlane (θ + k * (2 * Real.pi)) = rotPlane θ := by
  ext x c; fin_cases c <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem reflPlane_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    reflPlane (θ + k * (2 * Real.pi)) = reflPlane θ := by
  ext x c; fin_cases c <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem inner_rotPlane (θ : ℝ) (x y : Plane) : ⟪rotPlane θ x, rotPlane θ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [PiLp.inner_apply, Fin.sum_univ_two, rotPlane_apply_zero, rotPlane_apply_one,
    RCLike.inner_apply, conj_trivial]
  linear_combination (x 0 * y 0 + x 1 * y 1) * hcs

theorem inner_reflPlane (θ : ℝ) (x y : Plane) : ⟪reflPlane θ x, reflPlane θ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [PiLp.inner_apply, Fin.sum_univ_two, reflPlane_apply_zero, reflPlane_apply_one,
    RCLike.inner_apply, conj_trivial]
  linear_combination (x 0 * y 0 + x 1 * y 1) * hcs

theorem trace_rotPlane (θ : ℝ) : LinearMap.trace ℝ Plane (rotPlane θ) = 2 * Real.cos θ := by
  let b : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp [b, Fin.sum_univ_two, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]; ring

theorem trace_reflPlane (θ : ℝ) : LinearMap.trace ℝ Plane (reflPlane θ) = 0 := by
  let b : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp [b, Fin.sum_univ_two, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]

theorem det_rotPlane (θ : ℝ) : LinearMap.det (rotPlane θ) = 1 := by
  let b : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b (rotPlane θ), Matrix.det_fin_two]
  have hcs := Real.cos_sq_add_sin_sq θ
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  linear_combination hcs

theorem det_reflPlane (θ : ℝ) : LinearMap.det (reflPlane θ) = -1 := by
  let b : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b (reflPlane θ), Matrix.det_fin_two]
  have hcs := Real.cos_sq_add_sin_sq θ
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  linear_combination -hcs

/-- Canonical rotation/reflection angle $2\pi i / n$ associated to $i \in \mathrm{ZMod}\,n$. -/
noncomputable def dihedralAngle (n : ℕ) (i : ZMod n) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (n : ℝ)

@[simp]
theorem dihedralAngle_def (n : ℕ) (i : ZMod n) :
    dihedralAngle n i = 2 * Real.pi * (i.val : ℝ) / (n : ℝ) := by rfl

private theorem exists_int_dihedralAngle_add {n : ℕ} [NeZero n] (i j : ZMod n) :
    ∃ k : ℤ, dihedralAngle n i + dihedralAngle n j =
      dihedralAngle n (i + j) + k * (2 * Real.pi) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ ((i.val : ℤ) + (j.val : ℤ) - ((i + j).val : ℤ)) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  have hqR := congr_arg (Int.cast (R := ℝ)) hq
  push_cast at hqR
  refine ⟨q, ?_⟩
  simp only [dihedralAngle]
  field_simp [hn0]
  linarith

private theorem exists_int_dihedralAngle_sub {n : ℕ} [NeZero n] (i j : ZMod n) :
    ∃ k : ℤ, dihedralAngle n j - dihedralAngle n i =
      dihedralAngle n (j - i) + k * (2 * Real.pi) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ) - ((j - i).val : ℤ)) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  have hqR := congr_arg (Int.cast (R := ℝ)) hq
  push_cast at hqR
  refine ⟨q, ?_⟩
  simp only [dihedralAngle]
  field_simp [hn0]
  linarith

/-- Standard orthogonal 2D representation of $\mathcal{C}_{nv}$ (`DihedralGroup n`, $n \ge 1$) on
$\mathbb{R}^2$, sending `r i` to `rotPlane (2π i / n)` and `sr i` to `reflPlane (2π i / n)`. -/
noncomputable def dihedralPlaneRep (n : ℕ) [NeZero n] :
    Representation ℝ (DihedralGroup n) Plane where
  toFun
    | DihedralGroup.r i => rotPlane (dihedralAngle n i)
    | DihedralGroup.sr i => reflPlane (dihedralAngle n i)
  map_one' := by
    rw [DihedralGroup.one_def]
    simp [dihedralAngle]
    rfl
  map_mul' g₁ g₂ := by
    cases g₁ with
    | r i =>
      cases g₂ with
      | r j =>
        obtain ⟨k, hk⟩ := exists_int_dihedralAngle_add i j
        change rotPlane (dihedralAngle n (i + j)) =
          rotPlane (dihedralAngle n i) ∘ₗ rotPlane (dihedralAngle n j)
        rw [rotPlane_comp_rotPlane, hk, rotPlane_add_int_mul_two_pi]
      | sr j =>
        obtain ⟨k, hk⟩ := exists_int_dihedralAngle_sub i j
        change reflPlane (dihedralAngle n (j - i)) =
          rotPlane (dihedralAngle n i) ∘ₗ reflPlane (dihedralAngle n j)
        rw [rotPlane_comp_reflPlane, hk, reflPlane_add_int_mul_two_pi]
    | sr i =>
      cases g₂ with
      | r j =>
        obtain ⟨k, hk⟩ := exists_int_dihedralAngle_add i j
        change reflPlane (dihedralAngle n (i + j)) =
          reflPlane (dihedralAngle n i) ∘ₗ rotPlane (dihedralAngle n j)
        rw [reflPlane_comp_rotPlane, hk, reflPlane_add_int_mul_two_pi]
      | sr j =>
        obtain ⟨k, hk⟩ := exists_int_dihedralAngle_sub i j
        change rotPlane (dihedralAngle n (j - i)) =
          reflPlane (dihedralAngle n i) ∘ₗ reflPlane (dihedralAngle n j)
        rw [reflPlane_comp_reflPlane, hk, rotPlane_add_int_mul_two_pi]

@[simp]
theorem dihedralPlaneRep_r (n : ℕ) [NeZero n] (i : ZMod n) :
    dihedralPlaneRep n (DihedralGroup.r i) = rotPlane (dihedralAngle n i) := by
  rfl

@[simp]
theorem dihedralPlaneRep_sr (n : ℕ) [NeZero n] (i : ZMod n) :
    dihedralPlaneRep n (DihedralGroup.sr i) = reflPlane (dihedralAngle n i) := by
  rfl

theorem isOrthogonalRepresentation_dihedralPlaneRep (n : ℕ) [NeZero n] :
    IsOrthogonalRepresentation (dihedralPlaneRep n) := by
  rw [isOrthogonalRepresentation_iff]
  intro g x y
  cases g with
  | r i => exact inner_rotPlane _ x y
  | sr i => exact inner_reflPlane _ x y

/-- Canonical subgroup inclusion $\mathcal{C}_n = \mathrm{Multiplicative}(\mathrm{ZMod}\,n)
\hookrightarrow \mathcal{C}_{nv} = \mathrm{DihedralGroup}\,n$. -/
def cyclicToDihedral (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun g := DihedralGroup.r (Multiplicative.toAdd g)
  map_one' := DihedralGroup.r_zero
  map_mul' _ _ := (DihedralGroup.r_mul_r _ _).symm

@[simp]
theorem cyclicToDihedral_apply (n : ℕ) (g : Multiplicative (ZMod n)) :
    cyclicToDihedral n g = DihedralGroup.r (Multiplicative.toAdd g) := by rfl

/-- Standard orthogonal 2D representation of $\mathcal{C}_n$ (`Multiplicative (ZMod n)`). -/
noncomputable def cyclicPlaneRep (n : ℕ) [NeZero n] :
    Representation ℝ (Multiplicative (ZMod n)) Plane :=
  (dihedralPlaneRep n).comp (cyclicToDihedral n)

@[simp]
theorem cyclicPlaneRep_apply (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n)) :
    cyclicPlaneRep n g = rotPlane (dihedralAngle n (Multiplicative.toAdd g)) := by rfl

theorem cyclicPlaneRep_ofAdd (n : ℕ) [NeZero n] (i : ZMod n) :
    cyclicPlaneRep n (Multiplicative.ofAdd i) = rotPlane (dihedralAngle n i) := by rfl

theorem isOrthogonalRepresentation_cyclicPlaneRep (n : ℕ) [NeZero n] :
    IsOrthogonalRepresentation (cyclicPlaneRep n) := by
  rw [isOrthogonalRepresentation_iff]
  intro g x y; exact inner_rotPlane _ x y

/-- Reflection subgroup inclusion $\mathcal{C}_s = \mathrm{DihedralGroup}\,1 \hookrightarrow
\mathrm{DihedralGroup}\,n$ picking out the reflection `sr j`. -/
def reflSubgroupHom (n : ℕ) (j : ZMod n) : DihedralGroup 1 →* DihedralGroup n where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => DihedralGroup.sr j
  map_one' := rfl
  map_mul' g₁ g₂ := by cases g₁ <;> cases g₂ <;> simp

@[simp]
theorem reflSubgroupHom_r (n : ℕ) (j : ZMod n) (i : ZMod 1) :
    reflSubgroupHom n j (DihedralGroup.r i) = 1 := by rfl

@[simp]
theorem reflSubgroupHom_sr (n : ℕ) (j : ZMod n) (i : ZMod 1) :
    reflSubgroupHom n j (DihedralGroup.sr i) = DihedralGroup.sr j := by rfl

theorem dihedralPlaneRep_comp_reflSubgroupHom_zero (n : ℕ) [NeZero n] :
    (dihedralPlaneRep n).comp (reflSubgroupHom n 0) = dihedralPlaneRep 1 := by
  refine MonoidHom.ext fun g ↦ ?_
  cases g with
  | r i =>
    rw [Subsingleton.elim i 0, MonoidHom.comp_apply, reflSubgroupHom_r, map_one,
      DihedralGroup.r_zero, map_one]
  | sr i =>
    rw [Subsingleton.elim i 0, MonoidHom.comp_apply, reflSubgroupHom_sr, dihedralPlaneRep_sr,
      dihedralPlaneRep_sr]
    simp

/-- Subgroup inclusion $\mathcal{C}_{2v} = \mathrm{DihedralGroup}\,2 \hookrightarrow
\mathcal{C}_{4v} = \mathrm{DihedralGroup}\,4$ preserving horizontal and vertical mirrors. -/
def c2vToC4vHom : DihedralGroup 2 →* DihedralGroup 4 where
  toFun
    | DihedralGroup.r i => DihedralGroup.r (2 * (i.val : ZMod 4))
    | DihedralGroup.sr i => DihedralGroup.sr (2 * (i.val : ZMod 4))
  map_one' := by decide
  map_mul' g₁ g₂ := by
    cases g₁ <;> cases g₂ <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem c2vToC4vHom_r (i : ZMod 2) :
    c2vToC4vHom (DihedralGroup.r i) = DihedralGroup.r (2 * (i.val : ZMod 4)) := by rfl

@[simp]
theorem c2vToC4vHom_sr (i : ZMod 2) :
    c2vToC4vHom (DihedralGroup.sr i) = DihedralGroup.sr (2 * (i.val : ZMod 4)) := by rfl

theorem dihedralPlaneRep_comp_c2vToC4vHom :
    (dihedralPlaneRep 4).comp c2vToC4vHom = dihedralPlaneRep 2 := by
  have hangle : ∀ i : ZMod 2, dihedralAngle 4 (2 * (i.val : ZMod 4)) = dihedralAngle 2 i := by
    intro i; fin_cases i
    · change 2 * Real.pi * ((0 : ℕ) : ℝ) / (4 : ℝ) = 2 * Real.pi * ((0 : ℕ) : ℝ) / (2 : ℝ); norm_num
    · change 2 * Real.pi * ((2 : ℕ) : ℝ) / (4 : ℝ) = 2 * Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ); ring
  refine MonoidHom.ext fun g ↦ ?_
  cases g with
  | r i =>
    rw [MonoidHom.comp_apply, c2vToC4vHom_r, dihedralPlaneRep_r, dihedralPlaneRep_r, hangle i]
  | sr i =>
    rw [MonoidHom.comp_apply, c2vToC4vHom_sr, dihedralPlaneRep_sr, dihedralPlaneRep_sr, hangle i]

end PlaneIsometries

/-! ### Unshifted vertex/bar counts, Table 1 character evaluations, and planar bounds -/

/-- Number of vertices of $V$ left unshifted by $g \in \Gamma$ ($v_c$ or $v_\sigma$ in Table 1). -/
noncomputable def fixedVertexCount (V : Type*) [Finite V] {Γ : Type*} [Group Γ] [MulAction Γ V]
    (g : Γ) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  (Finset.univ.filter fun i : V ↦ g • i = i).card

section TableOneAndPlanarBounds

variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-- Number of bars of $G$ left unshifted by $g \in \Gamma$ ($e_2, e_n$, or $e_\sigma$ in Table 1).
-/
noncomputable def fixedEdgeCount [Finite V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G)
    (g : Γ) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  (Finset.univ.filter fun e : G.edgeSet ↦ smulEdge hG g e = e).card

@[simp]
theorem fixedVertexCount_eq_card_filter [Fintype V] [DecidableEq V] (g : Γ) :
    fixedVertexCount V g = (Finset.univ.filter fun i : V ↦ g • i = i).card := by
  dsimp [fixedVertexCount]; congr 1; ext i; simp

@[simp]
theorem fixedEdgeCount_eq_card_filter [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] (hG : IsGraphSymmetry Γ G) (g : Γ) :
    fixedEdgeCount hG g = (Finset.univ.filter fun e : G.edgeSet ↦ smulEdge hG g e = e).card := by
  dsimp [fixedEdgeCount]; congr 1; ext e; simp

theorem vertexPermRep_character_eq_fixedVertexCount [Finite V] (g : Γ) :
    (vertexPermRep V Γ).character g = (fixedVertexCount V g : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  rw [vertexPermRep_character]; rfl

theorem edgePermRep_character_eq_fixedEdgeCount [Finite V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) (g : Γ) :
    (edgePermRep hG).character g = (fixedEdgeCount hG g : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  rw [edgePermRep_character]; rfl

/-- **Table 1 (``) column $E$**: at the identity element $1 \in \Gamma$,
$\Gamma(m)(1) - \Gamma(s)(1) = 2v - e - 3 = k$. -/
theorem symmetry_extended_maxwell_one [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    (mechanismRep hG hτ hp).character 1 - (selfStressRep hG hτ hp).character 1 =
      (freedomNumber G : ℝ) := by
  classical
  rw [symmetry_extended_maxwell_rule hG hτ hp hspan 1, rotRep_character]
  have hv : (vertexPermRep V Γ).character 1 = (Nat.card V : ℝ) := by
    rw [vertexPermRep_character]; simp [Nat.card_eq_fintype_card]
  have he : (edgePermRep hG).character 1 = (Nat.card G.edgeSet : ℝ) := by
    rw [edgePermRep_character]; simp [Nat.card_eq_fintype_card]
  have hτ1 : τ.character 1 = 2 := by
    rw [Representation.char_one, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  rw [hv, he, hτ1, show LinearMap.det (τ 1) = 1 by simp, freedomNumber_def]
  push_cast; ring

/-- **Table 1 (``) rotation formula**: if $\tau(g) = \mathrm{rotPlane}\,\theta$,
$\Gamma(m)(g) - \Gamma(s)(g) = 2 v_c \cos\theta - e_g - (2\cos\theta + 1)$. -/
theorem symmetry_extended_maxwell_rotPlane [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    {g : Γ} {θ : ℝ} (hτg : τ g = rotPlane θ) :
    (mechanismRep hG hτ hp).character g - (selfStressRep hG hτ hp).character g =
      2 * (fixedVertexCount V g : ℝ) * Real.cos θ - (fixedEdgeCount hG g : ℝ) -
        (2 * Real.cos θ + 1) := by
  have htr : τ.character g = 2 * Real.cos θ := by
    change LinearMap.trace ℝ Plane (τ g) = _; rw [hτg, trace_rotPlane]
  have hrot : (rotRep hτ).character g = 1 := by rw [rotRep_character, hτg, det_rotPlane]
  rw [symmetry_extended_maxwell_rule hG hτ hp hspan g,
    vertexPermRep_character_eq_fixedVertexCount, edgePermRep_character_eq_fixedEdgeCount,
    htr, hrot]
  ring

/-- **Table 1 (``) column $C_2$**: if $\tau(g) = \mathrm{rotPlane}\,\pi$,
$\Gamma(m)(g) - \Gamma(s)(g) = -2 v_c - e_2 + 1$. -/
theorem symmetry_extended_maxwell_halfTurn [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    {g : Γ} (hτg : τ g = rotPlane Real.pi) :
    (mechanismRep hG hτ hp).character g - (selfStressRep hG hτ hp).character g =
      -2 * (fixedVertexCount V g : ℝ) - (fixedEdgeCount hG g : ℝ) + 1 := by
  rw [symmetry_extended_maxwell_rotPlane hG hτ hp hspan hτg, Real.cos_pi]; ring

/-- **Table 1 (``) column $\sigma$**: if $\tau(g) = \mathrm{reflPlane}\,\theta$,
$\Gamma(m)(g) - \Gamma(s)(g) = -e_\sigma + 1$. -/
theorem symmetry_extended_maxwell_reflPlane [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    {g : Γ} {θ : ℝ} (hτg : τ g = reflPlane θ) :
    (mechanismRep hG hτ hp).character g - (selfStressRep hG hτ hp).character g =
      -(fixedEdgeCount hG g : ℝ) + 1 := by
  have htr : τ.character g = 0 := by
    change LinearMap.trace ℝ Plane (τ g) = _; rw [hτg, trace_reflPlane]
  have hrot : (rotRep hτ).character g = -1 := by rw [rotRep_character, hτg, det_reflPlane]
  rw [symmetry_extended_maxwell_rule hG hτ hp hspan g, edgePermRep_character_eq_fixedEdgeCount,
    htr, hrot]
  ring

/-- Only the origin $0 \in \mathbb{R}^2$ is fixed by a nontrivial rotation ($\cos\theta \ne 1$). -/
theorem rotPlane_fixed_eq_zero {θ : ℝ} (hcos : Real.cos θ ≠ 1) {x : Plane}
    (hx : rotPlane θ x = x) : x = 0 := by
  have h0 : Real.cos θ * x 0 - Real.sin θ * x 1 = x 0 := congr_arg (· 0) hx
  have h1 : Real.sin θ * x 0 + Real.cos θ * x 1 = x 1 := congr_arg (· 1) hx
  have hcs := Real.cos_sq_add_sin_sq θ
  have h0' : (Real.cos θ - 1) * x 0 - Real.sin θ * x 1 = 0 := by linarith
  have h1' : Real.sin θ * x 0 + (Real.cos θ - 1) * x 1 = 0 := by linarith
  have hsum : 2 * (1 - Real.cos θ) * (x 0 ^ 2 + x 1 ^ 2) = 0 := by
    linear_combination
      -(x 0 ^ 2 + x 1 ^ 2) * hcs +
      ((Real.cos θ - 1) * x 0 - Real.sin θ * x 1) * h0' +
      (Real.sin θ * x 0 + (Real.cos θ - 1) * x 1) * h1'
  have hne : 2 * (1 - Real.cos θ) ≠ 0 := fun h ↦ hcos (by linarith)
  have hnorm0 : x 0 ^ 2 + x 1 ^ 2 = 0 := (mul_eq_zero.mp hsum).resolve_left hne
  ext c; fin_cases c <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- A vertex $i$ is fixed by a nontrivial rotation $g$ if and only if $p(i) = 0$. -/
theorem fixed_vertex_iff_eq_zero_of_rotPlane {τ : Representation ℝ Γ Plane}
    {p : V → Plane} (hp_inj : Function.Injective p) (hp : IsEquivariantConfig τ p)
    {g : Γ} {θ : ℝ} (hτg : τ g = rotPlane θ) (hcos : Real.cos θ ≠ 1) (i : V) :
    g • i = i ↔ p i = 0 :=
  ⟨fun hi ↦ rotPlane_fixed_eq_zero hcos (by rw [← hτg, ← hp g i, hi]),
   fun hp0 ↦ hp_inj (by rw [hp g i, hp0, map_zero])⟩

/-- **Planar bound $v_c \le 1$** (Section 2.4, line 464): at most one vertex of an injective
equivariant configuration can lie at the center of rotation. -/
theorem fixedVertexCount_le_one_of_rotPlane [Finite V] {τ : Representation ℝ Γ Plane}
    {p : V → Plane} (hp_inj : Function.Injective p) (hp : IsEquivariantConfig τ p)
    {g : Γ} {θ : ℝ} (hτg : τ g = rotPlane θ) (hcos : Real.cos θ ≠ 1) :
    fixedVertexCount V g ≤ 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  change (Finset.univ.filter fun i : V ↦ g • i = i).card ≤ 1
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp hτg hcos] at hi hj
  exact hp_inj (hi.trans hj.symm)

/-- Any two nontrivial rotations fix the exact same set of vertices (namely $\{i \mid p(i) = 0\}$),
so $v_c$ is independent of the choice of nontrivial rotation. -/
theorem fixedVertexCount_eq_of_rotPlane [Finite V] {τ : Representation ℝ Γ Plane}
    {p : V → Plane} (hp_inj : Function.Injective p) (hp : IsEquivariantConfig τ p)
    {g₁ g₂ : Γ} {θ₁ θ₂ : ℝ} (h₁ : τ g₁ = rotPlane θ₁) (hcos₁ : Real.cos θ₁ ≠ 1)
    (h₂ : τ g₂ = rotPlane θ₂) (hcos₂ : Real.cos θ₂ ≠ 1) :
    fixedVertexCount V g₁ = fixedVertexCount V g₂ := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  change (Finset.univ.filter fun i : V ↦ g₁ • i = i).card =
    (Finset.univ.filter fun i : V ↦ g₂ • i = i).card
  congr 1; ext i
  simp [fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp h₁ hcos₁,
    fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp h₂ hcos₂]

/-- If an edge $s(i, j)$ is unshifted by a half-turn $g$ ($\tau(g) = \mathrm{rotPlane}\,\pi$), then
$p(j) = -p(i)$ and the origin $0 \in \mathbb{R}^2$ lies on the open segment of the bar. -/
theorem zero_mem_openSegment_of_smulEdge_halfTurn {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
    {p : V → Plane} (hp_inj : Function.Injective p) (hp : IsEquivariantConfig τ p)
    {g : Γ} (hτg : τ g = rotPlane Real.pi) {i j : V} (hij : G.Adj i j)
    (hfix : smulEdge hG g ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ =
      ⟨s(i, j), G.mem_edgeSet.mpr hij⟩) :
    (0 : Plane) ∈ openSegment ℝ (p i) (p j) := by
  rw [smulEdge_mk] at hfix
  have hsym : s(g • i, g • j) = s(i, j) := congr_arg Subtype.val hfix
  rw [Sym2.eq_iff] at hsym
  have hcos_pi : Real.cos Real.pi ≠ 1 := by rw [Real.cos_pi]; norm_num
  rcases hsym with ⟨hgi, hgj⟩ | ⟨hgi, _⟩
  · have hi0 := (fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp hτg hcos_pi i).mp hgi
    have hj0 := (fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp hτg hcos_pi j).mp hgj
    exact False.elim (hij.ne (hp_inj (hi0.trans hj0.symm)))
  · have hpj : p j = -p i := by
      have h := hp g i
      rw [hgi, hτg, rotPlane_pi, LinearMap.neg_apply, LinearMap.id_apply] at h
      exact h
    rw [openSegment_eq_image_lineMap, Set.mem_image]
    refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
    ext c; simp [AffineMap.lineMap_apply_module, hpj]; ring

/-- **Planar half-turn bound $v_c + e_2 \le 1$** (Section 2.4, line 469 & Section 3.2, line 785):
in any planar framework, at most one structural component (either one vertex at $0$ or one bar
bisected at $0$, never both) is unshifted by a half-turn $C_2$. -/
theorem fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one [Finite V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
    {p : V → Plane} (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig τ p)
    {g : Γ} (hτg : τ g = rotPlane Real.pi) :
    fixedVertexCount V g + fixedEdgeCount hG g ≤ 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  have hnc := isNonCrossingBars_iff.mp hpl.isNonCrossingBars
  have hcos_pi : Real.cos Real.pi ≠ 1 := by rw [Real.cos_pi]; norm_num
  have hvc_le := fixedVertexCount_le_one_of_rotPlane hpl.injective hp hτg hcos_pi
  have he2_le : fixedEdgeCount hG g ≤ 1 := by
    change (Finset.univ.filter fun e : G.edgeSet ↦ smulEdge hG g e = e).card ≤ 1
    rw [Finset.card_le_one]
    rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    by_contra hne
    induction e₁ using Sym2.ind with
    | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
        have hij₁ : G.Adj i₁ j₁ := G.mem_edgeSet.mp he₁
        have hij₂ : G.Adj i₂ j₂ := G.mem_edgeSet.mp he₂
        have hne_val : s(i₁, j₁) ≠ s(i₂, j₂) := fun h ↦ hne (Subtype.ext h)
        exact Set.disjoint_left.mp (hnc.1 hij₁ hij₂ hne_val)
          (zero_mem_openSegment_of_smulEdge_halfTurn hG hpl.injective hp hτg hij₁ h₁)
          (zero_mem_openSegment_of_smulEdge_halfTurn hG hpl.injective hp hτg hij₂ h₂)
  by_cases he0 : fixedEdgeCount hG g = 0
  · omega
  · have he_pos : 0 < (Finset.univ.filter fun e : G.edgeSet ↦ smulEdge hG g e = e).card := by
      simpa [fixedEdgeCount] using Nat.pos_of_ne_zero he0
    obtain ⟨⟨e, he⟩, hmem⟩ := Finset.card_pos.mp he_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hvc0 : fixedVertexCount V g = 0 := by
      change (Finset.univ.filter fun k : V ↦ g • k = k).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      have hk0 : p k = 0 :=
        (fixed_vertex_iff_eq_zero_of_rotPlane hpl.injective hp hτg hcos_pi k).mp hk
      revert he hmem
      refine Sym2.ind (fun i j he hmem ↦ ?_) e
      have hij : G.Adj i j := G.mem_edgeSet.mp he
      have h0 := zero_mem_openSegment_of_smulEdge_halfTurn hG hpl.injective hp hτg hij hmem
      exact hnc.2 k hij (hk0 ▸ h0)
    omega

/-- **Rotation bar-shifting theorem ($e_n = 0$ for $n \ge 3$)** (Section 2.4, line 469): any
rotation with $\cos\theta \notin \{1, -1\}$ shifts every bar of an injective equivariant
framework. -/
theorem fixedEdgeCount_rotPlane_eq_zero [Finite V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
    {p : V → Plane} (hp_inj : Function.Injective p) (hp : IsEquivariantConfig τ p)
    {g : Γ} {θ : ℝ} (hτg : τ g = rotPlane θ) (hcos1 : Real.cos θ ≠ 1)
    (hcos_neg1 : Real.cos θ ≠ -1) :
    fixedEdgeCount hG g = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  change (Finset.univ.filter fun e : G.edgeSet ↦ smulEdge hG g e = e).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨e, he⟩ hmem_univ hfix
  clear hmem_univ; revert he hfix
  refine Sym2.ind (fun i j he hfix ↦ ?_) e
  have hij : G.Adj i j := G.mem_edgeSet.mp he
  rw [smulEdge_mk] at hfix
  have hsym : s(g • i, g • j) = s(i, j) := congr_arg Subtype.val hfix
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨hgi, hgj⟩ | ⟨hgi, hgj⟩
  · have hi0 := (fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp hτg hcos1 i).mp hgi
    have hj0 := (fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp hτg hcos1 j).mp hgj
    exact hij.ne (hp_inj (hi0.trans hj0.symm))
  · have hg2 : (g * g) • i = i := by rw [mul_smul, hgi, hgj]
    have hτg2 : τ (g * g) = rotPlane (θ + θ) := by
      rw [map_mul, Module.End.mul_eq_comp, hτg, rotPlane_comp_rotPlane]
    have hcos2 : Real.cos (θ + θ) ≠ 1 := by
      intro h2
      have hsq : Real.cos θ ^ 2 = 1 := by
        have h := Real.cos_two_mul θ; rw [← two_mul] at h2; linarith
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact hcos1 h
      · exact hcos_neg1 h
    have hi0 := (fixed_vertex_iff_eq_zero_of_rotPlane hp_inj hp hτg2 hcos2 i).mp hg2
    have hj0 : p j = 0 := by rw [← hgi, hp g i, hi0, map_zero]
    exact hij.ne (hp_inj (hi0.trans hj0.symm))

/-- **Half-turn bar-shifting under $C_n$ ($n \ge 3$ even)** (Section 3.3, line 802 & Section 3.5,
line 1150): if a half-turn $g_2$ commutes with a rotation $g_n$ satisfying $\cos\theta \notin
\{1, -1\}$ on a planar framework, then $e_2 = 0$. -/
theorem fixedEdgeCount_halfTurn_eq_zero_of_comm_rot [Finite V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
    {p : V → Plane} (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig τ p)
    {g₂ gn : Γ} (hcomm : Commute g₂ gn) (hτ₂ : τ g₂ = rotPlane Real.pi)
    {θ : ℝ} (hτn : τ gn = rotPlane θ) (hcos1 : Real.cos θ ≠ 1) (hcos_neg1 : Real.cos θ ≠ -1) :
    fixedEdgeCount hG g₂ = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  have hen0 := fixedEdgeCount_rotPlane_eq_zero hG hpl.injective hp hτn hcos1 hcos_neg1
  have hle1 := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp hτ₂
  by_contra hne0
  have hpos : 0 < (Finset.univ.filter fun e : G.edgeSet ↦ smulEdge hG g₂ e = e).card := by
    simpa [fixedEdgeCount] using Nat.pos_of_ne_zero hne0
  obtain ⟨e, he_mem⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
  let e' : G.edgeSet := smulEdge hG gn e
  have he'_fix : smulEdge hG g₂ e' = e' := by
    dsimp [e']; rw [← smulEdge_mul, hcomm.eq, smulEdge_mul, he_mem]
  have hne_e : e' ≠ e := by
    intro heq
    have hpos_n : 0 < fixedEdgeCount hG gn := by
      change 0 < (Finset.univ.filter fun x : G.edgeSet ↦ smulEdge hG gn x = x).card
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, heq⟩⟩
    omega
  have hcard2 : 2 ≤ fixedEdgeCount hG g₂ := by
    change 2 ≤ (Finset.univ.filter fun x : G.edgeSet ↦ smulEdge hG g₂ x = x).card
    exact Finset.one_lt_card.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'_fix⟩,
      e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_mem⟩, hne_e⟩
  omega

end TableOneAndPlanarBounds

/-! ### Appendix Proposition 1 (``) and $n = 2$ boundary counterexample -/

section AppendixPropOne

/-- Standard primitive $n$-th root of unity $\epsilon_n = e^{2\pi i / n} \in \mathbb{C}$. -/
noncomputable def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

theorem rootOfUnity_def (n : ℕ) :
    rootOfUnity n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by rfl

theorem isPrimitiveRoot_rootOfUnity {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (rootOfUnity n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- Geometric-sum vanishing $\sum_{j=0}^{n-1} \epsilon_n^{k j} = 0$ whenever $n \nmid k$. -/
theorem sum_rootOfUnity_pow_eq_zero {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : ¬ n ∣ k) :
    (∑ j ∈ Finset.range n, rootOfUnity n ^ (k * j)) = 0 := by
  have hprim : IsPrimitiveRoot (rootOfUnity n) n := Complex.isPrimitiveRoot_exp n hn
  have hne1 : rootOfUnity n ^ k ≠ 1 := fun h1 ↦ hk ((hprim.pow_eq_one_iff_dvd k).mp h1)
  have hpow : (rootOfUnity n ^ k) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  have hrew : (∑ j ∈ Finset.range n, rootOfUnity n ^ (k * j)) =
      ∑ j ∈ Finset.range n, (rootOfUnity n ^ k) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ pow_mul (rootOfUnity n) k j
  rw [hrew, geom_sum_eq hne1 n, hpow, sub_self, zero_div]

/-- When $n \mid k$, $\sum_{j=0}^{n-1} \epsilon_n^{k j} = n$. -/
theorem sum_rootOfUnity_pow_eq_natCast {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : n ∣ k) :
    (∑ j ∈ Finset.range n, rootOfUnity n ^ (k * j)) = (n : ℂ) := by
  have hprim : IsPrimitiveRoot (rootOfUnity n) n := Complex.isPrimitiveRoot_exp n hn
  have heq1 : rootOfUnity n ^ k = 1 := (hprim.pow_eq_one_iff_dvd k).mpr hk
  have hrew : (∑ j ∈ Finset.range n, rootOfUnity n ^ (k * j)) =
      ∑ j ∈ Finset.range n, (1 : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul, heq1, one_pow]
  rw [hrew, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Sharp all-$n$ identity for $\sum_{j=0}^{n-1} \epsilon_n^{t j} \cos(2\pi j / n)$ for any
$n \ge 1$ and $t \in \{1, \dots, n - 1\}$. -/
theorem sum_rootOfUnity_pow_mul_cos_general {n t : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t ≤ n - 1) :
    (∑ j ∈ Finset.range n,
      rootOfUnity n ^ (t * j) * (Real.cos ((j : ℝ) * (2 * Real.pi) / (n : ℝ)) : ℂ)) =
      (if t = 1 then (n : ℂ) / 2 else 0) + (if t = n - 1 then (n : ℂ) / 2 else 0) := by
  have hn0 : n ≠ 0 := by omega
  have hprim : IsPrimitiveRoot (rootOfUnity n) n := Complex.isPrimitiveRoot_exp n hn0
  have hterm : ∀ j : ℕ,
      rootOfUnity n ^ (t * j) * (Real.cos ((j : ℝ) * (2 * Real.pi) / (n : ℝ)) : ℂ) =
        (rootOfUnity n ^ ((t + 1) * j) + rootOfUnity n ^ ((t + n - 1) * j)) / 2 := by
    intro j
    rw [Complex.ofReal_cos]
    have h2cos := Complex.two_cos (((j : ℝ) * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ)
    have hcos_eq : Complex.cos (((j : ℝ) * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) =
        (rootOfUnity n ^ j + rootOfUnity n ^ ((n - 1) * j)) / 2 := by
      have hexp_pos :
          Complex.exp ((((j : ℝ) * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
            rootOfUnity n ^ j := by
        rw [rootOfUnity, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hexp_neg :
          Complex.exp (-(((j : ℝ) * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
            rootOfUnity n ^ ((n - 1) * j) := by
        have hsub : j + (n - 1) * j = n * j := by
          have h1n : 1 + (n - 1) = n := by omega
          calc j + (n - 1) * j = (1 + (n - 1)) * j := by ring
            _ = n * j := by rw [h1n]
        have h1 : rootOfUnity n ^ j * rootOfUnity n ^ ((n - 1) * j) = 1 := by
          rw [← pow_add, hsub, pow_mul, hprim.pow_eq_one, one_pow]
        have h2 : Complex.exp ((((j : ℝ) * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((j : ℝ) * (2 * Real.pi) / (n : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
        rw [hexp_pos] at h2
        exact mul_left_cancel₀ (pow_ne_zero j (Complex.exp_ne_zero _)) (h2.trans h1.symm)
      apply mul_left_cancel₀ (two_ne_zero' ℂ)
      rw [h2cos, hexp_pos, hexp_neg, mul_div_cancel₀ _ (two_ne_zero' ℂ)]
    rw [hcos_eq]
    have hp1 : rootOfUnity n ^ (t * j) * rootOfUnity n ^ j = rootOfUnity n ^ ((t + 1) * j) := by
      rw [← pow_add]; congr 1; ring
    have hp2 : rootOfUnity n ^ (t * j) * rootOfUnity n ^ ((n - 1) * j) =
        rootOfUnity n ^ ((t + n - 1) * j) := by
      have htn : t + (n - 1) = t + n - 1 := by omega
      rw [← pow_add, ← add_mul, htn]
    calc rootOfUnity n ^ (t * j) * ((rootOfUnity n ^ j + rootOfUnity n ^ ((n - 1) * j)) / 2)
      _ = (rootOfUnity n ^ (t * j) * rootOfUnity n ^ j +
            rootOfUnity n ^ (t * j) * rootOfUnity n ^ ((n - 1) * j)) / 2 := by ring
      _ = (rootOfUnity n ^ ((t + 1) * j) + rootOfUnity n ^ ((t + n - 1) * j)) / 2 := by
            rw [hp1, hp2]
  simp_rw [hterm, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  have hs1 : (∑ j ∈ Finset.range n, rootOfUnity n ^ ((t + 1) * j)) / 2 =
      if t = n - 1 then (n : ℂ) / 2 else 0 := by
    by_cases htn : t = n - 1
    · subst htn
      have h1n : n - 1 + 1 = n := by omega
      simp only [↓reduceIte]; rw [h1n, sum_rootOfUnity_pow_eq_natCast hn0 (dvd_refl n)]
    · have hndvd : ¬ n ∣ (t + 1) := fun hdvd ↦ by
        have := Nat.le_of_dvd (by omega) hdvd; omega
      simp only [htn, ↓reduceIte]; rw [sum_rootOfUnity_pow_eq_zero hn0 hndvd, zero_div]
  have hs2 : (∑ j ∈ Finset.range n, rootOfUnity n ^ ((t + n - 1) * j)) / 2 =
      if t = 1 then (n : ℂ) / 2 else 0 := by
    by_cases ht_one : t = 1
    · subst ht_one
      have h1n : 1 + n - 1 = n := by omega
      simp only [↓reduceIte]; rw [h1n, sum_rootOfUnity_pow_eq_natCast hn0 (dvd_refl n)]
    · have hndvd : ¬ n ∣ (t + n - 1) := by
        rintro ⟨q, hq⟩
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · rcases eq_or_ne q 1 with rfl | hq1
          · omega
          · have : n * 2 ≤ n * q := Nat.mul_le_mul_left n (by omega : 2 ≤ q); omega
      simp only [ht_one, ↓reduceIte]; rw [sum_rootOfUnity_pow_eq_zero hn0 hndvd, zero_div]
  rw [hs1, hs2, add_comm]

/-- **Appendix Proposition 1** (``, lines 2453--2457, with the standing Section
3.3 hypothesis $n \ge 3$ made explicit): for $n \ge 3$ and $t \in \{1, \dots, n - 1\}$,
$\sum_{j=0}^{n-1} \epsilon_n^{t j} \cos(2\pi j / n) = n / 2$ if $t = 1$ or $t = n - 1$, and $0$
otherwise. -/
theorem sum_rootOfUnity_pow_mul_cos_eq {n t : ℕ} (hn : 3 ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 1) :
    (∑ j ∈ Finset.range n,
      rootOfUnity n ^ (t * j) * (Real.cos ((j : ℝ) * (2 * Real.pi) / (n : ℝ)) : ℂ)) =
      if t = 1 ∨ t = n - 1 then (n : ℂ) / 2 else 0 := by
  rw [sum_rootOfUnity_pow_mul_cos_general (by omega) ht1 ht2]
  by_cases h1 : t = 1
  · have hnot : 1 ≠ n - 1 := by omega
    simp only [h1, hnot, true_or, ↓reduceIte, add_zero]
  · by_cases h2 : t = n - 1
    · have hnot : n - 1 ≠ 1 := by omega
      simp only [h2, hnot, or_true, ↓reduceIte, zero_add]
    · simp only [h1, h2, or_self, ↓reduceIte, add_zero]

/-- **Boundary counterexample at $n = 2, t = 1$** (`README.md#formalization-notes`):
$t = 1 \in \{1, \dots, 2 - 1\}$
satisfies $t = 1 = n - 1$, and $\sum_{j=0}^1 \epsilon_2^{1 \cdot j} \cos(2\pi j / 2) = 2 \ne
2 / 2 = 1$. -/
theorem sum_rootOfUnity_pow_mul_cos_two_counterexample :
    (∑ j ∈ Finset.range 2,
      rootOfUnity 2 ^ (1 * j) * (Real.cos ((j : ℝ) * (2 * Real.pi) / (2 : ℝ)) : ℂ)) = 2 ∧
    ((2 : ℂ) ≠ (2 : ℂ) / 2) := by
  have h := sum_rootOfUnity_pow_mul_cos_general (n := 2) (t := 1) (by omega) (by omega) (by omega)
  norm_num at h ⊢
  exact h

end AppendixPropOne

end Papers.arxiv_2108_06620
