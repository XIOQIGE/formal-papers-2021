module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Dyson Cranks, Orthogonal Groups in Dimension 2, and the Order-6 Subgroup

Formalizes Dyson cranks, the bilinear orthogonal group $\mathcal{O}_2(A)$ and its
rotation-reflection parametrization, the circle $\mathcal{A}_k$, the ellipse $\mathcal{B}_k$,
the integral solution set $\mathcal{U}_k$ of $x^2 + 3y^2 = k$, the conjugation isomorphism
$\mathcal{O}_2(\mathbb{R}) \simeq \mathcal{O}_2(D)$ for $D = \mathrm{diag}(1, 3)$, and the
order-$6$ cyclic subgroup $G = \langle R \rangle \le \mathcal{O}_2(D)$ under standard Lean axioms.

## Main declarations

- `IsCrank`, `IsCrank.card_mul_eq`, `IsCrank.card_dvd`: Dyson cranks and fiber divisibility.
- `orthogonalGroupOf`, `orthogonalGroupOfOneEquiv`, `rotReflMatrix`,
  `mem_orthogonalGroup_fin_two_iff`: $\mathcal{O}_2(A)$ and $\mathcal{O}_2(\mathbb{R})$.
- `circleSet`, `ellipseSet`, `intSolSet`, `intSolCount`, `intSolFinset`,
  `mem_circleSet_iff_dotProduct`, `mem_ellipseSet_iff_dotProduct_dMat`: solution sets.
- `dMat`, `pMat`, `orthogonalGroupOneEquivD`, `dRotReflMatrix`, `mem_orthogonalGroupOf_dMat_iff`,
  `circleEquivEllipse`, `circleEquivEllipse_smul`: conjugation to $\mathcal{O}_2(D)$.
- `diagOneNegOne`, `erratum_orthogonalGroup_unedited_param`: reflection counterexample.
- `rMat`, `orderOf_rMat`, `crankG`, `isCyclic_crankG`, `natCard_crankG`,
  `crankG_smul_ellipseSet_eq_self_iff`: the order-$6$ cyclic subgroup acting freely on
  $\mathcal{B}_k$.

## Source correspondence

- `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`):
  - Section 1, : `IsCrank`,
    `IsCrank.card_mul_eq`, `intSolSet`, `intSolCount`.
  - Section 2, setup and proof of Theorem 2.1:
    `orthogonalGroupOf`, `rotReflMatrix`, `mem_orthogonalGroup_fin_two_iff`,
    `mem_circleSet_iff_dotProduct`, `mem_ellipseSet_iff_dotProduct_dMat`,
    `orthogonalGroupOneEquivD`, `mem_orthogonalGroupOf_dMat_iff`, `circleEquivEllipse`,
    `circleEquivEllipse_smul`, `rMat`, `crankG`, `crankG_smul_ellipseSet_eq_self_iff`.

## Formalization Notes

- In `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`, lines 523 and 527), the displayed matrix
  parametrizations of $\mathcal{O}_2(\mathbb{R})$ and $\mathcal{O}_2(D)$ write $\cos\theta$ in
  entry $(2, 2)$, omitting $\varepsilon \in \{-1, 1\}$. The reflection $\mathrm{diag}(1, -1)$
  lies in both groups yet cannot be written with equal diagonal entries
  (`erratum_orthogonalGroup_unedited_param`); the repaired $(2, 2)$ entry is
  $\varepsilon \cos\theta$ (`rotReflMatrix`, `dRotReflMatrix`).
-/

public section

namespace Papers.arxiv_2101_01512

open Matrix

/-! ### Dyson cranks -/

/-- A map `c : A → B` from a finite type `A` is a Dyson crank if all fibers have equal
cardinality. -/
def IsCrank {A B : Type*} (c : A → B) : Prop :=
  Finite A ∧ ∀ b₁ b₂ : B, Nat.card (c ⁻¹' {b₁}) = Nat.card (c ⁻¹' {b₂})
theorem isCrank_def {A B : Type*} (c : A → B) :
    IsCrank c ↔ Finite A ∧ ∀ b₁ b₂ : B, Nat.card (c ⁻¹' {b₁}) = Nat.card (c ⁻¹' {b₂}) := (Iff.rfl)
@[simp, grind =] theorem isCrank_iff {A B : Type*} (c : A → B) :
    IsCrank c ↔ Finite A ∧ ∀ b₁ b₂ : B, Nat.card (c ⁻¹' {b₁}) = Nat.card (c ⁻¹' {b₂}) := (Iff.rfl)

/-- The domain of a Dyson crank is finite. -/
theorem IsCrank.finite {A B : Type*} {c : A → B} (hc : IsCrank c) : Finite A := hc.1
/-- Any two fibers of a Dyson crank have equal cardinality. -/
theorem IsCrank.card_fiber_eq {A B : Type*} {c : A → B} (hc : IsCrank c) (b₁ b₂ : B) :
    Nat.card (c ⁻¹' {b₁}) = Nat.card (c ⁻¹' {b₂}) := hc.2 b₁ b₂

/-- For a Dyson crank `c : A → B`, `Nat.card A = Nat.card B * Nat.card (c ⁻¹' {b₀})`. -/
theorem IsCrank.card_mul_eq {A B : Type*} {c : A → B} (hc : IsCrank c) (b₀ : B) :
    Nat.card A = Nat.card B * Nat.card (c ⁻¹' {b₀}) := by
  classical
  have _ : Finite A := hc.1
  by_cases hA : IsEmpty A
  · have _ : IsEmpty (c ⁻¹' {b₀}) := ⟨fun x ↦ hA.false x.1⟩; simp [Nat.card_of_isEmpty]
  · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hA
    have hpos0 : 0 < Nat.card (c ⁻¹' {c a₀}) := (Set.natCard_pos (Set.toFinite _)).2 ⟨a₀, rfl⟩
    have hsurj : Function.Surjective c := fun b ↦ by
      obtain ⟨a, ha⟩ := (Set.natCard_pos (Set.toFinite _)).1 (hc.card_fiber_eq b (c a₀) ▸ hpos0)
      exact ⟨a, ha⟩
    have _ : Finite B := Finite.of_surjective c hsurj
    let _ : Fintype B := Fintype.ofFinite B
    have _ : ∀ b : B, Finite (c ⁻¹' {b}) := fun _ ↦ Subtype.finite
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv c).symm, Nat.card_sigma]
    simp_rw [show ∀ b : B, Nat.card {x // c x = b} = Nat.card (c ⁻¹' {b₀}) from
      fun b ↦ hc.card_fiber_eq b b₀]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- The cardinality of the codomain of a Dyson crank divides the cardinality of its domain. -/
theorem IsCrank.card_dvd {A B : Type*} {c : A → B} (hc : IsCrank c) :
    Nat.card B ∣ Nat.card A := by
  by_cases hB : IsEmpty B
  · have _ : IsEmpty A := ⟨fun a ↦ hB.false (c a)⟩; simp [Nat.card_of_isEmpty]
  · obtain ⟨b₀⟩ := not_isEmpty_iff.mp hB; exact ⟨Nat.card (c ⁻¹' {b₀}), hc.card_mul_eq b₀⟩

/-! ### Orthogonal groups in dimension 2 -/

/-- The orthogonal subgroup `{Q ∈ GL₂(ℝ) | Qᵀ A Q = A}` preserving the bilinear form of `A`. -/
def orthogonalGroupOf (A : Matrix (Fin 2) (Fin 2) ℝ) : Subgroup (GL (Fin 2) ℝ) where
  carrier := {Q | (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A * (Q : Matrix (Fin 2) (Fin 2) ℝ) = A}
  mul_mem' {P Q} hP hQ := by
    simp only [Set.mem_ofPred_eq, GeneralLinearGroup.coe_mul, transpose_mul] at hP hQ ⊢
    calc (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (P : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A *
        ((P : Matrix (Fin 2) (Fin 2) ℝ) * (Q : Matrix (Fin 2) (Fin 2) ℝ))
      _ = (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * ((P : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A *
            (P : Matrix (Fin 2) (Fin 2) ℝ)) * (Q : Matrix (Fin 2) (Fin 2) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hP, hQ]
  one_mem' := by simp
  inv_mem' {Q} hQ := by
    simp only [Set.mem_ofPred_eq] at hQ ⊢
    have hmul : (Q : Matrix (Fin 2) (Fin 2) ℝ) * (Q⁻¹ : GL (Fin 2) ℝ).val = 1 := by
      rw [← GeneralLinearGroup.coe_mul, mul_inv_cancel, GeneralLinearGroup.coe_one]
    have htmul : (Q⁻¹ : GL (Fin 2) ℝ).valᵀ * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
      rw [← transpose_mul, hmul, transpose_one]
    calc (Q⁻¹ : GL (Fin 2) ℝ).valᵀ * A * (Q⁻¹ : GL (Fin 2) ℝ).val
      _ = (Q⁻¹ : GL (Fin 2) ℝ).valᵀ * ((Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A *
            (Q : Matrix (Fin 2) (Fin 2) ℝ)) * (Q⁻¹ : GL (Fin 2) ℝ).val := by rw [hQ]
      _ = ((Q⁻¹ : GL (Fin 2) ℝ).valᵀ * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * A *
            ((Q : Matrix (Fin 2) (Fin 2) ℝ) * (Q⁻¹ : GL (Fin 2) ℝ).val) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [htmul, hmul, one_mul, mul_one]
theorem orthogonalGroupOf_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (orthogonalGroupOf A : Set (GL (Fin 2) ℝ)) =
      {Q : GL (Fin 2) ℝ |
        (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A * (Q : Matrix (Fin 2) (Fin 2) ℝ) = A} := (rfl)
@[simp, grind =] theorem mem_orthogonalGroupOf_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {Q : GL (Fin 2) ℝ} : Q ∈ orthogonalGroupOf A ↔
      (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A * (Q : Matrix (Fin 2) (Fin 2) ℝ) = A := (Iff.rfl)
/-- Membership in `orthogonalGroupOf 1` matches `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
@[grind =] theorem mem_orthogonalGroupOf_one_iff {Q : GL (Fin 2) ℝ} :
    Q ∈ orthogonalGroupOf 1 ↔
      (Q : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroupOf_iff, mul_one, Matrix.mem_orthogonalGroup_iff']

/-- Multiplicative equivalence `orthogonalGroupOf 1 ≃* Matrix.orthogonalGroup (Fin 2) ℝ`. -/
def orthogonalGroupOfOneEquiv : orthogonalGroupOf 1 ≃* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun Q := ⟨(Q.1 : Matrix (Fin 2) (Fin 2) ℝ), mem_orthogonalGroupOf_one_iff.1 Q.2⟩
  invFun Q := ⟨⟨Q.1, Q.1ᵀ, (Matrix.mem_orthogonalGroup_iff _ _).1 Q.2,
    (Matrix.mem_orthogonalGroup_iff' _ _).1 Q.2⟩, mem_orthogonalGroupOf_one_iff.2 Q.2⟩
  left_inv _ := Subtype.ext <| Units.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
@[simp, grind =] theorem coe_orthogonalGroupOfOneEquiv_apply (Q : orthogonalGroupOf 1) :
    ((orthogonalGroupOfOneEquiv Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = (Q.1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)
@[simp, grind =]
theorem coe_orthogonalGroupOfOneEquiv_symm_apply (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ((orthogonalGroupOfOneEquiv.symm Q : orthogonalGroupOf 1).1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (Q : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

/-- Explicit `2 × 2` rotation-reflection matrix `[[cos θ, -ε * sin θ], [sin θ, ε * cos θ]]`. -/
noncomputable def rotReflMatrix (θ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -ε * Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => ε * Real.cos θ
theorem rotReflMatrix_def (θ ε : ℝ) : rotReflMatrix θ ε = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -ε * Real.sin θ
    | 1, 0 => Real.sin θ | 1, 1 => ε * Real.cos θ := (rfl)
@[simp, grind =] theorem rotReflMatrix_00 (θ ε : ℝ) : rotReflMatrix θ ε 0 0 = Real.cos θ := (rfl)
@[simp, grind =] theorem rotReflMatrix_01 (θ ε : ℝ) :
    rotReflMatrix θ ε 0 1 = -ε * Real.sin θ := (rfl)
@[simp, grind =] theorem rotReflMatrix_10 (θ ε : ℝ) : rotReflMatrix θ ε 1 0 = Real.sin θ := (rfl)
@[simp, grind =] theorem rotReflMatrix_11 (θ ε : ℝ) :
    rotReflMatrix θ ε 1 1 = ε * Real.cos θ := (rfl)

/-- The determinant of `rotReflMatrix θ ε` equals `ε`. -/
@[simp] theorem det_rotReflMatrix (θ ε : ℝ) : (rotReflMatrix θ ε).det = ε := by
  rw [Matrix.det_fin_two]
  simp only [rotReflMatrix_00, rotReflMatrix_01, rotReflMatrix_10, rotReflMatrix_11]
  linear_combination ε * Real.cos_sq_add_sin_sq θ

/-- `rotReflMatrix θ ε` with `ε = 1 ∨ ε = -1` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem rotReflMatrix_mem_orthogonalGroup {θ ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    rotReflMatrix θ ε ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotReflMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq θ + hε2

/-- Every `2 × 2` real orthogonal matrix is `rotReflMatrix θ ε` for some `θ` and `ε ∈ {1, -1}`. -/
theorem mem_orthogonalGroup_fin_two_iff {Q : Matrix (Fin 2) (Fin 2) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ↔
      ∃ θ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Q = rotReflMatrix θ ε := by
  refine ⟨fun hQ ↦ ?_, fun ⟨θ, ε, hε, hQ⟩ ↦ hQ ▸ rotReflMatrix_mem_orthogonalGroup hε⟩
  have hdet : Q.det = 1 ∨ Q.det = -1 := TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hQ
  set a : ℝ := Q 0 0; set b : ℝ := Q 0 1; set c : ℝ := Q 1 0; set d : ℝ := Q 1 1; set ε : ℝ := Q.det
  have ha2c2 : a ^ 2 + c ^ 2 = 1 := by
    simpa [a, c, Matrix.mul_apply, Fin.sum_univ_two, sq] using congrFun (congrFun hQtQ 0) 0
  have habcd : a * b + c * d = 0 := by
    simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQtQ 0) 1
  have hdet_eq : ε = a * d - b * c := Matrix.det_fin_two Q
  have hb : b = -ε * c := by linear_combination -b * ha2c2 + a * habcd + c * hdet_eq
  have hd : d = ε * a := by linear_combination -d * ha2c2 + c * habcd - a * hdet_eq
  have ha_bounds : -1 ≤ a ∧ a ≤ 1 :=
    abs_le.1 ((sq_le_one_iff_abs_le_one a).1 (by nlinarith [sq_nonneg c]))
  set θ₀ : ℝ := Real.arccos a
  have hcos0 : Real.cos θ₀ = a := Real.cos_arccos ha_bounds.1 ha_bounds.2
  have hsin0 : Real.sin θ₀ = |c| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = c ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  obtain ⟨θ, hcos, hsin⟩ : ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = c := by
    by_cases hc : 0 ≤ c
    · exact ⟨θ₀, hcos0, by rw [hsin0, abs_of_nonneg hc]⟩
    · exact ⟨-θ₀, by rw [Real.cos_neg, hcos0],
        by rw [Real.sin_neg, hsin0, abs_of_neg (lt_of_not_ge hc), neg_neg]⟩
  refine ⟨θ, ε, hdet, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hd, hcos, hsin]

/-! ### Solution sets, conjugation to $\mathcal{O}_2(D)$, and Erratum 1 -/

/-- The real circle $\mathcal{A}_k = \{(x, y) \in \mathbb{R}^2 \mid x^2 + y^2 = k\}$. -/
def circleSet (k : ℕ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = (k : ℝ)}
theorem circleSet_def (k : ℕ) : circleSet k = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = (k : ℝ)} := (rfl)
@[simp, grind =] theorem mem_circleSet_iff {k : ℕ} {p : ℝ × ℝ} :
    p ∈ circleSet k ↔ p.1 ^ 2 + p.2 ^ 2 = (k : ℝ) := (Iff.rfl)

/-- The real ellipse $\mathcal{B}_k = \{(x, y) \in \mathbb{R}^2 \mid x^2 + 3y^2 = k\}$. -/
def ellipseSet (k : ℕ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + 3 * p.2 ^ 2 = (k : ℝ)}
theorem ellipseSet_def (k : ℕ) :
    ellipseSet k = {p : ℝ × ℝ | p.1 ^ 2 + 3 * p.2 ^ 2 = (k : ℝ)} := (rfl)
@[simp, grind =] theorem mem_ellipseSet_iff {k : ℕ} {p : ℝ × ℝ} :
    p ∈ ellipseSet k ↔ p.1 ^ 2 + 3 * p.2 ^ 2 = (k : ℝ) := (Iff.rfl)

/-- The integral solution set $\mathcal{U}_k = \{(x, y) \in \mathbb{Z}^2 \mid x^2 + 3y^2 = k\}$. -/
def intSolSet (k : ℕ) : Set (ℤ × ℤ) := {p | p.1 ^ 2 + 3 * p.2 ^ 2 = (k : ℤ)}
theorem intSolSet_def (k : ℕ) :
    intSolSet k = {p : ℤ × ℤ | p.1 ^ 2 + 3 * p.2 ^ 2 = (k : ℤ)} := (rfl)
@[simp, grind =] theorem mem_intSolSet_iff {k : ℕ} {p : ℤ × ℤ} :
    p ∈ intSolSet k ↔ p.1 ^ 2 + 3 * p.2 ^ 2 = (k : ℤ) := (Iff.rfl)

/-- An integer pair belongs to `intSolSet k` iff its real cast lies in `ellipseSet k`. -/
theorem intCast_mem_ellipseSet_iff {k : ℕ} {p : ℤ × ℤ} :
    ((p.1 : ℝ), (p.2 : ℝ)) ∈ ellipseSet k ↔ p ∈ intSolSet k := by
  simp only [mem_ellipseSet_iff, mem_intSolSet_iff]; exact_mod_cast Iff.rfl

/-- The cardinality $u(k) = |\mathcal{U}_k|$ of integral solutions to $x^2 + 3y^2 = k$. -/
noncomputable def intSolCount (k : ℕ) : ℕ := Nat.card (intSolSet k)
theorem intSolCount_def (k : ℕ) : intSolCount k = Nat.card (intSolSet k) := (rfl)

/-- Computable finite set of all integral solutions to $x^2 + 3y^2 = k$. -/
def intSolFinset (k : ℕ) : Finset (ℤ × ℤ) :=
  let r : ℤ := Nat.sqrt k
  ((Finset.Icc (-r) r) ×ˢ (Finset.Icc (-r) r)).filter fun p ↦ p.1 ^ 2 + 3 * p.2 ^ 2 == (k : ℤ)
theorem intSolFinset_def (k : ℕ) : intSolFinset k =
    ((Finset.Icc (-(Nat.sqrt k : ℤ)) (Nat.sqrt k)) ×ˢ
      (Finset.Icc (-(Nat.sqrt k : ℤ)) (Nat.sqrt k))).filter
        fun p ↦ p.1 ^ 2 + 3 * p.2 ^ 2 == (k : ℤ) := (rfl)

private lemma abs_le_sqrt_of_sq_le {z : ℤ} {k : ℕ} (hz : z ^ 2 ≤ (k : ℤ)) :
    -(Nat.sqrt k : ℤ) ≤ z ∧ z ≤ (Nat.sqrt k : ℤ) := by
  have hnat : z.natAbs * z.natAbs ≤ k := by zify; simpa [sq_abs, sq] using hz
  have hle : (z.natAbs : ℤ) ≤ (Nat.sqrt k : ℤ) := Int.ofNat_le.2 (Nat.le_sqrt.2 hnat)
  rw [Int.natCast_natAbs] at hle; exact abs_le.1 hle

@[simp, grind =] theorem mem_intSolFinset_iff {k : ℕ} {p : ℤ × ℤ} :
    p ∈ intSolFinset k ↔ p.1 ^ 2 + 3 * p.2 ^ 2 = (k : ℤ) := by
  rw [intSolFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    beq_iff_eq]
  refine ⟨And.right, fun hp ↦ ⟨⟨abs_le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.2]),
    abs_le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])⟩, hp⟩⟩

/-- Coercing `intSolFinset k` to a set yields `intSolSet k`. -/
@[scoped simp] theorem coe_intSolFinset (k : ℕ) :
    (intSolFinset k : Set (ℤ × ℤ)) = intSolSet k := by ext p; simp

/-- The integral solution set `intSolSet k` is finite for every `k : ℕ`. -/
theorem intSolSet_finite (k : ℕ) : (intSolSet k).Finite := by
  rw [← coe_intSolFinset]; exact Finset.finite_toSet _

/-- Finiteness instance on the subtype `intSolSet k`. -/
scoped instance instFiniteIntSolSet (k : ℕ) : Finite (intSolSet k) :=
  (intSolSet_finite k).to_subtype

/-- The solution count `intSolCount k` agrees with `(intSolFinset k).card`. -/
theorem intSolCount_eq_card_intSolFinset (k : ℕ) : intSolCount k = (intSolFinset k).card := by
  rw [intSolCount_def, ← coe_intSolFinset, Nat.card_eq_fintype_card]
  convert Fintype.card_coe (intSolFinset k)

/-- The solution count `intSolCount k` vanishes if and only if `intSolSet k` is empty. -/
theorem intSolCount_eq_zero_iff (k : ℕ) : intSolCount k = 0 ↔ intSolSet k = ∅ := by
  rw [intSolCount_eq_card_intSolFinset, Finset.card_eq_zero, ← Finset.coe_eq_empty,
    coe_intSolFinset]

/-- Identifies a pair `(x, y)` with a column vector in `Fin 2 → α`. -/
def vecOfProd {α : Type*} (p : α × α) : Fin 2 → α := fun i ↦ match i with | 0 => p.1 | 1 => p.2
theorem vecOfProd_def {α : Type*} (p : α × α) :
    vecOfProd p = fun i ↦ match i with | 0 => p.1 | 1 => p.2 := (rfl)

/-- Identifies a column vector in `Fin 2 → α` with the pair `(v 0, v 1)`. -/
def prodOfVec {α : Type*} (v : Fin 2 → α) : α × α := (v 0, v 1)
theorem prodOfVec_def {α : Type*} (v : Fin 2 → α) : prodOfVec v = (v 0, v 1) := (rfl)
@[simp, grind =] theorem vecOfProd_zero {α : Type*} (p : α × α) : vecOfProd p 0 = p.1 := (rfl)
@[simp, grind =] theorem vecOfProd_one {α : Type*} (p : α × α) : vecOfProd p 1 = p.2 := (rfl)
@[simp, grind =] theorem fst_prodOfVec {α : Type*} (v : Fin 2 → α) : (prodOfVec v).1 = v 0 := (rfl)
@[simp, grind =] theorem snd_prodOfVec {α : Type*} (v : Fin 2 → α) : (prodOfVec v).2 = v 1 := (rfl)
@[simp, grind =] theorem prodOfVec_vecOfProd {α : Type*} (p : α × α) :
    prodOfVec (vecOfProd p) = p := (rfl)
@[simp, grind =] theorem vecOfProd_prodOfVec {α : Type*} (v : Fin 2 → α) :
    vecOfProd (prodOfVec v) = v := by ext i; fin_cases i <;> rfl

/-- The diagonal matrix $D = \mathrm{diag}(1, 3)$. -/
def dMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 3
theorem dMat_def : dMat =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 3 := (rfl)
@[simp, grind =] theorem dMat_00 : dMat 0 0 = 1 := (rfl)
@[simp, grind =] theorem dMat_01 : dMat 0 1 = 0 := (rfl)
@[simp, grind =] theorem dMat_10 : dMat 1 0 = 0 := (rfl)
@[simp, grind =] theorem dMat_11 : dMat 1 1 = 3 := (rfl)

private lemma dotProduct_mulVec_self (p : ℝ × ℝ) :
    vecOfProd p ⬝ᵥ vecOfProd p = p.1 ^ 2 + p.2 ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring

private lemma dotProduct_dMat_mulVec (p : ℝ × ℝ) :
    vecOfProd p ⬝ᵥ (dMat *ᵥ vecOfProd p) = p.1 ^ 2 + 3 * p.2 ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Bilinear characterization of `circleSet k`: `X ∈ circleSet k ↔ Xᵀ X = k`. -/
theorem mem_circleSet_iff_dotProduct {k : ℕ} {p : ℝ × ℝ} :
    p ∈ circleSet k ↔ vecOfProd p ⬝ᵥ vecOfProd p = (k : ℝ) := by
  rw [mem_circleSet_iff, dotProduct_mulVec_self]

/-- Bilinear characterization of `ellipseSet k`: `Y ∈ ellipseSet k ↔ Yᵀ D Y = k`. -/
theorem mem_ellipseSet_iff_dotProduct_dMat {k : ℕ} {p : ℝ × ℝ} :
    p ∈ ellipseSet k ↔ vecOfProd p ⬝ᵥ (dMat *ᵥ vecOfProd p) = (k : ℝ) := by
  rw [mem_ellipseSet_iff, dotProduct_dMat_mulVec]

private lemma sqrt_three_ne_zero : √3 ≠ 0 := by positivity

/-- Invertible diagonal matrix $P = \mathrm{diag}(1, \sqrt{3})$ in $\mathrm{GL}_2(\mathbb{R})$. -/
noncomputable def pMat : GL (Fin 2) ℝ where
  val := Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => √3
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (√3)⁻¹
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pMat_def : (pMat : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => √3 := (rfl)
@[simp, grind =] theorem pMat_00 : (pMat : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := (rfl)
@[simp, grind =] theorem pMat_01 : (pMat : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := (rfl)
@[simp, grind =] theorem pMat_10 : (pMat : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := (rfl)
@[simp, grind =] theorem pMat_11 : (pMat : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = √3 := (rfl)
@[simp, grind =] theorem inv_coe_pMat : (pMat : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (√3)⁻¹ := by
  rw [← Matrix.coe_units_inv]; rfl

/-- Matrix identity $P^T P = D$. -/
theorem pMat_transpose_mul_self :
    (pMat : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (pMat : Matrix (Fin 2) (Fin 2) ℝ) = dMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma pMat_inv_transpose_mul_dMat_mul_pMat_inv :
    (pMat⁻¹ : GL (Fin 2) ℝ).valᵀ * dMat * (pMat⁻¹ : GL (Fin 2) ℝ).val = 1 := by
  have h3 : (3 : ℝ) = √3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 =>
    suffices (√3)⁻¹ * 3 * (√3)⁻¹ = 1 by simpa [Matrix.mul_apply, Fin.sum_univ_two]
    calc (√3)⁻¹ * 3 * (√3)⁻¹
      _ = (√3)⁻¹ * √3 ^ 2 * (√3)⁻¹ := by congr 2
      _ = (√3)⁻¹ * (√3 * (√3 * (√3)⁻¹)) := by ring
      _ = 1 := by
          rw [mul_inv_cancel₀ sqrt_three_ne_zero, mul_one, inv_mul_cancel₀ sqrt_three_ne_zero]

/-- Conjugation by `pMat⁻¹` gives `orthogonalGroupOf 1 ≃* orthogonalGroupOf dMat`. -/
noncomputable def orthogonalGroupOneEquivD :
    orthogonalGroupOf 1 ≃* orthogonalGroupOf dMat where
  toFun Q := ⟨pMat⁻¹ * Q.1 * pMat, by
    rw [mem_orthogonalGroupOf_iff]
    have hQ : (Q.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (Q.1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      simpa using (mem_orthogonalGroupOf_iff.1 Q.2)
    calc (pMat⁻¹ * Q.1 * pMat : GL (Fin 2) ℝ).valᵀ * dMat *
          (pMat⁻¹ * Q.1 * pMat : GL (Fin 2) ℝ).val
      _ = (pMat : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            ((pMat⁻¹ : GL (Fin 2) ℝ).valᵀ * dMat * (pMat⁻¹ : GL (Fin 2) ℝ).val) *
            (Q.1 : Matrix (Fin 2) (Fin 2) ℝ)) * (pMat : Matrix (Fin 2) (Fin 2) ℝ) := by
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = dMat := by
          rw [pMat_inv_transpose_mul_dMat_mul_pMat_inv, mul_one, hQ, mul_one,
            pMat_transpose_mul_self]⟩
  invFun Q := ⟨pMat * Q.1 * pMat⁻¹, by
    rw [mem_orthogonalGroupOf_iff, mul_one]
    have hQ := mem_orthogonalGroupOf_iff.1 Q.2
    calc (pMat * Q.1 * pMat⁻¹ : GL (Fin 2) ℝ).valᵀ * (pMat * Q.1 * pMat⁻¹ : GL (Fin 2) ℝ).val
      _ = (pMat⁻¹ : GL (Fin 2) ℝ).valᵀ * ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            ((pMat : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (pMat : Matrix (Fin 2) (Fin 2) ℝ)) *
            (Q.1 : Matrix (Fin 2) (Fin 2) ℝ)) * (pMat⁻¹ : GL (Fin 2) ℝ).val := by
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (pMat⁻¹ : GL (Fin 2) ℝ).valᵀ * dMat * (pMat⁻¹ : GL (Fin 2) ℝ).val := by
          rw [pMat_transpose_mul_self, hQ, Matrix.mul_assoc]
      _ = 1 := pMat_inv_transpose_mul_dMat_mul_pMat_inv⟩
  left_inv _ := Subtype.ext <| by group
  right_inv _ := Subtype.ext <| by group
  map_mul' _ _ := Subtype.ext <| by simp only [Subgroup.coe_mul]; group

@[simp, grind =] theorem orthogonalGroupOneEquivD_apply (Q : orthogonalGroupOf 1) :
    (orthogonalGroupOneEquivD Q : GL (Fin 2) ℝ) = pMat⁻¹ * (Q : GL (Fin 2) ℝ) * pMat := (rfl)
@[simp, grind =] theorem orthogonalGroupOneEquivD_symm_apply (Q : orthogonalGroupOf dMat) :
    (orthogonalGroupOneEquivD.symm Q : GL (Fin 2) ℝ) = pMat * (Q : GL (Fin 2) ℝ) * pMat⁻¹ := (rfl)

/-- Explicit matrix $P^{-1} R_{\theta, \varepsilon} P$ parametrizing `orthogonalGroupOf dMat`. -/
noncomputable def dRotReflMatrix (θ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -ε * √3 * Real.sin θ
    | 1, 0 => (√3)⁻¹ * Real.sin θ | 1, 1 => ε * Real.cos θ
theorem dRotReflMatrix_def (θ ε : ℝ) : dRotReflMatrix θ ε = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -ε * √3 * Real.sin θ
    | 1, 0 => (√3)⁻¹ * Real.sin θ | 1, 1 => ε * Real.cos θ := (rfl)
@[simp, grind =] theorem dRotReflMatrix_00 (θ ε : ℝ) : dRotReflMatrix θ ε 0 0 = Real.cos θ := (rfl)
@[simp, grind =] theorem dRotReflMatrix_01 (θ ε : ℝ) :
    dRotReflMatrix θ ε 0 1 = -ε * √3 * Real.sin θ := (rfl)
@[simp, grind =] theorem dRotReflMatrix_10 (θ ε : ℝ) :
    dRotReflMatrix θ ε 1 0 = (√3)⁻¹ * Real.sin θ := (rfl)
@[simp, grind =] theorem dRotReflMatrix_11 (θ ε : ℝ) :
    dRotReflMatrix θ ε 1 1 = ε * Real.cos θ := (rfl)

/-- Conjugation formula `dRotReflMatrix θ ε = P⁻¹ * rotReflMatrix θ ε * P`. -/
theorem dRotReflMatrix_eq_conj (θ ε : ℝ) : dRotReflMatrix θ ε =
    (pMat⁻¹ : GL (Fin 2) ℝ).val * rotReflMatrix θ ε * (pMat : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (ε * Real.cos θ) * (inv_mul_cancel₀ sqrt_three_ne_zero).symm

/-- Explicit parametrization of `orthogonalGroupOf dMat` via `dRotReflMatrix`. -/
theorem mem_orthogonalGroupOf_dMat_iff {Q : GL (Fin 2) ℝ} :
    Q ∈ orthogonalGroupOf dMat ↔
      ∃ θ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (Q : Matrix (Fin 2) (Fin 2) ℝ) = dRotReflMatrix θ ε := by
  constructor
  · intro hQ
    let Q1 : orthogonalGroupOf 1 := orthogonalGroupOneEquivD.symm ⟨Q, hQ⟩
    obtain ⟨θ, ε, hε, hrot⟩ := mem_orthogonalGroup_fin_two_iff.1
      (mem_orthogonalGroupOf_one_iff.1 Q1.2)
    have hconj : Q = pMat⁻¹ * Q1.1 * pMat :=
      congrArg Subtype.val (orthogonalGroupOneEquivD.apply_symm_apply ⟨Q, hQ⟩).symm
    refine ⟨θ, ε, hε, ?_⟩
    rw [dRotReflMatrix_eq_conj, ← hrot, hconj]
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc]
  · rintro ⟨θ, ε, hε, hQ⟩
    let Q1 : orthogonalGroupOf 1 := orthogonalGroupOfOneEquiv.symm
      ⟨rotReflMatrix θ ε, rotReflMatrix_mem_orthogonalGroup hε⟩
    have heq : (orthogonalGroupOneEquivD Q1 : GL (Fin 2) ℝ) = Q := by
      ext i j
      have hQ1coe : (Q1.1 : Matrix (Fin 2) (Fin 2) ℝ) = rotReflMatrix θ ε := rfl
      rw [orthogonalGroupOneEquivD_apply, hQ, dRotReflMatrix_eq_conj,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hQ1coe]
    exact heq ▸ (orthogonalGroupOneEquivD Q1).2

/-- Left multiplication by `pMat⁻¹` identifies `circleSet k` with `ellipseSet k`. -/
noncomputable def circleEquivEllipse (k : ℕ) : circleSet k ≃ ellipseSet k where
  toFun p := ⟨(p.1.1, (√3)⁻¹ * p.1.2), by
    have hp := mem_circleSet_iff.1 p.2; rw [mem_ellipseSet_iff]
    calc p.1.1 ^ 2 + 3 * ((√3)⁻¹ * p.1.2) ^ 2
      _ = p.1.1 ^ 2 + (3 * ((√3) ^ 2)⁻¹) * p.1.2 ^ 2 := by ring
      _ = (k : ℝ) := by rw [Real.sq_sqrt (by positivity)]; norm_num; exact hp⟩
  invFun q := ⟨(q.1.1, √3 * q.1.2), by
    rw [mem_circleSet_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact mem_ellipseSet_iff.1 q.2⟩
  left_inv p := Subtype.ext <| Prod.ext rfl (mul_inv_cancel_left₀ (by positivity) _)
  right_inv q := Subtype.ext <| Prod.ext rfl (inv_mul_cancel_left₀ (by positivity) _)

@[simp, grind =] theorem coe_circleEquivEllipse_apply {k : ℕ} (p : circleSet k) :
    ((circleEquivEllipse k p : ellipseSet k) : ℝ × ℝ) = (p.1.1, (√3)⁻¹ * p.1.2) := (rfl)
@[simp, grind =] theorem coe_circleEquivEllipse_symm_apply {k : ℕ} (q : ellipseSet k) :
    (((circleEquivEllipse k).symm q : circleSet k) : ℝ × ℝ) = (q.1.1, √3 * q.1.2) := (rfl)

/-- Left multiplication by an element of `orthogonalGroupOf dMat` preserves `ellipseSet k`. -/
theorem mulVec_mem_ellipseSet {k : ℕ} {Q : GL (Fin 2) ℝ}
    (hQ : Q ∈ orthogonalGroupOf dMat) {p : ℝ × ℝ} (hp : p ∈ ellipseSet k) :
    prodOfVec ((Q : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p) ∈ ellipseSet k := by
  rw [mem_ellipseSet_iff] at hp ⊢
  set M := (Q : Matrix (Fin 2) (Fin 2) ℝ); set v := vecOfProd p
  have hQeq : Mᵀ * dMat * M = dMat := mem_orthogonalGroupOf_iff.1 hQ
  calc (prodOfVec (M *ᵥ v)).1 ^ 2 + 3 * (prodOfVec (M *ᵥ v)).2 ^ 2
    _ = (M *ᵥ v) ⬝ᵥ (dMat *ᵥ (M *ᵥ v)) := by rw [← dotProduct_dMat_mulVec, vecOfProd_prodOfVec]
    _ = (v ᵥ* (Mᵀ * dMat * M)) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
          Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    _ = (k : ℝ) := by rw [hQeq, ← Matrix.dotProduct_mulVec, dotProduct_dMat_mulVec, hp]

/-- Left multiplication by an element of `orthogonalGroupOf 1` preserves `circleSet k`. -/
theorem mulVec_mem_circleSet {k : ℕ} {Q : GL (Fin 2) ℝ}
    (hQ : Q ∈ orthogonalGroupOf 1) {p : ℝ × ℝ} (hp : p ∈ circleSet k) :
    prodOfVec ((Q : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p) ∈ circleSet k := by
  rw [mem_circleSet_iff] at hp ⊢
  set M := (Q : Matrix (Fin 2) (Fin 2) ℝ); set v := vecOfProd p
  have hQeq : Mᵀ * M = 1 := by simpa using mem_orthogonalGroupOf_iff.1 hQ
  calc (prodOfVec (M *ᵥ v)).1 ^ 2 + (prodOfVec (M *ᵥ v)).2 ^ 2
    _ = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by rw [← dotProduct_mulVec_self, vecOfProd_prodOfVec]
    _ = (v ᵥ* (Mᵀ * M)) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
    _ = (k : ℝ) := by rw [hQeq, Matrix.vecMul_one, dotProduct_mulVec_self, hp]

/-- Left-multiplication action of `orthogonalGroupOf 1` on `circleSet k`. -/
scoped instance instMulActionOrthogonalOneCircle (k : ℕ) :
    MulAction (orthogonalGroupOf 1) (circleSet k) where
  smul Q p := ⟨prodOfVec ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1),
    mulVec_mem_circleSet Q.2 p.2⟩
  one_smul p := Subtype.ext <| by change prodOfVec _ = p.1; simp
  mul_smul P Q p := Subtype.ext <| by
    change prodOfVec (((P * Q).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1) =
      prodOfVec ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        vecOfProd (prodOfVec ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1)))
    simp only [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, vecOfProd_prodOfVec,
      Matrix.mulVec_mulVec]

/-- Left-multiplication action of `orthogonalGroupOf dMat` on `ellipseSet k`. -/
scoped instance instMulActionOrthogonalDEllipse (k : ℕ) :
    MulAction (orthogonalGroupOf dMat) (ellipseSet k) where
  smul Q p := ⟨prodOfVec ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1),
    mulVec_mem_ellipseSet Q.2 p.2⟩
  one_smul p := Subtype.ext <| by change prodOfVec _ = p.1; simp
  mul_smul P Q p := Subtype.ext <| by
    change prodOfVec (((P * Q).1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1) =
      prodOfVec ((P.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        vecOfProd (prodOfVec ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1)))
    simp only [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, vecOfProd_prodOfVec,
      Matrix.mulVec_mulVec]

@[simp, grind =] theorem coe_smul_circleSet {k : ℕ} (Q : orthogonalGroupOf 1) (p : circleSet k) :
    ((Q • p : circleSet k) : ℝ × ℝ) =
      prodOfVec ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1) := (rfl)
@[simp, grind =] theorem coe_smul_ellipseSet {k : ℕ} (Q : orthogonalGroupOf dMat)
    (p : ellipseSet k) : ((Q • p : ellipseSet k) : ℝ × ℝ) =
      prodOfVec ((Q.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd p.1) := (rfl)

/-- `circleEquivEllipse k` intertwines the orthogonal actions via `orthogonalGroupOneEquivD`. -/
theorem circleEquivEllipse_smul {k : ℕ} (Q : orthogonalGroupOf 1) (p : circleSet k) :
    circleEquivEllipse k (Q • p) = orthogonalGroupOneEquivD Q • circleEquivEllipse k p := by
  apply Subtype.ext; ext
  · simp only [coe_circleEquivEllipse_apply, coe_smul_circleSet, coe_smul_ellipseSet,
      orthogonalGroupOneEquivD_apply, Matrix.GeneralLinearGroup.coe_mul, Matrix.coe_units_inv,
      inv_coe_pMat, pMat_00, pMat_01, pMat_10, pMat_11, fst_prodOfVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, vecOfProd_zero, vecOfProd_one,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
    rw [mul_assoc, mul_inv_cancel_left₀ sqrt_three_ne_zero]
  · simp [prodOfVec, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination ((√3)⁻¹ * (Q.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * p.1.2) *
      (inv_mul_cancel₀ sqrt_three_ne_zero).symm

/-- The reflection matrix $\mathrm{diag}(1, -1)$ in $\mathrm{GL}_2(\mathbb{R})$. -/
def diagOneNegOne : GL (Fin 2) ℝ where
  val := Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem diagOneNegOne_def : (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := (rfl)
@[simp, grind =] theorem diagOneNegOne_00 :
    (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := (rfl)
@[simp, grind =] theorem diagOneNegOne_01 :
    (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := (rfl)
@[simp, grind =] theorem diagOneNegOne_10 :
    (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := (rfl)
@[simp, grind =] theorem diagOneNegOne_11 :
    (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 := (rfl)

/-- The reflection `diagOneNegOne` lies in `Matrix.orthogonalGroup (Fin 2) ℝ` and
`orthogonalGroupOf dMat`, yet is missed when entry `(1, 1)` omits the sign `ε`. -/
theorem erratum_orthogonalGroup_unedited_param :
    (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
    diagOneNegOne ∈ orthogonalGroupOf dMat ∧
    ¬ (∃ θ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => Real.cos θ | 0, 1 => -ε * Real.sin θ
          | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ) ∧
    ¬ (∃ θ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (diagOneNegOne : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => Real.cos θ | 0, 1 => -ε * √3 * Real.sin θ
          | 1, 0 => (√3)⁻¹ * Real.sin θ | 1, 1 => Real.cos θ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mem_orthogonalGroupOf_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨θ, _, _, hM⟩
    have h00 := congrFun (congrFun hM 0) 0; have h11 := congrFun (congrFun hM 1) 1
    simp only [diagOneNegOne_00, diagOneNegOne_11, Matrix.of_apply] at h00 h11; linarith
  · rintro ⟨θ, _, _, hM⟩
    have h00 := congrFun (congrFun hM 0) 0; have h11 := congrFun (congrFun hM 1) 1
    simp only [diagOneNegOne_00, diagOneNegOne_11, Matrix.of_apply] at h00 h11; linarith

/-! ### The order-6 matrix `rMat` and cyclic subgroup `crankG` -/

/-- Order-$6$ matrix $R = \frac{1}{2}\begin{pmatrix} 1 & -3 \\ 1 & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{R})$. -/
noncomputable def rMat : GL (Fin 2) ℝ where
  val := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => -3 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1 / 2
  inv := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 3 / 2 | 1, 0 => -1 / 2 | 1, 1 => 1 / 2
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem rMat_def : (rMat : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => -3 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 := (rfl)
@[simp, grind =] theorem rMat_00 : (rMat : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 / 2 := (rfl)
@[simp, grind =] theorem rMat_01 : (rMat : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -3 / 2 := (rfl)
@[simp, grind =] theorem rMat_10 : (rMat : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 / 2 := (rfl)
@[simp, grind =] theorem rMat_11 : (rMat : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 / 2 := (rfl)

/-- The matrix `rMat` is the conjugate by `pMat⁻¹` of the rotation of angle `π / 3`. -/
theorem rMat_eq_conj_rot : (rMat : Matrix (Fin 2) (Fin 2) ℝ) =
    (pMat⁻¹ : GL (Fin 2) ℝ).val * rotReflMatrix (Real.pi / 3) 1 *
      (pMat : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← dRotReflMatrix_eq_conj]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_pi_div_three, Real.sin_pi_div_three]
  · ring_nf; rw [Real.sq_sqrt (by positivity)]; norm_num
  · field_simp

/-- The matrix `rMat` belongs to `orthogonalGroupOf dMat`. -/
theorem rMat_mem_orthogonalGroupOf_dMat : rMat ∈ orthogonalGroupOf dMat := by
  rw [mem_orthogonalGroupOf_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The matrix `rMat` bundled as an element of `orthogonalGroupOf dMat`. -/
noncomputable def rElem : orthogonalGroupOf dMat := ⟨rMat, rMat_mem_orthogonalGroupOf_dMat⟩
theorem rElem_def : rElem = ⟨rMat, rMat_mem_orthogonalGroupOf_dMat⟩ := (rfl)
@[simp, grind =] theorem coe_rElem : (rElem : GL (Fin 2) ℝ) = rMat := (rfl)

/-- Explicit matrix entries of `rMat ^ 2`. -/
theorem coe_rMat_sq : ((rMat : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => -1 / 2 | 0, 1 => -3 / 2 | 1, 0 => 1 / 2 | 1, 1 => -1 / 2 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The third power of `rMat` in `GL (Fin 2) ℝ` equals `-1`. -/
theorem rMat_cube_eq_neg_one : rMat ^ 3 = -1 := by
  ext i j; rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, Units.val_pow_eq_pow_val, coe_rMat_sq]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Explicit matrix entries of `rMat ^ 4`. -/
theorem coe_rMat_pow_four : ((rMat : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => -1 / 2 | 0, 1 => 3 / 2 | 1, 0 => -1 / 2 | 1, 1 => -1 / 2 := by
  rw [← Units.val_pow_eq_pow_val, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, rMat_cube_eq_neg_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Explicit matrix entries of `rMat ^ 5`. -/
theorem coe_rMat_pow_five : ((rMat : Matrix (Fin 2) (Fin 2) ℝ) ^ 5 : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => 3 / 2 | 1, 0 => -1 / 2 | 1, 1 => 1 / 2 := by
  rw [← Units.val_pow_eq_pow_val, show (5 : ℕ) = 3 + 2 by rfl, pow_add, rMat_cube_eq_neg_one,
    neg_one_mul, Units.val_neg, Units.val_pow_eq_pow_val, coe_rMat_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The element `rMat` has multiplicative order `6` in `GL (Fin 2) ℝ`. -/
theorem orderOf_rMat : orderOf rMat = 6 := by
  have hdvd : orderOf rMat ∣ 6 := orderOf_dvd_iff_pow_eq_one.2 <| by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, rMat_cube_eq_neg_one, neg_one_sq]
  have h2 : rMat ^ 2 ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun (congrArg (fun x : GL (Fin 2) ℝ ↦
      (x : Matrix (Fin 2) (Fin 2) ℝ)) h) 0) 0
    rw [Units.val_pow_eq_pow_val, coe_rMat_sq] at h00; simp at h00; norm_num at h00
  have h3 : rMat ^ 3 ≠ 1 := fun h ↦ by
    rw [rMat_cube_eq_neg_one] at h
    have h00 := congrFun (congrFun (congrArg (fun x : GL (Fin 2) ℝ ↦
      (x : Matrix (Fin 2) (Fin 2) ℝ)) h) 0) 0
    simp at h00; norm_num at h00
  have hndvd2 : ¬ orderOf rMat ∣ 2 := fun h ↦ h2 (orderOf_dvd_iff_pow_eq_one.1 h)
  have hndvd3 : ¬ orderOf rMat ∣ 3 := fun h ↦ h3 (orderOf_dvd_iff_pow_eq_one.1 h)
  have hle : orderOf rMat ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases d : orderOf rMat <;> simp_all

/-- The bundled orthogonal element `rElem` has order `6` in `orthogonalGroupOf dMat`. -/
theorem orderOf_rElem : orderOf rElem = 6 := by
  rw [← orderOf_injective (orthogonalGroupOf dMat).subtype Subtype.coe_injective]
  exact orderOf_rMat

/-- The cyclic subgroup $G = \langle R \rangle \le \mathcal{O}_2(D)$ of order $6$. -/
noncomputable def crankG : Subgroup (orthogonalGroupOf dMat) := Subgroup.zpowers rElem
theorem crankG_def : crankG = Subgroup.zpowers rElem := (rfl)
@[simp, grind =] theorem mem_crankG_iff {Q : orthogonalGroupOf dMat} :
    Q ∈ crankG ↔ Q ∈ Subgroup.zpowers rElem := (Iff.rfl)
/-- The generator `rElem` lies in `crankG`. -/
theorem rElem_mem_crankG : rElem ∈ crankG := Subgroup.mem_zpowers rElem
/-- The generator `rElem` bundled as an element of `crankG`. -/
noncomputable def rGen : crankG := ⟨rElem, rElem_mem_crankG⟩
theorem rGen_def : rGen = ⟨rElem, rElem_mem_crankG⟩ := (rfl)
@[simp, grind =] theorem coe_rGen : (rGen : orthogonalGroupOf dMat) = rElem := (rfl)
/-- The generator `rGen` has multiplicative order `6` in `crankG`. -/
theorem orderOf_rGen : orderOf rGen = 6 := by
  rw [← orderOf_injective crankG.subtype Subtype.coe_injective]; exact orderOf_rElem
/-- The subgroup `crankG` is cyclic. -/
theorem isCyclic_crankG : IsCyclic crankG := by rw [crankG_def]; infer_instance
/-- Cyclic-group instance on `crankG`. -/
scoped instance instIsCyclicCrankG : IsCyclic crankG := isCyclic_crankG
/-- The subgroup `crankG` has cardinality `6`. -/
theorem natCard_crankG : Nat.card crankG = 6 := by
  rw [crankG_def, Nat.card_zpowers, orderOf_rElem]
/-- Finiteness instance on `crankG`. -/
scoped instance instFiniteCrankG : Finite crankG :=
  Nat.finite_of_card_ne_zero (by rw [natCard_crankG]; norm_num)

/-- Every element of `crankG` equals `rGen ^ (i : ℕ)` for some `i : Fin 6`. -/
theorem exists_pow_lt_six_of_mem_crankG (g : crankG) : ∃ i : Fin 6, g = rGen ^ (i : ℕ) := by
  obtain ⟨k, hk⟩ := mem_crankG_iff.1 g.2
  have hr6 : rElem ^ (6 : ℕ) = 1 := by rw [← orderOf_rElem, pow_orderOf_eq_one]
  have hmod : rElem ^ k = rElem ^ (k % 6).toNat := by
    have hk_eq : k = 6 * (k / 6) + k % 6 := (Int.mul_ediv_add_emod k 6).symm
    have hnn : 0 ≤ k % 6 := Int.emod_nonneg k (by norm_num)
    calc rElem ^ k
      _ = (rElem ^ (6 : ℤ)) ^ (k / 6) * rElem ^ (k % 6) := by
          rw [← _root_.zpow_mul, ← _root_.zpow_add, ← hk_eq]
      _ = rElem ^ (k % 6).toNat := by
          conv_lhs =>
            rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast, hr6, _root_.one_zpow, one_mul]
          conv_rhs => rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
          rfl
  have hlt : (k % 6).toNat < 6 := by
    have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 6); omega
  exact ⟨⟨(k % 6).toNat, hlt⟩, Subtype.ext (hk ▸ hmod)⟩

/-- The subgroup `crankG` acts freely on `ellipseSet k` whenever `0 < k`. -/
theorem crankG_smul_ellipseSet_eq_self_iff {k : ℕ} (hk : 0 < k) (g : crankG) (x : ellipseSet k) :
    (g : orthogonalGroupOf dMat) • x = x ↔ g = 1 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨i, rfl⟩ := exists_pow_lt_six_of_mem_crankG g
  have hx_eq : x.1.1 ^ 2 + 3 * x.1.2 ^ 2 = (k : ℝ) := mem_ellipseSet_iff.1 x.2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hnz : x.1.1 ≠ 0 ∨ x.1.2 ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hx_eq; norm_num at hx_eq; linarith
  have hmat : ((rMat ^ (i : ℕ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd x.1 =
      vecOfProd x.1 := by
    have hx' := congrArg (fun z : ellipseSet k ↦ z.1) hx
    rw [coe_smul_ellipseSet] at hx'; simpa [rGen] using congrArg vecOfProd hx'
  have h0 := congrFun hmat 0; have h1 := congrFun hmat 1
  fin_cases i
  · simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exfalso; rcases hnz with h | h <;> exact h (by linarith)
  · simp [coe_rMat_sq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exfalso; rcases hnz with h | h <;> exact h (by linarith)
  · simp [rMat_cube_eq_neg_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h0 h1
    exfalso; rcases hnz with h | h <;> exact h (by linarith)
  · simp [coe_rMat_pow_four, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exfalso; rcases hnz with h | h <;> exact h (by linarith)
  · simp [coe_rMat_pow_five, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exfalso; rcases hnz with h | h <;> exact h (by linarith)

end Papers.arxiv_2101_01512
