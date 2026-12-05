module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnna Farnham, Thomas C. Hull, Aubrey
   Rumbolt, "Rigid folding equations of degree-6 origami vertices", arXiv:2108.12483v2,
   https://arxiv.org/abs/2108.12483, DOI: https://doi.org/10.1098/rspa.2022.0051. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12483.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
# Second-Order Rigid Folding Taylor Identity (`eq:2nd-order`)

Formalizes the 1st- and 2nd-order Taylor expansion of the Belcastro--Hull rotation product
`F(ρ(t)) = ∏_i R(c_i, ρ_i(t))` around the unfolded state `ρ(0) = 0` (`arXiv:2108.12483v2`,
Section 2):

1. **Infinitesimal generators**: `infinitesimalGen θ` in `so(3)` and its pairwise product entries
   matching the matrix coefficients of Equation `eq:2nd-order`.
2. **1st- and 2nd-order Taylor theorem**: `hasDerivAt_creaseMatrixProd` and `secondOrder_taylor_eq`
   proving both the 1st-order moment vanishing `firstOrderMatrix θ v = 0` and Equation
   `eq:2nd-order` (`secondOrderVelMatrix θ v + secondOrderAccelMatrix θ a = 0`).
3. **Coordinate characterization**: `firstOrderMatrix_eq_zero_iff`,
   `secondOrderVelMatrix_01_add_10`, and `secondOrderVelMatrix_eq_zero_iff`.

## Main declarations

- `Papers.arxiv_2108_12483.infinitesimalGen`, `firstOrderMatrix`, `secondOrderVelMatrix`,
  `secondOrderAccelMatrix`, `infinitesimalGen_mul_apply`.
- `Papers.arxiv_2108_12483.hasDerivAt_creaseMatrixProd`, `secondOrder_taylor_eq`.
- `Papers.arxiv_2108_12483.firstOrderMatrix_eq_zero_iff`, `secondOrderVelMatrix_01_add_10`,
  `secondOrderVelMatrix_eq_zero_iff`.

## Source correspondence

Section 2 of `FHR-degree-6-origami-2.tex` (``):
- ``: `infinitesimalGen`, `firstOrderMatrix`, `secondOrderVelMatrix`,
  `secondOrderAccelMatrix`, `secondOrder_taylor_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-- Infinitesimal rotation generator matrix in `so(3)` associated with a planar crease at angle
`θ` (`l = (cos θ, sin θ, 0)`). -/
noncomputable def infinitesimalGen (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => Real.sin θ
    | 1, 2 => -Real.cos θ
    | 2, 0 => -Real.sin θ
    | 2, 1 => Real.cos θ
    | _, _ => 0

/-- Definitional unfolding of `infinitesimalGen`. -/
theorem infinitesimalGen_def (θ : ℝ) :
    infinitesimalGen θ = Matrix.of fun i j ↦ match i, j with
      | 0, 2 => Real.sin θ
      | 1, 2 => -Real.cos θ
      | 2, 0 => -Real.sin θ
      | 2, 1 => Real.cos θ
      | _, _ => 0 := (rfl)

/-- Entry evaluation of `infinitesimalGen θ`. -/
@[simp]
theorem infinitesimalGen_apply (θ : ℝ) (i j : Fin 3) :
    infinitesimalGen θ i j = match i, j with
      | 0, 2 => Real.sin θ
      | 1, 2 => -Real.cos θ
      | 2, 0 => -Real.sin θ
      | 2, 1 => Real.cos θ
      | _, _ => 0 := by rw [infinitesimalGen_def]; rfl

/-- First-order velocity sum `∑ i, v_i • infinitesimalGen (θ i)` (`dF/dt|_{t=0}`). -/
noncomputable def firstOrderMatrix {n : ℕ} (θ v : Fin n → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin n, v i • infinitesimalGen (θ i)

/-- Definitional unfolding of `firstOrderMatrix`. -/
theorem firstOrderMatrix_def {n : ℕ} (θ v : Fin n → ℝ) :
    firstOrderMatrix θ v = ∑ i : Fin n, v i • infinitesimalGen (θ i) := (rfl)

/-- Quadratic velocity matrix in Equation `eq:2nd-order`:
`∑_{i,j} (v_i * v_j) • (infinitesimalGen (θ (min i j)) * infinitesimalGen (θ (max i j)))`. -/
noncomputable def secondOrderVelMatrix {n : ℕ} (θ v : Fin n → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (v i * v j) •
    (infinitesimalGen (θ (min i j)) * infinitesimalGen (θ (max i j)))

/-- Definitional unfolding of `secondOrderVelMatrix`. -/
theorem secondOrderVelMatrix_def {n : ℕ} (θ v : Fin n → ℝ) :
    secondOrderVelMatrix θ v = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) •
      (infinitesimalGen (θ (min i j)) * infinitesimalGen (θ (max i j))) := (rfl)

/-- Acceleration matrix in Equation `eq:2nd-order`: `∑ i, a_i • infinitesimalGen (θ i)`. -/
noncomputable def secondOrderAccelMatrix {n : ℕ} (θ a : Fin n → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin n, a i • infinitesimalGen (θ i)

/-- Definitional unfolding of `secondOrderAccelMatrix`. -/
theorem secondOrderAccelMatrix_def {n : ℕ} (θ a : Fin n → ℝ) :
    secondOrderAccelMatrix θ a = ∑ i : Fin n, a i • infinitesimalGen (θ i) := (rfl)

/-- Explicit entries of `infinitesimalGen α * infinitesimalGen β`, matching the kernel
matrix of Equation `eq:2nd-order`. -/
@[simp]
theorem infinitesimalGen_mul_apply (α β : ℝ) (i j : Fin 3) :
    (infinitesimalGen α * infinitesimalGen β) i j =
      match i, j with
      | 0, 0 => -(Real.sin α * Real.sin β)
      | 0, 1 => Real.sin α * Real.cos β
      | 1, 0 => Real.cos α * Real.sin β
      | 1, 1 => -(Real.cos α * Real.cos β)
      | 2, 2 => -(Real.cos α * Real.cos β + Real.sin α * Real.sin β)
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

section EntrywiseDeriv

private def HasMatrixDerivAt (f : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (f' : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Prop :=
  ∀ i j : Fin 3, HasDerivAt (fun s ↦ f s i j) (f' i j) t

private lemma hasMatrixDerivAt_const (t : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasMatrixDerivAt (fun _ ↦ A) 0 t :=
  fun i j ↦ hasDerivAt_const t (A i j)

private lemma hasMatrixDerivAt_add {f g : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' g' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hf : HasMatrixDerivAt f f' t) (hg : HasMatrixDerivAt g g' t) :
    HasMatrixDerivAt (fun s ↦ f s + g s) (f' + g') t :=
  fun i j ↦ (hf i j).add (hg i j)

private lemma hasMatrixDerivAt_unique {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f₁ f₂ : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (h1 : HasMatrixDerivAt f f₁ t) (h2 : HasMatrixDerivAt f f₂ t) : f₁ = f₂ := by
  ext i j
  exact (h1 i j).unique (h2 i j)

private lemma hasMatrixDerivAt_congr_of_eventuallyEq {f g : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hf : HasMatrixDerivAt f f' t) (hfg : f =ᶠ[nhds t] g) :
    HasMatrixDerivAt g f' t := by
  intro i j
  refine (hf i j).congr_of_eventuallyEq ?_
  filter_upwards [hfg] with s hs
  rw [hs]

private lemma hasMatrixDerivAt_mul {f g : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' g' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hf : HasMatrixDerivAt f f' t) (hg : HasMatrixDerivAt g g' t) :
    HasMatrixDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 3, f s i k * g s k j)
      (∑ k : Fin 3, (f' i k * g t k j + f t i k * g' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hf i k).fun_mul (hg k j)
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using hsum

private lemma hasMatrixDerivAt_smul {c : ℝ → ℝ} {c' : ℝ}
    {g : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {g' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hg : HasMatrixDerivAt g g' t) :
    HasMatrixDerivAt (fun s ↦ c s • g s) (c' • g t + c t • g') t :=
  fun i j ↦ by simpa [Matrix.smul_apply, smul_eq_mul] using hc.fun_mul (hg i j)

private lemma hasMatrixDerivAt_const_mul (A : Matrix (Fin 3) (Fin 3) ℝ)
    {g : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {g' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hg : HasMatrixDerivAt g g' t) :
    HasMatrixDerivAt (fun s ↦ A * g s) (A * g') t := by
  simpa using hasMatrixDerivAt_mul (hasMatrixDerivAt_const t A) hg

private lemma hasMatrixDerivAt_mul_const {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} (B : Matrix (Fin 3) (Fin 3) ℝ) {t : ℝ}
    (hf : HasMatrixDerivAt f f' t) :
    HasMatrixDerivAt (fun s ↦ f s * B) (f' * B) t := by
  simpa using hasMatrixDerivAt_mul hf (hasMatrixDerivAt_const t B)

private lemma hasMatrixDerivAt_coe_rotX (s : ℝ) :
    HasMatrixDerivAt (fun ρ ↦ ((rotX ρ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ))
      ((rotX s : Matrix.specialOrthogonalGroup (Fin 3) ℝ) * infinitesimalGen 0) s := by
  intro i j
  have hex : (fun ρ ↦ ((rotX ρ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) i j) =
      fun ρ ↦ match i, j with
        | 0, 0 => (1 : ℝ) | 1, 1 => Real.cos ρ | 1, 2 => -Real.sin ρ
        | 2, 1 => Real.sin ρ | 2, 2 => Real.cos ρ | _, _ => 0 := by
    funext ρ; fin_cases i <;> fin_cases j <;> simp
  rw [hex]
  have hmul : ((rotX s : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
      infinitesimalGen 0 = Matrix.of fun a b ↦ match a, b with
        | 1, 1 => -Real.sin s | 1, 2 => -Real.cos s
        | 2, 1 => Real.cos s | 2, 2 => -Real.sin s | _, _ => 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Real.sin_zero, Real.cos_zero]
  rw [hmul]
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const s 1
  · exact hasDerivAt_const s 0
  · exact hasDerivAt_const s 0
  · exact hasDerivAt_const s 0
  · exact Real.hasDerivAt_cos s
  · exact (Real.hasDerivAt_sin s).fun_neg
  · exact hasDerivAt_const s 0
  · exact Real.hasDerivAt_sin s
  · exact Real.hasDerivAt_cos s

private lemma hasMatrixDerivAt_coe_creaseRot (θ s : ℝ) :
    HasMatrixDerivAt (fun ρ ↦ ((creaseRot θ ρ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ))
      (((creaseRot θ s : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ) s := by
  have hmid :
      ((rotZ θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        ((rotX s : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        infinitesimalGen 0 *
        ((rotZ (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      ((creaseRot θ s : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        infinitesimalGen θ := by
    have hconj :
        infinitesimalGen 0 *
          ((rotZ (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        ((rotZ (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          infinitesimalGen θ := by
      have hsc : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
        simpa [sq] using Real.sin_sq_add_cos_sq θ
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [-rotZ_neg, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg] <;>
        linarith
    rw [creaseRot_def, Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc _ _ (infinitesimalGen θ),
      ← hconj]
    simp only [mul_assoc]
  rw [← hmid]
  have hf : (fun ρ ↦ ((creaseRot θ ρ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) =
      fun ρ ↦ ((rotZ θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        ((rotX ρ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        ((rotZ (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext ρ; simp [creaseRot_def, Submonoid.coe_mul]
  rw [hf]
  have h1 := hasMatrixDerivAt_const_mul
    ((rotZ θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
    (hasMatrixDerivAt_coe_rotX s)
  have h2 := hasMatrixDerivAt_mul_const
    ((rotZ (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) h1
  simpa [mul_assoc] using h2

private lemma hasMatrixDerivAt_coe_creaseRot_comp {θ : ℝ} {ρ : ℝ → ℝ} {v t : ℝ}
    (hρ : HasDerivAt ρ v t) :
    HasMatrixDerivAt (fun s ↦ ((creaseRot θ (ρ s) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ))
      (v • (((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ)) t := by
  intro i j
  have hij : HasDerivAt ((fun s ↦ ((creaseRot θ s : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) i j) ∘ ρ)
      ((((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ) i j * v) t :=
    (hasMatrixDerivAt_coe_creaseRot θ (ρ t) i j).comp t hρ
  change HasDerivAt (fun s ↦ ((creaseRot θ (ρ s) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) i j) _ t at hij
  have heq : (v • (((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ)) i j =
      (((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ) i j * v := by
    simp [Matrix.smul_apply, smul_eq_mul, mul_comm v]
  rw [heq]
  exact hij

private lemma list_ofFn_prod_one {m : ℕ} (g : Fin m → Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ∀ i, g i = 1) : (List.ofFn g).prod = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, hg 0, one_mul]
    exact ih (fun i ↦ g i.succ) fun i ↦ hg i.succ

private lemma hasMatrixDerivAt_fin_prod :
    ∀ (m : ℕ) (f f' : Fin m → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (f'' : Fin m → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, f i 0 = 1) →
      (∀ i, ∀ᶠ t in nhds (0 : ℝ), HasMatrixDerivAt (f i) (f' i t) t) →
      (∀ i, HasMatrixDerivAt (f' i) (f'' i) 0) →
      ∃ P' : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ᶠ t in nhds (0 : ℝ),
          HasMatrixDerivAt (fun s ↦ (List.ofFn fun i : Fin m ↦ f i s).prod) (P' t) t) ∧
        P' 0 = ∑ i : Fin m, f' i 0 ∧
        HasMatrixDerivAt P' ((∑ i : Fin m, f'' i) +
          (2 : ℝ) • ∑ i : Fin m, ∑ j : Fin m, if i < j then f' i 0 * f' j 0 else 0) 0
  | 0, _, _, _, _, _, _ =>
    ⟨fun _ ↦ 0,
      Filter.Eventually.of_forall fun t ↦ hasMatrixDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ),
      rfl, by simpa using hasMatrixDerivAt_const (0 : ℝ) (0 : Matrix (Fin 3) (Fin 3) ℝ)⟩
  | m + 1, f, f', f'', h0, hd1, hd2 => by
    obtain ⟨Q', hQ1, hQ0, hQ2⟩ := hasMatrixDerivAt_fin_prod m
      (fun i ↦ f i.succ) (fun i ↦ f' i.succ) (fun i ↦ f'' i.succ)
      (fun i ↦ h0 i.succ) (fun i ↦ hd1 i.succ) (fun i ↦ hd2 i.succ)
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (List.ofFn fun i : Fin m ↦ f i.succ s).prod
    have hR0 : R 0 = 1 := list_ofFn_prod_one (fun i ↦ f i.succ 0) fun i ↦ h0 i.succ
    let P' : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ f' 0 t * R t + f 0 t * Q' t
    refine ⟨P', ?_, ?_, ?_⟩
    · filter_upwards [hd1 0, hQ1] with t hAt hQt
      have hprod_eq : (fun s ↦ (List.ofFn fun i : Fin (m + 1) ↦ f i s).prod) =
          fun s ↦ f 0 s * R s := by
        funext s; simp [R, List.ofFn_succ]
      rw [hprod_eq]
      exact hasMatrixDerivAt_mul hAt hQt
    · simp [P', h0 0, hR0, hQ0, Fin.sum_univ_succ]
    · have hQderiv0 : HasMatrixDerivAt R (Q' 0) 0 := hQ1.self_of_nhds
      have hAderiv0 : HasMatrixDerivAt (f 0) (f' 0 0) 0 := (hd1 0).self_of_nhds
      have hd_left := hasMatrixDerivAt_mul (hd2 0) hQderiv0
      have hd_right := hasMatrixDerivAt_mul hAderiv0 hQ2
      have hd_sum := hasMatrixDerivAt_add hd_left hd_right
      have hfin :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then f' i 0 * f' j 0 else 0) =
          f' 0 0 * (∑ j : Fin m, f' j.succ 0) +
            ∑ i : Fin m, ∑ j : Fin m, if i < j then f' i.succ 0 * f' j.succ 0 else 0 := by
        rw [Fin.sum_univ_succ]
        have hhead : (∑ j : Fin (m + 1), if (0 : Fin (m + 1)) < j then f' 0 0 * f' j 0 else 0) =
            f' 0 0 * ∑ j : Fin m, f' j.succ 0 := by
          rw [Fin.sum_univ_succ]
          simp [Fin.succ_pos, Finset.mul_sum]
        have htail : (∑ i : Fin m, ∑ j : Fin (m + 1),
              if i.succ < j then f' i.succ 0 * f' j 0 else 0) =
            ∑ i : Fin m, ∑ j : Fin m, if i < j then f' i.succ 0 * f' j.succ 0 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_succ]
          simp [not_lt_of_gt (Fin.succ_pos i), Fin.succ_lt_succ_iff]
        rw [hhead, htail]
      have heq_deriv :
          f'' 0 * R 0 + f' 0 0 * Q' 0 +
            (f' 0 0 * Q' 0 + f 0 0 * ((∑ i : Fin m, f'' i.succ) +
              (2 : ℝ) • ∑ i : Fin m, ∑ j : Fin m,
                if i < j then f' i.succ 0 * f' j.succ 0 else 0)) =
          (∑ i : Fin (m + 1), f'' i) +
            (2 : ℝ) • ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i < j then f' i 0 * f' j 0 else 0 := by
        rw [hR0, h0 0, hQ0, mul_one, one_mul, Fin.sum_univ_succ, hfin, smul_add]
        simp only [two_smul]
        abel
      rw [← heq_deriv]
      exact hd_sum

private lemma hasMatrixDerivAt_crease_factor (θ : ℝ) (ρ ρ' : ℝ → ℝ) (v a : ℝ)
    (h0 : ρ 0 = 0) (hv : ρ' 0 = v)
    (hd1 : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt ρ (ρ' t) t) (hd2 : HasDerivAt ρ' a 0) :
    (∀ᶠ t in nhds (0 : ℝ),
      HasMatrixDerivAt (fun t ↦ ((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ))
        (ρ' t • (((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ)) t) ∧
    HasMatrixDerivAt (fun t ↦ ρ' t • (((creaseRot θ (ρ t) :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ))
      (a • infinitesimalGen θ + (v * v) • (infinitesimalGen θ * infinitesimalGen θ)) 0 := by
  have hfd : ∀ᶠ t in nhds (0 : ℝ),
      HasMatrixDerivAt (fun t ↦ ((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ))
        (ρ' t • (((creaseRot θ (ρ t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ)) t := by
    filter_upwards [hd1] with t ht
    exact hasMatrixDerivAt_coe_creaseRot_comp ht
  refine ⟨hfd, ?_⟩
  have h1 : HasMatrixDerivAt (fun t ↦ ((creaseRot θ (ρ t) :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * infinitesimalGen θ)
      ((v • infinitesimalGen θ) * infinitesimalGen θ) 0 := by
    have h0' := hfd.self_of_nhds
    simp only [h0, creaseRot_zero_angle, Submonoid.coe_one, one_mul, hv] at h0'
    exact hasMatrixDerivAt_mul_const (infinitesimalGen θ) h0'
  have hsmul := hasMatrixDerivAt_smul hd2 h1
  simp only [h0, creaseRot_zero_angle, Submonoid.coe_one, one_mul, hv, smul_smul,
    Matrix.smul_mul] at hsmul
  simpa [add_comm] using hsmul

private lemma coe_creaseRot_list_prod {n : ℕ} (θ : Fin n → ℝ) (ρ : Fin n → ℝ → ℝ) (t : ℝ) :
    (((List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
    (List.ofFn fun i : Fin n ↦
      ((creaseRot (θ i) (ρ i t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)).prod := by
  induction n with
  | zero => simp
  | succ k ihk =>
    simp only [List.ofFn_succ, List.prod_cons, Submonoid.coe_mul]
    rw [ihk (fun i ↦ θ i.succ) (fun i ↦ ρ i.succ)]

/-- Entrywise first-order derivative of the crease-rotation product
`∏ i, creaseRot (θ i) (ρ i t)` at `t = 0`. -/
theorem hasDerivAt_creaseMatrixProd {n : ℕ} (θ : Fin n → ℝ) (ρ : Fin n → ℝ → ℝ)
    (v : Fin n → ℝ) (h0 : ∀ i, ρ i 0 = 0) (hd : ∀ i, HasDerivAt (ρ i) (v i) 0)
    (a b : Fin 3) :
    HasDerivAt
      (fun t ↦ ((List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod :
        Matrix (Fin 3) (Fin 3) ℝ) a b)
      (firstOrderMatrix θ v a b) 0 := by
  suffices hM : HasMatrixDerivAt
      (fun t ↦ ((List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod :
        Matrix (Fin 3) (Fin 3) ℝ))
      (firstOrderMatrix θ v) 0 from hM a b
  have hprod : ∀ m (f : Fin m → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (f' : Fin m → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, f i 0 = 1) → (∀ i, HasMatrixDerivAt (f i) (f' i) 0) →
      HasMatrixDerivAt (fun t ↦ (List.ofFn fun i : Fin m ↦ f i t).prod) (∑ i : Fin m, f' i) 0 := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _
      simpa using hasMatrixDerivAt_const (0 : ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
    | succ m ih =>
      intro f f' hf0 hfd
      simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
      have hhead := hfd 0
      have htail := ih (fun i ↦ f i.succ) (fun i ↦ f' i.succ) (fun i ↦ hf0 i.succ)
        (fun i ↦ hfd i.succ)
      have htail0 : (List.ofFn fun i : Fin m ↦ f i.succ 0).prod = 1 :=
        list_ofFn_prod_one (fun i ↦ f i.succ 0) fun i ↦ hf0 i.succ
      have hm := hasMatrixDerivAt_mul hhead htail
      simpa [hf0 0, htail0, one_mul, mul_one] using hm
  have hcoe : (fun t ↦ ((List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod :
      Matrix (Fin 3) (Fin 3) ℝ)) =
      fun t ↦ (List.ofFn fun i : Fin n ↦
        ((creaseRot (θ i) (ρ i t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ)).prod :=
    funext (coe_creaseRot_list_prod θ ρ)
  rw [hcoe, firstOrderMatrix_def]
  refine hprod n
    (fun i t ↦ ((creaseRot (θ i) (ρ i t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ))
    (fun i ↦ v i • infinitesimalGen (θ i))
    (fun i ↦ by simp [h0 i])
    (fun i ↦ by
      have hc := hasMatrixDerivAt_coe_creaseRot_comp (θ := θ i) (hd i)
      simpa [h0 i] using hc)

/-- **Second-order rigid-folding identity (`eq:2nd-order`)**: if a smooth folding path `ρ(t)`
passing through the unfolded state `ρ(0) = 0` satisfies the Belcastro--Hull closure equation
`∏_i R(c_i, ρ_i(t)) = I₃` near `t = 0`, then both the 1st-order infinitesimal rigidity equation
and Equation `eq:2nd-order` hold at `t = 0`. -/
theorem secondOrder_taylor_eq {n : ℕ} (θ : Fin n → ℝ) (ρ ρ' : Fin n → ℝ → ℝ)
    (v a : Fin n → ℝ) (h0 : ∀ i, ρ i 0 = 0) (hv : ∀ i, ρ' i 0 = v i)
    (hd1 : ∀ i, ∀ᶠ t in nhds (0 : ℝ), HasDerivAt (ρ i) (ρ' i t) t)
    (hd2 : ∀ i, HasDerivAt (ρ' i) (a i) 0)
    (hclosure : ∀ᶠ t in nhds (0 : ℝ),
      (List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod = 1) :
    firstOrderMatrix θ v = 0 ∧
      secondOrderVelMatrix θ v + secondOrderAccelMatrix θ a = 0 := by
  let f : Fin n → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun i t ↦
    ((creaseRot (θ i) (ρ i t) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)
  let f' : Fin n → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun i t ↦
    ρ' i t • (f i t * infinitesimalGen (θ i))
  let f'' : Fin n → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦
    a i • infinitesimalGen (θ i) +
      (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i))
  have hFconst : (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) =ᶠ[nhds (0 : ℝ)]
      fun t ↦ (List.ofFn fun i : Fin n ↦ f i t).prod := by
    filter_upwards [hclosure] with t ht
    rw [← coe_creaseRot_list_prod θ ρ t, ht, Submonoid.coe_one]
  have hd_F0 : HasMatrixDerivAt
      (fun t ↦ ((List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod :
        Matrix (Fin 3) (Fin 3) ℝ))
      (firstOrderMatrix θ v) 0 := fun i j ↦
    hasDerivAt_creaseMatrixProd θ ρ v h0 (fun k ↦ by simpa [hv k] using (hd1 k).self_of_nhds) i j
  have hFconst0 : (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) =ᶠ[nhds (0 : ℝ)]
      fun t ↦ ((List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod :
        Matrix (Fin 3) (Fin 3) ℝ) := by
    filter_upwards [hclosure] with t ht
    rw [ht, Submonoid.coe_one]
  have hd_zero : HasMatrixDerivAt
      (fun t ↦ ((List.ofFn fun i : Fin n ↦ creaseRot (θ i) (ρ i t)).prod :
        Matrix (Fin 3) (Fin 3) ℝ)) 0 0 :=
    hasMatrixDerivAt_congr_of_eventuallyEq
      (hasMatrixDerivAt_const (0 : ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)) hFconst0
  have hfirst : firstOrderMatrix θ v = 0 := hasMatrixDerivAt_unique hd_F0 hd_zero
  have hfac : ∀ i : Fin n,
      (∀ᶠ t in nhds (0 : ℝ), HasMatrixDerivAt (f i) (f' i t) t) ∧
      HasMatrixDerivAt (f' i) (f'' i) 0 := fun i ↦
    hasMatrixDerivAt_crease_factor (θ i) (ρ i) (ρ' i) (v i) (a i) (h0 i) (hv i) (hd1 i) (hd2 i)
  obtain ⟨P', hP1, _, hP2⟩ := hasMatrixDerivAt_fin_prod n f f' f''
    (fun i ↦ by simp [f, h0 i]) (fun i ↦ (hfac i).1) (fun i ↦ (hfac i).2)
  have hFconst' : ∀ᶠ t in nhds (0 : ℝ),
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) =ᶠ[nhds t]
        fun s ↦ (List.ofFn fun i : Fin n ↦ f i s).prod := by
    exact hFconst.eventually_nhds
  have hP'0 : (fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ)) =ᶠ[nhds (0 : ℝ)] P' := by
    filter_upwards [hP1, hFconst'] with t hPt hct
    exact (hasMatrixDerivAt_unique hPt
      (hasMatrixDerivAt_congr_of_eventuallyEq
        (hasMatrixDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ)) hct)).symm
  have hP2zero : HasMatrixDerivAt P' 0 0 :=
    hasMatrixDerivAt_congr_of_eventuallyEq
      (hasMatrixDerivAt_const (0 : ℝ) (0 : Matrix (Fin 3) (Fin 3) ℝ)) hP'0
  have hraw : (∑ i : Fin n, f'' i) +
      (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, if i < j then f' i 0 * f' j 0 else 0) = 0 :=
    hasMatrixDerivAt_unique hP2 hP2zero
  have hf''sum : (∑ i : Fin n, f'' i) = secondOrderAccelMatrix θ a +
      ∑ i : Fin n, (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i)) := by
    simp only [f'', Finset.sum_add_distrib, secondOrderAccelMatrix_def]
  have hpair :
      (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, if i < j then f' i 0 * f' j 0 else 0) +
      ∑ i : Fin n, (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i)) =
        secondOrderVelMatrix θ v := by
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n,
          (v i * v j) • (infinitesimalGen (θ (min i j)) * infinitesimalGen (θ (max i j)))) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then
          (v i * v j) • (infinitesimalGen (θ i) * infinitesimalGen (θ j)) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then
          (v i * v j) • (infinitesimalGen (θ j) * infinitesimalGen (θ i)) else 0) +
        ∑ i : Fin n, (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i)) := by
      have hdiag : ∀ i : Fin n,
          (∑ j : Fin n,
            (v i * v j) • (infinitesimalGen (θ (min i j)) * infinitesimalGen (θ (max i j)))) =
          (∑ j : Fin n, if i < j then
            (v i * v j) • (infinitesimalGen (θ i) * infinitesimalGen (θ j)) else 0) +
          (∑ j : Fin n, if j < i then
            (v i * v j) • (infinitesimalGen (θ j) * infinitesimalGen (θ i)) else 0) +
          (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i)) := by
        intro i
        have htri : ∀ j : Fin n,
            (v i * v j) • (infinitesimalGen (θ (min i j)) * infinitesimalGen (θ (max i j))) =
            (if i < j then
              (v i * v j) • (infinitesimalGen (θ i) * infinitesimalGen (θ j)) else 0) +
            (if j < i then
              (v i * v j) • (infinitesimalGen (θ j) * infinitesimalGen (θ i)) else 0) +
            (if j = i then
              (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i)) else 0) := by
          intro j
          rcases lt_trichotomy i j with hij | rfl | hji
          · simp [hij, hij.not_gt, hij.ne', min_eq_left hij.le, max_eq_right hij.le]
          · simp
          · simp [hji, hji.not_gt, hji.ne, min_eq_right hji.le, max_eq_left hji.le]
        simp_rw [htri, Finset.sum_add_distrib]
        simp
      simp_rw [hdiag, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, if j < i then
          (v i * v j) • (infinitesimalGen (θ j) * infinitesimalGen (θ i)) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then
          (v i * v j) • (infinitesimalGen (θ i) * infinitesimalGen (θ j)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : j < i <;> simp [hij, mul_comm]
    have hf'_term :
        (∑ i : Fin n, ∑ j : Fin n, if i < j then f' i 0 * f' j 0 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then
          (v i * v j) • (infinitesimalGen (θ i) * infinitesimalGen (θ j)) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, f', f, h0, creaseRot_zero_angle, Submonoid.coe_one,
          one_mul, hv]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      · simp [hij]
    rw [secondOrderVelMatrix_def, hsplit, hswap, hf'_term, ← two_smul ℝ]
  refine ⟨hfirst, ?_⟩
  rw [hf''sum] at hraw
  calc secondOrderVelMatrix θ v + secondOrderAccelMatrix θ a
      = secondOrderAccelMatrix θ a + secondOrderVelMatrix θ v := add_comm _ _
    _ = secondOrderAccelMatrix θ a +
          ((2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, if i < j then f' i 0 * f' j 0 else 0) +
          ∑ i : Fin n, (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i))) := by
        rw [hpair]
    _ = 0 := by
        have hre : secondOrderAccelMatrix θ a +
              ((2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, if i < j then f' i 0 * f' j 0 else 0) +
              ∑ i : Fin n, (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i))) =
            (secondOrderAccelMatrix θ a +
              ∑ i : Fin n, (v i * v i) • (infinitesimalGen (θ i) * infinitesimalGen (θ i))) +
            (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, if i < j then f' i 0 * f' j 0 else 0) := by
          abel
        rw [hre, hraw]

end EntrywiseDeriv

/-- Characterization of `firstOrderMatrix θ v = 0`: vanishing of the `x`- and `y`-moment sums. -/
theorem firstOrderMatrix_eq_zero_iff {n : ℕ} (θ v : Fin n → ℝ) :
    firstOrderMatrix θ v = 0 ↔
      (∑ i : Fin n, Real.cos (θ i) * v i = 0) ∧ (∑ i : Fin n, Real.sin (θ i) * v i = 0) := by
  rw [firstOrderMatrix_def]
  constructor
  · intro h
    have h21 := congrFun (congrFun h 2) 1
    have h02 := congrFun (congrFun h 0) 2
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      infinitesimalGen_apply] at h21 h02
    exact ⟨by simpa [mul_comm] using h21, by simpa [mul_comm] using h02⟩
  · rintro ⟨hx, hy⟩
    have hx' : ∑ i : Fin n, v i * Real.cos (θ i) = 0 := by
      simpa only [mul_comm] using hx
    have hy' : ∑ i : Fin n, v i * Real.sin (θ i) = 0 := by
      simpa only [mul_comm] using hy
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b
    · simp
    · simp
    · simpa using hy'
    · simp
    · simp
    · simpa [Finset.sum_neg_distrib] using neg_eq_zero.mpr hx'
    · simpa [Finset.sum_neg_distrib] using neg_eq_zero.mpr hy'
    · simpa using hx'
    · simp

/-- Sum of `(0, 1)` and `(1, 0)` entries of `secondOrderVelMatrix θ v` factors as
`2 * (∑ sin θ_i v_i) * (∑ cos θ_i v_i)`. -/
theorem secondOrderVelMatrix_01_add_10 {n : ℕ} (θ v : Fin n → ℝ) :
    secondOrderVelMatrix θ v 0 1 + secondOrderVelMatrix θ v 1 0 =
      2 * (∑ i : Fin n, Real.sin (θ i) * v i) * (∑ j : Fin n, Real.cos (θ j) * v j) := by
  simp only [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    infinitesimalGen_mul_apply]
  have h1 : ∀ i j : Fin n,
      (v i * v j) * (Real.sin (θ (min i j)) * Real.cos (θ (max i j))) +
        (v i * v j) * (Real.cos (θ (min i j)) * Real.sin (θ (max i j))) =
      (Real.sin (θ i) * v i) * (Real.cos (θ j) * v j) +
        (Real.sin (θ j) * v j) * (Real.cos (θ i) * v i) := by
    intro i j
    rcases le_total i j with hij | hji
    · simp only [min_eq_left hij, max_eq_right hij]; ring
    · simp only [min_eq_right hji, max_eq_left hji]; ring
  calc (∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (Real.sin (θ (min i j)) * Real.cos (θ (max i j)))) +
        (∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (Real.cos (θ (min i j)) * Real.sin (θ (max i j))))
      = ∑ i : Fin n, ∑ j : Fin n,
          ((Real.sin (θ i) * v i) * (Real.cos (θ j) * v j) +
            (Real.sin (θ j) * v j) * (Real.cos (θ i) * v i)) := by
        simp only [← Finset.sum_add_distrib, h1]
    _ = 2 * (∑ i : Fin n, Real.sin (θ i) * v i) * (∑ j : Fin n, Real.cos (θ j) * v j) := by
        simp only [Finset.sum_add_distrib]
        have h1' : (∑ x : Fin n, ∑ y : Fin n,
            Real.sin (θ x) * v x * (Real.cos (θ y) * v y)) =
            (∑ x : Fin n, Real.sin (θ x) * v x) * (∑ y : Fin n, Real.cos (θ y) * v y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
        have h2' : (∑ x : Fin n, ∑ y : Fin n,
            Real.sin (θ y) * v y * (Real.cos (θ x) * v x)) =
            (∑ x : Fin n, Real.sin (θ x) * v x) * (∑ y : Fin n, Real.cos (θ y) * v y) := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
        rw [h1', h2']
        ring

/-- Coordinate characterization of `secondOrderVelMatrix θ v = 0`: vanishing of both linear moments
together with the `(0, 1)` entry. -/
theorem secondOrderVelMatrix_eq_zero_iff {n : ℕ} (θ v : Fin n → ℝ) :
    secondOrderVelMatrix θ v = 0 ↔
      (∑ i : Fin n, Real.cos (θ i) * v i = 0) ∧
      (∑ i : Fin n, Real.sin (θ i) * v i = 0) ∧
      secondOrderVelMatrix θ v 0 1 = 0 := by
  have hmin_cos : ∀ i j : Fin n,
      (v i * v j) * (Real.cos (θ (min i j)) * Real.cos (θ (max i j))) =
        (Real.cos (θ i) * v i) * (Real.cos (θ j) * v j) := by
    intro i j; rcases le_total i j with hij | hji
    · simp only [min_eq_left hij, max_eq_right hij]; ring
    · simp only [min_eq_right hji, max_eq_left hji]; ring
  have hmin_sin : ∀ i j : Fin n,
      (v i * v j) * (Real.sin (θ (min i j)) * Real.sin (θ (max i j))) =
        (Real.sin (θ i) * v i) * (Real.sin (θ j) * v j) := by
    intro i j; rcases le_total i j with hij | hji
    · simp only [min_eq_left hij, max_eq_right hij]; ring
    · simp only [min_eq_right hji, max_eq_left hji]; ring
  have h00 : secondOrderVelMatrix θ v 0 0 = -(∑ i : Fin n, Real.sin (θ i) * v i) ^ 2 := by
    simp only [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      infinitesimalGen_mul_apply, mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp_rw [hmin_sin, sq, Finset.sum_mul, Finset.mul_sum]
  have h11 : secondOrderVelMatrix θ v 1 1 = -(∑ i : Fin n, Real.cos (θ i) * v i) ^ 2 := by
    simp only [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      infinitesimalGen_mul_apply, mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp_rw [hmin_cos, sq, Finset.sum_mul, Finset.mul_sum]
  have h22 : secondOrderVelMatrix θ v 2 2 =
      -((∑ i : Fin n, Real.cos (θ i) * v i) ^ 2 + (∑ i : Fin n, Real.sin (θ i) * v i) ^ 2) := by
    simp only [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      infinitesimalGen_mul_apply, mul_neg, Finset.sum_neg_distrib]
    congr 1
    have hsep : (∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (Real.cos (θ (min i j)) * Real.cos (θ (max i j)) +
          Real.sin (θ (min i j)) * Real.sin (θ (max i j)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          (v i * v j) * (Real.cos (θ (min i j)) * Real.cos (θ (max i j)))) +
        (∑ i : Fin n, ∑ j : Fin n,
          (v i * v j) * (Real.sin (θ (min i j)) * Real.sin (θ (max i j)))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsep]
    congr 1
    · simp_rw [hmin_cos, sq, Finset.sum_mul, Finset.mul_sum]
    · simp_rw [hmin_sin, sq, Finset.sum_mul, Finset.mul_sum]
  constructor
  · intro h
    have h00z : secondOrderVelMatrix θ v 0 0 = 0 := by rw [h]; rfl
    have h11z : secondOrderVelMatrix θ v 1 1 = 0 := by rw [h]; rfl
    have h01z : secondOrderVelMatrix θ v 0 1 = 0 := by rw [h]; rfl
    rw [h00, neg_eq_zero, sq_eq_zero_iff] at h00z
    rw [h11, neg_eq_zero, sq_eq_zero_iff] at h11z
    exact ⟨h11z, h00z, h01z⟩
  · rintro ⟨hx, hy, h01z⟩
    have h10z : secondOrderVelMatrix θ v 1 0 = 0 := by
      have hadd := secondOrderVelMatrix_01_add_10 θ v
      rw [h01z, zero_add, hx, mul_zero] at hadd
      exact hadd
    ext a b
    fin_cases a <;> fin_cases b
    · change secondOrderVelMatrix θ v 0 0 = 0; rw [h00, hy]; simp
    · exact h01z
    · simp [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply]
    · exact h10z
    · change secondOrderVelMatrix θ v 1 1 = 0; rw [h11, hx]; simp
    · simp [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply]
    · simp [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply]
    · simp [secondOrderVelMatrix_def, Matrix.sum_apply, Matrix.smul_apply]
    · change secondOrderVelMatrix θ v 2 2 = 0; rw [h22, hx, hy]; simp

end Papers.arxiv_2108_12483
