module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector/matrix norms and conical Carathéodory bounds (Section 11 helper)

Norm definitions (`infNorm`, `infNormNat`, `l1Norm`, `familyInfNorm`, `familyInfNormNat`,
`familyL1InfNorm`, `matrixL1InfNorm`), the column-`ℓ₁` determinant bound, Laplace-minor
representations of cone-extremal rays, conical Carathéodory decomposition, and the bound
`minimal_kernel_bound` on minimal nonnegative integer kernel vectors used in `Pottier.lean`.
-/

public section

namespace Papers.arxiv_2109_03025

open scoped BigOperators

/-! ### Norms and hybrid linear sets (Definition 11.1) -/

/-- The `∞`-norm `‖v‖_∞ = max_i |v i|` of an integer vector `v : Fin m → ℤ`. -/
@[expose] def infNorm {m : ℕ} (v : Fin m → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (v i).natAbs)

theorem infNorm_eq {m : ℕ} (v : Fin m → ℤ) :
    infNorm v = Finset.univ.sup (fun i => (v i).natAbs) := rfl

/-- The `∞`-norm `‖v‖_∞ = max_i v i` of a nonnegative integer vector `v : Fin m → ℕ`. -/
@[expose] def infNormNat {m : ℕ} (v : Fin m → ℕ) : ℕ :=
  Finset.univ.sup v

/-- The `ℓ₁`-norm `‖v‖₁ = ∑_i |v i|` of an integer vector `v : Fin m → ℤ`. -/
@[expose] def l1Norm {m : ℕ} (v : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, (v i).natAbs

/-- Family `∞`-norm `‖U‖_∞ = max_{v ∈ U} ‖v‖_∞` for integer vectors. -/
@[expose] def familyInfNorm {m : ℕ} (U : Finset (Fin m → ℤ)) : ℕ :=
  U.sup infNorm

/-- Family `∞`-norm `‖U‖_∞ = max_{v ∈ U} ‖v‖_∞` for nonnegative integer vectors. -/
@[expose] def familyInfNormNat {m : ℕ} (U : Finset (Fin m → ℕ)) : ℕ :=
  U.sup infNormNat

/-- Family `(1, ∞)`-norm `‖U‖_{1,∞} = max_{v ∈ U} ‖v‖₁`. -/
@[expose] def familyL1InfNorm {m : ℕ} (U : Finset (Fin m → ℤ)) : ℕ :=
  U.sup l1Norm

theorem familyL1InfNorm_eq {m : ℕ} (U : Finset (Fin m → ℤ)) :
    familyL1InfNorm U = U.sup l1Norm := rfl

/-- Matrix `(1, ∞)`-norm `‖M‖_{1,∞} = max_j ‖M_j‖₁` (maximum `ℓ₁`-norm over columns). -/
@[expose] def matrixL1InfNorm {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℤ) : ℕ :=
  Finset.univ.sup (fun j => l1Norm (fun i => M i j))

theorem le_infNorm {m : ℕ} (v : Fin m → ℤ) (i : Fin m) : (v i).natAbs ≤ infNorm v :=
  Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)

theorem le_infNormNat {m : ℕ} (v : Fin m → ℕ) (i : Fin m) : v i ≤ infNormNat v :=
  Finset.le_sup (f := v) (Finset.mem_univ i)

theorem infNormNat_le {m : ℕ} {v : Fin m → ℕ} {B : ℕ} (h : ∀ i, v i ≤ B) :
    infNormNat v ≤ B :=
  Finset.sup_le fun i _ => h i

theorem l1Norm_le_matrixL1InfNorm {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℤ) (j : Fin m) :
    l1Norm (fun i => M i j) ≤ matrixL1InfNorm M :=
  Finset.le_sup (f := fun col => l1Norm (fun i => M i col)) (Finset.mem_univ j)


/-! ### Determinant bound, Carathéodory decomposition, and Pottier's bound -/

/-- Column `ℓ₁`-norm bound on integer determinants:
`|det C| ≤ ∏_j ∑_i |C i j|`. -/
private theorem abs_det_le_prod_col_l1 {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) :
    C.det.natAbs ≤ ∏ j : Fin r, ∑ i : Fin r, (C i j).natAbs := by
  have hle : |C.det| ≤ ∏ j : Fin r, ∑ i : Fin r, |C i j| := by
    rw [Matrix.det_apply']
    calc |∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) * ∏ j : Fin r, C (σ j) j|
        ≤ ∑ σ : Equiv.Perm (Fin r), |(Equiv.Perm.sign σ : ℤ) * ∏ j : Fin r, C (σ j) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin r), ∏ j : Fin r, |C (σ j) j| := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      _ ≤ ∑ f : Fin r → Fin r, ∏ j : Fin r, |C (f j) j| := by
          have hinj : Function.Injective (fun σ : Equiv.Perm (Fin r) => (σ : Fin r → Fin r)) :=
            fun σ₁ σ₂ h => Equiv.ext (congrFun h)
          rw [← Finset.sum_image (f := fun f : Fin r → Fin r => ∏ j : Fin r, |C (f j) j|)
            (fun a _ b _ h => hinj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun f _ _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
      _ = ∏ j : Fin r, ∑ i : Fin r, |C i j| := by
          symm
          exact Fintype.prod_sum (fun j i => |C i j|)
  have hcast : (C.det.natAbs : ℤ) ≤ ((∏ j : Fin r, ∑ i : Fin r, (C i j).natAbs : ℕ) : ℤ) := by
    push_cast
    simpa only [← Int.abs_eq_natAbs] using hle
  exact_mod_cast hcast

/-- Arithmetic helper: `b^2 ≤ 3^b` for all `b : ℕ`. -/
private theorem sq_le_three_pow (b : ℕ) : b ^ 2 ≤ 3 ^ b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rcases b with _ | _ | b
    · norm_num
    · norm_num
    · have h1 : (b + 2 + 1) ^ 2 ≤ 3 * (b + 2) ^ 2 := by
        have hl : (b + 2 + 1) ^ 2 = b ^ 2 + 6 * b + 9 := by ring
        have hr : 3 * (b + 2) ^ 2 = 3 * b ^ 2 + 12 * b + 12 := by ring
        omega
      calc (b + 2 + 1) ^ 2 ≤ 3 * (b + 2) ^ 2 := h1
        _ ≤ 3 * 3 ^ (b + 2) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (b + 2 + 1) := by ring

/-- Every integer matrix `B : Matrix (Fin r) (Fin (r + 1)) ℤ` with `r` linearly independent rows
over `ℚ` admits a nonzero integer kernel vector whose entries are signed `r × r` minors of `B`. -/
private theorem exists_minor_kernel_vec {r : ℕ} (B : Matrix (Fin r) (Fin (r + 1)) ℤ)
    (hsurj : Function.Surjective (B.map (Int.cast : ℤ → ℚ)).mulVecLin) :
    ∃ u : Fin (r + 1) → ℤ,
      u ≠ 0 ∧
      B.mulVec u = 0 ∧
      ∀ j : Fin (r + 1), (u j).natAbs = (B.submatrix id (Fin.succAbove j)).det.natAbs := by
  let u : Fin (r + 1) → ℤ := fun j =>
    (-1 : ℤ) ^ (j : ℕ) * (B.submatrix id (Fin.succAbove j)).det
  have hBu : B.mulVec u = 0 := by
    funext i
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
      Matrix.of fun a b => Fin.cases (B i b) (fun a' => B a' b) a
    have hM0 : M.det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
      funext b
      simp [M]
    rw [Matrix.det_succ_row_zero] at hM0
    have hsub : ∀ j : Fin (r + 1),
        M.submatrix Fin.succ j.succAbove = B.submatrix id j.succAbove := by
      intro j; ext a b; simp [M]
    simp only [M, Matrix.of_apply, Fin.cases_zero, hsub] at hM0
    change ∑ j : Fin (r + 1), B i j * u j = 0
    rw [← hM0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u]
    ring
  have hune : u ≠ 0 := by
    intro hu0
    have hdet0 : ∀ j : Fin (r + 1),
        ((B.submatrix id j.succAbove).map (Int.cast : ℤ → ℚ)).det = 0 := by
      intro j
      have huj := congrFun hu0 j
      simp only [u, Pi.zero_apply, mul_eq_zero] at huj
      have hpow : (-1 : ℤ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hdz : (B.submatrix id j.succAbove).det = 0 := huj.resolve_left hpow
      change ((Int.castRingHom ℚ).mapMatrix (B.submatrix id j.succAbove)).det = 0
      rw [← RingHom.map_det, hdz, map_zero]
    -- The `r + 1` columns of `B_Q` span `Fin r → ℚ` (since `B_Q.mulVecLin` is surjective)
    let BQ : Matrix (Fin r) (Fin (r + 1)) ℚ := B.map (Int.cast : ℤ → ℚ)
    let cols : Fin (r + 1) → (Fin r → ℚ) := fun j i => BQ i j
    have hspan : Submodule.span ℚ (Set.range cols) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨w, hw⟩ := hsurj v
      have hvw : v = ∑ j : Fin (r + 1), w j • cols j := by
        funext i
        rw [← hw]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, cols]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hvw]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨I, hIsub, hIspan, hIind⟩ :=
      exists_linearIndependent ℚ (Set.range cols)
    rw [hspan] at hIspan
    have : Finite I := (Set.finite_range cols).subset hIsub
    let : Fintype I := Fintype.ofFinite I
    have hIcard : Fintype.card I = r := by
      have hsp := finrank_span_eq_card hIind
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hIspan, finrank_top,
        Module.finrank_fin_fun] at hsp
      exact hsp.symm
    -- Pick a preimage index in `Fin (r + 1)` for each element of `I`
    have hpre : ∀ x : I, ∃ j : Fin (r + 1), cols j = x.1 := fun x => hIsub x.2
    choose idx hidx using hpre
    have hidx_inj : Function.Injective idx := by
      intro x₁ x₂ h
      exact Subtype.ext (by rw [← hidx x₁, ← hidx x₂, h])
    let S : Finset (Fin (r + 1)) := Finset.univ.image idx
    have hScard : S.card = r := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hIcard]
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hScard]
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcompl
    have hS_eq : S = Finset.univ.image j₀.succAbove := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hmem : j ∈ Finset.univ \ S ↔ j = j₀ := by rw [hj₀, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
      constructor
      · intro hjS
        have hne : j ≠ j₀ := fun h => (hmem.mpr h) hjS
        exact Fin.exists_succAbove_eq hne
      · rintro ⟨a, rfl⟩
        by_contra hnot
        exact Fin.succAbove_ne j₀ a (hmem.mp hnot)
    -- Therefore the `r` columns `cols ∘ j₀.succAbove` are linearly independent
    have hcol_ind : LinearIndependent ℚ (fun a : Fin r => cols (j₀.succAbove a)) := by
      have hbij : ∃ e : Fin r ≃ I, ∀ a, idx (e a) = j₀.succAbove a := by
        have hmemS : ∀ a : Fin r, j₀.succAbove a ∈ S := fun a =>
          hS_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
        have hpick : ∀ a : Fin r, ∃ x : I, idx x = j₀.succAbove a := fun a => by
          rcases Finset.mem_image.mp (hmemS a) with ⟨x, _, hx⟩
          exact ⟨x, hx⟩
        choose e he using hpick
        have he_inj : Function.Injective e := fun a₁ a₂ h =>
          Fin.succAbove_right_injective (by rw [← he a₁, ← he a₂, h])
        have he_bij : Function.Bijective e :=
          (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by simp [hIcard]⟩
        exact ⟨Equiv.ofBijective e he_bij, he⟩
      obtain ⟨e, he⟩ := hbij
      have hcomp : (fun a : Fin r => cols (j₀.succAbove a)) =
          (fun x : I => (x : Fin r → ℚ)) ∘ e := by
        funext a; rw [← he a, Function.comp_apply, hidx]
      rw [hcomp]
      exact hIind.comp e e.injective
    have hdet_ne : ((B.submatrix id j₀.succAbove).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      let M0 : Matrix (Fin r) (Fin r) ℚ := (B.submatrix id j₀.succAbove).map (Int.cast : ℤ → ℚ)
      have hMinj : Function.Injective M0.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        have hcomb : ∑ a : Fin r, v a • cols (j₀.succAbove a) = 0 := by
          funext i
          have hi := congrFun (LinearMap.mem_ker.mp hv) i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M0, Matrix.map_apply,
            Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols, BQ,
            Matrix.map_apply]
          rw [← hi]
          refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        exact funext (Fintype.linearIndependent_iff.mp hcol_ind v hcomb)
      have hMbij : Function.Bijective M0.mulVecLin :=
        ⟨hMinj, LinearMap.injective_iff_surjective.mp hMinj⟩
      let eM := LinearEquiv.ofBijective M0.mulVecLin hMbij
      let N0 : Matrix (Fin r) (Fin r) ℚ := LinearMap.toMatrix' eM.symm.toLinearMap
      have hMN : M0 * N0 = 1 := by
        apply LinearMap.toMatrix'.symm.injective
        ext v x
        have h : M0.mulVec (eM.symm (Pi.single v 1)) = Pi.single v 1 :=
          eM.apply_symm_apply (Pi.single v 1)
        simpa [N0] using congrFun h x
      intro h0
      have hdet1 : (M0 * N0).det = 1 := by rw [hMN, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    exact hdet_ne (hdet0 j₀)
  refine ⟨u, hune, hBu, fun j => ?_⟩
  simp only [u, Int.natAbs_mul, Int.natAbs_pow]
  norm_num

/-- A cone-extremal nonnegative rational kernel vector `w` of `A : Matrix (Fin d) (Fin n) ℤ`
(meaning `ker(A|_supp(w))` is `1`-dimensional) is a positive rational multiple of a nonnegative
integer kernel vector `u` whose entries are `|det(B_j)|` for `(s - 1) × (s - 1)` submatrices of `A`
with `s = |supp(w)|`, `s - 1 ≤ d`, `s - 1 < n`. -/
private theorem exists_minor_rep_of_extremal {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℤ)
    {w : Fin n → ℚ} (hw0 : 0 ≤ w) (hwne : w ≠ 0)
    (hAw : (A.map (Int.cast : ℤ → ℚ)).mulVec w = 0)
    (hext : ∀ v : Fin n → ℚ, (∀ j, w j = 0 → v j = 0) →
      (A.map (Int.cast : ℤ → ℚ)).mulVec v = 0 → ∃ c : ℚ, v = c • w) :
    ∃ (u : Fin n → ℕ) (c : ℚ) (r : ℕ) (rows : Fin r → Fin d) (cols : Fin (r + 1) → Fin n),
      0 < c ∧
      (∀ j, (w j : ℚ) = c * (u j : ℚ)) ∧
      u ≠ 0 ∧
      A.mulVec (fun j => (u j : ℤ)) = 0 ∧
      Function.Injective rows ∧
      Function.Injective cols ∧
      r ≤ d ∧ r + 1 ≤ n ∧
      ∀ j, u j ≤ Finset.univ.sup (fun a : Fin (r + 1) =>
        (A.submatrix rows (cols ∘ Fin.succAbove a)).det.natAbs) := by
  let I : Finset (Fin n) := Finset.univ.filter (fun j => w j ≠ 0)
  have hI_nonempty : I.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hwne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hIpos : 0 < I.card := Finset.card_pos.mpr hI_nonempty
  set r : ℕ := I.card - 1 with hr_def
  have hIcard : I.card = r + 1 := by omega
  let eI : Fin (r + 1) ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
  let cols : Fin (r + 1) → Fin n := fun a => (eI a).1
  have hcols_inj : Function.Injective cols := fun a b h => eI.injective (Subtype.ext h)
  let AI : Matrix (Fin d) (Fin (r + 1)) ℚ :=
    (A.map (Int.cast : ℤ → ℚ)).submatrix id cols
  -- `ker(AI)` has dimension 1, spanned by `w ∘ cols`
  have hker_dim : Module.finrank ℚ (LinearMap.ker AI.mulVecLin) = 1 := by
    let wI : Fin (r + 1) → ℚ := w ∘ cols
    have hwI_ne : wI ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ := hI_nonempty
      have hj' : w j ≠ 0 := (Finset.mem_filter.mp hj).2
      have := congrFun h0 (eI.symm ⟨j, hj⟩)
      simp only [wI, cols, Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact hj' this
    have hwI_ker : wI ∈ LinearMap.ker AI.mulVecLin := by
      rw [LinearMap.mem_ker]
      funext i
      have hi := congrFun hAw i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, AI, Matrix.submatrix_apply,
        id_eq, wI, Function.comp_apply, Pi.zero_apply] at hi ⊢
      rw [← hi]
      have hsumI : ∑ j : Fin n, (A.map (Int.cast : ℤ → ℚ)) i j * w j =
          ∑ j ∈ I, (A.map (Int.cast : ℤ → ℚ)) i j * w j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ I) fun j _ hjI => ?_
        have hwj : w j = 0 := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjI
          exact hjI
        simp [hwj]
      rw [hsumI]
      refine Finset.sum_bij (fun a _ => cols a) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a _; exact (eI a).2
      · intro a₁ _ a₂ _ h; exact hcols_inj h
      · intro j hj; exact ⟨eI.symm ⟨j, hj⟩, Finset.mem_univ _, by simp [cols]⟩
    have hker_eq : LinearMap.ker AI.mulVecLin = Submodule.span ℚ {wI} := by
      apply le_antisymm
      · intro v hv
        let vExt : Fin n → ℚ := fun j =>
          if h : j ∈ I then v (eI.symm ⟨j, h⟩) else 0
        have hvExt_supp : ∀ j, w j = 0 → vExt j = 0 := by
          intro j hwj
          have hjI : j ∉ I := by simp [I, hwj]
          simp [vExt, hjI]
        have hvExt_ker : (A.map (Int.cast : ℤ → ℚ)).mulVec vExt = 0 := by
          funext i
          have hi := congrFun (LinearMap.mem_ker.mp hv) i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, AI, Matrix.submatrix_apply,
            id_eq, Pi.zero_apply] at hi ⊢
          rw [← hi]
          have hsumI : ∑ j : Fin n, (A.map (Int.cast : ℤ → ℚ)) i j * vExt j =
              ∑ j ∈ I, (A.map (Int.cast : ℤ → ℚ)) i j * vExt j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ I) fun j _ hjI => ?_
            simp [vExt, hjI]
          rw [hsumI]
          refine Finset.sum_bij (fun j hj => eI.symm ⟨j, hj⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ h
            have := eI.symm.injective h
            exact congrArg Subtype.val this
          · intro a _
            exact ⟨cols a, (eI a).2, by simp [cols]⟩
          · intro j hj
            simp [vExt, hj, cols]
        obtain ⟨c, hc⟩ := hext vExt hvExt_supp hvExt_ker
        rw [Submodule.mem_span_singleton]
        refine ⟨c, ?_⟩
        funext a
        have ha := congrFun hc (cols a)
        simp only [vExt, (eI a).2, ↓reduceDIte, cols, Pi.smul_apply] at ha
        simpa [wI, cols] using ha.symm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hwI_ker
    rw [hker_eq, finrank_span_singleton hwI_ne]
  -- Rank-nullity: `finrank (range AI.mulVecLin) = r`, hence row-space has dimension `r`
  have hrank : Module.finrank ℚ (LinearMap.range AI.mulVecLin) = r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker AI.mulVecLin
    rw [hker_dim, Module.finrank_fin_fun] at hrn
    omega
  have hrd : r ≤ d := by
    have hle := Submodule.finrank_le (LinearMap.range AI.mulVecLin)
    rw [hrank, Module.finrank_fin_fun] at hle
    exact hle
  -- Row-space of `AI` is `range AI.transpose.mulVecLin`, which has the same dimension `r`!
  -- Extract `r` linearly independent rows of `AI`
  let rowVec : Fin d → (Fin (r + 1) → ℚ) := fun i j => AI i j
  have hrow_rank : Module.finrank ℚ (Submodule.span ℚ (Set.range rowVec)) = r := by
    -- `span (range rowVec) = range AI.transpose.mulVecLin`
    have hspan_eq :
        Submodule.span ℚ (Set.range rowVec) = LinearMap.range AI.transpose.mulVecLin := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        funext j
        simp [rowVec]
      · rintro _ ⟨v, rfl⟩
        have hv : AI.transpose.mulVecLin v = ∑ i : Fin d, v i • rowVec i := by
          funext j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowVec]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hv]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hspan_eq]
    -- `finrank (range AI.transpose) = finrank (range AI)` via `Matrix.rank_transpose`
    have hrt : AI.transpose.rank = AI.rank := Matrix.rank_transpose AI
    simpa [Matrix.rank, hrank] using hrt
  obtain ⟨R, hRsub, hRspan, hRind⟩ := exists_linearIndependent ℚ (Set.range rowVec)
  have : Finite R := (Set.finite_range rowVec).subset hRsub
  let : Fintype R := Fintype.ofFinite R
  have hRcard : Fintype.card R = r := by
    have hsp := finrank_span_eq_card hRind
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hRspan, hrow_rank] at hsp
    exact hsp.symm
  choose rowIdx hrowIdx using fun x : R => hRsub x.2
  have hrowIdx_inj : Function.Injective rowIdx := fun x₁ x₂ h =>
    Subtype.ext (by rw [← hrowIdx x₁, ← hrowIdx x₂, h])
  let eR : Fin r ≃ R := (Fintype.equivFinOfCardEq hRcard).symm
  let rows : Fin r → Fin d := fun a => rowIdx (eR a)
  have hrows_inj : Function.Injective rows := hrowIdx_inj.comp eR.injective
  let B : Matrix (Fin r) (Fin (r + 1)) ℤ := A.submatrix rows cols
  have hBsurj : Function.Surjective (B.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    let BQ : Matrix (Fin r) (Fin (r + 1)) ℚ := B.map (Int.cast : ℤ → ℚ)
    have hBQ_rows : LinearIndependent ℚ (fun a : Fin r => fun j : Fin (r + 1) => BQ a j) := by
      have heq : (fun a : Fin r => fun j : Fin (r + 1) => BQ a j) =
          (fun x : R => (x : Fin (r + 1) → ℚ)) ∘ eR := by
        funext a j
        simp only [BQ, B, Matrix.map_apply, Matrix.submatrix_apply, Function.comp_apply, rows]
        have := congrFun (hrowIdx (eR a)) j
        simpa [rowVec, AI] using this
      rw [heq]
      exact hRind.comp eR eR.injective
    have hBQt_inj : Function.Injective BQ.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hcomb : ∑ a : Fin r, v a • (fun j : Fin (r + 1) => BQ a j) = 0 := by
        funext j
        have hj := congrFun (LinearMap.mem_ker.mp hv) j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hj]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      exact funext (Fintype.linearIndependent_iff.mp hBQ_rows v hcomb)
    have hrankB : Module.finrank ℚ (LinearMap.range BQ.mulVecLin) = r := by
      have h1 : BQ.rank = BQ.transpose.rank := (Matrix.rank_transpose BQ).symm
      have h2 : BQ.transpose.rank = r := by
        change Module.finrank ℚ (LinearMap.range BQ.transpose.mulVecLin) = r
        rw [LinearMap.finrank_range_of_inj hBQt_inj, Module.finrank_fin_fun]
      exact h1.trans h2
    have htop : LinearMap.range BQ.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrankB, Module.finrank_fin_fun])
    exact LinearMap.range_eq_top.mp htop
  obtain ⟨uZ, huZ_ne, hBuZ, huZ_abs⟩ := exists_minor_kernel_vec B hBsurj
  -- Extend `uZ` by `0` outside `I` to `Fin n → ℤ`
  let uExt : Fin n → ℤ := fun j => if h : j ∈ I then uZ (eI.symm ⟨j, h⟩) else 0
  have huExt_ker : (A.map (Int.cast : ℤ → ℚ)).mulVec (fun j => (uExt j : ℚ)) = 0 := by
    -- Every row of `AI` is in `span R`, and `uZ` is orthogonal to every row in `R`
    have huZ_orth : ∀ i : Fin d, ∑ a : Fin (r + 1), AI i a * (uZ a : ℚ) = 0 := by
      have hR_orth : ∀ x ∈ Submodule.span ℚ R, ∑ a : Fin (r + 1), x a * (uZ a : ℚ) = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          let a : Fin r := eR.symm ⟨y, hy⟩
          have hya : (fun j => (B a j : ℚ)) = y := by
            funext j
            have := congrFun (hrowIdx ⟨y, hy⟩) j
            simpa [B, AI, rowVec, rows, a] using this
          have hBa := congrFun hBuZ a
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hBa
          have hcast : ∑ j : Fin (r + 1), (B a j : ℚ) * (uZ j : ℚ) = 0 := by
            exact_mod_cast hBa
          simpa [← hya] using hcast
        | zero => simp
        | add x₁ x₂ _ _ ih₁ ih₂ =>
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
        | smul c x _ ih =>
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih, mul_zero]
      intro i
      have hi_mem : rowVec i ∈ Submodule.span ℚ R := by
        rw [hRspan]; exact Submodule.subset_span ⟨i, rfl⟩
      exact hR_orth (rowVec i) hi_mem
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsumI : ∑ j : Fin n, (A.map (Int.cast : ℤ → ℚ)) i j * (uExt j : ℚ) =
        ∑ j ∈ I, (A.map (Int.cast : ℤ → ℚ)) i j * (uExt j : ℚ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun j _ hjI => ?_
      simp [uExt, hjI]
    rw [hsumI, ← huZ_orth i]
    refine Finset.sum_bij (fun j hj => eI.symm ⟨j, hj⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h; exact congrArg Subtype.val (eI.symm.injective h)
    · intro a _; exact ⟨cols a, (eI a).2, by simp [cols]⟩
    · intro j hj; simp [uExt, hj, AI, cols]
  have huExt_supp : ∀ j, w j = 0 → (uExt j : ℚ) = 0 := by
    intro j hwj
    have hjI : j ∉ I := by simp [I, hwj]
    simp [uExt, hjI]
  obtain ⟨κ, hκ⟩ := hext (fun j => (uExt j : ℚ)) huExt_supp huExt_ker
  have hκ_ne : κ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hκ
    apply huZ_ne
    funext a
    have ha := congrFun hκ (cols a)
    simp only [uExt, (eI a).2, ↓reduceDIte, cols, Pi.zero_apply, Int.cast_eq_zero] at ha
    simpa using ha
  -- Pick sign `±1` so that `u = |uExt| ≥ 0` satisfies `w = |κ|⁻¹ • u`
  let u : Fin n → ℕ := fun j => (uExt j).natAbs
  have hsign : (∀ j, (u j : ℚ) = |κ| * w j) := by
    intro j
    have hj := congrFun hκ j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have h1 : |(uExt j : ℚ)| = |κ| * w j := by
      rw [hj, abs_mul, abs_of_nonneg (hw0 j)]
    have h2 : (u j : ℚ) = |(uExt j : ℚ)| := by
      simp only [u, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact h2.trans h1
  have hcpos : 0 < |κ|⁻¹ := inv_pos.mpr (abs_pos.mpr hκ_ne)
  have hwu : ∀ j, w j = |κ|⁻¹ * (u j : ℚ) := by
    intro j
    rw [hsign j, inv_mul_cancel_left₀ (abs_ne_zero.mpr hκ_ne)]
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hwne
    funext j
    rw [hwu j, congrFun hu0 j]
    simp
  have hAu : A.mulVec (fun j => (u j : ℤ)) = 0 := by
    funext i
    have hi : ((A.mulVec (fun j => (u j : ℤ)) i : ℤ) : ℚ) = 0 := by
      have h1 : ((A.mulVec (fun j => (u j : ℤ)) i : ℤ) : ℚ) =
          ((A.map (Int.cast : ℤ → ℚ)).mulVec (fun j => (u j : ℚ))) i := by
        simp [Matrix.mulVec, dotProduct]
      rw [h1]
      have h2 : (fun j => (u j : ℚ)) = |κ| • w := funext hsign
      rw [h2, Matrix.mulVec_smul, hAw, Pi.smul_apply, Pi.zero_apply, smul_zero]
    exact_mod_cast hi
  refine ⟨u, |κ|⁻¹, r, rows, cols, hcpos, hwu, hu_ne, hAu, hrows_inj, hcols_inj, hrd, ?_, ?_⟩
  · have := Finset.card_le_univ I
    rw [hIcard, Fintype.card_fin] at this
    exact this
  · intro j
    by_cases hjI : j ∈ I
    · simp only [u, uExt, hjI, ↓reduceDIte]
      rw [huZ_abs (eI.symm ⟨j, hjI⟩)]
      exact Finset.le_sup (f := fun a : Fin (r + 1) =>
        (A.submatrix rows (cols ∘ Fin.succAbove a)).det.natAbs) (Finset.mem_univ _)
    · simp [u, uExt, hjI]

/-- Conical Carathéodory decomposition: every nonnegative rational kernel vector `w` of `A` is a
positive rational linear combination of `ℚ`-linearly independent cone-extremal integer kernel
vectors supported inside `supp(w)`. -/
private theorem exists_caratheodory_decomp {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℤ)
    (M0 Y0 : ℕ) (hM : ∀ (j : Fin n), (j : ℕ) + 1 < n → l1Norm (fun i => A i j) ≤ M0)
    (hY : ∀ (i : Fin d) (j : Fin n), (j : ℕ) + 1 = n → (A i j).natAbs ≤ Y0) :
    let bound : ℕ :=
      if d = 0 ∨ n ≤ 1 then 1
      else min d (n - 1) * (M0 + Y0 + 2) ^ min d (n - 1)
    ∀ w : Fin n → ℚ, 0 ≤ w → (A.map (Int.cast : ℤ → ℚ)).mulVec w = 0 →
      ∃ l : List (ℚ × (Fin n → ℕ)),
        (∀ p ∈ l, 0 < p.1 ∧ p.2 ≠ 0 ∧ A.mulVec (fun j => (p.2 j : ℤ)) = 0 ∧
          ∀ j, p.2 j ≤ bound) ∧
        LinearIndependent ℚ (fun k : Fin l.length => fun j : Fin n => ((l.get k).2 j : ℚ)) ∧
        w = (l.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum := by
  intro bound
  -- Step 1: Decompose without linear independence, by induction on `|supp(w)|`
  have hstep1 : ∀ s : ℕ, ∀ w : Fin n → ℚ,
      (Finset.univ.filter (fun j => w j ≠ 0)).card ≤ s →
      0 ≤ w → (A.map (Int.cast : ℤ → ℚ)).mulVec w = 0 →
      ∃ l : List (ℚ × (Fin n → ℕ)),
        (∀ p ∈ l, 0 < p.1 ∧ p.2 ≠ 0 ∧ A.mulVec (fun j => (p.2 j : ℤ)) = 0 ∧
          ∀ j, p.2 j ≤ bound) ∧
        w = (l.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum := by
    intro s
    induction s with
    | zero =>
      intro w hcard _ _
      have hw0 : w = 0 := by
        funext j
        by_contra hne
        have hmem : j ∈ Finset.univ.filter (fun j => w j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      exact ⟨[], by simp, by simp [hw0]⟩
    | succ s ih =>
      intro w hcard hw0 hAw
      by_cases hw_zero : w = 0
      · exact ⟨[], by simp, by simp [hw_zero]⟩
      · by_cases hext : ∀ v : Fin n → ℚ, (∀ j, w j = 0 → v j = 0) →
            (A.map (Int.cast : ℤ → ℚ)).mulVec v = 0 → ∃ c : ℚ, v = c • w
        · -- Extremal case: use Laplace-minor integer representative
          obtain ⟨u, c, r, rows, cols, hcpos, hwu, hune, hAu, hrows_inj, hcols_inj, hrd, hrn,
            hubound⟩ := exists_minor_rep_of_extremal A hw0 hw_zero hAw hext
          have hu_le : ∀ j, u j ≤ bound := by
            intro j
            refine (hubound j).trans (Finset.sup_le fun a _ => ?_)
            have hdet := abs_det_le_prod_col_l1 (A.submatrix rows (cols ∘ Fin.succAbove a))
            by_cases hr0 : r = 0
            · subst hr0
              simp only [Finset.univ_eq_empty, Finset.prod_empty] at hdet
              refine hdet.trans ?_
              simp only [bound]
              split_ifs with h
              · exact le_rfl
              · push Not at h
                have hmin : 1 ≤ min d (n - 1) := by omega
                have hpow : 1 ≤ (M0 + Y0 + 2) ^ min d (n - 1) := Nat.one_le_pow _ _ (by omega)
                nlinarith
            · have hdpos : d ≠ 0 := by omega
              have hn1 : ¬ n ≤ 1 := by omega
              have hr_le : r ≤ min d (n - 1) := by omega
              -- Bound each column of the `r × r` minor
              let colIdx : Fin r → Fin n := cols ∘ Fin.succAbove a
              have hcolIdx_inj : Function.Injective colIdx :=
                hcols_inj.comp (Fin.succAbove_right_injective)
              have hcol_norm : ∀ b : Fin r,
                  ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs ≤
                    if (colIdx b : ℕ) + 1 = n then r * Y0 else M0 := by
                intro b
                split_ifs with hlast
                · calc ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs
                      ≤ ∑ _i : Fin r, Y0 :=
                        Finset.sum_le_sum fun i _ => hY (rows i) (colIdx b) hlast
                    _ = r * Y0 := by simp
                · have hlt : (colIdx b : ℕ) + 1 < n := by have := (colIdx b).isLt; omega
                  calc ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs
                      = ∑ i ∈ Finset.univ.image rows, (A i (colIdx b)).natAbs := by
                          symm; exact Finset.sum_image (fun x _ y _ h => hrows_inj h)
                    _ ≤ ∑ i : Fin d, (A i (colIdx b)).natAbs :=
                          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                    _ ≤ M0 := hM (colIdx b) hlt
              have hprod : ∏ b : Fin r, ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs ≤
                  r * (M0 + Y0 + 2) ^ r := by
                by_cases hex : ∃ b₀ : Fin r, (colIdx b₀ : ℕ) + 1 = n
                · obtain ⟨b₀, hb₀⟩ := hex
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
                  have h1 : ∑ i : Fin r, (A (rows i) (colIdx b₀)).natAbs ≤
                      r * (M0 + Y0 + 2) := by
                    have := hcol_norm b₀
                    rw [ite_eq_left hb₀] at this
                    calc ∑ i : Fin r, (A (rows i) (colIdx b₀)).natAbs
                        ≤ r * Y0 := this
                      _ ≤ r * (M0 + Y0 + 2) := Nat.mul_le_mul_left r (by omega)
                  have h2 : ∏ b ∈ Finset.univ.erase b₀,
                        ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs ≤
                      (M0 + Y0 + 2) ^ (r - 1) := by
                    calc ∏ b ∈ Finset.univ.erase b₀,
                          ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs
                        ≤ ∏ _b ∈ Finset.univ.erase b₀, (M0 + Y0 + 2) := by
                            refine Finset.prod_le_prod fun b hb => ?_
                            have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
                            have hnot : ¬ (colIdx b : ℕ) + 1 = n := fun h =>
                              hne (hcolIdx_inj (Fin.ext (by omega)))
                            have := hcol_norm b
                            rw [ite_eq_right hnot] at this
                            omega
                      _ = (M0 + Y0 + 2) ^ (Finset.univ.erase b₀).card := Finset.prod_const _
                      _ = (M0 + Y0 + 2) ^ (r - 1) := by simp
                  calc (∑ i : Fin r, (A (rows i) (colIdx b₀)).natAbs) *
                        ∏ b ∈ Finset.univ.erase b₀, ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs
                      ≤ (r * (M0 + Y0 + 2)) * (M0 + Y0 + 2) ^ (r - 1) := Nat.mul_le_mul h1 h2
                    _ = r * (M0 + Y0 + 2) ^ (r - 1 + 1) := by rw [pow_succ]; ring
                    _ = r * (M0 + Y0 + 2) ^ r := by rw [Nat.sub_add_cancel (by omega)]
                · push Not at hex
                  calc ∏ b : Fin r, ∑ i : Fin r, (A (rows i) (colIdx b)).natAbs
                      ≤ ∏ _b : Fin r, (M0 + Y0 + 2) := by
                          refine Finset.prod_le_prod fun b _ => ?_
                          have := hcol_norm b
                          rw [ite_eq_right (hex b)] at this
                          omega
                    _ = (M0 + Y0 + 2) ^ r := by simp
                    _ ≤ r * (M0 + Y0 + 2) ^ r :=
                          Nat.le_mul_of_pos_left _ (by omega)
              refine hdet.trans (hprod.trans ?_)
              simp only [bound, hdpos, hn1, or_self, ↓reduceIte]
              exact Nat.mul_le_mul hr_le (Nat.pow_le_pow_right (by omega) hr_le)
          refine ⟨[(c, u)], ?_, ?_⟩
          · intro p hp
            rw [List.mem_singleton] at hp; subst hp
            exact ⟨hcpos, hune, hAu, hu_le⟩
          · funext j; simp [hwu j]
        · -- Non-extremal case: split `w` into two vectors of strictly smaller support
          push Not at hext
          obtain ⟨v, hvsupp, hAv, hvnot⟩ := hext
          let I : Finset (Fin n) := Finset.univ.filter (fun j => w j ≠ 0)
          have hI_nonempty : I.Nonempty := by
            obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_zero
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          obtain ⟨jMax, hjMaxI, hjMax⟩ := Finset.exists_max_image I (fun j => v j / w j) hI_nonempty
          obtain ⟨jMin, hjMinI, hjMin⟩ := Finset.exists_min_image I (fun j => v j / w j) hI_nonempty
          set μ : ℚ := v jMax / w jMax
          set ν : ℚ := v jMin / w jMin
          have hν_le_μ : ν ≤ μ := hjMin jMax hjMaxI
          have hν_lt_μ : ν < μ := by
            refine lt_of_le_of_ne hν_le_μ fun heq => hvnot μ ?_
            funext j
            by_cases hj : w j = 0
            · simp [hvsupp j hj, hj]
            · have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
              have h1 : v j / w j ≤ μ := hjMax j hjI
              have h2 : μ ≤ v j / w j := heq ▸ hjMin j hjI
              have h3 : v j / w j = μ := le_antisymm h1 h2
              have h4 : v j = μ * w j := (div_eq_iff hj).mp h3
              simpa [Pi.smul_apply, smul_eq_mul] using h4
          let w₁ : Fin n → ℚ := μ • w - v
          let w₂ : Fin n → ℚ := v - ν • w
          have hw₁0 : 0 ≤ w₁ := by
            intro j
            simp only [w₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
            by_cases hj : w j = 0
            · simp [hj, hvsupp j hj]
            · have hpos : 0 < w j := lt_of_le_of_ne (hw0 j) (Ne.symm hj)
              have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
              exact (div_le_iff₀ hpos).mp (hjMax j hjI)
          have hw₂0 : 0 ≤ w₂ := by
            intro j
            simp only [w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
            by_cases hj : w j = 0
            · simp [hj, hvsupp j hj]
            · have hpos : 0 < w j := lt_of_le_of_ne (hw0 j) (Ne.symm hj)
              have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
              exact (le_div_iff₀ hpos).mp (hjMin j hjI)
          have hAw₁ : (A.map (Int.cast : ℤ → ℚ)).mulVec w₁ = 0 := by
            simp [w₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hAw, hAv]
          have hAw₂ : (A.map (Int.cast : ℤ → ℚ)).mulVec w₂ = 0 := by
            simp [w₂, Matrix.mulVec_sub, Matrix.mulVec_smul, hAw, hAv]
          have hsub₁ : Finset.univ.filter (fun j => w₁ j ≠ 0) ⊂ I := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨jMax, hjMaxI, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, w₁, Pi.sub_apply,
                Pi.smul_apply, smul_eq_mul, μ]
              have hjMax0 : w jMax ≠ 0 := (Finset.mem_filter.mp hjMaxI).2
              rw [div_mul_cancel₀ _ hjMax0, sub_self]
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, I] at hj ⊢
              intro hwj; apply hj; simp [w₁, hwj, hvsupp j hwj]
          have hsub₂ : Finset.univ.filter (fun j => w₂ j ≠ 0) ⊂ I := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨jMin, hjMinI, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, w₂, Pi.sub_apply,
                Pi.smul_apply, smul_eq_mul, ν]
              have hjMin0 : w jMin ≠ 0 := (Finset.mem_filter.mp hjMinI).2
              rw [div_mul_cancel₀ _ hjMin0, sub_self]
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, I] at hj ⊢
              intro hwj; apply hj; simp [w₂, hwj, hvsupp j hwj]
          have hIcard_le : I.card ≤ s + 1 := hcard
          have hc₁ : (Finset.univ.filter (fun j => w₁ j ≠ 0)).card ≤ s := by
            have := Finset.card_lt_card hsub₁; omega
          have hc₂ : (Finset.univ.filter (fun j => w₂ j ≠ 0)).card ≤ s := by
            have := Finset.card_lt_card hsub₂; omega
          obtain ⟨l₁, hl₁, hw₁_eq⟩ := ih w₁ hc₁ hw₁0 hAw₁
          obtain ⟨l₂, hl₂, hw₂_eq⟩ := ih w₂ hc₂ hw₂0 hAw₂
          let α : ℚ := (μ - ν)⁻¹
          have hαpos : 0 < α := inv_pos.mpr (sub_pos.mpr hν_lt_μ)
          let l : List (ℚ × (Fin n → ℕ)) :=
            l₁.map (fun p => (α * p.1, p.2)) ++ l₂.map (fun p => (α * p.1, p.2))
          refine ⟨l, ?_, ?_⟩
          · intro p hp
            simp only [l, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hl₁ q hq
              exact ⟨mul_pos hαpos h1, h2, h3, h4⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hl₂ q hq
              exact ⟨mul_pos hαpos h1, h2, h3, h4⟩
          · have hscale : ∀ m : List (ℚ × (Fin n → ℕ)),
                ((m.map (fun p => (α * p.1, p.2))).map
                  (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum =
                α • (m.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum := by
              intro m
              induction m with
              | nil => simp
              | cons a as ihm =>
                simp only [List.map_cons, List.sum_cons, ihm, smul_add, mul_smul]
            simp only [l, List.map_append, List.sum_append, hscale, ← hw₁_eq, ← hw₂_eq]
            funext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂, Pi.sub_apply, α]
            have hne : μ - ν ≠ 0 := sub_ne_zero.mpr (ne_of_gt hν_lt_μ)
            rw [← mul_add]
            have hsum : (μ * w j - v j) + (v j - ν * w j) = (μ - ν) * w j := by ring
            rw [hsum, inv_mul_cancel_left₀ hne]
  -- Step 2: Prune any positive combination to a `ℚ`-linearly independent subset
  have hprune : ∀ k : ℕ, ∀ l : List (ℚ × (Fin n → ℕ)), l.length ≤ k →
      (∀ p ∈ l, 0 < p.1 ∧ p.2 ≠ 0 ∧ A.mulVec (fun j => (p.2 j : ℤ)) = 0 ∧
        ∀ j, p.2 j ≤ bound) →
      ∃ l' : List (ℚ × (Fin n → ℕ)),
        (∀ p ∈ l', 0 < p.1 ∧ p.2 ≠ 0 ∧ A.mulVec (fun j => (p.2 j : ℤ)) = 0 ∧
          ∀ j, p.2 j ≤ bound) ∧
        LinearIndependent ℚ (fun idx : Fin l'.length => fun j : Fin n => ((l'.get idx).2 j : ℚ)) ∧
        (l'.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum =
          (l.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum := by
    intro k
    induction k with
    | zero =>
      intro l hlen hl
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0
      refine ⟨[], hl, ?_, rfl⟩
      simp only [List.length_nil]
      exact linearIndependent_empty_type
    | succ k ih =>
      intro l hlen hl
      by_cases hind : LinearIndependent ℚ
          (fun idx : Fin l.length => fun j : Fin n => ((l.get idx).2 j : ℚ))
      · exact ⟨l, hl, hind, rfl⟩
      · rw [Fintype.linearIndependent_iff] at hind
        push Not at hind
        obtain ⟨c₀, hc₀sum, idx₀, hc₀ne⟩ := hind
        obtain ⟨c, hcsum, idx₁, hcpos⟩ : ∃ c : Fin l.length → ℚ,
            (∑ idx : Fin l.length, c idx • (fun j : Fin n => ((l.get idx).2 j : ℚ))) = 0 ∧
            ∃ idx₁ : Fin l.length, 0 < c idx₁ := by
          rcases lt_or_gt_of_ne hc₀ne with hlt | hgt
          · refine ⟨-c₀, ?_, idx₀, neg_pos.mpr hlt⟩
            simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc₀sum, neg_zero]
          · exact ⟨c₀, hc₀sum, idx₀, hgt⟩
        let Pset : Finset (Fin l.length) := Finset.univ.filter (fun idx => 0 < c idx)
        have hPne : Pset.Nonempty := ⟨idx₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcpos⟩⟩
        obtain ⟨idxMin, hidxMinP, hidxMin⟩ :=
          Finset.exists_min_image Pset (fun idx => (l.get idx).1 / c idx) hPne
        have hcMin : 0 < c idxMin := (Finset.mem_filter.mp hidxMinP).2
        set t : ℚ := (l.get idxMin).1 / c idxMin
        have htpos : 0 < t := div_pos (hl _ (List.get_mem l idxMin)).1 hcMin
        have hnew_nonneg : ∀ idx : Fin l.length, 0 ≤ (l.get idx).1 - t * c idx := by
          intro idx
          by_cases hci : 0 < c idx
          · have hmem : idx ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
            have hle := hidxMin idx hmem
            have : t * c idx ≤ (l.get idx).1 := (le_div_iff₀ hci).mp hle
            linarith
          · have hle : c idx ≤ 0 := not_lt.mp hci
            have h1 : t * c idx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hle
            have h2 : 0 < (l.get idx).1 := (hl _ (List.get_mem l idx)).1
            linarith
        have hnew_zero : (l.get idxMin).1 - t * c idxMin = 0 := by
          simp only [t, div_mul_cancel₀ _ hcMin.ne', sub_self]
        -- Build new list keeping only indices with strictly positive new coefficient
        let keep : List (Fin l.length) :=
          (List.finRange l.length).filter (fun idx => decide (0 < (l.get idx).1 - t * c idx))
        let l₁ : List (ℚ × (Fin n → ℕ)) :=
          keep.map (fun idx => ((l.get idx).1 - t * c idx, (l.get idx).2))
        have hidxMin_notMem : idxMin ∉ keep := by
          simp only [keep, List.mem_filter, decide_eq_true_eq, not_and]
          intro _
          linarith [hnew_zero]
        have hkeep_len : keep.length < l.length := by
          have hsub : keep.toFinset ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            exact ⟨idxMin, Finset.mem_univ _, by simpa using hidxMin_notMem⟩
          have hnd : keep.Nodup := (List.nodup_finRange l.length).filter _
          have hcard := Finset.card_lt_card hsub
          rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard
        have hl₁_len : l₁.length ≤ k := by simp only [l₁, List.length_map]; omega
        have hl₁_prop : ∀ p ∈ l₁, 0 < p.1 ∧ p.2 ≠ 0 ∧ A.mulVec (fun j => (p.2 j : ℤ)) = 0 ∧
            ∀ j, p.2 j ≤ bound := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨idx, hidx, rfl⟩
          have hpos : 0 < (l.get idx).1 - t * c idx := by
            simp only [keep, List.mem_filter, decide_eq_true_eq] at hidx
            exact hidx.2
          obtain ⟨_, h2, h3, h4⟩ := hl _ (List.get_mem l idx)
          exact ⟨hpos, h2, h3, h4⟩
        have hl₁_sum : (l₁.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum =
            (l.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum := by
          have hsum_l : (l.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum =
              ∑ idx : Fin l.length, (l.get idx).1 • (fun j => ((l.get idx).2 j : ℚ)) := by
            rw [Fin.sum_univ_def]
            congr 1
            refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp
          have hsum_l₁ : (l₁.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum =
              ∑ idx : Fin l.length,
                ((l.get idx).1 - t * c idx) • (fun j => ((l.get idx).2 j : ℚ)) := by
            have hnd : keep.Nodup := (List.nodup_finRange l.length).filter _
            have h1 : (l₁.map (fun p => p.1 • (fun j => (p.2 j : ℚ)))).sum =
                ∑ idx ∈ keep.toFinset,
                  ((l.get idx).1 - t * c idx) • (fun j => ((l.get idx).2 j : ℚ)) := by
              simp only [l₁, List.map_map]
              exact (List.sum_toFinset _ hnd).symm
            rw [h1]
            refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => ?_
            have hle : (l.get idx).1 - t * c idx ≤ 0 := by
              by_contra hpos
              push Not at hpos
              apply hnot
              simp only [List.mem_toFinset, keep, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq]
              exact hpos
            have h0 : (l.get idx).1 - t * c idx = 0 := le_antisymm hle (hnew_nonneg idx)
            rw [h0, zero_smul]
          rw [hsum_l₁, hsum_l]
          have hdiff : ∑ idx : Fin l.length,
                ((l.get idx).1 - t * c idx) • (fun j => ((l.get idx).2 j : ℚ)) =
              (∑ idx : Fin l.length, (l.get idx).1 • (fun j => ((l.get idx).2 j : ℚ))) -
              t • (∑ idx : Fin l.length, c idx • (fun j => ((l.get idx).2 j : ℚ))) := by
            simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
          rw [hdiff, hcsum, smul_zero, sub_zero]
        obtain ⟨l', hl'p, hl'ind, hl'sum⟩ := ih l₁ hl₁_len hl₁_prop
        exact ⟨l', hl'p, hl'ind, hl'sum.trans hl₁_sum⟩
  intro w hw0 hAw
  obtain ⟨l, hl, hweq⟩ := hstep1 n w (by
    have := Finset.card_le_univ (Finset.univ.filter (fun j => w j ≠ 0))
    simpa using this) hw0 hAw
  obtain ⟨l', hl'p, hl'ind, hl'sum⟩ := hprune l.length l le_rfl hl
  exact ⟨l', hl'p, hl'ind, hweq.trans hl'sum.symm⟩

/-- Bound on every minimal nonzero nonnegative integer kernel vector of a homogenized system
`A = [M | -y]`. -/
theorem minimal_kernel_bound {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℤ) (y : Fin d → ℤ)
    {z : Fin (m + 1) → ℕ}
    (hz_ne : z ≠ 0)
    (hz_ker : (Matrix.of fun i (j : Fin (m + 1)) =>
        Fin.lastCases (-y i) (fun j' => M i j') j).mulVec (fun j => (z j : ℤ)) = 0)
    (hz_min : ∀ z' : Fin (m + 1) → ℕ, z' ≠ 0 →
      (Matrix.of fun i (j : Fin (m + 1)) =>
        Fin.lastCases (-y i) (fun j' => M i j') j).mulVec (fun j => (z' j : ℤ)) = 0 →
      z' ≤ z → z' = z) :
    infNormNat z ≤ (matrixL1InfNorm M + infNorm y + 2) ^ (d + m) := by
  let A : Matrix (Fin d) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => Fin.lastCases (-y i) (fun j' => M i j') j
  let M0 : ℕ := matrixL1InfNorm M
  let Y0 : ℕ := infNorm y
  let L : ℕ := M0 + Y0 + 2
  have hL2 : 2 ≤ L := by omega
  -- If `A = 0` (`d = 0`, `m = 0` with `y = 0`, or `M0 = Y0 = 0`), then every unit vector
  -- is in the kernel, so by minimality `z` is a unit vector with `infNormNat z = 1 ≤ L^(d + m)`
  by_cases hA0 : A = 0
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz_ne
    simp only [Pi.zero_apply] at hj₀
    let e₀ : Fin (m + 1) → ℕ := fun j => if j = j₀ then 1 else 0
    have he₀_ne : e₀ ≠ 0 := fun h => by simpa [e₀] using congrFun h j₀
    have he₀_ker : A.mulVec (fun j => (e₀ j : ℤ)) = 0 := by rw [hA0, Matrix.zero_mulVec]
    have he₀_le : e₀ ≤ z := fun j => by
      simp only [e₀]
      split_ifs with h
      · subst h; omega
      · exact Nat.zero_le _
    have hzeq : e₀ = z := hz_min e₀ he₀_ne he₀_ker he₀_le
    rw [← hzeq]
    have he₀_norm : infNormNat e₀ ≤ 1 := infNormNat_le fun j => by
      simp only [e₀]; split_ifs <;> omega
    exact he₀_norm.trans (Nat.one_le_pow _ _ (by omega))
  · -- `A ≠ 0` implies `d ≥ 1` and `M0 + Y0 ≥ 1` (hence `L ≥ 3`)
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd : d = 0 := by omega
      subst hd
      apply hA0; ext i; exact i.elim0
    have hL3 : 3 ≤ L := by
      by_contra hlt
      have hM0 : M0 = 0 := by omega
      have hY0 : Y0 = 0 := by omega
      apply hA0
      ext i j
      simp only [A, Matrix.of_apply, Matrix.zero_apply]
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.lastCases_last, neg_eq_zero]
        have := le_infNorm y i
        have : (y i).natAbs = 0 := by omega
        exact Int.natAbs_eq_zero.mp this
      · intro j'
        simp only [Fin.lastCases_castSucc]
        have h1 : (M i j').natAbs ≤ l1Norm (fun a => M a j') :=
          Finset.single_le_sum (f := fun a => (M a j').natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 := l1Norm_le_matrixL1InfNorm M j'
        have : (M i j').natAbs = 0 := by omega
        exact Int.natAbs_eq_zero.mp this
    -- If `m = 0`, then `z : Fin 1 → ℕ` has `A * z = 0` with `A ≠ 0` and `z ≠ 0`, impossible!
    by_cases hm0 : m = 0
    · subst hm0
      exfalso
      apply hA0
      ext i j
      fin_cases j
      have hi := congrFun hz_ker i
      have hz0 : z 0 ≠ 0 := fun h => hz_ne (funext fun a => by fin_cases a; exact h)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single (0 : Fin 1) (fun b _ hb => absurd (Fin.eq_zero b) hb)
        (by simp)] at hi
      rw [mul_eq_zero] at hi
      have hcast : (z 0 : ℤ) ≠ 0 := by exact_mod_cast hz0
      simpa [A] using hi.resolve_right hcast
    · have hm_pos : 1 ≤ m := by omega
      have hM_col : ∀ j : Fin (m + 1), (j : ℕ) + 1 < m + 1 → l1Norm (fun i => A i j) ≤ M0 := by
        intro j hj
        have hj' : j = Fin.castSucc ⟨j.1, by omega⟩ := by ext; simp
        rw [hj']
        have hcol : (fun i => A i (Fin.castSucc ⟨j.1, by omega⟩)) =
            (fun i => M i ⟨j.1, by omega⟩) := by
          funext i; simp only [A, Matrix.of_apply, Fin.lastCases_castSucc]
        rw [hcol]
        exact l1Norm_le_matrixL1InfNorm M ⟨j.1, by omega⟩
      have hY_col : ∀ (i : Fin d) (j : Fin (m + 1)), (j : ℕ) + 1 = m + 1 →
          (A i j).natAbs ≤ Y0 := by
        intro i j hj
        have hj' : j = Fin.last m := by ext; simp; omega
        rw [hj']
        simpa [A, Int.natAbs_neg] using le_infNorm y i
      have hAw : (A.map (Int.cast : ℤ → ℚ)).mulVec (fun j => (z j : ℚ)) = 0 := by
        funext i
        have hi := congrFun hz_ker i
        have : ((A.mulVec (fun j => (z j : ℤ)) i : ℤ) : ℚ) = 0 := by rw [hi]; simp
        simpa [Matrix.mulVec, dotProduct] using this
      obtain ⟨l, hl_prop, hl_ind, hl_eq⟩ :=
        exists_caratheodory_decomp A M0 Y0 hM_col hY_col (fun j => (z j : ℚ))
          (fun j => Nat.cast_nonneg _) hAw
      -- Bound `l.length ≤ m` since `l` is linearly independent inside proper subspace `ker A_Q`
      have hker_lt : Module.finrank ℚ (LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin) ≤ m := by
        have hnot_top : LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin ≠ ⊤ := by
          intro htop
          apply hA0
          ext i j
          have hmem : Pi.single j (1 : ℚ) ∈
              LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin := by
            rw [htop]; trivial
          have hi := congrFun (LinearMap.mem_ker.mp hmem) i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Matrix.map_apply, Pi.zero_apply, Int.cast_eq_zero] at hi
          simpa using hi
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnot_top)
        rw [finrank_top, Module.finrank_fin_fun] at hlt
        omega
      have hl_len : l.length ≤ m := by
        let Ksub := LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin
        let fK : Fin l.length → Ksub := fun idx =>
          ⟨fun j => ((l.get idx).2 j : ℚ), by
            rw [LinearMap.mem_ker]
            funext i
            have hi := congrFun (hl_prop _ (List.get_mem l idx)).2.2.1 i
            have : ((A.mulVec (fun j => ((l.get idx).2 j : ℤ)) i : ℤ) : ℚ) = 0 := by
              rw [hi]; simp
            simpa [Matrix.mulVec, dotProduct] using this⟩
        have hfK_ind : LinearIndependent ℚ fK := by
          rw [Fintype.linearIndependent_iff] at hl_ind ⊢
          intro g hg
          apply hl_ind g
          funext j
          have := congrArg (fun x : Ksub => (x.1 j)) hg
          simpa [fK] using this
        have hcard := hfK_ind.fintype_card_le_finrank
        rw [Fintype.card_fin] at hcard
        exact hcard.trans hker_lt
      -- Bound `z j`: if some `p ∈ l` has `p.1 ≥ 1`, then `p.2 ≤ z`, so `z = p.2` by minimality;
      -- otherwise all `p.1 < 1`, so `z j ≤ l.length * bound`!
      set bound : ℕ := min d m * L ^ min d m with hbound_def
      have hl_bound : ∀ p ∈ l, ∀ j, p.2 j ≤ bound := by
        intro p hp j
        have h := (hl_prop p hp).2.2.2 j
        have hd0 : ¬ d = 0 := by omega
        have hm1 : ¬ m + 1 ≤ 1 := by omega
        simpa [hd0, hm1, bound, L, M0, Y0] using h
      have hfinal_arith : m * bound ≤ L ^ (d + m) := by
        set a := min d m
        set b := max d m
        have hab : a + b = d + m := min_add_max d m
        have hmb : m ≤ b := le_max_right d m
        have hab' : a ≤ b := min_le_max
        calc m * bound = m * a * L ^ a := by simp only [bound, a]; ring
          _ ≤ b * b * L ^ a := Nat.mul_le_mul_right _ (Nat.mul_le_mul hmb hab')
          _ = b ^ 2 * L ^ a := by ring
          _ ≤ 3 ^ b * L ^ a := Nat.mul_le_mul_right _ (sq_le_three_pow b)
          _ ≤ L ^ b * L ^ a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL3 b)
          _ = L ^ (a + b) := by rw [← pow_add, add_comm]
          _ = L ^ (d + m) := by rw [hab]
      refine infNormNat_le fun j => ?_
      by_cases hge : ∃ p ∈ l, 1 ≤ p.1
      · obtain ⟨p, hp_mem, hp1⟩ := hge
        have hp_le_z : p.2 ≤ z := by
          intro t
          have hzt : (z t : ℚ) = (l.map (fun q => q.1 * (q.2 t : ℚ))).sum := by
            have := congrFun hl_eq t
            have hsum_eval : ∀ m' : List (ℚ × (Fin (m + 1) → ℕ)),
                (m'.map (fun q => q.1 • (fun s => (q.2 s : ℚ)))).sum t =
                (m'.map (fun q => q.1 * (q.2 t : ℚ))).sum := by
              intro m'; induction m' with
              | nil => simp
              | cons x xs ih => simp [ih]
            rwa [hsum_eval] at this
          have hmem_term : p.1 * (p.2 t : ℚ) ≤ (l.map (fun q => q.1 * (q.2 t : ℚ))).sum := by
            have hnonneg : ∀ q ∈ l, (0 : ℚ) ≤ q.1 * (q.2 t : ℚ) := fun q hq =>
              mul_nonneg (hl_prop q hq).1.le (Nat.cast_nonneg _)
            clear hl_eq hl_ind hl_len hl_bound hl_prop hzt
            induction l with
            | nil => simp at hp_mem
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              have hxs_nn : 0 ≤ (xs.map (fun q => q.1 * (q.2 t : ℚ))).sum :=
                List.sum_nonneg fun r hr => by
                  rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
                  exact hnonneg q (List.mem_cons_of_mem _ hq)
              rcases List.mem_cons.mp hp_mem with rfl | hmem'
              · linarith
              · have h1 := ih hmem' (fun q hq => hnonneg q (List.mem_cons_of_mem _ hq))
                have hx_nn := hnonneg x List.mem_cons_self
                linarith
          have h1 : (p.2 t : ℚ) ≤ p.1 * (p.2 t : ℚ) := by
            have : (0 : ℚ) ≤ (p.2 t : ℚ) := Nat.cast_nonneg _
            nlinarith
          have h2 : (p.2 t : ℚ) ≤ (z t : ℚ) := by linarith
          exact_mod_cast h2
        have hpeq : p.2 = z :=
          hz_min p.2 (hl_prop p hp_mem).2.1 (hl_prop p hp_mem).2.2.1 hp_le_z
        rw [← hpeq]
        calc p.2 j ≤ bound := hl_bound p hp_mem j
          _ ≤ m * bound := Nat.le_mul_of_pos_left _ hm_pos
          _ ≤ L ^ (d + m) := hfinal_arith
      · push Not at hge
        have hzj : (z j : ℚ) ≤ ((l.length * bound : ℕ) : ℚ) := by
          have h1 : (z j : ℚ) = (l.map (fun q => q.1 * (q.2 j : ℚ))).sum := by
            have := congrFun hl_eq j
            have hsum_eval : ∀ m' : List (ℚ × (Fin (m + 1) → ℕ)),
                (m'.map (fun q => q.1 • (fun s => (q.2 s : ℚ)))).sum j =
                (m'.map (fun q => q.1 * (q.2 j : ℚ))).sum := by
              intro m'; induction m' with
              | nil => simp
              | cons x xs ih => simp [ih]
            rwa [hsum_eval] at this
          rw [h1]
          have hlist_le : ∀ m' : List (ℚ × (Fin (m + 1) → ℕ)),
              (∀ q ∈ m', q.1 < 1 ∧ q.2 j ≤ bound) →
              (m'.map (fun q => q.1 * (q.2 j : ℚ))).sum ≤ (m'.length : ℚ) * (bound : ℚ) := by
            intro m' hm'
            induction m' with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              have hx := hm' x List.mem_cons_self
              have hxs := ih fun q hq => hm' q (List.mem_cons_of_mem _ hq)
              have hxb : (x.2 j : ℚ) ≤ (bound : ℚ) := by exact_mod_cast hx.2
              have hx0 : (0 : ℚ) ≤ (x.2 j : ℚ) := Nat.cast_nonneg _
              nlinarith
          have h2 := hlist_le l fun q hq => ⟨hge q hq, hl_bound q hq j⟩
          simpa [Nat.cast_mul] using h2
        have hzj_nat : z j ≤ l.length * bound := by exact_mod_cast hzj
        calc z j ≤ l.length * bound := hzj_nat
          _ ≤ m * bound := Nat.mul_le_mul_right bound hl_len
          _ ≤ L ^ (d + m) := hfinal_arith

end Papers.arxiv_2109_03025

end
