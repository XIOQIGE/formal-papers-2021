module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLSuccessiveMinima
public import Papers.arxiv_2111_05436.CongruenceDuality

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Orthogonal-Completion Involution, Hadamard–AM–GM Bounds, and General-Rank LLL Reduction

This module proves the structural involution, Hadamard–AM–GM volume inequalities, orthogonal
determinant-volume identity, and general-rank LLL successive-minima bounds for integer sublattices
`Λ ≤ ℤ^m`:

* **Orthogonal-completion involution and same-rank recovery**: unimodular direct-summand basis
  extension for `completion Λ` and `orthoLattice Λ`, rank formula
  `finrank ℤ (orthoLattice Λ) = m - finrank ℤ Λ`, double orthogonality `(Λ^⊥)^⊥ = \overline{Λ}`,
  and same-rank recovery `Λ'^⊥ = \overline{Λ}` for `Λ' ≤ Λ^⊥` of equal rank.
* **Hadamard–AM–GM and orthogonal volume equality**: `∏ i, ‖v i‖ ≤ σ(v)^n`,
  `vol(Λ) ≤ ∏ i, ‖B i‖ ≤ σ(B)^n`, `vol(Λ^⊥) = vol(\overline{Λ})`, and
  `vol(Λ^⊥) = vol(\overline{Λ}) ≤ vol(Λ)`.
* **General-rank LLL reduction against Euclidean successive minima**: all-minima bound
  `‖b_j‖ ≤ (δ - 1/4)^{-(n-1)/2} λ_i(Λ)` for `j ≤ i` on any `δ`-Lovász-reduced basis of `Λ`,
  unconditional existence of a `δ`-Lovász-reduced basis, and existence of a norm-sorted basis
  preserving all successive-minima bounds.

## Main declarations

* `Papers.arxiv_2111_05436.finrank_orthoLattice`,
  `Papers.arxiv_2111_05436.orthoLattice_orthoLattice`,
  `Papers.arxiv_2111_05436.orthoLattice_eq_completion_of_le`.
* `Papers.arxiv_2111_05436.prod_norm_le_basisSize_pow`,
  `Papers.arxiv_2111_05436.sublatticeVolume_le_basisSize_pow`,
  `Papers.arxiv_2111_05436.sublatticeVolume_orthoLattice_eq_completion`,
  `Papers.arxiv_2111_05436.sublatticeVolume_completion_le`,
  `Papers.arxiv_2111_05436.sublatticeVolume_orthoLattice_le`.
* `Papers.arxiv_2111_05436.norm_le_rpow_mul_sublatticeSuccessiveMin_of_isLovaszReduced`,
  `Papers.arxiv_2111_05436.exists_basis_isLovaszReduced_sublatticeSuccessiveMin`,
  `Papers.arxiv_2111_05436.exists_monotone_basis_sublatticeSuccessiveMin`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):

* Section 2, Lemma 4: `Papers.arxiv_2111_05436.orthoLattice_orthoLattice`,
  `Papers.arxiv_2111_05436.orthoLattice_eq_completion_of_le`,
  `Papers.arxiv_2111_05436.prod_norm_le_basisSize_pow`,
  `Papers.arxiv_2111_05436.sublatticeVolume_le_basisSize_pow`,
  `Papers.arxiv_2111_05436.sublatticeVolume_orthoLattice_eq_completion`,
  `Papers.arxiv_2111_05436.sublatticeVolume_completion_le`,
  `Papers.arxiv_2111_05436.sublatticeVolume_orthoLattice_le`.
* Section 2, Theorem 5:
  `Papers.arxiv_2111_05436.norm_le_rpow_mul_sublatticeSuccessiveMin_of_isLovaszReduced`,
  `Papers.arxiv_2111_05436.exists_basis_isLovaszReduced_sublatticeSuccessiveMin`,
  `Papers.arxiv_2111_05436.exists_monotone_basis_sublatticeSuccessiveMin`.

## Formalization notes

None.
-/

public section

open Finset Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2111_05436

/-! ### Orthogonal-completion involution, Hadamard–AM–GM bounds, and volume equality -/

private lemma dual_matrices_of_basis {m n : ℕ}
    (bZ : Module.Basis (Fin n ⊕ Fin (m - n)) ℤ (Fin m → ℤ)) :
    let B : Matrix (Fin m) (Fin n ⊕ Fin (m - n)) ℤ := Matrix.of fun r k ↦ bZ k r
    let C : Matrix (Fin m) (Fin n ⊕ Fin (m - n)) ℤ :=
      (Matrix.of fun k r ↦ bZ.equivFun (Pi.single r 1) k)ᵀ
    Bᵀ * C = 1 ∧ C * Bᵀ = 1 ∧
      ∀ v : Fin n ⊕ Fin (m - n) → ℤ, B.mulVec v = ∑ k, v k • bZ k := by
  intro B C
  let Cinv : Matrix (Fin n ⊕ Fin (m - n)) (Fin m) ℤ :=
    Matrix.of fun k r ↦ bZ.equivFun (Pi.single r 1) k
  have hB_mulVec (v : Fin n ⊕ Fin (m - n) → ℤ) :
      B.mulVec v = ∑ k : Fin n ⊕ Fin (m - n), v k • bZ k := by
    ext r
    simp [Matrix.mulVec, dotProduct, B, mul_comm, Finset.sum_apply]
  have hCinv_mulVec (z : Fin m → ℤ) : Cinv.mulVec z = bZ.equivFun z := by
    have hz : z = ∑ r : Fin m, z r • Pi.single r (1 : ℤ) := by
      ext r; simp [Pi.single_apply]
    ext k
    calc Cinv.mulVec z k
        = ∑ r : Fin m, bZ.equivFun (Pi.single r 1) k * z r := by
            simp [Matrix.mulVec, dotProduct, Cinv]
      _ = ∑ r : Fin m, (z r • bZ.equivFun (Pi.single r 1)) k := by
            refine Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
      _ = (bZ.equivFun (∑ r : Fin m, z r • Pi.single r 1)) k := by
            rw [map_sum]
            simp only [LinearEquiv.map_smul, Finset.sum_apply]
      _ = bZ.equivFun z k := by rw [← hz]
  have hCB_inv : Cinv * B = 1 := by
    ext k l
    have hcol : (Cinv * B).mulVec (Pi.single l 1) k =
        (1 : Matrix _ _ ℤ).mulVec (Pi.single l 1) k := by
      rw [← Matrix.mulVec_mulVec, hB_mulVec, Matrix.one_mulVec]
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hCinv_mulVec, Basis.equivFun_self]
      split_ifs <;> simp_all
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
  have hBC_inv : B * Cinv = 1 := by
    ext r s
    have hcol : (B * Cinv).mulVec (Pi.single s 1) r =
        (1 : Matrix _ _ ℤ).mulVec (Pi.single s 1) r := by
      rw [← Matrix.mulVec_mulVec, hCinv_mulVec, hB_mulVec, Matrix.one_mulVec]
      have hsum := bZ.sum_equivFun (Pi.single s (1 : ℤ))
      exact congrFun hsum r
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
  have hBtC : Bᵀ * C = 1 := by
    simpa [C, Cinv, Matrix.transpose_mul] using congrArg Matrix.transpose hCB_inv
  have hCBt : C * Bᵀ = 1 := by
    simpa [C, Cinv, Matrix.transpose_mul] using congrArg Matrix.transpose hBC_inv
  exact ⟨hBtC, hCBt, hB_mulVec⟩

/-- Auxiliary direct-summand basis extension for `completion Λ`: produces mutually inverse
integer matrices `B, C` (`Bᵀ * C = 1`, `C * Bᵀ = 1`) whose left `n` columns of `B` form a
`ℤ`-basis of `completion Λ` and whose right `m - n` columns of `C` form a `ℤ`-basis of
`orthoLattice Λ`. -/
private theorem exists_unimodular_completion_ortho_matrices {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    let n := Module.finrank ℤ Λ
    ∃ (B C : Matrix (Fin m) (Fin n ⊕ Fin (m - n)) ℤ),
      Bᵀ * C = 1 ∧ C * Bᵀ = 1 ∧
      (∀ z : Fin m → ℤ, intToEuclid z ∈ completion Λ ↔
        ∃ u : Fin n → ℤ, z = B.mulVec (Sum.elim u 0)) ∧
      (∀ z : Fin m → ℤ, intToEuclid z ∈ orthoLattice Λ ↔
        ∃ w : Fin (m - n) → ℤ, z = C.mulVec (Sum.elim 0 w)) ∧
      (∃ b₁ : Module.Basis (Fin n) ℤ (completion Λ),
        ∀ i : Fin n, (b₁ i : EuclideanSpace ℝ (Fin m)) =
          intToEuclid (fun r ↦ B r (Sum.inl i))) ∧
      (∃ c₂ : Module.Basis (Fin (m - n)) ℤ (orthoLattice Λ),
        ∀ j : Fin (m - n), (c₂ j : EuclideanSpace ℝ (Fin m)) =
          intToEuclid (fun r ↦ C r (Sum.inr j))) := by
  classical
  set n := Module.finrank ℤ Λ
  have hnm : n ≤ m := finrank_le_of_le_stdEuclideanLattice hΛ
  set Lbar := completion Λ
  have hrank_Lbar : Module.finrank ℤ Lbar = n := finrank_completion hΛ
  let ι : (Fin m → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin m) :=
    { toFun := intToEuclid
      map_add' := intToEuclid_add
      map_smul' := fun c z ↦ intToEuclid_zsmul c z }
  let S : Submodule ℤ (Fin m → ℤ) := Lbar.comap ι
  have hmemS (z : Fin m → ℤ) : z ∈ S ↔ intToEuclid z ∈ Lbar := Iff.rfl
  let eS : S ≃ₗ[ℤ] Lbar :=
    { toFun := fun z ↦ ⟨intToEuclid z.1, z.2⟩
      map_add' := fun x y ↦ Subtype.ext (intToEuclid_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (intToEuclid_zsmul c x.1)
      invFun := fun x ↦
        ⟨(intToEuclidLinearEquiv m).symm ⟨x.1, completion_le_stdEuclideanLattice Λ x.2⟩,
          by rw [hmemS, intToEuclid_intToEuclidLinearEquiv_symm]; exact x.2⟩
      left_inv := fun z ↦ Subtype.ext (intToEuclidLinearEquiv_symm_intToEuclid z.1)
      right_inv := fun x ↦ Subtype.ext (intToEuclid_intToEuclidLinearEquiv_symm
        ⟨x.1, completion_le_stdEuclideanLattice Λ x.2⟩) }
  have : Module.Free ℤ S := Module.Free.of_equiv eS.symm
  have : Module.Finite ℤ S := Module.Finite.equiv eS.symm
  have hrankS : Module.finrank ℤ S = n := by rw [eS.finrank_eq, hrank_Lbar]
  set Q := (Fin m → ℤ) ⧸ S
  have : Module.IsTorsionFree ℤ Q := Module.IsTorsionFree.of_smul_eq_zero fun r q hrq ↦ by
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective S q
      have hrz : r • z ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero]
        exact hrq
      rw [Submodule.Quotient.mk_eq_zero, hmemS]
      have hz_comp : intToEuclid z ∈ completion Lbar :=
        (mem_completion_iff_exists_zsmul (completion_le_stdEuclideanLattice Λ)).mpr
          ⟨intToEuclid_mem_stdEuclideanLattice z, r, hr, by
            rw [← intToEuclid_zsmul]; exact (hmemS (r • z)).mp hrz⟩
      simpa [Lbar] using hz_comp
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  obtain ⟨g, hg⟩ := S.mkQ.exists_rightInverse_of_surjective S.range_mkQ
  have hg_apply (q : Q) : S.mkQ (g q) = q := DFunLike.congr_fun hg q
  let eSplit : (S × Q) ≃ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun p ↦ p.1.1 + g p.2
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun c p ↦ by simp [smul_add]
      invFun := fun z ↦ (⟨z - g (S.mkQ z), by
        rw [← Submodule.Quotient.mk_eq_zero]
        change S.mkQ (z - g (S.mkQ z)) = 0
        rw [map_sub, hg_apply, sub_self]⟩, S.mkQ z)
      left_inv := fun ⟨s, q⟩ ↦ by
        have hq : S.mkQ (s.1 + g q) = q := by
          rw [map_add, hg_apply]
          have hs0 : S.mkQ s.1 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr s.2
          rw [hs0, zero_add]
        ext1
        · exact Subtype.ext (by simp [hq])
        · exact hq
      right_inv := fun z ↦ by simp }
  have hrankQ : Module.finrank ℤ Q = m - n := by
    have hsum : Module.finrank ℤ S + Module.finrank ℤ Q = m := by
      rw [← Module.finrank_prod, eSplit.finrank_eq, Module.finrank_fin_fun]
    omega
  let bS : Module.Basis (Fin n) ℤ S :=
    (Module.Free.chooseBasis ℤ S).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrankS, Fintype.card_fin]))
  let bQ : Module.Basis (Fin (m - n)) ℤ Q :=
    (Module.Free.chooseBasis ℤ Q).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrankQ, Fintype.card_fin]))
  let bZ : Module.Basis (Fin n ⊕ Fin (m - n)) ℤ (Fin m → ℤ) := (bS.prod bQ).map eSplit
  let B : Matrix (Fin m) (Fin n ⊕ Fin (m - n)) ℤ := Matrix.of fun r k ↦ bZ k r
  let C : Matrix (Fin m) (Fin n ⊕ Fin (m - n)) ℤ :=
    (Matrix.of fun k r ↦ bZ.equivFun (Pi.single r 1) k)ᵀ
  obtain ⟨hBtC, hCBt, hB_mulVec⟩ := dual_matrices_of_basis bZ
  have hbZ_inl (i : Fin n) : bZ (Sum.inl i) = (bS i).1 := by
    change eSplit ((bS.prod bQ) (Sum.inl i)) = (bS i).1
    simp [eSplit]
  have hmemLbar (z : Fin m → ℤ) :
      intToEuclid z ∈ Lbar ↔ ∃ u : Fin n → ℤ, z = B.mulVec (Sum.elim u 0) := by
    rw [← hmemS]
    constructor
    · intro hzS
      let u : Fin n → ℤ := fun i ↦ bS.repr ⟨z, hzS⟩ i
      refine ⟨u, ?_⟩
      rw [hB_mulVec, Fintype.sum_sum_type]
      have hzero : (∑ x : Fin (m - n), (0 : Fin (m - n) → ℤ) x • bZ (Sum.inr x)) = 0 := by
        simp
      simp only [Sum.elim_inl, Sum.elim_inr, hbZ_inl]
      rw [hzero, add_zero]
      have hrepr := congrArg Subtype.val (bS.sum_repr ⟨z, hzS⟩)
      simpa only [Submodule.coe_sum, SetLike.val_smul, u] using hrepr.symm
    · rintro ⟨u, rfl⟩
      rw [hB_mulVec, Fintype.sum_sum_type]
      have hzero : (∑ x : Fin (m - n), (0 : Fin (m - n) → ℤ) x • bZ (Sum.inr x)) = 0 := by
        simp
      simp only [Sum.elim_inl, Sum.elim_inr, hbZ_inl]
      rw [hzero, add_zero]
      exact Submodule.sum_mem S fun i _ ↦ S.smul_mem (u i) (bS i).2
  have hmemOrtho (z : Fin m → ℤ) :
      intToEuclid z ∈ orthoLattice Λ ↔ ∃ w : Fin (m - n) → ℤ, z = C.mulVec (Sum.elim 0 w) := by
    rw [← orthoLattice_completion hΛ, mem_orthoLattice_iff_inner_eq_zero]
    constructor
    · rintro ⟨-, hz_orth⟩
      let v : Fin n ⊕ Fin (m - n) → ℤ := Bᵀ.mulVec z
      have hv_inl : ∀ i : Fin n, v (Sum.inl i) = 0 := fun i ↦ by
        have h0 := hz_orth (intToEuclid (bS i).1) (bS i).2
        rw [inner_intToEuclid] at h0
        have hdot0 : z ⬝ᵥ (bS i).1 = 0 := Int.cast_injective (α := ℝ) (by simpa using h0)
        have hv_eq : v (Sum.inl i) = z ⬝ᵥ (bS i).1 := by
          change ∑ r : Fin m, B r (Sum.inl i) * z r = ∑ r : Fin m, z r * (bS i).1 r
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          change bZ (Sum.inl i) r * z r = z r * (bS i).1 r
          rw [hbZ_inl, mul_comm]
        rw [hv_eq, hdot0]
      refine ⟨fun j ↦ v (Sum.inr j), ?_⟩
      have hv_elim : Sum.elim (0 : Fin n → ℤ) (fun j ↦ v (Sum.inr j)) = v := by
        ext (i | j)
        · simp [hv_inl i]
        · simp
      rw [hv_elim]
      change z = C.mulVec (Bᵀ.mulVec z)
      rw [Matrix.mulVec_mulVec, hCBt, Matrix.one_mulVec]
    · rintro ⟨w, rfl⟩
      refine ⟨intToEuclid_mem_stdEuclideanLattice _, fun y hy ↦ ?_⟩
      obtain ⟨zy, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp
        (completion_le_stdEuclideanLattice Λ hy)
      obtain ⟨u, rfl⟩ := (hmemLbar zy).mp hy
      rw [inner_intToEuclid]
      have hdot0 : C.mulVec (Sum.elim 0 w) ⬝ᵥ B.mulVec (Sum.elim u 0) = 0 := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
        have hCtB : Cᵀ * B = 1 := by
          have h := congrArg Matrix.transpose hBtC
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
          exact h
        rw [hCtB, Matrix.vecMul_one]
        simp [dotProduct]
      rw [hdot0, Int.cast_zero]
  let b₁ : Module.Basis (Fin n) ℤ Lbar := bS.map eS
  have hb₁ : ∀ i : Fin n, (b₁ i : EuclideanSpace ℝ (Fin m)) =
      intToEuclid (fun r ↦ B r (Sum.inl i)) := fun i ↦ by
    change intToEuclid (bS i).1 = intToEuclid (fun r ↦ bZ (Sum.inl i) r)
    rw [hbZ_inl]
  let eC₂ : (Fin (m - n) → ℤ) ≃ₗ[ℤ] orthoLattice Λ :=
    { toFun := fun w ↦ ⟨intToEuclid (C.mulVec (Sum.elim 0 w)),
        (hmemOrtho _).mpr ⟨w, rfl⟩⟩
      map_add' := fun w₁ w₂ ↦ by
        apply Subtype.ext
        dsimp only [Submodule.coe_add]
        have hsum : Sum.elim (0 : Fin n → ℤ) (w₁ + w₂) =
            Sum.elim (0 : Fin n → ℤ) w₁ + Sum.elim (0 : Fin n → ℤ) w₂ := by
          ext (i | j) <;> simp
        rw [hsum, Matrix.mulVec_add, intToEuclid_add]
      map_smul' := fun c w ↦ by
        apply Subtype.ext
        dsimp only [RingHom.id_apply, SetLike.val_smul]
        have hsm : Sum.elim (0 : Fin n → ℤ) (c • w) =
            c • Sum.elim (0 : Fin n → ℤ) w := by
          ext (i | j) <;> simp
        rw [hsm, Matrix.mulVec_smul, intToEuclid_zsmul]
      invFun := fun x j ↦ (Bᵀ.mulVec ((intToEuclidLinearEquiv m).symm
        ⟨x.1, orthoLattice_le_stdEuclideanLattice Λ x.2⟩)) (Sum.inr j)
      left_inv := fun w ↦ by
        ext j
        have hsymm : (intToEuclidLinearEquiv m).symm
            ⟨intToEuclid (C.mulVec (Sum.elim 0 w)),
              intToEuclid_mem_stdEuclideanLattice _⟩ = C.mulVec (Sum.elim 0 w) :=
          intToEuclidLinearEquiv_symm_intToEuclid _
        change (Bᵀ.mulVec ((intToEuclidLinearEquiv m).symm
          ⟨intToEuclid (C.mulVec (Sum.elim 0 w)), _⟩)) (Sum.inr j) = w j
        rw [hsymm, Matrix.mulVec_mulVec, hBtC, Matrix.one_mulVec, Sum.elim_inr]
      right_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        set zx := (intToEuclidLinearEquiv m).symm
          ⟨x.1, orthoLattice_le_stdEuclideanLattice Λ x.2⟩
        have hzx : intToEuclid zx = x.1 :=
          intToEuclid_intToEuclidLinearEquiv_symm ⟨x.1, orthoLattice_le_stdEuclideanLattice Λ x.2⟩
        obtain ⟨w, hw⟩ := (hmemOrtho zx).mp (hzx.symm ▸ x.2)
        have hw_eq : (fun j ↦ (Bᵀ.mulVec zx) (Sum.inr j)) = w := by
          ext j
          rw [hw, Matrix.mulVec_mulVec, hBtC, Matrix.one_mulVec, Sum.elim_inr]
        change intToEuclid (C.mulVec (Sum.elim 0 (fun j ↦ (Bᵀ.mulVec zx) (Sum.inr j)))) = x.1
        rw [hw_eq, ← hw, hzx] }
  let c₂ : Module.Basis (Fin (m - n)) ℤ (orthoLattice Λ) :=
    (Pi.basisFun ℤ (Fin (m - n))).map eC₂
  have hc₂ : ∀ j : Fin (m - n), (c₂ j : EuclideanSpace ℝ (Fin m)) =
      intToEuclid (fun r ↦ C r (Sum.inr j)) := fun j ↦ by
    have hmap : c₂ j = eC₂ (Pi.single j 1) := by simp [c₂]
    rw [hmap]
    change intToEuclid (C.mulVec (Sum.elim 0 (Pi.single j 1))) = _
    congr 1
    ext r
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  exact ⟨B, C, hBtC, hCBt, hmemLbar, hmemOrtho, ⟨b₁, hb₁⟩, ⟨c₂, hc₂⟩⟩

/-- For any integer sublattice `Λ ≤ ℤ^m`, `finrank ℤ (orthoLattice Λ) = m - finrank ℤ Λ`. -/
@[simp]
theorem finrank_orthoLattice {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Module.finrank ℤ (orthoLattice Λ) = m - Module.finrank ℤ Λ := by
  obtain ⟨-, -, -, -, -, -, -, c₂, -⟩ := exists_unimodular_completion_ortho_matrices hΛ
  rw [Module.finrank_eq_card_basis c₂, Fintype.card_fin]

/-- **Double orthogonality equals completion**: for every integer sublattice `Λ ≤ ℤ^m`,
`(Λ^⊥)^⊥ = \overline{Λ}`. -/
theorem orthoLattice_orthoLattice {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    orthoLattice (orthoLattice Λ) = completion Λ := by
  set n := Module.finrank ℤ Λ
  obtain ⟨B, C, hBtC, hCBt, hmemLbar, hmemOrtho, -, -⟩ :=
    exists_unimodular_completion_ortho_matrices hΛ
  ext x
  constructor
  · intro hx
    obtain ⟨hxZ, hx_orth⟩ := mem_orthoLattice_iff_inner_eq_zero.mp hx
    obtain ⟨zx, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp hxZ
    rw [hmemLbar]
    let v := Cᵀ.mulVec zx
    have hv_inr : ∀ j : Fin (m - n), v (Sum.inr j) = 0 := fun j ↦ by
      have hw : intToEuclid (C.mulVec (Sum.elim 0 (Pi.single j 1))) ∈ orthoLattice Λ :=
        (hmemOrtho _).mpr ⟨Pi.single j 1, rfl⟩
      have h0 := hx_orth _ hw
      rw [inner_intToEuclid] at h0
      have hdot0 : zx ⬝ᵥ C.mulVec (Sum.elim 0 (Pi.single j 1)) = 0 :=
        Int.cast_injective (α := ℝ) (by simpa using h0)
      have hv_eq : v (Sum.inr j) = zx ⬝ᵥ C.mulVec (Sum.elim 0 (Pi.single j 1)) := by
        rw [Matrix.dotProduct_mulVec]
        simp [v, Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.single_apply, mul_comm]
      rw [hv_eq, hdot0]
    refine ⟨fun i ↦ v (Sum.inl i), ?_⟩
    have hv_elim : Sum.elim (fun i ↦ v (Sum.inl i)) (0 : Fin (m - n) → ℤ) = v := by
      ext (i | j)
      · simp
      · simp only [Sum.elim_inr, Pi.zero_apply]
        exact (hv_inr j).symm
    rw [hv_elim]
    have hBCt : B * Cᵀ = 1 := by
      have h := congrArg Matrix.transpose hCBt
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
      exact h
    change zx = B.mulVec (Cᵀ.mulVec zx)
    rw [Matrix.mulVec_mulVec, hBCt, Matrix.one_mulVec]
  · intro hx
    refine mem_orthoLattice_iff_inner_eq_zero.mpr
      ⟨completion_le_stdEuclideanLattice Λ hx, fun w hw ↦ ?_⟩
    rw [← orthoLattice_completion hΛ] at hw
    rw [real_inner_comm]
    exact (mem_orthoLattice_iff_inner_eq_zero.mp hw).2 x hx

/-- **Same-rank orthogonal recovery**: if `Λ' ≤ Λ^⊥` (`Λ ≤ ℤ^m`) has the same `ℤ`-rank as `Λ^⊥`,
then `Λ'^⊥ = \overline{Λ}`. -/
theorem orthoLattice_eq_completion_of_le {m : ℕ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (hle : Λ' ≤ orthoLattice Λ)
    (hrank : Module.finrank ℤ Λ' = Module.finrank ℤ (orthoLattice Λ)) :
    orthoLattice Λ' = completion Λ := by
  have hΛ' : Λ' ≤ ZLattice.stdEuclideanLattice m :=
    hle.trans (orthoLattice_le_stdEuclideanLattice Λ)
  have hcomp : completion Λ' = orthoLattice Λ := by
    have h1 := completion_eq_of_le_completion_of_finrank_eq
      (orthoLattice_le_stdEuclideanLattice Λ)
      (hle.trans_eq (isCompleteIntLattice_iff.mp (isCompleteIntLattice_orthoLattice Λ)).symm) hrank
    rwa [isCompleteIntLattice_iff.mp (isCompleteIntLattice_orthoLattice Λ)] at h1
  rw [← orthoLattice_completion hΛ', hcomp, orthoLattice_orthoLattice hΛ]

/-- **AM–GM bound relating product of norms to basis size**: for any `n`-tuple `v` of vectors in
`EuclideanSpace ℝ (Fin m)`, `∏ i, ‖v i‖ ≤ basisSize v ^ n`. -/
theorem prod_norm_le_basisSize_pow {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∏ i : Fin n, ‖v i‖ ≤ basisSize v ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hprod_nn : 0 ≤ ∏ i : Fin n, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hrhs_nn : 0 ≤ basisSize v ^ n := pow_nonneg (basisSize_nonneg v) n
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hw_sum : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
      simp [hnR]
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n ↦ (1 / (n : ℝ))) (fun i : Fin n ↦ ‖v i‖ ^ 2)
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ sq_nonneg _)
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sq_nonneg ‖v i‖) _) hamgm n
    have hlhs_eq : (∏ i : Fin n, (‖v i‖ ^ 2) ^ (1 / (n : ℝ))) ^ n = (∏ i : Fin n, ‖v i‖) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast ((‖v i‖ ^ 2) ^ (1 / (n : ℝ))) n,
        ← Real.rpow_mul (sq_nonneg ‖v i‖), one_div_mul_cancel hnR, Real.rpow_one]
    have hrhs_eq : (∑ i : Fin n, 1 / (n : ℝ) * ‖v i‖ ^ 2) ^ n = (basisSize v ^ n) ^ 2 := by
      rw [← Finset.mul_sum, ← basisSize_sq hn, ← pow_mul, mul_comm 2 n, pow_mul]
    rw [hlhs_eq, hrhs_eq] at hpow
    exact (sq_le_sq₀ hprod_nn hrhs_nn).mp hpow

/-- **Hadamard–AM–GM volume bound**: for any integer sublattice `Λ ≤ ℤ^m` and any `ℤ`-basis
`B : Module.Basis (Fin n) ℤ Λ`,
`sublatticeVolume Λ ≤ ∏ i, ‖(B i : EuclideanSpace ℝ (Fin m))‖ ≤ basisSizeOfBasis B ^ n`. -/
theorem sublatticeVolume_le_basisSize_pow {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (B : Module.Basis (Fin n) ℤ Λ) :
    ZLattice.sublatticeCovolume Λ ≤ basisSizeOfBasis B ^ n := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  rw [basisSizeOfBasis_def]
  exact (ZLattice.sublatticeCovolume_le_prod_norm Λ B).trans
    (prod_norm_le_basisSize_pow (fun i ↦ (B i : EuclideanSpace ℝ (Fin m))))

/-- **Orthogonal-completion volume equality**: for every integer sublattice `Λ ≤ ℤ^m`,
`sublatticeVolume (orthoLattice Λ) = sublatticeVolume (completion Λ)`. -/
theorem sublatticeVolume_orthoLattice_eq_completion {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    ZLattice.sublatticeCovolume (orthoLattice Λ) = ZLattice.sublatticeCovolume (completion Λ) := by
  set n := Module.finrank ℤ Λ
  have hnm : n ≤ m := finrank_le_of_le_stdEuclideanLattice hΛ
  obtain ⟨B, C, hBtC, _, -, -, ⟨b₁, hb₁⟩, ⟨c₂, hc₂⟩⟩ :=
    exists_unimodular_completion_ortho_matrices hΛ
  let eSum : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnm))
  let Bz : Matrix (Fin n ⊕ Fin (m - n)) (Fin n ⊕ Fin (m - n)) ℤ := B.submatrix eSum id
  let Cz : Matrix (Fin n ⊕ Fin (m - n)) (Fin n ⊕ Fin (m - n)) ℤ := C.submatrix eSum id
  have hBtC_sq : Bzᵀ * Cz = 1 := by
    ext k l
    have hkl := congrFun (congrFun hBtC k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hkl ⊢
    simpa [Bz, Cz, Matrix.submatrix_apply] using
      (Equiv.sum_comp eSum fun r : Fin m ↦ B r k * C r l).trans hkl
  let BR : Matrix (Fin n ⊕ Fin (m - n)) (Fin n ⊕ Fin (m - n)) ℝ := Bz.map (Int.castRingHom ℝ)
  let CR : Matrix (Fin n ⊕ Fin (m - n)) (Fin n ⊕ Fin (m - n)) ℝ := Cz.map (Int.castRingHom ℝ)
  have hBR_CR_entry (k l : Fin n ⊕ Fin (m - n)) :
      ∑ r : Fin n ⊕ Fin (m - n), BR r k * CR r l = if k = l then 1 else 0 := by
    have hkl := congrFun (congrFun hBtC_sq k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hkl
    have hcast : ((∑ r : Fin n ⊕ Fin (m - n), Bz r k * Cz r l : ℤ) : ℝ) =
        if k = l then 1 else 0 := by
      rw [hkl]
      split_ifs <;> simp
    simpa [BR, CR] using hcast
  have hdetB_sq : BR.det ^ 2 = 1 := by
    have hdetZ : Bz.det * Cz.det = 1 := by
      have := congrArg Matrix.det hBtC_sq
      simpa [Matrix.det_mul, Matrix.det_transpose] using this
    have hunit : Bz.det = 1 ∨ Bz.det = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨Cz.det, hdetZ⟩)
    have hBR_det : BR.det = (Bz.det : ℝ) := by
      simpa [BR] using (RingHom.map_det (Int.castRingHom ℝ) Bz).symm
    rw [hBR_det]
    rcases hunit with h | h <;> simp [h]
  let Q : Matrix (Fin n ⊕ Fin (m - n)) (Fin n ⊕ Fin (m - n)) ℝ :=
    Matrix.of fun r k ↦ Sum.elim (fun i ↦ BR r (Sum.inl i)) (fun j ↦ CR r (Sum.inr j)) k
  let G₁ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.gram ℝ (fun i : Fin n ↦ (b₁ i : EuclideanSpace ℝ (Fin m)))
  let G₂ : Matrix (Fin (m - n)) (Fin (m - n)) ℝ :=
    Matrix.gram ℝ (fun j : Fin (m - n) ↦ (c₂ j : EuclideanSpace ℝ (Fin m)))
  have hG₁_entry (i j : Fin n) :
      G₁ i j = ∑ r : Fin n ⊕ Fin (m - n), BR r (Sum.inl i) * BR r (Sum.inl j) := by
    change Matrix.gram ℝ (fun i : Fin n ↦ (b₁ i : EuclideanSpace ℝ (Fin m))) i j = _
    rw [Matrix.gram_apply, hb₁ i, hb₁ j, inner_intToEuclid, dotProduct, Int.cast_sum]
    rw [← Equiv.sum_comp eSum fun r : Fin m ↦ ((B r (Sum.inl i) * B r (Sum.inl j) : ℤ) : ℝ)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [BR, Bz, Matrix.submatrix_apply]
  have hG₂_entry (i j : Fin (m - n)) :
      G₂ i j = ∑ r : Fin n ⊕ Fin (m - n), CR r (Sum.inr i) * CR r (Sum.inr j) := by
    change Matrix.gram ℝ (fun j : Fin (m - n) ↦ (c₂ j : EuclideanSpace ℝ (Fin m))) i j = _
    rw [Matrix.gram_apply, hc₂ i, hc₂ j, inner_intToEuclid, dotProduct, Int.cast_sum]
    rw [← Equiv.sum_comp eSum fun r : Fin m ↦ ((C r (Sum.inr i) * C r (Sum.inr j) : ℤ) : ℝ)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [CR, Cz, Matrix.submatrix_apply]
  have hQtQ : Qᵀ * Q = Matrix.fromBlocks G₁ 0 0 G₂ := by
    ext (i | i) (j | j)
    · simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁]
      exact (hG₁_entry i j).symm
    · simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simpa using hBR_CR_entry (Sum.inl i) (Sum.inr j)
    · simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have h0 : ∑ r : Fin n ⊕ Fin (m - n), BR r (Sum.inl j) * CR r (Sum.inr i) = 0 := by
        simpa using hBR_CR_entry (Sum.inl j) (Sum.inr i)
      simpa only [mul_comm] using h0
    · simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂]
      exact (hG₂_entry i j).symm
  let M₂₁ : Matrix (Fin (m - n)) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ∑ r : Fin n ⊕ Fin (m - n), BR r (Sum.inr i) * BR r (Sum.inl j)
  have hBtQ : BRᵀ * Q = Matrix.fromBlocks G₁ 0 M₂₁ 1 := by
    ext (i | i) (j | j)
    · simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁]
      exact (hG₁_entry i j).symm
    · simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simpa using hBR_CR_entry (Sum.inl i) (Sum.inr j)
    · simp [Q, M₂₁, Matrix.mul_apply, Matrix.transpose_apply]
    · simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      simpa using hBR_CR_entry (Sum.inr i) (Sum.inr j)
  have hdet_QtQ : Q.det ^ 2 = G₁.det * G₂.det := by
    have h := congrArg Matrix.det hQtQ
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_fromBlocks_zero₁₂] at h
    exact h
  have hdet_BtQ : BR.det * Q.det = G₁.det := by
    have h := congrArg Matrix.det hBtQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one] at h
    exact h
  have hQ_sq : Q.det ^ 2 = G₁.det ^ 2 := by
    calc Q.det ^ 2 = BR.det ^ 2 * Q.det ^ 2 := by rw [hdetB_sq, one_mul]
      _ = (BR.det * Q.det) ^ 2 := (mul_pow _ _ 2).symm
      _ = G₁.det ^ 2 := by rw [hdet_BtQ]
  have hv₁ := ZLattice.sublatticeCovolume_eq_sqrt_det_gram (completion Λ) b₁
  have hv₂ := ZLattice.sublatticeCovolume_eq_sqrt_det_gram (orthoLattice Λ) c₂
  have hG₁_pos : 0 < G₁.det := by
    by_contra! hle
    have h0 := Real.sqrt_eq_zero_of_nonpos hle
    rw [← hv₁] at h0
    exact (ZLattice.sublatticeCovolume_pos (completion Λ)).ne' h0
  have hG_eq : G₂.det = G₁.det :=
    mul_left_cancel₀ hG₁_pos.ne' (by linarith [hdet_QtQ, hQ_sq, sq G₁.det])
  rw [hv₂, hv₁]
  exact congrArg Real.sqrt hG_eq

/-- **Completion volume monotonicity**: for every integer sublattice `Λ ≤ ℤ^m`,
`sublatticeVolume (completion Λ) ≤ sublatticeVolume Λ`. -/
theorem sublatticeVolume_completion_le {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    ZLattice.sublatticeCovolume (completion Λ) ≤ ZLattice.sublatticeCovolume Λ := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  exact ZLattice.sublatticeCovolume_le_of_le_same_rank
    (le_completion hΛ) (finrank_completion hΛ).symm

/-- Combined volume relation for `Λ^⊥`, `\overline{Λ}`, and `Λ`:
`sublatticeVolume (orthoLattice Λ) ≤ sublatticeVolume Λ`. -/
theorem sublatticeVolume_orthoLattice_le {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    ZLattice.sublatticeCovolume (orthoLattice Λ) ≤ ZLattice.sublatticeCovolume Λ :=
  (sublatticeVolume_orthoLattice_eq_completion hΛ).trans_le (sublatticeVolume_completion_le hΛ)

/-! ### General-rank LLL reduction and successive-minima bounds -/

/-- **General-rank all-minima bound for a `δ`-Lovász-reduced basis**: if `b` is a `ℤ`-basis of a
discrete sublattice `Λ` of `EuclideanSpace ℝ (Fin m)` whose ambient vectors are `IsLovaszReduced δ`
with `1 / 4 < δ ≤ 1`, then for all `j ≤ i : Fin n`,
`‖(b j : EuclideanSpace ℝ (Fin m))‖ ≤ (δ - 1 / 4)⁻¹ ^ (((n - 1 : ℕ) : ℝ) / 2) * λ_i(Λ)`. -/
theorem norm_le_rpow_mul_sublatticeSuccessiveMin_of_isLovaszReduced {m n : ℕ} {δ : ℝ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology Λ]
    (b : Module.Basis (Fin n) ℤ Λ)
    (hred : ZLattice.IsLovaszReduced δ (fun k ↦ (b k : EuclideanSpace ℝ (Fin m))))
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) {j i : Fin n} (hji : j ≤ i) :
    ‖(b j : EuclideanSpace ℝ (Fin m))‖ ≤
      ((δ - 1 / 4)⁻¹) ^ (((n - 1 : ℕ) : ℝ) / 2) *
        ZLattice.sublatticeSuccessiveMin Λ
          ⟨i.1, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact i.2⟩ := by
  have hrank : Module.finrank ℤ Λ = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let i' : Fin (Module.finrank ℤ Λ) := ⟨i.1, hrank.symm ▸ i.2⟩
  obtain ⟨a, ha_li, ha⟩ := ZLattice.exists_linearIndependent_norm_eq_sublatticeSuccessiveMin Λ
  let fIdx : Fin (i.1 + 1) → Fin (Module.finrank ℤ Λ) := Fin.castLE i'.isLt
  let v : Fin (i.1 + 1) → EuclideanSpace ℝ (Fin m) := a ∘ fIdx
  have hv_li : LinearIndependent ℝ v := ha_li.comp fIdx (Fin.castLE_injective i'.isLt)
  have hspan :
      Submodule.span ℤ (Set.range fun k : Fin n ↦ (b k : EuclideanSpace ℝ (Fin m))) = Λ := by
    rw [show Set.range (fun k : Fin n ↦ (b k : EuclideanSpace ℝ (Fin m))) =
        Λ.subtype '' Set.range b by ext x; simp,
      ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hvZ : ∀ r : Fin (i.1 + 1),
      v r ∈ Submodule.span ℤ (Set.range fun k : Fin n ↦ (b k : EuclideanSpace ℝ (Fin m))) :=
    fun r ↦ hspan.symm ▸ (ha (fIdx r)).1
  have hvM : ∀ r : Fin (i.1 + 1), ‖v r‖ ≤ ZLattice.sublatticeSuccessiveMin Λ i' := fun r ↦ by
    change ‖a (fIdx r)‖ ≤ ZLattice.sublatticeSuccessiveMin Λ i'
    rw [(ha (fIdx r)).2]
    exact ZLattice.monotone_sublatticeSuccessiveMin Λ
      (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp r.isLt))
  have hM : 0 ≤ ZLattice.sublatticeSuccessiveMin Λ i' :=
    (ZLattice.sublatticeSuccessiveMin_pos Λ i').le
  have hb_li : LinearIndependent ℝ (fun k : Fin n ↦ (b k : EuclideanSpace ℝ (Fin m))) :=
    linearIndependent_real_of_basis b
  rw [← ZLattice.lovaszApproxBase_eq_inv_sub_quarter δ]
  exact hred.norm_le_rpow_mul_max_norm hδ hδ1 hb_li hji hv_li hvZ hM hvM

/-- **Unconditional LLL basis existence for arbitrary-rank integer sublattices**: given any
integer sublattice `Λ ≤ ℤ^m` with `ℤ`-basis `b : Module.Basis (Fin n) ℤ Λ` and reduction parameter
`δ ∈ (1/4, 1)`, there exists a `δ`-Lovász-reduced `ℤ`-basis `b'` of `Λ` such that for all
`j ≤ i : Fin n`,
`‖(b' j : EuclideanSpace ℝ (Fin m))‖ ≤ (δ - 1 / 4)⁻¹ ^ (((n - 1 : ℕ) : ℝ) / 2) * λ_i(Λ)`. -/
theorem exists_basis_isLovaszReduced_sublatticeSuccessiveMin {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    ∃ b' : Module.Basis (Fin n) ℤ Λ,
      ZLattice.IsLovaszReduced δ (fun k ↦ (b' k : EuclideanSpace ℝ (Fin m))) ∧
      ∀ j i : Fin n, j ≤ i →
        ‖(b' j : EuclideanSpace ℝ (Fin m))‖ ≤
          ((δ - 1 / 4)⁻¹) ^ (((n - 1 : ℕ) : ℝ) / 2) *
            ZLattice.sublatticeSuccessiveMin Λ
              ⟨i.1, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact i.2⟩ := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  let B : Matrix (Fin m) (Fin n) ℤ := basisIntMatrix hΛ b
  have hBcol : B.colVec = fun j : Fin n ↦ (b j : EuclideanSpace ℝ (Fin m)) := by
    ext j k
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v k)
      (intToEuclid_col_basisIntMatrix hΛ b j)
    simp only [intToEuclid_apply] at hj
    rw [Matrix.colVec_apply]
    exact hj
  have hBli : LinearIndependent ℝ B.colVec := by
    rw [hBcol]
    exact linearIndependent_real_of_basis b
  obtain ⟨U, hUred⟩ := Matrix.exists_gl_isLovaszReduced B hBli hδ1
  let eU : Λ ≃ₗ[ℤ] Λ := (Matrix.GeneralLinearGroup.toLin' b U).toLinearEquiv
  let b' : Module.Basis (Fin n) ℤ Λ := b.map eU
  have hb'_coe : (fun j : Fin n ↦ (b' j : EuclideanSpace ℝ (Fin m))) =
      (B * (U : Matrix (Fin n) (Fin n) ℤ)).colVec := by
    ext j k
    have heU_j : eU (b j) = ∑ r : Fin n, (U : Matrix (Fin n) (Fin n) ℤ) r j • b r := by
      change (Matrix.GeneralLinearGroup.toLin' b U).toLinearEquiv (b j) = _
      rw [Matrix.GeneralLinearGroup.toLin'_apply]
      simp [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply]
    have hb'_j : b' j = ∑ r : Fin n, (U : Matrix (Fin n) (Fin n) ℤ) r j • b r := by
      simpa [b'] using heU_j
    have hsum_coe : (b' j : EuclideanSpace ℝ (Fin m)) =
        ∑ r : Fin n, ((U : Matrix (Fin n) (Fin n) ℤ) r j : ℝ) •
          (b r : EuclideanSpace ℝ (Fin m)) := by
      rw [hb'_j]
      simp only [Submodule.coe_sum, SetLike.val_smul, Int.cast_smul_eq_zsmul]
    rw [hsum_coe, Matrix.colVec_mul, hBcol]
  have hred' : ZLattice.IsLovaszReduced δ (fun k ↦ (b' k : EuclideanSpace ℝ (Fin m))) := by
    rw [hb'_coe]
    exact hUred
  exact ⟨b', hred', fun j i hji ↦
    norm_le_rpow_mul_sublatticeSuccessiveMin_of_isLovaszReduced Λ b' hred' hδ hδ1.le hji⟩

/-- **Norm-sorted LLL basis existence for arbitrary-rank integer sublattices**: given any integer
sublattice `Λ ≤ ℤ^m` with `ℤ`-basis `b : Module.Basis (Fin n) ℤ Λ` and `δ ∈ (1/4, 1)`, there
exists a `ℤ`-basis `b''` of `Λ` ordered by nondecreasing Euclidean norm such that for all
`j ≤ i : Fin n`,
`‖(b'' j : EuclideanSpace ℝ (Fin m))‖ ≤ (δ - 1 / 4)⁻¹ ^ (((n - 1 : ℕ) : ℝ) / 2) * λ_i(Λ)`. -/
theorem exists_monotone_basis_sublatticeSuccessiveMin {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (b : Module.Basis (Fin n) ℤ Λ) {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    ∃ b'' : Module.Basis (Fin n) ℤ Λ,
      Monotone (fun k ↦ ‖(b'' k : EuclideanSpace ℝ (Fin m))‖) ∧
      ∀ j i : Fin n, j ≤ i →
        ‖(b'' j : EuclideanSpace ℝ (Fin m))‖ ≤
          ((δ - 1 / 4)⁻¹) ^ (((n - 1 : ℕ) : ℝ) / 2) *
            ZLattice.sublatticeSuccessiveMin Λ
              ⟨i.1, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact i.2⟩ := by
  obtain ⟨b', -, hb'⟩ := exists_basis_isLovaszReduced_sublatticeSuccessiveMin hΛ b hδ hδ1
  let σ : Equiv.Perm (Fin n) :=
    Tuple.sort fun k : Fin n ↦ ‖(b' k : EuclideanSpace ℝ (Fin m))‖
  have hmono : Monotone fun k ↦ ‖(b' (σ k) : EuclideanSpace ℝ (Fin m))‖ :=
    Tuple.monotone_sort fun k : Fin n ↦ ‖(b' k : EuclideanSpace ℝ (Fin m))‖
  let b'' : Module.Basis (Fin n) ℤ Λ := b'.reindex σ.symm
  have hb''_apply (k : Fin n) : b'' k = b' (σ k) := by
    simp [b'']
  refine ⟨b'', fun j k hjk ↦ by simpa [hb''_apply] using hmono hjk, fun j i hji ↦ ?_⟩
  let S : Finset (Fin n) := Finset.Ici i
  have hS_card : S.card = n - i.1 := Fin.card_Ici i
  have hex : ∃ k ∈ S, σ k ≤ i := by
    by_contra! hall
    have himg : S.image σ ⊆ Finset.Ioi i := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact Finset.mem_Ioi.mpr (hall k hk)
    have hcard := (Finset.card_image_of_injective S σ.injective).symm.trans_le
      ((Finset.card_le_card himg).trans_eq (Fin.card_Ioi i))
    omega
  obtain ⟨k, hkS, hki⟩ := hex
  have hjk : j ≤ k := hji.trans (Finset.mem_Ici.mp hkS)
  calc ‖(b'' j : EuclideanSpace ℝ (Fin m))‖
      = ‖(b' (σ j) : EuclideanSpace ℝ (Fin m))‖ := by rw [hb''_apply]
    _ ≤ ‖(b' (σ k) : EuclideanSpace ℝ (Fin m))‖ := hmono hjk
    _ ≤ ((δ - 1 / 4)⁻¹) ^ (((n - 1 : ℕ) : ℝ) / 2) *
          ZLattice.sublatticeSuccessiveMin Λ
            ⟨i.1, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact i.2⟩ :=
        hb' (σ k) i hki

end Papers.arxiv_2111_05436
