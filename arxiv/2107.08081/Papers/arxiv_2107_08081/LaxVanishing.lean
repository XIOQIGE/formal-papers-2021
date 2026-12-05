module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.SymmetricMatrices

/-!
# Lax's Vanishing Subspace $V$ and Lax's Theorem (§1.7)

This file formalizes §1.7 of Mustapha Raïs, *Discriminants et sommes de carrés*
(`arXiv:2107.08081v1`): the vector space $V = \mathcal{J}(X)_{n(n-1)/2}$ of real homogeneous
polynomials of degree $n(n-1)/2$ on $\mathfrak{p} = \mathrm{Sym}_n(\mathbb{R})$ that vanish
on the discriminant locus $\{X \mid D(X) = 0\}$, Lax's non-emptiness observation ($V \ne 0$), and
Lax's theorem expressing $D(X)$ as a finite sum of squares of linear combinations of any basis of
$V$. All proofs use only standard Lean axioms.

## Main declarations

* `symmMatrixOfCoord`, `repr_symmMatrixOfCoord`: reconstruction of $X \in
  \mathrm{Sym}_n(\mathbb{R})$ from its orthonormal coordinates.
* `symmDiscriminantVanishingSubmodule`: the vanishing subspace $V$ inside homogeneous polynomials
  of degree $n(n-1)/2$ on $\mathrm{Sym}_n(\mathbb{R})$.
* `symmIlyushechkinMinorMvPoly`, `eval_symmIlyushechkinMinorMvPoly`,
  `isHomogeneous_symmIlyushechkinMinorMvPoly`, `symmMinorInVanishing`: polynomial Ilyushechkin
  maximal minors in $V$.
* `symmDiscriminantVanishingSubmodule_ne_bot`, `lax_discriminant_sum_sq_linear_combinations`:
  $V \ne \bot$ and Lax's basis sum-of-squares theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Module BigOperators
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-- Reconstruct a symmetric matrix in `symmMatricesSubmodule n ℝ` from its orthonormal coordinates
`v : SymmMatrixIdx n → ℝ`. -/
noncomputable def symmMatrixOfCoord (n : ℕ) (v : SymmMatrixIdx n → ℝ) :
    symmMatricesSubmodule n ℝ :=
  (symmMatricesOrthonormalBasis n).repr.symm (WithLp.toLp 2 v)

@[simp]
theorem repr_symmMatrixOfCoord {n : ℕ} (v : SymmMatrixIdx n → ℝ) :
    ((symmMatricesOrthonormalBasis n).repr (symmMatrixOfCoord n v)).ofLp = v := by
  simp [symmMatrixOfCoord]

/-- §1.7 (`main.tex:535-541`): the vector space `V` of homogeneous polynomials of degree
`n * (n - 1) / 2` on `Sym_n(ℝ)` (`SymmMatrixIdx n → ℝ`) that vanish on the discriminant locus
`{X ∈ Sym_n(ℝ) | X.charpoly.discr = 0}`. -/
@[expose] noncomputable def symmDiscriminantVanishingSubmodule (n : ℕ) :
    Submodule ℝ (MvPolynomial.homogeneousSubmodule (SymmMatrixIdx n) ℝ (n * (n - 1) / 2)) where
  carrier := {P | ∀ X : symmMatricesSubmodule n ℝ,
    (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr = 0 →
      MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) P.1 = 0}
  zero_mem' _ _ := by simp
  add_mem' {P Q} hP hQ X hX := by simp [hP X hX, hQ X hX]
  smul_mem' c {P} hP X hX := by simp [MvPolynomial.smul_eq_C_mul, hP X hX]

/-- Polynomial maximal minor of `symmGenericMat n` in `symmMatricesOrthonormalBasis n`
(`s : Set.powersetCard (SymmMatrixIdx n) n`). -/
noncomputable def symmIlyushechkinMinorMvPoly (n : ℕ)
    (s : Set.powersetCard (SymmMatrixIdx n) n) : MvPolynomial (SymmMatrixIdx n) ℝ :=
  let M : Matrix (SymmMatrixIdx n) (Fin n) (MvPolynomial (SymmMatrixIdx n) ℝ) :=
    Matrix.of fun p k ↦
      if (ofLex p.1).1 = (ofLex p.1).2 then
        ((symmGenericMat n) ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).1
      else
        MvPolynomial.C (Real.sqrt 2) * ((symmGenericMat n) ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).2
  (M.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det

theorem eval_symmIlyushechkinMinorMvPoly {n : ℕ} (X : symmMatricesSubmodule n ℝ)
    (s : Set.powersetCard (SymmMatrixIdx n) n) :
    MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X)
      (symmIlyushechkinMinorMvPoly n s) = symmIlyushechkinMinor X.1 s := by
  let ev := MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X)
  have hgen : ev.mapMatrix (symmGenericMat n) = X.1 :=
    eval_mapMatrix_symmGenericMat (glRealPEquiv n X)
  dsimp only [symmIlyushechkinMinorMvPoly]
  rw [RingHom.map_det ev, symmIlyushechkinMinor_def]; congr 1
  ext i k
  have hpow : ev.mapMatrix ((symmGenericMat n) ^ (k : ℕ)) = X.1 ^ (k : ℕ) := by
    rw [map_pow, hgen]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
    Matrix.of_apply, symmIlyushechkinMatrix_apply]
  let p := Set.powersetCard.ofFinEmbEquiv.symm s i
  change ev (if (ofLex p.1).1 = (ofLex p.1).2 then
      ((symmGenericMat n) ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).1
    else MvPolynomial.C (Real.sqrt 2) *
      ((symmGenericMat n) ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).2) = _
  split_ifs with hp
  · exact congrFun (congrFun hpow (ofLex p.1).1) (ofLex p.1).1
  · rw [map_mul, MvPolynomial.eval_C]
    exact congrArg (Real.sqrt 2 * ·) (congrFun (congrFun hpow (ofLex p.1).1) (ofLex p.1).2)

theorem isHomogeneous_symmGenericMat_pow_entry {n : ℕ} (k : ℕ) (r c : Fin n) :
    (((symmGenericMat n) ^ k) r c).IsHomogeneous k := by
  induction k generalizing r c with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ 0
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ ?_
    have h1 : ((symmGenericMat n) m c).IsHomogeneous 1 := by
      rw [symmGenericMat_apply]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ ↦
        MvPolynomial.isHomogeneous_C_mul_X _ p
    exact (ih r m).mul h1

theorem sum_fin_val_eq_choose_two (n : ℕ) : (∑ i : Fin n, (i : ℕ)) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k)]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have : m * (m - 1) / 2 + m = (m * (m - 1) + 2 * m) / 2 := by omega
    rw [this, Nat.add_sub_cancel]; congr 1
    cases m with
    | zero => simp
    | succ t => simp; ring

theorem isHomogeneous_symmIlyushechkinMinorMvPoly (n : ℕ)
    (s : Set.powersetCard (SymmMatrixIdx n) n) :
    (symmIlyushechkinMinorMvPoly n s).IsHomogeneous (n * (n - 1) / 2) := by
  dsimp only [symmIlyushechkinMinorMvPoly]
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (SymmMatrixIdx n) ℝ).IsHomogeneous 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simpa using MvPolynomial.isHomogeneous_one (SymmMatrixIdx n) ℝ
    · rw [h]; simpa using (MvPolynomial.isHomogeneous_one (SymmMatrixIdx n) ℝ).neg
  rw [← sum_fin_val_eq_choose_two n, ← zero_add (∑ i : Fin n, (i : ℕ))]
  refine hsign.mul ?_
  have hcol : ∀ i : Fin n,
      ((Matrix.of fun (p : SymmMatrixIdx n) (k : Fin n) ↦
        if (ofLex p.1).1 = (ofLex p.1).2 then
          ((symmGenericMat n) ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).1
        else MvPolynomial.C (Real.sqrt 2) *
          ((symmGenericMat n) ^ (k : ℕ)) (ofLex p.1).1 (ofLex p.1).2).submatrix
        (Set.powersetCard.ofFinEmbEquiv.symm s) id (σ i) i).IsHomogeneous (i : ℕ) := fun i ↦ by
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    split_ifs
    · exact isHomogeneous_symmGenericMat_pow_entry (i : ℕ) _ _
    · simpa using (MvPolynomial.isHomogeneous_C _ (Real.sqrt 2)).mul
        (isHomogeneous_symmGenericMat_pow_entry (i : ℕ) _ _)
  exact MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ hcol i

/-- Every Ilyushechkin maximal minor polynomial belongs to Lax's vanishing subspace `V`. -/
noncomputable def symmMinorInVanishing (n : ℕ) (s : Set.powersetCard (SymmMatrixIdx n) n) :
    symmDiscriminantVanishingSubmodule n :=
  ⟨⟨symmIlyushechkinMinorMvPoly n s, isHomogeneous_symmIlyushechkinMinorMvPoly n s⟩, fun X h0 ↦ by
    rw [eval_symmIlyushechkinMinorMvPoly]
    have hsum :=
      (discr_charpoly_eq_sum_sq_symmIlyushechkinMinor (symmMatricesSubmodule_isSymm X)).symm.trans
        h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      sq_nonneg (symmIlyushechkinMinor X.1 t)).mp hsum s (Finset.mem_univ s)
    exact sq_eq_zero_iff.mp hall⟩

/-- §1.7 (`main.tex:539-540`, Lax's non-emptiness observation): the vanishing subspace `V` contains
a nonzero polynomial for every `n : ℕ`. -/
theorem symmDiscriminantVanishingSubmodule_ne_bot (n : ℕ) :
    symmDiscriminantVanishingSubmodule n ≠ ⊥ := by
  let x₀ : Fin n → ℝ := fun i ↦ (i : ℝ)
  let X₀ : symmMatricesSubmodule n ℝ :=
    ⟨Matrix.diagonal x₀, mem_symmMatricesSubmodule.mpr (Matrix.isSymm_diagonal x₀)⟩
  have hD_pos : 0 < X₀.1.charpoly.discr := by
    change 0 < (Matrix.diagonal x₀).charpoly.discr
    rw [discr_charpoly_diagonal_eq_prod]
    refine Finset.prod_pos fun q hq ↦ sq_pos_of_ne_zero ?_
    have hlt : (q.1 : ℕ) < (q.2 : ℕ) := (Finset.mem_filter.mp hq).2
    have hcast : ((q.1 : ℝ) < (q.2 : ℝ)) := by exact_mod_cast hlt
    dsimp [x₀]; linarith
  have hsum := discr_charpoly_eq_sum_sq_symmIlyushechkinMinor (symmMatricesSubmodule_isSymm X₀)
  intro hbot
  have h0 : X₀.1.charpoly.discr = 0 := by
    rw [hsum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hm : symmMinorInVanishing n s = 0 := by
      let P := (symmMinorInVanishing n s).1
      have hmem : P ∈ symmDiscriminantVanishingSubmodule n := (symmMinorInVanishing n s).2
      rw [hbot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hev := eval_symmIlyushechkinMinorMvPoly X₀ s
    have hpol : symmIlyushechkinMinorMvPoly n s = 0 :=
      congrArg (fun v : symmDiscriminantVanishingSubmodule n ↦ v.1.1) hm
    rw [← hev, hpol, map_zero, zero_pow (by norm_num)]
  linarith

/-- **§1.7 Lax's Theorem (`main.tex:541-545`)**: for any basis `(r_i)_{i ∈ ι}` of the vanishing
subspace `V = symmDiscriminantVanishingSubmodule n`, the discriminant `D(X)` of real symmetric
matrices is a finite sum of squares of linear combinations of the basis elements `r_i`. -/
theorem lax_discriminant_sum_sq_linear_combinations {n : ℕ} {ι : Type*} [Fintype ι]
    (r : Basis ι ℝ (symmDiscriminantVanishingSubmodule n)) :
    ∃ (m : ℕ) (c : Fin m → ι → ℝ),
      ∀ X : symmMatricesSubmodule n ℝ,
        (X : Matrix (Fin n) (Fin n) ℝ).charpoly.discr =
          ∑ k : Fin m,
            (∑ i : ι, c k i *
              MvPolynomial.eval ((symmMatricesOrthonormalBasis n).repr X) (r i).1.1) ^ 2 := by
  classical
  let m := Fintype.card (Set.powersetCard (SymmMatrixIdx n) n)
  let eqv : Fin m ≃ Set.powersetCard (SymmMatrixIdx n) n := (Fintype.equivFin _).symm
  refine ⟨m, fun k i ↦ r.repr (symmMinorInVanishing n (eqv k)) i, fun X ↦ ?_⟩
  rw [discr_charpoly_eq_sum_sq_symmIlyushechkinMinor (symmMatricesSubmodule_isSymm X),
    ← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [← eval_symmIlyushechkinMinorMvPoly X (eqv k)]
  have hrep := r.sum_repr (symmMinorInVanishing n (eqv k))
  have hpol : symmIlyushechkinMinorMvPoly n (eqv k) =
      ∑ i : ι, r.repr (symmMinorInVanishing n (eqv k)) i • (r i).1.1 := by
    have hv := congrArg (fun u : symmDiscriminantVanishingSubmodule n ↦ u.1.1) hrep.symm
    exact hv.trans (by simp only [Submodule.coe_sum, SetLike.val_smul])
  rw [hpol, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [MvPolynomial.smul_eq_C_mul]

end Papers.arxiv_2107_08081

end
