module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06864.ClassicalRetraction
public import Papers.arxiv_2108_06864.DeltaSaturation

/-!
# Classical Localized Slice Trivialization on $V_{\Delta_0}$

Localized slice trivialization $B^K_{\Delta_0} \simeq_K K[H] \otimes_K K[\mathrm{GL}_h]$ and
coinvariant characterization $(B^K_{\Delta_0})^{\mathrm{co}\,\mathrm{GL}_h} = C^K_{\Delta_0}$
used for classical invariant theory (Theorem 1.1) and the arc slice (Lemma 4.4) under standard
Lean axioms:

1. **Classical top-left determinant $\Delta_0$**: `baseDeltaPoly`, `baseDeltaPoly_eq_baseQHom`,
   `baseToArcBHom_baseDeltaPoly`, and `baseDeltaPoly_ne_zero`.
2. **Slice trivialization $V_{\Delta_0} \cong G \times H$**: `BaseSliceVar`, `baseSliceDet`,
   `BaseSliceRing`, `baseSliceEquiv`, and `baseSliceEquiv_equivariant`.
3. **Localized coinvariants and quotient slice**:
   `coinvariants_localizationAway_baseDeltaPoly_eq_range`, `injective_awaySubalgebraMap`,
   `baseSliceQuotEquiv`, and `baseSliceEquiv_awaySubalgebraMap`.

## Main declarations

- `Papers.arxiv_2108_06864.baseDeltaPoly`, `Papers.arxiv_2108_06864.BaseSliceVar`,
  `Papers.arxiv_2108_06864.baseSliceDet`, `Papers.arxiv_2108_06864.BaseSliceRing`
- `Papers.arxiv_2108_06864.baseSliceEquiv`,
  `Papers.arxiv_2108_06864.baseSliceEquiv_equivariant`,
  `Papers.arxiv_2108_06864.coinvariants_localizationAway_baseDeltaPoly_eq_range`
- `Papers.arxiv_2108_06864.injective_awaySubalgebraMap`,
  `Papers.arxiv_2108_06864.baseSliceQuotEquiv`,
  `Papers.arxiv_2108_06864.baseSliceEquiv_awaySubalgebraMap`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013), Section 4 ("Invariant theory for $J_\infty(\mathrm{GL}_h(K))$", classical
  localized slice $G \times H \xrightarrow{\sim} V_\Delta$).
-/

public section

namespace Papers.arxiv_2108_06864

open scoped TensorProduct Matrix Papers.arxiv_2108_06864

/-! ### 1. Classical top-left determinant $\Delta_0$ and slice coordinate ring $K[H]$ -/

section ClassicalDelta

/-- Classical top-left determinant invariant $\Delta_0 = \det(a^{(0)}_{il})_{i,l<h}
\det(b^{(0)}_{jl})_{j,l<h} \in B^K$ for $h \le p, q$. -/
noncomputable def baseDeltaPoly (K : Type*) [CommRing K] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    BaseBPoly K p q h :=
  Matrix.det (Matrix.of fun i l : Fin h ↦ baseA (Fin.castLE hp i) l) *
    Matrix.det (Matrix.of fun j l : Fin h ↦ baseB (Fin.castLE hq j) l)

theorem baseDeltaPoly_def (K : Type*) [CommRing K] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    baseDeltaPoly K hp hq =
      Matrix.det (Matrix.of fun i l : Fin h ↦ baseA (Fin.castLE hp i) l) *
        Matrix.det (Matrix.of fun j l : Fin h ↦ baseB (Fin.castLE hq j) l) := by
  rfl

theorem baseDeltaPoly_eq_baseQHom (K : Type*) [CommRing K] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    baseDeltaPoly K hp hq =
      baseQHom K p q h (Matrix.mvPolynomialMinor K (Fin.castLE hp) (Fin.castLE hq)) := by
  let A₀ : Matrix (Fin h) (Fin h) (BaseBPoly K p q h) :=
    Matrix.of fun i l ↦ baseA (Fin.castLE hp i) l
  let B₀ : Matrix (Fin h) (Fin h) (BaseBPoly K p q h) :=
    Matrix.of fun j l ↦ baseB (Fin.castLE hq j) l
  have hprod : ((baseQHom K p q h).toRingHom.mapMatrix
      (Matrix.submatrix (Matrix.mvPolynomialX (Fin p) (Fin q) K)
        (Fin.castLE hp) (Fin.castLE hq))) = A₀ * B₀ᵀ := by
    ext i j; simp [A₀, B₀, Matrix.mvPolynomialX, Matrix.mul_apply, baseX_def]
  rw [baseDeltaPoly_def, Matrix.mvPolynomialMinor_eq_det_submatrix]
  change A₀.det * B₀.det = (baseQHom K p q h).toRingHom (Matrix.det _)
  rw [RingHom.map_det, hprod, Matrix.det_mul, Matrix.det_transpose]

theorem baseDeltaPoly_mem_baseCSubalgebra (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    baseDeltaPoly K hp hq ∈ baseCSubalgebra K p q h := by
  rw [baseCSubalgebra_def]
  exact ⟨Matrix.mvPolynomialMinor K (Fin.castLE hp) (Fin.castLE hq),
    (baseDeltaPoly_eq_baseQHom K hp hq).symm⟩

theorem baseDeltaPoly_mem_coinvariants (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    baseDeltaPoly K hp hq ∈ TauCeti.ComoduleAlgebra.coinvariants K
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) :=
  baseCSubalgebra_le_coinvariants K p q h (baseDeltaPoly_mem_baseCSubalgebra K hp hq)

@[simp, grind =] theorem baseToArcBHom_baseDeltaPoly (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    baseToArcBHom K p q h (baseDeltaPoly K hp hq) = deltaPoly K hp hq := by
  rw [deltaPoly_eq_det_mul_det, baseDeltaPoly_def, map_mul]
  change (baseToArcBHom K p q h).toRingHom (Matrix.det _) *
      (baseToArcBHom K p q h).toRingHom (Matrix.det _) = _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1 <;> congr 1 <;> ext a b <;> simp

theorem baseDeltaPoly_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) : baseDeltaPoly K hp hq ≠ 0 := by
  intro hz
  have h0 : deltaPoly K hp hq = 0 := by rw [← baseToArcBHom_baseDeltaPoly K hp hq, hz, map_zero]
  exact deltaPoly_ne_zero K hp hq h0

/-- Variable index for the slice polynomial ring $K[\tilde a_{im}, \tilde b_{jm}]$ ($h \le i$). -/
abbrev BaseSliceVar (p q h : ℕ) : Type := ({i : Fin p // h ≤ i.1} × Fin h) ⊕ (Fin q × Fin h)

/-- Slice determinant $\det(\tilde b_{jl})_{j,l < h}$. -/
noncomputable def baseSliceDet (K : Type*) [CommRing K] (p : ℕ) {q h : ℕ} (hq : h ≤ q) :
    MvPolynomial (BaseSliceVar p q h) K :=
  Matrix.det (Matrix.of fun j l : Fin h ↦ MvPolynomial.X (Sum.inr (Fin.castLE hq j, l)))

/-- Coordinate ring $K[H] = K[\tilde a_{im}, \tilde b_{jm}]_{\det(\tilde b_{<h})}$ of the
classical slice $H \subseteq V_{\Delta_0}$. -/
abbrev BaseSliceRing (K : Type*) [CommRing K] (p : ℕ) {q h : ℕ} (hq : h ≤ q) : Type _ :=
  Localization.Away (baseSliceDet K p hq)

private noncomputable def sliceA {K : Type*} [CommRing K] {p q h : ℕ} {hq : h ≤ q}
    (i : {i : Fin p // h ≤ i.1}) (m : Fin h) : BaseSliceRing K p hq :=
  algebraMap (MvPolynomial (BaseSliceVar p q h) K) (BaseSliceRing K p hq)
    (MvPolynomial.X (Sum.inl (i, m)))

private noncomputable def sliceB {K : Type*} [CommRing K] {p q h : ℕ} {hq : h ≤ q}
    (j : Fin q) (m : Fin h) : BaseSliceRing K p hq :=
  algebraMap (MvPolynomial (BaseSliceVar p q h) K) (BaseSliceRing K p hq)
    (MvPolynomial.X (Sum.inr (j, m)))

end ClassicalDelta

/-! ### 2. Equivariant slice $B^K_{\Delta_0} \simeq_K K[H] \otimes_K K[\mathrm{GL}_h]$ -/

section SliceIsomorphism

private lemma mapMatrix_nonsing_inv {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (hM : IsUnit M.det) :
    f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹ := by
  have hMf : IsUnit (f.mapMatrix M).det := by rw [← RingHom.map_det]; exact f.isUnit_map hM
  calc f.mapMatrix M⁻¹ = ((f.mapMatrix M)⁻¹ * f.mapMatrix M) * f.mapMatrix M⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hMf, Matrix.one_mul]
    _ = (f.mapMatrix M)⁻¹ * (f.mapMatrix M * f.mapMatrix M⁻¹) := Matrix.mul_assoc _ _ _
    _ = (f.mapMatrix M)⁻¹ := by
        rw [← map_mul, Matrix.mul_nonsing_inv _ hM, map_one, Matrix.mul_one]

private lemma inv_mul_eq_mul_inv_rev {A : Type*} [CommRing A] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) A) (hX : IsUnit X.det) (hY : IsUnit Y.det) :
    (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := by
  have hXY : IsUnit (X * Y).det := by rw [Matrix.det_mul]; exact hX.mul hY
  have hprod : (Y⁻¹ * X⁻¹) * (X * Y) = 1 := by
    calc (Y⁻¹ * X⁻¹) * (X * Y) = Y⁻¹ * ((X⁻¹ * X) * Y) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul X hX, Matrix.one_mul, Matrix.nonsing_inv_mul Y hY]
  calc (X * Y)⁻¹ = ((Y⁻¹ * X⁻¹) * (X * Y)) * (X * Y)⁻¹ := by rw [hprod, Matrix.one_mul]
    _ = (Y⁻¹ * X⁻¹) * ((X * Y) * (X * Y)⁻¹) := Matrix.mul_assoc _ _ _
    _ = Y⁻¹ * X⁻¹ := by rw [Matrix.mul_nonsing_inv _ hXY, Matrix.mul_one]

private noncomputable def baseSliceFwdBase (K : Type*) [CommRing K] {p q h : ℕ} (hq : h ≤ q) :
    BaseBPoly K p q h →ₐ[K]
      BaseSliceRing K p hq ⊗[K] TauCeti.GeneralLinear.coordinateHopfAlgebra K h :=
  let U := TauCeti.GeneralLinear.genericMatrix K h
  MvPolynomial.aeval (Sum.elim
    (fun il : Fin p × Fin h ↦
      if hi : il.1.1 < h then 1 ⊗ₜ[K] U ⟨il.1.1, hi⟩ il.2
      else ∑ m : Fin h, sliceA ⟨il.1, not_lt.mp hi⟩ m ⊗ₜ[K] U m il.2)
    (fun jl : Fin q × Fin h ↦ ∑ m : Fin h, sliceB jl.1 m ⊗ₜ[K] (U⁻¹) jl.2 m))

private lemma baseSliceFwdBase_baseDeltaPoly (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    baseSliceFwdBase K hq (baseDeltaPoly K hp hq) =
      algebraMap _ (BaseSliceRing K p hq) (baseSliceDet K p hq) ⊗ₜ[K] 1 := by
  let S := BaseSliceRing K p hq
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let U := TauCeti.GeneralLinear.genericMatrix K h
  let ιL : S →ₐ[K] S ⊗[K] H₀ := Algebra.TensorProduct.includeLeft
  let ιR : H₀ →ₐ[K] S ⊗[K] H₀ := Algebra.TensorProduct.includeRight
  let B₀ : Matrix (Fin h) (Fin h) S := Matrix.of fun j m ↦ sliceB (Fin.castLE hq j) m
  have hA : (baseSliceFwdBase K hq).toRingHom.mapMatrix
      (Matrix.of fun i l : Fin h ↦ baseA (K := K) (Fin.castLE hp i) l) = U.map ιR := by
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.of_apply, baseA_def, baseSliceFwdBase, MvPolynomial.aeval_X,
      Sum.elim_inl, Fin.val_castLE, i.2, ↓reduceDIte, ιR, Algebra.TensorProduct.includeRight_apply]
    rfl
  have hB : (baseSliceFwdBase K hq).toRingHom.mapMatrix
      (Matrix.of fun j l : Fin h ↦ baseB (K := K) (Fin.castLE hq j) l) =
      B₀.map ιL * (U⁻¹)ᵀ.map ιR := by
    ext j l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.of_apply, baseB_def, baseSliceFwdBase, MvPolynomial.aeval_X,
      Sum.elim_inr, Matrix.mul_apply, B₀, ιL, ιR, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Matrix.transpose_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  have hdet_mul : U.det * (U⁻¹).det = 1 := by
    rw [← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (TauCeti.GeneralLinear.isUnit_det_genericMatrix K h),
      Matrix.det_one]
  have hdet_L : (B₀.map ιL).det = ιL B₀.det := by
    change (ιL.toRingHom.mapMatrix B₀).det = ιL.toRingHom B₀.det
    rw [← RingHom.map_det]
  have hdet_R : ∀ M : Matrix (Fin h) (Fin h) H₀, (M.map ιR).det = ιR M.det := fun M ↦ by
    change (ιR.toRingHom.mapMatrix M).det = ιR.toRingHom M.det
    rw [← RingHom.map_det]
  rw [baseDeltaPoly_def, map_mul]
  change (baseSliceFwdBase K hq).toRingHom (Matrix.det _) *
      (baseSliceFwdBase K hq).toRingHom (Matrix.det _) = _
  rw [RingHom.map_det, RingHom.map_det, hA, hB, Matrix.det_mul, hdet_L, hdet_R, hdet_R,
    Matrix.det_transpose]
  have hB0 : B₀.det = algebraMap _ S (baseSliceDet K p hq) := by
    change Matrix.det ((algebraMap (MvPolynomial (BaseSliceVar p q h) K) S).mapMatrix
      (Matrix.of fun j l : Fin h ↦ MvPolynomial.X (Sum.inr (Fin.castLE hq j, l)))) = _
    rw [← RingHom.map_det]; rfl
  simp only [ιL, ιR, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, hB0, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]
  rw [hdet_mul]

private lemma isUnit_baseSliceFwdBase_delta (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    IsUnit (baseSliceFwdBase K hq (baseDeltaPoly K hp hq)) := by
  rw [baseSliceFwdBase_baseDeltaPoly]
  exact (Algebra.TensorProduct.includeLeft :
    BaseSliceRing K p hq →ₐ[K] _).toRingHom.isUnit_map
    (IsLocalization.Away.algebraMap_isUnit (baseSliceDet K p hq))

private lemma det_baseX_submatrix_eq_baseDeltaPoly {K : Type*} [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) {S : Type*} [CommRing S] (φ : BaseBPoly K p q h →+* S) :
    Matrix.det (Matrix.of fun a b : Fin h ↦ φ (baseX h (Fin.castLE hp a) (Fin.castLE hq b))) =
      φ (baseDeltaPoly K hp hq) := by
  rw [baseDeltaPoly_eq_baseQHom K hp hq]
  have hM : (Matrix.of fun a b : Fin h ↦ φ (baseX h (Fin.castLE hp a) (Fin.castLE hq b))) =
      (φ.comp (baseQHom K p q h).toRingHom).mapMatrix
        (Matrix.submatrix (Matrix.mvPolynomialX (Fin p) (Fin q) K)
          (Fin.castLE hp) (Fin.castLE hq)) := by
    ext a b; simp [Matrix.mvPolynomialX]
  rw [hM, ← RingHom.map_det, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← Matrix.mvPolynomialMinor_eq_det_submatrix]

private noncomputable def baseSliceInvBase (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    BaseSliceRing K p hq ⊗[K] TauCeti.GeneralLinear.coordinateHopfAlgebra K h →ₐ[K]
      Localization.Away (baseDeltaPoly K hp hq) :=
  let L := Localization.Away (baseDeltaPoly K hp hq)
  let ι : BaseBPoly K p q h →ₐ[K] L := IsScalarTower.toAlgHom K (BaseBPoly K p q h) L
  let X₀₀ : Matrix (Fin h) (Fin h) L :=
    Matrix.of fun a b ↦ ι (baseX h (Fin.castLE hp a) (Fin.castLE hq b))
  have hX₀₀ : IsUnit X₀₀.det := by
    rw [show X₀₀.det = ι (baseDeltaPoly K hp hq) from
      det_baseX_submatrix_eq_baseDeltaPoly hp hq ι.toRingHom]
    exact IsLocalization.Away.algebraMap_isUnit (baseDeltaPoly K hp hq)
  let invS₀ : MvPolynomial (BaseSliceVar p q h) K →ₐ[K] L :=
    MvPolynomial.aeval (Sum.elim
      (fun im : {i : Fin p // h ≤ i.1} × Fin h ↦
        ∑ j : Fin h, ι (baseX h im.1.1 (Fin.castLE hq j)) * (X₀₀⁻¹) j im.2)
      (fun jm : Fin q × Fin h ↦ ι (baseX h (Fin.castLE hp jm.2) jm.1)))
  have hS_unit : IsUnit (invS₀ (baseSliceDet K p hq)) := by
    change IsUnit (invS₀.toRingHom (Matrix.det _))
    rw [RingHom.map_det]
    have hM : invS₀.toRingHom.mapMatrix
        (Matrix.of fun j l : Fin h ↦ MvPolynomial.X (Sum.inr (Fin.castLE hq j, l))) = X₀₀ᵀ := by
      ext j l; simp [invS₀, X₀₀]
    rw [hM, Matrix.det_transpose]; exact hX₀₀
  let invS : BaseSliceRing K p hq →ₐ[K] L :=
    Algebra.liftAwayAlgHom (baseSliceDet K p hq) invS₀ hS_unit
  let A₀ : Matrix (Fin h) (Fin h) L := Matrix.of fun i l ↦ ι (baseA (Fin.castLE hp i) l)
  let B₀ : Matrix (Fin h) (Fin h) L := Matrix.of fun j l ↦ ι (baseB (Fin.castLE hq j) l)
  have hAB : A₀ * B₀ᵀ = X₀₀ := by ext a b; simp [A₀, B₀, X₀₀, Matrix.mul_apply, baseX_def]
  have hA₀ : IsUnit A₀.det :=
    isUnit_of_mul_isUnit_left (by rw [← Matrix.det_mul, hAB]; exact hX₀₀)
  let invH₀ : TauCeti.MatrixMonoid.CoordinateRing K (Fin h) →ₐ[K] L :=
    MvPolynomial.aeval fun ij : Fin h × Fin h ↦ A₀ ij.1 ij.2
  have hH_unit : IsUnit (invH₀ (Matrix.det (Matrix.mvPolynomialX (Fin h) (Fin h) K))) := by
    change IsUnit (invH₀.toRingHom _)
    rw [RingHom.map_det]
    have hMA : invH₀.toRingHom.mapMatrix (Matrix.mvPolynomialX (Fin h) (Fin h) K) = A₀ := by
      ext i l; simp [invH₀, Matrix.mvPolynomialX]
    rw [hMA]; exact hA₀
  let invH : TauCeti.GeneralLinear.coordinateHopfAlgebra K h →ₐ[K] L :=
    (Algebra.liftAwayAlgHom _ invH₀ hH_unit).comp
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K h).symm.toAlgHom
  Algebra.TensorProduct.lift invS invH (fun _ _ ↦ Commute.all _ _)

private lemma baseSliceFwdBase_baseX (K : Type*) [CommRing K] {p q h : ℕ}
    (hq : h ≤ q) (i : Fin p) (j : Fin q) :
    baseSliceFwdBase K hq (baseX h i j) =
      (if hi : i.1 < h then sliceB j ⟨i.1, hi⟩
        else ∑ m : Fin h, sliceA ⟨i, not_lt.mp hi⟩ m * sliceB j m) ⊗ₜ[K] 1 := by
  let U := TauCeti.GeneralLinear.genericMatrix K h
  have hUU := Matrix.mul_nonsing_inv U (TauCeti.GeneralLinear.isUnit_det_genericMatrix K h)
  rw [baseX_def, map_sum]
  by_cases hi : i.1 < h
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hterm : ∀ l : Fin h, baseSliceFwdBase K hq (baseA i l * baseB j l) =
        ∑ m : Fin h, sliceB j m ⊗ₜ[K] (U ⟨i.1, hi⟩ l * (U⁻¹) l m) := fun l ↦ by
      rw [map_mul, baseA_def, baseB_def]
      simp only [baseSliceFwdBase, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
        dite_eq_left_of_eq_true (eq_true hi), Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul]
      rfl
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hkr : ∀ m : Fin h, (∑ l : Fin h, U ⟨i.1, hi⟩ l * (U⁻¹) l m) =
        if ⟨i.1, hi⟩ = m then 1 else 0 := fun m ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUU ⟨i.1, hi⟩) m
    simp_rw [← TensorProduct.tmul_sum, hkr]
    rw [Fintype.sum_eq_single ⟨i.1, hi⟩ (fun m hm ↦ by simp [Ne.symm hm])]; simp
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    have hterm : ∀ l : Fin h, baseSliceFwdBase K hq (baseA i l * baseB j l) =
        ∑ m : Fin h, ∑ r : Fin h,
          (sliceA ⟨i, not_lt.mp hi⟩ m * sliceB j r) ⊗ₜ[K] (U m l * (U⁻¹) l r) := fun l ↦ by
      rw [map_mul, baseA_def, baseB_def]
      simp only [baseSliceFwdBase, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
        dite_eq_right_of_eq_false (eq_false hi), U]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp_rw [hterm]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    have hkr : ∀ m r : Fin h, (∑ l : Fin h, U m l * (U⁻¹) l r) = if m = r then 1 else 0 :=
      fun m r ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUU m) r
    simp_rw [← TensorProduct.tmul_sum, hkr]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_eq_single m (fun r hr ↦ by simp [Ne.symm hr])]; simp

private lemma baseSliceEquiv_left_inv (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    (baseSliceInvBase K hp hq).comp
        (Algebra.liftAwayAlgHom (baseDeltaPoly K hp hq) (baseSliceFwdBase K hq)
          (isUnit_baseSliceFwdBase_delta K hp hq)) =
      AlgHom.id K (Localization.Away (baseDeltaPoly K hp hq)) := by
  let L := Localization.Away (baseDeltaPoly K hp hq)
  let ι : BaseBPoly K p q h →ₐ[K] L := IsScalarTower.toAlgHom K (BaseBPoly K p q h) L
  let X₀₀ : Matrix (Fin h) (Fin h) L :=
    Matrix.of fun a b ↦ ι (baseX h (Fin.castLE hp a) (Fin.castLE hq b))
  let A₀ : Matrix (Fin h) (Fin h) L := Matrix.of fun i l ↦ ι (baseA (Fin.castLE hp i) l)
  let B₀ : Matrix (Fin h) (Fin h) L := Matrix.of fun j l ↦ ι (baseB (Fin.castLE hq j) l)
  have hAB : A₀ * B₀ᵀ = X₀₀ := by ext a b; simp [A₀, B₀, X₀₀, Matrix.mul_apply, baseX_def]
  have hX₀₀ : IsUnit X₀₀.det := by
    rw [show X₀₀.det = ι (baseDeltaPoly K hp hq) from
      det_baseX_submatrix_eq_baseDeltaPoly hp hq ι.toRingHom]
    exact IsLocalization.Away.algebraMap_isUnit (baseDeltaPoly K hp hq)
  have hA₀ : IsUnit A₀.det :=
    isUnit_of_mul_isUnit_left (by rw [← Matrix.det_mul, hAB]; exact hX₀₀)
  have hB₀T : IsUnit B₀ᵀ.det :=
    isUnit_of_mul_isUnit_right (by rw [← Matrix.det_mul, hAB]; exact hX₀₀)
  have hinvX : X₀₀⁻¹ = B₀ᵀ⁻¹ * A₀⁻¹ := hAB ▸ inv_mul_eq_mul_inv_rev A₀ B₀ᵀ hA₀ hB₀T
  have hinvH_U : ∀ i l : Fin h,
      baseSliceInvBase K hp hq (1 ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h i l) =
        A₀ i l := fun i l ↦ by
    dsimp only [baseSliceInvBase]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, TauCeti.GeneralLinear.genericMatrix_apply, AlgEquiv.symm_apply_apply,
      TauCeti.GeneralLinear.coordinateRingMap_apply, Algebra.liftAwayAlgHom_algebraMap,
      MvPolynomial.aeval_X]
  have hinvH_Uinv : ∀ j l : Fin h,
      baseSliceInvBase K hp hq (1 ⊗ₜ[K] (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ j l) =
        (A₀⁻¹) j l := fun j l ↦ by
    have hmap : ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹).map
        ((baseSliceInvBase K hp hq).comp Algebra.TensorProduct.includeRight) = A₀⁻¹ := by
      rw [TauCeti.GeneralLinear.map_inv_genericMatrix]; congr 1; ext a b; exact hinvH_U a b
    simpa [Matrix.map_apply] using congr_fun (congr_fun hmap j) l
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (baseDeltaPoly K hp hq))
    (RingHom.ext fun f ↦ ?_)
  change baseSliceInvBase K hp hq
      (Algebra.liftAwayAlgHom (baseDeltaPoly K hp hq) (baseSliceFwdBase K hq)
        (isUnit_baseSliceFwdBase_delta K hp hq) (algebraMap _ _ f)) = algebraMap _ _ f
  rw [Algebra.liftAwayAlgHom_algebraMap]
  change (baseSliceInvBase K hp hq).comp (baseSliceFwdBase K hq) f = ι f
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_) f
  rintro (⟨i, l⟩ | ⟨j, l⟩)
  · rw [AlgHom.comp_apply, ← baseA_def]
    rw [baseA_def]
    by_cases hi : i.1 < h
    · simp only [baseSliceFwdBase, MvPolynomial.aeval_X, Sum.elim_inl,
        dite_eq_left_of_eq_true (eq_true hi)]
      rw [← baseA_def]
      simpa [A₀, Fin.castLE] using hinvH_U ⟨i.1, hi⟩ l
    · simp only [baseSliceFwdBase, MvPolynomial.aeval_X, Sum.elim_inl,
        dite_eq_right_of_eq_false (eq_false hi), map_sum]
      have hterm : ∀ m : Fin h,
          baseSliceInvBase K hp hq (sliceA ⟨i, not_lt.mp hi⟩ m ⊗ₜ[K]
            TauCeti.GeneralLinear.genericMatrix K h m l) =
            (∑ j : Fin h, ι (baseX h i (Fin.castLE hq j)) * (X₀₀⁻¹) j m) * A₀ m l := fun m ↦ by
        have hprod : sliceA ⟨i, not_lt.mp hi⟩ m ⊗ₜ[K]
            TauCeti.GeneralLinear.genericMatrix K h m l =
            (sliceA ⟨i, not_lt.mp hi⟩ m ⊗ₜ[K]
              (1 : TauCeti.GeneralLinear.coordinateHopfAlgebra K h)) *
              ((1 : BaseSliceRing K p hq) ⊗ₜ[K]
                TauCeti.GeneralLinear.genericMatrix K h m l) := by simp
        rw [hprod, map_mul, hinvH_U m l]
        congr 1
        dsimp only [baseSliceInvBase]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        simp only [sliceA, Algebra.liftAwayAlgHom_algebraMap, MvPolynomial.aeval_X, Sum.elim_inl,
          X₀₀, ι, IsScalarTower.toAlgHom_apply]; rfl
      simp_rw [hterm]
      have hmul : ∀ m : Fin h,
          (∑ j : Fin h, ι (baseX h i (Fin.castLE hq j)) * (X₀₀⁻¹) j m) * A₀ m l =
            ∑ r : Fin h, ι (baseA i r) * ∑ j : Fin h, (B₀ᵀ r j * (X₀₀⁻¹) j m) * A₀ m l :=
        fun m ↦ by
          simp_rw [baseX_def, map_sum, map_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [B₀, Matrix.transpose_apply, Matrix.of_apply]; ring
      simp_rw [hmul]; rw [Finset.sum_comm]
      have hBX : ∀ r : Fin h,
          (∑ m : Fin h, ∑ j : Fin h, (B₀ᵀ r j * (X₀₀⁻¹) j m) * A₀ m l) =
            if r = l then 1 else 0 := fun r ↦ by
        have hBA : B₀ᵀ * X₀₀⁻¹ * A₀ = 1 := by
          rw [hinvX, ← Matrix.mul_assoc B₀ᵀ B₀ᵀ⁻¹ A₀⁻¹,
            Matrix.mul_nonsing_inv B₀ᵀ hB₀T, Matrix.one_mul, Matrix.nonsing_inv_mul A₀ hA₀]
        have hBA_rl := congr_fun (congr_fun hBA r) l
        simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.one_apply] at hBA_rl
        exact hBA_rl
      simp_rw [← Finset.mul_sum, hBX]
      rw [Fintype.sum_eq_single l (fun r hr ↦ by simp [hr])]
      simp [baseA_def]
  · rw [AlgHom.comp_apply, ← baseB_def]
    rw [baseB_def]
    simp only [baseSliceFwdBase, MvPolynomial.aeval_X, Sum.elim_inr, map_sum]
    have hterm : ∀ m : Fin h,
        baseSliceInvBase K hp hq (sliceB j m ⊗ₜ[K]
          (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m) =
          ι (baseX h (Fin.castLE hp m) j) * (A₀⁻¹) l m := fun m ↦ by
      have hprod : sliceB j m ⊗ₜ[K] (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m =
          (sliceB j m ⊗ₜ[K] (1 : TauCeti.GeneralLinear.coordinateHopfAlgebra K h)) *
            ((1 : BaseSliceRing K p hq) ⊗ₜ[K]
              (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m) := by simp
      rw [hprod, map_mul, hinvH_Uinv l m]
      congr 1
      dsimp only [baseSliceInvBase]
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      simp only [sliceB, Algebra.liftAwayAlgHom_algebraMap, MvPolynomial.aeval_X, Sum.elim_inr,
        ι, IsScalarTower.toAlgHom_apply]; rfl
    simp_rw [hterm]
    have hexp : ∀ m : Fin h, ι (baseX h (Fin.castLE hp m) j) * (A₀⁻¹) l m =
        ∑ r : Fin h, ι (baseB j r) * ((A₀⁻¹) l m * A₀ m r) := fun m ↦ by
      simp_rw [baseX_def, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [A₀, Matrix.of_apply]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hAA : ∀ r : Fin h, (∑ m : Fin h, (A₀⁻¹) l m * A₀ m r) = if l = r then 1 else 0 :=
      fun r ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congr_fun (congr_fun (Matrix.nonsing_inv_mul A₀ hA₀) l) r
    simp_rw [← Finset.mul_sum, hAA]
    rw [Fintype.sum_eq_single l (fun r hr ↦ by simp [Ne.symm hr])]
    simp [baseB_def]

private lemma baseSliceEquiv_right_inv (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    (Algebra.liftAwayAlgHom (baseDeltaPoly K hp hq) (baseSliceFwdBase K hq)
          (isUnit_baseSliceFwdBase_delta K hp hq)).comp (baseSliceInvBase K hp hq) =
      AlgHom.id K (BaseSliceRing K p hq ⊗[K] TauCeti.GeneralLinear.coordinateHopfAlgebra K h) := by
  let S := BaseSliceRing K p hq
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let fwd : Localization.Away (baseDeltaPoly K hp hq) →ₐ[K] S ⊗[K] H₀ :=
    Algebra.liftAwayAlgHom (baseDeltaPoly K hp hq) (baseSliceFwdBase K hq)
      (isUnit_baseSliceFwdBase_delta K hp hq)
  let B₀_S : Matrix (Fin h) (Fin h) S := Matrix.of fun j m ↦ sliceB (Fin.castLE hq j) m
  have hB₀S : IsUnit B₀_Sᵀ.det := by
    rw [Matrix.det_transpose]
    change IsUnit (Matrix.det ((algebraMap (MvPolynomial (BaseSliceVar p q h) K) S).mapMatrix
      (Matrix.of fun j l : Fin h ↦ MvPolynomial.X (Sum.inr (Fin.castLE hq j, l)))))
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit (baseSliceDet K p hq)
  let L := Localization.Away (baseDeltaPoly K hp hq)
  let ι : BaseBPoly K p q h →ₐ[K] L := IsScalarTower.toAlgHom K (BaseBPoly K p q h) L
  let X₀₀ : Matrix (Fin h) (Fin h) L :=
    Matrix.of fun a b ↦ ι (baseX h (Fin.castLE hp a) (Fin.castLE hq b))
  have hX₀₀ : IsUnit X₀₀.det := by
    rw [show X₀₀.det = ι (baseDeltaPoly K hp hq) from
      det_baseX_submatrix_eq_baseDeltaPoly hp hq ι.toRingHom]
    exact IsLocalization.Away.algebraMap_isUnit (baseDeltaPoly K hp hq)
  have hfwd_X : ∀ i j, fwd (ι (baseX h i j)) =
      (if hi : i.1 < h then sliceB j ⟨i.1, hi⟩
        else ∑ m : Fin h, sliceA ⟨i, not_lt.mp hi⟩ m * sliceB j m) ⊗ₜ[K] 1 := fun i j ↦ by
    change fwd (algebraMap _ _ (baseX h i j)) = _
    rw [Algebra.liftAwayAlgHom_algebraMap]; exact baseSliceFwdBase_baseX K hq i j
  have hfwd_X₀₀ : fwd.toRingHom.mapMatrix X₀₀ =
      (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] H₀).toRingHom.mapMatrix B₀_Sᵀ := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, X₀₀, Matrix.of_apply, hfwd_X, Fin.val_castLE,
      dite_eq_left_of_eq_true (eq_true a.2), Algebra.TensorProduct.includeLeft_apply,
      Matrix.transpose_apply, B₀_S]
  have hfwd_X₀₀_inv : fwd.toRingHom.mapMatrix X₀₀⁻¹ =
      (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] H₀).toRingHom.mapMatrix (B₀_Sᵀ⁻¹) := by
    rw [mapMatrix_nonsing_inv fwd.toRingHom X₀₀ hX₀₀, hfwd_X₀₀,
      ← mapMatrix_nonsing_inv _ B₀_Sᵀ hB₀S]
  apply Algebra.TensorProduct.ext
  · apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (baseSliceDet K p hq))
      (RingHom.ext fun f ↦ ?_)
    let ιS := IsScalarTower.toAlgHom K (MvPolynomial (BaseSliceVar p q h) K) S
    let lhs : MvPolynomial (BaseSliceVar p q h) K →ₐ[K] S ⊗[K] H₀ :=
      (fwd.comp ((baseSliceInvBase K hp hq).comp Algebra.TensorProduct.includeLeft)).comp ιS
    let rhs : MvPolynomial (BaseSliceVar p q h) K →ₐ[K] S ⊗[K] H₀ :=
      (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] H₀).comp ιS
    change lhs f = rhs f
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_) f
    rintro (⟨⟨⟨i, hi_p⟩, hi⟩, m⟩ | ⟨j, m⟩)
    · have hi' : ¬ i < h := not_lt.mpr hi
      have hterm : baseSliceInvBase K hp hq (sliceA ⟨⟨i, hi_p⟩, hi⟩ m ⊗ₜ[K] 1) =
          ∑ r : Fin h, ι (baseX h ⟨i, hi_p⟩ (Fin.castLE hq r)) * (X₀₀⁻¹) r m := by
        dsimp only [baseSliceInvBase]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        simp [sliceA, Algebra.liftAwayAlgHom_algebraMap]; rfl
      change fwd (baseSliceInvBase K hp hq (sliceA ⟨⟨i, hi_p⟩, hi⟩ m ⊗ₜ[K] 1)) =
        sliceA ⟨⟨i, hi_p⟩, hi⟩ m ⊗ₜ[K] 1
      rw [hterm, map_sum]
      have hsub : ∀ r : Fin h, fwd (ι (baseX h ⟨i, hi_p⟩ (Fin.castLE hq r)) * (X₀₀⁻¹) r m) =
          ∑ s : Fin h, (sliceA ⟨⟨i, hi_p⟩, hi⟩ s * (B₀_Sᵀ s r * (B₀_Sᵀ⁻¹) r m)) ⊗ₜ[K] 1 :=
        fun r ↦ by
          have hinv_r := congr_fun (congr_fun hfwd_X₀₀_inv r) m
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply] at hinv_r
          rw [map_mul, hfwd_X, dite_eq_right_of_eq_false (eq_false hi'), hinv_r,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, Finset.sum_mul, TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun s _ ↦ congrArg (· ⊗ₜ[K] (1 : H₀)) ?_
          simp only [B₀_S, Matrix.transpose_apply, Matrix.of_apply, mul_assoc]
      simp_rw [hsub]; rw [Finset.sum_comm]
      have hBB : ∀ s : Fin h, (∑ r : Fin h, B₀_Sᵀ s r * (B₀_Sᵀ⁻¹) r m) = if s = m then 1 else 0 :=
        fun s ↦ by
          simpa [Matrix.mul_apply, Matrix.one_apply] using
            congr_fun (congr_fun (Matrix.mul_nonsing_inv B₀_Sᵀ hB₀S) s) m
      have hsum : ∀ s : Fin h,
          (∑ r : Fin h, (sliceA ⟨⟨i, hi_p⟩, hi⟩ s * (B₀_Sᵀ s r * (B₀_Sᵀ⁻¹) r m)) ⊗ₜ[K]
            (1 : H₀)) =
            (sliceA ⟨⟨i, hi_p⟩, hi⟩ s * (if s = m then 1 else 0)) ⊗ₜ[K] (1 : H₀) := fun s ↦ by
        rw [← TensorProduct.sum_tmul, ← Finset.mul_sum, hBB s]
      simp_rw [hsum]
      rw [Fintype.sum_eq_single m (fun s hs ↦ by simp [hs])]
      simp [sliceA]
    · have hterm : baseSliceInvBase K hp hq (sliceB j m ⊗ₜ[K] 1) =
          ι (baseX h (Fin.castLE hp m) j) := by
        dsimp only [baseSliceInvBase]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        simp [sliceB, Algebra.liftAwayAlgHom_algebraMap]; rfl
      change fwd (baseSliceInvBase K hp hq (sliceB j m ⊗ₜ[K] 1)) = sliceB j m ⊗ₜ[K] 1
      rw [hterm, hfwd_X]
      simp only [Fin.val_castLE, dite_eq_left_of_eq_true (eq_true m.2)]
  · apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext K h; intro i l
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      ← TauCeti.GeneralLinear.genericMatrix_apply]
    change fwd (baseSliceInvBase K hp hq
        (1 ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h i l)) =
      1 ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h i l
    have hinv : baseSliceInvBase K hp hq (1 ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h i l) =
        ι (baseA (Fin.castLE hp i) l) := by
      dsimp only [baseSliceInvBase]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, TauCeti.GeneralLinear.genericMatrix_apply,
        AlgEquiv.symm_apply_apply, TauCeti.GeneralLinear.coordinateRingMap_apply,
        Algebra.liftAwayAlgHom_algebraMap, MvPolynomial.aeval_X]
      rfl
    rw [hinv]
    change fwd (algebraMap _ _ (baseA (Fin.castLE hp i) l)) = _
    rw [Algebra.liftAwayAlgHom_algebraMap]
    simp [baseSliceFwdBase, baseA_def, i.2]

/-- Classical localized slice isomorphism $B^K_{\Delta_0} \simeq_K K[H] \otimes_K K[\mathrm{GL}_h]$
over any commutative ring $K$ for $h \le p, q$. -/
noncomputable def baseSliceEquiv (K : Type*) [CommRing K] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    Localization.Away (baseDeltaPoly K hp hq) ≃ₐ[K]
      BaseSliceRing K p hq ⊗[K] TauCeti.GeneralLinear.coordinateHopfAlgebra K h :=
  AlgEquiv.ofAlgHom
    (Algebra.liftAwayAlgHom (baseDeltaPoly K hp hq) (baseSliceFwdBase K hq)
      (isUnit_baseSliceFwdBase_delta K hp hq))
    (baseSliceInvBase K hp hq)
    (baseSliceEquiv_right_inv K hp hq)
    (baseSliceEquiv_left_inv K hp hq)

private lemma comul_genericMatrix_inv_entry (K : Type*) [CommRing K] (h : ℕ) (l s : Fin h) :
    Bialgebra.comulAlgHom K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)
        ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l s) =
      ∑ m : Fin h, (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ m s ⊗ₜ[K]
        (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m := by
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let U := TauCeti.GeneralLinear.genericMatrix K h; let Δ := Bialgebra.comulAlgHom K H₀
  have hdet := TauCeti.GeneralLinear.isUnit_det_genericMatrix K h
  let ιL : H₀ →ₐ[K] H₀ ⊗[K] H₀ := Algebra.TensorProduct.includeLeft
  let ιR : H₀ →ₐ[K] H₀ ⊗[K] H₀ := Algebra.TensorProduct.includeRight
  let V₁ := (U⁻¹).map ιL; let V₂ := (U⁻¹).map ιR
  have hV₁U₁ : V₁ * U.map ιL = 1 := by
    change ιL.toRingHom.mapMatrix U⁻¹ * ιL.toRingHom.mapMatrix U = 1
    rw [← map_mul, Matrix.nonsing_inv_mul U hdet, map_one]
  have hV₂U₂ : V₂ * U.map ιR = 1 := by
    change ιR.toRingHom.mapMatrix U⁻¹ * ιR.toRingHom.mapMatrix U = 1
    rw [← map_mul, Matrix.nonsing_inv_mul U hdet, map_one]
  have hΔUU : U.map Δ * (U⁻¹).map Δ = 1 := by
    change Δ.toRingHom.mapMatrix U * Δ.toRingHom.mapMatrix U⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv U hdet, map_one]
  have hinvΔ : (U⁻¹).map Δ = V₂ * V₁ := calc
    (U⁻¹).map Δ = ((V₂ * V₁) * (U.map ιL * U.map ιR)) * (U⁻¹).map Δ := by
        rw [Matrix.mul_assoc V₂ V₁, ← Matrix.mul_assoc V₁, hV₁U₁, Matrix.one_mul, hV₂U₂,
          Matrix.one_mul]
    _ = (V₂ * V₁) * (U.map Δ * (U⁻¹).map Δ) := by
        rw [← TauCeti.GeneralLinear.map_comul_genericMatrix K h, Matrix.mul_assoc]
    _ = V₂ * V₁ := by rw [hΔUU, Matrix.mul_one]
  simpa only [Matrix.map_apply, Matrix.mul_apply, V₂, V₁, ιL, ιR,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using congr_fun (congr_fun hinvΔ l) s

theorem baseSliceEquiv_equivariant (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
    let : TauCeti.ComoduleAlgebra K H₀ (Localization.Away (baseDeltaPoly K hp hq)) :=
      localizationAwayComoduleAlgebra (baseDeltaPoly_mem_coinvariants K hp hq)
    (Algebra.TensorProduct.map (baseSliceEquiv K hp hq).toAlgHom (.id K H₀)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom K H₀ (Localization.Away (baseDeltaPoly K hp hq))) =
      ((Algebra.TensorProduct.assoc K K K (BaseSliceRing K p hq) H₀ H₀).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (.id K (BaseSliceRing K p hq))
          (Bialgebra.comulAlgHom K H₀))).comp (baseSliceEquiv K hp hq).toAlgHom := by
  dsimp only
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let _ : TauCeti.ComoduleAlgebra K H₀ (Localization.Away (baseDeltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra (baseDeltaPoly_mem_coinvariants K hp hq)
  rw [coactAlgHom_localizationAway_eq]
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (baseDeltaPoly K hp hq))
    (RingHom.ext fun f ↦ ?_)
  change ((Algebra.TensorProduct.map (baseSliceEquiv K hp hq).toAlgHom (.id K H₀)).comp
      ((localizationAwayCoactHom (baseDeltaPoly_mem_coinvariants K hp hq)).comp
        (IsScalarTower.toAlgHom K (BaseBPoly K p q h) _))) f =
    ((((Algebra.TensorProduct.assoc K K K (BaseSliceRing K p hq) H₀ H₀).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (.id K (BaseSliceRing K p hq))
          (Bialgebra.comulAlgHom K H₀))).comp
        (baseSliceEquiv K hp hq).toAlgHom).comp
      (IsScalarTower.toAlgHom K (BaseBPoly K p q h) _)) f
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_) f
  rintro (⟨i, l⟩ | ⟨j, l⟩)
  · rw [← baseA_def]
    simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      localizationAwayCoactHom_algebraMap, coactAlgHom_baseBPoly_eq, AlgEquiv.coe_toAlgHom]
    have hca : baseBPolyCoactHom K p q h (baseA i l) =
        ∑ m : Fin h, baseA i m ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h m l :=
      baseBPolyCoactHom_baseA K i l
    change (Algebra.TensorProduct.map (baseSliceEquiv K hp hq).toAlgHom (.id K H₀))
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K _ _) (.id K H₀)
          (baseBPolyCoactHom K p q h (baseA i l))) = _
    have hfwdA : ∀ x : Fin p, ∀ m : Fin h,
        baseSliceEquiv K hp hq (algebraMap (BaseBPoly K p q h) _ (baseA x m)) =
          if hx : x.1 < h then 1 ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h ⟨x.1, hx⟩ m
          else ∑ r : Fin h, sliceA ⟨x, not_lt.mp hx⟩ r ⊗ₜ[K]
            TauCeti.GeneralLinear.genericMatrix K h r m := fun x m ↦ by
      dsimp only [baseSliceEquiv]
      rw [AlgEquiv.ofAlgHom_apply, Algebra.liftAwayAlgHom_algebraMap]
      simp [baseSliceFwdBase, baseA_def]
    rw [hca, map_sum, map_sum, hfwdA i l]
    simp_rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply,
      AlgEquiv.coe_toAlgHom, hfwdA i]
    by_cases hi : i.1 < h
    · simp only [dite_eq_left_of_eq_true (eq_true hi), Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      have hcomul :=
        congr_fun (congr_fun (TauCeti.GeneralLinear.map_comul_genericMatrix K h) ⟨i.1, hi⟩) l
      simp only [Matrix.map_apply, Matrix.mul_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one] at hcomul
      rw [hcomul]
      simp only [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.assoc_symm_tmul]
    · simp only [dite_eq_right_of_eq_false (eq_false hi), TensorProduct.sum_tmul, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hcomul :=
        congr_fun (congr_fun (TauCeti.GeneralLinear.map_comul_genericMatrix K h) r) l
      simp only [Matrix.map_apply, Matrix.mul_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one] at hcomul
      rw [hcomul]
      simp only [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.assoc_symm_tmul]
  · rw [← baseB_def]
    simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      localizationAwayCoactHom_algebraMap, coactAlgHom_baseBPoly_eq, AlgEquiv.coe_toAlgHom]
    have hcb : baseBPolyCoactHom K p q h (baseB j l) =
        ∑ m : Fin h, baseB j m ⊗ₜ[K] (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m :=
      baseBPolyCoactHom_baseB K j l
    change (Algebra.TensorProduct.map (baseSliceEquiv K hp hq).toAlgHom (.id K H₀))
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K _ _) (.id K H₀)
          (baseBPolyCoactHom K p q h (baseB j l))) = _
    have hfwdB : ∀ m : Fin h,
        baseSliceEquiv K hp hq (algebraMap (BaseBPoly K p q h) _ (baseB j m)) =
          ∑ r : Fin h, sliceB j r ⊗ₜ[K]
            (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ m r := fun m ↦ by
      dsimp only [baseSliceEquiv]
      rw [AlgEquiv.ofAlgHom_apply, Algebra.liftAwayAlgHom_algebraMap]
      simp [baseSliceFwdBase, baseB_def]
    rw [hcb, map_sum, map_sum, hfwdB l]
    simp_rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply,
      AlgEquiv.coe_toAlgHom, hfwdB]
    simp only [TensorProduct.sum_tmul, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comul_genericMatrix_inv_entry]
    simp only [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.assoc_symm_tmul]

end SliceIsomorphism

/-! ### 3. Localized coinvariant characterization and quotient slice isomorphism -/

section SliceCoinvariants

private lemma det_baseXC_eq_baseDeltaC {K : Type*} [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    Matrix.det (Matrix.of fun a b : Fin h ↦
        (⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b),
          baseX_mem_baseCSubalgebra K h _ _⟩ : baseCSubalgebra K p q h)) =
      ⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩ := by
  apply Subtype.ext
  change (baseCSubalgebra K p q h).val.toRingHom (Matrix.det _) = baseDeltaPoly K hp hq
  rw [RingHom.map_det, baseDeltaPoly_eq_baseQHom K hp hq, Matrix.mvPolynomialMinor_eq_det_submatrix]
  change Matrix.det (Matrix.of fun a b : Fin h ↦ baseX h (Fin.castLE hp a) (Fin.castLE hq b)) =
    (baseQHom K p q h).toRingHom (Matrix.det _)
  rw [RingHom.map_det]; congr 1; ext a b; simp [Matrix.mvPolynomialX]

private noncomputable def baseSliceToLocC (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    BaseSliceRing K p hq →ₐ[K] Localization.Away
      (⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩ :
        baseCSubalgebra K p q h) :=
  let δC : baseCSubalgebra K p q h :=
    ⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩
  let LC := Localization.Away δC
  let ιC : baseCSubalgebra K p q h →ₐ[K] LC := IsScalarTower.toAlgHom K _ LC
  let X₀₀_C : Matrix (Fin h) (Fin h) LC := Matrix.of fun a b ↦
    ιC ⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b), baseX_mem_baseCSubalgebra K h _ _⟩
  have hX₀₀_C : IsUnit X₀₀_C.det := by
    have hdet : X₀₀_C.det = ιC δC := by
      have hsub : Matrix.det (Matrix.of fun a b : Fin h ↦
          (⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b),
            baseX_mem_baseCSubalgebra K h _ _⟩ : baseCSubalgebra K p q h)) = δC :=
        det_baseXC_eq_baseDeltaC hp hq
      have hmap : X₀₀_C.det = ιC.toRingHom (Matrix.det (Matrix.of fun a b : Fin h ↦
          (⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b),
            baseX_mem_baseCSubalgebra K h _ _⟩ : baseCSubalgebra K p q h))) := by
        rw [RingHom.map_det]; rfl
      exact hmap.trans (congrArg ιC hsub)
    rw [hdet]; exact IsLocalization.Away.algebraMap_isUnit δC
  let φ₀ : MvPolynomial (BaseSliceVar p q h) K →ₐ[K] LC :=
    MvPolynomial.aeval (Sum.elim
      (fun im : {i : Fin p // h ≤ i.1} × Fin h ↦
        ∑ j : Fin h, ιC ⟨baseX h im.1.1 (Fin.castLE hq j), baseX_mem_baseCSubalgebra K h _ _⟩ *
          (X₀₀_C⁻¹) j im.2)
      (fun jm : Fin q × Fin h ↦
        ιC ⟨baseX h (Fin.castLE hp jm.2) jm.1, baseX_mem_baseCSubalgebra K h _ _⟩))
  Algebra.liftAwayAlgHom (baseSliceDet K p hq) φ₀ <| by
    change IsUnit (φ₀.toRingHom (Matrix.det _))
    rw [RingHom.map_det]
    have hM : φ₀.toRingHom.mapMatrix
        (Matrix.of fun j l : Fin h ↦ MvPolynomial.X (Sum.inr (Fin.castLE hq j, l))) = X₀₀_Cᵀ := by
      ext j l; simp [φ₀, X₀₀_C]
    rw [hM, Matrix.det_transpose]; exact hX₀₀_C

private lemma awaySubalgebraMap_comp_baseSliceToLocC (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    (awaySubalgebraMap (baseCSubalgebra K p q h)
        (baseDeltaPoly_mem_baseCSubalgebra K hp hq)).comp (baseSliceToLocC K hp hq) =
      (baseSliceEquiv K hp hq).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft := by
  let δC : baseCSubalgebra K p q h :=
    ⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩
  let LC := Localization.Away δC
  let ιC : baseCSubalgebra K p q h →ₐ[K] LC := IsScalarTower.toAlgHom K _ LC
  let j₀ := awaySubalgebraMap (baseCSubalgebra K p q h)
    (baseDeltaPoly_mem_baseCSubalgebra K hp hq)
  let X₀₀_C : Matrix (Fin h) (Fin h) LC := Matrix.of fun a b ↦
    ιC ⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b), baseX_mem_baseCSubalgebra K h _ _⟩
  have hX₀₀_C : IsUnit X₀₀_C.det := by
    have hdet : X₀₀_C.det = ιC δC := by
      have hsub : Matrix.det (Matrix.of fun a b : Fin h ↦
          (⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b),
            baseX_mem_baseCSubalgebra K h _ _⟩ : baseCSubalgebra K p q h)) = δC :=
        det_baseXC_eq_baseDeltaC hp hq
      have hmap : X₀₀_C.det = ιC.toRingHom (Matrix.det (Matrix.of fun a b : Fin h ↦
          (⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b),
            baseX_mem_baseCSubalgebra K h _ _⟩ : baseCSubalgebra K p q h))) := by
        rw [RingHom.map_det]; rfl
      exact hmap.trans (congrArg ιC hsub)
    rw [hdet]; exact IsLocalization.Away.algebraMap_isUnit δC
  have hX_L : j₀.toRingHom.mapMatrix X₀₀_C =
      Matrix.of fun a b ↦ algebraMap (BaseBPoly K p q h) _
        (baseX h (Fin.castLE hp a) (Fin.castLE hq b)) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, X₀₀_C, Matrix.of_apply, ιC, IsScalarTower.toAlgHom_apply, j₀]
    exact awaySubalgebraMap_algebraMap (baseCSubalgebra K p q h)
      (baseDeltaPoly_mem_baseCSubalgebra K hp hq)
      ⟨baseX h (Fin.castLE hp a) (Fin.castLE hq b), baseX_mem_baseCSubalgebra K h _ _⟩
  have hX_inv : j₀.toRingHom.mapMatrix (X₀₀_C⁻¹) =
      (Matrix.of fun a b ↦ algebraMap (BaseBPoly K p q h) _
        (baseX h (Fin.castLE hp a) (Fin.castLE hq b)))⁻¹ := by
    rw [mapMatrix_nonsing_inv j₀.toRingHom X₀₀_C hX₀₀_C, hX_L]
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (baseSliceDet K p hq))
    (RingHom.ext fun f ↦ ?_)
  let ιS := IsScalarTower.toAlgHom K (MvPolynomial (BaseSliceVar p q h) K) (BaseSliceRing K p hq)
  let lhs : MvPolynomial (BaseSliceVar p q h) K →ₐ[K]
      Localization.Away (baseDeltaPoly K hp hq) :=
    (j₀.comp (baseSliceToLocC K hp hq)).comp ιS
  let rhs : MvPolynomial (BaseSliceVar p q h) K →ₐ[K]
      Localization.Away (baseDeltaPoly K hp hq) :=
    ((baseSliceEquiv K hp hq).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft).comp ιS
  change lhs f = rhs f
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_) f
  rintro (⟨⟨i, hi⟩, m⟩ | ⟨j, m⟩)
  · simp only [lhs, rhs, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeLeft_apply, ιS, IsScalarTower.toAlgHom_apply]
    dsimp only [baseSliceToLocC, baseSliceEquiv]
    rw [AlgEquiv.ofAlgHom_symm_apply, Algebra.liftAwayAlgHom_algebraMap]
    simp only [MvPolynomial.aeval_X, Sum.elim_inl, map_sum, map_mul, baseSliceInvBase,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, Algebra.liftAwayAlgHom_algebraMap]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_inv := congr_fun (congr_fun hX_inv r) m
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hr_inv
    have h1 : j₀ (ιC ⟨baseX h i (Fin.castLE hq r), baseX_mem_baseCSubalgebra K h _ _⟩) =
        IsScalarTower.toAlgHom K (BaseBPoly K p q h) _ (baseX h i (Fin.castLE hq r)) := by
      simp only [ιC, IsScalarTower.toAlgHom_apply, j₀]
      exact awaySubalgebraMap_algebraMap (baseCSubalgebra K p q h)
        (baseDeltaPoly_mem_baseCSubalgebra K hp hq) _
    rw [h1, hr_inv]; rfl
  · simp only [lhs, rhs, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeLeft_apply, ιS, IsScalarTower.toAlgHom_apply]
    dsimp only [baseSliceToLocC, baseSliceEquiv]
    rw [AlgEquiv.ofAlgHom_symm_apply, Algebra.liftAwayAlgHom_algebraMap]
    simp only [MvPolynomial.aeval_X, Sum.elim_inr, baseSliceInvBase,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, Algebra.liftAwayAlgHom_algebraMap]
    simp only [IsScalarTower.toAlgHom_apply, j₀]
    exact awaySubalgebraMap_algebraMap (baseCSubalgebra K p q h)
      (baseDeltaPoly_mem_baseCSubalgebra K hp hq) _

/-- Coinvariant characterization on `Localization.Away (baseDeltaPoly K hp hq)` over any
commutative ring $K$: $(B^K_{\Delta_0})^{\mathrm{co}\,\mathrm{GL}_h} = C^K_{\Delta_0}$. -/
theorem coinvariants_localizationAway_baseDeltaPoly_eq_range (K : Type*) [CommRing K]
    {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
    let hs := baseDeltaPoly_mem_coinvariants K hp hq
    let : TauCeti.ComoduleAlgebra K H₀ (Localization.Away (baseDeltaPoly K hp hq)) :=
      localizationAwayComoduleAlgebra hs
    TauCeti.ComoduleAlgebra.coinvariants K H₀ (Localization.Away (baseDeltaPoly K hp hq)) =
      (awaySubalgebraMap (baseCSubalgebra K p q h)
        (baseDeltaPoly_mem_baseCSubalgebra K hp hq)).range := by
  dsimp only
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let hs := baseDeltaPoly_mem_coinvariants K hp hq
  let _ : TauCeti.ComoduleAlgebra K H₀ (Localization.Away (baseDeltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra hs
  have hco : TauCeti.ComoduleAlgebra.coinvariants K H₀ (Localization.Away (baseDeltaPoly K hp hq)) =
      ((baseSliceEquiv K hp hq).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft).range :=
    coinvariants_eq_range_of_tensor_coaction (baseSliceEquiv K hp hq)
      (baseSliceEquiv_equivariant K hp hq)
  rw [hco]
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    have hs_eq := DFunLike.congr_fun (awaySubalgebraMap_comp_baseSliceToLocC K hp hq) s
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeLeft_apply] at hs_eq
    change (baseSliceEquiv K hp hq).symm (s ⊗ₜ[K] 1) ∈ _
    rw [← hs_eq]
    exact ⟨baseSliceToLocC K hp hq s, rfl⟩
  · rw [← hco]
    exact awaySubalgebraMap_range_le_coinvariants (baseCSubalgebra_le_coinvariants K p q h)
      (baseDeltaPoly_mem_baseCSubalgebra K hp hq)

/-- Injectivity of `awaySubalgebraMap C hs` for any subalgebra $C$ of an integral domain $A$
and nonzero $s \in C$. -/
theorem injective_awaySubalgebraMap {K A : Type*} [CommRing K] [CommRing A] [IsDomain A]
    [Algebra K A] (C : Subalgebra K A) {s : A} (hs : s ∈ C) (hs0 : s ≠ 0) :
    Function.Injective (awaySubalgebraMap C hs) := by
  intro x y hxy
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub] at hxy
  obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj (Submonoid.powers (⟨s, hs⟩ : C)) (x - y)
  obtain ⟨n, hn⟩ := t.2; dsimp only at hct; rw [← hn] at hct
  have hc0 : c.1 = 0 := by
    have hz : algebraMap A (Localization.Away s) c.1 = 0 := by
      have h1 := congr_arg (awaySubalgebraMap C hs) hct
      rw [map_mul, hxy, zero_mul, awaySubalgebraMap_algebraMap] at h1
      exact h1.symm
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s)
      (Localization.Away s) c.1).mp hz
    obtain ⟨k, hk⟩ := m.2; rw [← hk] at hm
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero k hs0)
  have hce : c = 0 := Subtype.ext hc0
  rw [hce, map_zero] at hct
  have hunit : IsUnit (algebraMap C (Localization.Away (⟨s, hs⟩ : C)) (⟨s, hs⟩ ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (⟨s, hs⟩ : C))
      (⟨s, hs⟩ : C)).pow n
  exact hunit.mul_left_eq_zero.mp hct

private noncomputable def baseSliceQuotFwd (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    Localization.Away
        (⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩ :
          baseCSubalgebra K p q h) →ₐ[K] BaseSliceRing K p hq :=
  let j₀ := awaySubalgebraMap (baseCSubalgebra K p q h) (baseDeltaPoly_mem_baseCSubalgebra K hp hq)
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let πS : BaseSliceRing K p hq ⊗[K] H₀ →ₐ[K] BaseSliceRing K p hq :=
    Algebra.TensorProduct.lift (.id K _) ((Algebra.ofId K _).comp (Bialgebra.counitAlgHom K H₀))
      (fun _ _ ↦ Commute.all _ _)
  πS.comp ((baseSliceEquiv K hp hq).toAlgHom.comp j₀)

private lemma baseSliceQuotFwd_includeLeft (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q)
    (x : Localization.Away
      (⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩ :
        baseCSubalgebra K p q h)) :
    (Algebra.TensorProduct.includeLeft :
        BaseSliceRing K p hq →ₐ[K]
          BaseSliceRing K p hq ⊗[K] TauCeti.GeneralLinear.coordinateHopfAlgebra K h)
        (baseSliceQuotFwd K hp hq x) =
      baseSliceEquiv K hp hq
        (awaySubalgebraMap (baseCSubalgebra K p q h)
          (baseDeltaPoly_mem_baseCSubalgebra K hp hq) x) := by
  let j₀ := awaySubalgebraMap (baseCSubalgebra K p q h) (baseDeltaPoly_mem_baseCSubalgebra K hp hq)
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let hs := baseDeltaPoly_mem_coinvariants K hp hq
  let _ : TauCeti.ComoduleAlgebra K H₀ (Localization.Away (baseDeltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra hs
  let πS : BaseSliceRing K p hq ⊗[K] H₀ →ₐ[K] BaseSliceRing K p hq :=
    Algebra.TensorProduct.lift (.id K _) ((Algebra.ofId K _).comp (Bialgebra.counitAlgHom K H₀))
      (fun _ _ ↦ Commute.all _ _)
  have hx_mem : j₀ x ∈ TauCeti.ComoduleAlgebra.coinvariants K H₀
      (Localization.Away (baseDeltaPoly K hp hq)) := by
    rw [coinvariants_localizationAway_baseDeltaPoly_eq_range]; exact ⟨x, rfl⟩
  rw [coinvariants_eq_range_of_tensor_coaction (baseSliceEquiv K hp hq)
    (baseSliceEquiv_equivariant K hp hq)] at hx_mem
  rcases hx_mem with ⟨s, hs_eq⟩
  have hes : baseSliceEquiv K hp hq (j₀ x) = s ⊗ₜ[K] 1 := by
    rw [← hs_eq]; exact (baseSliceEquiv K hp hq).apply_symm_apply _
  have hπ : πS (s ⊗ₜ[K] 1) = s := by simp [πS]
  have hfwd : baseSliceQuotFwd K hp hq x = s := by
    change πS (baseSliceEquiv K hp hq (j₀ x)) = s
    rw [hes, hπ]
  rw [hfwd, hes, Algebra.TensorProduct.includeLeft_apply]

private lemma baseSliceQuotEquiv_right_inv (K : Type*) [CommRing K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    (baseSliceQuotFwd K hp hq).comp (baseSliceToLocC K hp hq) =
      AlgHom.id K (BaseSliceRing K p hq) := by
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let ιL : BaseSliceRing K p hq →ₐ[K] BaseSliceRing K p hq ⊗[K] H₀ :=
    Algebra.TensorProduct.includeLeft
  let πS : BaseSliceRing K p hq ⊗[K] H₀ →ₐ[K] BaseSliceRing K p hq :=
    Algebra.TensorProduct.lift (.id K _) ((Algebra.ofId K _).comp (Bialgebra.counitAlgHom K H₀))
      (fun _ _ ↦ Commute.all _ _)
  apply AlgHom.ext; intro s
  have h1 := DFunLike.congr_fun (awaySubalgebraMap_comp_baseSliceToLocC K hp hq) s
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.includeLeft_apply] at h1
  have h2 : ιL (baseSliceQuotFwd K hp hq (baseSliceToLocC K hp hq s)) = ιL s := by
    rw [show ιL (baseSliceQuotFwd K hp hq (baseSliceToLocC K hp hq s)) =
        baseSliceEquiv K hp hq _ from baseSliceQuotFwd_includeLeft K hp hq _,
      h1, (baseSliceEquiv K hp hq).apply_symm_apply]
    rfl
  simpa only [AlgHom.comp_apply, ιL, Algebra.TensorProduct.includeLeft_apply, πS,
    Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one] using congr_arg πS h2

private lemma baseSliceQuotEquiv_left_inv (K : Type*) [CommRing K] [IsDomain K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    (baseSliceToLocC K hp hq).comp (baseSliceQuotFwd K hp hq) = AlgHom.id K _ := by
  let j₀ := awaySubalgebraMap (baseCSubalgebra K p q h) (baseDeltaPoly_mem_baseCSubalgebra K hp hq)
  apply AlgHom.ext; intro x
  apply injective_awaySubalgebraMap (baseCSubalgebra K p q h)
    (baseDeltaPoly_mem_baseCSubalgebra K hp hq) (baseDeltaPoly_ne_zero K hp hq)
  change j₀ (baseSliceToLocC K hp hq (baseSliceQuotFwd K hp hq x)) = j₀ x
  have h1 := DFunLike.congr_fun (awaySubalgebraMap_comp_baseSliceToLocC K hp hq)
    (baseSliceQuotFwd K hp hq x)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
  rw [h1, baseSliceQuotFwd_includeLeft K hp hq x]
  exact (baseSliceEquiv K hp hq).symm_apply_apply (j₀ x)

/-- Quotient localized slice isomorphism $(C^K)_{\Delta_0} \simeq_K K[H]$ over any integral
domain $K$ for $h \le p, q$. -/
noncomputable def baseSliceQuotEquiv (K : Type*) [CommRing K] [IsDomain K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) :
    Localization.Away
        (⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩ :
          baseCSubalgebra K p q h) ≃ₐ[K] BaseSliceRing K p hq :=
  AlgEquiv.ofAlgHom (baseSliceQuotFwd K hp hq) (baseSliceToLocC K hp hq)
    (baseSliceQuotEquiv_right_inv K hp hq) (baseSliceQuotEquiv_left_inv K hp hq)

theorem baseSliceEquiv_awaySubalgebraMap (K : Type*) [CommRing K] [IsDomain K] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q)
    (x : Localization.Away
      (⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩ :
        baseCSubalgebra K p q h)) :
    baseSliceEquiv K hp hq (awaySubalgebraMap (baseCSubalgebra K p q h)
        (baseDeltaPoly_mem_baseCSubalgebra K hp hq) x) =
      baseSliceQuotEquiv K hp hq x ⊗ₜ[K] 1 := by
  rw [← baseSliceQuotFwd_includeLeft K hp hq x, Algebra.TensorProduct.includeLeft_apply]
  dsimp only [baseSliceQuotEquiv]
  rw [AlgEquiv.ofAlgHom_apply]

end SliceCoinvariants

end Papers.arxiv_2108_06864

end
