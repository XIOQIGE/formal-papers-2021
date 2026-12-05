module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2108_08159.HeisenbergCase
public import Papers.arxiv_2108_08159.ModelMDProperties
public import Papers.arxiv_2108_08159.S545Case

/-!
# Complete Classification of Indecomposable and Decomposable $\mathrm{MD}_{n-1}(n)$-Algebras

This module completes the classification results of Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
*Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory*
(`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), proved under standard Lean axioms:

1. **Classification of indecomposable $\mathrm{MD}_{n-1}(n)$-algebras ($n \ge 4$, Theorem 3.6,
   `\label{main-theorem}`)**:
   - `nonempty_lieEquiv_oddHeisenberg_or_s545`: every indecomposable real
     $\mathrm{MD}_{n-1}(n)$-algebra $L$ with $n \ge 4$ is isomorphic either to the
     odd-dimensional Heisenberg Lie algebra $\mathfrak{h}_{2m+1}$ (`OddHeisenberg ℝ m`,
     $n = 2m + 1$, $m \ge 2$) or to the $5$-dimensional solvable Lie algebra $\mathfrak{s}_{5,45}$
     (`S545 ℝ`, $n = 5$).
   - `isIndecomposable_and_isMDkNAlgebra_sub_one_iff`: bidirectional equivalence combining
     Theorem 3.6 with the model verification in `ModelMDProperties`.
2. **Classification of decomposable $\mathrm{MD}_{n-1}(n)$-algebras (Remark 3.7(2))**:
   - `nonempty_lieEquiv_affReal_prod_real_or_affComplex_prod_real`: every decomposable real
     $\mathrm{MD}_{n-1}(n)$-algebra $L$ is isomorphic either to
     $\mathfrak{aff}(\mathbb{R}) \oplus \mathbb{R}$ ($n = 3$) or to
     $\mathfrak{aff}(\mathbb{C}) \oplus \mathbb{R}$ ($n = 5$).
   - `isDecomposable_and_isMDkNAlgebra_sub_one_iff`: bidirectional equivalence for decomposable
     $\mathrm{MD}_{n-1}(n)$-algebras.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra TauCeti

/-! ### 1. Indecomposable $\mathrm{MD}_{n-1}(n)$-Algebras ($n \ge 4$) -/

section IndecomposableClassification

/-- Every $\mathrm{MD}_{n-1}(n)$-algebra over a field $K$ has odd dimension $n \ge 3$. -/
theorem three_le_and_odd_of_isMDkNAlgebra_sub_one {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {n : ℕ} (hMDn : IsMDkNAlgebra K L (n - 1) n) :
    3 ≤ n ∧ Odd n := by
  obtain ⟨hMDk, -⟩ := (isMDkNAlgebra_iff K L).mp hMDn
  have hpos : 0 < n - 1 := hMDk.2.2.1
  obtain ⟨d, hd⟩ := hMDk.even
  refine ⟨by omega, ⟨d, by omega⟩⟩

/-- **Theorem 3.6 (`\label{main-theorem}`)**: Let $L$ be an indecomposable real
$\mathrm{MD}_{n-1}(n)$-algebra with $n \ge 4$. Then $L$ is isomorphic either to the
$(2m + 1)$-dimensional real Heisenberg Lie algebra $\mathfrak{h}_{2m+1}$ (`OddHeisenberg ℝ m`,
where $n = 2m + 1$ and $m \ge 2$) or to the $5$-dimensional solvable Lie algebra
$\mathfrak{s}_{5,45}$ (`S545 ℝ`, where $n = 5$). -/
theorem nonempty_lieEquiv_oddHeisenberg_or_s545
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (hind : IsIndecomposable ℝ L) (hMDn : IsMDkNAlgebra ℝ L (n - 1) n) (hn4 : 4 ≤ n) :
    (∃ m : ℕ, 2 ≤ m ∧ n = 2 * m + 1 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ OddHeisenberg ℝ m)) ∨
      (n = 5 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ S545 ℝ)) := by
  obtain ⟨hMDk, -⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  by_cases hab1 : IsLieAbelian (derivedSeries ℝ L 1)
  · have hI1_ne : derivedSeries ℝ L 1 ≠ ⊥ :=
      derivedSeries_one_ne_bot_of_not_isLieAbelian hMDk.not_isLieAbelian
    have : IsSolvable L := hMDk.2.1
    have hstep : IsStepSolvable ℝ L 1 :=
      (isStepSolvable_iff ℝ L).mpr ⟨inferInstance, hI1_ne, hab1⟩
    have hm_pos : 0 < Module.finrank ℝ (derivedSeries ℝ L 1) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
        fun hbot ↦ hI1_ne (LieSubmodule.toSubmodule_injective hbot))
    by_cases hm1 : Module.finrank ℝ (derivedSeries ℝ L 1) = 1
    · exact Or.inl
        (nonempty_lieEquiv_oddHeisenberg_of_finrank_derivedSeries_one_eq_one hind hMDn hn4 hm1)
    · exfalso
      exact false_of_isStepSolvable_one_of_finrank_derivedSeries_one_ge_two
        hind hMDn hn4 hstep (by omega)
  · exact Or.inr (nonempty_lieEquiv_s545_of_not_isLieAbelian_derivedSeries_one hind hMDn hn4 hab1)

/-- **Theorem 3.6 (complete bidirectional form)**: For $n \ge 4$, a real Lie algebra $L$ is an
indecomposable $\mathrm{MD}_{n-1}(n)$-algebra if and only if either $n = 2m + 1$ for some $m \ge 2$
and $L \simeq_{\mathbb{R}} \mathfrak{h}_{2m+1}$, or $n = 5$ and
$L \simeq_{\mathbb{R}} \mathfrak{s}_{5,45}$. -/
theorem isIndecomposable_and_isMDkNAlgebra_sub_one_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ} (hn4 : 4 ≤ n) :
    (IsIndecomposable ℝ L ∧ IsMDkNAlgebra ℝ L (n - 1) n) ↔
      (∃ m : ℕ, 2 ≤ m ∧ n = 2 * m + 1 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ OddHeisenberg ℝ m)) ∨
        (n = 5 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ S545 ℝ)) := by
  constructor
  · rintro ⟨hind, hMDn⟩
    exact nonempty_lieEquiv_oddHeisenberg_or_s545 hind hMDn hn4
  · rintro (⟨m, hm2, rfl, ⟨e⟩⟩ | ⟨rfl, ⟨e⟩⟩)
    · have hm1 : 1 ≤ m := by omega
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      exact ⟨(isIndecomposable_lieEquiv_iff e).mpr (isIndecomposable_oddHeisenberg hm1),
        (isMDkNAlgebra_lieEquiv_iff e).mpr (isMDkNAlgebra_oddHeisenberg hm1)⟩
    · exact ⟨(isIndecomposable_lieEquiv_iff e).mpr isIndecomposable_s545,
        (isMDkNAlgebra_lieEquiv_iff e).mpr isMDkNAlgebra_s545⟩

end IndecomposableClassification

/-! ### 2. Decomposable $\mathrm{MD}_{n-1}(n)$-Algebras (Remark 3.7(2)) -/

section DecomposableClassification

private noncomputable def abelianFinrankOneLieEquivOddHeisenbergZero
    {A : Type*} [LieRing A] [LieAlgebra ℝ A] [habA : IsLieAbelian A]
    (hfin : Module.finrank ℝ A = 1) :
    A ≃ₗ⁅ℝ⁆ OddHeisenberg ℝ 0 := by
  have : FiniteDimensional ℝ A := Module.finite_of_finrank_eq_succ hfin
  let bA : Module.Basis (Fin 1) ℝ A :=
    Module.finBasisOfFinrankEq ℝ A hfin
  let b0 : Module.Basis (Fin 1) ℝ (OddHeisenberg ℝ 0) :=
    (OddHeisenberg.basis ℝ 0).reindex (Fintype.equivFinOfCardEq (by simp))
  let e := bA.equiv b0 (Equiv.refl (Fin 1))
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := e.map_smul
      map_lie' := fun {x y} ↦ by
        rw [habA.trivial x y, map_zero]
        ext <;> rfl }

private def lieEquivProdCongr {R A₁ B₁ A₂ B₂ : Type*} [CommRing R]
    [LieRing A₁] [LieAlgebra R A₁] [LieRing B₁] [LieAlgebra R B₁]
    [LieRing A₂] [LieAlgebra R A₂] [LieRing B₂] [LieAlgebra R B₂]
    (e₁ : A₁ ≃ₗ⁅R⁆ B₁) (e₂ : A₂ ≃ₗ⁅R⁆ B₂) : (A₁ × A₂) ≃ₗ⁅R⁆ (B₁ × B₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.left_inv p.1) (e₂.left_inv p.2)
  right_inv q := Prod.ext (e₁.right_inv q.1) (e₂.right_inv q.2)
  map_add' p q := Prod.ext (map_add e₁.toLinearEquiv p.1 q.1) (map_add e₂.toLinearEquiv p.2 q.2)
  map_smul' r p := Prod.ext (map_smul e₁.toLinearEquiv r p.1) (map_smul e₂.toLinearEquiv r p.2)
  map_lie' := fun {p q} ↦ Prod.ext (e₁.map_lie p.1 q.1) (e₂.map_lie p.2 q.2)

/-- **Remark 3.7(2)**: Any decomposable real $\mathrm{MD}_{n-1}(n)$-algebra $L$ is isomorphic
either to $\mathfrak{aff}(\mathbb{R}) \oplus \mathbb{R}$ (with $n = 3$) or to
$\mathfrak{aff}(\mathbb{C}) \oplus \mathbb{R}$ (with $n = 5$). -/
theorem nonempty_lieEquiv_affReal_prod_real_or_affComplex_prod_real
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (hdec : IsDecomposable ℝ L) (hMDn : IsMDkNAlgebra ℝ L (n - 1) n) :
    (n = 3 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ TauCeti.LieAlgebra.AffineLine ℝ × OddHeisenberg ℝ 0)) ∨
      (n = 5 ∧ Nonempty (L ≃ₗ⁅ℝ⁆
        RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) × OddHeisenberg ℝ 0)) := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  obtain ⟨I, A, hIA, -, hMDkI, hntA, hfinA, habA⟩ :=
    isDecomposable_and_isMDkAlgebra_iff.mp ⟨hdec, hMDk⟩
  have hsum : Module.finrank ℝ I + Module.finrank ℝ A = n := by
    rw [← hn]
    exact Submodule.finrank_add_eq_of_isCompl hIA
  have hA_pos : 1 ≤ Module.finrank ℝ A := Module.finrank_pos
  have hI_ge : n - 1 ≤ Module.finrank ℝ I := hMDkI.le_finrank
  have hI_dim : Module.finrank ℝ I = n - 1 := by omega
  have hA_dim : Module.finrank ℝ A = 1 := by omega
  have hSMD_I : IsSMDAlgebra ℝ I := by
    rw [isSMDAlgebra_iff, hI_dim]
    exact ⟨hMDkI.1, hMDkI.2.1, hMDkI.2.2.2.2⟩
  have hI2_dim : Module.finrank ℝ (derivedSeries ℝ I 2) = 0 := by
    have hle := hMDkI.finrank_derivedSeries_two_le
    omega
  have hI2_bot : derivedSeries ℝ I 2 = ⊥ :=
    LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp hI2_dim)
  have hI1_ne : derivedSeries ℝ I 1 ≠ ⊥ :=
    derivedSeries_one_ne_bot_of_not_isLieAbelian hMDkI.not_isLieAbelian
  have hstep_I : IsStepSolvable ℝ I 1 :=
    isStepSolvable_iff_derivedSeries_eq_bot.mpr ⟨hI1_ne, hI2_bot⟩
  let eA : A ≃ₗ⁅ℝ⁆ OddHeisenberg ℝ 0 := abelianFinrankOneLieEquivOddHeisenbergZero hA_dim
  let eProd : L ≃ₗ⁅ℝ⁆ ↥I × ↥A := (prodLieEquivOfIsCompl I A hIA).symm
  rcases nonempty_lieEquiv_affReal_or_affComplex_of_isStepSolvable_one_isSMDAlgebra hSMD_I hstep_I
    with ⟨hdim2, ⟨eI⟩⟩ | ⟨hdim4, ⟨eI⟩⟩
  · refine Or.inl ⟨by omega, ⟨eProd.trans (lieEquivProdCongr eI eA)⟩⟩
  · refine Or.inr ⟨by omega, ⟨eProd.trans (lieEquivProdCongr eI eA)⟩⟩

/-- **Remark 3.7(2) (complete bidirectional form)**: A real Lie algebra $L$ is a decomposable
$\mathrm{MD}_{n-1}(n)$-algebra if and only if either $n = 3$ and
$L \simeq_{\mathbb{R}} \mathfrak{aff}(\mathbb{R}) \oplus \mathbb{R}$, or $n = 5$ and
$L \simeq_{\mathbb{R}} \mathfrak{aff}(\mathbb{C}) \oplus \mathbb{R}$. -/
theorem isDecomposable_and_isMDkNAlgebra_sub_one_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ} :
    (IsDecomposable ℝ L ∧ IsMDkNAlgebra ℝ L (n - 1) n) ↔
      (n = 3 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ TauCeti.LieAlgebra.AffineLine ℝ × OddHeisenberg ℝ 0)) ∨
        (n = 5 ∧ Nonempty (L ≃ₗ⁅ℝ⁆
          RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) × OddHeisenberg ℝ 0)) := by
  constructor
  · rintro ⟨hdec, hMDn⟩
    exact nonempty_lieEquiv_affReal_prod_real_or_affComplex_prod_real hdec hMDn
  · rintro (⟨rfl, ⟨e⟩⟩ | ⟨rfl, ⟨e⟩⟩)
    · obtain ⟨hdec, hMDn⟩ := isDecomposable_and_isMDkNAlgebra_affReal_prod_real
      exact ⟨(isDecomposable_lieEquiv_iff e).mpr hdec, (isMDkNAlgebra_lieEquiv_iff e).mpr hMDn⟩
    · obtain ⟨hdec, hMDn⟩ := isDecomposable_and_isMDkNAlgebra_affComplex_prod_real
      exact ⟨(isDecomposable_lieEquiv_iff e).mpr hdec, (isMDkNAlgebra_lieEquiv_iff e).mpr hMDn⟩

end DecomposableClassification

end Papers.arxiv_2108_08159
