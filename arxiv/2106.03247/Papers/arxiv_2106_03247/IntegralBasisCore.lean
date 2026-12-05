module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03247.PrimeQuotientBasis

/-!
# Integral Weil Bases: Criterion and Structural Closure Laws

Core structural theory for Section 4 of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil
Representations* (`arXiv:2106.03247`):
- `HasIntegralWeilBasis`: existence of a `ℂ`-basis of `A → ℂ` on which every `weilRep hA M`
  (`M : Mp2Z`) acts with `IsIntegral ℤ` matrix entries.
- `hasIntegralWeilBasis_of_mpS_mpT`, `hasIntegralWeilBasis_iff_mpS_mpT`: reduction to `mpS` and
  `mpT` via finite-order inverses (`mpS ^ 8 = 1` and `weilRep hA mpT ^ (2 * Nat.card A) = 1`).
- `Isometry.hasIntegralWeilBasis_iff`, `hasIntegralWeilBasis_of_subsingleton`,
  `HasIntegralWeilBasis.prod`, `HasIntegralWeilBasis.pi`: functoriality, orthogonal sums, and
  finite orthogonal products.
- `hasIntegralWeilBasis_of_isSelfDual`: integral monomial basis for modules admitting a self-dual
  subgroup (via Theorem 2.4 `weilRep_selfDual_quasiIsotropic`).
- `hasIntegralWeilBasis_of_isIsotropic_prime_step`: inductive lift from `J⊥/J` via `arrowOp` and
  complementation by `vecBHJPerpBasis` (Remark 3.11).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped TensorProduct

universe u v

/-! ## `HasIntegralWeilBasis` and Generator Reduction -/

section DefinitionAndGenerators

/-- Existence of an algebraic-integer basis for the Weil representation `weilRep hA` of `Mp2Z`:
a `ℂ`-basis `b` of `A → ℂ` on which every `weilRep hA M` acts with `IsIntegral ℤ` coefficients. -/
def HasIntegralWeilBasis (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) : Prop :=
  ∃ b : Module.Basis (Fin (Nat.card A)) ℂ (A → ℂ),
    ∀ (M : Mp2Z) (i j : Fin (Nat.card A)), IsIntegral ℤ (b.repr (weilRep hA M (b j)) i)

/-- Promote any finite `ℂ`-basis of `A → ℂ` with integral `weilRep` matrices to
`HasIntegralWeilBasis`. -/
theorem hasIntegralWeilBasis_of_any_finBasis {A : FiniteQuadraticModule.{u}}
    {hA : A.IsNondegenerate} {ι : Type*} [Finite ι] (b : Module.Basis ι ℂ (A → ℂ))
    (hb : ∀ (M : Mp2Z) (i j : ι), IsIntegral ℤ (b.repr (weilRep hA M (b j)) i)) :
    HasIntegralWeilBasis A hA := by
  classical
  cases nonempty_fintype ι
  have hcard : Fintype.card ι = Nat.card A := by
    rw [← A.finrank_fun_eq_natCard, Module.finrank_eq_card_basis b]
  let e : ι ≃ Fin (Nat.card A) := Fintype.equivFinOfCardEq hcard
  refine ⟨b.reindex e, fun M i j ↦ ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
  exact hb M (e.symm i) (e.symm j)

private lemma isIntegral_sum {ι R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (s : Finset ι) (f : ι → S) (hf : ∀ i ∈ s, IsIntegral R (f i)) :
    IsIntegral R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isIntegral_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isIntegral_repr_comp {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Finite ι]
    (b : Module.Basis ι ℂ V) {f g : V →ₗ[ℂ] V}
    (hf : ∀ i j, IsIntegral ℤ (b.repr (f (b j)) i))
    (hg : ∀ i j, IsIntegral ℤ (b.repr (g (b j)) i)) (i j : ι) :
    IsIntegral ℤ (b.repr ((f ∘ₗ g) (b j)) i) := by
  cases nonempty_fintype ι
  rw [LinearMap.comp_apply, ← b.sum_repr (g (b j)), map_sum, ← b.coord_apply, map_sum]
  simp_rw [map_smul, b.coord_apply, smul_eq_mul]
  exact isIntegral_sum _ _ fun k _ ↦ (hg k j).mul (hf i k)

private lemma isIntegral_repr_id {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (i j : ι) :
    IsIntegral ℤ (b.repr ((LinearMap.id : V →ₗ[ℂ] V) (b j)) i) := by
  classical
  rw [LinearMap.id_apply, b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact isIntegral_one
  · exact isIntegral_zero

private lemma isIntegral_repr_pow {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Finite ι]
    (b : Module.Basis ι ℂ V) {f : V →ₗ[ℂ] V}
    (hf : ∀ i j, IsIntegral ℤ (b.repr (f (b j)) i)) :
    ∀ k : ℕ, ∀ i j : ι, IsIntegral ℤ (b.repr ((f ^ k) (b j)) i)
  | 0, i, j => isIntegral_repr_id b i j
  | k + 1, i, j => by
    rw [pow_succ', Module.End.mul_eq_comp]
    exact isIntegral_repr_comp b hf (isIntegral_repr_pow b hf k) i j

/-- Every `weilRep hA mpT` has order dividing `2 * Nat.card A`. -/
theorem weilRep_mpT_pow_two_mul_natCard {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    weilRep hA mpT ^ (2 * Nat.card A) = 1 := by
  cases nonempty_fintype A
  have h2N : ∀ γ : A, (2 * Nat.card A : ℕ) • A.quadratic γ = 0 := fun γ ↦ by
    have h2q : (2 : ℕ) • A.quadratic γ = A.toFiniteBilinearModule.pairing γ γ := by
      rw [← QuadraticMap.polar_self, A.polar_eq_pairing]
    rw [mul_nsmul, h2q, ← FiniteBilinearModule.pairing_nsmul_left, card_nsmul_eq_zero',
      FiniteBilinearModule.pairing_zero_left]
  have hpowE : ∀ γ : A, (weilRep hA mpT ^ (2 * Nat.card A)) (A.weilE γ) = A.weilE γ := fun γ ↦ by
    have hp : weilRep hA mpT ^ (2 * Nat.card A) =
        weilRep hA (mpT ^ ((2 * Nat.card A : ℕ) : ℤ)) := by
      rw [zpow_natCast, map_pow]
    rw [hp, weilRep_weilE_mpT_zpow, natCast_zsmul, h2N γ, AddChar.map_zero_eq_one, one_smul]
  ext f x
  rw [fun_eq_sum_weilE A f, map_sum]
  simp_rw [map_smul, hpowE]
  rfl

/-- It suffices to exhibit a finite basis of `A → ℂ` on which `weilRep hA mpS` and `weilRep hA mpT`
have algebraic-integer matrix entries. -/
theorem hasIntegralWeilBasis_of_mpS_mpT {A : FiniteQuadraticModule.{u}} {hA : A.IsNondegenerate}
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℂ (A → ℂ))
    (hS : ∀ i j : ι, IsIntegral ℤ (b.repr (weilRep hA mpS (b j)) i))
    (hT : ∀ i j : ι, IsIntegral ℤ (b.repr (weilRep hA mpT (b j)) i)) :
    HasIntegralWeilBasis A hA := by
  let G : Subgroup Mp2Z :=
    { carrier := {M : Mp2Z |
        (∀ i j : ι, IsIntegral ℤ (b.repr (weilRep hA M (b j)) i)) ∧
        (∀ i j : ι, IsIntegral ℤ (b.repr (weilRep hA M⁻¹ (b j)) i))}
      one_mem' := ⟨fun i j ↦ by simpa using isIntegral_repr_id b i j,
        fun i j ↦ by simpa using isIntegral_repr_id b i j⟩
      mul_mem' {M N} hM hN :=
        ⟨fun i j ↦ by
          rw [map_mul, Module.End.mul_eq_comp]
          exact isIntegral_repr_comp b hM.1 hN.1 i j,
         fun i j ↦ by
          rw [mul_inv_rev, map_mul, Module.End.mul_eq_comp]
          exact isIntegral_repr_comp b hN.2 hM.2 i j⟩
      inv_mem' {M} hM := ⟨hM.2, by simpa only [inv_inv] using hM.1⟩ }
  have hS_inv : weilRep hA mpS⁻¹ = weilRep hA mpS ^ 7 := by
    have hmul : weilRep hA mpS * weilRep hA mpS ^ 7 = 1 := by
      rw [← pow_succ', ← map_pow, mpS_pow_eight, map_one]
    calc weilRep hA mpS⁻¹ = weilRep hA mpS⁻¹ * 1 := (mul_one _).symm
      _ = weilRep hA mpS⁻¹ * (weilRep hA mpS * weilRep hA mpS ^ 7) := by rw [hmul]
      _ = (weilRep hA mpS⁻¹ * weilRep hA mpS) * weilRep hA mpS ^ 7 := (mul_assoc _ _ _).symm
      _ = weilRep hA mpS ^ 7 := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]
  have hT_inv : weilRep hA mpT⁻¹ = weilRep hA mpT ^ (2 * Nat.card A - 1) := by
    have hpos : 1 ≤ 2 * Nat.card A := by have := Nat.card_pos (α := A); omega
    have hmul : weilRep hA mpT * weilRep hA mpT ^ (2 * Nat.card A - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hpos, weilRep_mpT_pow_two_mul_natCard]
    calc weilRep hA mpT⁻¹ = weilRep hA mpT⁻¹ * 1 := (mul_one _).symm
      _ = weilRep hA mpT⁻¹ * (weilRep hA mpT * weilRep hA mpT ^ (2 * Nat.card A - 1)) := by
          rw [hmul]
      _ = (weilRep hA mpT⁻¹ * weilRep hA mpT) * weilRep hA mpT ^ (2 * Nat.card A - 1) :=
          (mul_assoc _ _ _).symm
      _ = weilRep hA mpT ^ (2 * Nat.card A - 1) := by
          rw [← map_mul, inv_mul_cancel, map_one, one_mul]
  have hcl : Subgroup.closure ({mpS, mpT} : Set Mp2Z) ≤ G := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨hS, fun i j ↦ by rw [hS_inv]; exact isIntegral_repr_pow b hS 7 i j⟩
    · exact ⟨hT, fun i j ↦ by rw [hT_inv]; exact isIntegral_repr_pow b hT _ i j⟩
  have htop : ∀ M : Mp2Z, M ∈ G := fun M ↦ hcl (closure_mpS_mpT ▸ Subgroup.mem_top M)
  exact hasIntegralWeilBasis_of_any_finBasis b fun M i j ↦ (htop M).1 i j

/-- Characterization of `HasIntegralWeilBasis` on `mpS` and `mpT`. -/
theorem hasIntegralWeilBasis_iff_mpS_mpT (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) :
    HasIntegralWeilBasis A hA ↔
      ∃ b : Module.Basis (Fin (Nat.card A)) ℂ (A → ℂ),
        (∀ i j, IsIntegral ℤ (b.repr (weilRep hA mpS (b j)) i)) ∧
        (∀ i j, IsIntegral ℤ (b.repr (weilRep hA mpT (b j)) i)) :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb mpS, hb mpT⟩, fun ⟨b, hS, hT⟩ ↦ hasIntegralWeilBasis_of_mpS_mpT b hS hT⟩

end DefinitionAndGenerators

/-! ## Functoriality, Subsingleton Base, and Orthogonal Products -/

section FunctorialityAndProducts

/-- Quadratic isometries preserve and reflect `HasIntegralWeilBasis`. -/
theorem Isometry.hasIntegralWeilBasis_iff {A : FiniteQuadraticModule.{u}}
    {B : FiniteQuadraticModule.{v}} (hA : A.IsNondegenerate) (e : Isometry A B) :
    HasIntegralWeilBasis A hA ↔ HasIntegralWeilBasis B (e.isNondegenerate hA) := by
  let hB := e.isNondegenerate hA
  let φ := isometryLinearEquiv e
  constructor
  · rintro ⟨b, hb⟩
    refine hasIntegralWeilBasis_of_any_finBasis (b.map φ) fun M i j ↦ ?_
    have hcomm := DFunLike.congr_fun (weilRep_comp_isometryLinearEquiv hA e M) (b j)
    change weilRep hB M (φ (b j)) = φ (weilRep hA M (b j)) at hcomm
    rw [Module.Basis.map_apply, hcomm, b.map_repr]
    simpa [LinearEquiv.symm_apply_apply] using hb M i j
  · rintro ⟨b, hb⟩
    refine hasIntegralWeilBasis_of_any_finBasis (b.map φ.symm) fun M i j ↦ ?_
    have hcomm := DFunLike.congr_fun (weilRep_comp_isometryLinearEquiv hA e M) (φ.symm (b j))
    change weilRep hB M (φ (φ.symm (b j))) = φ (weilRep hA M (φ.symm (b j))) at hcomm
    rw [LinearEquiv.apply_symm_apply] at hcomm
    have hinv : weilRep hA M (φ.symm (b j)) = φ.symm (weilRep hB M (b j)) := by
      rw [hcomm, LinearEquiv.symm_apply_apply]
    rw [Module.Basis.map_apply, hinv, b.map_repr]
    simpa using hb M i j

/-- Every subsingleton nondegenerate finite quadratic module admits an integral Weil basis. -/
theorem hasIntegralWeilBasis_of_subsingleton (A : FiniteQuadraticModule.{u}) [Subsingleton A]
    (hA : A.IsNondegenerate) : HasIntegralWeilBasis A hA := by
  classical
  cases nonempty_fintype A
  let b : Module.Basis A ℂ (A → ℂ) := A.weilBasis
  refine hasIntegralWeilBasis_of_mpS_mpT b (fun i j ↦ ?_) (fun i j ↦ ?_)
  · have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [weilBasis_apply, weilRep_weilE_mpS, Nat.card_unique, Nat.cast_one, Real.sqrt_one,
      ofReal_one, inv_one, mul_one,
      Finset.sum_eq_single i (fun k _ hk ↦ absurd (Subsingleton.elim k i) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      smul_smul, ← AddChar.map_add_eq_mul, ← weilBasis_apply, map_smul, b.repr_self,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact isIntegral_expCircle _
  · rw [weilBasis_apply, weilRep_weilE_mpT, ← weilBasis_apply, map_smul, b.repr_self,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; exact isIntegral_expCircle _
    · rw [mul_zero]; exact isIntegral_zero

/-- Closure of `HasIntegralWeilBasis` under orthogonal direct sums `A.prod B`. -/
theorem HasIntegralWeilBasis.prod {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    {hA : A.IsNondegenerate} {hB : B.IsNondegenerate}
    (hIA : HasIntegralWeilBasis A hA) (hIB : HasIntegralWeilBasis B hB) :
    HasIntegralWeilBasis (A.prod B) ((A.isNondegenerate_prod B).mpr ⟨hA, hB⟩) := by
  obtain ⟨b₁, hb₁⟩ := hIA
  obtain ⟨b₂, hb₂⟩ := hIB
  let e : (A → ℂ) ⊗[ℂ] (B → ℂ) ≃ₗ[ℂ] (A.prod B → ℂ) := prodTensorEquiv A B
  let b : Module.Basis (Fin (Nat.card A) × Fin (Nat.card B)) ℂ (A.prod B → ℂ) :=
    (b₁.tensorProduct b₂).map e
  let hAB := (A.isNondegenerate_prod B).mpr ⟨hA, hB⟩
  refine hasIntegralWeilBasis_of_any_finBasis b fun M i j ↦ ?_
  have hM : weilRep hAB M (b j) = e (weilRep hA M (b₁ j.1) ⊗ₜ[ℂ] weilRep hB M (b₂ j.2)) := by
    have hcomm := DFunLike.congr_fun (weilRep_prod_intertwine hA hB M) (b₁ j.1 ⊗ₜ[ℂ] b₂ j.2)
    change weilRep hAB M (e (b₁ j.1 ⊗ₜ[ℂ] b₂ j.2)) =
        e (weilRep hA M (b₁ j.1) ⊗ₜ[ℂ] weilRep hB M (b₂ j.2)) at hcomm
    dsimp only [b]
    rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply]
    exact hcomm
  have h1 : weilRep hA M (b₁ j.1) = ∑ k₁, (b₁.repr (weilRep hA M (b₁ j.1)) k₁) • b₁ k₁ :=
    (b₁.sum_repr _).symm
  have h2 : weilRep hB M (b₂ j.2) = ∑ k₂, (b₂.repr (weilRep hB M (b₂ j.2)) k₂) • b₂ k₂ :=
    (b₂.sum_repr _).symm
  rw [hM, h1, h2, TensorProduct.sum_tmul, ← b.coord_apply]
  simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, map_sum, map_smul]
  simp_rw [show ∀ k₁ k₂, e (b₁ k₁ ⊗ₜ[ℂ] b₂ k₂) = b (k₁, k₂) from fun k₁ k₂ ↦ by
    dsimp only [b]; rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply],
    b.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
  refine isIntegral_sum _ _ fun k₁ _ ↦ isIntegral_sum _ _ fun k₂ _ ↦ ?_
  split_ifs with h
  · rw [mul_one]; exact (hb₁ M k₁ j.1).mul (hb₂ M k₂ j.2)
  · rw [mul_zero]; exact isIntegral_zero

/-- Closure of `HasIntegralWeilBasis` under finite indexed orthogonal products `pi F`. -/
theorem HasIntegralWeilBasis.pi {n : ℕ} (F : Fin n → FiniteQuadraticModule.{u})
    (hF : ∀ i, (F i).IsNondegenerate) (hI : ∀ i, HasIntegralWeilBasis (F i) (hF i)) :
    HasIntegralWeilBasis (FiniteQuadraticModule.pi F)
      ((FiniteQuadraticModule.isNondegenerate_pi_iff F).mpr hF) := by
  induction n with
  | zero => exact hasIntegralWeilBasis_of_subsingleton _ _
  | succ n ih =>
    let Ftail : Fin n → FiniteQuadraticModule.{u} := fun i ↦ F i.succ
    let hFtail : ∀ i, (Ftail i).IsNondegenerate := fun i ↦ hF i.succ
    have hItail : HasIntegralWeilBasis (FiniteQuadraticModule.pi Ftail)
        ((FiniteQuadraticModule.isNondegenerate_pi_iff Ftail).mpr hFtail) :=
      ih Ftail hFtail (fun i ↦ hI i.succ)
    have hProd : HasIntegralWeilBasis ((F 0).prod (FiniteQuadraticModule.pi Ftail))
        ((((F 0).isNondegenerate_prod (FiniteQuadraticModule.pi Ftail)).mpr
          ⟨hF 0, (FiniteQuadraticModule.isNondegenerate_pi_iff Ftail).mpr hFtail⟩)) :=
      (hI 0).prod hItail
    let e : Isometry ((F 0).prod (FiniteQuadraticModule.pi Ftail))
        (FiniteQuadraticModule.pi F) :=
      { toLinearEquiv :=
          { toFun := fun ⟨x, y⟩ ↦ Fin.cons (α := fun i ↦ (F i : Type u)) x y
            map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
              ext i; refine Fin.cases rfl (fun j ↦ rfl) i
            map_smul' := fun r ⟨x, y⟩ ↦ by
              ext i; refine Fin.cases rfl (fun j ↦ rfl) i
            invFun := fun z ↦ (z 0, fun j ↦ z j.succ)
            left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (funext fun j ↦ rfl)
            right_inv := fun z ↦ by ext i; refine Fin.cases rfl (fun j ↦ rfl) i }
        map_app' := fun ⟨x, y⟩ ↦ by
          change (FiniteQuadraticModule.pi F).quadratic
              (Fin.cons (α := fun i ↦ (F i : Type u)) x y) =
            (F 0).quadratic x + (FiniteQuadraticModule.pi Ftail).quadratic y
          rw [pi_quadratic, pi_quadratic, Fin.sum_univ_succ]
          rfl }
    exact (Isometry.hasIntegralWeilBasis_iff _ e).mp hProd

end FunctorialityAndProducts

/-! ## Self-Dual Subgroup and Prime-Quotient Inductive Step -/

section SelfDualAndInductiveStep

/-- Any nondegenerate finite quadratic module possessing a self-dual subgroup `H = H⊥` admits
an integral Weil basis (via `basisVecH` and Theorem 2.4 `weilRep_selfDual_quasiIsotropic`). -/
theorem hasIntegralWeilBasis_of_isSelfDual {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hSelf : IsSelfDual A H) :
    HasIntegralWeilBasis A hA := by
  classical
  cases nonempty_fintype ((A ⧸ HPerp A H) × (A ⧸ H))
  let b := basisVecH hA H (Quotient.out : A ⧸ HPerp A H → A) Quotient.out_eq
    (Quotient.out : A ⧸ H → A) Quotient.out_eq
  have hgen (M : Mp2Z) (hchar : IsIntegral ℤ (qisoChar A M))
      (j : (A ⧸ HPerp A H) × (A ⧸ H)) :
      ∃ ζ : ℂ, ∃ k, IsIntegral ℤ ζ ∧ weilRep hA M (b j) = ζ • b k := by
    have hact := weilRep_selfDual_quasiIsotropic hA hSelf
      (sub_self (xiH hA hSelf.isQuasiIsotropic) ▸ H.zero_mem) M
      (Quotient.out j.1, Quotient.out j.2)
    set u := twistAct (xiH hA hSelf.isQuasiIsotropic) M (Quotient.out j.1, Quotient.out j.2)
    let q₁ : A ⧸ HPerp A H := QuotientAddGroup.mk u.1
    let q₂ : A ⧸ H := QuotientAddGroup.mk u.2
    have hu₁ : u.1 - Quotient.out q₁ ∈ HPerp A H := by
      rw [← neg_mem_iff, neg_sub]
      exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq q₁)
    have hu₂ : u.2 - Quotient.out q₂ ∈ H := by
      rw [← neg_mem_iff, neg_sub]
      exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq q₂)
    have hvec : vecH A H u.1 u.2 =
        expCircle (-A.toFiniteBilinearModule.pairing (u.2 - Quotient.out q₂)
          (Quotient.out q₁)) • b (q₁, q₂) := by
      rw [basisVecH_apply, vecH_eq_of_sub_mem_orthogonalComplement hu₁,
        show u.2 = Quotient.out q₂ + (u.2 - Quotient.out q₂) by abel,
        vecH_add_mem _ _ hu₂, add_sub_cancel_left]
    rw [basisVecH_apply, hact, hvec, smul_smul]
    exact ⟨_, (q₁, q₂), (hchar.mul (isIntegral_expCircle _)).mul (isIntegral_expCircle _), rfl⟩
  have hcol (M : Mp2Z) (hchar : IsIntegral ℤ (qisoChar A M))
      (i j : (A ⧸ HPerp A H) × (A ⧸ H)) :
      IsIntegral ℤ (b.repr (weilRep hA M (b j)) i) := by
    obtain ⟨ζ, k, hζ, hk⟩ := hgen M hchar j
    rw [hk, map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs
    · simpa using hζ
    · simpa using isIntegral_zero
  refine hasIntegralWeilBasis_of_mpS_mpT b
    (hcol mpS (by rw [qisoChar_mpS]; exact isIntegral_expCircle _))
    (hcol mpT (by rw [qisoChar_mpT]; exact isIntegral_one))

private lemma arrowOp_repr_integral {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {J : AddSubgroup A} (hJ_iso : A.IsIsotropic J) {ι₂ : Type*}
    (bQ : Module.Basis (Fin (Nat.card (A.orthogonalQuotient J hJ_iso))) ℂ
      (A.orthogonalQuotient J hJ_iso → ℂ))
    (b : Module.Basis (Fin (Nat.card (A.orthogonalQuotient J hJ_iso)) ⊕ ι₂) ℂ (A → ℂ))
    (hbL : ∀ k, arrowOp A hJ_iso (bQ k) = b (Sum.inl k)) (M : Mp2Z)
    (hbQ : ∀ i j, IsIntegral ℤ
      (bQ.repr (weilRep (hA.isNondegenerate_orthogonalQuotient A hJ_iso) M (bQ j)) i))
    (x : Fin (Nat.card (A.orthogonalQuotient J hJ_iso)) ⊕ ι₂)
    (j : Fin (Nat.card (A.orthogonalQuotient J hJ_iso))) :
    IsIntegral ℤ (b.repr (weilRep hA M (b (Sum.inl j))) x) := by
  classical
  let hQ := hA.isNondegenerate_orthogonalQuotient A hJ_iso
  rw [← hbL j]
  have hcomm := DFunLike.congr_fun (weilRep_comp_arrowOp hA hJ_iso M) (bQ j)
  change weilRep hA M (arrowOp A hJ_iso (bQ j)) =
    arrowOp A hJ_iso (weilRep hQ M (bQ j)) at hcomm
  rw [hcomm, ← bQ.sum_repr (weilRep hQ M (bQ j)), map_sum]
  simp_rw [map_smul, hbL]
  rw [← b.coord_apply, map_sum]
  refine isIntegral_sum _ _ fun k _ ↦ ?_
  rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs
  · rw [mul_one]; exact hbQ k j
  · rw [mul_zero]; exact isIntegral_zero

/-- Prime-exponent inductive step: if `J ≤ H` is isotropic of prime order `p`, `H` is
quasi-isotropic with `∀ x ∈ H⊥, p • x ∈ H`, and `J⊥/J` admits an integral Weil basis, then `A`
admits an integral Weil basis. Uses `arrowOp` on `↑_J ℂ[J⊥/J]` and unconditional monomiality of
`mpS` and `mpT` on `vecBHJPerpBasis` (`weilRep_mpS/mpT_vecBHJPerpBasis_monomial`). -/
theorem hasIntegralWeilBasis_of_isIsotropic_prime_step {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    (hQ_int : HasIntegralWeilBasis (A.orthogonalQuotient J hJ_iso)
      (hA.isNondegenerate_orthogonalQuotient A hJ_iso)) :
    HasIntegralWeilBasis A hA := by
  classical
  let Q := A.orthogonalQuotient J hJ_iso
  let hQ := hA.isNondegenerate_orthogonalQuotient A hJ_iso
  obtain ⟨bQ, hbQ⟩ := hQ_int
  cases nonempty_fintype Q
  cases nonempty_fintype (VecBHJPerpIdx A H J)
  let b₁ : Fin (Nat.card Q) → (A → ℂ) := fun i ↦ arrowOp A hJ_iso (bQ i)
  let b₂ : VecBHJPerpIdx A H J → (A → ℂ) := vecBHJPerpBasis hA hc hp hJ
  let v : Fin (Nat.card Q) ⊕ VecBHJPerpIdx A H J → (A → ℂ) := Sum.elim b₁ b₂
  have hcompl := isCompl_range_arrowOp_vecBHJPerpSubmodule hA hc hp hJ hJH hJ_iso
  have hinj : Function.Injective (arrowOp A hJ_iso) := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    rw [← Q.weilInner_self_eq_zero_iff, ← weilInner_arrowOp (A := A) hJ_iso φ φ, hφ,
      A.weilInner_zero_left]
  have hli₁ : LinearIndependent ℂ b₁ := bQ.linearIndependent.map' (arrowOp A hJ_iso)
    (LinearMap.ker_eq_bot.mpr hinj)
  have hli₂ : LinearIndependent ℂ b₂ := linearIndependent_vecBHJPerpBasis hA hc hp hJ hJH
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 x
    rw [Fintype.sum_sum_type] at hc0
    let s₁ : A → ℂ := ∑ i : Fin (Nat.card Q), c (Sum.inl i) • b₁ i
    let s₂ : A → ℂ := ∑ j : VecBHJPerpIdx A H J, c (Sum.inr j) • b₂ j
    have hs₁_mem : s₁ ∈ LinearMap.range (arrowOp A hJ_iso) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ⟨bQ i, rfl⟩
    have hs₂_mem : s₂ ∈ vecBHJPerpSubmodule hA hc hp hJ :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hs₁_neg : s₁ = -s₂ := eq_neg_of_add_eq_zero_left hc0
    have hs₁_mem₂ : s₁ ∈ vecBHJPerpSubmodule hA hc hp hJ := by
      rw [hs₁_neg]; exact Submodule.neg_mem _ hs₂_mem
    have hs₁0 : s₁ = 0 := (Submodule.mem_bot ℂ).mp
      (hcompl.disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hs₁_mem, hs₁_mem₂⟩)
    have hs₂0 : s₂ = 0 := by rw [← neg_neg s₂, ← hs₁_neg, hs₁0, neg_zero]
    rcases x with i | j
    · exact Fintype.linearIndependent_iff.mp hli₁ (fun k ↦ c (Sum.inl k)) hs₁0 i
    · exact Fintype.linearIndependent_iff.mp hli₂ (fun k ↦ c (Sum.inr k)) hs₂0 j
  have hcard : Fintype.card (Fin (Nat.card Q) ⊕ VecBHJPerpIdx A H J) =
      Module.finrank ℂ (A → ℂ) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      A.finrank_fun_eq_natCard, add_comm]
    exact card_vecBHJPerpIdx hA hH hp hJ hJH hJ_iso
  let b : Module.Basis (Fin (Nat.card Q) ⊕ VecBHJPerpIdx A H J) ℂ (A → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbL : ∀ k, arrowOp A hJ_iso (bQ k) = b (Sum.inl k) := fun k ↦
    (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) (Sum.inl k)).symm
  have hbR : ∀ k, vecBHJPerpBasis hA hc hp hJ k = b (Sum.inr k) := fun k ↦
    (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) (Sum.inr k)).symm
  refine hasIntegralWeilBasis_of_mpS_mpT b (fun x y ↦ ?_) (fun x y ↦ ?_)
  · rcases y with j | j
    · exact arrowOp_repr_integral hA hJ_iso bQ b hbL mpS (hbQ mpS) x j
    · rw [← hbR j]
      obtain ⟨ζ, k, hζ, _, hk⟩ := weilRep_mpS_vecBHJPerpBasis_monomial hA hc hp hJ hJH hexp j
      rw [hk, hbR k, map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs
      · simpa using hζ
      · simpa using isIntegral_zero
  · rcases y with j | j
    · exact arrowOp_repr_integral hA hJ_iso bQ b hbL mpT (hbQ mpT) x j
    · rw [← hbR j]
      obtain ⟨ζ, k, hζ, _, hk⟩ :=
        weilRep_mpT_vecBHJPerpBasis_monomial hA hc hp hJ hJH hJ_iso hexp j
      rw [hk, hbR k, map_smul, b.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs
      · simpa using hζ
      · simpa using isIntegral_zero

end SelfDualAndInductiveStep

end Papers.arxiv_2106_03247
