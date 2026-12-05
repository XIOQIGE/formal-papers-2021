module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Feng, Jun Zhao, Liangyun Chen,
   "Conformal $(\si,\t)$-Derivations on Lie conformal superalgebras", arXiv:2105.09292,
   https://arxiv.org/abs/2105.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Conformal
public import PaperLib.Algebra.LieSuperalgebra.ConformalDerivation
public import PaperLib.Algebra.LieSuperalgebra.ConformalEndomorphismBracket
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Core Definitions for Conformal $(\sigma,\tau)$-Derivations

Formalizes Definition 1.7 ($\mathrm{CDer}_G(\mathcal{R})$,
$\mathrm{CDer}_{\sigma,\tau}(\mathcal{R})$, and $\mathrm{CDer}_\sigma(\mathcal{R})$),
the Section 3 interiors ($\mathrm{CDer}_\sigma^+(\mathcal{R})$,
$\mathrm{CDer}_\sigma^-(\mathcal{R})$, $\mathrm{CDer}_G^+(\mathcal{R})$,
$\mathrm{CDer}_G^-(\mathcal{R})$, $\mathrm{CDer}_G^\star(\mathcal{R})$) and Hilbert series
rationality predicate, and the Section 4.2 conformal $(\alpha,\beta,\gamma)$-derivations
$\mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R})$ on a Lie conformal superalgebra $\mathcal{R}$.
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open LieConformalSuperalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

@[expose] public section

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-! ### Conformal $(\sigma,\tau)$-derivations and conformal $G$-derivations (Definition 1.7) -/

/-- Homogeneous conformal `(σ,τ)`-derivation of degree `θ` relative to `K[X]`-linear maps
`σ, τ : R →ₗ[K[X]] R` (used in Proposition 4.12 for scalar-multiple maps such as `-id_R` and
`δ⁻¹ id_R`, which are `K[X]`-linear without generally being Lie conformal automorphisms). -/
def IsConformalLinearSigmaTauDerivationAt (σ τ : R →ₗ[K[X]] R) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) : Prop :=
  d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
    ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
      d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
        bracketRightPoly ℛ (d.evalLambda a) (σ b) +
          Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ (τ a) (d.evalLambda b)

theorem isConformalLinearSigmaTauDerivationAt_iff (σ τ : R →ₗ[K[X]] R) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    IsConformalLinearSigmaTauDerivationAt ℛ σ τ θ d ↔
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
        ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
          d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
            bracketRightPoly ℛ (d.evalLambda a) (σ b) +
              Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ (τ a) (d.evalLambda b) :=
  Iff.rfl

/-- The `K[X]`-submodule `CDer_{σ,τ}(R)_θ` for `K[X]`-linear maps `σ, τ : R →ₗ[K[X]] R`. -/
noncomputable def cderLinearSigmaTauAtSubmodule (σ τ : R →ₗ[K[X]] R) (θ : ZMod 2) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) where
  carrier := {d | IsConformalLinearSigmaTauDerivationAt ℛ σ τ θ d}
  add_mem' {f g} := fun ⟨hf0, hf⟩ ⟨hg0, hg⟩ ↦
    ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).add_mem hf0 hg0, fun i a b ha ↦ by
      ext ⟨m, n⟩
      have h1 := DFunLike.congr_fun (hf b ha) (m, n)
      have h2 := DFunLike.congr_fun (hg b ha) (m, n)
      simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.add_nMap,
        smul_add, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
        ConformalLinearMap.evalLambda_add, bracketRightVarPoly_apply, Finsupp.coe_smul,
        Pi.smul_apply] at h1 h2 ⊢
      rw [h1, h2, add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_add, ← LinearMap.add_apply, ← map_add]
      · rw [← smul_add, ← smul_add, ← map_add]⟩
  zero_mem' := ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).zero_mem, fun i a b _ ↦ by
    ext ⟨m, n⟩
    simp⟩
  smul_mem' p {f} := fun ⟨hf0, hf⟩ ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul]
      exact ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).add_mem hp.1 hq.1, fun i a b ha ↦ by
        ext ⟨m, n⟩
        have h1 := DFunLike.congr_fun (hp.2 b ha) (m, n)
        have h2 := DFunLike.congr_fun (hq.2 b ha) (m, n)
        simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.add_nMap,
          smul_add, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
          ConformalLinearMap.evalLambda_add, bracketRightVarPoly_apply, Finsupp.coe_smul,
          Pi.smul_apply] at h1 h2 ⊢
        rw [h1, h2, add_add_add_comm, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_add, ← LinearMap.add_apply, ← map_add]
        · rw [← smul_add, ← smul_add, ← map_add]⟩
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]
      suffices hX : ∀ r : ℕ,
          IsConformalLinearSigmaTauDerivationAt ℛ σ τ θ ((Polynomial.X ^ r : K[X]) • f) by
        obtain ⟨hr0, hr⟩ := hX k
        rw [← Polynomial.algebraMap_eq, algebraMap_smul K[X] c]
        exact ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).smul_mem c hr0, fun i a b ha ↦ by
          ext ⟨m, n⟩
          have h1 := DFunLike.congr_fun (hr b ha) (m, n)
          simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.smul_nMap,
            Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
            ConformalLinearMap.evalLambda_smul, Finsupp.coe_smul, Pi.smul_apply,
            bracketRightVarPoly_apply, map_smul] at h1 ⊢
          rw [smul_comm (m.factorial : K)⁻¹ c, h1, smul_add,
            smul_comm c (Superalgebra.koszulSign θ i), Finset.smul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [smul_comm c, LinearMap.smul_apply]
          · rw [smul_comm (n.factorial : K)⁻¹ c]⟩
      intro r
      induction r with
      | zero => simpa using ⟨hf0, hf⟩
      | succ r ihr =>
        rw [pow_succ', mul_smul]
        obtain ⟨hr0, hr⟩ := ihr
        refine ⟨IsEvenTranslation.partial_mem_grading hr0, fun i a b ha ↦ ?_⟩
        ext ⟨m, n⟩
        cases m with
        | zero => simp
        | succ m' =>
          have hprev := DFunLike.congr_fun (hr b ha) (m', n)
          simp only [ConformalLinearMap.evalOnConfPolyRight_apply,
            ConformalLinearMap.partial_nMap, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
            smul_neg, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
            ConformalLinearMap.evalLambda_partial, Finsupp.coe_neg, Pi.neg_apply,
            bracketRightVarPoly_apply, Finsupp.coe_smul, Pi.smul_apply, map_neg] at hprev ⊢
          rw [← smul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')), hprev,
            neg_add]
          rw [Finset.sum_range_succ _ (m' + 1), Nat.sub_self, ConfPoly.shiftLambda_zero,
            ConfPoly.shiftLambda_succ, map_zero, neg_zero, LinearMap.zero_apply, smul_zero,
            add_zero]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : m' + 1 - k = (m' - k) + 1 := by omega
          rw [hsub, ConfPoly.shiftLambda_succ, ← smul_neg, LinearMap.neg_apply]

@[simp]
theorem mem_cderLinearSigmaTauAtSubmodule (σ τ : R →ₗ[K[X]] R) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ cderLinearSigmaTauAtSubmodule ℛ σ τ θ ↔
      IsConformalLinearSigmaTauDerivationAt ℛ σ τ θ d :=
  Iff.rfl

/-- Total `K[X]`-submodule `CDer_{σ,τ}(R)` for `K[X]`-linear maps `σ, τ : R →ₗ[K[X]] R`. -/
noncomputable def cderLinearSigmaTauSubmodule (σ τ : R →ₗ[K[X]] R) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderLinearSigmaTauAtSubmodule ℛ σ τ 0 ⊔ cderLinearSigmaTauAtSubmodule ℛ σ τ 1

theorem cderLinearSigmaTauSubmodule_def (σ τ : R →ₗ[K[X]] R) :
    cderLinearSigmaTauSubmodule ℛ σ τ =
      cderLinearSigmaTauAtSubmodule ℛ σ τ 0 ⊔ cderLinearSigmaTauAtSubmodule ℛ σ τ 1 :=
  rfl

/-- Homogeneous conformal `(σ,τ)`-derivation of degree `θ`:
`d ∈ Cend(R)_θ` satisfying
`d_λ([a_μ b]) = [(d_λ(a))_{λ+μ}(σ(b))] + (-1)^{|a||θ|}[(τ(a))_μ(d_λ(b))]`. -/
def IsConformalSigmaTauDerivationAt (σ τ : ConformalAut K ℛ) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) : Prop :=
  d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
    ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
      d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
        bracketRightPoly ℛ (d.evalLambda a) (σ b) +
          Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ (τ a) (d.evalLambda b)

/-- The `K[X]`-submodule `CDer_{σ,τ}(R)_θ` of homogeneous conformal `(σ,τ)`-derivations
of degree `θ`. -/
noncomputable def cderSigmaTauAtSubmodule (σ τ : ConformalAut K ℛ) (θ : ZMod 2) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderLinearSigmaTauAtSubmodule ℛ
    σ.toLinearEquiv.toLinearMap τ.toLinearEquiv.toLinearMap θ

@[simp]
theorem mem_cderSigmaTauAtSubmodule (σ τ : ConformalAut K ℛ) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ cderSigmaTauAtSubmodule ℛ σ τ θ ↔ IsConformalSigmaTauDerivationAt ℛ σ τ θ d :=
  Iff.rfl

/-- Total `K[X]`-submodule `CDer_{σ,τ}(R) = CDer_{σ,τ}(R)_0 ⊕ CDer_{σ,τ}(R)_1`. -/
noncomputable def cderSigmaTauSubmodule (σ τ : ConformalAut K ℛ) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderSigmaTauAtSubmodule ℛ σ τ 0 ⊔ cderSigmaTauAtSubmodule ℛ σ τ 1

theorem cderSigmaTauSubmodule_def (σ τ : ConformalAut K ℛ) :
    cderSigmaTauSubmodule ℛ σ τ =
      cderSigmaTauAtSubmodule ℛ σ τ 0 ⊔ cderSigmaTauAtSubmodule ℛ σ τ 1 :=
  rfl

theorem cderSigmaTauAtSubmodule_eq_linear (σ τ : ConformalAut K ℛ) (θ : ZMod 2) :
    cderSigmaTauAtSubmodule ℛ σ τ θ =
      cderLinearSigmaTauAtSubmodule ℛ
        σ.toLinearEquiv.toLinearMap τ.toLinearEquiv.toLinearMap θ :=
  rfl

theorem cderSigmaTauSubmodule_eq_linear (σ τ : ConformalAut K ℛ) :
    cderSigmaTauSubmodule ℛ σ τ =
      cderLinearSigmaTauSubmodule ℛ
        σ.toLinearEquiv.toLinearMap τ.toLinearEquiv.toLinearMap :=
  rfl

/-- Homogeneous conformal `σ`-derivation of degree `θ`, defined as `CDer_{σ, id_R}(R)_θ`. -/
def IsConformalSigmaDerivationAt (σ : ConformalAut K ℛ) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) : Prop :=
  IsConformalSigmaTauDerivationAt ℛ σ 1 θ d

/-- The `K[X]`-submodule `CDer_σ(R)_θ = CDer_{σ, id_R}(R)_θ`. -/
noncomputable def cderSigmaAtSubmodule (σ : ConformalAut K ℛ) (θ : ZMod 2) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderSigmaTauAtSubmodule ℛ σ 1 θ

/-- Total `K[X]`-submodule `CDer_σ(R) = CDer_{σ, id_R}(R)`. -/
noncomputable def cderSigmaSubmodule (σ : ConformalAut K ℛ) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderSigmaTauSubmodule ℛ σ 1

theorem cderSigmaSubmodule_def (σ : ConformalAut K ℛ) :
    cderSigmaSubmodule ℛ σ = cderSigmaTauSubmodule ℛ σ 1 :=
  rfl

/-- The set `CDer_G(R) = ⋃_{σ,τ ∈ G} CDer_{σ,τ}(R)` of conformal `G`-derivations. -/
def cderGroup (G : Subgroup (ConformalAut K ℛ)) : Set (ConformalLinearMap K ℛ ℛ) :=
  {d | ∃ σ ∈ G, ∃ τ ∈ G, d ∈ cderSigmaTauSubmodule ℛ σ τ}

/-! ### Interiors of conformal $G$-derivations and Hilbert series (Section 3) -/

/-- The `K[X]`-submodule of conformal linear maps commuting with `τ : ConformalAut K ℛ`. -/
noncomputable def commutesWithAutSubmodule (τ : ConformalAut K ℛ) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) where
  carrier := {d | ConformalLinearMap.compAutLeft ℛ τ d = ConformalLinearMap.compAutRight ℛ d τ}
  add_mem' {f g} hfc hgc := by
    ext n a
    simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap,
      ConformalLinearMap.add_nMap, map_add]
    have h1 := ConformalLinearMap.ext_iff.mp hfc n a
    have h2 := ConformalLinearMap.ext_iff.mp hgc n a
    simp only [ConformalLinearMap.compAutLeft_nMap,
      ConformalLinearMap.compAutRight_nMap] at h1 h2
    rw [h1, h2]
  zero_mem' := by
    ext n a
    simp [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap]
  smul_mem' p {f} hfc := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      ext n a
      simp only [add_smul, ConformalLinearMap.compAutLeft_nMap,
        ConformalLinearMap.compAutRight_nMap, ConformalLinearMap.add_nMap, map_add]
      have h1 := ConformalLinearMap.ext_iff.mp hp n a
      have h2 := ConformalLinearMap.ext_iff.mp hq n a
      simp only [ConformalLinearMap.compAutLeft_nMap,
        ConformalLinearMap.compAutRight_nMap] at h1 h2
      rw [h1, h2]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]
      suffices hX : ∀ r : ℕ,
          ConformalLinearMap.compAutLeft ℛ τ ((Polynomial.X ^ r : K[X]) • f) =
            ConformalLinearMap.compAutRight ℛ ((Polynomial.X ^ r : K[X]) • f) τ by
        ext n a
        rw [← Polynomial.algebraMap_eq, algebraMap_smul K[X] c]
        simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap,
          ConformalLinearMap.smul_nMap]
        rw [← algebraMap_smul K[X] c, τ.toLinearEquiv.map_smul, algebraMap_smul K[X] c]
        have h1 := ConformalLinearMap.ext_iff.mp (hX k) n a
        simp only [ConformalLinearMap.compAutLeft_nMap,
          ConformalLinearMap.compAutRight_nMap] at h1
        rw [h1]
      intro r
      induction r with
      | zero => simpa using hfc
      | succ r ihr =>
        rw [pow_succ', mul_smul]
        ext n a
        simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap,
          ConformalLinearMap.partial_nMap]
        split_ifs with hn
        · simp
        · rw [map_neg, ← algebraMap_smul K[X] (n : K), τ.toLinearEquiv.map_smul,
            algebraMap_smul K[X] (n : K)]
          have hstep := ConformalLinearMap.ext_iff.mp ihr (n - 1) a
          simp only [ConformalLinearMap.compAutLeft_nMap,
            ConformalLinearMap.compAutRight_nMap] at hstep
          rw [hstep]

/-- The `K[X]`-submodule `CDer_σ^+(R) = {d ∈ CDer_σ(R) | d_λ σ = σ d_λ}`. -/
noncomputable def cderSigmaPlusSubmodule (σ : ConformalAut K ℛ) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderSigmaSubmodule ℛ σ ⊓ commutesWithAutSubmodule ℛ σ

@[simp]
theorem mem_cderSigmaPlusSubmodule (σ : ConformalAut K ℛ) (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ cderSigmaPlusSubmodule ℛ σ ↔
      d ∈ cderSigmaSubmodule ℛ σ ∧
        ConformalLinearMap.compAutLeft ℛ σ d = ConformalLinearMap.compAutRight ℛ d σ :=
  Iff.rfl

/-- The `K[X]`-submodule `CDer_σ^-(R) = {d ∈ CDer_σ(R) | ∀ τ ∈ G, d_λ τ = τ d_λ}`. -/
noncomputable def cderSigmaMinusSubmodule (G : Subgroup (ConformalAut K ℛ))
    (σ : ConformalAut K ℛ) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderSigmaSubmodule ℛ σ ⊓ ⨅ τ : G, commutesWithAutSubmodule ℛ τ.1

@[simp]
theorem mem_cderSigmaMinusSubmodule (G : Subgroup (ConformalAut K ℛ))
    (σ : ConformalAut K ℛ) (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ cderSigmaMinusSubmodule ℛ G σ ↔
      d ∈ cderSigmaSubmodule ℛ σ ∧
        ∀ τ ∈ G, ConformalLinearMap.compAutLeft ℛ τ d = ConformalLinearMap.compAutRight ℛ d τ := by
  simp [cderSigmaMinusSubmodule, commutesWithAutSubmodule, Submodule.mem_iInf]

/-- Big interior `CDer_G^+(R) = ∑_{σ ∈ G} CDer_σ^+(R)`. -/
noncomputable def cderGroupPlus (G : Subgroup (ConformalAut K ℛ)) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  ⨆ σ : G, cderSigmaPlusSubmodule ℛ σ.1

/-- Small interior `CDer_G^-(R) = ∑_{σ ∈ G} CDer_σ^-(R)`. -/
noncomputable def cderGroupMinus (G : Subgroup (ConformalAut K ℛ)) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  ⨆ σ : G, cderSigmaMinusSubmodule ℛ G σ.1

/-- Interior `CDer_G^⋆(R) = ∑_{σ ∈ G} CDer_σ(R)`. -/
noncomputable def cderGroupStar (G : Subgroup (ConformalAut K ℛ)) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  ⨆ σ : G, cderSigmaSubmodule ℛ σ.1

/-- Rationality predicate for a bilateral formal series `∑_{k ∈ ℤ} c_k t^k` over `ℤ`:
there exist a positive period `l₀ > 0` and a Laurent polynomial `P ∈ ℤ[t, t⁻¹]` such that
`(1 - t^{l₀}) ∑_{k ∈ ℤ} c_k t^k = P(t)` coefficientwise (`c_k - c_{k - l₀} = P.coeff k`). -/
def IsRationalBilateralHilbertSeries (c : ℤ → ℤ) : Prop :=
  ∃ (l₀ : ℕ) (P : LaurentPolynomial ℤ), 0 < l₀ ∧
    ∀ k : ℤ, c k - c (k - (l₀ : ℤ)) = P.coeff k

/-! ### Conformal $(\alpha,\beta,\gamma)$-derivations and generalized derivations (Section 4) -/

/-- Homogeneous conformal `(α,β,γ)`-derivation of degree `θ`:
`d ∈ Cend(R)_θ` satisfying
`α d_λ([a_μ b]) = [(β d_λ(a))_{λ+μ} b] + (-1)^{|a||θ|}[a_μ (γ d_λ(b))]`. -/
def IsConformalAlphaBetaGammaDerivationAt (α β γ : K) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) : Prop :=
  d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
    ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
      α • d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
        β • bracketRightPoly ℛ (d.evalLambda a) b +
          (γ * Superalgebra.koszulSign θ i) • bracketRightVarPoly ℛ a (d.evalLambda b)

/-- The `K[X]`-submodule `CDer_{(α,β,γ)}(R)_θ`. -/
noncomputable def cderAlphaBetaGammaAtSubmodule (α β γ : K) (θ : ZMod 2) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) where
  carrier := {d | IsConformalAlphaBetaGammaDerivationAt ℛ α β γ θ d}
  add_mem' {f g} := fun ⟨hf0, hf⟩ ⟨hg0, hg⟩ ↦
    ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).add_mem hf0 hg0, fun i a b ha ↦ by
      ext ⟨m, n⟩
      have h1 := DFunLike.congr_fun (hf b ha) (m, n)
      have h2 := DFunLike.congr_fun (hg b ha) (m, n)
      simp only [Finsupp.coe_smul, Pi.smul_apply, ConformalLinearMap.evalOnConfPolyRight_apply,
        ConformalLinearMap.add_nMap, smul_add, Finsupp.coe_add, Pi.add_apply,
        bracketRightPoly_apply, ConformalLinearMap.evalLambda_add, bracketRightVarPoly_apply]
        at h1 h2 ⊢
      rw [h1, h2, add_add_add_comm, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_add, ← LinearMap.add_apply, ← map_add]
      · rw [← smul_add, ← smul_add, ← map_add]⟩
  zero_mem' := ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).zero_mem, fun i a b _ ↦ by
    ext ⟨m, n⟩
    simp⟩
  smul_mem' p {f} := fun ⟨hf0, hf⟩ ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul]
      exact ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).add_mem hp.1 hq.1, fun i a b ha ↦ by
        ext ⟨m, n⟩
        have h1 := DFunLike.congr_fun (hp.2 b ha) (m, n)
        have h2 := DFunLike.congr_fun (hq.2 b ha) (m, n)
        simp only [Finsupp.coe_smul, Pi.smul_apply, ConformalLinearMap.evalOnConfPolyRight_apply,
          ConformalLinearMap.add_nMap, smul_add, Finsupp.coe_add, Pi.add_apply,
          bracketRightPoly_apply, ConformalLinearMap.evalLambda_add, bracketRightVarPoly_apply]
          at h1 h2 ⊢
        rw [h1, h2, add_add_add_comm, ← smul_add, ← Finset.sum_add_distrib]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_add, ← LinearMap.add_apply, ← map_add]
        · rw [← smul_add, ← smul_add, ← map_add]⟩
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]
      suffices hX : ∀ r : ℕ,
          IsConformalAlphaBetaGammaDerivationAt ℛ α β γ θ ((Polynomial.X ^ r : K[X]) • f) by
        obtain ⟨hr0, hr⟩ := hX k
        rw [← Polynomial.algebraMap_eq, algebraMap_smul K[X] c]
        exact ⟨(ConformalLinearMap.chomGrading ℛ ℛ θ).smul_mem c hr0, fun i a b ha ↦ by
          ext ⟨m, n⟩
          have h1 := DFunLike.congr_fun (hr b ha) (m, n)
          simp only [Finsupp.coe_smul, Pi.smul_apply,
            ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.smul_nMap,
            Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
            ConformalLinearMap.evalLambda_smul, bracketRightVarPoly_apply, map_smul] at h1 ⊢
          rw [smul_comm (m.factorial : K)⁻¹ c, smul_comm α c, h1, smul_add,
            smul_comm c β, smul_comm c (γ * Superalgebra.koszulSign θ i), Finset.smul_sum]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [smul_comm c, LinearMap.smul_apply]
          · rw [smul_comm (n.factorial : K)⁻¹ c]⟩
      intro r
      induction r with
      | zero => simpa using ⟨hf0, hf⟩
      | succ r ihr =>
        rw [pow_succ', mul_smul]
        obtain ⟨hr0, hr⟩ := ihr
        refine ⟨IsEvenTranslation.partial_mem_grading hr0, fun i a b ha ↦ ?_⟩
        ext ⟨m, n⟩
        cases m with
        | zero => simp
        | succ m' =>
          have hprev := DFunLike.congr_fun (hr b ha) (m', n)
          simp only [Finsupp.coe_smul, Pi.smul_apply,
            ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.partial_nMap,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, smul_neg, Finsupp.coe_add,
            Pi.add_apply, bracketRightPoly_apply, ConformalLinearMap.evalLambda_partial,
            Finsupp.coe_neg, Pi.neg_apply, bracketRightVarPoly_apply, map_neg] at hprev ⊢
          rw [← smul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')),
            hprev, neg_add]
          rw [Finset.sum_range_succ _ (m' + 1), Nat.sub_self, ConfPoly.shiftLambda_zero,
            ConfPoly.shiftLambda_succ, map_zero, neg_zero, LinearMap.zero_apply, smul_zero,
            add_zero]
          congr 1
          rw [← smul_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : m' + 1 - k = (m' - k) + 1 := by omega
          rw [hsub, ConfPoly.shiftLambda_succ, ← smul_neg, LinearMap.neg_apply]

@[simp]
theorem mem_cderAlphaBetaGammaAtSubmodule (α β γ : K) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ cderAlphaBetaGammaAtSubmodule ℛ α β γ θ ↔
      IsConformalAlphaBetaGammaDerivationAt ℛ α β γ θ d :=
  Iff.rfl

/-- Total `K[X]`-submodule `CDer_{(α,β,γ)}(R) = CDer_{(α,β,γ)}(R)_0 ⊕ CDer_{(α,β,γ)}(R)_1`. -/
noncomputable def cderAlphaBetaGammaSubmodule (α β γ : K) :
    Submodule K[X] (ConformalLinearMap K ℛ ℛ) :=
  cderAlphaBetaGammaAtSubmodule ℛ α β γ 0 ⊔ cderAlphaBetaGammaAtSubmodule ℛ α β γ 1

/-- Total set `GDer(R) = {f_0 + f_1 | f_θ ∈ GDer(R)_θ}` of generalized conformal derivations. -/
def gderSet : Set (ConformalLinearMap K ℛ ℛ) :=
  {f | ∃ f0 ∈ gderAt ℛ 0, ∃ f1 ∈ gderAt ℛ 1, f = f0 + f1}

/-- Total set `QDer(R) = {f_0 + f_1 | f_θ ∈ QDer(R)_θ}` of conformal quasiderivations. -/
def qderSet : Set (ConformalLinearMap K ℛ ℛ) :=
  {f | ∃ f0 ∈ qderAt ℛ 0, ∃ f1 ∈ qderAt ℛ 1, f = f0 + f1}

/-- Total set `C(R) = {f_0 + f_1 | f_θ ∈ C(R)_θ}` of conformal centroids. -/
def centroidSet : Set (ConformalLinearMap K ℛ ℛ) :=
  {f | ∃ f0 ∈ centroidAt ℛ 0, ∃ f1 ∈ centroidAt ℛ 1, f = f0 + f1}

/-- Total set `QC(R) = {f_0 + f_1 | f_θ ∈ QC(R)_θ}` of conformal quasicentroids. -/
def quasicentroidSet : Set (ConformalLinearMap K ℛ ℛ) :=
  {f | ∃ f0 ∈ quasicentroidAt ℛ 0, ∃ f1 ∈ quasicentroidAt ℛ 1, f = f0 + f1}

/-- Total set `ZDer(R) = {f_0 + f_1 | f_θ ∈ ZDer(R)_θ}` of central conformal derivations. -/
def zderSet : Set (ConformalLinearMap K ℛ ℛ) :=
  {f | ∃ f0 ∈ zderAt ℛ 0, ∃ f1 ∈ zderAt ℛ 1, f = f0 + f1}

end

end Papers.arxiv_2105_09292
