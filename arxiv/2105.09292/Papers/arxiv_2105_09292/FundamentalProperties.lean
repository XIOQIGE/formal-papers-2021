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

public import Papers.arxiv_2105_09292.Defs
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Fundamental Properties of Conformal $(\sigma,\tau)$-Derivations

Formalizes Section 2 (Propositions 2.1, 2.3, 2.4, the sharp repair of Corollary 2.5, and
Propositions 2.6–2.8) of Feng–Zhao–Chen (`arXiv:2105.09292`) over standard Lean axioms:

- `prop_2_1_equiv`, `prop_2_1_rank`: `K[X]`-linear equivalence
  `CDer_{σ,τ}(R) ≃ₗ[K[X]] CDer_{τ⁻¹σ}(R)` via `d ↦ τ⁻¹ ∘ d` and equality of `K[X]`-ranks.
- `prop_2_3_eq_of_sub_mem_center`, `prop_2_3_eq_cder_of_sub_one_mem_center`: invariance of
  `CDer_σ(R)` under central perturbations of `σ`.
- `prop_2_4_bracket_mem`: closure of mutually commuting conformal `σ`- and `σ'`-derivations into
  `CDer_{σσ'}(R)`.
- `cor_2_5_bracket_mem_cder`, `cor_2_5_closed_of_subset_cder`: sharp repair of Corollary 2.5 for
  involutive `σ` (`σ ^ 2 = 1`).
- `prop_2_6_compAutLeft_mem`, `prop_2_6_compAutRight_mem`: left and right action of `Aut(R)` on
  `CDer_σ(R)`.
- `prop_2_7_inter_eq_bot`: triviality of `CDer_σ(R) ⊓ CDer_τ(R)` under the non-centralizer
  condition `c - (σ⁻¹τ)(c) ∉ Z_c(R)`.
- `prop_2_8_bracket_in_ker`: vanishing of `d_λ σ - σ d_λ` on `[R_λ R]` when `(d_λ σ - σ d_λ)(R)`
  lies in `Z(R)`.
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open LieConformalSuperalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

public section

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-! ### Private algebraic helpers for `ConformalAut`, `compAutLeft`, `center`, and grading -/

private lemma aut_map_smul_K (σ : ConformalAut K ℛ) (c : K) (x : R) :
    σ.toLinearEquiv (c • x) = c • σ.toLinearEquiv x := by
  rw [← algebraMap_smul K[X] c, σ.toLinearEquiv.map_smul, algebraMap_smul K[X] c]

private lemma aut_map_koszul (σ : ConformalAut K ℛ) (u : ℤˣ) (x : R) :
    σ.toLinearEquiv (u • x) = u • σ.toLinearEquiv x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R] in
private lemma smul_koszul_smul (c d : K) (u : ℤˣ) (x : R) :
    c • (u • (d • x)) = u • ((c * d) • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [smul_smul]

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private lemma sum_nMap {ι : Type*} (s : Finset ι) (f : ι → ConformalLinearMap K ℛ ℛ)
    (n : ℕ) (a : R) : (∑ i ∈ s, f i).nMap n a = ∑ i ∈ s, (f i).nMap n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma compAutLeft_add (τ : ConformalAut K ℛ) (f g : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.compAutLeft ℛ τ (f + g) =
      ConformalLinearMap.compAutLeft ℛ τ f + ConformalLinearMap.compAutLeft ℛ τ g := by
  ext n a; simp

private lemma compAutLeft_smul_K (τ : ConformalAut K ℛ) (c : K) (f : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.compAutLeft ℛ τ (c • f) = c • ConformalLinearMap.compAutLeft ℛ τ f := by
  ext n a; simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.smul_nMap]
  exact aut_map_smul_K ℛ τ c (f.nMap n a)

private lemma compAutLeft_partial (τ : ConformalAut K ℛ) (f : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.compAutLeft ℛ τ ((Polynomial.X : K[X]) • f) =
      (Polynomial.X : K[X]) • ConformalLinearMap.compAutLeft ℛ τ f := by
  ext n a; simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.partial_nMap]
  split_ifs; · simp
  · rw [map_neg, aut_map_smul_K]

private noncomputable def compAutLeftLinear (τ : ConformalAut K ℛ) :
    ConformalLinearMap K ℛ ℛ →ₗ[K[X]] ConformalLinearMap K ℛ ℛ where
  toFun := ConformalLinearMap.compAutLeft ℛ τ
  map_add' := compAutLeft_add ℛ τ
  map_smul' p f := by
    simp only [RingHom.id_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, add_smul, compAutLeft_add, hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul]
      suffices hX : ∀ (r : ℕ) (g : ConformalLinearMap K ℛ ℛ),
          ConformalLinearMap.compAutLeft ℛ τ ((Polynomial.X ^ r : K[X]) • g) =
            (Polynomial.X ^ r : K[X]) • ConformalLinearMap.compAutLeft ℛ τ g by
        rw [← Polynomial.algebraMap_eq, algebraMap_smul K[X] c, algebraMap_smul K[X] c,
          compAutLeft_smul_K, hX]
      intro r; induction r with
      | zero => intro g; simp
      | succ r ihr => intro g; rw [pow_succ', mul_smul, mul_smul, compAutLeft_partial, ihr]

private lemma compAutLeft_one (f : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.compAutLeft ℛ (1 : ConformalAut K ℛ) f = f := by ext n a; simp

private lemma compAutLeft_mul (σ τ : ConformalAut K ℛ) (f : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.compAutLeft ℛ (σ * τ) f =
      ConformalLinearMap.compAutLeft ℛ σ (ConformalLinearMap.compAutLeft ℛ τ f) := by
  ext n a; simp

private lemma compAutLeft_mem_cderSigmaTauAt {σ τ ρ : ConformalAut K ℛ} {θ : ZMod 2}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaTauAtSubmodule ℛ σ τ θ) :
    ConformalLinearMap.compAutLeft ℛ ρ d ∈ cderSigmaTauAtSubmodule ℛ (ρ * σ) (ρ * τ) θ := by
  obtain ⟨hd_gr, hd_der⟩ := hd
  refine ⟨fun n i x hx ↦ ρ.map_mem_grading (hd_gr n hx), fun i a b ha ↦ ?_⟩
  ext ⟨m, n⟩
  have h1 := congrArg ρ.toLinearEquiv (DFunLike.congr_fun (hd_der b ha) (m, n))
  simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.compAutLeft_nMap,
    Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
    ConformalLinearMap.compAutLeft_evalLambda, ConfPoly.mapCoeff_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, bracketRightVarPoly_apply,
    Finsupp.coe_smul, Pi.smul_apply, aut_map_smul_K] at h1 ⊢
  rw [h1, map_add, map_sum, aut_map_koszul, aut_map_smul_K, ρ.map_nProd]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [aut_map_smul_K, ρ.map_nProd]; rfl

private lemma compAutLeft_mem_cderSigmaTau {σ τ ρ : ConformalAut K ℛ}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaTauSubmodule ℛ σ τ) :
    ConformalLinearMap.compAutLeft ℛ ρ d ∈ cderSigmaTauSubmodule ℛ (ρ * σ) (ρ * τ) := by
  have hle : Submodule.map (compAutLeftLinear ℛ ρ) (cderSigmaTauSubmodule ℛ σ τ) ≤
      cderSigmaTauSubmodule ℛ (ρ * σ) (ρ * τ) := by
    rw [cderSigmaTauSubmodule_def, Submodule.map_sup]
    exact sup_le
      (Submodule.map_le_iff_le_comap.mpr fun _ hf ↦
        Submodule.mem_sup_left (compAutLeft_mem_cderSigmaTauAt ℛ hf))
      (Submodule.map_le_iff_le_comap.mpr fun _ hf ↦
        Submodule.mem_sup_right (compAutLeft_mem_cderSigmaTauAt ℛ hf))
  exact hle ⟨d, hd, rfl⟩

/-! ### Proposition 2.1 -/

/-- **Proposition 2.1**: for `σ, τ ∈ Aut(R)`, left composition with `τ⁻¹`
induces a `K[X]`-linear isomorphism `CDer_{σ,τ}(R) ≃ₗ[K[X]] CDer_{τ⁻¹σ}(R)` with inverse
given by left composition with `τ`. -/
@[expose] noncomputable def prop_2_1_equiv (σ τ : ConformalAut K ℛ) :
    cderSigmaTauSubmodule ℛ σ τ ≃ₗ[K[X]] cderSigmaSubmodule ℛ (τ⁻¹ * σ) where
  toFun d := ⟨ConformalLinearMap.compAutLeft ℛ τ⁻¹ d.1, by
    have h := compAutLeft_mem_cderSigmaTau ℛ (ρ := τ⁻¹) d.2; rwa [inv_mul_cancel] at h⟩
  map_add' d₁ d₂ := Subtype.ext (by ext n a; simp)
  map_smul' p d := Subtype.ext <| by
    change ConformalLinearMap.compAutLeft ℛ τ⁻¹ (p • d.1) =
      p • ConformalLinearMap.compAutLeft ℛ τ⁻¹ d.1
    generalize d.1 = f
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, add_smul, ← hp, ← hq]; ext n a; simp
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul, ← Polynomial.algebraMap_eq,
        algebraMap_smul K[X] c, algebraMap_smul K[X] c]
      suffices hX : ∀ (r : ℕ) (g : ConformalLinearMap K ℛ ℛ),
          ConformalLinearMap.compAutLeft ℛ τ⁻¹ ((Polynomial.X ^ r : K[X]) • g) =
            (Polynomial.X ^ r : K[X]) • ConformalLinearMap.compAutLeft ℛ τ⁻¹ g by
        ext n a
        simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.smul_nMap,
          aut_map_smul_K]
        congr 1; exact DFunLike.congr_fun (congrArg (fun h ↦ h.nMap n) (hX k f)) a
      intro r; induction r with
      | zero => intro g; simp
      | succ r ihr =>
        intro g; rw [pow_succ', mul_smul, mul_smul]
        ext n a
        simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.partial_nMap]
        split_ifs; · simp
        · rw [map_neg, aut_map_smul_K]
          congr 2; exact DFunLike.congr_fun (congrArg (fun h ↦ h.nMap (n - 1)) (ihr g)) a
  invFun d := ⟨ConformalLinearMap.compAutLeft ℛ τ d.1, by
    have h := compAutLeft_mem_cderSigmaTau ℛ (ρ := τ)
      (d.2 : d.1 ∈ cderSigmaTauSubmodule ℛ (τ⁻¹ * σ) 1)
    rwa [mul_inv_cancel_left, mul_one] at h⟩
  left_inv d := Subtype.ext <| by
    change ConformalLinearMap.compAutLeft ℛ τ (ConformalLinearMap.compAutLeft ℛ τ⁻¹ d.1) = d.1
    rw [← compAutLeft_mul, mul_inv_cancel, compAutLeft_one]
  right_inv d := Subtype.ext <| by
    change ConformalLinearMap.compAutLeft ℛ τ⁻¹ (ConformalLinearMap.compAutLeft ℛ τ d.1) = d.1
    rw [← compAutLeft_mul, inv_mul_cancel, compAutLeft_one]

@[simp]
theorem prop_2_1_equiv_apply (σ τ : ConformalAut K ℛ) (d : cderSigmaTauSubmodule ℛ σ τ) :
    ((prop_2_1_equiv ℛ σ τ d : ConformalLinearMap K ℛ ℛ)) =
      ConformalLinearMap.compAutLeft ℛ τ⁻¹ d.1 :=
  rfl

@[simp]
theorem prop_2_1_equiv_symm_apply (σ τ : ConformalAut K ℛ)
    (d : cderSigmaSubmodule ℛ (τ⁻¹ * σ)) :
    (((prop_2_1_equiv ℛ σ τ).symm d : ConformalLinearMap K ℛ ℛ)) =
      ConformalLinearMap.compAutLeft ℛ τ d.1 :=
  rfl

/-- **Proposition 2.1 (rank equality)**: `CDer_{σ,τ}(R)` and
`CDer_{τ⁻¹σ}(R)` have equal rank over `K[X]`. -/
theorem prop_2_1_rank (σ τ : ConformalAut K ℛ) :
    Module.rank K[X] (cderSigmaTauSubmodule ℛ σ τ) =
      Module.rank K[X] (cderSigmaSubmodule ℛ (τ⁻¹ * σ)) :=
  (prop_2_1_equiv ℛ σ τ).rank_eq

/-- Subgroup monotonicity for conformal `G`-derivations: if `G ≤ H`, then `CDer_G(R) ⊆ CDer_H(R)`.
(Section 1). -/
theorem cderGroup_mono {G H : Subgroup (ConformalAut K ℛ)} (hGH : G ≤ H) :
    cderGroup ℛ G ⊆ cderGroup ℛ H := by
  rintro d ⟨σ, hσ, τ, hτ, hd⟩
  exact ⟨σ, hGH hσ, τ, hGH hτ, hd⟩

/-- For any subgroup `G ≤ Aut(R)`, ordinary conformal derivations lie in `CDer_G(R)`
(Section 1). -/
theorem cderSubmodule_subset_cderGroup (G : Subgroup (ConformalAut K ℛ)) :
    (cderSubmodule ℛ : Set (ConformalLinearMap K ℛ ℛ)) ⊆ cderGroup ℛ G :=
  fun _ hd ↦ ⟨1, G.one_mem, 1, G.one_mem, hd⟩

/-- Conformal `1`-derivations coincide with ordinary conformal derivations:
`CDer_1(R) = CDer(R)`. -/
theorem cderSigmaSubmodule_one_eq_cder :
    cderSigmaSubmodule ℛ 1 = cderSubmodule ℛ :=
  rfl

/-! ### Grading and center helpers -/

private lemma cderSigmaTauSubmodule_decomp {σ τ : ConformalAut K ℛ}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaTauSubmodule ℛ σ τ) :
    ∃ d₀ ∈ cderSigmaTauAtSubmodule ℛ σ τ 0,
      ∃ d₁ ∈ cderSigmaTauAtSubmodule ℛ σ τ 1, d = d₀ + d₁ := by
  rw [cderSigmaTauSubmodule_def, Submodule.mem_sup] at hd
  obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := hd; exact ⟨d₀, hd₀, d₁, hd₁, rfl⟩

private lemma proj_mem_center {z : R} (hz : z ∈ center ℛ) (i : ZMod 2) :
    Superalgebra.proj ℛ i z ∈ center ℛ := by
  rw [mem_center_iff] at hz ⊢; intro n b
  suffices hhom : ∀ (j : ZMod 2) (y : R), y ∈ ℛ j →
      nProd (K := K) (ℛ := ℛ) n (Superalgebra.proj ℛ i z) y = 0 by
    rw [← Superalgebra.proj_zero_add_proj_one ℛ b, map_add,
      hhom 0 _ (Superalgebra.proj_mem ℛ 0 b), hhom 1 _ (Superalgebra.proj_mem ℛ 1 b), add_zero]
  intro j y hy
  have hsum : nProd (K := K) (ℛ := ℛ) n (Superalgebra.proj ℛ 0 z) y +
      nProd (K := K) (ℛ := ℛ) n (Superalgebra.proj ℛ 1 z) y = 0 := by
    rw [← LinearMap.add_apply, ← map_add, Superalgebra.proj_zero_add_proj_one ℛ z]; exact hz n y
  have hm0 := nProd_mem_grading (K := K) (ℛ := ℛ) n (Superalgebra.proj_mem ℛ 0 z) hy
  have hm1 := nProd_mem_grading (K := K) (ℛ := ℛ) n (Superalgebra.proj_mem ℛ 1 z) hy
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · refine Superalgebra.eq_zero_of_mem_of_mem_add_one ℛ hm0 ?_
    rw [eq_neg_of_add_eq_zero_left hsum, show (0 : ZMod 2) + j + 1 = 1 + j by ring]
    exact (ℛ (1 + j)).neg_mem hm1
  · refine Superalgebra.eq_zero_of_mem_of_mem_add_one ℛ hm1 ?_
    rw [eq_neg_of_add_eq_zero_right hsum,
      show (1 : ZMod 2) + j + 1 = 0 + j by
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> decide]
    exact (ℛ (0 + j)).neg_mem hm0

private lemma nProd_eq_zero_of_right_mem_center {z : R} (hz : z ∈ center ℛ) (n : ℕ) (x : R) :
    nProd (K := K) (ℛ := ℛ) n x z = 0 := by
  suffices hhom : ∀ (i j : ZMod 2) (u v : R), u ∈ ℛ i → v ∈ center ℛ → v ∈ ℛ j →
      nProd (K := K) (ℛ := ℛ) n u v = 0 by
    have hp0 := Superalgebra.proj_mem ℛ 0; have hp1 := Superalgebra.proj_mem ℛ 1
    have hc0 := proj_mem_center ℛ hz 0; have hc1 := proj_mem_center ℛ hz 1
    rw [← Superalgebra.proj_zero_add_proj_one ℛ x, ← Superalgebra.proj_zero_add_proj_one ℛ z]
    simp only [map_add, LinearMap.add_apply, hhom 0 0 _ _ (hp0 x) hc0 (hp0 z),
      hhom 0 1 _ _ (hp0 x) hc1 (hp1 z), hhom 1 0 _ _ (hp1 x) hc0 (hp0 z),
      hhom 1 1 _ _ (hp1 x) hc1 (hp1 z), add_zero]
  intro i j u v hu hv_c hv_gr; rw [mem_center_iff] at hv_c
  obtain ⟨N, _, hskew⟩ := nProd_skew (K := K) (ℛ := ℛ) n hu hv_gr; rw [hskew]
  rw [Finset.sum_eq_zero fun k _ ↦ by rw [hv_c (n + k) u, smul_zero, smul_zero], smul_zero,
    neg_zero]

/-! ### Proposition 2.3 -/

/-- **Proposition 2.3**: if `(σ - τ)(R) ⊆ Z(R)`, then
`CDer_σ(R) = CDer_τ(R)`. -/
theorem prop_2_3_eq_of_sub_mem_center {σ τ : ConformalAut K ℛ}
    (h : ∀ a : R, σ a - τ a ∈ center ℛ) :
    cderSigmaSubmodule ℛ σ = cderSigmaSubmodule ℛ τ := by
  suffices hle : ∀ {σ₁ τ₁ : ConformalAut K ℛ},
      (∀ a : R, σ₁ a - τ₁ a ∈ center ℛ) → cderSigmaSubmodule ℛ σ₁ ≤ cderSigmaSubmodule ℛ τ₁ by
    refine le_antisymm (hle h) (hle fun a ↦ ?_)
    have hneg := (center ℛ).neg_mem (h a); rwa [neg_sub] at hneg
  intro σ₁ τ₁ h12
  have hat : ∀ θ : ZMod 2, cderSigmaAtSubmodule ℛ σ₁ θ ≤ cderSigmaAtSubmodule ℛ τ₁ θ := by
    rintro θ d ⟨hd_gr, hd_der⟩; refine ⟨hd_gr, fun i a b ha ↦ ?_⟩
    rw [hd_der b ha]; congr 1; ext ⟨m, n⟩; simp only [bracketRightPoly_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; rw [← sub_eq_zero, ← map_sub]
    exact nProd_eq_zero_of_right_mem_center ℛ (h12 b) (k + n) _
  rw [cderSigmaSubmodule_def, cderSigmaSubmodule_def,
    cderSigmaTauSubmodule_def, cderSigmaTauSubmodule_def]
  exact sup_le (le_trans (hat 0) le_sup_left) (le_trans (hat 1) le_sup_right)

/-- **Proposition 2.3 (special case `τ = id`)**: if `(σ - id_R)(R) ⊆ Z(R)`,
then `CDer_σ(R) = CDer(R)`. -/
theorem prop_2_3_eq_cder_of_sub_one_mem_center {σ : ConformalAut K ℛ}
    (h : ∀ a : R, σ a - a ∈ center ℛ) :
    cderSigmaSubmodule ℛ σ = cderSubmodule ℛ :=
  prop_2_3_eq_of_sub_mem_center ℛ (τ := 1) fun a ↦ by simpa [ConformalAut.one_apply] using h a

/-! ### Pascal-step combinatorial identities, Proposition 2.4, and Corollary 2.5 -/

omit [CharZero K] [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private lemma choose_succ_cast (n k : ℕ) :
    ((n + 1).choose (k + 1) : K) = (n.choose (k + 1) : K) + (n.choose k : K) := by
  have h : (n + 1).choose (k + 1) = n.choose (k + 1) + n.choose k := by
    rw [Nat.choose_succ_succ n k, add_comm]
  rw [h, Nat.cast_add]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private lemma sum_choose_succ (A : ℕ) (F : ℕ → R) :
    ∑ r ∈ Finset.range (A + 2), ((A + 1).choose r : K) • F r =
      (∑ r ∈ Finset.range (A + 1), (A.choose r : K) • F r) +
        ∑ r ∈ Finset.range (A + 1), (A.choose r : K) • F (r + 1) := by
  rw [Finset.sum_range_succ' _ (A + 1), Nat.choose_zero_right, Nat.cast_one, one_smul]
  have hshift : (∑ r ∈ Finset.range (A + 1), (A.choose (r + 1) : K) • F (r + 1)) + F 0 =
      ∑ r ∈ Finset.range (A + 1), (A.choose r : K) • F r := by
    rw [Finset.sum_range_succ' (fun r ↦ (A.choose r : K) • F r) A, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self A), Nat.cast_zero, zero_smul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_smul]
  rw [← hshift, add_right_comm _ (F 0), ← Finset.sum_add_distrib]
  refine congrArg (· + F 0) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [choose_succ_cast (K := K) A r, add_smul, add_comm]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private lemma sum_alt_choose_succ (A : ℕ) (F : ℕ → R) :
    ∑ r ∈ Finset.range (A + 2),
        ((-1 : K) ^ (A + 1 - r) * ((A + 1).choose r : K)) • F r =
      -(∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose r : K)) • F r) +
        ∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose r : K)) • F (r + 1) := by
  rw [Finset.sum_range_succ' _ (A + 1), Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hshift :
      (∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose (r + 1) : K)) • F (r + 1)) +
        (-1 : K) ^ (A + 1) • F 0 =
      -(∑ r ∈ Finset.range (A + 1), ((-1 : K) ^ (A - r) * (A.choose r : K)) • F r) := by
    rw [Finset.sum_range_succ
        (fun r ↦ ((-1 : K) ^ (A - r) * (A.choose (r + 1) : K)) • F (r + 1)) A,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self A), Nat.cast_zero, mul_zero, zero_smul, add_zero,
      Finset.sum_range_succ' (fun r ↦ ((-1 : K) ^ (A - r) * (A.choose r : K)) • F r) A,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, neg_add, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hr ↦ ?_) ?_
    · have := Finset.mem_range.mp hr
      have hpow : (-1 : K) ^ (A - r) = -((-1 : K) ^ (A - (r + 1))) := by
        rw [show A - r = (A - (r + 1)) + 1 by omega, pow_succ]; ring
      rw [hpow, neg_mul, neg_smul]
    · rw [pow_succ, mul_neg, mul_one, neg_smul]
  rw [← hshift, add_right_comm _ ((-1 : K) ^ (A + 1) • F 0), ← Finset.sum_add_distrib]
  refine congrArg (· + (-1 : K) ^ (A + 1) • F 0) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [Nat.add_sub_add_right, choose_succ_cast (K := K) A r, mul_add, add_smul, add_comm]

omit [CharZero K] [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private lemma factorial_choose_cast {k m : ℕ} (hk : k ≤ m) :
    (m.factorial : K) =
      ((m - k).factorial : K) * (k.factorial : K) * (m.choose k : K) := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (m - k) k; rw [Nat.sub_add_cancel hk] at h1
  have h : m.factorial = (m - k).factorial * k.factorial * m.choose k := by
    linarith [mul_comm (m.choose k) ((m - k).factorial * k.factorial)]
  rw [← Nat.cast_mul, ← Nat.cast_mul, h]

private lemma cderSigmaTauAt_nProd {σ τ : ConformalAut K ℛ} {θ i : ZMod 2}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaTauAtSubmodule ℛ σ τ θ)
    {a : R} (ha : a ∈ ℛ i) (b : R) (m n : ℕ) :
    d.nMap m (nProd (K := K) (ℛ := ℛ) n a b) =
      (∑ k ∈ Finset.range (m + 1),
        (m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d.nMap k a) (σ b)) +
        Superalgebra.koszulSign θ i • nProd (K := K) (ℛ := ℛ) n (τ a) (d.nMap m b) := by
  have hd' := (mem_cderSigmaTauAtSubmodule ℛ σ τ θ d).mp hd
  have h1 := DFunLike.congr_fun (hd'.2 b ha) (m, n)
  simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply, map_smul,
    Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
    bracketRightVarPoly_apply, Finsupp.coe_smul, Pi.smul_apply] at h1
  have h2 := congrArg (fun x : R ↦ ((m.factorial : K) * (n.factorial : K)) • x) h1
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcancel1 : (m.factorial : K) * (n.factorial : K) *
      (m.factorial : K)⁻¹ * (n.factorial : K)⁻¹ = 1 := by field_simp [hm_ne, hn_ne]
  rw [smul_smul, smul_smul, hcancel1, one_smul] at h2
  rw [h2, smul_add, Finset.smul_sum, ← Finset.sum_flip]; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.sub_sub_self hk_le, LinearMap.smul_apply, smul_smul, smul_smul]
    refine congrArg (fun c : K ↦
      c • nProd (K := K) (ℛ := ℛ) (m - k + n) (d.nMap k a) (σ b)) ?_
    have hne1 : ((m - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (m.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    rw [factorial_choose_cast (K := K) hk_le]; field_simp [hne1, hne2, hne3, hn_ne]
  · rw [smul_comm ((m.factorial : K) * (n.factorial : K)) (Superalgebra.koszulSign θ i),
      smul_smul, smul_smul, mul_assoc ((m.factorial : K) * (n.factorial : K)),
      mul_comm (n.factorial : K)⁻¹ (m.factorial : K)⁻¹, ← mul_assoc _ (m.factorial : K)⁻¹,
      hcancel1, one_smul]

private lemma isConformalSigmaTauDerivationAt_of_nProd {σ τ : ConformalAut K ℛ} {θ : ZMod 2}
    {d : ConformalLinearMap K ℛ ℛ} (hd_gr : d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ)
    (hd_prod : ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R) (m n : ℕ), a ∈ ℛ i →
      d.nMap m (nProd (K := K) (ℛ := ℛ) n a b) =
        (∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d.nMap k a) (σ b)) +
          Superalgebra.koszulSign θ i • nProd (K := K) (ℛ := ℛ) n (τ a) (d.nMap m b)) :
    IsConformalSigmaTauDerivationAt ℛ σ τ θ d := by
  refine ⟨hd_gr, fun i a b ha ↦ ?_⟩; ext ⟨m, n⟩
  simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply, map_smul,
    Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
    bracketRightVarPoly_apply, Finsupp.coe_smul, Pi.smul_apply]
  rw [smul_smul, hd_prod b m n ha, smul_add, Finset.smul_sum, ← Finset.sum_flip]; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le, LinearMap.smul_apply, smul_smul, smul_smul]
    refine congrArg (fun c : K ↦
      c • nProd (K := K) (ℛ := ℛ) (k + n) (d.nMap (m - k) a) (σ b)) ?_
    have hne1 : ((m - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : (m.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    rw [factorial_choose_cast (K := K) hk_le]; field_simp [hne1, hne2, hne3, hne4]
  · rw [smul_comm ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) (Superalgebra.koszulSign θ i),
      smul_smul, mul_comm (m.factorial : K)⁻¹ (n.factorial : K)⁻¹]

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R]
  [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private lemma sum_bin_triple (m q : ℕ) (G : ℕ → ℕ → R) :
    (∑ r ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (m - r + q + 1),
      ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K) *
          (r.choose t : K)) • G t u) =
    ∑ v ∈ Finset.range (q + 1), (q.choose v : K) •
      ∑ t ∈ Finset.range (m + 1),
        ((-1 : K) ^ (m - t) * (m.choose t : K)) • G t (m - t + v) := by
  induction m generalizing q G with
  | zero => simp
  | succ m ihm =>
    have hcancel : ∀ x y z : R, -(x + y) + (x + z) = -y + z := fun _ _ _ ↦ by abel
    trans -(∑ r ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (m - r + (q + 1) + 1),
        ∑ t ∈ Finset.range (r + 1), ((-1 : K) ^ (m - r) * (m.choose r : K) *
          ((m - r + (q + 1)).choose u : K) * (r.choose t : K)) • G t u) +
      ((∑ r ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (m - r + q + 1),
          ∑ t ∈ Finset.range (r + 1), ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + q).choose u : K) * (r.choose t : K)) • G t u) +
        ∑ r ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (m - r + q + 1),
          ∑ t ∈ Finset.range (r + 1), ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + q).choose u : K) * (r.choose t : K)) • G (t + 1) u)
    · trans ∑ r ∈ Finset.range (m + 2), ((-1 : K) ^ (m + 1 - r) * ((m + 1).choose r : K)) •
          ∑ u ∈ Finset.range (m + 1 - r + q + 1), ∑ t ∈ Finset.range (r + 1),
            (((m + 1 - r + q).choose u : K) * (r.choose t : K)) • G t u
      · exact Finset.sum_congr rfl fun r _ ↦ by simp only [Finset.smul_sum, smul_smul, mul_assoc]
      · rw [sum_alt_choose_succ (K := K) m]
        simp only [Finset.smul_sum, smul_smul, mul_assoc, Nat.add_sub_add_right]
        refine congrArg₂ (· + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun r hr ↦ ?_)) ?_
        · have := Finset.mem_range.mp hr; rw [show m + 1 - r + q = m - r + (q + 1) by omega]
        · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hs := congrArg (((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + q).choose u : K)) • ·) (sum_choose_succ (K := K) r (fun t ↦ G t u))
          simpa only [smul_add, Finset.smul_sum, smul_smul, mul_assoc] using hs
    · rw [ihm (q + 1) G, ihm q G, ihm q (fun t u ↦ G (t + 1) u),
        sum_choose_succ (K := K) q (fun v ↦ ∑ t ∈ Finset.range (m + 1),
          ((-1 : K) ^ (m - t) * (m.choose t : K)) • G t (m - t + v)),
        hcancel, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← smul_neg, ← smul_add]; congr 1
      rw [sum_alt_choose_succ (K := K) m (fun t ↦ G t (m + 1 - t + v))]; congr 1
      · congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have := Finset.mem_range.mp ht; rw [show m + 1 - t + v = m - t + (v + 1) by omega]
      · exact Finset.sum_congr rfl fun t _ ↦ by rw [Nat.add_sub_add_right]

private lemma leftCompMode_nProd_sigma {σ σ' : ConformalAut K ℛ} {i j k : ZMod 2}
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaAtSubmodule ℛ σ i) (hg : g ∈ cderSigmaAtSubmodule ℛ σ' j)
    {a : R} (ha : a ∈ ℛ k) (b : R) (m q s : ℕ) :
    (ConformalLinearMap.leftCompMode ℛ f g m).nMap q (nProd (K := K) (ℛ := ℛ) s a b) =
      (∑ v ∈ Finset.range (q + 1), (q.choose v : K) • nProd (K := K) (ℛ := ℛ) (q - v + s)
        ((ConformalLinearMap.leftCompMode ℛ f g m).nMap v a) ((σ * σ') b)) +
      (Superalgebra.koszulSign i (k + j) •
        ∑ r ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (m - r + q + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K)) •
            nProd (K := K) (ℛ := ℛ) (m - r + q - u + s) (g.nMap u a) (f.nMap r (σ' b))) +
      (Superalgebra.koszulSign j k •
        ∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (r + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) * (r.choose t : K)) •
            nProd (K := K) (ℛ := ℛ) (r - t + s) (f.nMap t a) (σ (g.nMap (m - r + q) b))) +
      (Superalgebra.koszulSign (i + j) k •
        nProd (K := K) (ℛ := ℛ) s a ((ConformalLinearMap.leftCompMode ℛ f g m).nMap q b)) := by
  simp only [ConformalLinearMap.leftCompMode_nMap]
  trans ∑ r ∈ Finset.range (m + 1),
      ((∑ u ∈ Finset.range (m - r + q + 1), ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K) * (r.choose t : K)) •
          nProd (K := K) (ℛ := ℛ) (m + q - t - u + s)
            (f.nMap t (g.nMap u a)) ((σ * σ') b)) +
      (Superalgebra.koszulSign i (k + j) • ∑ u ∈ Finset.range (m - r + q + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K)) •
          nProd (K := K) (ℛ := ℛ) (m - r + q - u + s) (g.nMap u a) (f.nMap r (σ' b))) +
      (Superalgebra.koszulSign j k • ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * (r.choose t : K)) •
          nProd (K := K) (ℛ := ℛ) (r - t + s) (f.nMap t a) (σ (g.nMap (m - r + q) b))) +
      (Superalgebra.koszulSign (i + j) k • (((-1 : K) ^ (m - r) * (m.choose r : K)) •
        nProd (K := K) (ℛ := ℛ) s a (f.nMap r (g.nMap (m - r + q) b)))))
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfu : ∀ x : R, f.nMap r (Superalgebra.koszulSign j k • x) =
        Superalgebra.koszulSign j k • f.nMap r x := fun x ↦ by
      rcases Int.units_eq_one_or (Superalgebra.koszulSign j k) with h | h <;> simp [h]
    rw [cderSigmaTauAt_nProd ℛ hg ha b (m - r + q) s, ConformalAut.one_apply, map_add, map_sum,
      hfu, cderSigmaTauAt_nProd ℛ hf ha (g.nMap (m - r + q) b) r s, ConformalAut.one_apply,
      ConformalAut.mul_apply, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    trans (∑ u ∈ Finset.range (m - r + q + 1),
        ((∑ t ∈ Finset.range (r + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K) *
            (r.choose t : K)) • nProd (K := K) (ℛ := ℛ) (m + q - t - u + s)
              (f.nMap t (g.nMap u a)) (σ.toLinearEquiv (σ'.toLinearEquiv b))) +
        (Superalgebra.koszulSign i (k + j) •
          (((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K)) •
            nProd (K := K) (ℛ := ℛ) (m - r + q - u + s) (g.nMap u a) (f.nMap r (σ' b)))))) +
      ((-1 : K) ^ (m - r) * (m.choose r : K)) • (Superalgebra.koszulSign j k •
        ((∑ t ∈ Finset.range (r + 1), (r.choose t : K) •
          nProd (K := K) (ℛ := ℛ) (r - t + s) (f.nMap t a) (σ (g.nMap (m - r + q) b))) +
        Superalgebra.koszulSign i k •
          nProd (K := K) (ℛ := ℛ) s a (f.nMap r (g.nMap (m - r + q) b))))
    · refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u hu ↦ ?_)
        (by simp only [smul_add]; simp only [Finset.smul_sum])
      have := Finset.mem_range.mp hu
      rw [map_smul (f.nMap r), cderSigmaTauAt_nProd ℛ hf (hg.1 u ha) (σ' b) r
        (m - r + q - u + s), ConformalAut.one_apply, smul_add, smul_add,
        Finset.smul_sum, Finset.smul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
        (by rw [smul_smul, smul_comm _ (Superalgebra.koszulSign i (k + j))])
      have := Finset.mem_range.mp ht
      rw [show r - t + (m - r + q - u + s) = m + q - t - u + s by omega, smul_smul, smul_smul]
    · simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_add]
      rw [← add_assoc]
      refine congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl)
          (Finset.sum_congr rfl fun _ _ ↦ rfl))
          (Finset.sum_congr rfl fun t _ ↦ ?_))
        (by rw [smul_comm _ (Superalgebra.koszulSign j k),
          smul_comm _ (Superalgebra.koszulSign i k),
          ← mul_smul, mul_comm (Superalgebra.koszulSign j k), ← Superalgebra.koszulSign_add_left])
      rw [smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) (Superalgebra.koszulSign j k),
        smul_smul]
  · simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [sum_bin_triple (K := K) m q (fun t u ↦
      nProd (K := K) (ℛ := ℛ) (m + q - t - u + s) (f.nMap t (g.nMap u a)) ((σ * σ') b)),
      map_sum (nProd (K := K) (ℛ := ℛ) s a)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl) ?_
    · refine Finset.sum_congr rfl fun v hv ↦ ?_; have := Finset.mem_range.mp hv
      congr 1; rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun t ht ↦ ?_; have := Finset.mem_range.mp ht
      rw [show m + q - t - (m - t + v) + s = q - v + s by omega, map_smul, LinearMap.smul_apply]
    · rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by rw [map_smul]

private lemma rightCompMode_nProd_sigma {σ σ' : ConformalAut K ℛ} {i j k : ZMod 2}
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaAtSubmodule ℛ σ i) (hg : g ∈ cderSigmaAtSubmodule ℛ σ' j)
    {a : R} (ha : a ∈ ℛ k) (b : R) (m q s : ℕ) :
    (ConformalLinearMap.rightCompMode ℛ f g m).nMap q (nProd (K := K) (ℛ := ℛ) s a b) =
      (∑ v ∈ Finset.range (q + 1), (q.choose v : K) • nProd (K := K) (ℛ := ℛ) (q - v + s)
        ((ConformalLinearMap.rightCompMode ℛ f g m).nMap v a) ((σ' * σ) b)) +
      (Superalgebra.koszulSign j (k + i) •
        ∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (r + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) * (r.choose t : K)) •
            nProd (K := K) (ℛ := ℛ) (r - t + s) (f.nMap t a) (g.nMap (m - r + q) (σ b))) +
      (Superalgebra.koszulSign i k •
        ∑ r ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (m - r + q + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K)) •
            nProd (K := K) (ℛ := ℛ) (m - r + q - u + s) (g.nMap u a) (σ' (f.nMap r b))) +
      (Superalgebra.koszulSign (i + j) k •
        nProd (K := K) (ℛ := ℛ) s a ((ConformalLinearMap.rightCompMode ℛ f g m).nMap q b)) := by
  simp only [ConformalLinearMap.rightCompMode_nMap]
  trans ∑ r ∈ Finset.range (m + 1),
      ((∑ u ∈ Finset.range (m - r + q + 1), ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K) * (r.choose t : K)) •
          nProd (K := K) (ℛ := ℛ) (m + q - t - u + s)
            (g.nMap u (f.nMap t a)) ((σ' * σ) b)) +
      (Superalgebra.koszulSign j (k + i) • ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * (r.choose t : K)) •
          nProd (K := K) (ℛ := ℛ) (r - t + s) (f.nMap t a) (g.nMap (m - r + q) (σ b))) +
      (Superalgebra.koszulSign i k • ∑ u ∈ Finset.range (m - r + q + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K)) •
          nProd (K := K) (ℛ := ℛ) (m - r + q - u + s) (g.nMap u a) (σ' (f.nMap r b))) +
      (Superalgebra.koszulSign (i + j) k • (((-1 : K) ^ (m - r) * (m.choose r : K)) •
        nProd (K := K) (ℛ := ℛ) s a (g.nMap (m - r + q) (f.nMap r b)))))
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hgu : ∀ x : R, g.nMap (m - r + q) (Superalgebra.koszulSign i k • x) =
        Superalgebra.koszulSign i k • g.nMap (m - r + q) x := fun x ↦ by
      rcases Int.units_eq_one_or (Superalgebra.koszulSign i k) with h | h <;> simp [h]
    rw [cderSigmaTauAt_nProd ℛ hf ha b r s, ConformalAut.one_apply, map_add, map_sum,
      hgu, cderSigmaTauAt_nProd ℛ hg ha (f.nMap r b) (m - r + q) s, ConformalAut.one_apply,
      ConformalAut.mul_apply, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    trans (∑ t ∈ Finset.range (r + 1),
        ((∑ u ∈ Finset.range (m - r + q + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K) *
            (r.choose t : K)) • nProd (K := K) (ℛ := ℛ) (m + q - t - u + s)
              (g.nMap u (f.nMap t a)) (σ'.toLinearEquiv (σ.toLinearEquiv b))) +
        (Superalgebra.koszulSign j (k + i) •
          (((-1 : K) ^ (m - r) * (m.choose r : K) * (r.choose t : K)) •
            nProd (K := K) (ℛ := ℛ) (r - t + s) (f.nMap t a) (g.nMap (m - r + q) (σ b)))))) +
      (Superalgebra.koszulSign i k •
        ((∑ u ∈ Finset.range (m - r + q + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) * ((m - r + q).choose u : K)) •
            nProd (K := K) (ℛ := ℛ) (m - r + q - u + s) (g.nMap u a) (σ' (f.nMap r b))) +
        Superalgebra.koszulSign j k • (((-1 : K) ^ (m - r) * (m.choose r : K)) •
          nProd (K := K) (ℛ := ℛ) s a (g.nMap (m - r + q) (f.nMap r b)))))
    · refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht ↦ ?_) ?_
      · have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [map_smul (g.nMap (m - r + q)), cderSigmaTauAt_nProd ℛ hg (hf.1 t ha) (σ b)
          (m - r + q) (r - t + s), ConformalAut.one_apply, smul_add, smul_add,
          Finset.smul_sum, Finset.smul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u hu ↦ ?_)
          (by rw [smul_smul, smul_comm _ (Superalgebra.koszulSign j (k + i))])
        have hu_le : u ≤ m - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        rw [show m - r + q - u + (r - t + s) = m + q - t - u + s by omega, smul_smul, smul_smul]
        congr 1; ring
      · simp only [smul_add, Finset.smul_sum]
        refine congrArg₂ ((· + ·) : R → R → R) (Finset.sum_congr rfl fun u _ ↦ ?_) ?_
        · rw [smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) (Superalgebra.koszulSign i k),
            smul_smul]
        · rw [smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) (Superalgebra.koszulSign i k),
            smul_comm ((-1 : K) ^ (m - r) * (m.choose r : K)) (Superalgebra.koszulSign j k)]
    · simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_add]
      rw [Finset.sum_comm, ← add_assoc]
      refine congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl)
          (Finset.sum_congr rfl fun _ _ ↦ rfl))
          (Finset.sum_congr rfl fun _ _ ↦ rfl))
        (by rw [← mul_smul, ← Superalgebra.koszulSign_add_left])
  · simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [sum_bin_triple (K := K) m q (fun t u ↦
      nProd (K := K) (ℛ := ℛ) (m + q - t - u + s) (g.nMap u (f.nMap t a)) ((σ' * σ) b)),
      map_sum (nProd (K := K) (ℛ := ℛ) s a)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl) ?_
    · refine Finset.sum_congr rfl fun v hv ↦ ?_; have := Finset.mem_range.mp hv
      congr 1; rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun t ht ↦ ?_; have := Finset.mem_range.mp ht
      rw [show m + q - t - (m - t + v) + s = q - v + s by omega, map_smul, LinearMap.smul_apply]
    · rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by rw [map_smul]

/-! ### Proposition 2.4 and Corollary 2.5 -/

/-- **Proposition 2.4**: if `f ∈ CDer_σ(R)_i` and `g ∈ CDer_{σ'}(R)_j`
such that `σ` commutes with `σ'`, `f` commutes with `σ'`, and `g` commutes with `σ`, then
`[f_{(m)} g] ∈ CDer_{σσ'}(R)_{i+j}` for all `m : ℕ`. -/
theorem prop_2_4_bracket_mem {σ σ' : ConformalAut K ℛ} {i j : ZMod 2}
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaAtSubmodule ℛ σ i) (hg : g ∈ cderSigmaAtSubmodule ℛ σ' j)
    (hσσ' : σ * σ' = σ' * σ)
    (hfσ' : ConformalLinearMap.compAutLeft ℛ σ' f = ConformalLinearMap.compAutRight ℛ f σ')
    (hgσ : ConformalLinearMap.compAutLeft ℛ σ g = ConformalLinearMap.compAutRight ℛ g σ)
    (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSigmaAtSubmodule ℛ (σ * σ') (i + j) := by
  refine isConformalSigmaTauDerivationAt_of_nProd ℛ
    (ConformalLinearMap.gcBracketMode_mem_chomGrading ℛ hf.1 hg.1 m) fun k a b q s ha ↦ ?_
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hf.1 hg.1 m]
  have hright : ∀ (u : ℕ) (x : R),
      (Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ f g m).nMap u x =
        Superalgebra.koszulSign i j • (ConformalLinearMap.rightCompMode ℛ f g m).nMap u x :=
    fun _ _ ↦ rfl
  simp only [ConformalLinearMap.sub_nMap, hright,
    leftCompMode_nProd_sigma ℛ hf hg ha b m q s, rightCompMode_nProd_sigma ℛ hf hg ha b m q s,
    hσσ', smul_add]
  have h1 : ∀ u : ℕ, f.nMap u (σ' b) = σ' (f.nMap u b) := fun u ↦ by
    have h := DFunLike.congr_fun (congrArg (fun h ↦ h.nMap u) hfσ') b
    simpa [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap] using h.symm
  have h2 : ∀ u : ℕ, σ (g.nMap u b) = g.nMap u (σ b) := fun u ↦ by
    have h := DFunLike.congr_fun (congrArg (fun h ↦ h.nMap u) hgσ) b
    simpa [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap] using h
  have hs1 : Superalgebra.koszulSign i (k + j) =
      Superalgebra.koszulSign i j * Superalgebra.koszulSign i k := by
    rw [Superalgebra.koszulSign_add_right, mul_comm]
  have hs2 : Superalgebra.koszulSign j k =
      Superalgebra.koszulSign i j * Superalgebra.koszulSign j (k + i) := by
    rw [Superalgebra.koszulSign_add_right, Superalgebra.koszulSign_comm j i, mul_left_comm,
      Superalgebra.koszulSign_mul_self, mul_one]
  have hcancel : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : R, x2 = y3 → x3 = y2 →
      (x1 + x2 + x3 + x4) - (y1 + y2 + y3 + y4) = (x1 - y1) + (x4 - y4) := by
    intro x1 x2 x3 x4 y1 y2 y3 y4 hx2 hx3; rw [hx2, hx3]; abel
  rw [hcancel _ _ _ _ _ _ _ _
    (by rw [hs1, mul_smul]; congr 2; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun u _ ↦ by rw [h1 r])
    (by rw [hs2, mul_smul]; congr 2; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun t _ ↦ by rw [h2])]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h, smul_sub]
  · rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h, smul_sub]

/-- **Corollary 2.5 (`\label{corollary:2.5}`, sharp repair — homogeneous bracket into `CDer(R)`)**:
if `σ ^ 2 = 1` and `f ∈ CDer_σ(R)_i`, `g ∈ CDer_σ(R)_j` commute with `σ`, then
`[f_{(m)} g] ∈ CDer(R)_{i+j} ⊆ CDer(R)` (whereas `main.tex` erroneously writes `σ ^ 2 = σ` to
conclude `[f_{(m)} g] ∈ CDer_σ(R)`). -/
theorem cor_2_5_bracket_mem_cder {σ : ConformalAut K ℛ} (hσ2 : σ ^ 2 = 1) {i j : ZMod 2}
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaAtSubmodule ℛ σ i) (hg : g ∈ cderSigmaAtSubmodule ℛ σ j)
    (hfσ : ConformalLinearMap.compAutLeft ℛ σ f = ConformalLinearMap.compAutRight ℛ f σ)
    (hgσ : ConformalLinearMap.compAutLeft ℛ σ g = ConformalLinearMap.compAutRight ℛ g σ)
    (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ isConformalDerivationAtSubmodule ℛ (i + j) ∧
      ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSubmodule ℛ := by
  have hmem := prop_2_4_bracket_mem ℛ hf hg rfl hfσ hgσ m
  rw [← sq, hσ2] at hmem; refine ⟨hmem, ?_⟩
  rcases Superalgebra.eq_zero_or_eq_one (i + j) with h | h <;> rw [h] at hmem
  · exact Submodule.mem_sup_left hmem
  · exact Submodule.mem_sup_right hmem

private lemma cderSigmaSubmodule_decomp_comm_aut {σ ρ : ConformalAut K ℛ}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaSubmodule ℛ σ)
    (hdc : ConformalLinearMap.compAutLeft ℛ ρ d = ConformalLinearMap.compAutRight ℛ d ρ) :
    ∃ d₀ ∈ cderSigmaAtSubmodule ℛ σ 0, ∃ d₁ ∈ cderSigmaAtSubmodule ℛ σ 1, d = d₀ + d₁ ∧
      ConformalLinearMap.compAutLeft ℛ ρ d₀ = ConformalLinearMap.compAutRight ℛ d₀ ρ ∧
      ConformalLinearMap.compAutLeft ℛ ρ d₁ = ConformalLinearMap.compAutRight ℛ d₁ ρ := by
  obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := cderSigmaTauSubmodule_decomp ℛ hd
  have hdiff : ConformalLinearMap.compAutLeft ℛ ρ d₀ - ConformalLinearMap.compAutRight ℛ d₀ ρ =
      ConformalLinearMap.compAutRight ℛ d₁ ρ - ConformalLinearMap.compAutLeft ℛ ρ d₁ := by
    ext n a; have hna := ConformalLinearMap.ext_iff.mp hdc n a
    simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap,
      ConformalLinearMap.add_nMap, map_add, ConformalLinearMap.sub_nMap] at hna ⊢
    exact sub_eq_iff_eq_add.mpr (by
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
      exact hna.trans (add_comm _ _))
  have hm0 : ConformalLinearMap.compAutLeft ℛ ρ d₀ - ConformalLinearMap.compAutRight ℛ d₀ ρ ∈
      ConformalLinearMap.chomGrading ℛ ℛ 0 :=
    (ConformalLinearMap.chomGrading ℛ ℛ 0).sub_mem
      ((ConformalLinearMap.mem_chomGrading_iff ℛ ℛ).mpr fun n i _ ha ↦
        ρ.map_mem_grading (hd₀.1 n ha))
      ((ConformalLinearMap.mem_chomGrading_iff ℛ ℛ).mpr fun n i _ ha ↦
        hd₀.1 n (ρ.map_mem_grading ha))
  have hm1 : ConformalLinearMap.compAutRight ℛ d₁ ρ - ConformalLinearMap.compAutLeft ℛ ρ d₁ ∈
      ConformalLinearMap.chomGrading ℛ ℛ (0 + 1) := by
    rw [zero_add]; exact (ConformalLinearMap.chomGrading ℛ ℛ 1).sub_mem
      ((ConformalLinearMap.mem_chomGrading_iff ℛ ℛ).mpr fun n i _ ha ↦
        hd₁.1 n (ρ.map_mem_grading ha))
      ((ConformalLinearMap.mem_chomGrading_iff ℛ ℛ).mpr fun n i _ ha ↦
        ρ.map_mem_grading (hd₁.1 n ha))
  have h0eq : ConformalLinearMap.compAutLeft ℛ ρ d₀ = ConformalLinearMap.compAutRight ℛ d₀ ρ :=
    sub_eq_zero.mp (Superalgebra.eq_zero_of_mem_of_mem_add_one
      (ConformalLinearMap.chomGrading ℛ ℛ) hm0 (hdiff ▸ hm1))
  have h1eq : ConformalLinearMap.compAutLeft ℛ ρ d₁ = ConformalLinearMap.compAutRight ℛ d₁ ρ := by
    rw [h0eq, sub_self] at hdiff; exact (sub_eq_zero.mp hdiff.symm).symm
  exact ⟨d₀, hd₀, d₁, hd₁, rfl, h0eq, h1eq⟩

private lemma cderSigmaSubmodule_decomp_comm {σ : ConformalAut K ℛ}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaSubmodule ℛ σ)
    (hdc : ConformalLinearMap.compAutLeft ℛ σ d = ConformalLinearMap.compAutRight ℛ d σ) :
    ∃ d₀ ∈ cderSigmaAtSubmodule ℛ σ 0, ∃ d₁ ∈ cderSigmaAtSubmodule ℛ σ 1, d = d₀ + d₁ ∧
      ConformalLinearMap.compAutLeft ℛ σ d₀ = ConformalLinearMap.compAutRight ℛ d₀ σ ∧
      ConformalLinearMap.compAutLeft ℛ σ d₁ = ConformalLinearMap.compAutRight ℛ d₁ σ :=
  cderSigmaSubmodule_decomp_comm_aut ℛ hd hdc

/-- **Proposition 2.4 (`\label{prop:2.4}`, total form)**: if `f ∈ CDer_σ(R)` and
`g ∈ CDer_{σ'}(R)` such that `σ * σ' = σ' * σ`, `f` commutes with `σ'`, and `g` commutes with `σ`,
then `[f_{(m)} g] ∈ CDer_{σσ'}(R)` for all `m : ℕ`. -/
theorem prop_2_4_bracket_mem_total {σ σ' : ConformalAut K ℛ}
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaSubmodule ℛ σ) (hg : g ∈ cderSigmaSubmodule ℛ σ')
    (hσσ' : σ * σ' = σ' * σ)
    (hfσ' : ConformalLinearMap.compAutLeft ℛ σ' f = ConformalLinearMap.compAutRight ℛ f σ')
    (hgσ : ConformalLinearMap.compAutLeft ℛ σ g = ConformalLinearMap.compAutRight ℛ g σ)
    (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSigmaSubmodule ℛ (σ * σ') := by
  obtain ⟨f₀, hf₀, f₁, hf₁, rfl, hf₀σ', hf₁σ'⟩ := cderSigmaSubmodule_decomp_comm_aut ℛ hf hfσ'
  obtain ⟨g₀, hg₀, g₁, hg₁, rfl, hg₀σ, hg₁σ⟩ := cderSigmaSubmodule_decomp_comm_aut ℛ hg hgσ
  rw [ConformalLinearMap.gcBracketMode_add_left, ConformalLinearMap.gcBracketMode_add_right,
    ConformalLinearMap.gcBracketMode_add_right]
  have hmem : ∀ {i j : ZMod 2} {u v : ConformalLinearMap K ℛ ℛ},
      u ∈ cderSigmaAtSubmodule ℛ σ i → v ∈ cderSigmaAtSubmodule ℛ σ' j →
      ConformalLinearMap.compAutLeft ℛ σ' u = ConformalLinearMap.compAutRight ℛ u σ' →
      ConformalLinearMap.compAutLeft ℛ σ v = ConformalLinearMap.compAutRight ℛ v σ →
      ConformalLinearMap.gcBracketMode ℛ u v m ∈ cderSigmaSubmodule ℛ (σ * σ') := by
    intro i j u v hu hv huσ' hvσ
    have h := prop_2_4_bracket_mem ℛ hu hv hσσ' huσ' hvσ m
    rcases Superalgebra.eq_zero_or_eq_one (i + j) with hdeg | hdeg <;> rw [hdeg] at h
    · exact Submodule.mem_sup_left h
    · exact Submodule.mem_sup_right h
  exact (cderSigmaSubmodule ℛ (σ * σ')).add_mem
    ((cderSigmaSubmodule ℛ (σ * σ')).add_mem
      (hmem hf₀ hg₀ hf₀σ' hg₀σ) (hmem hf₀ hg₁ hf₀σ' hg₁σ))
    ((cderSigmaSubmodule ℛ (σ * σ')).add_mem
      (hmem hf₁ hg₀ hf₁σ' hg₀σ) (hmem hf₁ hg₁ hf₁σ' hg₁σ))

/-- **Corollary 2.5 (`\label{corollary:2.5}`, sharp repair — closure of `CDer_σ(R)` into
`CDer(R)`)**: if `σ ^ 2 = 1` and every element of `CDer_σ(R)` commutes with `σ`, then
`[f_{(m)} g] ∈ CDer(R)` for all `f, g ∈ CDer_σ(R)` and `m : ℕ`; if furthermore
`CDer(R) ≤ CDer_σ(R)`, then `CDer_σ(R)` is closed under `gcBracketMode ℛ`. -/
theorem cor_2_5_closed_of_subset_cder {σ : ConformalAut K ℛ} (hσ2 : σ ^ 2 = 1)
    (hcomm : ∀ d ∈ cderSigmaSubmodule ℛ σ,
      ConformalLinearMap.compAutLeft ℛ σ d = ConformalLinearMap.compAutRight ℛ d σ)
    (hsup : cderSubmodule ℛ ≤ cderSigmaSubmodule ℛ σ)
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaSubmodule ℛ σ) (hg : g ∈ cderSigmaSubmodule ℛ σ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSubmodule ℛ ∧
      ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSigmaSubmodule ℛ σ := by
  obtain ⟨f₀, hf₀, f₁, hf₁, rfl, hf₀σ, hf₁σ⟩ := cderSigmaSubmodule_decomp_comm ℛ hf (hcomm f hf)
  obtain ⟨g₀, hg₀, g₁, hg₁, rfl, hg₀σ, hg₁σ⟩ := cderSigmaSubmodule_decomp_comm ℛ hg (hcomm g hg)
  rw [ConformalLinearMap.gcBracketMode_add_left, ConformalLinearMap.gcBracketMode_add_right,
    ConformalLinearMap.gcBracketMode_add_right]
  have hcder : _ ∈ cderSubmodule ℛ := (cderSubmodule ℛ).add_mem
    ((cderSubmodule ℛ).add_mem (cor_2_5_bracket_mem_cder ℛ hσ2 hf₀ hg₀ hf₀σ hg₀σ m).2
      (cor_2_5_bracket_mem_cder ℛ hσ2 hf₀ hg₁ hf₀σ hg₁σ m).2)
    ((cderSubmodule ℛ).add_mem (cor_2_5_bracket_mem_cder ℛ hσ2 hf₁ hg₀ hf₁σ hg₀σ m).2
      (cor_2_5_bracket_mem_cder ℛ hσ2 hf₁ hg₁ hf₁σ hg₁σ m).2)
  exact ⟨hcder, hsup hcder⟩

/-- **Proposition 2.3 (subalgebra closure)**: if `(σ - id_R)(R) ⊆ Z(R)`,
then `CDer_σ(R) = CDer(R)` is closed under every mode `[f_{(m)} g]` of the general linear
conformal `λ`-bracket. -/
theorem prop_2_3_closed_of_sub_one_mem_center {σ : ConformalAut K ℛ}
    (h : ∀ a : R, σ a - a ∈ center ℛ) {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaSubmodule ℛ σ) (hg : g ∈ cderSigmaSubmodule ℛ σ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSigmaSubmodule ℛ σ := by
  rw [prop_2_3_eq_cder_of_sub_one_mem_center ℛ h, ← cderSigmaSubmodule_one_eq_cder ℛ] at hf hg ⊢
  exact (cor_2_5_closed_of_subset_cder ℛ (σ := 1) (by simp)
    (fun _ _ ↦ by ext n x; simp) le_rfl hf hg m).2

/-! ### Proposition 2.6 -/

/-- **Proposition 2.6 (left action)**: if `d ∈ CDer_σ(R)`, then
`τ ∘ d ∈ CDer_{τσ, τ}(R)`. -/
theorem prop_2_6_compAutLeft_mem {σ : ConformalAut K ℛ} (τ : ConformalAut K ℛ)
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaSubmodule ℛ σ) :
    ConformalLinearMap.compAutLeft ℛ τ d ∈ cderSigmaTauSubmodule ℛ (τ * σ) τ := by
  have h := compAutLeft_mem_cderSigmaTau ℛ (ρ := τ) hd; rwa [mul_one] at h

/-- **Proposition 2.6 (right action)**: if `d ∈ CDer_σ(R)`, then
`d ∘ τ ∈ CDer_{στ, τ}(R)`. -/
theorem prop_2_6_compAutRight_mem {σ : ConformalAut K ℛ} (τ : ConformalAut K ℛ)
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaSubmodule ℛ σ) :
    ConformalLinearMap.compAutRight ℛ d τ ∈ cderSigmaTauSubmodule ℛ (σ * τ) τ := by
  suffices hat : ∀ (θ : ZMod 2) {f : ConformalLinearMap K ℛ ℛ},
      f ∈ cderSigmaAtSubmodule ℛ σ θ →
        ConformalLinearMap.compAutRight ℛ f τ ∈ cderSigmaTauAtSubmodule ℛ (σ * τ) τ θ by
    obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := cderSigmaTauSubmodule_decomp ℛ hd
    have hadd : ConformalLinearMap.compAutRight ℛ (d₀ + d₁) τ =
        ConformalLinearMap.compAutRight ℛ d₀ τ + ConformalLinearMap.compAutRight ℛ d₁ τ := by
      ext n a; simp
    rw [hadd, cderSigmaTauSubmodule_def]; exact Submodule.add_mem_sup (hat 0 hd₀) (hat 1 hd₁)
  intro θ f hf
  obtain ⟨hf_gr, hf_der⟩ := (mem_cderSigmaTauAtSubmodule ℛ σ 1 θ f).mp hf
  rw [mem_cderSigmaTauAtSubmodule]
  refine ⟨fun n i x hx ↦ hf_gr n (τ.map_mem_grading hx), fun i a b ha ↦ ?_⟩
  ext ⟨m, n⟩; have h1 := DFunLike.congr_fun (hf_der (τ b) (τ.map_mem_grading ha)) (m, n)
  simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.compAutRight_nMap,
    lambdaBracket_apply, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
    ConformalLinearMap.compAutRight_evalLambda, ConformalAut.mul_apply,
    bracketRightVarPoly_apply, Finsupp.coe_smul, Pi.smul_apply, ConformalAut.one_apply] at h1 ⊢
  rwa [aut_map_smul_K, τ.map_nProd]

/-! ### Proposition 2.7 -/

/-- **Proposition 2.7**: if `c - (σ⁻¹τ)(c) ∉ Z_c(R)` for every nonzero
`c ∈ R`, then `CDer_σ(R) ∩ CDer_τ(R) = {0}`. -/
theorem prop_2_7_inter_eq_bot {σ τ : ConformalAut K ℛ}
    (h : ∀ c : R, c ≠ 0 → c - (σ⁻¹ * τ) c ∉ centralizer ℛ c) :
    cderSigmaSubmodule ℛ σ ⊓ cderSigmaSubmodule ℛ τ = ⊥ := by
  rw [eq_bot_iff]; rintro d ⟨hdσ, hdτ⟩; rw [Submodule.mem_bot]
  obtain ⟨d₀, hd₀σ, d₁, hd₁σ, rfl⟩ := cderSigmaTauSubmodule_decomp ℛ hdσ
  obtain ⟨e₀, he₀τ, e₁, he₁τ, heq⟩ := cderSigmaTauSubmodule_decomp ℛ hdτ
  have hsub : d₀ - e₀ = e₁ - d₁ := by
    rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, heq, add_comm e₀ e₁]
  have h01 : d₀ - e₀ ∈ ConformalLinearMap.chomGrading ℛ ℛ (0 + 1) := by
    rw [zero_add, hsub]; exact (ConformalLinearMap.chomGrading ℛ ℛ 1).sub_mem he₁τ.1 hd₁σ.1
  have hd₀_eq : d₀ = e₀ := sub_eq_zero.mp (Superalgebra.eq_zero_of_mem_of_mem_add_one
    (ConformalLinearMap.chomGrading ℛ ℛ)
    ((ConformalLinearMap.chomGrading ℛ ℛ 0).sub_mem hd₀σ.1 he₀τ.1) h01)
  have hd₁_eq : d₁ = e₁ := by rw [hd₀_eq, sub_self] at hsub; exact (sub_eq_zero.mp hsub.symm).symm
  suffices hvan : ∀ (θ : ZMod 2) {f : ConformalLinearMap K ℛ ℛ},
      f ∈ cderSigmaAtSubmodule ℛ σ θ → f ∈ cderSigmaAtSubmodule ℛ τ θ → f = 0 by
    rw [hvan 0 hd₀σ (hd₀_eq ▸ he₀τ), hvan 1 hd₁σ (hd₁_eq ▸ he₁τ), add_zero]
  intro θ f hfσ hfτ
  suffices hmode : ∀ (m : ℕ) (a : R), f.nMap m a = 0 from ConformalLinearMap.ext hmode
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    suffices hhom : ∀ (i : ZMod 2) (a : R), a ∈ ℛ i → f.nMap m a = 0 by
      intro a; rw [← Superalgebra.proj_zero_add_proj_one ℛ a, map_add,
        hhom 0 _ (Superalgebra.proj_mem ℛ 0 a), hhom 1 _ (Superalgebra.proj_mem ℛ 1 a), add_zero]
    intro i a ha
    have hdiff : ∀ (n : ℕ) (b : R),
        nProd (K := K) (ℛ := ℛ) n (f.nMap m a) (σ b) =
          nProd (K := K) (ℛ := ℛ) n (f.nMap m a) (τ b) := by
      intro n b
      have hfσ' := (mem_cderSigmaTauAtSubmodule ℛ σ 1 θ f).mp hfσ
      have hfτ' := (mem_cderSigmaTauAtSubmodule ℛ τ 1 θ f).mp hfτ
      have h1 := DFunLike.congr_fun (hfσ'.2 b ha) (m, n)
      have h2 := DFunLike.congr_fun (hfτ'.2 b ha) (m, n); rw [h1] at h2
      simp only [Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
        Finset.sum_range_succ' _ m, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, zero_add, ConformalLinearMap.evalLambda_apply, ConformalAut.one_apply,
        add_left_inj] at h2
      have hprev0 : ∀ (y : R), (∑ k ∈ Finset.range m,
          (((k + 1).factorial : K)⁻¹ * (n.factorial : K)⁻¹) • nProd (K := K) (ℛ := ℛ)
            (k + 1 + n) (((m - (k + 1)).factorial : K)⁻¹ • f.nMap (m - (k + 1)) a) y) = 0 := by
        intro y; apply Finset.sum_eq_zero; intro k hk
        have hlt : m - (k + 1) < m := by have := Finset.mem_range.mp hk; omega
        rw [ih (m - (k + 1)) hlt a, smul_zero, map_zero, LinearMap.zero_apply, smul_zero]
      rw [hprev0 (σ b), hprev0 (τ b), zero_add, zero_add] at h2
      simp only [map_smul, LinearMap.smul_apply, smul_smul] at h2
      exact smul_right_injective R (mul_ne_zero
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))) h2
    let c := σ⁻¹ (f.nMap m a)
    have hc_mem : c - (σ⁻¹ * τ) c ∈ centralizer ℛ c := by
      rw [mem_centralizer_iff]; intro n; apply σ.toLinearEquiv.injective
      rw [map_zero, σ.map_nProd]
      have hσc : σ c = f.nMap m a := σ.toLinearEquiv.apply_symm_apply _
      have hστc : σ ((σ⁻¹ * τ) c) = τ c := by
        simp only [ConformalAut.mul_apply, ConformalAut.inv_apply, LinearEquiv.apply_symm_apply]
      have hdd : nProd (K := K) (ℛ := ℛ) n (σ c) (σ c) =
          nProd (K := K) (ℛ := ℛ) n (σ c) (τ c) := by simpa [hσc] using hdiff n c
      rw [map_sub σ.toLinearEquiv, map_sub (nProd (K := K) (ℛ := ℛ) n (σ c)), hστc, hdd, sub_self]
    have hc0 : c = 0 := by by_contra hne; exact h c hne hc_mem
    simpa [c, map_zero] using congrArg σ.toLinearEquiv hc0

/-! ### Proposition 2.8 -/

/-- **Proposition 2.8**: if `d ∈ CDer_σ(R)` satisfies
`(d_λ σ - σ d_λ)(R) ⊆ Z(R)`, then `d_λ σ - σ d_λ` vanishes identically on `[R_λ R]`. -/
theorem prop_2_8_bracket_in_ker {σ : ConformalAut K ℛ} {d : ConformalLinearMap K ℛ ℛ}
    (hd : d ∈ cderSigmaSubmodule ℛ σ)
    (hz : ∀ (m : ℕ) (a : R), d.nMap m (σ a) - σ (d.nMap m a) ∈ center ℛ)
    (m n : ℕ) (a b : R) :
    d.nMap m (σ (nProd (K := K) (ℛ := ℛ) n a b)) -
      σ (d.nMap m (nProd (K := K) (ℛ := ℛ) n a b)) = 0 := by
  obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := cderSigmaTauSubmodule_decomp ℛ hd
  suffices hhom : ∀ (i j : ZMod 2) (x y : R), x ∈ ℛ i → y ∈ ℛ j →
      (d₀ + d₁).nMap m (σ (nProd (K := K) (ℛ := ℛ) n x y)) -
        σ ((d₀ + d₁).nMap m (nProd (K := K) (ℛ := ℛ) n x y)) = 0 by
    have hp0 := Superalgebra.proj_mem ℛ 0; have hp1 := Superalgebra.proj_mem ℛ 1
    rw [← Superalgebra.proj_zero_add_proj_one ℛ a, ← Superalgebra.proj_zero_add_proj_one ℛ b]
    simp only [map_add, LinearMap.add_apply]
    have hrearr4 : ∀ x00 x10 x01 x11 y00 y10 y01 y11 : R,
        (x00 + x10) + (x01 + x11) - ((y00 + y10) + (y01 + y11)) =
          (x00 - y00) + (x10 - y10) + ((x01 - y01) + (x11 - y11)) := fun _ _ _ _ _ _ _ _ ↦ by abel
    rw [hrearr4, hhom 0 0 _ _ (hp0 a) (hp0 b), hhom 1 0 _ _ (hp1 a) (hp0 b),
      hhom 0 1 _ _ (hp0 a) (hp1 b), hhom 1 1 _ _ (hp1 a) (hp1 b), add_zero, add_zero]
  intro i j x y hx hy
  have hσx : σ x ∈ ℛ i := σ.map_mem_grading hx
  have hσy : σ y ∈ ℛ j := σ.map_mem_grading hy
  have hz_y : (d₀.nMap m (σ y) - σ (d₀.nMap m y)) + (d₁.nMap m (σ y) - σ (d₁.nMap m y)) ∈
      center ℛ := by
    convert hz m y using 1; simp only [ConformalLinearMap.add_nMap, map_add]; abel
  have hy0_mem : d₀.nMap m (σ y) - σ (d₀.nMap m y) ∈ ℛ (j + 0) :=
    (ℛ (j + 0)).sub_mem (hd₀.1 m hσy) (σ.map_mem_grading (hd₀.1 m hy))
  have hy1_mem : d₁.nMap m (σ y) - σ (d₁.nMap m y) ∈ ℛ (j + 1) :=
    (ℛ (j + 1)).sub_mem (hd₁.1 m hσy) (σ.map_mem_grading (hd₁.1 m hy))
  have hne : j + 1 ≠ j + 0 := by rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl <;> decide
  have hz_y0 : d₀.nMap m (σ y) - σ (d₀.nMap m y) ∈ center ℛ := by
    have hp := proj_mem_center ℛ hz_y (j + 0)
    rwa [map_add, Superalgebra.proj_of_mem_same ℛ hy0_mem,
      Superalgebra.proj_of_mem_ne ℛ hy1_mem hne, add_zero] at hp
  have hz_y1 : d₁.nMap m (σ y) - σ (d₁.nMap m y) ∈ center ℛ := by
    have hp := proj_mem_center ℛ hz_y (j + 1)
    rwa [map_add, Superalgebra.proj_of_mem_ne ℛ hy0_mem hne.symm,
      Superalgebra.proj_of_mem_same ℛ hy1_mem, zero_add] at hp
  simp only [ConformalLinearMap.add_nMap, σ.map_nProd]
  rw [cderSigmaTauAt_nProd ℛ hd₀ hσx (σ y) m n, cderSigmaTauAt_nProd ℛ hd₁ hσx (σ y) m n,
    cderSigmaTauAt_nProd ℛ hd₀ hx y m n, cderSigmaTauAt_nProd ℛ hd₁ hx y m n]
  simp only [ConformalAut.one_apply, map_add, map_sum, aut_map_koszul, σ.map_nProd]
  have hsum0 : ∑ k ∈ Finset.range (m + 1),
      ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₀.nMap k (σ x)) (σ (σ y)) +
        (m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₁.nMap k (σ x)) (σ (σ y)) -
        (σ ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₀.nMap k x) (σ y)) +
          σ ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₁.nMap k x) (σ y)))) = 0 := by
    apply Finset.sum_eq_zero; intro k _
    rw [aut_map_smul_K, σ.map_nProd, aut_map_smul_K, σ.map_nProd]
    have hdiff : ((m.choose k : K) •
          nProd (K := K) (ℛ := ℛ) (m - k + n) (d₀.nMap k (σ x)) (σ (σ y)) +
        (m.choose k : K) •
          nProd (K := K) (ℛ := ℛ) (m - k + n) (d₁.nMap k (σ x)) (σ (σ y)) -
        ((m.choose k : K) •
            nProd (K := K) (ℛ := ℛ) (m - k + n) (σ (d₀.nMap k x)) (σ (σ y)) +
          (m.choose k : K) •
            nProd (K := K) (ℛ := ℛ) (m - k + n) (σ (d₁.nMap k x)) (σ (σ y)))) =
      (m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n)
        ((d₀ + d₁).nMap k (σ x) - σ ((d₀ + d₁).nMap k x)) (σ (σ y)) := by
      simp only [ConformalLinearMap.add_nMap, map_add, map_sub, LinearMap.sub_apply,
        LinearMap.add_apply, smul_add, smul_sub]
    have hzero := (mem_center_iff (K := K) (ℛ := ℛ)).mp (hz k x) (m - k + n) (σ (σ y))
    rw [hdiff, hzero, smul_zero]
  have hterm0 : Superalgebra.koszulSign 0 i • (nProd (K := K) (ℛ := ℛ) n (σ x) (d₀.nMap m (σ y)) -
      nProd (K := K) (ℛ := ℛ) n (σ x) (σ (d₀.nMap m y))) = 0 := by
    rw [← map_sub, nProd_eq_zero_of_right_mem_center ℛ hz_y0 n (σ x), smul_zero]
  have hterm1 : Superalgebra.koszulSign 1 i • (nProd (K := K) (ℛ := ℛ) n (σ x) (d₁.nMap m (σ y)) -
      nProd (K := K) (ℛ := ℛ) n (σ x) (σ (d₁.nMap m y))) = 0 := by
    rw [← map_sub, nProd_eq_zero_of_right_mem_center ℛ hz_y1 n (σ x), smul_zero]
  have hrearr :
      ((∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₀.nMap k (σ x)) (σ (σ y))) +
        Superalgebra.koszulSign 0 i • nProd (K := K) (ℛ := ℛ) n (σ x) (d₀.nMap m (σ y))) +
      ((∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₁.nMap k (σ x)) (σ (σ y))) +
        Superalgebra.koszulSign 1 i • nProd (K := K) (ℛ := ℛ) n (σ x) (d₁.nMap m (σ y))) -
      (((∑ k ∈ Finset.range (m + 1),
          σ ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₀.nMap k x) (σ y))) +
        Superalgebra.koszulSign 0 i • nProd (K := K) (ℛ := ℛ) n (σ x) (σ (d₀.nMap m y))) +
      ((∑ k ∈ Finset.range (m + 1),
          σ ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₁.nMap k x) (σ y))) +
        Superalgebra.koszulSign 1 i • nProd (K := K) (ℛ := ℛ) n (σ x) (σ (d₁.nMap m y)))) =
      (∑ k ∈ Finset.range (m + 1),
        ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₀.nMap k (σ x)) (σ (σ y)) +
          (m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₁.nMap k (σ x)) (σ (σ y)) -
          (σ ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₀.nMap k x) (σ y)) +
            σ ((m.choose k : K) • nProd (K := K) (ℛ := ℛ) (m - k + n) (d₁.nMap k x) (σ y))))) +
      (Superalgebra.koszulSign 0 i •
          (nProd (K := K) (ℛ := ℛ) n (σ x) (d₀.nMap m (σ y)) -
            nProd (K := K) (ℛ := ℛ) n (σ x) (σ (d₀.nMap m y))) +
        Superalgebra.koszulSign 1 i •
          (nProd (K := K) (ℛ := ℛ) n (σ x) (d₁.nMap m (σ y)) -
            nProd (K := K) (ℛ := ℛ) n (σ x) (σ (d₁.nMap m y)))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_sub]; abel
  rw [hrearr, hsum0, hterm0, hterm1, add_zero, add_zero]

end

end Papers.arxiv_2105_09292
