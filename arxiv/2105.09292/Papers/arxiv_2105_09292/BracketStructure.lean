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

public import Papers.arxiv_2105_09292.FundamentalProperties

/-!
# Lie Conformal Superalgebra Structure on Diagonal $(\sigma,\sigma)$-Derivations

Formalizes Proposition 2.2 of Feng–Zhao–Chen (`arXiv:2105.09292`) over
standard Lean axioms: for `σ ∈ Aut(R)`, the `K[X]`-module `CDer_{σ,σ}(R)` endowed with the
transferred `λ`-bracket `[f_λ g]^σ = φ_σ⁻¹([φ_σ(f)_λ φ_σ(g)])` is a Lie conformal superalgebra
(`K`-bilinear, `ZMod 2`-graded, conformal sesquilinear `(C1)`, skew-supersymmetric `(C2)`, and
satisfying the conformal Jacobi identity `(C3)`), and `φ_σ : CDer_{σ,σ}(R) ≃ₗ[K[X]] CDer(R)`
intertwines `[-_λ -]^σ` with `[-_λ -]`.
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

/-! ### Private automorphism helpers -/

private lemma compAutLeft_mul_br (σ τ : ConformalAut K ℛ) (f : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.compAutLeft ℛ (σ * τ) f =
      ConformalLinearMap.compAutLeft ℛ σ (ConformalLinearMap.compAutLeft ℛ τ f) := by
  ext n a; simp

private lemma compAutLeft_one_br (f : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.compAutLeft ℛ (1 : ConformalAut K ℛ) f = f := by ext n a; simp

private lemma compAutLeft_mem_cderSigmaTauAt_br {σ τ ρ : ConformalAut K ℛ} {θ : ZMod 2}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaTauAtSubmodule ℛ σ τ θ) :
    ConformalLinearMap.compAutLeft ℛ ρ d ∈ cderSigmaTauAtSubmodule ℛ (ρ * σ) (ρ * τ) θ := by
  obtain ⟨hd_gr, hd_der⟩ := hd
  refine ⟨fun n i x hx ↦ ρ.map_mem_grading (hd_gr n hx), fun i a b ha ↦ ?_⟩
  ext ⟨m, n⟩; have h1 := congrArg ρ.toLinearEquiv (DFunLike.congr_fun (hd_der b ha) (m, n))
  simp only [ConformalLinearMap.evalOnConfPolyRight_apply, ConformalLinearMap.compAutLeft_nMap,
    Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
    ConformalLinearMap.compAutLeft_evalLambda, ConfPoly.mapCoeff_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, bracketRightVarPoly_apply,
    Finsupp.coe_smul, Pi.smul_apply] at h1 ⊢
  have hsm : ∀ (c : K) (x : R), ρ.toLinearEquiv (c • x) = c • ρ.toLinearEquiv x := fun c x ↦ by
    rw [← algebraMap_smul K[X] c, ρ.toLinearEquiv.map_smul, algebraMap_smul K[X] c]
  have hkos : ∀ x : R, ρ.toLinearEquiv (Superalgebra.koszulSign θ i • x) =
      Superalgebra.koszulSign θ i • ρ.toLinearEquiv x := fun x ↦ by
    rcases Int.units_eq_one_or (Superalgebra.koszulSign θ i) with h | h <;> simp [h]
  rw [hsm] at h1
  rw [h1, map_add, map_sum, hkos, hsm, ρ.map_nProd]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [hsm, ρ.map_nProd]; rfl) rfl

/-! ### Proposition 2.2 -/

private lemma cderSigmaSubmodule_one_eq : cderSigmaSubmodule ℛ 1 = cderSubmodule ℛ :=
  prop_2_3_eq_cder_of_sub_one_mem_center ℛ fun _ ↦ by simp

private lemma cderSubmodule_gcBracketMode_mem {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSubmodule ℛ) (hg : g ∈ cderSubmodule ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSubmodule ℛ := by
  rw [← cderSigmaSubmodule_one_eq ℛ] at hf hg ⊢
  exact (cor_2_5_closed_of_subset_cder ℛ (σ := 1) (by simp)
    (fun d _ ↦ by ext n a; simp) le_rfl hf hg m).1

/-- The `K[X]`-linear isomorphism `φ_σ : CDer_{σ,σ}(R) ≃ₗ[K[X]] CDer(R)` given by
`d ↦ σ⁻¹ ∘ d` (specializing Proposition 2.1 to `τ = σ`). -/
@[expose] noncomputable def sigmaDiagEquiv (σ : ConformalAut K ℛ) :
    cderSigmaTauSubmodule ℛ σ σ ≃ₗ[K[X]] cderSubmodule ℛ :=
  (prop_2_1_equiv ℛ σ σ).trans (LinearEquiv.ofEq _ _
    ((congrArg (cderSigmaSubmodule ℛ) (inv_mul_cancel σ)).trans
      (prop_2_3_eq_cder_of_sub_one_mem_center ℛ fun _ ↦ by simp)))

@[simp]
theorem sigmaDiagEquiv_apply (σ : ConformalAut K ℛ) (d : cderSigmaTauSubmodule ℛ σ σ) :
    ((sigmaDiagEquiv ℛ σ d : ConformalLinearMap K ℛ ℛ)) =
      ConformalLinearMap.compAutLeft ℛ σ⁻¹ d.1 := rfl

@[simp]
theorem sigmaDiagEquiv_symm_apply (σ : ConformalAut K ℛ) (d : cderSubmodule ℛ) :
    (((sigmaDiagEquiv ℛ σ).symm d : ConformalLinearMap K ℛ ℛ)) =
      ConformalLinearMap.compAutLeft ℛ σ d.1 := rfl

/-- The transferred `m`-th conformal bracket mode `[f_{(m)} g]^σ = φ_σ⁻¹([φ_σ(f)_{(m)} φ_σ(g)])`
on `CDer_{σ,σ}(R)` (Proposition 2.2). -/
noncomputable def sigmaDiagBracketMode (σ : ConformalAut K ℛ)
    (f g : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ) : cderSigmaTauSubmodule ℛ σ σ :=
  (sigmaDiagEquiv ℛ σ).symm
    ⟨ConformalLinearMap.gcBracketMode ℛ (sigmaDiagEquiv ℛ σ f).1 (sigmaDiagEquiv ℛ σ g).1 m,
      cderSubmodule_gcBracketMode_mem ℛ (sigmaDiagEquiv ℛ σ f).2 (sigmaDiagEquiv ℛ σ g).2 m⟩

/-- **Proposition 2.2**: for `σ ∈ Aut(R)`, `CDer_{σ,σ}(R)` endowed with
the transferred conformal `λ`-bracket `[f_{(m)} g]^σ := φ_σ⁻¹([φ_σ(f)_{(m)} φ_σ(g)])` is a
Lie conformal superalgebra over `K` (`K`-bilinear, `ZMod 2`-graded, conformal sesquilinear `(C1)`,
skew-supersymmetric `(C2)`, and satisfying the conformal Jacobi identity `(C3)`), and
`φ_σ : CDer_{σ,σ}(R) ≃ₗ[K[X]] CDer(R)` is a `K[X]`-linear isomorphism intertwining
`sigmaDiagBracketMode ℛ σ` with `ConformalLinearMap.gcBracketMode ℛ`. -/
theorem prop_2_2_bracket_and_iso (σ : ConformalAut K ℛ) :
    (∀ (f₁ f₂ g : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ),
      sigmaDiagBracketMode ℛ σ (f₁ + f₂) g m =
        sigmaDiagBracketMode ℛ σ f₁ g m + sigmaDiagBracketMode ℛ σ f₂ g m) ∧
    (∀ (f g₁ g₂ : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ),
      sigmaDiagBracketMode ℛ σ f (g₁ + g₂) m =
        sigmaDiagBracketMode ℛ σ f g₁ m + sigmaDiagBracketMode ℛ σ f g₂ m) ∧
    (∀ (c : K) (f g : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ),
      sigmaDiagBracketMode ℛ σ (c • f) g m = c • sigmaDiagBracketMode ℛ σ f g m) ∧
    (∀ (c : K) (f g : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ),
      sigmaDiagBracketMode ℛ σ f (c • g) m = c • sigmaDiagBracketMode ℛ σ f g m) ∧
    (∀ ⦃i j : ZMod 2⦄ {f g : cderSigmaTauSubmodule ℛ σ σ},
      f.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ i → g.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ j →
        ∀ m : ℕ, (sigmaDiagBracketMode ℛ σ f g m).1 ∈ cderSigmaTauAtSubmodule ℛ σ σ (i + j)) ∧
    (∀ (f g : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ),
      sigmaDiagBracketMode ℛ σ ((Polynomial.X : K[X]) • f) g m =
        if m = 0 then 0 else -((m : K) • sigmaDiagBracketMode ℛ σ f g (m - 1))) ∧
    (∀ ⦃i j : ZMod 2⦄ {f g : cderSigmaTauSubmodule ℛ σ σ},
      f.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ i → g.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ j →
        ∀ (m N : ℕ), (∀ k : ℕ, N ≤ k → sigmaDiagBracketMode ℛ σ g f (m + k) = 0) →
          sigmaDiagBracketMode ℛ σ f g m =
            -(Superalgebra.koszulSign i j •
              ∑ k ∈ Finset.range N, ((-1 : K) ^ (k + m) * (k.factorial : K)⁻¹) •
                ((Polynomial.X ^ k : K[X]) • sigmaDiagBracketMode ℛ σ g f (m + k)))) ∧
    (∀ ⦃i j : ZMod 2⦄ {f g : cderSigmaTauSubmodule ℛ σ σ},
      f.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ i → g.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ j →
        ∀ (h : cderSigmaTauSubmodule ℛ σ σ) (m n : ℕ),
          sigmaDiagBracketMode ℛ σ f (sigmaDiagBracketMode ℛ σ g h n) m =
            (∑ k ∈ Finset.range (m + 1), (m.choose k : K) •
              sigmaDiagBracketMode ℛ σ (sigmaDiagBracketMode ℛ σ f g k) h (m + n - k)) +
            Superalgebra.koszulSign i j •
              sigmaDiagBracketMode ℛ σ g (sigmaDiagBracketMode ℛ σ f h m) n) ∧
    (∀ (f g : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ),
      ((sigmaDiagEquiv ℛ σ (sigmaDiagBracketMode ℛ σ f g m) : ConformalLinearMap K ℛ ℛ)) =
        ConformalLinearMap.gcBracketMode ℛ (sigmaDiagEquiv ℛ σ f).1
          (sigmaDiagEquiv ℛ σ g).1 m) := by
  have hphi_br : ∀ (f g : cderSigmaTauSubmodule ℛ σ σ) (m : ℕ),
      (sigmaDiagEquiv ℛ σ (sigmaDiagBracketMode ℛ σ f g m)).1 =
        ConformalLinearMap.gcBracketMode ℛ (sigmaDiagEquiv ℛ σ f).1
          (sigmaDiagEquiv ℛ σ g).1 m :=
    fun _ _ _ ↦ congrArg Subtype.val ((sigmaDiagEquiv ℛ σ).apply_symm_apply _)
  have hphi_at : ∀ {θ : ZMod 2} {d : cderSigmaTauSubmodule ℛ σ σ},
      d.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ θ →
        (sigmaDiagEquiv ℛ σ d).1 ∈ cderSigmaAtSubmodule ℛ 1 θ := fun hd ↦ by
    have h := compAutLeft_mem_cderSigmaTauAt_br ℛ (ρ := σ⁻¹) hd; rwa [inv_mul_cancel] at h
  have hphi_gr : ∀ {θ : ZMod 2} {d : cderSigmaTauSubmodule ℛ σ σ},
      d.1 ∈ cderSigmaTauAtSubmodule ℛ σ σ θ →
        (sigmaDiagEquiv ℛ σ d).1 ∈ ConformalLinearMap.chomGrading ℛ ℛ θ := fun hd ↦ (hphi_at hd).1
  have hphi_smul : ∀ (c : K) (d : cderSigmaTauSubmodule ℛ σ σ),
      (sigmaDiagEquiv ℛ σ (c • d)).1 = c • (sigmaDiagEquiv ℛ σ d).1 := fun c d ↦ by
    rw [← algebraMap_smul K[X] c d, (sigmaDiagEquiv ℛ σ).map_smul, Submodule.coe_smul,
      algebraMap_smul K[X] c]
  have hphi_zsmul : ∀ (u : ℤˣ) (d : cderSigmaTauSubmodule ℛ σ σ),
      (sigmaDiagEquiv ℛ σ (u • d)).1 = u • (sigmaDiagEquiv ℛ σ d).1 :=
    fun u _ ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hphi_br⟩
  · intro f₁ f₂ g m; apply (sigmaDiagEquiv ℛ σ).injective; apply Subtype.ext
    simp only [map_add, Submodule.coe_add, hphi_br, ConformalLinearMap.gcBracketMode_add_left]
  · intro f g₁ g₂ m; apply (sigmaDiagEquiv ℛ σ).injective; apply Subtype.ext
    simp only [map_add, Submodule.coe_add, hphi_br, ConformalLinearMap.gcBracketMode_add_right]
  · intro c f g m; apply (sigmaDiagEquiv ℛ σ).injective; apply Subtype.ext
    rw [hphi_smul, hphi_br, hphi_br, hphi_smul, ConformalLinearMap.gcBracketMode_smul_left]
  · intro c f g m; apply (sigmaDiagEquiv ℛ σ).injective; apply Subtype.ext
    rw [hphi_smul, hphi_br, hphi_br, hphi_smul, ConformalLinearMap.gcBracketMode_smul_right]
  · intro i j f g hf hg m
    have hbr := prop_2_4_bracket_mem ℛ (hphi_at hf) (hphi_at hg) (by simp)
      (by ext n a; simp) (by ext n a; simp) m
    rw [mul_one] at hbr; have hback := compAutLeft_mem_cderSigmaTauAt_br ℛ (ρ := σ) hbr
    rwa [mul_one, ← hphi_br, sigmaDiagEquiv_apply, ← compAutLeft_mul_br, mul_inv_cancel,
      compAutLeft_one_br] at hback
  · intro f g m; apply (sigmaDiagEquiv ℛ σ).injective; apply Subtype.ext
    have hX : (sigmaDiagEquiv ℛ σ ((Polynomial.X : K[X]) • f)).1 =
        (Polynomial.X : K[X]) • (sigmaDiagEquiv ℛ σ f).1 := by
      rw [(sigmaDiagEquiv ℛ σ).map_smul]; rfl
    rw [hphi_br, hX, ConformalLinearMap.gcBracketMode_partial_left]
    split_ifs; · simp
    · rw [map_neg, Submodule.coe_neg, hphi_smul, hphi_br]
  · intro i j f g hf hg m N hN; apply (sigmaDiagEquiv ℛ σ).injective; apply Subtype.ext
    have hN' : ∀ k : ℕ, N ≤ k → ConformalLinearMap.gcBracketMode ℛ
        (sigmaDiagEquiv ℛ σ g).1 (sigmaDiagEquiv ℛ σ f).1 (m + k) = 0 :=
      fun k hk ↦ by rw [← hphi_br, hN k hk, map_zero, Submodule.coe_zero]
    rw [hphi_br, ConformalLinearMap.gcBracketMode_skew ℛ (hphi_gr hf) (hphi_gr hg) m N hN']
    simp only [map_neg, Submodule.coe_neg, hphi_zsmul, map_sum, Submodule.coe_sum]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hphi_smul, (sigmaDiagEquiv ℛ σ).map_smul, Submodule.coe_smul, hphi_br]
  · intro i j f g hf hg h m n; apply (sigmaDiagEquiv ℛ σ).injective; apply Subtype.ext
    simp only [hphi_br, map_add, Submodule.coe_add, map_sum, Submodule.coe_sum, hphi_zsmul]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hphi_smul, hphi_br, hphi_br]]
    exact ConformalLinearMap.gcBracketMode_jacobi ℛ (hphi_gr hf) (hphi_gr hg)
      (sigmaDiagEquiv ℛ σ h).1 m n

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem conformalLinearMap_annihilator_mem_partial
    (h : ConformalLinearMap K ℛ ℛ) {y : R} (hy : ∀ n : ℕ, h.nMap n y = 0) (n : ℕ) :
    h.nMap n ((Polynomial.X : K[X]) • y) = 0 := by
  have hp := h.partial_comm n y
  rw [hy n, smul_zero, zero_sub] at hp
  have hrhs : (if n = 0 then (0 : R) else -((n : K) • h.nMap (n - 1) y)) = 0 := by
    split_ifs <;> simp [hy (n - 1)]
  rw [hrhs, neg_eq_zero] at hp
  exact hp

private noncomputable def conformalLinearMapAnnSubmodule (h : ConformalLinearMap K ℛ ℛ) :
    Submodule K[X] R where
  carrier := {y : R | ∀ n : ℕ, h.nMap n y = 0}
  add_mem' hx hy n := by simp [hx n, hy n]
  zero_mem' n := by simp
  smul_mem' p {y} hy := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro n
      rw [add_smul, map_add, hp n, hq n, add_zero]
    | monomial k c =>
      intro n
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
        algebraMap_smul K[X] c, map_smul]
      suffices hX : ∀ r m : ℕ, h.nMap m ((Polynomial.X ^ r : K[X]) • y) = 0 by
        rw [hX k n, smul_zero]
      intro r
      induction r with
      | zero => intro m; simpa using hy m
      | succ r ihr =>
        intro m
        rw [pow_succ', mul_smul]
        exact conformalLinearMap_annihilator_mem_partial ℛ h ihr m

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem leftCompMode_eventually_zero_of_point
    (f g : ConformalLinearMap K ℛ ℛ) (y : R) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → (ConformalLinearMap.leftCompMode ℛ f g m).nMap n y = 0 := by
  classical
  obtain ⟨Ng, hNg⟩ := g.nMap_eventually_zero y
  let Mf : ℕ := (Finset.range Ng).sup fun s ↦ Classical.choose (f.nMap_eventually_zero (g.nMap s y))
  refine ⟨Ng + Mf, fun m n hm ↦ ?_⟩
  simp only [ConformalLinearMap.leftCompMode_nMap]
  apply Finset.sum_eq_zero
  intro r hr
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hmr : Ng ≤ m - r + n
  · rw [hNg (m - r + n) hmr, map_zero, smul_zero]
  · have hs_lt : m - r + n < Ng := Nat.lt_of_not_ge hmr
    have hr_ge : Classical.choose (f.nMap_eventually_zero (g.nMap (m - r + n) y)) ≤ r := by
      have hsup : Classical.choose (f.nMap_eventually_zero (g.nMap (m - r + n) y)) ≤ Mf :=
        Finset.le_sup (f := fun s ↦ Classical.choose (f.nMap_eventually_zero (g.nMap s y)))
          (Finset.mem_range.mpr hs_lt)
      omega
    rw [Classical.choose_spec (f.nMap_eventually_zero (g.nMap (m - r + n) y)) r hr_ge, smul_zero]

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem rightCompMode_eventually_zero_of_point
    (f g : ConformalLinearMap K ℛ ℛ) (y : R) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → (ConformalLinearMap.rightCompMode ℛ f g m).nMap n y = 0 := by
  classical
  obtain ⟨Nf, hNf⟩ := f.nMap_eventually_zero y
  let Mg : ℕ := (Finset.range Nf).sup fun r ↦ Classical.choose (g.nMap_eventually_zero (f.nMap r y))
  refine ⟨Nf + Mg, fun m n hm ↦ ?_⟩
  simp only [ConformalLinearMap.rightCompMode_nMap]
  apply Finset.sum_eq_zero
  intro r hr
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hrf : Nf ≤ r
  · rw [hNf r hrf, map_zero, smul_zero]
  · have hr_lt : r < Nf := Nat.lt_of_not_ge hrf
    have hmn_ge : Classical.choose (g.nMap_eventually_zero (f.nMap r y)) ≤ m - r + n := by
      have hsup : Classical.choose (g.nMap_eventually_zero (f.nMap r y)) ≤ Mg :=
        Finset.le_sup (f := fun r ↦ Classical.choose (g.nMap_eventually_zero (f.nMap r y)))
          (Finset.mem_range.mpr hr_lt)
      omega
    rw [Classical.choose_spec (g.nMap_eventually_zero (f.nMap r y)) (m - r + n) hmn_ge, smul_zero]

private theorem gcBracketMode_eventually_zero [Module.Finite K[X] R]
    (f g : ConformalLinearMap K ℛ ℛ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ConformalLinearMap.gcBracketMode ℛ f g m = 0 := by
  classical
  obtain ⟨S, hS⟩ := ‹Module.Finite K[X] R›.fg_top
  let B : (S × ZMod 2 × ZMod 2) → ℕ := fun p ↦
    max
      (Classical.choose (leftCompMode_eventually_zero_of_point ℛ
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) p.2.1 f)
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) p.2.2 g) p.1.1))
      (Classical.choose (rightCompMode_eventually_zero_of_point ℛ
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) p.2.1 f)
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) p.2.2 g) p.1.1))
  refine ⟨(Finset.univ : Finset (S × ZMod 2 × ZMod 2)).sup B, fun m hm ↦ ?_⟩
  ext n a
  rw [ConformalLinearMap.zero_nMap]
  have hsub :
      (⊤ : Submodule K[X] R) ≤
        conformalLinearMapAnnSubmodule ℛ (ConformalLinearMap.gcBracketMode ℛ f g m) := by
    rw [← hS, Submodule.span_le]
    intro y hy q
    rw [ConformalLinearMap.gcBracketMode_def]
    have hzero_term : ∀ i j : ZMod 2,
        ((ConformalLinearMap.leftCompMode ℛ
            (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
            (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m -
          Superalgebra.koszulSign i j •
            ConformalLinearMap.rightCompMode ℛ
              (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
              (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap q y) = 0 := by
      intro i j
      have hle : B (⟨y, hy⟩, i, j) ≤ m :=
        (Finset.le_sup (f := B) (Finset.mem_univ (⟨y, hy⟩, i, j))).trans hm
      have hL := Classical.choose_spec (leftCompMode_eventually_zero_of_point ℛ
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) y)
        m q ((le_max_left _ _).trans hle)
      have hR := Classical.choose_spec (rightCompMode_eventually_zero_of_point ℛ
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) y)
        m q ((le_max_right _ _).trans hle)
      have hR_smul : (Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ
          (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
          (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap q y = 0 := by
        rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with hs | hs <;> simp [hs, hR]
      simp only [ConformalLinearMap.sub_nMap, hL, hR_smul, sub_zero]
    have hsum : (∑ i : ZMod 2, ∑ j : ZMod 2,
        (ConformalLinearMap.leftCompMode ℛ
            (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
            (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m -
          Superalgebra.koszulSign i j •
            ConformalLinearMap.rightCompMode ℛ
              (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
              (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m)).nMap q y =
        ∑ i : ZMod 2, ∑ j : ZMod 2,
          ((ConformalLinearMap.leftCompMode ℛ
              (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
              (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m -
            Superalgebra.koszulSign i j •
              ConformalLinearMap.rightCompMode ℛ
                (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
                (Superalgebra.proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap q y) :=
      rfl
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero_term i j
  exact hsub Submodule.mem_top n

/-- **Proposition 2.2 (local finiteness `(C0)`)**: when `R` is finitely
generated as a `K[X]`-module (`[Module.Finite K[X] R]`), the transferred `λ`-bracket on
`CDer_{σ,σ}(R)` satisfies `(C0)`: `[f_{(m)} g]^σ = 0` for `m ≫ 0`. -/
theorem prop_2_2_c0_finite [Module.Finite K[X] R] (σ : ConformalAut K ℛ)
    (f g : cderSigmaTauSubmodule ℛ σ σ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → sigmaDiagBracketMode ℛ σ f g m = 0 := by
  obtain ⟨N, hN⟩ := gcBracketMode_eventually_zero ℛ
    (sigmaDiagEquiv ℛ σ f).1 (sigmaDiagEquiv ℛ σ g).1
  refine ⟨N, fun m hm ↦ ?_⟩
  apply (sigmaDiagEquiv ℛ σ).injective
  apply Subtype.ext
  have hphi_br :
      ((sigmaDiagEquiv ℛ σ (sigmaDiagBracketMode ℛ σ f g m) : ConformalLinearMap K ℛ ℛ)) =
        ConformalLinearMap.gcBracketMode ℛ
          (sigmaDiagEquiv ℛ σ f).1 (sigmaDiagEquiv ℛ σ g).1 m :=
    congrArg Subtype.val ((sigmaDiagEquiv ℛ σ).apply_symm_apply _)
  rw [hphi_br, hN m hm, map_zero, Submodule.coe_zero]

end

end Papers.arxiv_2105_09292
