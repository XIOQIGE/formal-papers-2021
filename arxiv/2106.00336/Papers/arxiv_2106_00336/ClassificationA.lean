module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_00336.CentralExtensionsHigh
public import Papers.arxiv_2106_00336.CentralExtensionsLow
public import Papers.arxiv_2106_00336.CentralExtensionsParam
public import Papers.arxiv_2106_00336.CentralExtensionsParam05

import Mathlib.Tactic.FinCases

/-!
# Main Theorem A: Algebraic Classification of 4D Nilpotent Left-Symmetric Algebras

Formalization of Section 1.5 (**Theorem A**) of Adashev–Kaygorodov–Khudoyberdiyev–Sattarov
(`arXiv:2106.00336`, `main.tex:1049-1126`):

Every complex 4-dimensional nilpotent left-symmetric algebra is either a Novikov algebra or
isomorphic to one of the 24 non-Novikov models/families `L^4_{01}`–`L^4_{24}` (with `λ ≠ 0`
on `L^4_{11}`–`L^4_{16}` and `λ ∉ {0, 1}` on `L^4_{24}`). Pairwise distinctness and the exact
parameter coincidences are proved in `ClassificationADistinct.lean`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Papers.arxiv_2106_00336

public section

/-! ### 1. Transport of Identities, Nilpotency, and Non-Split Central Extensions -/

section Transport

/-- Novikov right-commutativity transfers along a non-unital algebra equivalence. -/
theorem isNovikovMul_of_nonUnitalAlgEquiv {K A B : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (hA : IsNovikovMul A) : IsNovikovMul B :=
  (isNovikovMul_iff B).mpr fun x y z ↦ by
    apply e.symm.injective
    simp only [map_mul]
    exact (isNovikovMul_iff A).mp hA (e.symm x) (e.symm y) (e.symm z)

/-- Novikov right-commutativity is invariant under non-unital algebra equivalences. -/
theorem isNovikovMul_congr {K A B : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) : IsNovikovMul A ↔ IsNovikovMul B :=
  ⟨isNovikovMul_of_nonUnitalAlgEquiv e, isNovikovMul_of_nonUnitalAlgEquiv e.symm⟩

/-- Inside `nilpotentLeftSymmVariety ℂ n`, membership in `nilpotentNovikovVariety ℂ n` is
equivalent to `IsNovikovMul c.Alg`. -/
theorem mem_nilpotentNovikovVariety_iff_isNovikovMul {n : ℕ} {c : AlgStruct ℂ n}
    (hc : c ∈ nilpotentLeftSymmVariety ℂ n) :
    c ∈ nilpotentNovikovVariety ℂ n ↔ IsNovikovMul c.Alg := by
  obtain ⟨hls, hnil⟩ := mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc
  rw [mem_nilpotentNovikovVariety_iff_lowerCentral, isNovikovMul_iff]
  exact ⟨fun h ↦ h.2.1, fun hrc ↦ ⟨hls, hrc, hnil⟩⟩

private lemma lowerCentralSubmodule_map_le {K A B : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (f : A →ₙₐ[K] B) (k : ℕ) :
    (NonAssocAlg.lowerCentralSubmodule K A k).map
        ({ toFun := f, map_add' := f.map_add', map_smul' := f.map_smul' } : A →ₗ[K] B) ≤
      NonAssocAlg.lowerCentralSubmodule K B k := by
  let fL : A →ₗ[K] B := { toFun := f, map_add' := f.map_add', map_smul' := f.map_smul' }
  have hmul (I J : Submodule K A) : (NonAssocAlg.mulSubmodule K I J).map fL ≤
      NonAssocAlg.mulSubmodule K (I.map fL) (J.map fL) := by
    rw [NonAssocAlg.mulSubmodule_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [show fL (x * y) = fL x * fL y from map_mul f x y]
    exact NonAssocAlg.mul_mem_mulSubmodule
      (Submodule.mem_map_of_mem (f := fL) hx) (Submodule.mem_map_of_mem (f := fL) hy)
  induction k with
  | zero =>
    rw [NonAssocAlg.lowerCentralSubmodule_zero, NonAssocAlg.lowerCentralSubmodule_zero]
    exact le_top
  | succ k ih =>
    rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_succ,
      Submodule.map_sup]
    exact sup_le_sup
      ((hmul (NonAssocAlg.lowerCentralSubmodule K A k) ⊤).trans
        (NonAssocAlg.mulSubmodule_mono ih le_top))
      ((hmul ⊤ (NonAssocAlg.lowerCentralSubmodule K A k)).trans
        (NonAssocAlg.mulSubmodule_mono le_top ih))

private lemma lowerCentralSubmodule_eq_bot_of_surjective {K A B : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (f : A →ₙₐ[K] B) (hsurj : Function.Surjective f) (k : ℕ)
    (hA : NonAssocAlg.lowerCentralSubmodule K A k = ⊥) :
    NonAssocAlg.lowerCentralSubmodule K B k = ⊥ := by
  let fL : A →ₗ[K] B := { toFun := f, map_add' := f.map_add', map_smul' := f.map_smul' }
  have hmap : ∀ j, (NonAssocAlg.lowerCentralSubmodule K A j).map fL =
      NonAssocAlg.lowerCentralSubmodule K B j := fun j ↦ by
    induction j with
    | zero =>
      rw [NonAssocAlg.lowerCentralSubmodule_zero, NonAssocAlg.lowerCentralSubmodule_zero,
        Submodule.map_top, LinearMap.range_eq_top]
      exact hsurj
    | succ j ih =>
      have hmul (I J : Submodule K A) : (NonAssocAlg.mulSubmodule K I J).map fL =
          NonAssocAlg.mulSubmodule K (I.map fL) (J.map fL) := by
        rw [NonAssocAlg.mulSubmodule_def, NonAssocAlg.mulSubmodule_def, Submodule.map_span]
        congr 1; ext b; simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
          exact ⟨fL x, ⟨x, hx, rfl⟩, fL y, ⟨y, hy, rfl⟩, map_mul f x y⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, map_mul f x y⟩
      rw [NonAssocAlg.lowerCentralSubmodule_succ, NonAssocAlg.lowerCentralSubmodule_succ,
        Submodule.map_sup, hmul, hmul, ih, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  rw [← hmap k, hA, Submodule.map_bot]

private lemma lowerCentralSubmodule_eq_bot_of_injective {K A B : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (f : A →ₙₐ[K] B) (hinj : Function.Injective f) (k : ℕ)
    (hB : NonAssocAlg.lowerCentralSubmodule K B k = ⊥) :
    NonAssocAlg.lowerCentralSubmodule K A k = ⊥ := by
  let fL : A →ₗ[K] B := { toFun := f, map_add' := f.map_add', map_smul' := f.map_smul' }
  have hle := (lowerCentralSubmodule_map_le f k).trans hB.le
  rw [le_bot_iff] at hle
  exact eq_bot_iff.mpr fun x hx ↦ hinj (by
    have hx' : fL x ∈ (⊥ : Submodule K B) := hle ▸ Submodule.mem_map_of_mem hx
    simpa [fL] using (Submodule.mem_bot K).mp hx')

private lemma annihilator_finrank_pos {n : ℕ} {c : AlgStruct ℂ n} (hn : 0 < n)
    (hnil : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg n = ⊥) :
    0 < Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) := by
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  have h0 : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 0 ≠ ⊥ := by
    rw [NonAssocAlg.lowerCentralSubmodule_zero]; intro htop
    have hfin := finrank_algStruct_alg c
    rw [← finrank_top ℂ c.Alg, htop, finrank_bot] at hfin
    omega
  have hex : ∃ k < n, NonAssocAlg.lowerCentralSubmodule ℂ c.Alg k ≠ ⊥ ∧
      NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (k + 1) = ⊥ := by
    by_contra hnone; push Not at hnone
    have hall : ∀ k ≤ n, NonAssocAlg.lowerCentralSubmodule ℂ c.Alg k ≠ ⊥ := fun k hk ↦ by
      induction k with
      | zero => exact h0
      | succ k ih => exact hnone k hk (ih (Nat.le_of_succ_le hk))
    exact hall n le_rfl hnil
  rcases hex with ⟨k, _, hkne, hk1⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkne
  have hxA : x ∈ NonAssocAlgebra.annihilator ℂ c.Alg := by
    rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
    have hl : x * y ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (k + 1) := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ]
      exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hx Submodule.mem_top)
    have hr : y * x ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (k + 1) := by
      rw [NonAssocAlg.lowerCentralSubmodule_succ]
      exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hx)
    rw [hk1, Submodule.mem_bot] at hl hr; exact ⟨hl, hr⟩
  have hne : NonAssocAlgebra.annihilator ℂ c.Alg ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hxA; exact hx0 hxA
  exact Nat.pos_of_ne_zero fun hz ↦ hne (Submodule.finrank_eq_zero.mp hz)

/-- Transport a bilinear map `θ : A →ₗ[K] A →ₗ[K] V` along an algebra equivalence `e : A ≃ₙₐ[K] B`.
-/
@[expose] noncomputable def transportCocycle {K A B V : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    [AddCommGroup V] [Module K V] (e : A ≃ₙₐ[K] B) (θ : A →ₗ[K] A →ₗ[K] V) :
    B →ₗ[K] B →ₗ[K] V :=
  LinearMap.mk₂ K (fun x y ↦ θ (e.symm x) (e.symm y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

@[simp] theorem transportCocycle_apply {K A B V : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    [AddCommGroup V] [Module K V] (e : A ≃ₙₐ[K] B) (θ : A →ₗ[K] A →ₗ[K] V) (x y : B) :
    transportCocycle e θ x y = θ (e.symm x) (e.symm y) := rfl

/-- Canonical equivalence `CentralExtension θ ≃ₙₐ[K] CentralExtension (transportCocycle e θ)`. -/
@[expose] noncomputable def centralExtensionEquivTransport {K A B V : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    [AddCommGroup V] [Module K V] (e : A ≃ₙₐ[K] B) (θ : A →ₗ[K] A →ₗ[K] V) :
    CentralExtension θ ≃ₙₐ[K] CentralExtension (transportCocycle e θ) where
  toFun p := ⟨e p.fst, p.snd⟩
  invFun q := ⟨e.symm q.fst, q.snd⟩
  left_inv p := CentralExtension.ext (e.symm_apply_apply p.fst) rfl
  right_inv q := CentralExtension.ext (e.apply_symm_apply q.fst) rfl
  map_add' _ _ := CentralExtension.ext (map_add e _ _) rfl
  map_smul' _ _ := CentralExtension.ext (map_smul e _ _) rfl
  map_mul' p q := CentralExtension.ext (map_mul e p.fst q.fst) <| by
    rw [CentralExtension.mul_snd, CentralExtension.mul_snd, transportCocycle_apply,
      e.symm_apply_apply, e.symm_apply_apply]

/-- Transporting a cocycle along a base equivalence preserves `cocycles`. -/
theorem transportCocycle_mem_cocycles {K A B V : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    [AddCommGroup V] [Module K V] (e : A ≃ₙₐ[K] B) {θ : A →ₗ[K] A →ₗ[K] V}
    (hθ : θ ∈ cocycles K A V) : transportCocycle e θ ∈ cocycles K B V := by
  rw [mem_cocycles_iff] at hθ ⊢; intro x y z
  simpa [transportCocycle, map_mul] using hθ (e.symm x) (e.symm y) (e.symm z)

/-- Transporting a non-split cocycle along a base equivalence preserves
`nonSplitExtensionCocycles`. -/
theorem transportCocycle_mem_nonSplitExtensionCocycles {K A B V : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [AddCommGroup V] [Module K V] (e : A ≃ₙₐ[K] B) {θ : A →ₗ[K] A →ₗ[K] V}
    (hθ : θ ∈ nonSplitExtensionCocycles K A V) :
    transportCocycle e θ ∈ nonSplitExtensionCocycles K B V := by
  rw [mem_nonSplitExtensionCocycles_iff] at hθ ⊢
  refine ⟨transportCocycle_mem_cocycles e hθ.1, eq_bot_iff.mpr fun x ⟨hxθ, hxB⟩ ↦ ?_, ?_⟩
  · have hmem : e.symm x ∈ annihilatorBilin K θ ⊓ NonAssocAlgebra.annihilator K A := by
      refine ⟨mem_annihilatorBilin_iff.mpr fun a ↦ ?_, ?_⟩
      · have h := (mem_annihilatorBilin_iff.mp hxθ) (e a)
        simpa [transportCocycle] using h
      · exact NonAssocAlgebra.annihilator_map e.symm ▸ Submodule.mem_map_of_mem hxB
    rw [hθ.2.1, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot K).mpr (e.symm.injective (by simpa using hmem))
  · rw [isNonSplitCentralExtension_iff,
      ← hasAnnihilatorComponent_congr (centralExtensionEquivTransport e θ),
      ← isNonSplitCentralExtension_iff]
    exact hθ.2.2

end Transport

/-! ### 2. Split Extensions and Reduction to 3D Non-Novikov Central Extensions -/

section Classification

/-- Every 4-dimensional complex nilpotent left-symmetric algebra admitting a nonzero annihilator
component is Novikov (`IsNovikovMul c.Alg`). -/
theorem isNovikovMul_of_hasAnnihilatorComponent {c : AlgStruct ℂ 4}
    (hc : c ∈ nilpotentLeftSymmVariety ℂ 4) (hs : HasAnnihilatorComponent ℂ c.Alg) :
    IsNovikovMul c.Alg := by
  rcases (hasAnnihilatorComponent_iff ℂ c.Alg).mp hs with ⟨I, hIne, hcI⟩
  rcases (isAnnihilatorComponent_iff ℂ c.Alg I).mp hcI with ⟨hIle, A₀, hCompl⟩
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  have hsum_fin := Submodule.finrank_add_eq_of_isCompl hCompl
  rw [finrank_algStruct_alg c] at hsum_fin
  have hIpos : 0 < Module.finrank ℂ I :=
    Nat.pos_of_ne_zero fun hz ↦ hIne (Submodule.finrank_eq_zero.mp hz)
  have hA₀_le : Module.finrank ℂ A₀ ≤ 3 := by
    change Module.finrank ℂ A₀.toSubmodule ≤ 3; omega
  by_cases hA₀_zero : Module.finrank ℂ A₀ = 0
  · have hA₀_bot : A₀.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hA₀_zero
    have hItop : I = ⊤ := by simpa [hA₀_bot] using hCompl.sup_eq_top
    refine (isNovikovMul_iff c.Alg).mpr fun x y z ↦ ?_
    have hx := NonAssocAlgebra.mem_annihilator_iff.mp
      (hIle (hItop.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ c.Alg))))
    simp [(hx y).1, (hx z).1]
  · have hA₀_pos : 0 < Module.finrank ℂ A₀ := Nat.pos_of_ne_zero hA₀_zero
    let _ : Module.Finite ℂ A₀ := inferInstanceAs (Module.Finite ℂ A₀.toSubmodule)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℂ A₀ = m := ⟨_, rfl⟩
    have hm_le : m ≤ 3 := hm ▸ hA₀_le
    have hm_pos : 0 < m := hm ▸ hA₀_pos
    obtain ⟨c₀, ⟨e₀⟩⟩ := exists_algStruct_algEquiv (K := ℂ) (A := A₀) hm
    obtain ⟨hc_ls, hc_nil⟩ := mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc
    have hc₀_ls : LinearMap.IsLeftSymmetric c₀.toBilinMap := by
      rw [← satisfiesIdentity_leftSymmIdentity_alg_iff, satisfiesIdentity_leftSymmIdentity_iff]
      intro x y z
      apply e₀.symm.injective
      simp only [map_sub, map_mul]
      apply Subtype.ext
      exact LinearMap.BilinAlg.ext (hc_ls _ _ _)
    have hA₀_nil4 : NonAssocAlg.lowerCentralSubmodule ℂ A₀ 4 = ⊥ :=
      lowerCentralSubmodule_eq_bot_of_injective
        ({ toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
           map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : A₀ →ₙₐ[ℂ] c.Alg)
        Subtype.val_injective 4 hc_nil
    have hc₀_nil4 : NonAssocAlg.lowerCentralSubmodule ℂ c₀.Alg 4 = ⊥ :=
      lowerCentralSubmodule_eq_bot_of_surjective e₀.toNonUnitalAlgHom e₀.surjective 4 hA₀_nil4
    have hc₀_nilAlg : NonAssocAlg.IsNilpotentAlg ℂ c₀.Alg := ⟨4, hc₀_nil4⟩
    have hc₀_nil : NonAssocAlg.lowerCentralSubmodule ℂ c₀.Alg m = ⊥ := by
      let _ : Module.Finite ℂ c₀.Alg := Module.Finite.of_basis c₀.basis
      simpa [finrank_algStruct_alg c₀] using
        NonAssocAlg.isNilpotentAlg_iff_lowerCentralSubmodule_finrank_eq_bot.mp hc₀_nilAlg
    have hc₀_var : c₀ ∈ nilpotentLeftSymmVariety ℂ m :=
      mem_nilpotentLeftSymmVariety_iff_lowerCentral.mpr ⟨hc₀_ls, hc₀_nil⟩
    have hNov_c₀ : IsNovikovMul c₀.Alg := by
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm_cases with rfl | rfl | rfl
      · exact (mem_nilpotentNovikovVariety_iff_isNovikovMul hc₀_var).mp
          (nilpotentLeftSymmVariety_eq_nilpotentNovikovVariety_le_three.1 ▸ hc₀_var)
      · exact (mem_nilpotentNovikovVariety_iff_isNovikovMul hc₀_var).mp
          (nilpotentLeftSymmVariety_eq_nilpotentNovikovVariety_le_three.2.1 ▸ hc₀_var)
      · exact (mem_nilpotentNovikovVariety_iff_isNovikovMul hc₀_var).mp
          (nilpotentLeftSymmVariety_eq_nilpotentNovikovVariety_le_three.2.2 ▸ hc₀_var)
    have hNov_A₀ : IsNovikovMul A₀ := (isNovikovMul_congr e₀).mpr hNov_c₀
    refine (isNovikovMul_iff c.Alg).mpr fun x y z ↦ ?_
    obtain ⟨ax, hax, ix, hix, rfl⟩ := Submodule.mem_sup.mp (hCompl.sup_eq_top.symm ▸
      Submodule.mem_top : x ∈ A₀.toSubmodule ⊔ I)
    obtain ⟨ay, hay, iy, hiy, rfl⟩ := Submodule.mem_sup.mp (hCompl.sup_eq_top.symm ▸
      Submodule.mem_top : y ∈ A₀.toSubmodule ⊔ I)
    obtain ⟨az, haz, iz, hiz, rfl⟩ := Submodule.mem_sup.mp (hCompl.sup_eq_top.symm ▸
      Submodule.mem_top : z ∈ A₀.toSubmodule ⊔ I)
    have hixA := NonAssocAlgebra.mem_annihilator_iff.mp (hIle hix)
    have hiyA := NonAssocAlgebra.mem_annihilator_iff.mp (hIle hiy)
    have hizA := NonAssocAlgebra.mem_annihilator_iff.mp (hIle hiz)
    have hL : (ax + ix) * (ay + iy) = ax * ay := by
      rw [add_mul, mul_add, mul_add, (hixA ay).1, (hixA iy).1, (hiyA ax).2]; simp
    have hR : (ax + ix) * (az + iz) = ax * az := by
      rw [add_mul, mul_add, mul_add, (hixA az).1, (hixA iz).1, (hizA ax).2]; simp
    rw [hL, hR, mul_add, mul_add, (hizA (ax * ay)).2, (hiyA (ax * az)).2, add_zero, add_zero]
    exact congrArg Subtype.val
      ((isNovikovMul_iff A₀).mp hNov_A₀ ⟨ax, hax⟩ ⟨ay, hay⟩ ⟨az, haz⟩)

private lemma not_isNovikovMul_of_subsingleton_base {A V : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [AddCommGroup V] [Module ℂ V] (hsub : Subsingleton A)
    (θ : A →ₗ[ℂ] A →ₗ[ℂ] V) : IsNovikovMul (CentralExtension θ) :=
  (isNovikovMul_iff (CentralExtension θ)).mpr fun p q r ↦ by
    have hp : p.fst = 0 := Subsingleton.elim _ _
    have hq : q.fst = 0 := Subsingleton.elim _ _
    have hr : r.fst = 0 := Subsingleton.elim _ _
    ext <;> simp [hp, hq, hr]

private lemma isNovikovMul_of_algStruct_le_two {d : ℕ} (hd : d = 1 ∨ d = 2)
    {c : AlgStruct ℂ d} (hc : c ∈ nilpotentLeftSymmVariety ℂ d)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] V}
    (hθ : θ ∈ cocycles ℂ c.Alg V) : IsNovikovMul (CentralExtension θ) := by
  rcases hd with rfl | rfl
  · obtain rfl := dim1_nilpotent_lsa_classification hc
    exact zeroAlg_centralExtension_isNovikovMul 1 hθ
  · rcases dim2_nilpotent_lsa_classification hc with ⟨g, hg⟩ | ⟨g, hg⟩
    · have ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp ⟨g, hg⟩
      exact (isNovikovMul_congr (centralExtensionEquivTransport e θ)).mpr
        (zeroAlg_centralExtension_isNovikovMul 2 (transportCocycle_mem_cocycles e hθ))
    · have ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp ⟨g, hg⟩
      exact (isNovikovMul_congr (centralExtensionEquivTransport e θ)).mpr
        (L2s_01_centralExtension_isNovikovMul (transportCocycle_mem_cocycles e hθ))

/-- **Main Theorem A (Algebraic Classification of 4D Complex Nilpotent LSAs,
`main.tex:1049-1126`)**: every 4-dimensional complex nilpotent left-symmetric algebra is either
a Novikov algebra or isomorphic to one of the 24 non-Novikov models/families `L^4_{01}`–`L^4_{24}`
(with `λ ≠ 0` on `L^4_{11}`–`L^4_{16}` and `λ ∉ {0, 1}` on `L^4_{24}`). -/
theorem theoremA_algebraic_classification {c : AlgStruct ℂ 4}
    (hc : c ∈ nilpotentLeftSymmVariety ℂ 4) :
    c ∈ nilpotentNovikovVariety ℂ 4 ∨
      Isomorphic c L4_01 ∨ Isomorphic c L4_02 ∨ Isomorphic c L4_03 ∨
      Isomorphic c L4_04 ∨ Isomorphic c L4_05 ∨ Isomorphic c L4_06 ∨
      Isomorphic c L4_07 ∨ Isomorphic c L4_08 ∨ Isomorphic c L4_09 ∨
      Isomorphic c L4_10 ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_11 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_12 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_13 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_14 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_15 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_16 lam)) ∨
      (∃ alpha : ℂ, Isomorphic c (L4_17 alpha)) ∨
      Isomorphic c L4_18 ∨ Isomorphic c L4_19 ∨ Isomorphic c L4_20 ∨
      (∃ alpha : ℂ, Isomorphic c (L4_21 alpha)) ∨
      (∃ alpha : ℂ, Isomorphic c (L4_22 alpha)) ∨
      (∃ lam alpha : ℂ, Isomorphic c (L4_23 lam alpha)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ lam ≠ 1 ∧ Isomorphic c (L4_24 lam)) := by
  by_cases hnov : c ∈ nilpotentNovikovVariety ℂ 4
  · exact Or.inl hnov
  right
  have hnotNov : ¬ IsNovikovMul c.Alg := fun h ↦
    hnov ((mem_nilpotentNovikovVariety_iff_isNovikovMul hc).mpr h)
  have hns : ¬ HasAnnihilatorComponent ℂ c.Alg := fun hs ↦
    hnotNov (isNovikovMul_of_hasAnnihilatorComponent hc hs)
  obtain ⟨hc_ls, hc_nil⟩ := mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  have hAnn_pos := annihilator_finrank_pos (by omega) hc_nil
  have hls_id : SatisfiesIdentity (leftSymmIdentity ℂ) c.Alg :=
    satisfiesIdentity_leftSymmIdentity_alg_iff.mpr hc_ls
  let _ : LeftPreLieRing c.Alg := leftPreLieRingOfSatisfiesIdentity hls_id
  let _ : LeftPreLieAlgebra ℂ c.Alg := leftPreLieAlgebraOfSatisfiesIdentity hls_id
  obtain ⟨A', _, _, V, _, _, θ, hdimA', hdimV, hθZ, hAnn, ⟨eExt⟩, ⟨eQuot⟩⟩ :=
    lemma1_annihilator_decomposition (K := ℂ) (A := c.Alg) hAnn_pos.ne'
  let _ : Module.Finite ℂ (AnnihilatorQuotient ℂ c.Alg) :=
    (AnnihilatorQuotient.toQuotient ℂ c.Alg).symm.finiteDimensional
  let _ : Module.Finite ℂ A' := (NonAssocAlgebra.toLinearEquiv eQuot).finiteDimensional
  have hθNS : θ ∈ nonSplitExtensionCocycles ℂ A' V := by
    rw [mem_nonSplitExtensionCocycles_iff]
    exact ⟨hθZ, inf_comm (annihilatorBilin ℂ θ) _ ▸ hAnn,
      (isNonSplitCentralExtension_iff ℂ _).mpr fun hs ↦
        hns ((hasAnnihilatorComponent_congr eExt).mpr hs)⟩
  have hθ_notNov : ¬ IsNovikovMul (CentralExtension θ) := fun h ↦
    hnotNov (isNovikovMul_of_nonUnitalAlgEquiv eExt.symm h)
  have hQuot_nil4 : NonAssocAlg.lowerCentralSubmodule ℂ (AnnihilatorQuotient ℂ c.Alg) 4 = ⊥ :=
    lowerCentralSubmodule_eq_bot_of_surjective (AnnihilatorQuotient.mkAlgHom ℂ c.Alg)
      AnnihilatorQuotient.mkAlgHom_surjective 4 hc_nil
  have hA'_nil4 : NonAssocAlg.lowerCentralSubmodule ℂ A' 4 = ⊥ :=
    lowerCentralSubmodule_eq_bot_of_surjective eQuot.toNonUnitalAlgHom eQuot.surjective 4
      hQuot_nil4
  have mkVar : ∀ {d : ℕ} {c' : AlgStruct ℂ d} (e : A' ≃ₙₐ[ℂ] c'.Alg),
      c' ∈ nilpotentLeftSymmVariety ℂ d := by
    intro d c' e
    refine mem_nilpotentLeftSymmVariety_iff_lowerCentral.mpr ⟨?_, ?_⟩
    · rw [← satisfiesIdentity_leftSymmIdentity_alg_iff]
      exact (satisfiesIdentity_congr e).mp
        (satisfiesIdentity_leftSymmIdentity_of_leftPreLieRing ℂ A')
    · have hc'_nil4 : NonAssocAlg.lowerCentralSubmodule ℂ c'.Alg 4 = ⊥ :=
        lowerCentralSubmodule_eq_bot_of_surjective e.toNonUnitalAlgHom e.surjective 4 hA'_nil4
      let _ : Module.Finite ℂ c'.Alg := Module.Finite.of_basis c'.basis
      simpa [finrank_algStruct_alg c'] using
        NonAssocAlg.isNilpotentAlg_iff_lowerCentralSubmodule_finrank_eq_bot.mp ⟨4, hc'_nil4⟩
  rw [finrank_algStruct_alg c] at hdimA'
  have hAnn_le : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) ≤ 4 :=
    (Submodule.finrank_le _).trans (finrank_algStruct_alg c).le
  have hm_cases : Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 4 ∨
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 3 ∨
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 2 ∨
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 1 := by omega
  rcases hm_cases with hm4 | hm3 | hm2 | hm1
  · have hdim0 : Module.finrank ℂ A' = 0 := by omega
    have hsub : Subsingleton A' := (subsingleton_iff_forall_eq 0).mpr fun x ↦ by
      rw [← finrank_top ℂ A'] at hdim0
      have htop : (⊤ : Submodule ℂ A') = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      exact (Submodule.mem_bot ℂ).mp (htop ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ A')))
    exact absurd (not_isNovikovMul_of_subsingleton_base hsub θ) hθ_notNov
  · have hdim1 : Module.finrank ℂ A' = 1 := by omega
    obtain ⟨c', ⟨e⟩⟩ := exists_algStruct_algEquiv (K := ℂ) (A := A') hdim1
    exact absurd ((isNovikovMul_congr (centralExtensionEquivTransport e θ)).mpr
      (isNovikovMul_of_algStruct_le_two (Or.inl rfl) (mkVar e)
        (transportCocycle_mem_cocycles e hθZ))) hθ_notNov
  · have hdim2 : Module.finrank ℂ A' = 2 := by omega
    obtain ⟨c', ⟨e⟩⟩ := exists_algStruct_algEquiv (K := ℂ) (A := A') hdim2
    exact absurd ((isNovikovMul_congr (centralExtensionEquivTransport e θ)).mpr
      (isNovikovMul_of_algStruct_le_two (Or.inr rfl) (mkVar e)
        (transportCocycle_mem_cocycles e hθZ))) hθ_notNov
  · have hdim3 : Module.finrank ℂ A' = 3 := by omega
    have hdimV1 : Module.finrank ℂ V = 1 := hdimV.trans hm1
    obtain ⟨c', ⟨e⟩⟩ := exists_algStruct_algEquiv (K := ℂ) (A := A') hdim3
    have hc' : c' ∈ nilpotentLeftSymmVariety ℂ 3 := mkVar e
    have liftDisj : ∀ {m : AlgStruct ℂ 3}, Isomorphic c' m →
        ∃ (ϑ : m.Alg →ₗ[ℂ] m.Alg →ₗ[ℂ] V),
          ϑ ∈ nonSplitExtensionCocycles ℂ m.Alg V ∧
          ¬ IsNovikovMul (CentralExtension ϑ) ∧
          Nonempty (c.Alg ≃ₙₐ[ℂ] CentralExtension ϑ) := by
      intro m hm
      obtain ⟨eM⟩ := isomorphic_iff_nonempty_algEquiv.mp hm
      let eTotal := e.trans eM
      exact ⟨transportCocycle eTotal θ, transportCocycle_mem_nonSplitExtensionCocycles eTotal hθNS,
        fun h ↦ hθ_notNov (isNovikovMul_of_nonUnitalAlgEquiv
          (centralExtensionEquivTransport eTotal θ).symm h),
        ⟨eExt.trans (centralExtensionEquivTransport eTotal θ)⟩⟩
    have liftIso {A : Type} [NonUnitalNonAssocRing A] [Module ℂ A] {t : AlgStruct ℂ 4}
        (Ec : c.Alg ≃ₙₐ[ℂ] A) (hE : Nonempty (A ≃ₙₐ[ℂ] t.Alg)) : Isomorphic c t :=
      isomorphic_iff_nonempty_algEquiv.mpr (hE.elim fun E ↦ ⟨Ec.trans E⟩)
    rcases dim3_nilpotent_lsa_classification hc' with
        h0 | h1 | h2 | h3 | ⟨lam, h4⟩ | h5 | ⟨lam, h6⟩
    · obtain ⟨e0⟩ := isomorphic_iff_nonempty_algEquiv.mp h0
      let eTotal := e.trans e0
      exact absurd ((isNovikovMul_congr (centralExtensionEquivTransport eTotal θ)).mpr
        (zeroAlg_centralExtension_isNovikovMul 3 (transportCocycle_mem_cocycles eTotal hθZ)))
        hθ_notNov
    · obtain ⟨ϑ, hϑNS, hϑNot, ⟨Ec⟩⟩ := liftDisj h1
      rcases L3s_01_nonNovikov_centralExtension_classification hdimV1 hϑNS hϑNot with
          hE | hE | hE | hE
      all_goals repeat (first | exact Or.inl (liftIso Ec hE) | apply Or.inr)
    · obtain ⟨ϑ, hϑNS, hϑNot, ⟨Ec⟩⟩ := liftDisj h2
      rcases L3s_02_nonNovikov_centralExtension_classification hdimV1 hϑNS hϑNot with
          hE | hE | hE | hE
      all_goals repeat (first | exact Or.inl (liftIso Ec hE) | apply Or.inr)
    · obtain ⟨ϑ, hϑNS, hϑNot, ⟨Ec⟩⟩ := liftDisj h3
      rcases L3s_03_nonNovikov_centralExtension_classification hdimV1 hϑNS hϑNot with hE | hE
      all_goals repeat (first | exact Or.inl (liftIso Ec hE) | apply Or.inr)
    · by_cases hl : lam = 0
      · subst hl
        obtain ⟨e0⟩ := isomorphic_iff_nonempty_algEquiv.mp h4
        let eTotal := e.trans e0
        exact absurd ((isNovikovMul_congr (centralExtensionEquivTransport eTotal θ)).mpr
          (L3s_04_zero_centralExtension_isNovikovMul
            (transportCocycle_mem_cocycles eTotal hθZ))) hθ_notNov
      · obtain ⟨ϑ, hϑNS, hϑNot, ⟨Ec⟩⟩ := liftDisj h4
        rcases L3s_04_nonNovikov_centralExtension_classification hl hdimV1 hϑNS hϑNot with
            hE | hE | hE | hE | hE | hE
        all_goals repeat (first | exact Or.inl ⟨lam, hl, liftIso Ec hE⟩ | apply Or.inr)
    · obtain ⟨ϑ, hϑNS, hϑNot, ⟨Ec⟩⟩ := liftDisj h5
      rcases L3s_05_nonNovikov_centralExtension_classification hdimV1 hϑNS hϑNot with
          ⟨a, hE⟩ | hE | hE | hE | ⟨a, hE⟩
      · repeat (first | exact Or.inl ⟨a, liftIso Ec hE⟩ | apply Or.inr)
      · repeat (first | exact Or.inl (liftIso Ec hE) | apply Or.inr)
      · repeat (first | exact Or.inl (liftIso Ec hE) | apply Or.inr)
      · repeat (first | exact Or.inl (liftIso Ec hE) | apply Or.inr)
      · repeat (first | exact Or.inl ⟨a, liftIso Ec hE⟩ | apply Or.inr)
    · obtain ⟨ϑ, hϑNS, hϑNot, ⟨Ec⟩⟩ := liftDisj h6
      rcases L3s_06_nonNovikov_centralExtension_classification lam hdimV1 hϑNS hϑNot with
          ⟨rfl, a, hE⟩ | ⟨a, hE⟩ | ⟨hl0, hl1, hE⟩
      · repeat (first | exact Or.inl ⟨a, liftIso Ec hE⟩ | apply Or.inr)
      · repeat (first | exact Or.inl ⟨lam, a, liftIso Ec hE⟩ | apply Or.inr)
      · repeat (first | exact ⟨lam, hl0, hl1, liftIso Ec hE⟩ | apply Or.inr)

end Classification

end

end Papers.arxiv_2106_00336
