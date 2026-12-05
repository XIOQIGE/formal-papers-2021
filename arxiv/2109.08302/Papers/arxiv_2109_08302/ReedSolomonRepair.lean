module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08302.ReedSolomonAux
public import Papers.arxiv_2109_08302.ArrayCodeRepair
public import Papers.arxiv_2109_08302.RackModel
public import Mathlib.Algebra.Field.ZMod

import Papers.arxiv_2109_08302.BlockVandermonde
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Rack-Aware Reed–Solomon UER Repair and Low-Access Schemes

Formalizes Section 3 of `arXiv:2109.08302v1` (*Rack-Aware MSR Codes with Multiple Erasure
Tolerance* by Jiaojiao Wang, Dabin Zheng, and Shenghua Li) from the finite-field tower hypotheses:

1. **Theorem 3.3 (``, lines 449–536)**: low-access UER repair in the dual basis
   (`exists_dualBasis_hasLowAccessRackAwareUERRepair_rackReedSolomon`) and UER `(h, d_bar)`-optimal
   repair for `rackReedSolomonArrayCode` and `rackReedSolomonDualArrayCode` in any `Fq`-basis.
2. **Theorem 3.4 (``, lines 539–545)**: two-stage low-access UER profile repair for
   `u - v < h ≤ u` with bandwidth `< (d_bar + 1) * h * (ℓ / s_bar)` and ratio `< 1 + 1 / s_bar`,
   plus linear-helper corollaries for `u - v < h ≤ u` and `u - v < h ≤ u - 1`.
3. **Non-degenerate `GaloisField` witnesses**: `exists_rsWitness_thm33`, `exists_rsWitness_thm34`.

All results are proved under standard Lean axioms. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2109_08302

/-! ### 1. Private transport, rack-combine, unpacking, and recovery helpers -/

section PrivateHelpers

private lemma hasRackAwareUERLinearRepair_of_nodeEquiv
    {F α₁ α₂ : Type*} [Semiring F] {n_bar u e_bar : ℕ}
    {C₁ : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α₁}
    {C₂ : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α₂}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)} {β : D → ℕ}
    (e : Fin n_bar × Fin u → (α₁ → F) ≃ₗ[F] (α₂ → F))
    (hmap : ∀ c ∈ C₂, (fun p ↦ (e p).symm (c p)) ∈ C₁)
    (hrep : HasRackAwareUERLinearRepair C₁ i_star F_fail D e_bar β) :
    HasRackAwareUERLinearRepair C₂ i_star F_fail D e_bar β := by
  rw [hasRackAwareUERLinearRepair_def] at hrep ⊢
  obtain ⟨hi_star, helper₁, recover₁, hrec₁⟩ := hrep
  let pullRack : ∀ i : D, (Fin u → α₂ → F) →ₗ[F] (Fin u → α₁ → F) := fun i ↦
    { toFun := fun v g ↦ (e (i.1, g)).symm (v g)
      map_add' := fun _ _ ↦ funext fun g ↦ map_add (e (i.1, g)).symm _ _
      map_smul' := fun _ _ ↦ funext fun g ↦ map_smul (e (i.1, g)).symm _ _ }
  refine ⟨hi_star, fun i ↦ (helper₁ i).comp (pullRack i),
    fun surv dl g ↦ e (i_star, g.1) (recover₁ (fun s ↦ (e (i_star, s.1)).symm (surv s)) dl g),
    fun c hc err herr ↦ ?_⟩
  funext g
  have hg := congrFun (hrec₁ (fun p ↦ (e p).symm (c p)) (hmap c hc) err herr) g
  change e (i_star, g.1) (recover₁ (fun s ↦ (e (i_star, s.1)).symm (c (i_star, s.1)))
    (fun i ↦ helper₁ i (fun g' ↦ (e (i.1, g')).symm (c (i.1, g'))) + err i) g) = c (i_star, g.1)
  rw [hg, LinearEquiv.apply_symm_apply]

private noncomputable def scaleUnitLinearEquiv {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    (u_unit : Kˣ) : K ≃ₗ[Fq] K where
  toFun x := (u_unit : K) * x
  invFun x := (↑u_unit⁻¹ : K) * x
  left_inv x := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [Algebra.smul_def, mul_left_comm]

private lemma transport_dualArray_to_array {Fq K α₁ α₂ : Type*} [Field Fq] [Field K] [Algebra Fq K]
    [Finite α₁] [Finite α₂] {n_bar u k e_bar : ℕ} {lam : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam γ))
    (b₁ : Module.Basis α₁ Fq K) (b₂ : Module.Basis α₂ Fq K)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)} {β : D → ℕ}
    (hrep : HasRackAwareUERLinearRepair (rackReedSolomonDualArrayCode (u := u) b₁ hΩ k)
      i_star F_fail D e_bar β) :
    HasRackAwareUERLinearRepair (rackReedSolomonArrayCode (u := u) b₂ lam γ k)
      i_star F_fail D e_bar β := by
  let _ : Fintype α₁ := Fintype.ofFinite α₁; let _ : Fintype α₂ := Fintype.ofFinite α₂
  refine hasRackAwareUERLinearRepair_of_nodeEquiv (fun p ↦ b₁.equivFun.symm.trans
    ((scaleUnitLinearEquiv (TauCeti.grsNodalUnit hΩ p)⁻¹).trans b₂.equivFun)) (fun y hy ↦ ?_) hrep
  obtain ⟨c, hc, hcy⟩ := mem_rackReedSolomonArrayCode_iff.mp hy
  refine mem_rackReedSolomonDualArrayCode_iff.mpr ⟨c, hc, fun p a ↦ ?_⟩
  have hby : b₂.equivFun.symm (y p) = c p := b₂.equivFun.injective (funext fun x ↦ by
    rw [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply, hcy p x])
  change b₁.repr ((TauCeti.grsNodalUnit hΩ p : K) * c p) a =
    b₁.equivFun ((TauCeti.grsNodalUnit hΩ p : K) * b₂.equivFun.symm (y p)) a
  rw [hby]; rfl

private lemma transport_dualArray_to_dualArray {Fq K α₁ α₂ : Type*} [Field Fq] [Field K]
    [Algebra Fq K] [Finite α₁] [Finite α₂] {n_bar u k e_bar : ℕ} {lam : Fin n_bar → K} {γ : K}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam γ))
    (b₁ : Module.Basis α₁ Fq K) (b₂ : Module.Basis α₂ Fq K)
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)} {β : D → ℕ}
    (hrep : HasRackAwareUERLinearRepair (rackReedSolomonDualArrayCode (u := u) b₁ hΩ k)
      i_star F_fail D e_bar β) :
    HasRackAwareUERLinearRepair (rackReedSolomonDualArrayCode (u := u) b₂ hΩ k)
      i_star F_fail D e_bar β := by
  let _ : Fintype α₁ := Fintype.ofFinite α₁; let _ : Fintype α₂ := Fintype.ofFinite α₂
  refine hasRackAwareUERLinearRepair_of_nodeEquiv (fun _ ↦ b₁.equivFun.symm.trans b₂.equivFun)
    (fun y hy ↦ ?_) hrep
  obtain ⟨c, hc, hcy⟩ := mem_rackReedSolomonDualArrayCode_iff.mp hy
  refine mem_rackReedSolomonDualArrayCode_iff.mpr ⟨c, hc, fun p a ↦ ?_⟩
  have hby : b₂.equivFun.symm (y p) = (TauCeti.grsNodalUnit hΩ p : K) * c p :=
    b₂.equivFun.injective (funext fun x ↦ by
      rw [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply, hcy p x])
  change b₁.repr ((TauCeti.grsNodalUnit hΩ p : K) * c p) a = b₁.equivFun (b₂.equivFun.symm (y p)) a
  rw [hby]; rfl

private noncomputable def mkRsRackCombine {Fq : Type*} [CommRing Fq] {u h ℓ' b : ℕ}
    (γ_Fq : Fq) (idxOf : Fin b → Fin h × Fin ℓ') :
    (Fin u → Fin ℓ' → Fq) →ₗ[Fq] (Fin b → Fq) where
  toFun acc idx :=
    let p := idxOf idx; ∑ g : Fin u, γ_Fq ^ ((g : ℕ) * (p.1 : ℕ)) * acc g p.2
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mkRsRackCombine_apply {Fq : Type*} [CommRing Fq] {u h ℓ' b : ℕ}
    (γ_Fq : Fq) (idxOf : Fin b → Fin h × Fin ℓ') (acc : Fin u → Fin ℓ' → Fq) (idx : Fin b) :
    mkRsRackCombine γ_Fq idxOf acc idx =
      ∑ g : Fin u, γ_Fq ^ ((g : ℕ) * ((idxOf idx).1 : ℕ)) * acc g (idxOf idx).2 := rfl

private noncomputable def unpackRsHelperVec {Fq Fi : Type*} [Field Fq] [Field Fi] [Algebra Fq Fi]
    [FiniteDimensional Fq Fi] [Algebra.IsSeparable Fq Fi] {p_star p_i ℓ' : ℕ}
    (ε : Module.Basis (Fin p_star) Fq Fi) (hprod : p_star * p_i = ℓ')
    (v : Fin ℓ' → Fq) (j : Fin p_i) : Fi :=
  ∑ t : Fin p_star, (v (Fin.cast hprod (finProdFinEquiv (t, j)))) • ε.traceDual t

private lemma unpackRsHelperVec_add {Fq Fi : Type*} [Field Fq] [Field Fi] [Algebra Fq Fi]
    [FiniteDimensional Fq Fi] [Algebra.IsSeparable Fq Fi] {p_star p_i ℓ' : ℕ}
    (ε : Module.Basis (Fin p_star) Fq Fi) (hprod : p_star * p_i = ℓ') (v₁ v₂ : Fin ℓ' → Fq) :
    unpackRsHelperVec ε hprod (v₁ + v₂) =
      unpackRsHelperVec ε hprod v₁ + unpackRsHelperVec ε hprod v₂ := by
  ext j; simp [unpackRsHelperVec, add_smul, Finset.sum_add_distrib]

private lemma unpackRsHelperVec_zero {Fq Fi : Type*} [Field Fq] [Field Fi] [Algebra Fq Fi]
    [FiniteDimensional Fq Fi] [Algebra.IsSeparable Fq Fi] {p_star p_i ℓ' : ℕ}
    (ε : Module.Basis (Fin p_star) Fq Fi) (hprod : p_star * p_i = ℓ') :
    unpackRsHelperVec ε hprod 0 = 0 := by ext j; simp [unpackRsHelperVec]

private lemma unpackRsHelperVec_combine_eq {Fq Fi K : Type*} [Field Fq] [Field Fi] [Field K]
    [Algebra Fq Fi] [Algebra Fi K] [Algebra Fq K] [IsScalarTower Fq Fi K]
    [FiniteDimensional Fq Fi] [FiniteDimensional Fi K] [FiniteDimensional Fq K]
    [Algebra.IsSeparable Fq Fi] [Algebra.IsSeparable Fq K]
    {n_bar u p_star p_i ℓ' ℓ : ℕ} {lam_vec : Fin n_bar → K} {γ_Fq : Fq}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam_vec (algebraMap Fq K γ_Fq)))
    (i_star : Fin n_bar) (ε : Module.Basis (Fin p_star) Fq Fi) (e : Fin p_i → K)
    (β : Module.Basis (Fin ℓ) Fq K) (hprod : p_star * p_i = ℓ') (hle : p_star * p_i ≤ ℓ)
    (hle' : ℓ' ≤ ℓ)
    (hβ : ∀ t j, β (Fin.castLE hle (finProdFinEquiv (t, j))) = algebraMap Fi K (ε t) * e j)
    {c : Fin n_bar × Fin u → K} {y : Fin n_bar × Fin u → Fin ℓ → Fq}
    (hy : ∀ p a, β.traceDual.repr ((TauCeti.grsNodalUnit hΩ p : K) * c p) a = y p a)
    (m : ℕ) (i : {i : Fin n_bar // i ≠ i_star}) :
    unpackRsHelperVec ε hprod (fun idx : Fin ℓ' ↦
        ∑ g : Fin u, γ_Fq ^ ((g : ℕ) * m) * y (i.1, g) (Fin.castLE hle' idx)) =
      rsHelperTraceVec hΩ i_star (algebraMap Fq Fi γ_Fq) e c m i := by
  ext j
  rw [rsHelperTraceVec_eq_sum_dualCoord hΩ i_star (algebraMap Fq Fi γ_Fq) ε e β hle hβ hy m i j]
  dsimp [unpackRsHelperVec]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcast : Fin.castLE hle' (Fin.cast hprod (finProdFinEquiv (t, j))) =
      Fin.castLE hle (finProdFinEquiv (t, j)) := by ext; rfl
  rw [hcast, ← map_pow, ← Algebra.smul_def, smul_smul]

private lemma rsIntraRackRecover_dualArray {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    [FiniteDimensional Fq K] [Algebra.IsSeparable Fq K]
    {n_bar u h ℓ : ℕ} {lam : Fin n_bar → K} {γ_Fq : Fq}
    (hΩ : Function.Injective (rsEvalPoint (u := u) lam (algebraMap Fq K γ_Fq)))
    (hγ_inj : Function.Injective (fun g : Fin u ↦ (algebraMap Fq K γ_Fq) ^ (g : ℕ)))
    (β : Module.Basis (Fin ℓ) Fq K) (i_star : Fin n_bar) {F_fail : Set (Fin u)}
    (hF_card : F_fail.ncard = h) {c : Fin n_bar × Fin u → K} {y : Fin n_bar × Fin u → Fin ℓ → Fq}
    (hcy : ∀ p a, β.traceDual.repr ((TauCeti.grsNodalUnit hΩ p : K) * c p) a = y p a) :
    (fun g : F_fail ↦ β.traceDual.equivFun
        (intraRackLinearRecover (algebraMap Fq K γ_Fq) F_fail hF_card
          (fun m : Fin h ↦ rsHostModeSum hΩ i_star c (m : ℕ),
           fun s : ↥F_failᶜ ↦ β.traceDual.equivFun.symm (y (i_star, s.1))) g)) =
      fun g : F_fail ↦ y (i_star, g.1) := by
  let x : Fin u → K := fun g ↦ (TauCeti.grsNodalUnit hΩ (i_star, g) : K) * c (i_star, g)
  have hsurv : (fun s : ↥F_failᶜ ↦ β.traceDual.equivFun.symm (y (i_star, s.1))) =
      fun s : ↥F_failᶜ ↦ x s.1 := by
    ext s; apply β.traceDual.equivFun.injective; ext a
    simp only [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]
    exact (hcy (i_star, s.1) a).symm
  have hmodes : (fun m : Fin h ↦ rsHostModeSum hΩ i_star c (m : ℕ)) =
      fun m : Fin h ↦ ∑ g : Fin u, ((algebraMap Fq K γ_Fq) ^ ((g : ℕ) * (m : ℕ))) • x g := by
    ext m; rw [rsHostModeSum_def]; refine Finset.sum_congr rfl fun g _ ↦ ?_; dsimp [x]; ring
  ext g a; rw [hsurv, hmodes, intraRackLinearRecover_spec hγ_inj F_fail hF_card x]
  simpa [Module.Basis.equivFun_apply, x] using hcy (i_star, g.1) a

private lemma mode_check_lt_small {n_bar u k k_bar v w m : ℕ}
    (hk : k = k_bar * u + v) (hv : v < u) (hw : w < n_bar - k_bar) (hm : m < u - v) :
    u * w + m < n_bar * u - k := by
  have h1 : (w + k_bar + 1) * u ≤ n_bar * u := Nat.mul_le_mul_right u (by omega)
  have hmv : m + v < u := by omega
  have h2 : u * w + m + k < (w + k_bar + 1) * u := by rw [hk]; nlinarith
  omega

private lemma mode_check_lt_large {n_bar u k k_bar v w m : ℕ}
    (hk : k = k_bar * u + v) (hv : v < u) (hw : w < n_bar - k_bar - 1) (hm : m < u) :
    u * w + m < n_bar * u - k := by
  have h1 : (w + k_bar + 2) * u ≤ n_bar * u := Nat.mul_le_mul_right u (by omega)
  have hmv : m + v < 2 * u := by omega
  have h2 : u * w + m + k < (w + k_bar + 2) * u := by rw [hk]; nlinarith
  omega

private def rsSurvivingHelperEquiv {n_bar : ℕ} {i_star : Fin n_bar} {D : Set (Fin n_bar)}
    (hi_star : i_star ∉ D) : ({i : {x : Fin n_bar // x ≠ i_star} | i.1 ∈ D} : Set _) ≃ D where
  toFun i := ⟨i.1.1, i.2⟩
  invFun i := ⟨⟨i.1, fun h ↦ hi_star (h ▸ i.2)⟩, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma rsNcard_survivingHelperSet {n_bar : ℕ} {i_star : Fin n_bar} {D : Set (Fin n_bar)}
    (hi_star : i_star ∉ D) :
    ({i : {x : Fin n_bar // x ≠ i_star} | i.1 ∈ D} : Set _).ncard = D.ncard := by
  classical
  simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_congr (rsSurvivingHelperEquiv hi_star)

private lemma rsNcard_support_unpack_le {Fq Fi : Type*} [Field Fq] [Field Fi] [Algebra Fq Fi]
    [FiniteDimensional Fq Fi] [Algebra.IsSeparable Fq Fi]
    {ι₁ ι₂ : Type*} [Finite ι₂] {β : ι₂ → ℕ} {p_star p_i ℓ' e_bar : ℕ}
    (ε : Module.Basis (Fin p_star) Fq Fi) (hprod : p_star * p_i = ℓ')
    {emb : ι₁ → ι₂} (hemb : Function.Injective emb) (pull : ∀ i : ι₁, Fin ℓ' → Fin (β (emb i)))
    {err : ∀ i : ι₂, Fin (β i) → Fq} (herr : {i : ι₂ | err i ≠ 0}.ncard ≤ e_bar) :
    (Function.support
      (fun i : ι₁ ↦ unpackRsHelperVec ε hprod (fun idx ↦ err (emb i) (pull i idx)))).ncard ≤
      e_bar := by
  have hsub : emb '' Function.support
      (fun i : ι₁ ↦ unpackRsHelperVec ε hprod (fun idx ↦ err (emb i) (pull i idx))) ⊆
      {i : ι₂ | err i ≠ 0} := by
    rintro _ ⟨i, hi, rfl⟩ h0; apply hi
    have hfun : (fun idx ↦ err (emb i) (pull i idx)) = 0 := funext fun idx ↦ congrFun h0 _
    dsimp only; rw [hfun, unpackRsHelperVec_zero]
  exact ((Set.ncard_image_of_injective _ hemb) ▸ Set.ncard_le_ncard hsub).trans herr

private lemma rsGamma_pow_eq_one {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    {u : ℕ} {γ_Fq : Fq} (hγ_ord : orderOf γ_Fq = u) : (algebraMap Fq K γ_Fq) ^ u = 1 := by
  rw [← map_pow, ← hγ_ord, pow_orderOf_eq_one, map_one]

private lemma rsGamma_pow_injective {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    {u : ℕ} {γ_Fq : Fq} (hγ_ord : orderOf γ_Fq = u) :
    Function.Injective (fun g : Fin u ↦ (algebraMap Fq K γ_Fq) ^ (g : ℕ)) :=
  fun _ _ h ↦ injective_pow_fin_of_orderOf_eq hγ_ord
    ((algebraMap Fq K).injective (by simpa [map_pow] using h))

private lemma rsDecode_hostModeSum {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K]
    [Algebra Fq K] {n_bar u k s_bar r_checks m e_bar : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K}
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p) (hp_gt : ∀ i, u < p i)
    (hu_pos : 0 < u) (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤) (hs_bar : 1 ≤ s_bar)
    (i_star : Fin n_bar) (hp_mod_i : s_bar ∣ p i_star - 1) (hs_le : s_bar ≤ r_checks)
    (e : Module.Basis (Fin (p i_star)) (rsSubfieldFi Fq lam i_star)
      (rsSubspaceS (rsSubfieldFi Fq lam i_star) α (lam i_star) u (p i_star) s_bar))
    {D' : Set {i : Fin n_bar // i ≠ i_star}}
    {dec : (D' → Fin (p i_star) → rsSubfieldFi Fq lam i_star) →
      ({i : Fin n_bar // i ≠ i_star} → Fin (p i_star) → rsSubfieldFi Fq lam i_star)}
    (hdec : ∀ x ∈ rsAuxTraceCode (rsSubfieldFi Fq lam i_star) i_star (fun j ↦ (e j : K))
        (lam i_star) (fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2) u m r_checks,
      ∀ err : D' → Fin (p i_star) → rsSubfieldFi Fq lam i_star,
        (Function.support err).ncard ≤ e_bar → dec (fun i ↦ x i.1 + err i) = x)
    {c : Fin n_bar × Fin u → K}
    (hc : c ∈ rackReedSolomonCode (u := u) lam (algebraMap Fq K γ_Fq) k)
    (hmode_lt : ∀ w < r_checks, u * w + m < n_bar * u - k)
    {recv err : D' → Fin (p i_star) → rsSubfieldFi Fq lam i_star}
    (hrecv : recv = fun i ↦
      rsHelperTraceVec (rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord)
        i_star (algebraMap Fq (rsSubfieldFi Fq lam i_star) γ_Fq) (fun j ↦ (e j : K)) c m i.1 +
        err i) (herr : (Function.support err).ncard ≤ e_bar) :
    rsAuxTraceBeta (rsShiftedBasis_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg hα_gen
        hs_bar hp_mod_i e m) (fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2) u m (dec recv) =
      rsHostModeSum (rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord)
        i_star c m := by
  let Fi := rsSubfieldFi Fq lam i_star
  have : FiniteDimensional Fq Fi := Module.Finite.of_finite
  have : FiniteDimensional Fi K := Module.Finite.of_finite
  have : Algebra.IsSeparable Fi K := Algebra.isSeparable_tower_top_of_isSeparable Fq Fi K
  have hΩ := rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord
  have hγ_pow : (algebraMap Fq K γ_Fq) ^ u = 1 := rsGamma_pow_eq_one hγ_ord
  have hmem := rsHelperTraceVec_mem_rsAuxTraceCode (Fi := Fi) hΩ hγ_pow
    (γ_Fi := algebraMap Fq Fi γ_Fq) (IsScalarTower.algebraMap_apply Fq Fi K γ_Fq).symm
    (lam_other := fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2)
    (fun i ↦ algebraMap_rsSubfieldFiLam Fq lam i_star i.1 i.2) (fun j ↦ (e j : K)) hc
    (r_checks := r_checks) (m := m) hmode_lt
  rw [hrecv, hdec _ hmem _ herr]
  exact rsAuxTraceBeta_eq_of_spec
    (rsShiftedBasis_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg hα_gen hs_bar
      hp_mod_i e m)
    (fun j t ↦ rsShiftedBasis_of_tower_apply Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg
      hα_gen hs_bar hp_mod_i e m (j, t)) hs_le (fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2)
    (fun w hw j ↦ trace_hostModeSum_add_sum_helperTraceVec_eq_zero (Fi := Fi) hΩ hγ_pow
      (γ_Fi := algebraMap Fq Fi γ_Fq) (IsScalarTower.algebraMap_apply Fq Fi K γ_Fq).symm
      (lam_other := fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2)
      (fun i ↦ algebraMap_rsSubfieldFiLam Fq lam i_star i.1 i.2) (fun j ↦ (e j : K)) hc
      (hmode_lt w hw) j)

end PrivateHelpers

/-! ### 2. Low-Access UER Repair and UER `(h, d_bar)`-Optimal Repair (``) -/

section SmallFailureRepair

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K] [Algebra Fq K]

/-- Coordinate-level low-access UER repair in a dual basis: under the finite-field tower
hypotheses, for every host rack `i_star`, there exists an `Fq`-basis `β` of `K` (independent of
the failed-node subset `F_fail` and helper-rack subset `D`) such that for every `F_fail` of size
`h ≤ u - v`, `rackReedSolomonDualArrayCode β.traceDual hΩ k` admits a low-access UER repair scheme
from any `d_bar` helper racks tolerating `e_bar` erroneous racks, accessing strictly
`∏ i, p i = ℓ / s_bar` coordinates per node and downloading `h * ∏ i, p i` symbols per helper
rack. -/
theorem exists_dualBasis_hasLowAccessRackAwareUERRepair_rackReedSolomon
    {n_bar u k k_bar v d_bar e_bar s_bar h : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K}
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hke : k_bar + 2 * e_bar ≤ d_bar)
    (hdn : d_bar + 1 ≤ n_bar) (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1)
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hp_mod : ∀ i, s_bar ∣ p i - 1) (hp_gt : ∀ i, u < p i) (hu_pos : 0 < u)
    (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤) (hh_le : h ≤ u - v)
    (i_star : Fin n_bar) :
    ∃ β : Module.Basis (Fin (s_bar * ∏ i : Fin n_bar, p i)) Fq K,
      ∀ {F_fail : Set (Fin u)}, F_fail.ncard = h →
        HasLowAccessRackAwareUERRepair
          (rackReedSolomonDualArrayCode (u := u) β.traceDual
            (rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord) k)
          i_star F_fail d_bar e_bar (h * ∏ i : Fin n_bar, p i) (∏ i : Fin n_bar, p i) := by
  classical
  let Fi := rsSubfieldFi Fq lam i_star
  have : FiniteDimensional Fq K := Module.Finite.of_finite
  have : FiniteDimensional Fq Fi := Module.Finite.of_finite
  have : FiniteDimensional Fi K := Module.Finite.of_finite
  have hΩ := rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord
  have hγ_inj := rsGamma_pow_injective (K := K) hγ_ord; have hs_bar : 1 ≤ s_bar := by omega
  let p_star : ℕ := ∏ j ∈ Finset.univ.erase i_star, p j
  let p_i : ℕ := p i_star; let ℓ' : ℕ := ∏ i : Fin n_bar, p i; let ℓ : ℕ := s_bar * ℓ'
  have hprod : p_star * p_i = ℓ' := Finset.prod_erase_mul Finset.univ p (Finset.mem_univ i_star)
  have hℓ : Module.finrank Fq K = ℓ := finrank_K_over_Fq Fq hp_prime hp_inj hlam_deg hK_deg
  let ε : Module.Basis (Fin p_star) Fq Fi :=
    Module.finBasisOfFinrankEq Fq Fi (finrank_rsSubfieldFi Fq hp_prime hp_inj hlam_deg i_star)
  let e : Module.Basis (Fin p_i) Fi (rsSubspaceS Fi α (lam i_star) u p_i s_bar) :=
    rsSubspaceBasis_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg hα_gen hs_bar
      (hp_mod i_star)
  have he_li : LinearIndependent Fi (fun j : Fin p_i ↦ (e j : K)) :=
    e.linearIndependent.map' (rsSubspaceS Fi α (lam i_star) u p_i s_bar).subtype
      (Submodule.ker_subtype _)
  obtain ⟨hle, β, hβ⟩ := exists_rsLowAccessBasis ε he_li hℓ; have hle' : ℓ' ≤ ℓ := hprod ▸ hle
  refine ⟨β, fun {F_fail} hF_card ↦ ?_⟩; rw [hasLowAccessRackAwareUERRepair_def]
  let coords : Fin n_bar → Fin u → Fin ℓ' → Fin ℓ := fun _ _ idx ↦ Fin.castLE hle' idx
  let combine : Fin n_bar → (Fin u → Fin ℓ' → Fq) →ₗ[Fq] (Fin (h * ℓ') → Fq) :=
    fun _ ↦ mkRsRackCombine γ_Fq finProdFinEquiv.symm
  refine ⟨coords, combine, fun D hi_star hD ↦ ?_⟩
  let D' : Set {i : Fin n_bar // i ≠ i_star} := {i | i.1 ∈ D}
  let eD : D' ≃ D := rsSurvivingHelperEquiv hi_star; let r_checks : ℕ := n_bar - k_bar
  choose dec hdec using fun m : ℕ ↦ IsMDSArrayCode.exists_uer_decoder (e_bar := e_bar)
    (isMDSArrayCode_rsAuxTraceCode_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg hα_gen
      hs_bar (hp_mod i_star) (by omega : s_bar ≤ r_checks) (by omega : r_checks - s_bar ≤ n_bar - 1)
      (m := m) e) ((rsNcard_survivingHelperSet hi_star).trans hD) (by omega)
  let pull (m : Fin h) (_ : D') (idx : Fin ℓ') : Fin (h * ℓ') := finProdFinEquiv (m, idx)
  let bShift (m : ℕ) := rsShiftedBasis_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg
    hα_gen hs_bar (hp_mod i_star) e m
  let recMode (dl : ∀ _ : D, Fin (h * ℓ') → Fq) (m : Fin h) : K :=
    rsAuxTraceBeta (bShift (m : ℕ)) (fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2) u (m : ℕ)
      (dec (m : ℕ) (fun i ↦ unpackRsHelperVec ε hprod (fun idx ↦ dl (eD i) (pull m i idx))))
  let recover : (↥F_failᶜ → Fin ℓ → Fq) → (∀ _ : D, Fin (h * ℓ') → Fq) → (F_fail → Fin ℓ → Fq) :=
    fun surv dl g ↦ β.traceDual.equivFun
      (intraRackLinearRecover (algebraMap Fq K γ_Fq) F_fail hF_card
        (recMode dl, fun s ↦ β.traceDual.equivFun.symm (surv s)) g)
  refine ⟨recover, fun y hy err herr ↦ ?_⟩
  obtain ⟨c, hc, hcy⟩ := mem_rackReedSolomonDualArrayCode_iff.mp hy
  have hmodes : recMode (fun i : D ↦ combine i.1 (fun g t ↦ y (i.1, g) (coords i.1 g t)) + err i) =
      fun m : Fin h ↦ rsHostModeSum hΩ i_star c (m : ℕ) := by
    ext m; have hm_lt : (m : ℕ) < u - v := lt_of_lt_of_le m.2 hh_le
    refine rsDecode_hostModeSum hp_prime hp_inj hp_gt hu_pos hγ_ord hlam_deg hK_deg hα_gen hs_bar
      i_star (hp_mod i_star) (by omega : s_bar ≤ r_checks) e (hdec (m : ℕ)) hc
      (fun w hw ↦ mode_check_lt_small hk hv hw hm_lt) ?_
      (rsNcard_support_unpack_le ε hprod eD.injective (pull m) herr)
    ext i
    have hvec : (fun idx ↦ (combine (eD i).1 (fun g t ↦ y ((eD i).1, g) (coords (eD i).1 g t)) +
          err (eD i)) (pull m i idx)) =
        (fun idx ↦ ∑ g : Fin u, γ_Fq ^ ((g : ℕ) * (m : ℕ)) * y (i.1.1, g) (Fin.castLE hle' idx)) +
          (fun idx ↦ err (eD i) (pull m i idx)) := by
      ext idx
      dsimp only [Pi.add_apply, combine, pull, coords, eD, rsSurvivingHelperEquiv]
      rw [mkRsRackCombine_apply, Equiv.symm_apply_apply]; rfl
    rw [hvec, unpackRsHelperVec_add,
      unpackRsHelperVec_combine_eq hΩ i_star ε (fun j ↦ (e j : K)) β hprod hle hle' hβ hcy]
  dsimp only [recover]; rw [hmodes]
  exact rsIntraRackRecover_dualArray hΩ hγ_inj β i_star hF_card hcy

private lemma hasUEROptimalRepair_of_dualTransport {α_idx : Type*} [Fintype α_idx]
    {n_bar u k k_bar v d_bar e_bar s_bar h : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K} (b : Module.Basis α_idx Fq K)
    {C : TauCeti.LinearArrayCode Fq (Fin n_bar × Fin u) α_idx}
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hke : k_bar + 2 * e_bar ≤ d_bar)
    (hdn : d_bar + 1 ≤ n_bar) (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1)
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hp_mod : ∀ i, s_bar ∣ p i - 1) (hp_gt : ∀ i, u < p i) (hu_pos : 0 < u)
    (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤) (hh_pos : 0 < h)
    (hh_le : h ≤ u - v) (hMDS : TauCeti.IsMDSArrayCode C k)
    (htrans : ∀ (β : Module.Basis (Fin (s_bar * ∏ i : Fin n_bar, p i)) Fq K)
      {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)} {β_dl : D → ℕ},
      HasRackAwareUERLinearRepair (rackReedSolomonDualArrayCode (u := u) β.traceDual
        (rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord) k)
        i_star F_fail D e_bar β_dl →
      HasRackAwareUERLinearRepair C i_star F_fail D e_bar β_dl) :
    HasUEROptimalRepair C k k_bar h d_bar e_bar := by
  classical
  have : FiniteDimensional Fq K := Module.Finite.of_finite
  have hcard_α : Fintype.card α_idx = s_bar * ∏ i : Fin n_bar, p i := by
    rw [← Module.finrank_eq_card_basis b, finrank_K_over_Fq Fq hp_prime hp_inj hlam_deg hK_deg]
  rw [hasUEROptimalRepair_def]
  refine ⟨hMDS, hk_bar, by omega, by rw [hk]; nlinarith, hh_pos, by omega, hke, hdn, ?_,
    fun i_star F_fail D hF hi_star hD ↦ ?_⟩
  · rw [← hs, hcard_α]; exact ⟨d_bar * h * ∏ i : Fin n_bar, p i, by ring⟩
  · obtain ⟨β, hlow⟩ := exists_dualBasis_hasLowAccessRackAwareUERRepair_rackReedSolomon
      hk_bar hk hv hke hdn hs hp_prime hp_inj hp_mod hp_gt hu_pos hγ_ord hlam_deg hK_deg hα_gen
      hh_le i_star
    refine ⟨fun _ ↦ h * ∏ i : Fin n_bar, p i,
      htrans β ((hlow hF).hasRackAwareUERLinearRepair hi_star hD), ?_⟩
    let _ : Fintype D := Fintype.ofFinite D
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard,
      hD, smul_eq_mul, ← hs, hcard_α]; ring

/-- UER `(h, d_bar)`-optimal repair for `rackReedSolomonArrayCode`: under the finite-field tower
hypotheses, for any finite `Fq`-basis `b` of `K`, `rackReedSolomonArrayCode` achieves UER
`(h, d_bar)`-optimal repair with error tolerance `e_bar`. -/
theorem hasUEROptimalRepair_rackReedSolomonArrayCode {α_idx : Type*} [Fintype α_idx]
    {n_bar u k k_bar v d_bar e_bar s_bar h : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K} (b : Module.Basis α_idx Fq K)
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hke : k_bar + 2 * e_bar ≤ d_bar)
    (hdn : d_bar + 1 ≤ n_bar) (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1)
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hp_mod : ∀ i, s_bar ∣ p i - 1) (hp_gt : ∀ i, u < p i) (hu_pos : 0 < u)
    (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤) (hh_pos : 0 < h)
    (hh_le : h ≤ u - v) :
    HasUEROptimalRepair
      (rackReedSolomonArrayCode (u := u) b lam (algebraMap Fq K γ_Fq) k) k k_bar h d_bar e_bar :=
  have hΩ := rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord
  have hk_le : k ≤ n_bar * u := by
    have : (k_bar + 1) * u ≤ n_bar * u := Nat.mul_le_mul_right u (by omega); rw [hk]; nlinarith
  hasUEROptimalRepair_of_dualTransport b hk_bar hk hv hke hdn hs hp_prime hp_inj hp_mod hp_gt
    hu_pos hγ_ord hlam_deg hK_deg hα_gen hh_pos hh_le
    (isMDSArrayCode_rackReedSolomonArrayCode b hΩ hk_le)
    (fun β ↦ transport_dualArray_to_array hΩ β.traceDual b)

/-- UER `(h, d_bar)`-optimal repair for `rackReedSolomonDualArrayCode`: for any finite `Fq`-basis
`b` of `K`, the nodal-scaled array code `rackReedSolomonDualArrayCode b hΩ k` satisfies
`HasUEROptimalRepair`. -/
theorem hasUEROptimalRepair_rackReedSolomonDualArrayCode {α_idx : Type*} [Fintype α_idx]
    {n_bar u k k_bar v d_bar e_bar s_bar h : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K} (b : Module.Basis α_idx Fq K)
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hke : k_bar + 2 * e_bar ≤ d_bar)
    (hdn : d_bar + 1 ≤ n_bar) (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1)
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hp_mod : ∀ i, s_bar ∣ p i - 1) (hp_gt : ∀ i, u < p i) (hu_pos : 0 < u)
    (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤) (hh_pos : 0 < h)
    (hh_le : h ≤ u - v) :
    HasUEROptimalRepair
      (rackReedSolomonDualArrayCode (u := u) b
        (rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord) k)
      k k_bar h d_bar e_bar :=
  have hΩ := rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord
  have hk_le : k ≤ n_bar * u := by
    have : (k_bar + 1) * u ≤ n_bar * u := Nat.mul_le_mul_right u (by omega); rw [hk]; nlinarith
  hasUEROptimalRepair_of_dualTransport b hk_bar hk hv hke hdn hs hp_prime hp_inj hp_mod hp_gt
    hu_pos hγ_ord hlam_deg hK_deg hα_gen hh_pos hh_le
    (isMDSArrayCode_rackReedSolomonDualArrayCode b hΩ hk_le)
    (fun β ↦ transport_dualArray_to_dualArray hΩ β.traceDual b)

end SmallFailureRepair

/-! ### 3. Two-Stage Low-Access UER Repair for `u - v < h ≤ u` (``) -/

section LargeFailureRepair

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Finite K] [Algebra Fq K]

/-- Two-stage coordinate-level low-access UER profile repair for `u - v < h ≤ u` and
`d_bar + 2 ≤ n_bar`: for every host rack `i_star`, there exists an `Fq`-basis `β` of `K`
(independent of the failed-node subset `F_fail` and helper-rack subset `D`) such that for every
`h` failed nodes `F_fail` and `d_bar + 1` helper racks `D`, there exists a download profile
`β_dl : D → ℕ` for `rackReedSolomonDualArrayCode β.traceDual hΩ k` admitting a low-access UER
repair scheme accessing strictly `∏ i, p i = ℓ / s_bar` coordinates per helper node, with total
download bandwidth `msrrLargeFailureBandwidth d_bar u v h (∏ i, p i) < (d_bar + 1) * h * ∏ i, p i`
and ratio to the `(h, d_bar + 1)` UER cut-set bound strictly less than `1 + 1 / s_bar`. -/
theorem exists_dualBasis_hasLowAccessRackAwareUERProfileRepair_rackReedSolomon_large_failure
    {n_bar u k k_bar v d_bar e_bar s_bar h : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K}
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hke : k_bar + 2 * e_bar ≤ d_bar)
    (hdn : d_bar + 2 ≤ n_bar) (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1)
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hp_mod : ∀ i, s_bar ∣ p i - 1) (hp_gt : ∀ i, u < p i) (hu_pos : 0 < u)
    (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤)
    (hh_gt : u - v < h) (hh_le : h ≤ u) (i_star : Fin n_bar) :
    ∃ β : Module.Basis (Fin (s_bar * ∏ i : Fin n_bar, p i)) Fq K,
      ∀ {F_fail : Set (Fin u)}, F_fail.ncard = h →
        ∀ {D : Set (Fin n_bar)}, i_star ∉ D → D.ncard = d_bar + 1 →
          ∃ β_dl : D → ℕ,
            HasLowAccessRackAwareUERProfileRepair
              (rackReedSolomonDualArrayCode (u := u) β.traceDual
                (rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord) k)
              i_star F_fail D e_bar (∏ i : Fin n_bar, p i) β_dl ∧
            (∑ᶠ i : D, β_dl i) = msrrLargeFailureBandwidth d_bar u v h (∏ i : Fin n_bar, p i) ∧
            (∑ᶠ i : D, β_dl i) < (d_bar + 1) * h * ∏ i : Fin n_bar, p i ∧
            ((∑ᶠ i : D, β_dl i : ℚ) /
              (((d_bar + 1 : ℚ) * (h : ℚ) * ((s_bar * ∏ i : Fin n_bar, p i : ℕ) : ℚ)) /
                ((s_bar + 1 : ℕ) : ℚ))) < 1 + 1 / (s_bar : ℚ) := by
  classical
  let Fi := rsSubfieldFi Fq lam i_star
  have : FiniteDimensional Fq K := Module.Finite.of_finite
  have : FiniteDimensional Fq Fi := Module.Finite.of_finite
  have : FiniteDimensional Fi K := Module.Finite.of_finite
  have hΩ := rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord
  have hγ_inj := rsGamma_pow_injective (K := K) hγ_ord; have hs_bar : 1 ≤ s_bar := by omega
  let p_star : ℕ := ∏ j ∈ Finset.univ.erase i_star, p j
  let p_i : ℕ := p i_star; let ℓ' : ℕ := ∏ i : Fin n_bar, p i; let ℓ : ℕ := s_bar * ℓ'
  have hprod : p_star * p_i = ℓ' := Finset.prod_erase_mul Finset.univ p (Finset.mem_univ i_star)
  have hℓ'_pos : 0 < ℓ' := Finset.prod_pos fun i _ ↦ (hp_prime i).pos
  have hℓ : Module.finrank Fq K = ℓ := finrank_K_over_Fq Fq hp_prime hp_inj hlam_deg hK_deg
  let ε : Module.Basis (Fin p_star) Fq Fi :=
    Module.finBasisOfFinrankEq Fq Fi (finrank_rsSubfieldFi Fq hp_prime hp_inj hlam_deg i_star)
  let e : Module.Basis (Fin p_i) Fi (rsSubspaceS Fi α (lam i_star) u p_i s_bar) :=
    rsSubspaceBasis_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg hα_gen hs_bar
      (hp_mod i_star)
  have he_li : LinearIndependent Fi (fun j : Fin p_i ↦ (e j : K)) :=
    e.linearIndependent.map' (rsSubspaceS Fi α (lam i_star) u p_i s_bar).subtype
      (Submodule.ker_subtype _)
  obtain ⟨hle, β, hβ⟩ := exists_rsLowAccessBasis ε he_li hℓ; have hle' : ℓ' ≤ ℓ := hprod ▸ hle
  refine ⟨β, fun {F_fail} hF_card {D} hi_star hD ↦ ?_⟩
  obtain ⟨D₀, hD₀_sub, hD₀_card⟩ := Set.exists_subset_card_eq (by omega : d_bar ≤ D.ncard)
  have hi_star_D₀ : i_star ∉ D₀ := fun hmem ↦ hi_star (hD₀_sub hmem)
  let β_dl : D → ℕ := fun i ↦ if i.1 ∈ D₀ then h * ℓ' else (h - (u - v)) * ℓ'
  have hβ_sum : (∑ᶠ i : D, β_dl i) = msrrLargeFailureBandwidth d_bar u v h ℓ' := by
    let _ : Fintype D := Fintype.ofFinite D; rw [finsum_eq_sum_of_fintype]
    have hfsub : D₀.toFinset ⊆ D.toFinset := Set.toFinset_subset_toFinset.mpr hD₀_sub
    have hbij : (∑ i : D, β_dl i) =
        ∑ x ∈ D.toFinset, (if x ∈ D₀.toFinset then h * ℓ' else (h - (u - v)) * ℓ') :=
      Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Set.mem_toFinset.mpr i.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ by simp [β_dl])
    rw [hbij, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hfsub,
      ← Finset.sdiff_eq_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_sdiff_of_subset hfsub,
      show D.toFinset.card = d_bar + 1 by rwa [Set.ncard_eq_toFinset_card'] at hD,
      show D₀.toFinset.card = d_bar by rwa [Set.ncard_eq_toFinset_card'] at hD₀_card,
      Nat.add_sub_cancel_left, smul_eq_mul, smul_eq_mul,
      msrrLargeFailureBandwidth_eq (le_of_lt hh_gt)]; ring
  let coords : Fin n_bar → Fin u → Fin ℓ' → Fin ℓ := fun _ _ idx ↦ Fin.castLE hle' idx
  let idxOf (i : D) (idx : Fin (β_dl i)) : Fin h × Fin ℓ' :=
    if hi₀ : i.1 ∈ D₀ then finProdFinEquiv.symm (Fin.cast (by simp [β_dl, hi₀]) idx)
    else let p : Fin (h - (u - v)) × Fin ℓ' :=
        finProdFinEquiv.symm (Fin.cast (by simp [β_dl, hi₀]) idx)
      (⟨(u - v) + p.1.1, by omega⟩, p.2)
  let combine : ∀ i : D, (Fin u → Fin ℓ' → Fq) →ₗ[Fq] (Fin (β_dl i) → Fq) :=
    fun i ↦ mkRsRackCombine γ_Fq (idxOf i)
  let D₀' : Set {i : Fin n_bar // i ≠ i_star} := {i | i.1 ∈ D₀}
  let D' : Set {i : Fin n_bar // i ≠ i_star} := {i | i.1 ∈ D}
  let eD : D' ≃ D := rsSurvivingHelperEquiv hi_star
  let emb₀ : D₀' → D := fun i ↦ ⟨i.1.1, hD₀_sub i.2⟩
  let r₁ : ℕ := n_bar - k_bar; let r₂ : ℕ := n_bar - k_bar - 1
  choose dec₁ hdec₁ using fun m : ℕ ↦ IsMDSArrayCode.exists_uer_decoder (e_bar := e_bar)
    (isMDSArrayCode_rsAuxTraceCode_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg hα_gen
      hs_bar (hp_mod i_star) (by omega : s_bar ≤ r₁) (by omega : r₁ - s_bar ≤ n_bar - 1) (m := m) e)
    ((rsNcard_survivingHelperSet hi_star_D₀).trans hD₀_card) (by omega)
  choose dec₂ hdec₂ using fun m : ℕ ↦ IsMDSArrayCode.exists_uer_decoder (e_bar := e_bar)
    (isMDSArrayCode_rsAuxTraceCode_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg hα_gen
      hs_bar (hp_mod i_star) (by omega : s_bar ≤ r₂) (by omega : r₂ - s_bar ≤ n_bar - 1) (m := m) e)
    ((rsNcard_survivingHelperSet hi_star).trans hD) (by omega)
  let pullLow (m : Fin h) (i : D₀') (idx : Fin ℓ') : Fin (β_dl (emb₀ i)) :=
    have hi₀ : i.1.1 ∈ D₀ := i.2
    Fin.cast (by simp [β_dl, emb₀, hi₀]) (finProdFinEquiv (m, idx))
  let pullHigh (m' : Fin (h - (u - v))) (i : D') (idx : Fin ℓ') : Fin (β_dl (eD i)) :=
    if hi₀ : i.1.1 ∈ D₀ then Fin.cast (by simp [β_dl, eD, rsSurvivingHelperEquiv, hi₀])
      (finProdFinEquiv ((⟨(u - v) + m'.1, by omega⟩ : Fin h), idx))
    else Fin.cast (by simp [β_dl, eD, rsSurvivingHelperEquiv, hi₀]) (finProdFinEquiv (m', idx))
  let bShift (m : ℕ) := rsShiftedBasis_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hp_gt hK_deg
    hα_gen hs_bar (hp_mod i_star) e m
  let recMode (dl : ∀ i : D, Fin (β_dl i) → Fq) (m : Fin h) : K :=
    if hm : (m : ℕ) < u - v then
      rsAuxTraceBeta (bShift (m : ℕ)) (fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2) u (m : ℕ)
        (dec₁ (m : ℕ) (fun i ↦ unpackRsHelperVec ε hprod (fun idx ↦ dl (emb₀ i) (pullLow m i idx))))
    else
      let m' : Fin (h - (u - v)) := ⟨(m : ℕ) - (u - v), by omega⟩
      rsAuxTraceBeta (bShift (m : ℕ)) (fun i ↦ rsSubfieldFiLam Fq lam i_star i.1 i.2) u (m : ℕ)
        (dec₂ (m : ℕ) (fun i ↦ unpackRsHelperVec ε hprod (fun idx ↦ dl (eD i) (pullHigh m' i idx))))
  let recover : (↥F_failᶜ → Fin ℓ → Fq) → (∀ i : D, Fin (β_dl i) → Fq) → (F_fail → Fin ℓ → Fq) :=
    fun surv dl g ↦ β.traceDual.equivFun
      (intraRackLinearRecover (algebraMap Fq K γ_Fq) F_fail hF_card
        (recMode dl, fun s ↦ β.traceDual.equivFun.symm (surv s)) g)
  have hβ_sum_q : (∑ᶠ i : D, (β_dl i : ℚ)) = (msrrLargeFailureBandwidth d_bar u v h ℓ' : ℚ) := by
    let _ : Fintype D := Fintype.ofFinite D
    rw [finsum_eq_sum_of_fintype, ← Nat.cast_sum, ← finsum_eq_sum_of_fintype, hβ_sum]
  refine ⟨β_dl, ?_, hβ_sum,
    hβ_sum ▸ msrrLargeFailureBandwidth_lt hv (le_of_lt hh_gt) hℓ'_pos,
    hβ_sum_q ▸ msrrLargeFailureBandwidth_ratio_lt_one_add_inv_s_bar (by omega) hv (le_of_lt hh_gt)
      hℓ'_pos⟩
  rw [hasLowAccessRackAwareUERProfileRepair_def]
  refine ⟨hi_star, coords, combine, recover, fun y hy err herr ↦ ?_⟩
  obtain ⟨c, hc, hcy⟩ := mem_rackReedSolomonDualArrayCode_iff.mp hy
  have hmodes : recMode (fun i : D ↦ combine i (fun g t ↦ y (i.1, g) (coords i.1 g t)) + err i) =
      fun m : Fin h ↦ rsHostModeSum hΩ i_star c (m : ℕ) := by
    ext m; dsimp only [recMode]; by_cases hm : (m : ℕ) < u - v
    · simp only [hm, ↓reduceDIte]
      refine rsDecode_hostModeSum hp_prime hp_inj hp_gt hu_pos hγ_ord hlam_deg hK_deg hα_gen hs_bar
        i_star (hp_mod i_star) (by omega : s_bar ≤ r₁) e (hdec₁ (m : ℕ)) hc
        (fun w hw ↦ mode_check_lt_small hk hv hw hm) ?_
        (rsNcard_support_unpack_le ε hprod (emb := emb₀)
          (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : D ↦ x.1) h))) (pullLow m) herr)
      ext i; have hi₀ : i.1.1 ∈ D₀ := i.2
      have hvec : (fun idx ↦ (combine (emb₀ i)
            (fun g t ↦ y ((emb₀ i).1, g) (coords (emb₀ i).1 g t)) + err (emb₀ i))
            (pullLow m i idx)) =
          (fun idx ↦ ∑ g : Fin u, γ_Fq ^ ((g : ℕ) * (m : ℕ)) *
            y (i.1.1, g) (Fin.castLE hle' idx)) + (fun idx ↦ err (emb₀ i) (pullLow m i idx)) := by
        ext idx
        have hidx : idxOf (emb₀ i) (pullLow m i idx) = (m, idx) := by
          dsimp only [idxOf, pullLow, emb₀]
          simp only [hi₀, ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        rw [Pi.add_apply]
        change mkRsRackCombine γ_Fq (idxOf (emb₀ i)) (fun g t ↦ y (i.1.1, g) (Fin.castLE hle' t))
            (pullLow m i idx) + err (emb₀ i) (pullLow m i idx) = _
        rw [mkRsRackCombine_apply, hidx]; rfl
      rw [hvec, unpackRsHelperVec_add,
        unpackRsHelperVec_combine_eq hΩ i_star ε (fun j ↦ (e j : K)) β hprod hle hle' hβ hcy]
    · simp only [hm, ↓reduceDIte]
      let m' : Fin (h - (u - v)) := ⟨(m : ℕ) - (u - v), by omega⟩
      have hm_lt_u : (m : ℕ) < u := lt_of_lt_of_le m.2 hh_le
      have hm'_add : (u - v) + (m' : ℕ) = (m : ℕ) := by dsimp [m']; omega
      refine rsDecode_hostModeSum hp_prime hp_inj hp_gt hu_pos hγ_ord hlam_deg hK_deg hα_gen hs_bar
        i_star (hp_mod i_star) (by omega : s_bar ≤ r₂) e (hdec₂ (m : ℕ)) hc
        (fun w hw ↦ mode_check_lt_large hk hv hw hm_lt_u) ?_
        (rsNcard_support_unpack_le ε hprod eD.injective (pullHigh m') herr)
      ext i
      have hvec : (fun idx ↦ (combine (eD i) (fun g t ↦ y ((eD i).1, g) (coords (eD i).1 g t)) +
            err (eD i)) (pullHigh m' i idx)) =
          (fun idx ↦ ∑ g : Fin u, γ_Fq ^ ((g : ℕ) * (m : ℕ)) *
            y (i.1.1, g) (Fin.castLE hle' idx)) + (fun idx ↦ err (eD i) (pullHigh m' i idx)) := by
        ext idx
        have hidx : idxOf (eD i) (pullHigh m' i idx) = (m, idx) := by
          have he : (eD i).1 = i.1.1 := rfl; dsimp only [idxOf, pullHigh]
          by_cases hi₀ : i.1.1 ∈ D₀
          · have hi₀' : (eD i).1 ∈ D₀ := he ▸ hi₀
            simp only [hi₀, hi₀', ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self,
              Equiv.symm_apply_apply]
            exact Prod.ext (Fin.ext hm'_add) rfl
          · have hi₀' : (eD i).1 ∉ D₀ := fun h ↦ hi₀ (he ▸ h)
            simp only [hi₀, hi₀', ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self,
              Equiv.symm_apply_apply]
            exact Prod.ext (Fin.ext hm'_add) rfl
        rw [Pi.add_apply]
        change mkRsRackCombine γ_Fq (idxOf (eD i)) (fun g t ↦ y (i.1.1, g) (Fin.castLE hle' t))
            (pullHigh m' i idx) + err (eD i) (pullHigh m' i idx) = _
        rw [mkRsRackCombine_apply, hidx]; rfl
      rw [hvec, unpackRsHelperVec_add,
        unpackRsHelperVec_combine_eq hΩ i_star ε (fun j ↦ (e j : K)) β hprod hle hle' hβ hcy]
  dsimp only [recover]; rw [hmodes]
  exact rsIntraRackRecover_dualArray hΩ hγ_inj β i_star hF_card hcy

/-- Two-stage UER linear-helper repair for `rackReedSolomonArrayCode` in any `Fq`-basis `b` when
`u - v < h ≤ u`, with total download bandwidth `< (d_bar + 1) * h * ∏ i, p i` and asymptotic ratio
strictly less than `1 + 1 / s_bar`. -/
theorem hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure {α_idx : Type*}
    {n_bar u k k_bar v d_bar e_bar s_bar h : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K} (b : Module.Basis α_idx Fq K)
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hke : k_bar + 2 * e_bar ≤ d_bar)
    (hdn : d_bar + 2 ≤ n_bar) (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1)
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hp_mod : ∀ i, s_bar ∣ p i - 1) (hp_gt : ∀ i, u < p i) (hu_pos : 0 < u)
    (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤) (hh_gt : u - v < h)
    (hh_le : h ≤ u) (i_star : Fin n_bar) {F_fail : Set (Fin u)} (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} (hi_star : i_star ∉ D) (hD : D.ncard = d_bar + 1) :
    ∃ β_dl : D → ℕ,
      HasRackAwareUERLinearRepair
        (rackReedSolomonArrayCode (u := u) b lam (algebraMap Fq K γ_Fq) k)
        i_star F_fail D e_bar β_dl ∧
      (∑ᶠ i : D, β_dl i) = msrrLargeFailureBandwidth d_bar u v h (∏ i : Fin n_bar, p i) ∧
      (∑ᶠ i : D, β_dl i) < (d_bar + 1) * h * ∏ i : Fin n_bar, p i ∧
      ((∑ᶠ i : D, β_dl i : ℚ) /
        (((d_bar + 1 : ℚ) * (h : ℚ) * ((s_bar * ∏ i : Fin n_bar, p i : ℕ) : ℚ)) /
          ((s_bar + 1 : ℕ) : ℚ))) < 1 + 1 / (s_bar : ℚ) := by
  have : FiniteDimensional Fq K := Module.Finite.of_finite
  have : Finite α_idx := Module.Finite.finite_basis b
  have hΩ := rsEvalPoint_injective_of_tower Fq hp_prime hp_inj hlam_deg hu_pos hγ_ord
  obtain ⟨β, hlow⟩ :=
    exists_dualBasis_hasLowAccessRackAwareUERProfileRepair_rackReedSolomon_large_failure
      hk_bar hk hv hke hdn hs hp_prime hp_inj hp_mod hp_gt hu_pos hγ_ord hlam_deg hK_deg hα_gen
      hh_gt hh_le i_star
  obtain ⟨β_dl, hprof, hsum, hlt, hrat⟩ := hlow hF_card hi_star hD
  exact ⟨β_dl, transport_dualArray_to_array hΩ β.traceDual b hprof.hasRackAwareUERLinearRepair,
    hsum, hlt, hrat⟩

/-- Specialization of `hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure` to the
strict sub-rack regime `u - v < h ≤ u - 1`. -/
theorem hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure_lt_u {α_idx : Type*}
    {n_bar u k k_bar v d_bar e_bar s_bar h : ℕ} {p : Fin n_bar → ℕ}
    {γ_Fq : Fq} {lam : Fin n_bar → K} {α : K} (b : Module.Basis α_idx Fq K)
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hke : k_bar + 2 * e_bar ≤ d_bar)
    (hdn : d_bar + 2 ≤ n_bar) (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1)
    (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
    (hp_mod : ∀ i, s_bar ∣ p i - 1) (hp_gt : ∀ i, u < p i) (hu_pos : 0 < u)
    (hγ_ord : orderOf γ_Fq = u)
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤) (hh_gt : u - v < h)
    (hh_le : h ≤ u - 1) (i_star : Fin n_bar) {F_fail : Set (Fin u)} (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} (hi_star : i_star ∉ D) (hD : D.ncard = d_bar + 1) :
    ∃ β_dl : D → ℕ,
      HasRackAwareUERLinearRepair
        (rackReedSolomonArrayCode (u := u) b lam (algebraMap Fq K γ_Fq) k)
        i_star F_fail D e_bar β_dl ∧
      (∑ᶠ i : D, β_dl i) = msrrLargeFailureBandwidth d_bar u v h (∏ i : Fin n_bar, p i) ∧
      (∑ᶠ i : D, β_dl i) < (d_bar + 1) * h * ∏ i : Fin n_bar, p i ∧
      ((∑ᶠ i : D, β_dl i : ℚ) /
        (((d_bar + 1 : ℚ) * (h : ℚ) * ((s_bar * ∏ i : Fin n_bar, p i : ℕ) : ℚ)) /
          ((s_bar + 1 : ℕ) : ℚ))) < 1 + 1 / (s_bar : ℚ) :=
  hasRackAwareUERLinearRepair_rackReedSolomonArrayCode_large_failure b hk_bar hk hv hke hdn hs
    hp_prime hp_inj hp_mod hp_gt hu_pos hγ_ord hlam_deg hK_deg hα_gen hh_gt (by omega)
    i_star hF_card hi_star hD

end LargeFailureRepair

/-! ### 4. Genuine Non-Degenerate `GaloisField` Intended-Domain Witnesses -/

section GaloisFieldWitnesses

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private def rsWitnessPrimes5 : Fin 5 → ℕ := ![5, 7, 11, 13, 17]
private def rsWitnessPrimes6 : Fin 6 → ℕ := ![5, 7, 11, 13, 17, 19]

private lemma rsWitnessPrimes5_prod : (∏ i : Fin 5, rsWitnessPrimes5 i) = 85085 := by decide
private lemma rsWitnessPrimes6_prod : (∏ i : Fin 6, rsWitnessPrimes6 i) = 1616615 := by decide

/-- Non-degenerate `GaloisField` witness for UER `(h = 2, d_bar = 4)`-optimal and low-access
repair over `ZMod 7` (`n_bar = 5, u = 3, k = 4, e_bar = 1, s_bar = 2`, primes `[5,7,11,13,17]`,
`∏ p = 85085`, `ℓ = 170170`). -/
theorem exists_rsWitness_thm33 :
    let p : Fin 5 → ℕ := ![5, 7, 11, 13, 17]
    let K := GaloisField 7 (2 * ∏ i : Fin 5, p i)
    ∃ (γ_Fq : ZMod 7) (lam : Fin 5 → K)
      (hΩ : Function.Injective (rsEvalPoint (u := 3) lam (algebraMap (ZMod 7) K γ_Fq)))
      (b : Module.Basis (Fin (2 * ∏ i : Fin 5, p i)) (ZMod 7) K),
      HasUEROptimalRepair
        (rackReedSolomonArrayCode (u := 3) b lam (algebraMap (ZMod 7) K γ_Fq) 4) 4 1 2 4 1 ∧
      ∀ i_star : Fin 5,
        ∃ β : Module.Basis (Fin (2 * ∏ i : Fin 5, p i)) (ZMod 7) K,
          ∀ F_fail : Set (Fin 3), F_fail.ncard = 2 →
            HasLowAccessRackAwareUERRepair
              (rackReedSolomonDualArrayCode (u := 3) β.traceDual hΩ 4)
              i_star F_fail 4 1 (2 * 85085) 85085 := by
  intro p K
  have hp_prime : ∀ i : Fin 5, Nat.Prime (p i) := fun i ↦ by fin_cases i <;> decide
  have hp_inj : Function.Injective p := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hp_mod : ∀ i : Fin 5, 2 ∣ p i - 1 := fun i ↦ by fin_cases i <;> decide
  have hp_gt : ∀ i : Fin 5, 3 < p i := fun i ↦ by fin_cases i <;> decide
  have hprod : ∏ i : Fin 5, p i = 85085 := rsWitnessPrimes5_prod
  obtain ⟨γ_Fq, lam, α, hγ_ord, hlam_deg, hK_deg, hα_gen⟩ :=
    exists_rsFieldTower 7 (u := 3) (n_bar := 5) (s_bar := 2) (by decide) (by decide) hp_prime hp_inj
  have hΩ := rsEvalPoint_injective_of_tower (ZMod 7) hp_prime hp_inj hlam_deg (by decide) hγ_ord
  let b : Module.Basis (Fin (2 * ∏ i : Fin 5, p i)) (ZMod 7) K :=
    Module.finBasisOfFinrankEq (ZMod 7) K (GaloisField.finrank 7 (by rw [hprod]; decide))
  refine ⟨γ_Fq, lam, hΩ, b,
    hasUEROptimalRepair_rackReedSolomonArrayCode b (v := 1) (s_bar := 2) (p := p)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hp_prime hp_inj hp_mod hp_gt (by decide) hγ_ord hlam_deg hK_deg hα_gen
      (by decide) (by decide),
    fun i_star ↦ ?_⟩
  obtain ⟨β, hlow⟩ := exists_dualBasis_hasLowAccessRackAwareUERRepair_rackReedSolomon
    (k := 4) (k_bar := 1) (v := 1) (d_bar := 4) (e_bar := 1) (s_bar := 2) (h := 2) (p := p)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hp_prime hp_inj hp_mod hp_gt (by decide) hγ_ord hlam_deg hK_deg hα_gen (by decide) i_star
  exact ⟨β, fun F_fail hF ↦ by convert hlow hF using 1 <;> rw [hprod]⟩

/-- Non-degenerate `GaloisField` witness for two-stage low-access UER repair in the
`u - v < h ≤ u - 1` regime over `ZMod 7` (`n_bar = 6, u = 3, k = 5, v = 2, d_bar = 4, e_bar = 1,
s_bar = 2, h = 2`, primes `[5,7,11,13,17,19]`, access `1616615`, bandwidth
`9 * 1616615 < 10 * 1616615`). -/
theorem exists_rsWitness_thm34 :
    let p : Fin 6 → ℕ := ![5, 7, 11, 13, 17, 19]
    let K := GaloisField 7 (2 * ∏ i : Fin 6, p i)
    ∃ (γ_Fq : ZMod 7) (lam : Fin 6 → K)
      (hΩ : Function.Injective (rsEvalPoint (u := 3) lam (algebraMap (ZMod 7) K γ_Fq))),
      ∀ i_star : Fin 6,
        ∃ β : Module.Basis (Fin (2 * ∏ i : Fin 6, p i)) (ZMod 7) K,
          ∀ (F_fail : Set (Fin 3)) (D : Set (Fin 6)),
            F_fail.ncard = 2 → i_star ∉ D → D.ncard = 5 →
            ∃ β_dl : D → ℕ,
              HasLowAccessRackAwareUERProfileRepair
                (rackReedSolomonDualArrayCode (u := 3) β.traceDual hΩ 5)
                i_star F_fail D 1 1616615 β_dl ∧
              (∑ᶠ i : D, β_dl i) = 9 * 1616615 ∧
              (∑ᶠ i : D, β_dl i) < 10 * 1616615 := by
  intro p K
  have hp_prime : ∀ i : Fin 6, Nat.Prime (p i) := fun i ↦ by fin_cases i <;> decide
  have hp_inj : Function.Injective p := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hp_mod : ∀ i : Fin 6, 2 ∣ p i - 1 := fun i ↦ by fin_cases i <;> decide
  have hp_gt : ∀ i : Fin 6, 3 < p i := fun i ↦ by fin_cases i <;> decide
  have hprod : ∏ i : Fin 6, p i = 1616615 := rsWitnessPrimes6_prod
  obtain ⟨γ_Fq, lam, α, hγ_ord, hlam_deg, hK_deg, hα_gen⟩ :=
    exists_rsFieldTower 7 (u := 3) (n_bar := 6) (s_bar := 2) (by decide) (by decide) hp_prime hp_inj
  have hΩ := rsEvalPoint_injective_of_tower (ZMod 7) hp_prime hp_inj hlam_deg (by decide) hγ_ord
  refine ⟨γ_Fq, lam, hΩ, fun i_star ↦ ?_⟩
  obtain ⟨β, hlow⟩ :=
    exists_dualBasis_hasLowAccessRackAwareUERProfileRepair_rackReedSolomon_large_failure
      (k := 5) (k_bar := 1) (v := 2) (d_bar := 4) (e_bar := 1) (s_bar := 2) (h := 2) (p := p)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hp_prime hp_inj hp_mod hp_gt (by decide) hγ_ord hlam_deg hK_deg hα_gen
      (by decide) (by decide) i_star
  refine ⟨β, fun F_fail D hF hi_star hD ↦ ?_⟩
  obtain ⟨β_dl, hprof, hsum, hlt, _⟩ := hlow hF hi_star hD
  refine ⟨β_dl, by convert hprof using 1; exact hprod.symm, ?_, ?_⟩
  · simpa [msrrLargeFailureBandwidth_def, hprod] using hsum
  · simpa [hprod] using hlt

end GaloisFieldWitnesses

end Papers.arxiv_2109_08302
