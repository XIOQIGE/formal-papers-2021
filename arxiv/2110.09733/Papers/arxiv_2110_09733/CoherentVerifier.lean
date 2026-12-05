module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Papers.arxiv_2110_09733.PhaseCircuit
public import Papers.arxiv_2110_09733.SuperspaceHybrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coherent Subspace-State Verification Circuits and Grover Reflections

This module constructs the coherent phase-oracle circuits needed for Stage 3 of the unconditional
proof of Aaronson–Christiano [AC12, Theorem 25]:

* Unitary extension of finite-dimensional linear isometries (`exists_unitary_comp_eq_of_isometry`).
* Amplified state layout `AmpState d W₀`, ancilla-zero submodule `SubAnc0 d W₀`, and basis
  embeddings `embedOrig` and `embedAmp`.
* Coherent 2-query subspace-state verifier circuits `verCircuit1`, `verCircuit2`, and 4-query
  two-copy verifier `verCircuit12`.
* 4-query initial-state reflection `reflInit` and 8-query two-copy good-state reflection `reflGood`
  inside `IsPhaseCircuit`, together with their exact actions on `SubAnc0 d W₀`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Quantum
open scoped BigOperators

/-! ### Unitary extension of linear isometries -/

/-- Any two linear isometries `E₁, E₂ : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β` on finite
types are related by a unitary `U : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β` with
`U ∘ E₁ = E₂`. -/
theorem exists_unitary_comp_eq_of_isometry {α β : Type*} [Fintype α] [Fintype β]
    (E₁ E₂ : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β) :
    ∃ U : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β, ∀ ψ, U (E₁ ψ) = E₂ ψ := by
  classical
  set S₁ : Submodule ℂ (EuclideanSpace ℂ β) := LinearMap.range E₁.toLinearMap
  set S₂ : Submodule ℂ (EuclideanSpace ℂ β) := LinearMap.range E₂.toLinearMap
  have hdim_S : Module.finrank ℂ S₁ = Module.finrank ℂ S₂ := by
    have h1 := LinearEquiv.finrank_eq
      (LinearEquiv.ofInjective E₁.toLinearMap E₁.injective)
    have h2 := LinearEquiv.finrank_eq
      (LinearEquiv.ofInjective E₂.toLinearMap E₂.injective)
    exact h1.symm.trans h2
  have hdim_perp : Module.finrank ℂ (S₁ᗮ : Submodule ℂ (EuclideanSpace ℂ β)) =
      Module.finrank ℂ (S₂ᗮ : Submodule ℂ (EuclideanSpace ℂ β)) := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S₁
    have h2 := Submodule.finrank_add_finrank_orthogonal S₂
    omega
  let e1 : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] S₁ := LinearIsometryEquiv.ofSurjective
    { toLinearMap := E₁.toLinearMap.rangeRestrict
      norm_map' := fun ψ => E₁.norm_map ψ }
    (LinearMap.surjective_rangeRestrict E₁.toLinearMap)
  let e2 : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] S₂ := LinearIsometryEquiv.ofSurjective
    { toLinearMap := E₂.toLinearMap.rangeRestrict
      norm_map' := fun ψ => E₂.norm_map ψ }
    (LinearMap.surjective_rangeRestrict E₂.toLinearMap)
  let fIm : S₁ ≃ₗᵢ[ℂ] S₂ := e1.symm.trans e2
  let b₁ := stdOrthonormalBasis ℂ (S₁ᗮ : Submodule ℂ (EuclideanSpace ℂ β))
  let b₂ := (stdOrthonormalBasis ℂ (S₂ᗮ : Submodule ℂ (EuclideanSpace ℂ β))).reindex
    (finCongr hdim_perp.symm)
  let fPerp : (S₁ᗮ : Submodule ℂ (EuclideanSpace ℂ β)) ≃ₗᵢ[ℂ]
      (S₂ᗮ : Submodule ℂ (EuclideanSpace ℂ β)) :=
    b₁.repr.trans b₂.repr.symm
  let toF : EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ β :=
    { toFun := fun x =>
        (fIm (S₁.orthogonalProjectionOnto x)).1 + (fPerp (S₁ᗮ.orthogonalProjectionOnto x)).1
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun c x => by simp [map_smul] }
  let invF : EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ β :=
    { toFun := fun y =>
        (fIm.symm (S₂.orthogonalProjectionOnto y)).1 +
          (fPerp.symm (S₂ᗮ.orthogonalProjectionOnto y)).1
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun c x => by simp [map_smul] }
  have hproj_add : ∀ (S : Submodule ℂ (EuclideanSpace ℂ β)) (x : EuclideanSpace ℂ β),
      (S.orthogonalProjectionOnto x).1 + (Sᗮ.orthogonalProjectionOnto x).1 = x := by
    intro S x
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.orthogonalProjectionOnto_orthogonal]
    exact add_sub_cancel _ _
  have hproj_mem : ∀ (S : Submodule ℂ (EuclideanSpace ℂ β)) (u : S) (v : Sᗮ),
      S.orthogonalProjectionOnto (u.1 + v.1) = u ∧
        Sᗮ.orthogonalProjectionOnto (u.1 + v.1) = v := by
    intro S u v
    constructor
    · rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.2, add_zero]
    · rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v]
      have hu_orth : u.1 ∈ (Sᗮ)ᗮ := Submodule.le_orthogonal_orthogonal S u.2
      rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu_orth, zero_add]
  have hnorm_sum : ∀ (S : Submodule ℂ (EuclideanSpace ℂ β)) (u : S) (v : Sᗮ),
      ‖u.1 + v.1‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    intro S u v
    have horth : inner ℂ u.1 v.1 = 0 := v.2 u.1 u.2
    have h := norm_add_sq (𝕜 := ℂ) u.1 v.1
    rw [horth, RCLike.zero_re, mul_zero, add_zero] at h
    exact h
  let U : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β :=
    { toLinearMap := toF
      invFun := invF
      left_inv := fun x => by
        dsimp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk]
        obtain ⟨h1, h2⟩ := hproj_mem S₂ (fIm (S₁.orthogonalProjectionOnto x))
          (fPerp (S₁ᗮ.orthogonalProjectionOnto x))
        rw [h1, h2, fIm.symm_apply_apply, fPerp.symm_apply_apply]
        exact hproj_add S₁ x
      right_inv := fun y => by
        dsimp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk]
        obtain ⟨h1, h2⟩ := hproj_mem S₁ (fIm.symm (S₂.orthogonalProjectionOnto y))
          (fPerp.symm (S₂ᗮ.orthogonalProjectionOnto y))
        rw [h1, h2, fIm.apply_symm_apply, fPerp.apply_symm_apply]
        exact hproj_add S₂ y
      norm_map' := fun x => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖(fIm (S₁.orthogonalProjectionOnto x)).1 +
            (fPerp (S₁ᗮ.orthogonalProjectionOnto x)).1‖ ^ 2 = ‖x‖ ^ 2
        rw [hnorm_sum S₂, fIm.norm_map, fPerp.norm_map, ← hnorm_sum S₁, hproj_add S₁ x] }
  refine ⟨U, fun ψ => ?_⟩
  change (fIm (S₁.orthogonalProjectionOnto (E₁ ψ))).1 +
    (fPerp (S₁ᗮ.orthogonalProjectionOnto (E₁ ψ))).1 = E₂ ψ
  have hmem : E₁ ψ ∈ S₁ := ⟨ψ, rfl⟩
  have h1 : S₁.orthogonalProjectionOnto (E₁ ψ) = e1 ψ := by
    apply Subtype.ext
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨E₁ ψ, hmem⟩ : S₁))
  have h2 : S₁ᗮ.orthogonalProjectionOnto (E₁ ψ) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal S₁ hmem)
  rw [h1, h2, map_zero, ZeroMemClass.coe_zero, add_zero]
  change (e2 (e1.symm (e1 ψ))).1 = E₂ ψ
  rw [e1.symm_apply_apply]
  rfl

/-! ### Amplified workspace, embeddings, and `SubAnc0` -/

/-- Ancilla register for random self-reduction and coherent Grover amplification:
`(w₀, M, c_tmp, (a₁, a₂), (a₃, a₄))`. -/
abbrev AmpAnc (d : ℕ) (W₀ : Type*) :=
  W₀ × GL (Fin (2 * d)) (ZMod 2) × Bool × (Bool × Bool) × (Bool × Bool)

/-- Basis index type of the original cloner state space. -/
abbrev OrigIdx (d : ℕ) (W₀ : Type*) :=
  (Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × W₀

/-- Original cloner state space for `phaseStep`. -/
abbrev OrigClonerState (d : ℕ) (W₀ : Type*) :=
  ValueState (Bool × Vec (2 * d)) Bool (Vec (2 * d) × Vec (2 * d) × W₀)

/-- Amplified state space for Stage 3 of [AC12, Theorem 25]. -/
abbrev AmpState (d : ℕ) (W₀ : Type*) :=
  ValueState (Bool × Vec (2 * d)) Bool (Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀)

/-- Default ancilla tuple `(w₀, 1, false, (false, false), (false, false))`. -/
def defaultAnc {d : ℕ} {W₀ : Type*} (w₀ : W₀) : AmpAnc d W₀ :=
  (w₀, 1, false, (false, false), (false, false))

theorem defaultAnc_eq {d : ℕ} {W₀ : Type*} (w₀ : W₀) :
    defaultAnc (d := d) w₀ = (w₀, 1, false, (false, false), (false, false)) := by
  rfl

/-- Basis embedding into the original cloner state space at `((false, 0), false, x₁, 0, w₀)`. -/
noncomputable def embedOrig {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀] (w₀ : W₀) :
    EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ] OrigClonerState d W₀ where
  toFun ψ := WithLp.toLp 2 fun p =>
    if p.1 = (false, 0) ∧ p.2.1 = false ∧ p.2.2.2.1 = 0 ∧ p.2.2.2.2 = w₀ then
      ψ.ofLp p.2.2.1
    else 0
  map_add' ψ₁ ψ₂ := by
    ext p
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type, sum_eq_single (false, (0 : Vec (2 * d)))]
    · rw [Fintype.sum_prod_type, sum_eq_single false]
      · rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x₁ _ => ?_
        rw [Fintype.sum_prod_type, sum_eq_single (0 : Vec (2 * d))]
        · rw [sum_eq_single w₀]
          · simp
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (mem_univ w₀) h
        · intro x₂ _ hx₂; refine sum_eq_zero fun w _ => ?_; simp [hx₂]
        · intro h; exact absurd (mem_univ _) h
      · intro v _ hv; refine sum_eq_zero fun r _ => ?_; simp [hv]
      · intro h; exact absurd (mem_univ _) h
    · intro q _ hq; refine sum_eq_zero fun r _ => ?_; simp [hq]
    · intro h; exact absurd (mem_univ _) h

theorem embedOrig_apply {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀] (w₀ : W₀)
    (ψ : EuclideanSpace ℂ (Vec (2 * d))) (p : OrigIdx d W₀) :
    (embedOrig w₀ ψ).ofLp p =
      if p.1 = (false, 0) ∧ p.2.1 = false ∧ p.2.2.2.1 = 0 ∧ p.2.2.2.2 = w₀ then
        ψ.ofLp p.2.2.1
      else 0 := by
  rfl

/-- Basis embedding into `AmpState d W₀` placing `ψ` in banknote register 1 and initializing all
other registers to default zero/identity values. -/
noncomputable def embedAmp {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀] (w₀ : W₀) :
    EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ] AmpState d W₀ where
  toFun ψ := WithLp.toLp 2 fun p =>
    if p.1 = (false, 0) ∧ p.2.1 = false ∧ p.2.2.2.1 = 0 ∧ p.2.2.2.2 = defaultAnc w₀ then
      ψ.ofLp p.2.2.1
    else 0
  map_add' ψ₁ ψ₂ := by
    ext p
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type, sum_eq_single (false, (0 : Vec (2 * d)))]
    · rw [Fintype.sum_prod_type, sum_eq_single false]
      · rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x₁ _ => ?_
        rw [Fintype.sum_prod_type, sum_eq_single (0 : Vec (2 * d))]
        · rw [sum_eq_single (defaultAnc w₀)]
          · simp
          · intro anc _ hanc; simp [hanc]
          · intro h; exact absurd (mem_univ _) h
        · intro x₂ _ hx₂; refine sum_eq_zero fun anc _ => ?_; simp [hx₂]
        · intro h; exact absurd (mem_univ _) h
      · intro v _ hv; refine sum_eq_zero fun r _ => ?_; simp [hv]
      · intro h; exact absurd (mem_univ _) h
    · intro q _ hq; refine sum_eq_zero fun r _ => ?_; simp [hq]
    · intro h; exact absurd (mem_univ _) h

theorem embedAmp_apply {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀] (w₀ : W₀)
    (ψ : EuclideanSpace ℂ (Vec (2 * d)))
    (p : (Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) :
    (embedAmp w₀ ψ).ofLp p =
      if p.1 = (false, 0) ∧ p.2.1 = false ∧ p.2.2.2.1 = 0 ∧ p.2.2.2.2 = defaultAnc w₀ then
        ψ.ofLp p.2.2.1
      else 0 := by
  rfl

/-- Submodule of `AmpState d W₀` where verification ancillas `(c_tmp, a₁₂, a₃₄)` are all `false`. -/
def SubAnc0 (d : ℕ) (W₀ : Type*) : Submodule ℂ (AmpState d W₀) where
  carrier := {ψ | ∀ q v x₁ x₂ w₀ M c a₁₂ a₃₄,
    ¬ (c = false ∧ a₁₂ = (false, false) ∧ a₃₄ = (false, false)) →
      ψ.ofLp (q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄) = 0}
  add_mem' h₁ h₂ q v x₁ x₂ w₀ M c a₁₂ a₃₄ h := by
    simp [PiLp.add_apply, h₁ _ _ _ _ _ _ _ _ _ h, h₂ _ _ _ _ _ _ _ _ _ h]
  zero_mem' _ _ _ _ _ _ _ _ _ _ := rfl
  smul_mem' r _ hψ q v x₁ x₂ w₀ M c a₁₂ a₃₄ h := by
    simp [PiLp.smul_apply, hψ _ _ _ _ _ _ _ _ _ h]

theorem mem_subAnc0_iff {d : ℕ} {W₀ : Type*} (ψ : AmpState d W₀) :
    ψ ∈ SubAnc0 d W₀ ↔ ∀ q v x₁ x₂ w₀ M c a₁₂ a₃₄,
      ¬ (c = false ∧ a₁₂ = (false, false) ∧ a₃₄ = (false, false)) →
        ψ.ofLp (q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄) = 0 := by
  rfl

theorem embedAmp_mem_subAnc0 {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀]
    (w₀ : W₀) (ψ : EuclideanSpace ℂ (Vec (2 * d))) :
    embedAmp w₀ ψ ∈ SubAnc0 d W₀ := by
  rw [mem_subAnc0_iff]
  intro q v x₁ x₂ w' M c a₁₂ a₃₄ h
  rw [embedAmp_apply]
  split_ifs with hcond
  · exfalso
    rcases hcond with ⟨_, _, _, hanc⟩
    simp only [defaultAnc, Prod.mk.injEq] at hanc
    exact h ⟨hanc.2.2.1, hanc.2.2.2.1, hanc.2.2.2.2⟩
  · rfl

/-! ### Coherent verification circuits `verCircuit1`, `verCircuit2`, `verCircuit12` -/

/-- Single-qubit Hadamard gate acting on the `v : Bool` register of `AmpState d W₀`. -/
private noncomputable def hadamardV {d : ℕ} {W₀ : Type*} [Fintype W₀] :
    AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ where
  toFun ψ := WithLp.toLp 2 fun p =>
    (hadamardBit (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (p.1, v', p.2.2))).ofLp p.2.1
  invFun ψ := WithLp.toLp 2 fun p =>
    (hadamardBit.symm (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (p.1, v', p.2.2))).ofLp p.2.1
  left_inv ψ := by
    ext ⟨q, v, r⟩
    change (hadamardBit.symm (WithLp.toLp 2 fun v' : Bool =>
      (hadamardBit (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v')).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool =>
        (hadamardBit (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v') =
        hadamardBit (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r)) := by ext _; rfl
    rw [h, hadamardBit.symm_apply_apply]
  right_inv ψ := by
    ext ⟨q, v, r⟩
    change (hadamardBit (WithLp.toLp 2 fun v' : Bool =>
      (hadamardBit.symm (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v')).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool =>
        (hadamardBit.symm (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r))).ofLp v') =
        hadamardBit.symm (WithLp.toLp 2 fun v'' : Bool => ψ.ofLp (q, v'', r)) := by ext _; rfl
    rw [h, hadamardBit.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨q, v, r⟩
    change (hadamardBit (WithLp.toLp 2 fun v' : Bool => (ψ₁ + ψ₂).ofLp (q, v', r))).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool => (ψ₁ + ψ₂).ofLp (q, v', r)) =
        (WithLp.toLp 2 fun v' : Bool => ψ₁.ofLp (q, v', r)) +
        (WithLp.toLp 2 fun v' : Bool => ψ₂.ofLp (q, v', r)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨q, v, r⟩
    change (hadamardBit (WithLp.toLp 2 fun v' : Bool => (c • ψ).ofLp (q, v', r))).ofLp v = _
    have h : (WithLp.toLp 2 fun v' : Bool => (c • ψ).ofLp (q, v', r)) =
        c • (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (q, v', r)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    have h := congrArg (fun t : ℝ => t ^ 2)
      (hadamardBit.norm_map (WithLp.toLp 2 fun v : Bool => ψ.ofLp (q, v, r)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

private theorem hadamardV_apply {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (ψ : AmpState d W₀) (q : Bool × Vec (2 * d)) (v : Bool)
    (r : Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) :
    (hadamardV ψ).ofLp (q, v, r) =
      (hadamardBit (WithLp.toLp 2 fun v' : Bool => ψ.ofLp (q, v', r))).ofLp v := by
  rfl

/-- `qftZ2 (2 * d)` acting on banknote register 1 (`x₁`) of `AmpState d W₀`. -/
private noncomputable def qftX1 {d : ℕ} {W₀ : Type*} [Fintype W₀] :
    AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ where
  toFun ψ := WithLp.toLp 2 fun p =>
    (qftZ2 (2 * d) (WithLp.toLp 2 fun x : Vec (2 * d) =>
      ψ.ofLp (p.1, p.2.1, x, p.2.2.2))).ofLp p.2.2.1
  invFun ψ := WithLp.toLp 2 fun p =>
    (qftZ2 (2 * d) (WithLp.toLp 2 fun x : Vec (2 * d) =>
      ψ.ofLp (p.1, p.2.1, x, p.2.2.2))).ofLp p.2.2.1
  left_inv ψ := by
    ext ⟨q, v, x₁, r⟩
    change (qftZ2 (2 * d) (WithLp.toLp 2 fun x : Vec (2 * d) =>
      (qftZ2 (2 * d) (WithLp.toLp 2 fun x' : Vec (2 * d) =>
        ψ.ofLp (q, v, x', r))).ofLp x)).ofLp x₁ = _
    have h : (WithLp.toLp 2 fun x : Vec (2 * d) =>
        (qftZ2 (2 * d) (WithLp.toLp 2 fun x' : Vec (2 * d) => ψ.ofLp (q, v, x', r))).ofLp x) =
        qftZ2 (2 * d) (WithLp.toLp 2 fun x' : Vec (2 * d) => ψ.ofLp (q, v, x', r)) := by
      ext _; rfl
    rw [h, qftZ2_involutive]
  right_inv ψ := by
    ext ⟨q, v, x₁, r⟩
    change (qftZ2 (2 * d) (WithLp.toLp 2 fun x : Vec (2 * d) =>
      (qftZ2 (2 * d) (WithLp.toLp 2 fun x' : Vec (2 * d) =>
        ψ.ofLp (q, v, x', r))).ofLp x)).ofLp x₁ = _
    have h : (WithLp.toLp 2 fun x : Vec (2 * d) =>
        (qftZ2 (2 * d) (WithLp.toLp 2 fun x' : Vec (2 * d) => ψ.ofLp (q, v, x', r))).ofLp x) =
        qftZ2 (2 * d) (WithLp.toLp 2 fun x' : Vec (2 * d) => ψ.ofLp (q, v, x', r)) := by
      ext _; rfl
    rw [h, qftZ2_involutive]
  map_add' ψ₁ ψ₂ := by
    ext ⟨q, v, x₁, r⟩
    change (qftZ2 (2 * d) (WithLp.toLp 2 fun x : Vec (2 * d) =>
      (ψ₁ + ψ₂).ofLp (q, v, x, r))).ofLp x₁ = _
    have h : (WithLp.toLp 2 fun x : Vec (2 * d) => (ψ₁ + ψ₂).ofLp (q, v, x, r)) =
        (WithLp.toLp 2 fun x : Vec (2 * d) => ψ₁.ofLp (q, v, x, r)) +
        (WithLp.toLp 2 fun x : Vec (2 * d) => ψ₂.ofLp (q, v, x, r)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨q, v, x₁, r⟩
    change (qftZ2 (2 * d) (WithLp.toLp 2 fun x : Vec (2 * d) =>
      (c • ψ).ofLp (q, v, x, r))).ofLp x₁ = _
    have h : (WithLp.toLp 2 fun x : Vec (2 * d) => (c • ψ).ofLp (q, v, x, r)) =
        c • (WithLp.toLp 2 fun x : Vec (2 * d) => ψ.ofLp (q, v, x, r)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    have h := congrArg (fun t : ℝ => t ^ 2)
      ((qftZ2 (2 * d)).norm_map (WithLp.toLp 2 fun x : Vec (2 * d) => ψ.ofLp (q, v, x, r)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

private theorem qftX1_apply {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (ψ : AmpState d W₀) (q : Bool × Vec (2 * d)) (v : Bool) (x₁ : Vec (2 * d))
    (r : Vec (2 * d) × AmpAnc d W₀) :
    (qftX1 ψ).ofLp (q, v, x₁, r) =
      (qftZ2 (2 * d) (WithLp.toLp 2 fun x : Vec (2 * d) => ψ.ofLp (q, v, x, r))).ofLp x₁ := by
  rfl

/-- Involution swapping the oracle query slot `(q, v)` with `((xor c_tmp flag, x₁), a₁)`. -/
private def swapQ1Equiv (d : ℕ) (W₀ : Type*) (flag : Bool) :
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) where
  toFun p :=
    ((xor p.2.2.2.2.2.2.1 flag, p.2.2.1), p.2.2.2.2.2.2.2.1.1, p.1.2, p.2.2.2.1,
      p.2.2.2.2.1, p.2.2.2.2.2.1, xor p.1.1 flag, (p.2.1, p.2.2.2.2.2.2.2.1.2),
      p.2.2.2.2.2.2.2.2)
  invFun p :=
    ((xor p.2.2.2.2.2.2.1 flag, p.2.2.1), p.2.2.2.2.2.2.2.1.1, p.1.2, p.2.2.2.1,
      p.2.2.2.2.1, p.2.2.2.2.2.1, xor p.1.1 flag, (p.2.1, p.2.2.2.2.2.2.2.1.2),
      p.2.2.2.2.2.2.2.2)
  left_inv p := by
    rcases p with ⟨⟨bq, xq⟩, v, x₁, x₂, w₀, M, c, ⟨a₁, a₂⟩, a₃₄⟩
    cases bq <;> cases c <;> cases flag <;> rfl
  right_inv p := by
    rcases p with ⟨⟨bq, xq⟩, v, x₁, x₂, w₀, M, c, ⟨a₁, a₂⟩, a₃₄⟩
    cases bq <;> cases c <;> cases flag <;> rfl

/-- 1-query XOR circuit XORing `x (xor c_tmp flag, x₁)` into ancilla `a₁`. -/
private noncomputable def xorQuery1 {d : ℕ} {W₀ : Type*} [Fintype W₀] (flag : Bool)
    (x : Bool × Vec (2 * d) → Bool) : AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  ((((permUnitary (swapQ1Equiv d W₀ flag)).trans hadamardV).trans
    (valueOracle phaseStep x)).trans hadamardV).trans (permUnitary (swapQ1Equiv d W₀ flag))

private theorem isPhaseCircuit_xorQuery1 {d : ℕ} {W₀ : Type*} [Fintype W₀] (flag : Bool) :
    IsPhaseCircuit 1 (xorQuery1 (d := d) (W₀ := W₀) flag) := by
  have h1 := isPhaseCircuit_trans (isPhaseCircuit_const (permUnitary (swapQ1Equiv d W₀ flag)))
    (isPhaseCircuit_const hadamardV)
  have h2 := isPhaseCircuit_trans h1 isPhaseCircuit_oracle
  have h3 := isPhaseCircuit_trans h2 (isPhaseCircuit_const hadamardV)
  have h4 := isPhaseCircuit_trans h3 (isPhaseCircuit_const (permUnitary (swapQ1Equiv d W₀ flag)))
  exact h4

private theorem xorQuery1_apply {d : ℕ} {W₀ : Type*} [Fintype W₀] (flag : Bool)
    (x : Bool × Vec (2 * d) → Bool) (ψ : AmpState d W₀)
    (q : Bool × Vec (2 * d)) (v : Bool) (x₁ x₂ : Vec (2 * d))
    (w₀ : W₀) (M : GL (Fin (2 * d)) (ZMod 2)) (c : Bool) (a₁ a₂ : Bool) (a₃₄ : Bool × Bool) :
    (xorQuery1 flag x ψ).ofLp (q, v, x₁, x₂, w₀, M, c, (a₁, a₂), a₃₄) =
      ψ.ofLp (q, v, x₁, x₂, w₀, M, c, (xor a₁ (x (xor c flag, x₁)), a₂), a₃₄) := by
  simp only [xorQuery1, LinearIsometryEquiv.trans_apply, permUnitary_apply]
  have hswap_symm : (swapQ1Equiv d W₀ flag).symm (q, v, x₁, x₂, w₀, M, c, (a₁, a₂), a₃₄) =
      ((xor c flag, x₁), a₁, q.2, x₂, w₀, M, xor q.1 flag, (v, a₂), a₃₄) := rfl
  rw [hswap_symm, hadamardV_apply]
  have hmid : (WithLp.toLp 2 fun v' : Bool =>
      (valueOracle phaseStep x (hadamardV (permUnitary (swapQ1Equiv d W₀ flag) ψ))).ofLp
        ((xor c flag, x₁), v', q.2, x₂, w₀, M, xor q.1 flag, (v, a₂), a₃₄)) =
      phaseStep (x (xor c flag, x₁)) (hadamardBit (WithLp.toLp 2 fun v'' : Bool =>
        ψ.ofLp (q, v, x₁, x₂, w₀, M, c, (v'', a₂), a₃₄))) := by
    ext v'
    rw [valueOracle_apply]
    have hinner : (WithLp.toLp 2 fun v'' : Bool =>
        (hadamardV (permUnitary (swapQ1Equiv d W₀ flag) ψ)).ofLp
          ((xor c flag, x₁), v'', q.2, x₂, w₀, M, xor q.1 flag, (v, a₂), a₃₄)) =
        hadamardBit (WithLp.toLp 2 fun v''' : Bool =>
          ψ.ofLp (q, v, x₁, x₂, w₀, M, c, (v''', a₂), a₃₄)) := by
      ext v''
      rw [hadamardV_apply]
      have hsub : (WithLp.toLp 2 fun v''' : Bool =>
          (permUnitary (swapQ1Equiv d W₀ flag) ψ).ofLp
            ((xor c flag, x₁), v''', q.2, x₂, w₀, M, xor q.1 flag, (v, a₂), a₃₄)) =
          (WithLp.toLp 2 fun v''' : Bool =>
            ψ.ofLp (q, v, x₁, x₂, w₀, M, c, (v''', a₂), a₃₄)) := by
        ext v'''
        rw [permUnitary_apply]
        have hback : (swapQ1Equiv d W₀ flag).symm
            ((xor c flag, x₁), v''', q.2, x₂, w₀, M, xor q.1 flag, (v, a₂), a₃₄) =
            (q, v, x₁, x₂, w₀, M, c, (v''', a₂), a₃₄) := by
          rcases q with ⟨bq, xq⟩
          cases bq <;> cases c <;> cases flag <;> rfl
        rw [hback]
      rw [hsub]
    rw [hinner]
  rw [hmid, hadamardBit_phaseStep_hadamardBit]

/-- Involution swapping ancilla bits `a₁ ↔ a₂`. -/
private def swapA12Equiv (d : ℕ) (W₀ : Type*) :
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) where
  toFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1,
    p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    (p.2.2.2.2.2.2.2.1.2, p.2.2.2.2.2.2.2.1.1), p.2.2.2.2.2.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1, p.2.2.2.1,
    p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    (p.2.2.2.2.2.2.2.1.2, p.2.2.2.2.2.2.2.1.1), p.2.2.2.2.2.2.2.2)
  left_inv p := by rcases p with ⟨_, _, _, _, _, _, _, ⟨_, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _, ⟨_, _⟩, _⟩; rfl

/-- Coherent 2-query verifier `W₁` on banknote register 1 (`x₁`) writing outcomes to `(a₁, a₂)`. -/
private noncomputable def verCircuit1 {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (x : Bool × Vec (2 * d) → Bool) : AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  (((((xorQuery1 false x).trans qftX1).trans (permUnitary (swapA12Equiv d W₀))).trans
    (xorQuery1 true x)).trans (permUnitary (swapA12Equiv d W₀))).trans qftX1

private theorem isPhaseCircuit_verCircuit1 {d : ℕ} {W₀ : Type*} [Fintype W₀] :
    IsPhaseCircuit 2 (verCircuit1 (d := d) (W₀ := W₀)) := by
  have h1 := isPhaseCircuit_trans (isPhaseCircuit_xorQuery1 (d := d) (W₀ := W₀) false)
    (isPhaseCircuit_const qftX1)
  have h2 := isPhaseCircuit_trans h1 (isPhaseCircuit_const (permUnitary (swapA12Equiv d W₀)))
  have h3 := isPhaseCircuit_trans h2 (isPhaseCircuit_xorQuery1 (d := d) (W₀ := W₀) true)
  have h4 := isPhaseCircuit_trans h3 (isPhaseCircuit_const (permUnitary (swapA12Equiv d W₀)))
  have h5 := isPhaseCircuit_trans h4 (isPhaseCircuit_const qftX1)
  exact h5

/-- On states with `c_tmp = false` and `(a₁, a₂) = (false, false)`, `verCircuit1 (acOracle A)`
applies `verBranch A A⊥ b₁ b₂` to the `x₁`-slice and writes `(b₁, b₂)` into `(a₁, a₂)`. -/
private theorem verCircuit1_apply_of_subAnc0 {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) (ψ : AmpState d W₀)
    (hψ : ∀ q v x₁ x₂ w₀ M c a₁₂ a₃₄,
      ¬ (c = false ∧ a₁₂ = (false, false)) →
        ψ.ofLp (q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄) = 0)
    (q : Bool × Vec (2 * d)) (v : Bool) (x₁ x₂ : Vec (2 * d))
    (w₀ : W₀) (M : GL (Fin (2 * d)) (ZMod 2)) (b₁ b₂ : Bool) (a₃₄ : Bool × Bool) :
    (verCircuit1 (acOracle A) ψ).ofLp (q, v, x₁, x₂, w₀, M, false, (b₁, b₂), a₃₄) =
      (verBranch A (orthComplement A) b₁ b₂
        (WithLp.toLp 2 fun x : Vec (2 * d) =>
          ψ.ofLp (q, v, x, x₂, w₀, M, false, (false, false), a₃₄))).ofLp x₁ := by
  classical
  set φ : EuclideanSpace ℂ (Vec (2 * d)) :=
    WithLp.toLp 2 fun x : Vec (2 * d) => ψ.ofLp (q, v, x, x₂, w₀, M, false, (false, false), a₃₄)
  have h1 : ∀ y b₁' b₂',
      (xorQuery1 false (acOracle A) ψ).ofLp (q, v, y, x₂, w₀, M, false, (b₁', b₂'), a₃₄) =
        if b₂' = false then
          (if b₁' then subspaceProj A φ else subspaceProjCompl A φ).ofLp y
        else 0 := by
    intro y b₁' b₂'
    rw [xorQuery1_apply]
    cases b₂'
    · simp only [↓reduceIte, Bool.xor_false]
      rw [acOracle_false]
      by_cases hy : y ∈ A
      · have ht : subspaceOracle A y = true := (subspaceOracle_eq_true A y).mpr hy
        rw [ht]
        cases b₁'
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, subspaceProjCompl_apply, hy]
          exact hψ _ _ _ _ _ _ _ _ _ (by simp)
        · simp only [Bool.true_xor, Bool.not_true, ↓reduceIte, subspaceProj_apply, hy]; rfl
      · have hf : subspaceOracle A y = false := (subspaceOracle_eq_false A y).mpr hy
        rw [hf]
        cases b₁'
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, subspaceProjCompl_apply, hy]
          rfl
        · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, subspaceProj_apply, hy]
          exact hψ _ _ _ _ _ _ _ _ _ (by simp)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      exact hψ _ _ _ _ _ _ _ _ _ (by simp)
  have h2 : ∀ y b₁' b₂',
      (qftX1 (xorQuery1 false (acOracle A) ψ)).ofLp (q, v, y, x₂, w₀, M, false, (b₁', b₂'), a₃₄) =
        if b₂' = false then
          (qftZ2 (2 * d) (if b₁' then subspaceProj A φ else subspaceProjCompl A φ)).ofLp y
        else 0 := by
    intro y b₁' b₂'
    rw [qftX1_apply]
    cases b₂'
    · simp only [↓reduceIte]
      have heq : (WithLp.toLp 2 fun x : Vec (2 * d) =>
          (xorQuery1 false (acOracle A) ψ).ofLp (q, v, x, x₂, w₀, M, false, (b₁', false), a₃₄)) =
          (if b₁' then subspaceProj A φ else subspaceProjCompl A φ) := by
        ext z; exact h1 z b₁' false
      rw [heq]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hz : (WithLp.toLp 2 fun x : Vec (2 * d) =>
          (xorQuery1 false (acOracle A) ψ).ofLp (q, v, x, x₂, w₀, M, false, (b₁', true), a₃₄)) =
          0 := by
        ext z; exact h1 z b₁' true
      rw [hz, map_zero]; rfl
  have h3 : ∀ y,
      ((permUnitary (swapA12Equiv d W₀))
        (xorQuery1 true (acOracle A)
          ((permUnitary (swapA12Equiv d W₀))
            (qftX1 (xorQuery1 false (acOracle A) ψ))))).ofLp
          (q, v, y, x₂, w₀, M, false, (b₁, b₂), a₃₄) =
        (if b₂ then subspaceProj (orthComplement A)
          (qftZ2 (2 * d) (if b₁ then subspaceProj A φ else subspaceProjCompl A φ))
        else subspaceProjCompl (orthComplement A)
          (qftZ2 (2 * d) (if b₁ then subspaceProj A φ else subspaceProjCompl A φ))).ofLp y := by
    intro y
    rw [permUnitary_apply]
    change (xorQuery1 true (acOracle A) _).ofLp (q, v, y, x₂, w₀, M, false, (b₂, b₁), a₃₄) = _
    rw [xorQuery1_apply, permUnitary_apply]
    change (qftX1 (xorQuery1 false (acOracle A) ψ)).ofLp
      (q, v, y, x₂, w₀, M, false, (b₁, xor b₂ (acOracle A (xor false true, y))), a₃₄) = _
    rw [h2, Bool.false_xor, acOracle_true]
    by_cases hy : y ∈ orthComplement A
    · have ht : subspaceOracle (orthComplement A) y = true :=
        (subspaceOracle_eq_true (orthComplement A) y).mpr hy
      rw [ht]
      cases b₂ <;> simp [subspaceProj_apply, subspaceProjCompl_apply, hy]
    · have hf : subspaceOracle (orthComplement A) y = false :=
        (subspaceOracle_eq_false (orthComplement A) y).mpr hy
      rw [hf]
      cases b₂ <;> simp [subspaceProj_apply, subspaceProjCompl_apply, hy]
  simp only [verCircuit1, LinearIsometryEquiv.trans_apply]
  rw [qftX1_apply]
  have hvec : (WithLp.toLp 2 fun x : Vec (2 * d) =>
      ((permUnitary (swapA12Equiv d W₀))
        (xorQuery1 true (acOracle A)
          ((permUnitary (swapA12Equiv d W₀))
            (qftX1 (xorQuery1 false (acOracle A) ψ))))).ofLp
          (q, v, x, x₂, w₀, M, false, (b₁, b₂), a₃₄)) =
      (if b₂ then subspaceProj (orthComplement A)
        (qftZ2 (2 * d) (if b₁ then subspaceProj A φ else subspaceProjCompl A φ))
      else subspaceProjCompl (orthComplement A)
        (qftZ2 (2 * d) (if b₁ then subspaceProj A φ else subspaceProjCompl A φ))) := by
    ext y; exact h3 y
  rw [hvec, verBranch_apply, orthComplement_orthComplement]
  cases b₁ <;> cases b₂ <;> simp

/-- `verCircuit1 x` preserves `c_tmp = false` whenever the input has `c_tmp = false`. -/
private theorem verCircuit1_eq_zero_of_c_true {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (x : Bool × Vec (2 * d) → Bool) (ψ : AmpState d W₀)
    (hψ : ∀ q v x₁ x₂ w₀ M a₁₂ a₃₄, ψ.ofLp (q, v, x₁, x₂, w₀, M, true, a₁₂, a₃₄) = 0)
    (q : Bool × Vec (2 * d)) (v : Bool) (x₁ x₂ : Vec (2 * d))
    (w₀ : W₀) (M : GL (Fin (2 * d)) (ZMod 2)) (a₁₂ a₃₄ : Bool × Bool) :
    (verCircuit1 x ψ).ofLp (q, v, x₁, x₂, w₀, M, true, a₁₂, a₃₄) = 0 := by
  have hstep1 : ∀ y b₁ b₂,
      (xorQuery1 false x ψ).ofLp (q, v, y, x₂, w₀, M, true, (b₁, b₂), a₃₄) = 0 := by
    intro y b₁ b₂; rw [xorQuery1_apply]; exact hψ _ _ _ _ _ _ _ _
  have hstep2 : ∀ y b₁ b₂,
      (qftX1 (xorQuery1 false x ψ)).ofLp (q, v, y, x₂, w₀, M, true, (b₁, b₂), a₃₄) = 0 := by
    intro y b₁ b₂; rw [qftX1_apply]
    have hz : (WithLp.toLp 2 fun z : Vec (2 * d) =>
        (xorQuery1 false x ψ).ofLp (q, v, z, x₂, w₀, M, true, (b₁, b₂), a₃₄)) = 0 := by
      ext z; exact hstep1 z b₁ b₂
    rw [hz, map_zero]; rfl
  simp only [verCircuit1, LinearIsometryEquiv.trans_apply]
  rw [qftX1_apply]
  have hz : (WithLp.toLp 2 fun z : Vec (2 * d) =>
      ((permUnitary (swapA12Equiv d W₀))
        (xorQuery1 true x
          ((permUnitary (swapA12Equiv d W₀))
            (qftX1 (xorQuery1 false x ψ))))).ofLp
          (q, v, z, x₂, w₀, M, true, a₁₂, a₃₄)) = 0 := by
    ext z
    rw [permUnitary_apply]
    change (xorQuery1 true x _).ofLp (q, v, z, x₂, w₀, M, true, (a₁₂.2, a₁₂.1), a₃₄) = 0
    rw [xorQuery1_apply, permUnitary_apply]
    exact hstep2 z a₁₂.1 _
  rw [hz, map_zero]; rfl

/-- Involution swapping banknote register 1 `(x₁, a₁₂)` with banknote register 2 `(x₂, a₃₄)`. -/
private def swapBank12Equiv (d : ℕ) (W₀ : Type*) :
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) ≃
    ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × AmpAnc d W₀) where
  toFun p := (p.1, p.2.1, p.2.2.2.1, p.2.2.1,
    p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.2.1)
  invFun p := (p.1, p.2.1, p.2.2.2.1, p.2.2.1,
    p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2, p.2.2.2.2.2.2.2.1)
  left_inv p := by rcases p with ⟨_, _, _, _, _, _, _, _, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _, _, _⟩; rfl

/-- Coherent 2-query verifier `W₂` on banknote register 2 (`x₂`) writing outcomes to `(a₃, a₄)`. -/
private noncomputable def verCircuit2 {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (x : Bool × Vec (2 * d) → Bool) : AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  ((permUnitary (swapBank12Equiv d W₀)).trans (verCircuit1 x)).trans
    (permUnitary (swapBank12Equiv d W₀))

private theorem isPhaseCircuit_verCircuit2 {d : ℕ} {W₀ : Type*} [Fintype W₀] :
    IsPhaseCircuit 2 (verCircuit2 (d := d) (W₀ := W₀)) := by
  have h1 := isPhaseCircuit_trans (isPhaseCircuit_const (permUnitary (swapBank12Equiv d W₀)))
    (isPhaseCircuit_verCircuit1 (d := d) (W₀ := W₀))
  have h2 := isPhaseCircuit_trans h1 (isPhaseCircuit_const (permUnitary (swapBank12Equiv d W₀)))
  exact h2

/-- Combined 4-query coherent two-copy verifier `W₁₂ = W₂ ∘ W₁`. -/
private noncomputable def verCircuit12 {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (x : Bool × Vec (2 * d) → Bool) : AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  (verCircuit1 x).trans (verCircuit2 x)

private theorem isPhaseCircuit_verCircuit12 {d : ℕ} {W₀ : Type*} [Fintype W₀] :
    IsPhaseCircuit 4 (verCircuit12 (d := d) (W₀ := W₀)) :=
  isPhaseCircuit_trans isPhaseCircuit_verCircuit1 isPhaseCircuit_verCircuit2

/-! ### Reflections `reflInit` and `reflGood` and projection `pGoodAmp` -/

/-- Diagonal sign flip for `reflInit` marking
`((false, 0), false, x₁, 0, w₀, 1, false, (true, true), (false, false))`. -/
private noncomputable def zInit {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀] (w₀ : W₀) :
    AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  diagSignUnitary fun p =>
    decide (p.1 = (false, 0) ∧ p.2.1 = false ∧ p.2.2.2.1 = 0 ∧
      p.2.2.2.2 = (w₀, 1, false, (true, true), (false, false)))

/-- 4-query reflection `R_init = W₁† Z_init W₁` reflecting around `embedAmp w₀ (subspaceState A)`
on `SubAnc0`. -/
noncomputable def reflInit {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀] (w₀ : W₀)
    (x : Bool × Vec (2 * d) → Bool) : AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  ((verCircuit1 x).trans (zInit w₀)).trans (verCircuit1 x).symm

theorem isPhaseCircuit_reflInit {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀]
    (w₀ : W₀) : IsPhaseCircuit 4 (reflInit (d := d) w₀) := by
  have h1 := isPhaseCircuit_trans (isPhaseCircuit_verCircuit1 (d := d) (W₀ := W₀))
    (isPhaseCircuit_const (zInit w₀))
  have h2 := isPhaseCircuit_trans h1
    (isPhaseCircuit_symm (isPhaseCircuit_verCircuit1 (d := d) (W₀ := W₀)))
  exact h2

/-- Diagonal sign flip for `reflGood` marking
`c_tmp = false ∧ a₁₂ = (true, true) ∧ a₃₄ = (true, true)`. -/
private noncomputable def zGood {d : ℕ} {W₀ : Type*} [Fintype W₀] :
    AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  diagSignUnitary fun p =>
    decide (p.2.2.2.2.2.2.1 = false ∧
      p.2.2.2.2.2.2.2.1 = (true, true) ∧
      p.2.2.2.2.2.2.2.2 = (true, true))

/-- 8-query reflection `R_good = W₁₂† Z_good W₁₂` reflecting around the two-copy acceptance
projection on `SubAnc0`. -/
noncomputable def reflGood {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (x : Bool × Vec (2 * d) → Bool) : AmpState d W₀ ≃ₗᵢ[ℂ] AmpState d W₀ :=
  ((verCircuit12 x).trans zGood).trans (verCircuit12 x).symm

theorem isPhaseCircuit_reflGood {d : ℕ} {W₀ : Type*} [Fintype W₀] :
    IsPhaseCircuit 8 (reflGood (d := d) (W₀ := W₀)) := by
  have h1 := isPhaseCircuit_trans (isPhaseCircuit_verCircuit12 (d := d) (W₀ := W₀))
    (isPhaseCircuit_const zGood)
  have h2 := isPhaseCircuit_trans h1
    (isPhaseCircuit_symm (isPhaseCircuit_verCircuit12 (d := d) (W₀ := W₀)))
  exact h2

/-- Two-copy acceptance projection pulled back to `AmpState d W₀`. -/
noncomputable def pGoodAmp {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) : AmpState d W₀ →ₗ[ℂ] AmpState d W₀ :=
  reassocClonerState.symm.toLinearMap.comp
    ((twoCopyAcceptOp A).comp reassocClonerState.toLinearMap)

theorem pGoodAmp_apply {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) (ψ : AmpState d W₀)
    (q : Bool × Vec (2 * d)) (v : Bool) (x₁ x₂ : Vec (2 * d)) (anc : AmpAnc d W₀) :
    (pGoodAmp A ψ).ofLp (q, v, x₁, x₂, anc) =
      (twoCopyAcceptOp A (reassocClonerState ψ)).ofLp (x₁, x₂, q, v, anc) := by
  simp [pGoodAmp, reassocClonerState_symm_apply]

theorem pGoodAmp_idempotent {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) (ψ : AmpState d W₀) :
    pGoodAmp A (pGoodAmp A ψ) = pGoodAmp A ψ := by
  change reassocClonerState.symm (twoCopyAcceptOp A (reassocClonerState
    (reassocClonerState.symm (twoCopyAcceptOp A (reassocClonerState ψ))))) =
    reassocClonerState.symm (twoCopyAcceptOp A (reassocClonerState ψ))
  rw [reassocClonerState.apply_symm_apply, twoCopyAcceptOp_idempotent]

theorem pGoodAmp_self_adjoint_inner {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) (ψ φ : AmpState d W₀) :
    inner ℂ (pGoodAmp A ψ) φ = inner ℂ ψ (pGoodAmp A φ) := by
  change inner ℂ (reassocClonerState.symm (twoCopyAcceptOp A (reassocClonerState ψ))) φ =
    inner ℂ ψ (reassocClonerState.symm (twoCopyAcceptOp A (reassocClonerState φ)))
  rw [← reassocClonerState.inner_map_map, reassocClonerState.apply_symm_apply,
    twoCopyAcceptOp_self_adjoint_inner]
  have hR := reassocClonerState.inner_map_map ψ
    (reassocClonerState.symm (twoCopyAcceptOp A (reassocClonerState φ)))
  rwa [reassocClonerState.apply_symm_apply] at hR

theorem norm_sq_pGoodAmp {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) (ψ : AmpState d W₀) :
    ‖pGoodAmp A ψ‖ ^ 2 = twoCopyAcceptProb A (reassocClonerState ψ) := by
  rw [twoCopyAcceptProb_eq_norm_sq]
  change ‖reassocClonerState.symm (twoCopyAcceptOp A (reassocClonerState ψ))‖ ^ 2 =
    ‖twoCopyAcceptOp A (reassocClonerState ψ)‖ ^ 2
  rw [reassocClonerState.symm.norm_map]

theorem pGoodAmp_mem_subAnc0 {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) {ψ : AmpState d W₀} (hψ : ψ ∈ SubAnc0 d W₀) :
    pGoodAmp A ψ ∈ SubAnc0 d W₀ := by
  rw [mem_subAnc0_iff] at hψ ⊢
  intro q v x₁ x₂ w₀ M c a₁₂ a₃₄ h
  rw [pGoodAmp_apply, twoCopyAcceptOp_apply]
  have hz : ∑ x' : Vec (2 * d), ∑ y' : Vec (2 * d),
      star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
        (reassocClonerState ψ).ofLp (x', y', q, v, w₀, M, c, a₁₂, a₃₄) = 0 := by
    refine sum_eq_zero fun x' _ => sum_eq_zero fun y' _ => ?_
    rw [reassocClonerState_apply, hψ _ _ _ _ _ _ _ _ _ h, mul_zero]
  rw [hz, mul_zero]

/-- Exact action of `reflInit w₀ (acOracle A)` on `SubAnc0`: reflection about
`embedAmp w₀ (subspaceState A)`. -/
theorem reflInit_apply_of_subAnc0 {d : ℕ} {W₀ : Type*} [Fintype W₀] [DecidableEq W₀]
    (w₀ : W₀) (A : SubspaceZ2 (2 * d)) {ψ : AmpState d W₀} (hψ : ψ ∈ SubAnc0 d W₀) :
    reflInit w₀ (acOracle A) ψ =
      ψ - (2 * inner ℂ (embedAmp w₀ (subspaceState A)) ψ) • embedAmp w₀ (subspaceState A) := by
  set α₀ := embedAmp w₀ (subspaceState A)
  have hψ1 : ∀ q v x₁ x₂ w' M c a₁₂ a₃₄,
      ¬ (c = false ∧ a₁₂ = (false, false)) →
        ψ.ofLp (q, v, x₁, x₂, w', M, c, a₁₂, a₃₄) = 0 := by
    intro q v x₁ x₂ w' M c a₁₂ a₃₄ h
    exact (mem_subAnc0_iff ψ).mp hψ _ _ _ _ _ _ _ _ _ (fun hc => h ⟨hc.1, hc.2.1⟩)
  have hα1 : ∀ q v x₁ x₂ w' M c a₁₂ a₃₄,
      ¬ (c = false ∧ a₁₂ = (false, false)) →
        α₀.ofLp (q, v, x₁, x₂, w', M, c, a₁₂, a₃₄) = 0 := by
    intro q v x₁ x₂ w' M c a₁₂ a₃₄ h
    exact (mem_subAnc0_iff α₀).mp (embedAmp_mem_subAnc0 w₀ (subspaceState A))
      _ _ _ _ _ _ _ _ _ (fun hc => h ⟨hc.1, hc.2.1⟩)
  have hinner : inner ℂ α₀ ψ =
      inner ℂ (subspaceState A)
        (WithLp.toLp 2 fun x : Vec (2 * d) => ψ.ofLp ((false, 0), false, x, 0, defaultAnc w₀)) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
    rw [sum_eq_single (false, (0 : Vec (2 * d)))]
    · rw [Fintype.sum_prod_type, sum_eq_single false]
      · rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, sum_eq_single (0 : Vec (2 * d))]
        · rw [sum_eq_single (defaultAnc w₀)]
          · simp [α₀, embedAmp_apply]
          · intro anc _ hanc; simp [α₀, embedAmp_apply, hanc]
          · intro h; exact absurd (mem_univ _) h
        · intro x₂ _ hx₂; refine sum_eq_zero fun anc _ => ?_; simp [α₀, embedAmp_apply, hx₂]
        · intro h; exact absurd (mem_univ _) h
      · intro v _ hv; refine sum_eq_zero fun r _ => ?_; simp [α₀, embedAmp_apply, hv]
      · intro h; exact absurd (mem_univ _) h
    · intro q _ hq; refine sum_eq_zero fun r _ => ?_; simp [α₀, embedAmp_apply, hq]
    · intro h; exact absurd (mem_univ _) h
  have hα_slice : (WithLp.toLp 2 fun x : Vec (2 * d) =>
      α₀.ofLp ((false, 0), false, x, 0, w₀, 1, false, (false, false), (false, false))) =
      subspaceState A := by
    ext x; simp [α₀, embedAmp_apply, defaultAnc]
  have hkey : zInit w₀ (verCircuit1 (acOracle A) ψ) =
      verCircuit1 (acOracle A) (ψ - (2 * inner ℂ α₀ ψ) • α₀) := by
    rw [map_sub, map_smul]
    ext ⟨q, v, x₁, x₂, w', M, c, a₁₂, a₃₄⟩
    rw [zInit, diagSignUnitary_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hcond : q = (false, 0) ∧ v = false ∧ x₂ = 0 ∧
        (w', M, c, a₁₂, a₃₄) = (w₀, 1, false, (true, true), (false, false))
    · rcases hcond with ⟨hq, hv, hx₂, hanc⟩
      simp only [Prod.mk.injEq] at hanc
      rcases hanc with ⟨hw', hM, hc, ha12, ha34⟩
      subst hq; subst hv; subst hx₂; subst hw'; subst hM; subst hc; subst ha12; subst ha34
      simp only [and_self, decide_true, ↓reduceIte]
      rw [verCircuit1_apply_of_subAnc0 A ψ hψ1, verCircuit1_apply_of_subAnc0 A α₀ hα1, hα_slice,
        ← verAcceptOp_eq_verBranch, ac12_lemma21_accept,
        verAcceptOp_subspaceState_of_le le_rfl le_rfl, hinner]
      simp only [PiLp.smul_apply, smul_eq_mul, defaultAnc]
      ring
    · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hα_zero : (verCircuit1 (acOracle A) α₀).ofLp (q, v, x₁, x₂, w', M, c, a₁₂, a₃₄) = 0 := by
        cases c
        · rcases a₁₂ with ⟨b₁, b₂⟩
          rw [verCircuit1_apply_of_subAnc0 A α₀ hα1]
          by_cases hrest : q = (false, 0) ∧ v = false ∧ x₂ = 0 ∧
              w' = w₀ ∧ M = 1 ∧ a₃₄ = (false, false)
          · rcases hrest with ⟨hq, hv, hx₂, hw', hM, ha34⟩
            subst hq; subst hv; subst hx₂; subst hw'; subst hM; subst ha34
            have hne : (b₁, b₂) ≠ (true, true) := by
              intro heq; apply hcond; refine ⟨rfl, rfl, rfl, ?_⟩; simp [heq]
            rw [hα_slice, verBranch_subspaceState_eq_zero_of_ne le_rfl le_rfl hne]; rfl
          · have hslice0 : (WithLp.toLp 2 fun x : Vec (2 * d) => α₀.ofLp
                (q, v, x, x₂, w', M, false, (false, false), a₃₄)) = 0 := by
              ext x
              change (embedAmp w₀ (subspaceState A)).ofLp _ = 0
              rw [embedAmp_apply]
              split_ifs with hc
              · exfalso; apply hrest
                rcases hc with ⟨h1, h2, h3, h4⟩
                simp only [defaultAnc, Prod.mk.injEq] at h4
                exact ⟨h1, h2, h3, h4.1, h4.2.1, h4.2.2.2.2⟩
              · rfl
            rw [hslice0, map_zero]; rfl
        · exact verCircuit1_eq_zero_of_c_true (acOracle A) α₀
            (fun q v x₁ x₂ w' M a₁₂ a₃₄ => hα1 q v x₁ x₂ w' M true a₁₂ a₃₄ (by simp))
            q v x₁ x₂ w' M a₁₂ a₃₄
      rw [hα_zero, mul_zero, sub_zero]
  simp only [reflInit, LinearIsometryEquiv.trans_apply]
  rw [hkey, LinearIsometryEquiv.symm_apply_apply]

/-- Exact action of `reflGood (acOracle A)` on `SubAnc0`: `ψ - 2 · pGoodAmp A ψ`. -/
theorem reflGood_apply_of_subAnc0 {d : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : SubspaceZ2 (2 * d)) {ψ : AmpState d W₀} (hψ : ψ ∈ SubAnc0 d W₀) :
    reflGood (acOracle A) ψ = ψ - (2 : ℂ) • pGoodAmp A ψ := by
  have hW1_zero_a34 : ∀ (φ : AmpState d W₀), φ ∈ SubAnc0 d W₀ →
      ∀ q v x₁ x₂ w₀ M c a₁₂ a₃₄,
        ¬ (c = false ∧ a₃₄ = (false, false)) →
          (verCircuit1 (acOracle A) φ).ofLp (q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄) = 0 := by
    intro φ hφ q v x₁ x₂ w₀ M c a₁₂ a₃₄ h
    have hφ1 : ∀ q v x₁ x₂ w₀ M c a₁₂ a₃₄,
        ¬ (c = false ∧ a₁₂ = (false, false)) →
          φ.ofLp (q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄) = 0 := fun q v x₁ x₂ w₀ M c a₁₂ a₃₄ h' =>
      (mem_subAnc0_iff φ).mp hφ _ _ _ _ _ _ _ _ _ (fun hc => h' ⟨hc.1, hc.2.1⟩)
    cases c
    · have ha34 : a₃₄ ≠ (false, false) := fun heq => h ⟨rfl, heq⟩
      rcases a₁₂ with ⟨b₁, b₂⟩
      rw [verCircuit1_apply_of_subAnc0 A φ hφ1]
      have hz : (WithLp.toLp 2 fun x : Vec (2 * d) =>
          φ.ofLp (q, v, x, x₂, w₀, M, false, (false, false), a₃₄)) = 0 := by
        ext x; exact (mem_subAnc0_iff φ).mp hφ _ _ _ _ _ _ _ _ _ (fun hc => ha34 hc.2.2)
      rw [hz, map_zero]; rfl
    · exact verCircuit1_eq_zero_of_c_true (acOracle A) φ
        (fun q v x₁ x₂ w₀ M a₁₂ a₃₄ => hφ1 q v x₁ x₂ w₀ M true a₁₂ a₃₄ (by simp))
        q v x₁ x₂ w₀ M a₁₂ a₃₄
  have hW12_apply : ∀ (φ : AmpState d W₀), φ ∈ SubAnc0 d W₀ →
      ∀ q v x₁ x₂ w₀ M b₁ b₂ b₃ b₄,
        (verCircuit12 (acOracle A) φ).ofLp (q, v, x₁, x₂, w₀, M, false, (b₁, b₂), (b₃, b₄)) =
          (verBranch A (orthComplement A) b₃ b₄
            (WithLp.toLp 2 fun y : Vec (2 * d) =>
              (verBranch A (orthComplement A) b₁ b₂
                (WithLp.toLp 2 fun x : Vec (2 * d) =>
                  φ.ofLp (q, v, x, y, w₀, M, false, (false, false), (false, false)))).ofLp
                x₁)).ofLp x₂ := by
    intro φ hφ q v x₁ x₂ w₀ M b₁ b₂ b₃ b₄
    have hφ1 : ∀ q v x₁ x₂ w₀ M c a₁₂ a₃₄,
        ¬ (c = false ∧ a₁₂ = (false, false)) →
          φ.ofLp (q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄) = 0 := fun q v x₁ x₂ w₀ M c a₁₂ a₃₄ h' =>
      (mem_subAnc0_iff φ).mp hφ _ _ _ _ _ _ _ _ _ (fun hc => h' ⟨hc.1, hc.2.1⟩)
    simp only [verCircuit12, verCircuit2, LinearIsometryEquiv.trans_apply]
    rw [permUnitary_apply]
    change (verCircuit1 (acOracle A)
      (permUnitary (swapBank12Equiv d W₀) (verCircuit1 (acOracle A) φ))).ofLp
        (q, v, x₂, x₁, w₀, M, false, (b₃, b₄), (b₁, b₂)) = _
    have hswap : ∀ q v y x w₀ M c a₃₄ a₁₂,
        ¬ (c = false ∧ a₃₄ = (false, false)) →
          (permUnitary (swapBank12Equiv d W₀) (verCircuit1 (acOracle A) φ)).ofLp
            (q, v, y, x, w₀, M, c, a₃₄, a₁₂) = 0 := by
      intro q v y x w₀ M c a₃₄ a₁₂ hc
      rw [permUnitary_apply]
      exact hW1_zero_a34 φ hφ q v x y w₀ M c a₁₂ a₃₄ hc
    rw [verCircuit1_apply_of_subAnc0 A _ hswap]
    have hvec : (WithLp.toLp 2 fun y : Vec (2 * d) =>
        (permUnitary (swapBank12Equiv d W₀) (verCircuit1 (acOracle A) φ)).ofLp
          (q, v, y, x₁, w₀, M, false, (false, false), (b₁, b₂))) =
        (WithLp.toLp 2 fun y : Vec (2 * d) =>
          (verBranch A (orthComplement A) b₁ b₂
            (WithLp.toLp 2 fun x : Vec (2 * d) =>
              φ.ofLp (q, v, x, y, w₀, M, false, (false, false), (false, false)))).ofLp x₁) := by
      ext y
      rw [permUnitary_apply]
      exact verCircuit1_apply_of_subAnc0 A φ hφ1 q v x₁ y w₀ M b₁ b₂ (false, false)
    rw [hvec]
  have hP_mem : pGoodAmp A ψ ∈ SubAnc0 d W₀ := pGoodAmp_mem_subAnc0 A hψ
  have hkey : zGood (verCircuit12 (acOracle A) ψ) =
      verCircuit12 (acOracle A) (ψ - (2 : ℂ) • pGoodAmp A ψ) := by
    rw [map_sub, map_smul]
    ext ⟨q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄⟩
    rw [zGood, diagSignUnitary_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hcond : c = false ∧ a₁₂ = (true, true) ∧ a₃₄ = (true, true)
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp only [and_self, decide_true, ↓reduceIte]
      rw [hW12_apply ψ hψ, hW12_apply (pGoodAmp A ψ) hP_mem]
      have heval : ∀ (φ : AmpState d W₀),
          (verBranch A (orthComplement A) true true
            (WithLp.toLp 2 fun y : Vec (2 * d) =>
              (verBranch A (orthComplement A) true true
                (WithLp.toLp 2 fun x : Vec (2 * d) =>
                  φ.ofLp (q, v, x, y, w₀, M, false, (false, false), (false, false)))).ofLp
                x₁)).ofLp x₂ =
          (twoCopyAcceptOp A (reassocClonerState φ)).ofLp
            (x₁, x₂, q, v, w₀, M, false, (false, false), (false, false)) := by
        intro φ
        rw [← verAcceptOp_eq_verBranch, ac12_lemma21_accept, twoCopyAcceptOp_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, reassocClonerState_apply]
        rw [PiLp.inner_apply]
        have hinner2 : ∑ y : Vec (2 * d), inner ℂ ((subspaceState A).ofLp y)
            ((verAcceptOp A (orthComplement A)
              (WithLp.toLp 2 fun x : Vec (2 * d) =>
                φ.ofLp (q, v, x, y, w₀, M, false, (false, false), (false, false)))).ofLp x₁) =
            (subspaceState A).ofLp x₁ *
              ∑ x' : Vec (2 * d), ∑ y' : Vec (2 * d),
                star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
                  φ.ofLp (q, v, x', y', w₀, M, false, (false, false), (false, false)) := by
          have hterm : ∀ y : Vec (2 * d), inner ℂ ((subspaceState A).ofLp y)
              ((verAcceptOp A (orthComplement A)
                (WithLp.toLp 2 fun x : Vec (2 * d) =>
                  φ.ofLp (q, v, x, y, w₀, M, false, (false, false), (false, false)))).ofLp x₁) =
              (subspaceState A).ofLp x₁ *
                ∑ x' : Vec (2 * d),
                  star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y) *
                    φ.ofLp (q, v, x', y, w₀, M, false, (false, false), (false, false)) := by
            intro y
            rw [ac12_lemma21_accept]
            simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply',
              ← Complex.star_def, star_mul, mul_sum, sum_mul]
            refine sum_congr rfl fun x' _ => by ring
          simp_rw [hterm, ← mul_sum]
          congr 1
          exact Finset.sum_comm
        rw [hinner2]; ring
      rw [heval ψ, heval (pGoodAmp A ψ)]
      have hidem : (twoCopyAcceptOp A (reassocClonerState (pGoodAmp A ψ))).ofLp
          (x₁, x₂, q, v, w₀, M, false, (false, false), (false, false)) =
          (twoCopyAcceptOp A (reassocClonerState ψ)).ofLp
            (x₁, x₂, q, v, w₀, M, false, (false, false), (false, false)) := by
        have hre : reassocClonerState (pGoodAmp A ψ) =
            twoCopyAcceptOp A (reassocClonerState ψ) := by
          simp [pGoodAmp]
        rw [hre, twoCopyAcceptOp_idempotent]
      rw [hidem]; ring
    · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hP_zero : (verCircuit12 (acOracle A) (pGoodAmp A ψ)).ofLp
          (q, v, x₁, x₂, w₀, M, c, a₁₂, a₃₄) = 0 := by
        cases c
        · rcases a₁₂ with ⟨b₁, b₂⟩
          rcases a₃₄ with ⟨b₃, b₄⟩
          rw [hW12_apply (pGoodAmp A ψ) hP_mem]
          set coeff : ℂ := ∑ x' : Vec (2 * d), ∑ y' : Vec (2 * d),
            star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
              ψ.ofLp (q, v, x', y', w₀, M, false, (false, false), (false, false))
          have hslice : ∀ y : Vec (2 * d), (WithLp.toLp 2 fun x : Vec (2 * d) =>
              (pGoodAmp A ψ).ofLp (q, v, x, y, w₀, M, false, (false, false), (false, false))) =
              ((subspaceState A).ofLp y * coeff) • subspaceState A := by
            intro y; ext x
            dsimp only
            rw [pGoodAmp_apply, twoCopyAcceptOp_apply]
            simp only [reassocClonerState_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          by_cases h12 : (b₁, b₂) = (true, true)
          · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
            have h34 : (b₃, b₄) ≠ (true, true) := fun heq => hcond ⟨rfl, rfl, heq⟩
            have hvec2 : (WithLp.toLp 2 fun y : Vec (2 * d) =>
                (verBranch A (orthComplement A) true true
                  (WithLp.toLp 2 fun x : Vec (2 * d) => (pGoodAmp A ψ).ofLp
                    (q, v, x, y, w₀, M, false, (false, false), (false, false)))).ofLp x₁) =
                ((subspaceState A).ofLp x₁ * coeff) • subspaceState A := by
              ext y
              dsimp only
              rw [hslice y, map_smul, ← verAcceptOp_eq_verBranch,
                verAcceptOp_subspaceState_of_le le_rfl le_rfl]
              simp only [PiLp.smul_apply, smul_eq_mul]; ring
            rw [hvec2, map_smul, verBranch_subspaceState_eq_zero_of_ne le_rfl le_rfl h34,
              smul_zero]; rfl
          · have hvec2 : (WithLp.toLp 2 fun y : Vec (2 * d) =>
                (verBranch A (orthComplement A) b₁ b₂
                  (WithLp.toLp 2 fun x : Vec (2 * d) => (pGoodAmp A ψ).ofLp
                    (q, v, x, y, w₀, M, false, (false, false), (false, false)))).ofLp x₁) = 0 := by
              ext y
              dsimp only
              rw [hslice y, map_smul, verBranch_subspaceState_eq_zero_of_ne le_rfl le_rfl h12,
                smul_zero]; rfl
            rw [hvec2, map_zero]; rfl
        · simp only [verCircuit12, verCircuit2, LinearIsometryEquiv.trans_apply]
          rw [permUnitary_apply]
          exact verCircuit1_eq_zero_of_c_true (acOracle A) _
            (fun q v y x w₀ M a₃₄ a₁₂ => by
              rw [permUnitary_apply]
              exact hW1_zero_a34 (pGoodAmp A ψ) hP_mem q v x y w₀ M true a₁₂ a₃₄ (by simp))
            q v x₂ x₁ w₀ M a₃₄ a₁₂
      rw [hP_zero, mul_zero, sub_zero]
  simp only [reflGood, LinearIsometryEquiv.trans_apply]
  rw [hkey, LinearIsometryEquiv.symm_apply_apply]

end Papers.arxiv_2110_09733
