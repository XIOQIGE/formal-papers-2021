module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boisseau, Paweł Sobociński,
   "String Diagrammatic Electrical Circuit Theory", arXiv:2106.07763,
   https://arxiv.org/abs/2106.07763, DOI: https://doi.org/10.4204/EPTCS.372.13. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07763.Representation

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Thévenin's Theorem (Section 5.3, Appendix A.5)

This module formalizes **Lemma `thm:passive-thevenin`** (Passive Thévenin Theorem,
`main.tex:1227-1250`) and **Theorem `thm:theveninFull`** (Thévenin's Theorem,
`main.tex:1009-1021`, Appendix A.5 `main.tex:1252-1272`) of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`):

- `extendLinear` and `ratFuncRetract`: base extension of real linear relations `LinRel ℝ p q` to
  `LinRel (RatFunc ℝ) p q` along `RatFunc.C`, together with an `ℝ`-linear retraction
  `RatFunc ℝ →ₗ[ℝ] ℝ` sending `RatFunc.C r ↦ r` and preserving extended linear relations.
- `sympJ`, `sympOrth`, `IsLagrangian`, `elecPower`, and `IsPassive`: the symplectic Lagrangian
  reciprocity and passivity invariants on real electrical linear relations.
- `exists_real_lagrangian_passive_of_isResistorOnly`: every resistor-only circuit denotes the
  base extension of a real Lagrangian passive linear relation.
- `passive_thevenin` (**Lemma `thm:passive-thevenin`**): every one-port resistor-only circuit is
  semantically equivalent either to `EECirc.resistor R` for some `R : NNReal` or to
  `EECirc.openCircuit`.
- `zeroSources` and `eval_eq_bot_or_real_translate_zeroSources`: every circuit made of resistors
  and independent sources either denotes `⊥` or is a real affine translate of its zeroed-source
  resistor network.
- `thevenin_theorem` (**Theorem `thm:theveninFull`**): every one-port circuit made of resistors
  and independent sources is semantically equivalent to `.comp (.vsource V₀) (.resistor R)` for
  some `V₀ : ℝ` and `R : NNReal`, to `.csource I₀` for some `I₀ : ℝ`, or denotes `⊥`.
-/

namespace Papers.arxiv_2106_07763

public section

/-! ### Section 1: Base Extension of Real Linear Relations to `RatFunc ℝ` -/

section BaseExtension

/-- Embed a real pair `(a, b) : (Fin p → ℝ) × (Fin q → ℝ)` into
`(Fin p → RatFunc ℝ) × (Fin q → RatFunc ℝ)` via `RatFunc.C`. -/
noncomputable def embedRealPair {p q : ℕ} (r : (Fin p → ℝ) × (Fin q → ℝ)) :
    (Fin p → RatFunc ℝ) × (Fin q → RatFunc ℝ) :=
  (fun i ↦ RatFunc.C (r.1 i), fun j ↦ RatFunc.C (r.2 j))

/-- Base extension of a real linear relation `L : LinRel ℝ p q` to a linear relation over
`RatFunc ℝ`, defined as the `RatFunc ℝ`-linear span of `embedRealPair '' L`. -/
noncomputable def extendLinear {p q : ℕ} (L : LinRel ℝ p q) : LinRel (RatFunc ℝ) p q :=
  Submodule.span (RatFunc ℝ) (embedRealPair '' (L : Set ((Fin p → ℝ) × (Fin q → ℝ))))

private noncomputable abbrev ratFuncBasis :
    Module.Basis (Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ)) ℝ (RatFunc ℝ) :=
  Module.Basis.ofVectorSpace ℝ (RatFunc ℝ)

private theorem ratFunc_C_eq_smul_one (r : ℝ) :
    RatFunc.C r = r • (1 : RatFunc ℝ) := by
  rw [Algebra.smul_def, RatFunc.algebraMap_eq_C, mul_one]

private theorem ratFunc_repr_C (r : ℝ) (ι : Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ)) :
    ratFuncBasis.repr (RatFunc.C r) ι = r * ratFuncBasis.repr 1 ι := by
  rw [ratFunc_C_eq_smul_one, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Basis characterization of `extendLinear L`: a pair `(u, v)` belongs to `extendLinear L` if and
only if its coordinate pair along every `ℝ`-basis element of `RatFunc ℝ` lies in `L`. -/
private theorem mem_extendLinear_iff_basis {p q : ℕ} (L : LinRel ℝ p q)
    {u : Fin p → RatFunc ℝ} {v : Fin q → RatFunc ℝ} :
    (u, v) ∈ extendLinear L ↔
      ∀ ι, (fun i ↦ ratFuncBasis.repr (u i) ι, fun j ↦ ratFuncBasis.repr (v j) ι) ∈ L := by
  constructor
  · intro h
    let _ := Classical.decEq (Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ))
    let S : Submodule (RatFunc ℝ) ((Fin p → RatFunc ℝ) × (Fin q → RatFunc ℝ)) :=
      { carrier := {x | ∀ ι,
          (fun i ↦ ratFuncBasis.repr (x.1 i) ι, fun j ↦ ratFuncBasis.repr (x.2 j) ι) ∈ L}
        zero_mem' := fun ι ↦ by
          convert L.zero_mem using 1
          ext i <;> simp
        add_mem' := fun {x y} hx hy ι ↦ by
          convert L.add_mem (hx ι) (hy ι) using 1
          ext i <;> simp [map_add]
        smul_mem' := fun c x hx ι ↦ by
          let s : Finset (Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ)) :=
            (Finset.univ.biUnion fun i ↦ (ratFuncBasis.repr (x.1 i)).support) ∪
            (Finset.univ.biUnion fun j ↦ (ratFuncBasis.repr (x.2 j)).support)
          have hsum_mem :
              ∑ α ∈ s, (ratFuncBasis.repr (c * ratFuncBasis α) ι) •
                (fun i ↦ ratFuncBasis.repr (x.1 i) α, fun j ↦ ratFuncBasis.repr (x.2 j) α) ∈ L :=
            L.sum_mem fun α _ ↦ L.smul_mem _ (hx α)
          have hcoord : ∀ z : RatFunc ℝ, (ratFuncBasis.repr z).support ⊆ s →
              ratFuncBasis.repr (c * z) ι =
                ∑ α ∈ s, ratFuncBasis.repr (c * ratFuncBasis α) ι * ratFuncBasis.repr z α := by
            intro z hsub
            have hz : z = ∑ α ∈ s, ratFuncBasis.repr z α • ratFuncBasis α := by
              have hrep := (ratFuncBasis.linearCombination_repr z).symm
              rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
              conv_lhs => rw [hrep]
              exact Finset.sum_subset hsub fun α _ hα ↦ by
                rw [Finsupp.notMem_support_iff.mp hα, zero_smul]
            conv_lhs => rw [hz]
            rw [Finset.mul_sum, map_sum]
            change (Finsupp.lapply (R := ℝ) ι)
              (∑ α ∈ s, ratFuncBasis.repr (c * (ratFuncBasis.repr z α • ratFuncBasis α))) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp only [Finsupp.lapply_apply]
            rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
          have heq :
              (fun i ↦ ratFuncBasis.repr ((c • x).1 i) ι,
               fun j ↦ ratFuncBasis.repr ((c • x).2 j) ι) =
              ∑ α ∈ s, (ratFuncBasis.repr (c * ratFuncBasis α) ι) •
                (fun i ↦ ratFuncBasis.repr (x.1 i) α, fun j ↦ ratFuncBasis.repr (x.2 j) α) := by
            ext i
            · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_sum,
                Finset.sum_apply]
              exact hcoord (x.1 i)
                ((Finset.subset_biUnion_of_mem (fun k ↦ (ratFuncBasis.repr (x.1 k)).support)
                  (Finset.mem_univ i)).trans Finset.subset_union_left)
            · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_sum,
                Finset.sum_apply]
              exact hcoord (x.2 i)
                ((Finset.subset_biUnion_of_mem (fun k ↦ (ratFuncBasis.repr (x.2 k)).support)
                  (Finset.mem_univ i)).trans Finset.subset_union_right)
          rw [heq]
          exact hsum_mem }
    have hle : extendLinear L ≤ S := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩ ι
      have hsm : (ratFuncBasis.repr 1 ι) • (a, b) ∈ L := L.smul_mem _ hab
      convert hsm using 1
      ext i
      · simp [embedRealPair, ratFunc_repr_C, mul_comm]
      · simp [embedRealPair, ratFunc_repr_C, mul_comm]
    exact hle h
  · intro h
    let _ := Classical.decEq (Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ))
    let s : Finset (Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ)) :=
      (Finset.univ.biUnion fun i ↦ (ratFuncBasis.repr (u i)).support) ∪
      (Finset.univ.biUnion fun j ↦ (ratFuncBasis.repr (v j)).support)
    have hsum :
        ∑ α ∈ s, (ratFuncBasis α) •
          embedRealPair (fun i ↦ ratFuncBasis.repr (u i) α,
            fun j ↦ ratFuncBasis.repr (v j) α) ∈ extendLinear L :=
      Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h α, rfl⟩)
    have hcoord : ∀ z : RatFunc ℝ, (ratFuncBasis.repr z).support ⊆ s →
        z = ∑ α ∈ s, ratFuncBasis α * RatFunc.C (ratFuncBasis.repr z α) := by
      intro z hsub
      have hrep := (ratFuncBasis.linearCombination_repr z).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
      calc z = ∑ α ∈ (ratFuncBasis.repr z).support, ratFuncBasis.repr z α • ratFuncBasis α := hrep
        _ = ∑ α ∈ s, ratFuncBasis.repr z α • ratFuncBasis α :=
            Finset.sum_subset hsub fun α _ hα ↦ by
              rw [Finsupp.notMem_support_iff.mp hα, zero_smul]
        _ = ∑ α ∈ s, ratFuncBasis α * RatFunc.C (ratFuncBasis.repr z α) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Algebra.smul_def, RatFunc.algebraMap_eq_C, mul_comm]
    have heq : (u, v) =
        ∑ α ∈ s, (ratFuncBasis α) •
          embedRealPair (fun i ↦ ratFuncBasis.repr (u i) α,
            fun j ↦ ratFuncBasis.repr (v j) α) := by
      ext i
      · simp only [Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          embedRealPair]
        exact hcoord (u i)
          ((Finset.subset_biUnion_of_mem (fun k ↦ (ratFuncBasis.repr (u k)).support)
            (Finset.mem_univ i)).trans Finset.subset_union_left)
      · simp only [Prod.snd_sum, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          embedRealPair]
        exact hcoord (v i)
          ((Finset.subset_biUnion_of_mem (fun k ↦ (ratFuncBasis.repr (v k)).support)
            (Finset.mem_univ i)).trans Finset.subset_union_right)
    rw [heq]
    exact hsum

private theorem exists_basis_index_one_ne_zero :
    ∃ ι : Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ), ratFuncBasis.repr 1 ι ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : ratFuncBasis.repr (1 : RatFunc ℝ) = 0 := by ext ι; exact h ι
  exact one_ne_zero (ratFuncBasis.repr.injective (h0.trans (map_zero _).symm))

/-- An `ℝ`-linear retraction `RatFunc ℝ →ₗ[ℝ] ℝ` satisfying `ratFuncRetract (RatFunc.C r) = r`
and mapping every element of `extendLinear L` back into `L`. -/
noncomputable def ratFuncRetract : RatFunc ℝ →ₗ[ℝ] ℝ :=
  let ι₀ := exists_basis_index_one_ne_zero.choose
  (ratFuncBasis.repr 1 ι₀)⁻¹ • ((Finsupp.lapply ι₀).comp ratFuncBasis.repr.toLinearMap)

@[simp]
theorem ratFuncRetract_C (r : ℝ) : ratFuncRetract (RatFunc.C r) = r := by
  dsimp only [ratFuncRetract]
  have hne : ratFuncBasis.repr 1 exists_basis_index_one_ne_zero.choose ≠ 0 :=
    exists_basis_index_one_ne_zero.choose_spec
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
    smul_eq_mul, ratFunc_repr_C]
  field_simp [hne]

theorem mem_of_mem_extendLinear_retract {p q : ℕ} {L : LinRel ℝ p q}
    {u : Fin p → RatFunc ℝ} {v : Fin q → RatFunc ℝ} (h : (u, v) ∈ extendLinear L) :
    (fun i ↦ ratFuncRetract (u i), fun j ↦ ratFuncRetract (v j)) ∈ L := by
  have hι := (mem_extendLinear_iff_basis L).mp h exists_basis_index_one_ne_zero.choose
  have hsm := L.smul_mem (ratFuncBasis.repr 1 exists_basis_index_one_ne_zero.choose)⁻¹ hι
  exact hsm

theorem mem_extendLinear_C_iff {p q : ℕ} {L : LinRel ℝ p q}
    {a : Fin p → ℝ} {b : Fin q → ℝ} :
    ((fun i ↦ RatFunc.C (a i)), (fun j ↦ RatFunc.C (b j))) ∈ extendLinear L ↔ (a, b) ∈ L := by
  constructor
  · intro h
    have hr := mem_of_mem_extendLinear_retract h
    simpa [ratFuncRetract_C] using hr
  · intro h
    exact Submodule.subset_span ⟨(a, b), h, rfl⟩

theorem extendLinear_id (n : ℕ) :
    extendLinear (LinRel.id (k := ℝ) n) = LinRel.id n := by
  ext ⟨u, v⟩
  rw [mem_extendLinear_iff_basis, LinRel.mem_id_iff]
  simp only [LinRel.mem_id_iff]
  constructor
  · intro h
    ext i
    apply ratFuncBasis.repr.injective
    ext ι
    exact congrFun (h ι) i
  · rintro rfl ι
    rfl

theorem extendLinear_swap (m n : ℕ) :
    extendLinear (LinRel.swap (k := ℝ) m n) = LinRel.swap m n := by
  ext ⟨u, v⟩
  rw [mem_extendLinear_iff_basis, LinRel.mem_swap_iff]
  simp only [LinRel.mem_swap_iff]
  constructor
  · intro h
    constructor
    · ext i
      apply ratFuncBasis.repr.injective
      ext ι
      exact congrFun (h ι).1 i
    · ext j
      apply ratFuncBasis.repr.injective
      ext ι
      exact congrFun (h ι).2 j
  · rintro ⟨hL, hR⟩ ι
    exact ⟨by ext i; exact congrArg (fun x ↦ ratFuncBasis.repr x ι) (congrFun hL i),
      by ext j; exact congrArg (fun x ↦ ratFuncBasis.repr x ι) (congrFun hR j)⟩

theorem extendLinear_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : LinRel ℝ m₁ n₁) (L₂ : LinRel ℝ m₂ n₂) :
    extendLinear (L₁.tensor L₂) = (extendLinear L₁).tensor (extendLinear L₂) := by
  ext ⟨u, v⟩
  rw [mem_extendLinear_iff_basis, LinRel.mem_tensor_iff,
    mem_extendLinear_iff_basis, mem_extendLinear_iff_basis]
  simp only [LinRel.mem_tensor_iff]
  exact forall_and

theorem extendLinear_comp {m n p : ℕ} (L₁ : LinRel ℝ m n) (L₂ : LinRel ℝ n p) :
    extendLinear (L₁.comp L₂) = (extendLinear L₁).comp (extendLinear L₂) := by
  ext ⟨u, w⟩
  rw [mem_extendLinear_iff_basis, LinRel.mem_comp_iff]
  simp only [LinRel.mem_comp_iff]
  constructor
  · intro h
    let _ := Classical.decEq (Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ))
    let s : Finset (Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ)) :=
      (Finset.univ.biUnion fun i ↦ (ratFuncBasis.repr (u i)).support) ∪
      (Finset.univ.biUnion fun j ↦ (ratFuncBasis.repr (w j)).support)
    let mid : Module.Basis.ofVectorSpaceIndex ℝ (RatFunc ℝ) → Fin n → ℝ :=
      fun ι ↦ (h ι).choose
    have hmid : ∀ ι,
        ((fun i ↦ ratFuncBasis.repr (u i) ι, mid ι) ∈ L₁ ∧
         (mid ι, fun j ↦ ratFuncBasis.repr (w j) ι) ∈ L₂) :=
      fun ι ↦ (h ι).choose_spec
    let v : Fin n → RatFunc ℝ :=
      fun k ↦ ratFuncBasis.repr.symm (∑ α ∈ s, Finsupp.single α (mid α k))
    have hv_repr : ∀ k ι, ratFuncBasis.repr (v k) ι = if ι ∈ s then mid ι k else 0 := by
      intro k ι
      dsimp only [v]
      rw [LinearEquiv.apply_symm_apply]
      change (Finsupp.lapply (R := ℝ) ι) (∑ α ∈ s, Finsupp.single α (mid α k)) = _
      rw [map_sum]
      simp [Finsupp.lapply_apply, Finsupp.single_apply]
    refine ⟨v, (mem_extendLinear_iff_basis L₁).mpr fun ι ↦ ?_,
      (mem_extendLinear_iff_basis L₂).mpr fun ι ↦ ?_⟩
    · by_cases hι : ι ∈ s
      · convert (hmid ι).1 using 2
        ext k; simp [hv_repr k ι, hι]
      · have hu0 : (fun i ↦ ratFuncBasis.repr (u i) ι) = 0 := by
          ext i
          refine Finsupp.notMem_support_iff.mp fun hmem ↦ hι ?_
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem⟩)
        have hv0 : (fun k ↦ ratFuncBasis.repr (v k) ι) = 0 := by
          ext k; simp [hv_repr k ι, hι]
        rw [hu0, hv0]
        exact L₁.zero_mem
    · by_cases hι : ι ∈ s
      · convert (hmid ι).2 using 2
        ext k; simp [hv_repr k ι, hι]
      · have hv0 : (fun k ↦ ratFuncBasis.repr (v k) ι) = 0 := by
          ext k; simp [hv_repr k ι, hι]
        have hw0 : (fun j ↦ ratFuncBasis.repr (w j) ι) = 0 := by
          ext j
          refine Finsupp.notMem_support_iff.mp fun hmem ↦ hι ?_
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩)
        rw [hv0, hw0]
        exact L₂.zero_mem
  · rintro ⟨v, hv₁, hv₂⟩ ι
    exact ⟨fun k ↦ ratFuncBasis.repr (v k) ι,
      (mem_extendLinear_iff_basis L₁).mp hv₁ ι, (mem_extendLinear_iff_basis L₂).mp hv₂ ι⟩

/-- Cast a linear relation along equalities of domain/codomain dimensions. -/
def LinRel.cast {k : Type*} [Field k] {m₁ n₁ m₂ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (L : LinRel k m₁ n₁) : LinRel k m₂ n₂ :=
  hm ▸ hn ▸ L

theorem LinRel.mem_cast_iff {k : Type*} [Field k] {m₁ n₁ m₂ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (L : LinRel k m₁ n₁)
    {u : Fin m₂ → k} {v : Fin n₂ → k} :
    (u, v) ∈ L.cast hm hn ↔ (vecCast hm.symm u, vecCast hn.symm v) ∈ L := by
  subst hm; subst hn; rfl

theorem extendLinear_cast {m₁ n₁ m₂ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (L : LinRel ℝ m₁ n₁) :
    extendLinear (L.cast hm hn) = (extendLinear L).cast hm hn := by
  subst hm; subst hn; rfl

end BaseExtension

/-! ### Section 2: Symplectic Reciprocity and Passivity Invariants -/

section SymplecticPassivity

/-- Canonical symplectic swap `J` on an even-dimensional real electrical state space:
each `(φ, i)` pair is mapped to `(-i, φ)`. -/
def sympJ {p : ℕ} (hp : p % 2 = 0) (x : Fin p → ℝ) : Fin p → ℝ :=
  fun idx ↦ if h : idx.1 % 2 = 0 then -x ⟨idx.1 + 1, by omega⟩ else x ⟨idx.1 - 1, by omega⟩

theorem sympJ_sympJ {p : ℕ} (hp : p % 2 = 0) (x : Fin p → ℝ) :
    sympJ hp (sympJ hp x) = -x := by
  ext idx
  dsimp only [sympJ, Pi.neg_apply]
  have hlt := idx.2
  by_cases h : idx.1 % 2 = 0
  · have h1 : ¬ (idx.1 + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceDIte]
    have hidx : (⟨idx.1 + 1 - 1, by omega⟩ : Fin p) = idx := by ext; dsimp
    rw [hidx]
  · have h1 : (idx.1 - 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceDIte]
    have hidx : (⟨idx.1 - 1 + 1, by omega⟩ : Fin p) = idx := by ext; dsimp; omega
    rw [hidx]

theorem sympJ_zero {p : ℕ} (hp : p % 2 = 0) : sympJ hp 0 = 0 := by
  ext idx; dsimp only [sympJ]; split_ifs <;> simp

theorem sympJ_add {p : ℕ} (hp : p % 2 = 0) (x y : Fin p → ℝ) :
    sympJ hp (x + y) = sympJ hp x + sympJ hp y := by
  ext idx; dsimp only [sympJ, Pi.add_apply]; split_ifs <;> ring

theorem sympJ_smul {p : ℕ} (hp : p % 2 = 0) (c : ℝ) (x : Fin p → ℝ) :
    sympJ hp (c • x) = c • sympJ hp x := by
  ext idx; dsimp only [sympJ, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem sympJ_neg {p : ℕ} (hp : p % 2 = 0) (x : Fin p → ℝ) :
    sympJ hp (-x) = -sympJ hp x := by
  ext idx; dsimp only [sympJ, Pi.neg_apply]; split_ifs <;> ring

theorem vecLeft_sympJ {p₁ p₂ : ℕ} (hp₁ : p₁ % 2 = 0) (hp₂ : p₂ % 2 = 0)
    (x : Fin (p₁ + p₂) → ℝ) :
    vecLeft (sympJ (by omega : (p₁ + p₂) % 2 = 0) x) = sympJ hp₁ (vecLeft x) := by
  ext idx
  dsimp only [vecLeft_apply, sympJ]
  by_cases h : idx.1 % 2 = 0
  · simp only [Fin.val_castAdd, h, ↓reduceDIte]; congr 1
  · simp only [Fin.val_castAdd, h, ↓reduceDIte]; exact vec_congr x (by simp)

theorem vecRight_sympJ {p₁ p₂ : ℕ} (hp₁ : p₁ % 2 = 0) (hp₂ : p₂ % 2 = 0)
    (x : Fin (p₁ + p₂) → ℝ) :
    vecRight (sympJ (by omega : (p₁ + p₂) % 2 = 0) x) = sympJ hp₂ (vecRight x) := by
  ext idx
  dsimp only [vecRight_apply, sympJ, Fin.natAdd]
  by_cases h : idx.1 % 2 = 0
  · have h' : (p₁ + idx.1) % 2 = 0 := by omega
    simp only [h, h', ↓reduceDIte]
    congr 1
  · have h' : ¬ (p₁ + idx.1) % 2 = 0 := by omega
    simp only [h, h', ↓reduceDIte]
    exact vec_congr x (by simp; omega)

/-- Symplectic orthogonal complement of a real linear relation `L : LinRel ℝ p q` between
even-dimensional electrical state spaces, defined via `LinRel.transpose` and `sympJ`. -/
def sympOrth {p q : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0) (L : LinRel ℝ p q) : LinRel ℝ p q where
  carrier := {r | (sympJ hq r.2, sympJ hp r.1) ∈ L.transpose}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂
    change (sympJ hq (v₁ + v₂), sympJ hp (u₁ + u₂)) ∈ L.transpose
    rw [sympJ_add, sympJ_add]
    exact L.transpose.add_mem h₁ h₂
  zero_mem' := by
    change (sympJ hq 0, sympJ hp 0) ∈ L.transpose
    rw [sympJ_zero, sympJ_zero]
    exact L.transpose.zero_mem
  smul_mem' := by
    rintro c ⟨u, v⟩ h
    change (sympJ hq (c • v), sympJ hp (c • u)) ∈ L.transpose
    rw [sympJ_smul, sympJ_smul]
    exact L.transpose.smul_mem c h

private theorem mem_sympOrth_transpose_iff {p q : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0)
    (L : LinRel ℝ p q) {u' : Fin p → ℝ} {v' : Fin q → ℝ} :
    (u', v') ∈ sympOrth hp hq L ↔ (sympJ hq v', sympJ hp u') ∈ L.transpose :=
  Iff.rfl

theorem mem_sympOrth_iff {p q : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0) (L : LinRel ℝ p q)
    {u' : Fin p → ℝ} {v' : Fin q → ℝ} :
    (u', v') ∈ sympOrth hp hq L ↔
      ∀ u v, (u, v) ∈ L → vecDot (sympJ hp u') u = vecDot (sympJ hq v') v :=
  (mem_sympOrth_transpose_iff hp hq L).trans LinRel.mem_transpose_iff

/-- A real electrical linear relation is Lagrangian (reciprocal / self-orthogonal) if it equals
its symplectic orthogonal complement. -/
def IsLagrangian {p q : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0) (L : LinRel ℝ p q) : Prop :=
  sympOrth hp hq L = L

theorem sympOrth_id {p : ℕ} (hp : p % 2 = 0) :
    sympOrth hp hp (LinRel.id (k := ℝ) p) = LinRel.id p := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_transpose_iff, LinRel.transpose_id, LinRel.mem_id_iff, LinRel.mem_id_iff]
  constructor
  · intro h
    have h2 := congrArg (sympJ hp) h
    rw [sympJ_sympJ, sympJ_sympJ, neg_inj] at h2
    exact h2.symm
  · rintro rfl; rfl

theorem sympOrth_swap {p q : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0) :
    sympOrth (by omega : (p + q) % 2 = 0) (by omega : (q + p) % 2 = 0)
      (LinRel.swap (k := ℝ) p q) = LinRel.swap p q := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_transpose_iff, LinRel.transpose_swap, LinRel.mem_swap_iff, LinRel.mem_swap_iff,
    vecLeft_sympJ hq hp, vecRight_sympJ hq hp, vecLeft_sympJ hp hq, vecRight_sympJ hp hq]
  have hinj : ∀ {n} (hn : n % 2 = 0) (a b : Fin n → ℝ), sympJ hn a = sympJ hn b ↔ a = b := by
    intro n hn a b
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have h2 := congrArg (sympJ hn) h
    rw [sympJ_sympJ, sympJ_sympJ, neg_inj] at h2
    exact h2
  rw [hinj hq, hinj hp, and_comm, eq_comm (a := vecLeft u'), eq_comm (a := vecRight u')]

theorem sympOrth_comp {p q r : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0) (hr : r % 2 = 0)
    (L₁ : LinRel ℝ p q) (L₂ : LinRel ℝ q r) :
    sympOrth hp hr (L₁.comp L₂) = (sympOrth hp hq L₁).comp (sympOrth hq hr L₂) := by
  ext ⟨u', w'⟩
  rw [mem_sympOrth_transpose_iff, LinRel.transpose_comp, LinRel.mem_comp_iff, LinRel.mem_comp_iff]
  constructor
  · rintro ⟨y, h₂, h₁⟩
    refine ⟨-sympJ hq y, ?_, ?_⟩
    · rw [mem_sympOrth_transpose_iff, sympJ_neg, sympJ_sympJ, neg_neg]
      exact h₁
    · rw [mem_sympOrth_transpose_iff, sympJ_neg, sympJ_sympJ, neg_neg]
      exact h₂
  · rintro ⟨v', h₁, h₂⟩
    exact ⟨sympJ hq v', (mem_sympOrth_transpose_iff _ _ _).mp h₂,
      (mem_sympOrth_transpose_iff _ _ _).mp h₁⟩

theorem sympOrth_tensor {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : p₁ % 2 = 0) (hq₁ : q₁ % 2 = 0) (hp₂ : p₂ % 2 = 0) (hq₂ : q₂ % 2 = 0)
    (L₁ : LinRel ℝ p₁ q₁) (L₂ : LinRel ℝ p₂ q₂) :
    sympOrth (by omega : (p₁ + p₂) % 2 = 0) (by omega : (q₁ + q₂) % 2 = 0) (L₁.tensor L₂) =
      (sympOrth hp₁ hq₁ L₁).tensor (sympOrth hp₂ hq₂ L₂) := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_transpose_iff, LinRel.transpose_tensor, LinRel.mem_tensor_iff,
    LinRel.mem_tensor_iff, vecLeft_sympJ hq₁ hq₂, vecRight_sympJ hq₁ hq₂,
    vecLeft_sympJ hp₁ hp₂, vecRight_sympJ hp₁ hp₂,
    mem_sympOrth_transpose_iff, mem_sympOrth_transpose_iff]

theorem sympOrth_cast {p₁ q₁ p₂ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hp₁ : p₁ % 2 = 0) (hq₁ : q₁ % 2 = 0)
    (L : LinRel ℝ p₁ q₁) :
    sympOrth (hp ▸ hp₁) (hq ▸ hq₁) (L.cast hp hq) = (sympOrth hp₁ hq₁ L).cast hp hq := by
  subst hp; subst hq; rfl

/-- Total electrical power `∑_s φ_s · i_s` on an electrical boundary state `x : Fin p → ℝ`. -/
def elecPower {p : ℕ} (x : Fin p → ℝ) : ℝ :=
  ∑ idx : Fin p, if h : idx.1 % 2 = 0 ∧ idx.1 + 1 < p then x idx * x ⟨idx.1 + 1, h.2⟩ else 0

theorem elecPower_zero_dim (x : Fin 0 → ℝ) : elecPower x = 0 := by
  simp [elecPower]

theorem elecPower_two (x : Fin 2 → ℝ) : elecPower x = x 0 * x 1 := by
  simp [elecPower, Fin.sum_univ_two]

theorem elecPower_four (x : Fin 4 → ℝ) : elecPower x = x 0 * x 1 + x 2 * x 3 := by
  simp [elecPower, Fin.sum_univ_four]

theorem elecPower_vecCast {p q : ℕ} (h : p = q) (x : Fin p → ℝ) :
    elecPower (vecCast h x) = elecPower x := by
  subst h; rfl

theorem elecPower_split {p₁ p₂ : ℕ} (hp₁ : p₁ % 2 = 0) (x : Fin (p₁ + p₂) → ℝ) :
    elecPower x = elecPower (vecLeft x) + elecPower (vecRight x) := by
  unfold elecPower
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 % 2 = 0
    · have h1 : i.1 + 1 < p₁ := by omega
      have h2 : i.1 + 1 < p₁ + p₂ := by omega
      simp only [Fin.val_castAdd, hi, h1, h2, and_self, ↓reduceDIte]
      rfl
    · simp only [Fin.val_castAdd, hi, false_and, ↓reduceDIte]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 % 2 = 0 ∧ j.1 + 1 < p₂
    · have hj' : (p₁ + j.1) % 2 = 0 ∧ p₁ + j.1 + 1 < p₁ + p₂ := ⟨by omega, by omega⟩
      simp only [Fin.val_natAdd, hj, hj', and_self, ↓reduceDIte]
      dsimp only [vecRight_apply]
      congr 1
    · have hj' : ¬ ((p₁ + j.1) % 2 = 0 ∧ p₁ + j.1 + 1 < p₁ + p₂) := by omega
      simp only [Fin.val_natAdd, hj, hj', ↓reduceDIte]

/-- Passivity of a real electrical linear relation: output power is at least input power
(`elecPower u ≤ elecPower v`, matching `v 0 - u 0 = R * u 1` for a resistor `R ≥ 0`). -/
def IsPassive {p q : ℕ} (L : LinRel ℝ p q) : Prop :=
  ∀ u v, (u, v) ∈ L → elecPower u ≤ elecPower v

theorem isPassive_id (p : ℕ) : IsPassive (LinRel.id (k := ℝ) p) := by
  rintro u v huv
  rw [LinRel.mem_id_iff] at huv
  rw [huv]

theorem isPassive_swap {p q : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0) :
    IsPassive (LinRel.swap (k := ℝ) p q) := by
  intro u v huv
  rcases LinRel.mem_swap_iff.mp huv with ⟨hL, hR⟩
  rw [elecPower_split hp u, elecPower_split hq v, hL, hR, add_comm]

theorem isPassive_comp {p q r : ℕ} {L₁ : LinRel ℝ p q} {L₂ : LinRel ℝ q r}
    (h₁ : IsPassive L₁) (h₂ : IsPassive L₂) : IsPassive (L₁.comp L₂) := by
  intro u w huw
  rcases LinRel.mem_comp_iff.mp huw with ⟨v, hv₁, hv₂⟩
  exact (h₁ u v hv₁).trans (h₂ v w hv₂)

theorem isPassive_tensor {p₁ q₁ p₂ q₂ : ℕ} (hp₁ : p₁ % 2 = 0) (hq₁ : q₁ % 2 = 0)
    {L₁ : LinRel ℝ p₁ q₁} {L₂ : LinRel ℝ p₂ q₂}
    (h₁ : IsPassive L₁) (h₂ : IsPassive L₂) : IsPassive (L₁.tensor L₂) := by
  intro u v huv
  rcases LinRel.mem_tensor_iff.mp huv with ⟨hL, hR⟩
  rw [elecPower_split hp₁ u, elecPower_split hq₁ v]
  exact add_le_add (h₁ _ _ hL) (h₂ _ _ hR)

theorem isPassive_cast {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {L : LinRel ℝ p₁ q₁} (hL : IsPassive L) : IsPassive (L.cast hp hq) := by
  subst hp; subst hq; exact hL

end SymplecticPassivity

/-! ### Section 3: Real Resistor-Only Generators and Passive Thévenin (`thm:passive-thevenin`) -/

section PassiveThevenin

theorem semObj_mod_two_of_all_elec {u : List WireType}
    (hu : ∀ w ∈ u, w = .elec) : semObj u % 2 = 0 := by
  induction u with
  | nil => simp
  | cons a ws ih =>
    have ha : a = .elec := hu a (by simp)
    subst ha
    have hws : semObj ws % 2 = 0 := ih fun w hw ↦ hu w (by simp [hw])
    change (2 + semObj ws) % 2 = 0
    omega

theorem all_elec_of_isResistorOnly {u v : List WireType} {C : EECirc u v}
    (hC : C.IsResistorOnly) : (∀ w ∈ u, w = .elec) ∧ (∀ w ∈ v, w = .elec) := by
  induction hC with
  | id _ hu => exact ⟨hu, hu⟩
  | comp _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | tensor _ _ ih₁ ih₂ =>
    exact ⟨fun w hw ↦ (List.mem_append.mp hw).elim (ih₁.1 w) (ih₂.1 w),
      fun w hw ↦ (List.mem_append.mp hw).elim (ih₁.2 w) (ih₂.2 w)⟩
  | swap _ _ hu hv =>
    exact ⟨fun w hw ↦ (List.mem_append.mp hw).elim (hu w) (hv w),
      fun w hw ↦ (List.mem_append.mp hw).elim (hv w) (hu w)⟩
  | resistor _ => simp
  | junction => simp
  | cojunction => simp
  | circcounit => simp
  | circunit => simp

/-- Real linear relation of a resistor `R : NNReal`. -/
def realResistorRel (R : NNReal) : LinRel ℝ 2 2 where
  carrier := {q | q.1 1 = q.2 1 ∧ q.2 0 - q.1 0 = (R : ℝ) * q.1 1}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    dsimp only at h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · change u₁ 1 + u₂ 1 = v₁ 1 + v₂ 1; linarith
    · change (v₁ 0 + v₂ 0) - (u₁ 0 + u₂ 0) = (R : ℝ) * (u₁ 1 + u₂ 1); linarith
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    refine ⟨?_, ?_⟩
    · change c * u 1 = c * v 1; rw [h1]
    · change c * v 0 - c * u 0 = (R : ℝ) * (c * u 1); linear_combination c * h2

/-- Real linear relation of an electrical junction `1 → 2`. -/
def realJunctionRel : LinRel ℝ 2 4 where
  carrier := {q | q.2 0 = q.1 0 ∧ q.2 2 = q.1 0 ∧ q.1 1 = q.2 1 + q.2 3}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_⟩
    · change v₁ 0 + v₂ 0 = u₁ 0 + u₂ 0; linarith
    · change v₁ 2 + v₂ 2 = u₁ 0 + u₂ 0; linarith
    · change u₁ 1 + u₂ 1 = (v₁ 1 + v₂ 1) + (v₁ 3 + v₂ 3); linarith
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · change c * v 0 = c * u 0; rw [h1]
    · change c * v 2 = c * u 0; rw [h2]
    · change c * u 1 = c * v 1 + c * v 3; linear_combination c * h3

/-- Real linear relation of an electrical cojunction `2 → 1`. -/
def realCojunctionRel : LinRel ℝ 4 2 where
  carrier := {q | q.1 0 = q.2 0 ∧ q.1 2 = q.2 0 ∧ q.2 1 = q.1 1 + q.1 3}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_⟩
    · change u₁ 0 + u₂ 0 = v₁ 0 + v₂ 0; linarith
    · change u₁ 2 + u₂ 2 = v₁ 0 + v₂ 0; linarith
    · change v₁ 1 + v₂ 1 = (u₁ 1 + u₂ 1) + (u₁ 3 + u₂ 3); linarith
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · change c * u 0 = c * v 0; rw [h1]
    · change c * u 2 = c * v 0; rw [h2]
    · change c * v 1 = c * u 1 + c * u 3; linear_combination c * h3

/-- Real linear relation of `circcounit : 1 → 0`. -/
def realCirccounitRel : LinRel ℝ 2 0 where
  carrier := {q | q.1 1 = 0}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h1 h2
    change u₁ 1 = 0 at h1; change u₂ 1 = 0 at h2
    change u₁ 1 + u₂ 1 = 0; simp [h1, h2]
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ h
    change u 1 = 0 at h
    change c * u 1 = 0; simp [h]

/-- Real linear relation of `circunit : 0 → 1`. -/
def realCircunitRel : LinRel ℝ 0 2 where
  carrier := {q | q.2 1 = 0}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h1 h2
    change v₁ 1 = 0 at h1; change v₂ 1 = 0 at h2
    change v₁ 1 + v₂ 1 = 0; simp [h1, h2]
  zero_mem' := by simp
  smul_mem' := by
    rintro c ⟨u, v⟩ h
    change v 1 = 0 at h
    change c * v 1 = 0; simp [h]

private theorem vecDot_sympJ_two (a b : Fin 2 → ℝ) :
    vecDot (sympJ (by decide : 2 % 2 = 0) a) b = a 0 * b 1 - a 1 * b 0 := by
  simp [vecDot_eq_sum, sympJ, Fin.sum_univ_two]; ring

private theorem vecDot_sympJ_four (a b : Fin 4 → ℝ) :
    vecDot (sympJ (by decide : 4 % 2 = 0) a) b =
      a 0 * b 1 - a 1 * b 0 + a 2 * b 3 - a 3 * b 2 := by
  simp [vecDot_eq_sum, sympJ, Fin.sum_univ_four]; ring

private theorem vecDot_sympJ_zero (a b : Fin 0 → ℝ) :
    vecDot (sympJ (by decide : 0 % 2 = 0) a) b = 0 := by
  simp [vecDot_eq_sum]

private theorem isLagrangian_realResistorRel (R : NNReal) :
    IsLagrangian (by decide : 2 % 2 = 0) (by decide : 2 % 2 = 0) (realResistorRel R) := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_iff]
  change (∀ u v, (u, v) ∈ realResistorRel R → _) ↔
    u' 1 = v' 1 ∧ v' 0 - u' 0 = (R : ℝ) * u' 1
  constructor
  · intro h
    have h1 := h ![1, 0] ![1, 0] ⟨rfl, by simp⟩
    have h2 := h ![0, 1] ![(R : ℝ), 1] ⟨rfl, by simp⟩
    rw [vecDot_sympJ_two, vecDot_sympJ_two] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hi : u' 1 = v' 1 := by linarith
    exact ⟨hi, by linear_combination -h2 - (R : ℝ) * hi⟩
  · rintro ⟨hi, hv⟩ u v ⟨hui, huv⟩
    dsimp only at hui huv
    rw [vecDot_sympJ_two, vecDot_sympJ_two]
    linear_combination v' 0 * hui - (u 0 + (R : ℝ) * u 1) * hi - u 1 * hv + v' 1 * huv

private theorem isPassive_realResistorRel (R : NNReal) : IsPassive (realResistorRel R) := by
  rintro u v ⟨hi, hv⟩
  dsimp only at hi hv
  rw [elecPower_two, elecPower_two]
  have hsq : 0 ≤ (R : ℝ) * (u 1) ^ 2 := mul_nonneg R.coe_nonneg (sq_nonneg _)
  have hdiff : v 0 * v 1 - u 0 * u 1 = (R : ℝ) * (u 1) ^ 2 := by
    rw [← hi]; linear_combination u 1 * hv
  linarith

private theorem extendLinear_realResistorRel (R : NNReal) :
    (extendLinear (realResistorRel R)).toAffRel = (EECirc.resistor R).eval := by
  ext ⟨u, v⟩
  rw [LinRel.mem_toAffRel_iff, mem_extendLinear_iff_basis, mem_eval_resistor]
  constructor
  · intro h
    constructor
    · apply ratFuncBasis.repr.injective
      ext ι; exact (h ι).1
    · apply ratFuncBasis.repr.injective
      ext ι
      have hι := (h ι).2
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, ← RatFunc.algebraMap_eq_C, ← Algebra.smul_def,
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact hι
  · rintro ⟨hi, hv⟩ ι
    refine ⟨congrArg (fun x ↦ ratFuncBasis.repr x ι) hi, ?_⟩
    have h1 := congrArg (fun x ↦ ratFuncBasis.repr x ι) hv
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, ← RatFunc.algebraMap_eq_C, ← Algebra.smul_def,
      map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact h1

private theorem isLagrangian_realJunctionRel :
    IsLagrangian (by decide : 2 % 2 = 0) (by decide : 4 % 2 = 0) realJunctionRel := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_iff]
  change (∀ u v, (u, v) ∈ realJunctionRel → _) ↔
    v' 0 = u' 0 ∧ v' 2 = u' 0 ∧ u' 1 = v' 1 + v' 3
  constructor
  · intro h
    have h1 := h ![1, 0] ![1, 0, 1, 0] ⟨rfl, rfl, by norm_num⟩
    have h2 := h ![0, 1] ![0, 1, 0, 0] ⟨rfl, rfl, by norm_num⟩
    have h3 := h ![0, 1] ![0, 0, 0, 1] ⟨rfl, rfl, by norm_num⟩
    rw [vecDot_sympJ_four, vecDot_sympJ_two] at h1 h2 h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h2, hi⟩ u v ⟨hv0, hv2, hvi⟩
    dsimp only at hv0 hv2 hvi
    rw [vecDot_sympJ_four, vecDot_sympJ_two]
    linear_combination -v 1 * h0 - v 3 * h2 - u 0 * hi + v' 1 * hv0 + v' 3 * hv2 + u' 0 * hvi

private theorem isPassive_realJunctionRel : IsPassive realJunctionRel := by
  rintro u v ⟨h0, h2, hi⟩
  dsimp only at h0 h2 hi
  rw [elecPower_two, elecPower_four, h0, h2, hi]
  linarith

private theorem extendLinear_realJunctionRel :
    (extendLinear realJunctionRel).toAffRel = EECirc.junction.eval := by
  ext ⟨u, v⟩
  rw [LinRel.mem_toAffRel_iff, mem_extendLinear_iff_basis, mem_eval_junction]
  constructor
  · intro h
    refine ⟨ratFuncBasis.repr.injective (by ext ι; exact (h ι).1),
      ratFuncBasis.repr.injective (by ext ι; exact (h ι).2.1),
      ratFuncBasis.repr.injective (by ext ι; simpa [map_add] using (h ι).2.2)⟩
  · rintro ⟨h0, h2, hi⟩ ι
    exact ⟨congrArg (fun x ↦ ratFuncBasis.repr x ι) h0,
      congrArg (fun x ↦ ratFuncBasis.repr x ι) h2,
      by simpa [map_add] using congrArg (fun x ↦ ratFuncBasis.repr x ι) hi⟩

private theorem isLagrangian_realCojunctionRel :
    IsLagrangian (by decide : 4 % 2 = 0) (by decide : 2 % 2 = 0) realCojunctionRel := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_iff]
  change (∀ u v, (u, v) ∈ realCojunctionRel → _) ↔
    u' 0 = v' 0 ∧ u' 2 = v' 0 ∧ v' 1 = u' 1 + u' 3
  constructor
  · intro h
    have h1 := h ![1, 0, 1, 0] ![1, 0] ⟨rfl, rfl, by norm_num⟩
    have h2 := h ![0, 1, 0, 0] ![0, 1] ⟨rfl, rfl, by norm_num⟩
    have h3 := h ![0, 0, 0, 1] ![0, 1] ⟨rfl, rfl, by norm_num⟩
    rw [vecDot_sympJ_two, vecDot_sympJ_four] at h1 h2 h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h2, hi⟩ u v ⟨hu0, hu2, hui⟩
    dsimp only at hu0 hu2 hui
    rw [vecDot_sympJ_two, vecDot_sympJ_four]
    linear_combination u 1 * h0 + u 3 * h2 + v 0 * hi - u' 1 * hu0 - u' 3 * hu2 - v' 0 * hui

private theorem isPassive_realCojunctionRel : IsPassive realCojunctionRel := by
  rintro u v ⟨h0, h2, hi⟩
  dsimp only at h0 h2 hi
  rw [elecPower_four, elecPower_two, h0, h2, hi]
  linarith

private theorem extendLinear_realCojunctionRel :
    (extendLinear realCojunctionRel).toAffRel = EECirc.cojunction.eval := by
  ext ⟨u, v⟩
  rw [LinRel.mem_toAffRel_iff, mem_extendLinear_iff_basis, mem_eval_cojunction]
  constructor
  · intro h
    refine ⟨ratFuncBasis.repr.injective (by ext ι; exact (h ι).1),
      ratFuncBasis.repr.injective (by ext ι; exact (h ι).2.1),
      ratFuncBasis.repr.injective (by ext ι; simpa [map_add] using (h ι).2.2)⟩
  · rintro ⟨h0, h2, hi⟩ ι
    exact ⟨congrArg (fun x ↦ ratFuncBasis.repr x ι) h0,
      congrArg (fun x ↦ ratFuncBasis.repr x ι) h2,
      by simpa [map_add] using congrArg (fun x ↦ ratFuncBasis.repr x ι) hi⟩

private theorem isLagrangian_realCirccounitRel :
    IsLagrangian (by decide : 2 % 2 = 0) (by decide : 0 % 2 = 0) realCirccounitRel := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_iff]
  change (∀ u v, (u, v) ∈ realCirccounitRel → _) ↔ u' 1 = 0
  constructor
  · intro h
    have h1 := h ![1, 0] Fin.elim0 rfl
    rw [vecDot_sympJ_zero, vecDot_sympJ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  · intro h u v hu
    change u 1 = 0 at hu
    rw [vecDot_sympJ_zero, vecDot_sympJ_two, h, hu]
    ring

private theorem isPassive_realCirccounitRel : IsPassive realCirccounitRel := by
  rintro u v hu
  change u 1 = 0 at hu
  rw [elecPower_two, elecPower_zero_dim, hu]
  simp

private theorem extendLinear_realCirccounitRel :
    (extendLinear realCirccounitRel).toAffRel = EECirc.circcounit.eval := by
  ext ⟨u, v⟩
  rw [LinRel.mem_toAffRel_iff, mem_extendLinear_iff_basis, mem_eval_circcounit]
  constructor
  · intro h
    apply ratFuncBasis.repr.injective
    ext ι
    simpa [map_zero] using (show ratFuncBasis.repr (u 1) ι = 0 from h ι)
  · intro h ι
    change ratFuncBasis.repr (u 1) ι = 0
    simp [h]

private theorem isLagrangian_realCircunitRel :
    IsLagrangian (by decide : 0 % 2 = 0) (by decide : 2 % 2 = 0) realCircunitRel := by
  ext ⟨u', v'⟩
  rw [mem_sympOrth_iff]
  change (∀ u v, (u, v) ∈ realCircunitRel → _) ↔ v' 1 = 0
  constructor
  · intro h
    have h1 := h Fin.elim0 ![1, 0] rfl
    rw [vecDot_sympJ_zero, vecDot_sympJ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  · intro h u v hv
    change v 1 = 0 at hv
    rw [vecDot_sympJ_zero, vecDot_sympJ_two, h, hv]
    ring

private theorem isPassive_realCircunitRel : IsPassive realCircunitRel := by
  rintro u v hv
  change v 1 = 0 at hv
  rw [elecPower_zero_dim, elecPower_two, hv]
  simp

private theorem extendLinear_realCircunitRel :
    (extendLinear realCircunitRel).toAffRel = EECirc.circunit.eval := by
  ext ⟨u, v⟩
  rw [LinRel.mem_toAffRel_iff, mem_extendLinear_iff_basis, mem_eval_circunit]
  constructor
  · intro h
    apply ratFuncBasis.repr.injective
    ext ι
    simpa [map_zero] using (show ratFuncBasis.repr (v 1) ι = 0 from h ι)
  · intro h ι
    change ratFuncBasis.repr (v 1) ι = 0
    simp [h]

/-- Inductive invariant for resistor-only circuits (Appendix A.5, `main.tex:1236-1243`):
every resistor-only circuit `C : EECirc u v` denotes the base extension of a real linear relation
`L : LinRel ℝ (semObj u) (semObj v)` that is both symplectic Lagrangian and passive. -/
theorem exists_real_lagrangian_passive_of_isResistorOnly {u v : List WireType}
    {C : EECirc u v} (hC : C.IsResistorOnly) :
    ∃ (L : LinRel ℝ (semObj u) (semObj v)),
      C.eval = (extendLinear L).toAffRel ∧
      IsLagrangian (semObj_mod_two_of_all_elec (all_elec_of_isResistorOnly hC).1)
        (semObj_mod_two_of_all_elec (all_elec_of_isResistorOnly hC).2) L ∧
      IsPassive L := by
  induction hC with
  | id u hu =>
    refine ⟨LinRel.id (semObj u), ?_, sympOrth_id _, isPassive_id _⟩
    rw [EECirc.eval_id, extendLinear_id, AffRel.id_eq_toAffRel]
  | comp h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hE₁, hLag₁, hPass₁⟩
    rcases ih₂ with ⟨L₂, hE₂, hLag₂, hPass₂⟩
    refine ⟨L₁.comp L₂, ?_, ?_, isPassive_comp hPass₁ hPass₂⟩
    · rw [EECirc.eval_comp, hE₁, hE₂, extendLinear_comp, AffRel.toAffRel_comp]
    · unfold IsLagrangian at hLag₁ hLag₂ ⊢
      rw [sympOrth_comp _ (semObj_mod_two_of_all_elec (all_elec_of_isResistorOnly h₁).2),
        hLag₁, hLag₂]
  | tensor h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hE₁, hLag₁, hPass₁⟩
    rcases ih₂ with ⟨L₂, hE₂, hLag₂, hPass₂⟩
    have hu₁ := semObj_mod_two_of_all_elec (all_elec_of_isResistorOnly h₁).1
    have hv₁ := semObj_mod_two_of_all_elec (all_elec_of_isResistorOnly h₁).2
    have hu₂ := semObj_mod_two_of_all_elec (all_elec_of_isResistorOnly h₂).1
    have hv₂ := semObj_mod_two_of_all_elec (all_elec_of_isResistorOnly h₂).2
    refine ⟨(L₁.tensor L₂).cast (semObj_append _ _).symm (semObj_append _ _).symm, ?_, ?_,
      isPassive_cast _ _ (isPassive_tensor hu₁ hv₁ hPass₁ hPass₂)⟩
    · ext ⟨x, y⟩
      simp only [mem_eval_circ_tensor, hE₁, hE₂, extendLinear_cast, LinRel.mem_toAffRel_iff,
        LinRel.mem_cast_iff, extendLinear_tensor, LinRel.mem_tensor_iff]
    · unfold IsLagrangian at hLag₁ hLag₂ ⊢
      have hcast := sympOrth_cast (semObj_append _ _).symm (semObj_append _ _).symm
        (by omega : (semObj _ + semObj _) % 2 = 0) (by omega : (semObj _ + semObj _) % 2 = 0)
        (L₁.tensor L₂)
      rw [sympOrth_tensor hu₁ hv₁ hu₂ hv₂, hLag₁, hLag₂] at hcast
      exact hcast
  | swap u v hu hv =>
    have hu' := semObj_mod_two_of_all_elec hu
    have hv' := semObj_mod_two_of_all_elec hv
    refine ⟨(LinRel.swap (semObj u) (semObj v)).cast (semObj_append u v).symm
      (semObj_append v u).symm, ?_, ?_, isPassive_cast _ _ (isPassive_swap hu' hv')⟩
    · ext ⟨x, y⟩
      rw [mem_eval_circ_swap, extendLinear_cast, LinRel.mem_toAffRel_iff, LinRel.mem_cast_iff,
        extendLinear_swap, LinRel.mem_swap_iff]
    · unfold IsLagrangian
      have hcast := sympOrth_cast (semObj_append u v).symm (semObj_append v u).symm
        (by omega : (semObj u + semObj v) % 2 = 0) (by omega : (semObj v + semObj u) % 2 = 0)
        (LinRel.swap (semObj u) (semObj v))
      rw [sympOrth_swap hu' hv'] at hcast
      exact hcast
  | resistor R =>
    exact ⟨realResistorRel R, (extendLinear_realResistorRel R).symm,
      isLagrangian_realResistorRel R, isPassive_realResistorRel R⟩
  | junction =>
    exact ⟨realJunctionRel, extendLinear_realJunctionRel.symm,
      isLagrangian_realJunctionRel, isPassive_realJunctionRel⟩
  | cojunction =>
    exact ⟨realCojunctionRel, extendLinear_realCojunctionRel.symm,
      isLagrangian_realCojunctionRel, isPassive_realCojunctionRel⟩
  | circcounit =>
    exact ⟨realCirccounitRel, extendLinear_realCirccounitRel.symm,
      isLagrangian_realCirccounitRel, isPassive_realCirccounitRel⟩
  | circunit =>
    exact ⟨realCircunitRel, extendLinear_realCircunitRel.symm,
      isLagrangian_realCircunitRel, isPassive_realCircunitRel⟩

/-- **Lemma `thm:passive-thevenin` (Passive Thévenin Theorem; `main.tex:1227-1250`)**:
every one-port circuit made only of resistors is semantically equivalent either to a single
resistor `EECirc.resistor R` for some `R : NNReal`, or to the open circuit `EECirc.openCircuit`. -/
theorem passive_thevenin {C : EECirc [.elec] [.elec]} (hC : C.IsResistorOnly) :
    (∃ R : NNReal, SemEq C (.resistor R)) ∨ SemEq C .openCircuit := by
  obtain ⟨L, hE, hLag, hPass⟩ := exists_real_lagrangian_passive_of_isResistorOnly hC
  have hcons : ∀ u v : Fin 2 → ℝ, (u, v) ∈ L → u 1 = v 1 := by
    intro u v huv
    have hmem : ((fun i ↦ RatFunc.C (u i)), (fun j ↦ RatFunc.C (v j))) ∈ C.eval := by
      rw [hE, LinRel.mem_toAffRel_iff]
      exact mem_extendLinear_C_iff.mpr huv
    have hc := conservation_of_currents C _ _ hmem
    rw [sumCurrents_elec, sumCurrents_elec] at hc
    exact RatFunc.C_injective hc
  have hrel : ∀ (δ : ℝ) (u v : Fin 2 → ℝ), (u, v) ∈ L →
      (vec2 (u 0 + δ) (u 1), vec2 (v 0 + δ) (v 1)) ∈ L := by
    intro δ u v huv
    have hmem : ((fun i ↦ RatFunc.C (u i)), (fun j ↦ RatFunc.C (v j))) ∈ C.eval := by
      rw [hE, LinRel.mem_toAffRel_iff]
      exact mem_extendLinear_C_iff.mpr huv
    have hs := relativity_of_potentials C (RatFunc.C δ) _ _ hmem
    rw [shiftVolt_elec, shiftVolt_elec] at hs
    have hcast :
        (vec2 (RatFunc.C (u 0) + RatFunc.C δ) (RatFunc.C (u 1)),
         vec2 (RatFunc.C (v 0) + RatFunc.C δ) (RatFunc.C (v 1))) =
        ((fun i ↦ RatFunc.C (vec2 (u 0 + δ) (u 1) i)),
         (fun j ↦ RatFunc.C (vec2 (v 0 + δ) (v 1) j))) := by
      ext i <;> (fin_cases i <;> simp [map_add])
    rw [hcast, hE, LinRel.mem_toAffRel_iff] at hs
    exact mem_extendLinear_C_iff.mp hs
  by_cases hcur : ∃ (u v : Fin 2 → ℝ), (u, v) ∈ L ∧ u 1 ≠ 0
  · left
    rcases hcur with ⟨u₀, v₀, huv₀, hi₀⟩
    have h1 : (vec2 0 (u₀ 1), vec2 (v₀ 0 - u₀ 0) (u₀ 1)) ∈ L := by
      have hs := hrel (-u₀ 0) u₀ v₀ huv₀
      have heq : (vec2 (u₀ 0 + -u₀ 0) (u₀ 1), vec2 (v₀ 0 + -u₀ 0) (v₀ 1)) =
          (vec2 0 (u₀ 1), vec2 (v₀ 0 - u₀ 0) (u₀ 1)) := by
        ext i <;> fin_cases i
        · simp
        · rfl
        · simp [sub_eq_add_neg]
        · exact (hcons u₀ v₀ huv₀).symm
      rwa [heq] at hs
    let Rval : ℝ := (v₀ 0 - u₀ 0) / u₀ 1
    have hunit : (vec2 0 1, vec2 Rval 1) ∈ L := by
      have hsm := L.smul_mem (u₀ 1)⁻¹ h1
      convert hsm using 1
      ext i <;> fin_cases i <;> simp [Rval, div_eq_inv_mul, inv_mul_cancel₀ hi₀]
    have hRnonneg : 0 ≤ Rval := by
      have hp := hPass _ _ hunit
      rw [elecPower_two, elecPower_two] at hp
      simpa using hp
    let R : NNReal := ⟨Rval, hRnonneg⟩
    refine ⟨R, ?_⟩
    have hLeq : L = realResistorRel R := by
      ext ⟨u, v⟩
      constructor
      · intro huv
        have hunit_orth : (vec2 0 1, vec2 Rval 1) ∈
            sympOrth (by decide : 2 % 2 = 0) (by decide : 2 % 2 = 0) L := by
          rw [hLag]; exact hunit
        have horth := (mem_sympOrth_iff _ _ L).mp hunit_orth u v huv
        rw [vecDot_sympJ_two, vecDot_sympJ_two] at horth
        simp only [vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at horth
        have hi := hcons u v huv
        exact ⟨hi, by change v 0 - u 0 = Rval * u 1; linear_combination horth - Rval * hi⟩
      · rintro ⟨hi, hv⟩
        dsimp only at hi hv
        have hsm := L.smul_mem (u 1) hunit
        have hsh := hrel (u 0) _ _ hsm
        convert hsh using 1
        ext i <;> fin_cases i
        · simp
        · simp
        · change v 0 = u 1 * Rval + u 0
          change v 0 - u 0 = Rval * u 1 at hv
          linear_combination hv
        · change v 1 = u 1 * 1
          linarith
    change C.eval = (EECirc.resistor R).eval
    rw [hE, hLeq, extendLinear_realResistorRel]
  · right
    push Not at hcur
    have h01 : (vec2 0 0, vec2 1 0) ∈ L := by
      rw [← hLag, mem_sympOrth_iff]
      intro u v huv
      have hu1 : u 1 = 0 := hcur u v huv
      have hv1 : v 1 = 0 := (hcons u v huv).symm.trans hu1
      rw [vecDot_sympJ_two, vecDot_sympJ_two]
      simp [hu1, hv1]
    have hL_iff : ∀ u v : Fin 2 → ℝ, (u, v) ∈ L ↔ u 1 = 0 ∧ v 1 = 0 := by
      intro u v
      constructor
      · intro huv
        have hu1 := hcur u v huv
        exact ⟨hu1, (hcons u v huv).symm.trans hu1⟩
      · rintro ⟨hu1, hv1⟩
        have hsm := L.smul_mem (v 0 - u 0) h01
        have hsh := hrel (u 0) _ _ hsm
        convert hsh using 1
        ext i <;> fin_cases i <;> simp [hu1, hv1]
    ext ⟨u, v⟩
    rw [hE, LinRel.mem_toAffRel_iff, mem_extendLinear_iff_basis, mem_eval_openCircuit]
    simp_rw [hL_iff]
    constructor
    · intro h
      exact ⟨ratFuncBasis.repr.injective (by ext ι; simpa using (h ι).1),
        ratFuncBasis.repr.injective (by ext ι; simpa using (h ι).2)⟩
    · rintro ⟨hu1, hv1⟩ ι
      exact ⟨by simp [hu1], by simp [hv1]⟩

end PassiveThevenin

/-! ### Section 4: Zeroed Sources and Full Thévenin's Theorem (`thm:theveninFull`) -/

section FullThevenin

/-- Replace every independent voltage source by a plain wire (`vsource 0`) and every independent
current source by an open circuit (`csource 0`), leaving all other circuit elements unchanged
(`C₀` in Appendix A.5, `main.tex:1259-1263`). -/
def zeroSources : {u v : List WireType} → EECirc u v → EECirc u v
  | _, _, .id u => .id u
  | _, _, .comp C₁ C₂ => .comp (zeroSources C₁) (zeroSources C₂)
  | _, _, .tensor C₁ C₂ => .tensor (zeroSources C₁) (zeroSources C₂)
  | _, _, .swap u v => .swap u v
  | _, _, .ofGAA d => .ofGAA d
  | _, _, .resistor R => .resistor R
  | _, _, .vsource _ => .id [.elec]
  | _, _, .csource _ => .comp .circcounit .circunit
  | _, _, .inductor L => .inductor L
  | _, _, .capacitor C => .capacitor C
  | _, _, .junction => .junction
  | _, _, .cojunction => .cojunction
  | _, _, .circcounit => .circcounit
  | _, _, .circunit => .circunit
  | _, _, .voltmeter => .voltmeter
  | _, _, .ampmeter => .ampmeter
  | _, _, .cvsource => .cvsource
  | _, _, .ccsource => .ccsource
  | _, _, .genImpedance c => .genImpedance c

theorem isResistorOnly_zeroSources {u v : List WireType} {C : EECirc u v}
    (hC : C.IsResistorSource) : (zeroSources C).IsResistorOnly := by
  induction hC with
  | id u hu => exact .id u hu
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | swap u v hu hv => exact .swap u v hu hv
  | resistor R => exact .resistor R
  | vsource _ => exact .id [.elec] (by simp)
  | csource _ => exact .comp .circcounit .circunit
  | junction => exact .junction
  | cojunction => exact .cojunction
  | circcounit => exact .circcounit
  | circunit => exact .circunit

/-- Every circuit made only of resistors and independent sources either denotes the empty relation
`⊥`, or is a real affine translate of its zeroed-source resistor-only circuit `zeroSources C`
(Appendix A.5, `main.tex:1252-1263`). -/
theorem eval_eq_bot_or_real_translate_zeroSources {u v : List WireType}
    {C : EECirc u v} (hC : C.IsResistorSource) :
    C.eval = ⊥ ∨
      ∃ (u₀ : Fin (semObj u) → ℝ) (v₀ : Fin (semObj v) → ℝ),
        ∀ x y, (x, y) ∈ C.eval ↔
          (x - fun i ↦ RatFunc.C (u₀ i), y - fun j ↦ RatFunc.C (v₀ j)) ∈
            (zeroSources C).eval := by
  have hzero : ∀ {n : ℕ} (z : Fin n → RatFunc ℝ),
      z - (fun _ : Fin n ↦ RatFunc.C (0 : ℝ)) = z := fun z ↦ by ext i; simp
  induction hC with
  | id u _ =>
    right; refine ⟨0, 0, fun x y ↦ ?_⟩; simp only [zeroSources, Pi.zero_apply, hzero]
  | swap u v _ _ =>
    right; refine ⟨0, 0, fun x y ↦ ?_⟩; simp only [zeroSources, Pi.zero_apply, hzero]
  | resistor R =>
    right; refine ⟨0, 0, fun x y ↦ ?_⟩; simp only [zeroSources, Pi.zero_apply, hzero]
  | junction =>
    right; refine ⟨0, 0, fun x y ↦ ?_⟩; simp only [zeroSources, Pi.zero_apply, hzero]
  | cojunction =>
    right; refine ⟨0, 0, fun x y ↦ ?_⟩; simp only [zeroSources, Pi.zero_apply, hzero]
  | circcounit =>
    right; refine ⟨0, 0, fun x y ↦ ?_⟩; simp only [zeroSources, Pi.zero_apply, hzero]
  | circunit =>
    right; refine ⟨0, 0, fun x y ↦ ?_⟩; simp only [zeroSources, Pi.zero_apply, hzero]
  | vsource V =>
    right
    refine ⟨vec2 0 0, vec2 V 0, fun x y ↦ ?_⟩
    rw [mem_eval_vsource, zeroSources, mem_eval_circ_id]
    constructor
    · rintro ⟨hi, hv⟩
      ext r; fin_cases r
      · change x 0 - RatFunc.C 0 = y 0 - RatFunc.C V
        simp only [map_zero, sub_zero]; linear_combination -hv
      · change x 1 - RatFunc.C 0 = y 1 - RatFunc.C 0
        rw [hi]
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      change x 0 - RatFunc.C 0 = y 0 - RatFunc.C V at h0
      change x 1 - RatFunc.C 0 = y 1 - RatFunc.C 0 at h1
      simp only [map_zero, sub_zero] at h0 h1
      exact ⟨h1, by linear_combination -h0⟩
  | csource I =>
    right
    refine ⟨vec2 0 I, vec2 0 I, fun x y ↦ ?_⟩
    rw [mem_eval_csource, zeroSources, mem_eval_circ_comp]
    constructor
    · rintro ⟨hi, hI⟩
      refine ⟨Fin.elim0, mem_eval_circcounit.mpr ?_, mem_eval_circunit.mpr ?_⟩
      · change x 1 - RatFunc.C I = 0; exact sub_eq_zero.mpr hI
      · change y 1 - RatFunc.C I = 0; exact sub_eq_zero.mpr (hi.symm.trans hI)
    · rintro ⟨_, hx, hy⟩
      rw [mem_eval_circcounit] at hx
      rw [mem_eval_circunit] at hy
      change x 1 - RatFunc.C I = 0 at hx
      change y 1 - RatFunc.C I = 0 at hy
      have hx' := sub_eq_zero.mp hx
      have hy' := sub_eq_zero.mp hy
      exact ⟨hx'.trans hy'.symm, hx'⟩
  | tensor h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with hbot₁ | ⟨u₁, v₁, ht₁⟩
    · left
      ext ⟨x, y⟩
      simp [mem_eval_circ_tensor, hbot₁, AffineSubspace.notMem_bot]
    · rcases ih₂ with hbot₂ | ⟨u₂, v₂, ht₂⟩
      · left
        ext ⟨x, y⟩
        simp [mem_eval_circ_tensor, hbot₂, AffineSubspace.notMem_bot]
      · right
        refine ⟨vecCast (semObj_append _ _).symm (vecAppend u₁ u₂),
          vecCast (semObj_append _ _).symm (vecAppend v₁ v₂), fun x y ↦ ?_⟩
        rw [mem_eval_circ_tensor, zeroSources, mem_eval_circ_tensor, ht₁, ht₂]
        have hL : ∀ {a b : List WireType} (p : Fin (semObj a) → ℝ) (q : Fin (semObj b) → ℝ)
            (z : Fin (semObj (a ++ b)) → RatFunc ℝ),
            vecLeft (vecCast (semObj_append a b)
              (z - fun i ↦ RatFunc.C (vecCast (semObj_append a b).symm (vecAppend p q) i))) =
            vecLeft (vecCast (semObj_append a b) z) - fun i ↦ RatFunc.C (p i) := by
          intro a b p q z; ext i
          dsimp only [vecLeft_apply, vecCast_apply, Pi.sub_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp [i.2])]
          congr 2
        have hR : ∀ {a b : List WireType} (p : Fin (semObj a) → ℝ) (q : Fin (semObj b) → ℝ)
            (z : Fin (semObj (a ++ b)) → RatFunc ℝ),
            vecRight (vecCast (semObj_append a b)
              (z - fun i ↦ RatFunc.C (vecCast (semObj_append a b).symm (vecAppend p q) i))) =
            vecRight (vecCast (semObj_append a b) z) - fun j ↦ RatFunc.C (q j) := by
          intro a b p q z; ext j
          dsimp only [vecRight_apply, vecCast_apply, Pi.sub_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          congr 2; exact vec_congr q (by simp)
        rw [hL, hL, hR, hR]
  | comp h₁ h₂ ih₁ ih₂ =>
    rename_i u' v' w' C₁ C₂
    rcases ih₁ with hbot₁ | ⟨u₁, v₁, ht₁⟩
    · left
      rw [EECirc.eval_comp, hbot₁, AffRel.bot_comp]
    · rcases ih₂ with hbot₂ | ⟨u₂, v₂, ht₂⟩
      · left
        rw [EECirc.eval_comp, hbot₂, AffRel.comp_bot]
      · by_cases hne : (EECirc.comp C₁ C₂).eval = ⊥
        · exact Or.inl hne
        · right
          obtain ⟨L₁, hL₁, _, _⟩ :=
            exists_real_lagrangian_passive_of_isResistorOnly (isResistorOnly_zeroSources h₁)
          obtain ⟨L₂, hL₂, _, _⟩ :=
            exists_real_lagrangian_passive_of_isResistorOnly (isResistorOnly_zeroSources h₂)
          have hnonempty : ∃ q, q ∈ (EECirc.comp C₁ C₂).eval := by
            by_contra hempty
            push Not at hempty
            apply hne
            ext q
            simp [hempty q, AffineSubspace.notMem_bot]
          rcases hnonempty with ⟨⟨x₀, z₀⟩, hxz₀⟩
          rw [mem_eval_circ_comp] at hxz₀
          rcases hxz₀ with ⟨y₀, hxy₀, hyz₀⟩
          let a : Fin (semObj u') → ℝ := fun i ↦ ratFuncRetract (x₀ i)
          let m : Fin (semObj v') → ℝ := fun k ↦ ratFuncRetract (y₀ k)
          let b : Fin (semObj w') → ℝ := fun j ↦ ratFuncRetract (z₀ j)
          have ha_m : (a - u₁, m - v₁) ∈ L₁ := by
            have hmem := (ht₁ x₀ y₀).mp hxy₀
            rw [hL₁, LinRel.mem_toAffRel_iff] at hmem
            have hr := mem_of_mem_extendLinear_retract hmem
            convert hr using 1
            ext i <;> simp [a, m, map_sub, ratFuncRetract_C]
          have hm_b : (m - u₂, b - v₂) ∈ L₂ := by
            have hmem := (ht₂ y₀ z₀).mp hyz₀
            rw [hL₂, LinRel.mem_toAffRel_iff] at hmem
            have hr := mem_of_mem_extendLinear_retract hmem
            convert hr using 1
            ext i <;> simp [m, b, map_sub, ratFuncRetract_C]
          have hshift₁ : ∀ x y, (x, y) ∈ C₁.eval ↔
              (x - fun i ↦ RatFunc.C (a i), y - fun k ↦ RatFunc.C (m k)) ∈ extendLinear L₁ := by
            intro x y
            rw [ht₁ x y, hL₁, LinRel.mem_toAffRel_iff]
            have hdiff : ((fun i ↦ RatFunc.C (a i)) - (fun i ↦ RatFunc.C (u₁ i)),
                (fun k ↦ RatFunc.C (m k)) - (fun k ↦ RatFunc.C (v₁ k))) ∈ extendLinear L₁ := by
              have hC := mem_extendLinear_C_iff.mpr ha_m
              convert hC using 1
              ext i <;> simp [map_sub]
            constructor
            · intro hxy
              have hsub := (extendLinear L₁).sub_mem hxy hdiff
              convert hsub using 1
              ext i <;> (simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring)
            · intro hxy
              have hadd := (extendLinear L₁).add_mem hxy hdiff
              convert hadd using 1
              ext i <;> (simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply]; ring)
          have hshift₂ : ∀ y z, (y, z) ∈ C₂.eval ↔
              (y - fun k ↦ RatFunc.C (m k), z - fun j ↦ RatFunc.C (b j)) ∈ extendLinear L₂ := by
            intro y z
            rw [ht₂ y z, hL₂, LinRel.mem_toAffRel_iff]
            have hdiff : ((fun k ↦ RatFunc.C (m k)) - (fun k ↦ RatFunc.C (u₂ k)),
                (fun j ↦ RatFunc.C (b j)) - (fun j ↦ RatFunc.C (v₂ j))) ∈ extendLinear L₂ := by
              have hC := mem_extendLinear_C_iff.mpr hm_b
              convert hC using 1
              ext i <;> simp [map_sub]
            constructor
            · intro hyz
              have hsub := (extendLinear L₂).sub_mem hyz hdiff
              convert hsub using 1
              ext i <;> (simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring)
            · intro hyz
              have hadd := (extendLinear L₂).add_mem hyz hdiff
              convert hadd using 1
              ext i <;> (simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply]; ring)
          refine ⟨a, b, fun x z ↦ ?_⟩
          rw [mem_eval_circ_comp, zeroSources, mem_eval_circ_comp, hL₁, hL₂]
          simp only [LinRel.mem_toAffRel_iff]
          constructor
          · rintro ⟨y, hxy, hyz⟩
            exact ⟨y - fun k ↦ RatFunc.C (m k), (hshift₁ x y).mp hxy, (hshift₂ y z).mp hyz⟩
          · rintro ⟨y', hxy', hy'z⟩
            refine ⟨y' + fun k ↦ RatFunc.C (m k), (hshift₁ x _).mpr ?_, (hshift₂ _ z).mpr ?_⟩
            · simpa [add_sub_cancel_right] using hxy'
            · simpa [add_sub_cancel_right] using hy'z

/-- **Theorem `thm:theveninFull` (Thévenin's Theorem; `main.tex:1009-1021`, Appendix A.5)**:
every one-port circuit made only of resistors and independent sources satisfies one of three cases:
1. It is semantically equivalent to a voltage source `V₀` in series with a resistor `R : NNReal`,
2. It is semantically equivalent to a single current source `I₀`, or
3. It denotes the empty relation `⊥`. -/
theorem thevenin_theorem {C : EECirc [.elec] [.elec]} (hC : C.IsResistorSource) :
    (∃ (V₀ : ℝ) (R : NNReal), SemEq C (.comp (.vsource V₀) (.resistor R))) ∨
    (∃ I₀ : ℝ, SemEq C (.csource I₀)) ∨
    C.eval = ⊥ := by
  rcases eval_eq_bot_or_real_translate_zeroSources hC with hbot | ⟨u₀, v₀, htrans⟩
  · exact Or.inr (Or.inr hbot)
  · rcases passive_thevenin (isResistorOnly_zeroSources hC) with ⟨R, hR⟩ | hopen
    · left
      have h0mem : ((fun i ↦ RatFunc.C (u₀ i)), (fun j ↦ RatFunc.C (v₀ j))) ∈ C.eval := by
        rw [htrans, hR, mem_eval_resistor]
        simp
      have hcons : u₀ 1 = v₀ 1 := by
        have hc := conservation_of_currents C _ _ h0mem
        rw [sumCurrents_elec, sumCurrents_elec] at hc
        exact RatFunc.C_injective hc
      let V₀ : ℝ := v₀ 0 - u₀ 0 - (R : ℝ) * u₀ 1
      refine ⟨V₀, R, ?_⟩
      ext ⟨x, y⟩
      rw [htrans, hR, mem_eval_resistor, mem_eval_circ_comp]
      simp only [Pi.sub_apply]
      constructor
      · rintro ⟨hi, hv⟩
        have hxi : x 1 = y 1 := by
          rw [hcons] at hi
          exact sub_left_inj.mp hi
        refine ⟨vec2 (x 0 + RatFunc.C V₀) (x 1),
          (mem_eval_vsource V₀).mpr ⟨rfl, by simp⟩,
          (mem_eval_resistor R).mpr ⟨hxi, ?_⟩⟩
        simp only [vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hV : RatFunc.C V₀ = RatFunc.C (v₀ 0) - RatFunc.C (u₀ 0) -
            RatFunc.C (R : ℝ) * RatFunc.C (u₀ 1) := by
          dsimp only [V₀]; simp [map_sub, map_mul]
        rw [hV]
        linear_combination hv
      · rintro ⟨w, hw1, hw2⟩
        rw [mem_eval_vsource] at hw1
        rw [mem_eval_resistor] at hw2
        have hxi : x 1 = y 1 := hw1.1.trans hw2.1
        have hV : RatFunc.C V₀ = RatFunc.C (v₀ 0) - RatFunc.C (u₀ 0) -
            RatFunc.C (R : ℝ) * RatFunc.C (u₀ 1) := by
          dsimp only [V₀]; simp [map_sub, map_mul]
        refine ⟨by rw [hxi, hcons], ?_⟩
        linear_combination hw1.2 + hw2.2 + hV - RatFunc.C (R : ℝ) * hw1.1
    · right; left
      have h0mem : ((fun i ↦ RatFunc.C (u₀ i)), (fun j ↦ RatFunc.C (v₀ j))) ∈ C.eval := by
        rw [htrans, hopen, mem_eval_openCircuit]
        simp
      have hcons : u₀ 1 = v₀ 1 := by
        have hc := conservation_of_currents C _ _ h0mem
        rw [sumCurrents_elec, sumCurrents_elec] at hc
        exact RatFunc.C_injective hc
      refine ⟨u₀ 1, ?_⟩
      ext ⟨x, y⟩
      rw [htrans, hopen, mem_eval_openCircuit, mem_eval_csource]
      simp only [Pi.sub_apply, hcons]
      constructor
      · rintro ⟨hx, hy⟩
        have hx' := sub_eq_zero.mp hx
        have hy' := sub_eq_zero.mp hy
        exact ⟨hx'.trans hy'.symm, hx'⟩
      · rintro ⟨hxy, hx⟩
        exact ⟨sub_eq_zero.mpr hx, sub_eq_zero.mpr (hxy.symm.trans hx)⟩

end FullThevenin

end

end Papers.arxiv_2106_07763
