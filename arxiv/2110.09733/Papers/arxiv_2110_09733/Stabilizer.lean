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

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2110_09733.Subspaces
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer Group `ℳ(A)`, Simple FQM Setup, and Counterexample to Literal Lemma `f`

This module formalizes the finite subspace distributions, Simple FQM master secret keys `SimpleMSK`,
the stabilizer group `ℳ(A)` (`stabilizerGroup A`), its action `applyMatrix` on keys, distributional
invariance (`simpleSetupPMF_bind_applyMatrix`), both `IsGoodLiteral` and repaired `IsGood`, and the
counterexample `lemma_f_literal_counterexample` to literal Lemma `f` (`main.tex:770-776, 812-839`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Finite subspace collections and uniform sampling -/

/-- The finite set of all `d`-dimensional subspaces of `ℤ₂ⁿ`. -/
noncomputable def subspacesOfDim (n d : ℕ) : Finset (SubspaceZ2 n) :=
  (Set.toFinite {A : SubspaceZ2 n | Module.finrank (ZMod 2) A = d}).toFinset

theorem mem_subspacesOfDim {n d : ℕ} {A : SubspaceZ2 n} :
    A ∈ subspacesOfDim n d ↔ Module.finrank (ZMod 2) A = d := by
  simp [subspacesOfDim]

/-- Explicit `d`-dimensional coordinate subspace `{x | ∀ i ≥ d, x i = 0}` of `ℤ₂ⁿ`. -/
def coordSubspace (n d : ℕ) : SubspaceZ2 n where
  carrier := {x : Vec n | ∀ i : Fin n, d ≤ i.1 → x i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i hi := by simp [hx i hi]

theorem finrank_coordSubspace {n d : ℕ} (hd : d ≤ n) :
    Module.finrank (ZMod 2) (coordSubspace n d) = d := by
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] coordSubspace n d :=
    { toFun := fun v =>
        ⟨fun i => if h : i.1 < d then v ⟨i.1, h⟩ else 0,
         fun i hi => by simp [Nat.not_lt.mpr hi]⟩
      invFun := fun x i => x.1 ⟨i.1, lt_of_lt_of_le i.2 hd⟩
      map_add' := fun u v => by
        ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c v => by
        ext i; dsimp; split_ifs <;> simp
      left_inv := fun v => by
        ext i; simp [i.2]
      right_inv := fun x => by
        ext i
        dsimp
        split_ifs with h
        · rfl
        · exact (x.2 i (Nat.le_of_not_lt h)).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

theorem subspacesOfDim_nonempty {n d : ℕ} (hd : d ≤ n) : (subspacesOfDim n d).Nonempty :=
  ⟨coordSubspace n d, mem_subspacesOfDim.mpr (finrank_coordSubspace hd)⟩

/-- Uniform distribution on `d`-dimensional subspaces of `ℤ₂ⁿ`. -/
noncomputable def uniformSubspacePMF (n d : ℕ) (hd : d ≤ n) : PMF (SubspaceZ2 n) :=
  uniformOfFinset (subspacesOfDim n d) (subspacesOfDim_nonempty hd)

theorem uniformSubspacePMF_apply {n d : ℕ} (hd : d ≤ n) (A : SubspaceZ2 n) :
    uniformSubspacePMF n d hd A =
      @ite _ (A ∈ subspacesOfDim n d) (Classical.propDecidable _)
        (#(subspacesOfDim n d) : ℝ≥0∞)⁻¹ 0 := by
  classical
  simp [uniformSubspacePMF, uniformOfFinset_apply]

theorem mem_support_uniformSubspacePMF {n d : ℕ} (hd : d ≤ n) {A : SubspaceZ2 n} :
    A ∈ (uniformSubspacePMF n d hd).support ↔ Module.finrank (ZMod 2) A = d := by
  simp [uniformSubspacePMF, mem_subspacesOfDim]

/-- Finite set of vectors belonging to a subspace `A ≤ ℤ₂ⁿ`. -/
noncomputable def subspaceVecFinset {n : ℕ} (A : SubspaceZ2 n) : Finset (Vec n) :=
  (Set.toFinite (A : Set (Vec n))).toFinset

theorem mem_subspaceVecFinset {n : ℕ} {A : SubspaceZ2 n} {x : Vec n} :
    x ∈ subspaceVecFinset A ↔ x ∈ A := by
  simp [subspaceVecFinset]

theorem subspaceVecFinset_nonempty {n : ℕ} (A : SubspaceZ2 n) :
    (subspaceVecFinset A).Nonempty :=
  ⟨0, mem_subspaceVecFinset.mpr A.zero_mem⟩

theorem card_subspaceVecFinset {n : ℕ} (A : SubspaceZ2 n) :
    #(subspaceVecFinset A) = 2 ^ Module.finrank (ZMod 2) A := by
  classical
  have h : subspaceVecFinset A = Finset.univ.filter (· ∈ A) := by
    ext x; simp [mem_subspaceVecFinset]
  rw [h, card_filter_mem_subspaceZ2]

/-- Uniform distribution on the vectors of a subspace `A ≤ ℤ₂ⁿ`. -/
noncomputable def uniformInSubspacePMF {n : ℕ} (A : SubspaceZ2 n) : PMF (Vec n) :=
  uniformOfFinset (subspaceVecFinset A) (subspaceVecFinset_nonempty A)

theorem mem_support_uniformInSubspacePMF {n : ℕ} {A : SubspaceZ2 n} {x : Vec n} :
    x ∈ (uniformInSubspacePMF A).support ↔ x ∈ A := by
  simp [uniformInSubspacePMF, mem_subspaceVecFinset]

theorem uniformInSubspacePMF_apply {n : ℕ} (A : SubspaceZ2 n) (x : Vec n) :
    uniformInSubspacePMF A x =
      @ite _ (x ∈ A) (Classical.propDecidable _)
        ((2 ^ Module.finrank (ZMod 2) A : ℕ) : ℝ≥0∞)⁻¹ 0 := by
  classical
  by_cases hx : x ∈ A
  · simp [uniformInSubspacePMF, uniformOfFinset_apply, mem_subspaceVecFinset.mpr hx,
      hx, card_subspaceVecFinset]
  · simp [uniformInSubspacePMF, uniformOfFinset_apply,
      mt mem_subspaceVecFinset.mp hx, hx]

/-! ### Simple FQM master secret keys and subspaces -/

/-- Master secret key of the simple FQM construction (Section 4): a half-dimensional subspace
`A ≤ ℤ₂ⁿ`, `n/2` vectors `vᵢ ∈ A`, `n/2` vectors `wⱼ ∈ A⊥`, and index tuples `I_id, J_id`. -/
@[ext] structure SimpleMSK (N n t : ℕ) where
  /-- The hidden half-dimensional subspace `A ≤ ℤ₂ⁿ`. -/
  A : SubspaceZ2 n
  /-- `dim(A) = n / 2`. -/
  hA : Module.finrank (ZMod 2) A = n / 2
  /-- Pool of `n/2` vectors in `A`. -/
  v : Fin (n / 2) → Vec n
  /-- Every `v i` lies in `A`. -/
  hv : ∀ i, v i ∈ A
  /-- Pool of `n/2` vectors in `A⊥`. -/
  w : Fin (n / 2) → Vec n
  /-- Every `w j` lies in `A⊥`. -/
  hw : ∀ j, w j ∈ orthComplement A
  /-- Index choices `I_id` (length `t`) for each user `id ∈ Fin N`. -/
  I : Fin N → Fin t → Fin (n / 2)
  /-- Index choices `J_id` (length `t`) for each user `id ∈ Fin N`. -/
  J : Fin N → Fin t → Fin (n / 2)

theorem finite_simpleMSK (N n t : ℕ) : Finite (SimpleMSK N n t) :=
  Finite.of_injective
    (fun msk : SimpleMSK N n t => (msk.A, msk.v, msk.w, msk.I, msk.J))
    (fun _ _ h => by
      rcases Prod.mk.inj h with ⟨hA, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hv, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hw, hrest⟩
      rcases Prod.mk.inj hrest with ⟨hI, hJ⟩
      exact SimpleMSK.ext hA hv hw hI hJ)

/-- The set `I_id ⊆ Fin (n / 2)` of indices given to user `id`. -/
def userIdxI {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) : Finset (Fin (n / 2)) :=
  Finset.univ.image (msk.I id)

/-- The set `J_id ⊆ Fin (n / 2)` of indices given to user `id`. -/
def userIdxJ {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) : Finset (Fin (n / 2)) :=
  Finset.univ.image (msk.J id)

theorem userIdxI_eq {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    userIdxI msk id = Finset.univ.image (msk.I id) := by rfl

theorem userIdxJ_eq {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    userIdxJ msk id = Finset.univ.image (msk.J id) := by rfl

/-- The adversary's pooled `I`-indices: union over the last `C` users (`id ≥ N - C`). -/
def advIdxI {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) : Finset (Fin (n / 2)) :=
  (Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)).biUnion (userIdxI msk)

/-- The adversary's pooled `J`-indices: union over the last `C` users (`id ≥ N - C`). -/
def advIdxJ {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) : Finset (Fin (n / 2)) :=
  (Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)).biUnion (userIdxJ msk)

theorem mem_advIdxI_iff {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) (i : Fin (n / 2)) :
    i ∈ advIdxI C msk ↔ ∃ id : Fin N, N - C ≤ id.1 ∧ i ∈ userIdxI msk id := by
  simp [advIdxI]

theorem mem_advIdxJ_iff {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) (j : Fin (n / 2)) :
    j ∈ advIdxJ C msk ↔ ∃ id : Fin N, N - C ≤ id.1 ∧ j ∈ userIdxJ msk id := by
  simp [advIdxJ]

/-- Subspace `V_id = span({vᵢ | i ∈ I_id}) ≤ A`. -/
def userSubspaceV {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) : SubspaceZ2 n :=
  Submodule.span (ZMod 2) (msk.v '' (userIdxI msk id : Set (Fin (n / 2))))

/-- Subspace `W_id = span({wⱼ | j ∈ J_id}) ≤ A⊥`. -/
def userSubspaceW {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) : SubspaceZ2 n :=
  Submodule.span (ZMod 2) (msk.w '' (userIdxJ msk id : Set (Fin (n / 2))))

/-- Subspace `V_adv = span({vᵢ | i ∈ I_adv}) ≤ A`. -/
def advSubspaceV {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) : SubspaceZ2 n :=
  Submodule.span (ZMod 2) (msk.v '' (advIdxI C msk : Set (Fin (n / 2))))

/-- Subspace `W_adv = span({wⱼ | j ∈ J_adv}) ≤ A⊥`. -/
def advSubspaceW {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) : SubspaceZ2 n :=
  Submodule.span (ZMod 2) (msk.w '' (advIdxJ C msk : Set (Fin (n / 2))))

theorem userSubspaceV_le {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    userSubspaceV msk id ≤ msk.A := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, _, rfl⟩
  exact msk.hv i

theorem userSubspaceW_le {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    userSubspaceW msk id ≤ orthComplement msk.A := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, _, rfl⟩
  exact msk.hw j

theorem advSubspaceV_le {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    advSubspaceV C msk ≤ msk.A := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, _, rfl⟩
  exact msk.hv i

theorem advSubspaceW_le {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    advSubspaceW C msk ≤ orthComplement msk.A := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, _, rfl⟩
  exact msk.hw j

theorem card_userIdxI_le {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    #(userIdxI msk id) ≤ t := by
  calc #(userIdxI msk id) ≤ #(Finset.univ : Finset (Fin t)) := card_image_le
    _ = t := by simp

theorem card_userIdxJ_le {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    #(userIdxJ msk id) ≤ t := by
  calc #(userIdxJ msk id) ≤ #(Finset.univ : Finset (Fin t)) := card_image_le
    _ = t := by simp

private theorem card_filter_ge_sub_le (N C : ℕ) :
    #(Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)) ≤ C := by
  have hsub : (Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)).image Fin.val ⊆
      Finset.Ico (N - C) N := by
    intro k hk
    rcases mem_image.mp hk with ⟨id, hid, rfl⟩
    exact mem_Ico.mpr ⟨(mem_filter.mp hid).2, id.2⟩
  calc #(Finset.univ.filter (fun id : Fin N => N - C ≤ id.1))
      = #((Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)).image Fin.val) :=
        (card_image_of_injective _ Fin.val_injective).symm
    _ ≤ #(Finset.Ico (N - C) N) := card_le_card hsub
    _ = N - (N - C) := Nat.card_Ico _ _
    _ ≤ C := by omega

theorem card_advIdxI_le {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    #(advIdxI C msk) ≤ C * t := by
  calc #(advIdxI C msk)
      ≤ ∑ id ∈ Finset.univ.filter (fun id : Fin N => N - C ≤ id.1), #(userIdxI msk id) :=
        card_biUnion_le
    _ ≤ ∑ _id ∈ Finset.univ.filter (fun id : Fin N => N - C ≤ id.1), t :=
        sum_le_sum fun id _ => card_userIdxI_le msk id
    _ = #(Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)) * t := by
        rw [sum_const, smul_eq_mul]
    _ ≤ C * t := Nat.mul_le_mul_right t (card_filter_ge_sub_le N C)

theorem card_advIdxJ_le {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    #(advIdxJ C msk) ≤ C * t := by
  calc #(advIdxJ C msk)
      ≤ ∑ id ∈ Finset.univ.filter (fun id : Fin N => N - C ≤ id.1), #(userIdxJ msk id) :=
        card_biUnion_le
    _ ≤ ∑ _id ∈ Finset.univ.filter (fun id : Fin N => N - C ≤ id.1), t :=
        sum_le_sum fun id _ => card_userIdxJ_le msk id
    _ = #(Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)) * t := by
        rw [sum_const, smul_eq_mul]
    _ ≤ C * t := Nat.mul_le_mul_right t (card_filter_ge_sub_le N C)

theorem finrank_span_image_le {α : Type*} {n : ℕ} (f : α → Vec n) (s : Finset α) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (f '' (s : Set α))) ≤ #s := by
  classical
  have h1 : (f '' (s : Set α)) = ((s.image f : Finset (Vec n)) : Set (Vec n)) := by
    ext x; simp
  rw [h1]
  have hle := finrank_span_le_card (R := ZMod 2)
    (s := ((s.image f : Finset (Vec n)) : Set (Vec n)))
  have hcard : ((s.image f : Finset (Vec n)) : Set (Vec n)).toFinset = s.image f := by
    ext x; simp
  rw [hcard] at hle
  exact hle.trans (card_image_le (f := f) (s := s))

theorem finrank_advSubspaceV_le {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    Module.finrank (ZMod 2) (advSubspaceV C msk) ≤ C * t :=
  (finrank_span_image_le msk.v (advIdxI C msk)).trans (card_advIdxI_le C msk)

theorem finrank_advSubspaceW_le {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    Module.finrank (ZMod 2) (advSubspaceW C msk) ≤ C * t :=
  (finrank_span_image_le msk.w (advIdxJ C msk)).trans (card_advIdxJ_le C msk)

theorem userSubspaceV_eq {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    userSubspaceV msk id =
      Submodule.span (ZMod 2) (msk.v '' (Finset.univ.image (msk.I id) : Set (Fin (n / 2)))) :=
  by rfl

theorem userSubspaceW_eq {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    userSubspaceW msk id =
      Submodule.span (ZMod 2) (msk.w '' (Finset.univ.image (msk.J id) : Set (Fin (n / 2)))) :=
  by rfl

theorem advSubspaceV_eq {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    advSubspaceV C msk =
      Submodule.span (ZMod 2) (msk.v '' ((Finset.univ.filter
        (fun id : Fin N => N - C ≤ id.1)).biUnion (fun id => Finset.univ.image (msk.I id)) :
        Set (Fin (n / 2)))) := by rfl

theorem advSubspaceW_eq {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) :
    advSubspaceW C msk =
      Submodule.span (ZMod 2) (msk.w '' ((Finset.univ.filter
        (fun id : Fin N => N - C ≤ id.1)).biUnion (fun id => Finset.univ.image (msk.J id)) :
        Set (Fin (n / 2)))) := by rfl

/-- Uniform distribution on `Fin k → A` (vectors in `A`). -/
noncomputable def uniformVecTupleInSubspacePMF {n : ℕ} (A : SubspaceZ2 n) (k : ℕ) :
    PMF (Fin k → Vec n) :=
  Cslib.Probability.PMF.pi (fun _ : Fin k => uniformInSubspacePMF A)

theorem uniformVecTupleInSubspacePMF_apply {n : ℕ} (A : SubspaceZ2 n) (k : ℕ)
    (v : Fin k → Vec n) :
    uniformVecTupleInSubspacePMF A k v = ∏ i : Fin k, uniformInSubspacePMF A (v i) := by
  simp [uniformVecTupleInSubspacePMF, pi_apply]

/-- The exact key-generation distribution `Setup(1^λ)` of the Simple FQM construction
(Section 4, `main.tex:344-355`). -/
noncomputable def simpleSetupPMF (N n t : ℕ) (hn : 0 < n / 2) : PMF (SimpleMSK N n t) := by
  classical
  have : Nonempty (Fin (n / 2)) := ⟨⟨0, hn⟩⟩
  exact (uniformSubspacePMF n (n / 2) (Nat.div_le_self n 2)).bind fun A =>
    if hA : Module.finrank (ZMod 2) A = n / 2 then
      (uniformOfFintype (Fin N → Fin t → Fin (n / 2))).bind fun I =>
        (uniformOfFintype (Fin N → Fin t → Fin (n / 2))).bind fun J =>
          (uniformVecTupleInSubspacePMF A (n / 2)).bind fun v =>
            (uniformVecTupleInSubspacePMF (orthComplement A) (n / 2)).bind fun w =>
              if hv : ∀ i, v i ∈ A then
                if hw : ∀ j, w j ∈ orthComplement A then
                  PMF.pure ⟨A, hA, v, hv, w, hw, I, J⟩
                else
                  PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                    fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
              else
                PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                  fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
    else
      let A0 := coordSubspace n (n / 2)
      let hA0 := finrank_coordSubspace (Nat.div_le_self n 2)
      PMF.pure ⟨A0, hA0, fun _ => 0, fun _ => A0.zero_mem,
        fun _ => 0, fun _ => (orthComplement A0).zero_mem,
        fun _ _ => ⟨0, hn⟩, fun _ _ => ⟨0, hn⟩⟩

theorem simpleSetupPMF_toOuterMeasure (N n t : ℕ) (hn : 0 < n / 2)
    (E : Set (SimpleMSK N n t)) :
    have : Nonempty (Fin (n / 2)) := ⟨⟨0, hn⟩⟩
    (simpleSetupPMF N n t hn).toOuterMeasure E =
      ∑' A : SubspaceZ2 n, uniformSubspacePMF n (n / 2) (Nat.div_le_self n 2) A *
        (if hA : Module.finrank (ZMod 2) A = n / 2 then
          ((uniformOfFintype (Fin N → Fin t → Fin (n / 2))).bind fun I =>
            (uniformOfFintype (Fin N → Fin t → Fin (n / 2))).bind fun J =>
              (uniformVecTupleInSubspacePMF A (n / 2)).bind fun v =>
                (uniformVecTupleInSubspacePMF (orthComplement A) (n / 2)).bind fun w =>
                  @dite _ (∀ i, v i ∈ A)
                    (@Nat.decidableForallFin _ _ (fun _ => Classical.propDecidable _))
                    (fun hv =>
                      @dite _ (∀ j, w j ∈ orthComplement A)
                        (@Nat.decidableForallFin _ _ (fun _ => Classical.propDecidable _))
                        (fun hw => PMF.pure ⟨A, hA, v, hv, w, hw, I, J⟩)
                        (fun _ => PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                          fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩))
                    (fun _ => PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                      fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩)).toOuterMeasure E
        else 0) := by
  classical
  have : Nonempty (Fin (n / 2)) := ⟨⟨0, hn⟩⟩
  unfold simpleSetupPMF
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun A => ?_
  by_cases hA : Module.finrank (ZMod 2) A = n / 2
  · simp [hA]
  · have hzero : uniformSubspacePMF n (n / 2) (Nat.div_le_self n 2) A = 0 := by
      by_contra hne
      exact hA ((mem_support_uniformSubspacePMF _).mp ((PMF.mem_support_iff _ _).mpr hne))
    simp [hA, hzero]

/-! ### Stabilizer group `ℳ(A)` and action `M(msk)` -/

/-- Equivalence between `Mᵀ`-invariance and `M`-invariance of the pair `(A, A⊥)`. -/
private theorem mulVec_mem_iff_transpose_mem {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (A : SubspaceZ2 n) :
    ((∀ x ∈ A, M.valᵀ *ᵥ x ∈ A) ∧ (∀ x ∈ orthComplement A, M.valᵀ *ᵥ x ∈ orthComplement A)) ↔
    (mapSubspace M A = A ∧ mapSubspace M (orthComplement A) = orthComplement A) := by
  have hle_eq : ∀ (B : SubspaceZ2 n),
      mapSubspace M B ≤ B ↔ mapSubspace M B = B := fun B =>
    ⟨fun h => Submodule.eq_of_le_of_finrank_eq h (finrank_mapSubspace M B), fun h => h.le⟩
  have h1 : (∀ x ∈ orthComplement A, M.valᵀ *ᵥ x ∈ orthComplement A) ↔ mapSubspace M A ≤ A := by
    constructor
    · intro h y hy
      rw [← orthComplement_orthComplement A, mem_orthComplement_iff]
      intro z hz
      rw [mem_mapSubspace_iff] at hy
      have hMz := h z hz
      have h0 := mem_orthComplement_iff.mp hMz ((M⁻¹).val *ᵥ y) hy
      have hdot : dotProduct (M.valᵀ *ᵥ z) ((M⁻¹).val *ᵥ y) = dotProduct y z := by
        rw [dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, Units.mul_inv, vecMul_one,
          dotProduct_comm]
      rwa [hdot] at h0
    · intro h z hz
      rw [mem_orthComplement_iff]
      intro a ha
      have hMa : M.val *ᵥ a ∈ mapSubspace M A := by
        rw [mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]
        exact ha
      have h0 := mem_orthComplement_iff.mp hz (M.val *ᵥ a) (h hMa)
      rwa [dotProduct_mulVec, ← mulVec_transpose] at h0
  have h2 : (∀ x ∈ A, M.valᵀ *ᵥ x ∈ A) ↔ mapSubspace M (orthComplement A) ≤ orthComplement A := by
    have h1' := h1
    constructor
    · intro h y hy
      rw [mem_orthComplement_iff]
      intro a ha
      rw [mem_mapSubspace_iff] at hy
      have hMa := h a ha
      have h0 := mem_orthComplement_iff.mp hy (M.valᵀ *ᵥ a) hMa
      have hdot : dotProduct ((M⁻¹).val *ᵥ y) (M.valᵀ *ᵥ a) = dotProduct y a := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, Units.mul_inv, one_mulVec]
      rwa [hdot] at h0
    · intro h a ha
      rw [← orthComplement_orthComplement A, mem_orthComplement_iff]
      intro z hz
      have hMz : M.val *ᵥ z ∈ mapSubspace M (orthComplement A) := by
        rw [mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]
        exact hz
      have h0 := mem_orthComplement_iff.mp (h hMz) a ha
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose] at h0
      exact h0
  rw [← hle_eq A, ← hle_eq (orthComplement A), ← h1, ← h2, and_comm]

/-- The matrix group `ℳ(A)` (Section 6, `main.tex:676-682`): all invertible matrices
`M ∈ GL (Fin n) (ZMod 2)` such that `Mᵀ` preserves both `A` and `A⊥`. -/
def stabilizerGroup {n : ℕ} (A : SubspaceZ2 n) : Subgroup (GL (Fin n) (ZMod 2)) where
  carrier :=
    {M | (∀ x ∈ A, M.valᵀ *ᵥ x ∈ A) ∧ (∀ x ∈ orthComplement A, M.valᵀ *ᵥ x ∈ orthComplement A)}
  one_mem' := by simp
  mul_mem' {M₁ M₂} h₁ h₂ := by
    constructor
    · intro x hx
      rw [Units.val_mul, Matrix.transpose_mul, ← mulVec_mulVec]
      exact h₂.1 _ (h₁.1 x hx)
    · intro x hx
      rw [Units.val_mul, Matrix.transpose_mul, ← mulVec_mulVec]
      exact h₂.2 _ (h₁.2 x hx)
  inv_mem' {M} h := by
    have hm := (mulVec_mem_iff_transpose_mem M A).mp h
    refine (mulVec_mem_iff_transpose_mem M⁻¹ A).mpr ⟨?_, ?_⟩
    · calc mapSubspace M⁻¹ A = mapSubspace M⁻¹ (mapSubspace M A) := by rw [hm.1]
        _ = mapSubspace (M⁻¹ * M) A := (mapSubspace_mul M⁻¹ M A).symm
        _ = A := by simp
    · calc mapSubspace M⁻¹ (orthComplement A)
          = mapSubspace M⁻¹ (mapSubspace M (orthComplement A)) := by rw [hm.2]
        _ = mapSubspace (M⁻¹ * M) (orthComplement A) := (mapSubspace_mul M⁻¹ M _).symm
        _ = orthComplement A := by simp

theorem mem_stabilizerGroup_iff {n : ℕ} {A : SubspaceZ2 n} {M : GL (Fin n) (ZMod 2)} :
    M ∈ stabilizerGroup A ↔
      (∀ x ∈ A, M.valᵀ *ᵥ x ∈ A) ∧ (∀ x ∈ orthComplement A, M.valᵀ *ᵥ x ∈ orthComplement A) :=
  Iff.rfl

theorem mem_stabilizerGroup_iff_mapSubspace {n : ℕ} {A : SubspaceZ2 n} {M : GL (Fin n) (ZMod 2)} :
    M ∈ stabilizerGroup A ↔
      mapSubspace M A = A ∧ mapSubspace M (orthComplement A) = orthComplement A :=
  mulVec_mem_iff_transpose_mem M A

theorem stabilizerGroup_orthComplement {n : ℕ} (A : SubspaceZ2 n) :
    stabilizerGroup (orthComplement A) = stabilizerGroup A := by
  ext M
  simp only [mem_stabilizerGroup_iff, orthComplement_orthComplement, and_comm]

theorem mulVec_mem_of_mem_stabilizerGroup {n : ℕ} {A : SubspaceZ2 n}
    {M : GL (Fin n) (ZMod 2)} (hM : M ∈ stabilizerGroup A) {x : Vec n} (hx : x ∈ A) :
    M.val *ᵥ x ∈ A := by
  have hmap := (mem_stabilizerGroup_iff_mapSubspace.mp hM).1
  rw [← hmap, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact hx

theorem mulVec_mem_orth_of_mem_stabilizerGroup {n : ℕ} {A : SubspaceZ2 n}
    {M : GL (Fin n) (ZMod 2)} (hM : M ∈ stabilizerGroup A) {x : Vec n}
    (hx : x ∈ orthComplement A) :
    M.val *ᵥ x ∈ orthComplement A := by
  have hmap := (mem_stabilizerGroup_iff_mapSubspace.mp hM).2
  rw [← hmap, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact hx

/-- Action `M(msk)` of `M ∈ ℳ(A)` on a master secret key (Section 6, `main.tex:684-687`):
fixes all adversary vectors (`i ∈ I_adv`, `j ∈ J_adv`) and multiplies all other vectors by `M`. -/
def applyMatrix {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) : SimpleMSK N n t where
  A := msk.A
  hA := msk.hA
  v i := if i ∈ advIdxI C msk then msk.v i else M.1.val *ᵥ msk.v i
  hv i := by
    split_ifs
    · exact msk.hv i
    · exact mulVec_mem_of_mem_stabilizerGroup M.2 (msk.hv i)
  w j := if j ∈ advIdxJ C msk then msk.w j else M.1.val *ᵥ msk.w j
  hw j := by
    split_ifs
    · exact msk.hw j
    · exact mulVec_mem_orth_of_mem_stabilizerGroup M.2 (msk.hw j)
  I := msk.I
  J := msk.J

theorem applyMatrix_A {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) :
    (applyMatrix C msk M).A = msk.A := by rfl

theorem advIdxI_applyMatrix {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) :
    advIdxI C (applyMatrix C msk M) = advIdxI C msk := by rfl

theorem advIdxJ_applyMatrix {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) :
    advIdxJ C (applyMatrix C msk M) = advIdxJ C msk := by rfl

theorem applyMatrix_v {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) (i : Fin (n / 2)) :
    (applyMatrix C msk M).v i =
      if i ∈ advIdxI C msk then msk.v i else M.1.val *ᵥ msk.v i := by rfl

theorem applyMatrix_w {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) (j : Fin (n / 2)) :
    (applyMatrix C msk M).w j =
      if j ∈ advIdxJ C msk then msk.w j else M.1.val *ᵥ msk.w j := by rfl

theorem userIdxI_applyMatrix {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) (id : Fin N) :
    userIdxI (applyMatrix C msk M) id = userIdxI msk id := by rfl

theorem userIdxJ_applyMatrix {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) (id : Fin N) :
    userIdxJ (applyMatrix C msk M) id = userIdxJ msk id := by rfl

theorem mem_userSubspaceV_of_mem_userIdxI {N n t : ℕ} (msk : SimpleMSK N n t)
    (id : Fin N) {i : Fin (n / 2)} (hi : i ∈ userIdxI msk id) :
    msk.v i ∈ userSubspaceV msk id :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem mem_userSubspaceW_of_mem_userIdxJ {N n t : ℕ} (msk : SimpleMSK N n t)
    (id : Fin N) {j : Fin (n / 2)} (hj : j ∈ userIdxJ msk id) :
    msk.w j ∈ userSubspaceW msk id :=
  Submodule.subset_span ⟨j, hj, rfl⟩

theorem userSubspaceV_le_sup_fresh {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) (id : Fin N) :
    advSubspaceV C msk ⊔ userSubspaceV msk id ≤
      advSubspaceV C msk ⊔
        Submodule.span (ZMod 2) (msk.v '' ↑(userIdxI msk id \ advIdxI C msk)) := by
  refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  by_cases h : i ∈ advIdxI C msk
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, h, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, mem_sdiff.mpr ⟨hi, h⟩, rfl⟩)

theorem userSubspaceW_le_sup_fresh {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) (id : Fin N) :
    advSubspaceW C msk ⊔ userSubspaceW msk id ≤
      advSubspaceW C msk ⊔
        Submodule.span (ZMod 2) (msk.w '' ↑(userIdxJ msk id \ advIdxJ C msk)) := by
  refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, hj, rfl⟩
  by_cases h : j ∈ advIdxJ C msk
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, h, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, mem_sdiff.mpr ⟨hj, h⟩, rfl⟩)

theorem advSubspaceV_applyMatrix {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) :
    advSubspaceV C (applyMatrix C msk M) = advSubspaceV C msk := by
  simp only [advSubspaceV, advIdxI_applyMatrix]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, applyMatrix]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi]⟩

theorem advSubspaceW_applyMatrix {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) :
    advSubspaceW C (applyMatrix C msk M) = advSubspaceW C msk := by
  simp only [advSubspaceW, advIdxJ_applyMatrix]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, applyMatrix]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by simp [hj]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by simp [hj]⟩

theorem applyMatrix_mul {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t)
    (M₁ M₂ : stabilizerGroup msk.A) :
    applyMatrix C (applyMatrix C msk M₂) ⟨M₁.1, by rw [applyMatrix_A]; exact M₁.2⟩ =
      applyMatrix C msk (M₁ * M₂) := by
  refine SimpleMSK.ext rfl (funext fun i => ?_) (funext fun j => ?_) rfl rfl
  · change (if i ∈ advIdxI C (applyMatrix C msk M₂) then (applyMatrix C msk M₂).v i
      else M₁.1.val *ᵥ (applyMatrix C msk M₂).v i) =
      if i ∈ advIdxI C msk then msk.v i else (M₁ * M₂).1.val *ᵥ msk.v i
    rw [advIdxI_applyMatrix]
    dsimp only [applyMatrix]
    split_ifs <;> simp [mulVec_mulVec]
  · change (if j ∈ advIdxJ C (applyMatrix C msk M₂) then (applyMatrix C msk M₂).w j
      else M₁.1.val *ᵥ (applyMatrix C msk M₂).w j) =
      if j ∈ advIdxJ C msk then msk.w j else (M₁ * M₂).1.val *ᵥ msk.w j
    rw [advIdxJ_applyMatrix]
    dsimp only [applyMatrix]
    split_ifs <;> simp [mulVec_mulVec]

/-- Uniform distribution on the finite stabilizer group `ℳ(A)`. -/
noncomputable def uniformStabilizerPMF {n : ℕ} (A : SubspaceZ2 n) :
    PMF (stabilizerGroup A) :=
  uniformOfFinset (Set.toFinite (Set.univ : Set (stabilizerGroup A))).toFinset
    ⟨1, by simp⟩

theorem uniformStabilizerPMF_apply_card {n : ℕ} (A : SubspaceZ2 n)
    [Fintype (stabilizerGroup A)] (M : stabilizerGroup A) :
    uniformStabilizerPMF A M = (Fintype.card (stabilizerGroup A) : ℝ≥0∞)⁻¹ := by
  simp [uniformStabilizerPMF, uniformOfFinset_apply]

theorem uniformStabilizerPMF_map_orthComplement {n : ℕ} (A : SubspaceZ2 n) :
    (uniformStabilizerPMF A).map
        (Equiv.subtypeEquivRight fun M => by rw [stabilizerGroup_orthComplement]) =
      uniformStabilizerPMF (orthComplement A) := by
  classical
  let : Fintype (stabilizerGroup A) := Fintype.ofFinite _
  let : Fintype (stabilizerGroup (orthComplement A)) := Fintype.ofFinite _
  let e : stabilizerGroup A ≃ stabilizerGroup (orthComplement A) :=
    Equiv.subtypeEquivRight fun M => by rw [stabilizerGroup_orthComplement]
  ext M
  change ((uniformStabilizerPMF A).map e) M = _
  rw [PMF.map_apply]
  have huniq : ∀ N : stabilizerGroup A, M = e N ↔ N = e.symm M := fun N =>
    ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩
  simp_rw [huniq]
  rw [tsum_eq_single (e.symm M) (fun N hN => by simp [hN])]
  simp only [↓reduceIte]
  rw [uniformStabilizerPMF_apply_card, uniformStabilizerPMF_apply_card, Fintype.card_congr e]

/-- Applying a fixed `M ∈ ℳ(A)` to the non-adversary coordinates preserves the uniform product
distribution on tuples of vectors in `A`. -/
private theorem uniformVecTupleInSubspacePMF_map_cond {n k : ℕ} (A : SubspaceZ2 n)
    (S : Finset (Fin k)) (M : GL (Fin n) (ZMod 2)) (hM : mapSubspace M A = A) :
    (uniformVecTupleInSubspacePMF A k).map
        (fun v i => if i ∈ S then v i else M.val *ᵥ v i) =
      uniformVecTupleInSubspacePMF A k := by
  have hbij : ∀ x : Vec n, M.val *ᵥ x ∈ A ↔ x ∈ A := fun x => by
    conv_lhs => rw [← hM]
    rw [mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hmap1 : (uniformInSubspacePMF A).map (fun x => M.val *ᵥ x) =
      uniformInSubspacePMF A := by
    ext y
    rw [PMF.map_apply]
    have huniq : ∀ x : Vec n, y = M.val *ᵥ x ↔ x = (M⁻¹).val *ᵥ y := fun x =>
      ⟨fun h => by rw [h, mulVec_mulVec, Units.inv_mul, one_mulVec],
       fun h => by rw [h, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
    simp_rw [huniq]
    rw [tsum_eq_single ((M⁻¹).val *ᵥ y) (fun x hx => by simp only [hx, ↓reduceIte])]
    simp only [↓reduceIte, uniformInSubspacePMF, uniformOfFinset_apply]
    have hmem : (M⁻¹).val *ᵥ y ∈ A ↔ y ∈ A := by
      have := hbij ((M⁻¹).val *ᵥ y)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
      exact this.symm
    by_cases hy : y ∈ A
    · have h1 : (M⁻¹).val *ᵥ y ∈ subspaceVecFinset A := mem_subspaceVecFinset.mpr (hmem.mpr hy)
      have h2 : y ∈ subspaceVecFinset A := mem_subspaceVecFinset.mpr hy
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (M⁻¹).val *ᵥ y ∉ subspaceVecFinset A :=
        fun h => hy (hmem.mp (mem_subspaceVecFinset.mp h))
      have h2 : y ∉ subspaceVecFinset A := fun h => hy (mem_subspaceVecFinset.mp h)
      simp only [h1, h2, ↓reduceIte]
  let e : (Fin k → Vec n) ≃ (Fin k → Vec n) :=
    { toFun := fun v i => if i ∈ S then v i else M.val *ᵥ v i
      invFun := fun v i => if i ∈ S then v i else (M⁻¹).val *ᵥ v i
      left_inv := fun v => funext fun i => by dsimp only; split_ifs <;> simp [mulVec_mulVec]
      right_inv := fun v => funext fun i => by dsimp only; split_ifs <;> simp [mulVec_mulVec] }
  ext w
  change ((uniformVecTupleInSubspacePMF A k).map e) w = _
  rw [PMF.map_apply]
  have huniq : ∀ v, w = e v ↔ v = e.symm w := fun v =>
    ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩
  simp_rw [huniq]
  rw [tsum_eq_single (e.symm w) (fun v hv => by simp [hv])]
  simp only [↓reduceIte, uniformVecTupleInSubspacePMF, pi_apply]
  refine prod_congr rfl fun i _ => ?_
  change uniformInSubspacePMF A (if i ∈ S then w i else (M⁻¹).val *ᵥ w i) =
    uniformInSubspacePMF A (w i)
  split_ifs with hi
  · rfl
  · have hstep := congrArg (fun p : PMF (Vec n) => p (w i)) hmap1.symm
    rw [PMF.map_apply] at hstep
    have hu2 : ∀ x : Vec n, w i = M.val *ᵥ x ↔ x = (M⁻¹).val *ᵥ w i := fun x =>
      ⟨fun h => by rw [h, mulVec_mulVec, Units.inv_mul, one_mulVec],
       fun h => by rw [h, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
    simp_rw [hu2] at hstep
    rw [tsum_eq_single ((M⁻¹).val *ᵥ w i) (fun x hx => by simp only [hx, ↓reduceIte])] at hstep
    simpa using hstep.symm

/-- Sampling `msk ← simpleSetupPMF` and then applying a uniformly random `M ∈ ℳ(A)` produces the
exact same distribution as `simpleSetupPMF` (used in the proof of Lemma `thm:hybrid_indist`). -/
theorem simpleSetupPMF_bind_applyMatrix (N n t C : ℕ) (hn : 0 < n / 2) :
    (simpleSetupPMF N n t hn).bind
        (fun msk => (uniformStabilizerPMF msk.A).map (applyMatrix C msk)) =
      simpleSetupPMF N n t hn := by
  classical
  have : Nonempty (Fin (n / 2)) := ⟨⟨0, hn⟩⟩
  have hfixed : ∀ (A : SubspaceZ2 n) (hA : Module.finrank (ZMod 2) A = n / 2)
      (I J : Fin N → Fin t → Fin (n / 2)) (M : stabilizerGroup A),
      ((uniformVecTupleInSubspacePMF A (n / 2)).bind fun v =>
        (uniformVecTupleInSubspacePMF (orthComplement A) (n / 2)).bind fun w =>
          if hv : ∀ i, v i ∈ A then
            if hw : ∀ j, w j ∈ orthComplement A then
              PMF.pure (applyMatrix C ⟨A, hA, v, hv, w, hw, I, J⟩ M)
            else
              PMF.pure (applyMatrix C ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩ M)
          else
            PMF.pure (applyMatrix C ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
              fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩ M)) =
      ((uniformVecTupleInSubspacePMF A (n / 2)).bind fun v =>
        (uniformVecTupleInSubspacePMF (orthComplement A) (n / 2)).bind fun w =>
          if hv : ∀ i, v i ∈ A then
            if hw : ∀ j, w j ∈ orthComplement A then
              PMF.pure ⟨A, hA, v, hv, w, hw, I, J⟩
            else
              PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
          else
            PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
              fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩) := by
    intro A hA I J M
    have hM := mem_stabilizerGroup_iff_mapSubspace.mp M.2
    let SI : Finset (Fin (n / 2)) :=
      (Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)).biUnion
        (fun id => Finset.univ.image (I id))
    let SJ : Finset (Fin (n / 2)) :=
      (Finset.univ.filter (fun id : Fin N => N - C ≤ id.1)).biUnion
        (fun id => Finset.univ.image (J id))
    let fV : (Fin (n / 2) → Vec n) → (Fin (n / 2) → Vec n) :=
      fun v i => if i ∈ SI then v i else M.1.val *ᵥ v i
    let fW : (Fin (n / 2) → Vec n) → (Fin (n / 2) → Vec n) :=
      fun w j => if j ∈ SJ then w j else M.1.val *ᵥ w j
    have hfv := uniformVecTupleInSubspacePMF_map_cond A SI M.1 hM.1
    have hfw := uniformVecTupleInSubspacePMF_map_cond (orthComplement A) SJ M.1 hM.2
    conv_rhs => rw [← hfv]
    rw [PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun v hv_supp => ?_
    have hv : ∀ i, v i ∈ A := fun i =>
      mem_support_uniformInSubspacePMF.mp ((mem_support_pi_iff _ v).mp hv_supp i)
    have hfv_mem : ∀ i, fV v i ∈ A := fun i => by
      dsimp only [fV]; split_ifs
      · exact hv i
      · exact mulVec_mem_of_mem_stabilizerGroup M.2 (hv i)
    dsimp only [Function.comp_def]
    conv_rhs => rw [← hfw]
    rw [PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun w hw_supp => ?_
    have hw : ∀ j, w j ∈ orthComplement A := fun j =>
      mem_support_uniformInSubspacePMF.mp ((mem_support_pi_iff _ w).mp hw_supp j)
    have hfw_mem : ∀ j, fW w j ∈ orthComplement A := fun j => by
      dsimp only [fW]; split_ifs
      · exact hw j
      · exact mulVec_mem_orth_of_mem_stabilizerGroup M.2 (hw j)
    dsimp only [Function.comp_def]
    rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hw),
      dite_eq_left_of_eq_true (eq_true hfv_mem), dite_eq_left_of_eq_true (eq_true hfw_mem)]
    rfl
  unfold simpleSetupPMF
  rw [PMF.bind_bind]
  refine bind_congr_on_support _ _ _ fun A hA_supp => ?_
  have hA : Module.finrank (ZMod 2) A = n / 2 := by
    rw [uniformSubspacePMF, mem_support_uniformOfFinset_iff, mem_subspacesOfDim] at hA_supp
    exact hA_supp
  simp only [hA, ↓reduceDIte, PMF.bind_bind]
  refine bind_congr_on_support _ _ _ fun I _ => ?_
  refine bind_congr_on_support _ _ _ fun J _ => ?_
  have hcomm :
      ((uniformVecTupleInSubspacePMF A (n / 2)).bind fun v =>
        (uniformVecTupleInSubspacePMF (orthComplement A) (n / 2)).bind fun w =>
          (if hv : ∀ i, v i ∈ A then
            if hw : ∀ j, w j ∈ orthComplement A then
              PMF.pure ⟨A, hA, v, hv, w, hw, I, J⟩
            else
              PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
          else
            PMF.pure ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
              fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩).bind
          fun msk => (uniformStabilizerPMF msk.A).map (applyMatrix C msk)) =
      (uniformStabilizerPMF A).bind fun M =>
        (uniformVecTupleInSubspacePMF A (n / 2)).bind fun v =>
          (uniformVecTupleInSubspacePMF (orthComplement A) (n / 2)).bind fun w =>
            if hv : ∀ i, v i ∈ A then
              if hw : ∀ j, w j ∈ orthComplement A then
                PMF.pure (applyMatrix C ⟨A, hA, v, hv, w, hw, I, J⟩ M)
              else
                PMF.pure (applyMatrix C ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                  fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩ M)
            else
              PMF.pure (applyMatrix C ⟨A, hA, fun _ => 0, fun _ => A.zero_mem,
                fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩ M) := by
    have hinner : ∀ v w,
        (if hv : ∀ i, v i ∈ A then
          if hw : ∀ j, w j ∈ orthComplement A then
            PMF.pure (SimpleMSK.mk A hA v hv w hw I J)
          else
            PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
              (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)
        else
          PMF.pure (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
            (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J)).bind
          (fun msk => (uniformStabilizerPMF msk.A).map (applyMatrix C msk)) =
        (uniformStabilizerPMF A).bind fun M =>
          if hv : ∀ i, v i ∈ A then
            if hw : ∀ j, w j ∈ orthComplement A then
              PMF.pure (applyMatrix C (SimpleMSK.mk A hA v hv w hw I J) M)
            else
              PMF.pure (applyMatrix C (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
                (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J) M)
          else
            PMF.pure (applyMatrix C (SimpleMSK.mk A hA (fun _ => 0) (fun _ => A.zero_mem)
              (fun _ => 0) (fun _ => (orthComplement A).zero_mem) I J) M) := by
      intro v w
      split_ifs <;> simp [PMF.map, Function.comp_def]
    simp_rw [hinner]
    conv_lhs =>
      arg 2; ext v
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
  rw [hcomm]
  simp_rw [hfixed A hA I J]
  exact PMF.bind_const _ _

/-! ### Goodness definitions and counterexample to literal Lemma `f` -/

/-- Literal goodness predicate from Section 6 (`main.tex:770-776`): for every honest `id < N - C`,
`dim(V_adv ⊔ V_id) ≥ dim(V_adv) + t / 4` and `dim(W_adv ⊔ W_id) ≥ dim(W_adv) + t / 4`. -/
def IsGoodLiteral {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) : Prop :=
  ∀ id : Fin N, id.1 < N - C →
    4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
      4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id) ∧
    4 * Module.finrank (ZMod 2) (advSubspaceW C msk) + t ≤
      4 * Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id)

/-- Repaired goodness predicate: adds the isotropic-intersection bound
`dim(A ⊓ A⊥) ≤ t / 8` (written `8 * dim(A ⊓ A⊥) ≤ t`), which holds with probability
`1 - 2^{-Ω(t²)}` for a uniformly random half-dimensional subspace `A` and repairs Lemma `f`. -/
def IsGood {N n t : ℕ} (C : ℕ) (msk : SimpleMSK N n t) : Prop :=
  IsGoodLiteral C msk ∧
    8 * Module.finrank (ZMod 2) ↥(msk.A ⊓ orthComplement msk.A) ≤ t

theorem IsGood.literal {N n t C : ℕ} {msk : SimpleMSK N n t} (h : IsGood C msk) :
    IsGoodLiteral C msk := h.1

theorem IsGood.iso_le {N n t C : ℕ} {msk : SimpleMSK N n t} (h : IsGood C msk) :
    8 * Module.finrank (ZMod 2) ↥(msk.A ⊓ orthComplement msk.A) ≤ t := h.2

theorem IsGood.intro {N n t C : ℕ} {msk : SimpleMSK N n t}
    (h1 : IsGoodLiteral C msk)
    (h2 : 8 * Module.finrank (ZMod 2) ↥(msk.A ⊓ orthComplement msk.A) ≤ t) :
    IsGood C msk := ⟨h1, h2⟩

theorem IsGoodLiteral.dimV_ge {N n t C : ℕ} {msk : SimpleMSK N n t}
    (h : IsGoodLiteral C msk) {id : Fin N} (hid : id.1 < N - C) :
    4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
      4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id) :=
  (h id hid).1

theorem IsGoodLiteral.dimW_ge {N n t C : ℕ} {msk : SimpleMSK N n t}
    (h : IsGoodLiteral C msk) {id : Fin N} (hid : id.1 < N - C) :
    4 * Module.finrank (ZMod 2) (advSubspaceW C msk) + t ≤
      4 * Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id) :=
  (h id hid).2

theorem isGoodLiteral_iff {N n t C : ℕ} {msk : SimpleMSK N n t} :
    IsGoodLiteral C msk ↔
      ∀ id : Fin N, id.1 < N - C →
        4 * Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
          4 * Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id) ∧
        4 * Module.finrank (ZMod 2) (advSubspaceW C msk) + t ≤
          4 * Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id) := Iff.rfl

theorem isGood_iff {N n t C : ℕ} {msk : SimpleMSK N n t} :
    IsGood C msk ↔
      IsGoodLiteral C msk ∧
        8 * Module.finrank (ZMod 2) ↥(msk.A ⊓ orthComplement msk.A) ≤ t := Iff.rfl

/-- Basis vector `e_{2j} + e_{2j+1}` in `ℤ₂^{2m}` for `j < m - 1` (used in the Case-1
counterexample to literal Lemma `f`). -/
private def pairVec {m : ℕ} (j : Fin (m - 1)) : Vec (2 * m) :=
  fun i => if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 then 1 else 0

/-- The `(m - 1)`-dimensional isotropic subspace `span {e_{2j} + e_{2j+1} | j < m - 1}`. -/
private def counterIsoSubspace (m : ℕ) : SubspaceZ2 (2 * m) :=
  Submodule.span (ZMod 2) (Set.range (pairVec (m := m)))

/-- The `m`-dimensional subspace `I ⊔ span {e_{2m - 2}}` of `ℤ₂^{2m}` satisfying
`dim(A ⊓ A⊥) = m - 1` (when `m ≥ 1`). -/
private def counterSubspace (m : ℕ) (hm : 1 ≤ m) : SubspaceZ2 (2 * m) :=
  counterIsoSubspace m ⊔
    Submodule.span (ZMod 2) {Pi.single (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) (1 : ZMod 2)}

private theorem dotProduct_pairVec {m : ℕ} (j k : Fin (m - 1)) :
    dotProduct (pairVec j) (pairVec k) = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hjk : j = k
  · subst hjk
    rw [dotProduct]
    let i0 : Fin (2 * m) := ⟨2 * j.1, by omega⟩
    let i1 : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
    have hne : i0 ≠ i1 := by
      intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
    have hsum : ∑ i : Fin (2 * m), pairVec j i * pairVec j i =
        ∑ i ∈ ({i0, i1} : Finset (Fin (2 * m))), pairVec j i * pairVec j i := by
      symm
      refine Finset.sum_subset (subset_univ _) fun i _ hi => ?_
      have h0 : i.1 ≠ 2 * j.1 := fun h =>
        hi (by simp only [mem_insert, mem_singleton]; exact Or.inl (Fin.ext h))
      have h1 : i.1 ≠ 2 * j.1 + 1 := fun h =>
        hi (by simp only [mem_insert, mem_singleton]; exact Or.inr (Fin.ext h))
      simp [pairVec, h0, h1]
    rw [hsum, sum_pair hne]
    simp [pairVec, i0, i1, h11]
  · rw [dotProduct]
    refine sum_eq_zero fun i _ => ?_
    have hjne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    by_cases h1 : i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1
    · have h2 : ¬ (i.1 = 2 * k.1 ∨ i.1 = 2 * k.1 + 1) := by omega
      simp [pairVec, h1, h2]
    · simp [pairVec, h1]

private theorem pairVec_linearIndependent (m : ℕ) :
    LinearIndependent (ZMod 2) (pairVec (m := m)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congrFun hc ⟨2 * j.1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single j] at hval
  · simpa [pairVec] using hval
  · intro k _ hkj
    have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
    have hnot : ¬ (2 * j.1 = 2 * k.1 ∨ 2 * j.1 = 2 * k.1 + 1) := by omega
    simp only [pairVec, hnot, ↓reduceIte, mul_zero]
  · intro hj; exact absurd (mem_univ j) hj

private theorem pairVec_coord_last_two {m : ℕ} (hm : 1 ≤ m) (j : Fin (m - 1)) :
    pairVec j ⟨2 * m - 2, by omega⟩ = 0 ∧ pairVec j ⟨2 * m - 1, by omega⟩ = 0 := by
  have hj : j.1 < m - 1 := j.2
  constructor
  · have h : ¬ (2 * m - 2 = 2 * j.1 ∨ 2 * m - 2 = 2 * j.1 + 1) := by omega
    simp only [pairVec, h, ↓reduceIte]
  · have h : ¬ (2 * m - 1 = 2 * j.1 ∨ 2 * m - 1 = 2 * j.1 + 1) := by omega
    simp only [pairVec, h, ↓reduceIte]

private theorem counterIsoSubspace_le_orth {m : ℕ} (hm : 1 ≤ m) :
    counterIsoSubspace m ≤ orthComplement (counterSubspace m hm) := by
  rw [counterIsoSubspace, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  change pairVec j ∈ orthComplement (counterSubspace m hm)
  rw [mem_orthComplement_iff]
  intro a ha
  rw [counterSubspace, Submodule.mem_sup] at ha
  rcases ha with ⟨u, hu, v, hv, rfl⟩
  rw [dotProduct_add]
  have hu0 : dotProduct (pairVec j) u = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩; exact dotProduct_pairVec j k
    · exact dotProduct_zero _
    · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
    · intro c x _ hx; rw [dotProduct_smul, hx, smul_eq_mul, mul_zero]
  have hv0 : dotProduct (pairVec j) v = 0 := by
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    rw [dotProduct_smul, dotProduct_single, (pairVec_coord_last_two hm j).1]
    simp
  rw [hu0, hv0, add_zero]

/-- **Case-1 counterexample to literal Lemma `f` (`main.tex:812-820`)**:
under the paper's literal `IsGoodLiteral` definition (`main.tex:770-776`), whenever `n = 2m` is even
and `2 * t + 1 ≤ m` (which holds across the paper's asymptotic regime `t = Θ(√n)` for all large
`n`), there exists a master secret key `msk` satisfying `IsGoodLiteral C msk`, an honest user
`id < N - C`, and a vector `x ∉ msk.A` such that for EVERY matrix `M ∈ ℳ(msk.A)`,
`x ∈ (W'_id)⊥`. Consequently `P_{M ∈_R ℳ(A)}(x ∈ (W'_id)⊥) = 1`, refuting `2^{-Ω(√n)}`. -/
theorem lemma_f_literal_counterexample {N m t C : ℕ}
    (hC : C < N) (hm : 2 * t + 1 ≤ m) :
    ∃ (msk : SimpleMSK N (2 * m) t) (id : Fin N) (x : Vec (2 * m)),
      id.1 < N - C ∧
      IsGoodLiteral C msk ∧
      x ∉ msk.A ∧
      (∀ M : stabilizerGroup msk.A,
        x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) id)) ∧
      ((uniformStabilizerPMF msk.A).toOuterMeasure
        {M : stabilizerGroup msk.A |
          x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) id)}).toReal = 1 := by
  have hm1 : 1 ≤ m := by omega
  let A := counterSubspace m hm1
  have hfinI : Module.finrank (ZMod 2) (counterIsoSubspace m) = m - 1 := by
    rw [counterIsoSubspace, finrank_span_eq_card (pairVec_linearIndependent m), Fintype.card_fin]
  let eLast : Vec (2 * m) := Pi.single (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) (1 : ZMod 2)
  have heLast_not_mem : eLast ∉ counterIsoSubspace m := by
    intro hmem
    have hcoord0 : ∀ u ∈ counterIsoSubspace m, u ⟨2 * m - 2, by omega⟩ = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩; exact (pairVec_coord_last_two hm1 j).1
      · rfl
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have h1 := hcoord0 eLast hmem
    have h2 : eLast ⟨2 * m - 2, by omega⟩ = 1 := by simp [eLast]
    rw [h2] at h1
    exact one_ne_zero h1
  have hfinA : Module.finrank (ZMod 2) A = 2 * m / 2 := by
    have hinf : counterIsoSubspace m ⊓ Submodule.span (ZMod 2) {eLast} = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu.2 with ⟨c, rfl⟩
      have hz2 : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hz2 with rfl | rfl
      · simp
      · simp only [one_smul] at hu
        exact absurd hu.1 heLast_not_mem
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (counterIsoSubspace m) (Submodule.span (ZMod 2) {eLast})
    rw [hinf, finrank_bot, add_zero, hfinI] at hsup
    have hene : eLast ≠ 0 := by
      intro h
      have := congrFun h ⟨2 * m - 2, by omega⟩
      simp [eLast] at this
    have hspan1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {eLast}) = 1 :=
      finrank_span_singleton hene
    rw [hspan1] at hsup
    change Module.finrank (ZMod 2) ↥(counterIsoSubspace m ⊔ Submodule.span (ZMod 2) {eLast}) = _
    omega
  have hI_le_A : counterIsoSubspace m ≤ A := le_sup_left
  have hI_le_Ap : counterIsoSubspace m ≤ orthComplement A := counterIsoSubspace_le_orth hm1
  have hhalf : 2 * m / 2 = m := by omega
  let vecFn : Fin (2 * m / 2) → Vec (2 * m) := fun i =>
    if h : i.1 < m - 1 then pairVec ⟨i.1, h⟩ else 0
  have hvec_mem_I : ∀ i, vecFn i ∈ counterIsoSubspace m := fun i => by
    dsimp only [vecFn]
    split_ifs with h
    · exact Submodule.subset_span ⟨⟨i.1, h⟩, rfl⟩
    · exact (counterIsoSubspace m).zero_mem
  let idxFn : Fin N → Fin t → Fin (2 * m / 2) := fun id r =>
    if N - C ≤ id.1 then ⟨r.1, by omega⟩ else ⟨t + r.1, by omega⟩
  let msk : SimpleMSK N (2 * m) t :=
    { A := A
      hA := hfinA
      v := vecFn
      hv := fun i => hI_le_A (hvec_mem_I i)
      w := vecFn
      hw := fun j => hI_le_Ap (hvec_mem_I j)
      I := idxFn
      J := idxFn }
  let x : Vec (2 * m) := Pi.single (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) (1 : ZMod 2)
  have hx_not_A : x ∉ msk.A := by
    intro hxA
    have hcoord : ∀ u ∈ A, u ⟨2 * m - 1, by omega⟩ = 0 := by
      intro u hu
      rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
      have ha0 : a ⟨2 * m - 1, by omega⟩ = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨j, rfl⟩; exact (pairVec_coord_last_two hm1 j).2
        · rfl
        · intro u₁ u₂ _ _ h₁ h₂; simp [h₁, h₂]
        · intro c u₁ _ h₁; simp [h₁]
      have hb0 : b ⟨2 * m - 1, by omega⟩ = 0 := by
        rcases Submodule.mem_span_singleton.mp hb with ⟨c, rfl⟩
        have hne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 2, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [Pi.single_eq_of_ne hne]
      simp [ha0, hb0]
    have h1 := hcoord x hxA
    have h2 : x ⟨2 * m - 1, by omega⟩ = 1 := by simp [x]
    rw [h2] at h1
    exact one_ne_zero h1
  have hx_in_Ap : x ∈ orthComplement msk.A := by
    rw [mem_orthComplement_iff]
    intro a ha
    rw [dotProduct_comm, dotProduct_single]
    have hcoord : a ⟨2 * m - 1, by omega⟩ = 0 := by
      rcases Submodule.mem_sup.mp ha with ⟨u, hu, b, hb, rfl⟩
      have hu0 : u ⟨2 * m - 1, by omega⟩ = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨j, rfl⟩; exact (pairVec_coord_last_two hm1 j).2
        · rfl
        · intro u₁ u₂ _ _ h₁ h₂; simp [h₁, h₂]
        · intro c u₁ _ h₁; simp [h₁]
      have hb0 : b ⟨2 * m - 1, by omega⟩ = 0 := by
        rcases Submodule.mem_span_singleton.mp hb with ⟨c, rfl⟩
        have hne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 2, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [Pi.single_eq_of_ne hne]
      simp [hu0, hb0]
    simp [hcoord]
  have hgood : IsGoodLiteral C msk := by
    intro id hid
    have hsame : advSubspaceV C msk = advSubspaceW C msk ∧
        userSubspaceV msk id = userSubspaceW msk id :=
      ⟨rfl, rfl⟩
    have hdim_step :
        Module.finrank (ZMod 2) (advSubspaceV C msk) + t ≤
          Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id) := by
      have hVadv_le : advSubspaceV C msk ≤
          Submodule.span (ZMod 2)
            (Set.range (fun r : Fin t => pairVec (m := m) ⟨r.1, by omega⟩)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.mem_coe, advIdxI, mem_biUnion, mem_filter, mem_univ, true_and,
          userIdxI, mem_image] at hi
        rcases hi with ⟨id', hid', r, _, rfl⟩
        have hidx : idxFn id' r = ⟨r.1, by omega⟩ := by simp only [idxFn, hid', ↓reduceIte]
        change vecFn (idxFn id' r) ∈ _
        rw [hidx]
        have hlt : r.1 < m - 1 := by omega
        change (if h : r.1 < m - 1 then pairVec ⟨r.1, h⟩ else 0) ∈ _
        simp only [hlt, ↓reduceDIte]
        exact Submodule.subset_span ⟨r, rfl⟩
      have hVid_eq : userSubspaceV msk id =
          Submodule.span (ZMod 2)
            (Set.range (fun r : Fin t => pairVec (m := m) ⟨t + r.1, by omega⟩)) := by
        unfold userSubspaceV
        congr 1
        ext y
        simp only [Set.mem_image, Finset.mem_coe, userIdxI, mem_image, mem_univ, true_and,
          Set.mem_range]
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
          refine ⟨r, ?_⟩
          have hnot : ¬ (N - C ≤ id.1) := by omega
          have hidx : idxFn id r = ⟨t + r.1, by omega⟩ := by simp only [idxFn, hnot, ↓reduceIte]
          symm
          change vecFn (idxFn id r) = _
          rw [hidx]
          have hlt : t + r.1 < m - 1 := by omega
          simp [vecFn, hlt]
        · rintro ⟨r, rfl⟩
          have hnot : ¬ (N - C ≤ id.1) := by omega
          refine ⟨idxFn id r, ⟨r, rfl⟩, ?_⟩
          have hidx : idxFn id r = ⟨t + r.1, by omega⟩ := by simp only [idxFn, hnot, ↓reduceIte]
          change vecFn (idxFn id r) = _
          rw [hidx]
          have hlt : t + r.1 < m - 1 := by omega
          simp [vecFn, hlt]
      have hdisj : advSubspaceV C msk ⊓ userSubspaceV msk id = ⊥ := by
        rw [eq_bot_iff]
        intro u hu
        have hu1 := hVadv_le hu.1
        have hu2 : u ∈ Submodule.span (ZMod 2)
            (Set.range (fun r : Fin t => pairVec (m := m) ⟨t + r.1, by omega⟩)) :=
          hVid_eq ▸ hu.2
        rw [Submodule.mem_span_range_iff_exists_fun] at hu1 hu2
        rcases hu1 with ⟨c₁, hc₁⟩
        rcases hu2 with ⟨c₂, hc₂⟩
        let d : Fin (m - 1) → ZMod 2 := fun j =>
          if h1 : j.1 < t then c₁ ⟨j.1, h1⟩
          else if h2 : j.1 < 2 * t then c₂ ⟨j.1 - t, by omega⟩
          else 0
        have hd0 : ∑ j : Fin (m - 1), d j • pairVec j = 0 := by
          have hsplit : ∑ j : Fin (m - 1), d j • pairVec j =
              (∑ r : Fin t, c₁ r • pairVec ⟨r.1, by omega⟩) +
              (∑ r : Fin t, c₂ r • pairVec ⟨t + r.1, by omega⟩) := by
            let s1 : Finset (Fin (m - 1)) := Finset.univ.filter (fun j => j.1 < t)
            let s2 : Finset (Fin (m - 1)) := Finset.univ.filter (fun j => t ≤ j.1 ∧ j.1 < 2 * t)
            have hdis : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega
            have hsub : ∑ j : Fin (m - 1), d j • pairVec j =
                ∑ j ∈ s1 ∪ s2, d j • pairVec j := by
              symm
              refine Finset.sum_subset (subset_univ _) fun j _ hj => ?_
              simp only [mem_union, s1, s2, mem_filter, mem_univ, true_and] at hj
              have h1 : ¬ (j.1 < t) := fun h => hj (Or.inl h)
              have h2 : ¬ (j.1 < 2 * t) := fun h => hj (Or.inr ⟨Nat.le_of_not_lt h1, h⟩)
              simp [d, h1, h2]
            rw [hsub, sum_union hdis]
            congr 1
            · refine Finset.sum_bij (fun j hj => ⟨j.1, (mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)
              · intro r _; exact ⟨⟨r.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, r.2⟩, rfl⟩
              · intro j hj
                have hlt : j.1 < t := (mem_filter.mp hj).2
                simp [d, hlt]
            · refine Finset.sum_bij (fun j hj => ⟨j.1 - t, by have := (mem_filter.mp hj).2; omega⟩)
                ?_ ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro j₁ hj₁ j₂ hj₂ h
                have h1 := (mem_filter.mp hj₁).2
                have h2 := (mem_filter.mp hj₂).2
                have hv := congrArg (Fin.val : Fin t → ℕ) h
                dsimp only at hv
                exact Fin.ext (by omega)
              · intro r _
                refine ⟨⟨t + r.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
                  Fin.ext (by simp)⟩
                · dsimp only; omega
                · dsimp only; omega
              · intro j hj
                have h12 := (mem_filter.mp hj).2
                have hnot : ¬ (j.1 < t) := by omega
                have hlt : j.1 < 2 * t := h12.2
                have heq : (⟨t + (j.1 - t), by omega⟩ : Fin (m - 1)) = j :=
                  Fin.ext (by dsimp only; omega)
                simp [d, hnot, hlt, heq]
          rw [hsplit, hc₁, hc₂]
          ext i
          exact CharTwo.add_self_eq_zero (u i)
        have hlin := Fintype.linearIndependent_iff.mp (pairVec_linearIndependent m) d hd0
        have hc1_zero : ∀ r : Fin t, c₁ r = 0 := fun r => by
          have := hlin ⟨r.1, by omega⟩
          simpa [d, r.2] using this
        rw [← hc₁]
        simp [hc1_zero]
      have hdim_Vid : Module.finrank (ZMod 2) (userSubspaceV msk id) = t := by
        rw [hVid_eq]
        have hli : LinearIndependent (ZMod 2)
            (fun r : Fin t => pairVec (m := m) ⟨t + r.1, by omega⟩) :=
          (pairVec_linearIndependent m).comp (fun r : Fin t => ⟨t + r.1, by omega⟩)
            (fun r₁ r₂ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (advSubspaceV C msk) (userSubspaceV msk id)
      rw [hdisj, finrank_bot, add_zero, hdim_Vid] at hmod
      omega
    exact ⟨by omega, by rw [← hsame.1, ← hsame.2]; omega⟩
  have hmem_all : ∀ M : stabilizerGroup msk.A,
      x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) ⟨0, by omega⟩) := by
    intro M
    have hW_le_A : userSubspaceW (applyMatrix C msk M) ⟨0, by omega⟩ ≤ msk.A := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, _, rfl⟩
      simp only [applyMatrix]
      split_ifs
      · exact hI_le_A (hvec_mem_I j)
      · exact mulVec_mem_of_mem_stabilizerGroup M.2 (hI_le_A (hvec_mem_I j))
    exact orthComplement_antitone hW_le_A hx_in_Ap
  refine ⟨msk, ⟨0, by omega⟩, x, by change 0 < N - C; omega, hgood, hx_not_A, hmem_all, ?_⟩
  have huniv : {M : stabilizerGroup msk.A |
      x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) ⟨0, by omega⟩)} = Set.univ := by
    ext M
    exact ⟨fun _ => trivial, fun _ => hmem_all M⟩
  rw [huniv, PMF.toOuterMeasure_apply]
  simp [PMF.tsum_coe]


end Papers.arxiv_2110_09733
