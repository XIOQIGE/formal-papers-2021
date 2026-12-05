module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, James Dixon, "The equivalence
   of linear codes implies semi-linear equivalence", arXiv:2107.07912 (v1),
   https://arxiv.org/abs/2107.07912. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2107_07912.SemilinearEquivalence

import Mathlib.Tactic.FinCases

/-!
# Decomposable 4-Dimensional Counterexample and Refutation of Theorem 1

This module formalizes the $4$-dimensional decomposable counterexample over
$\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$ showing that the literal unconditional statement of
Theorem 1 (`\label{mainthm}`, `main.tex`, lines 98–100 and
247–319) fails for decomposable linear codes of dimension $k \ge 4$ over non-prime finite fields,
together with formal refutations (`not_mainthm`, `not_mainthm_of_two_le_minDist`) and a
standing-hypothesis non-vacuity witness (`nonvacuity_mainthm`).

See `SemilinearEquivalence.lean` for the sharp connected-heavy-column theorems and unconditional
specializations ($k \le 3$, MDS codes, prime fields, full nonzero parity support), and
`Papers/arxiv_2107_07912/README.md` (`## Formalization Notes`, `## Refuted Key Results`).

## Main declarations

* `Papers.arxiv_2107_07912.ringEquivWordEquiv`,
  `Papers.arxiv_2107_07912.generatedBy_map_ringEquiv`,
  `Papers.arxiv_2107_07912.col_map_ringEquiv_ne_zero`,
  `Papers.arxiv_2107_07912.finrank_map_ringEquiv`,
  `Papers.arxiv_2107_07912.hammingMinDist_map_ringEquiv`,
  `Papers.arxiv_2107_07912.ringEquiv_map_isCodeEquivalent`,
  `Papers.arxiv_2107_07912.ringEquiv_map_isSemilinearEquivalent`: general transport of linear
  codes, generator matrices, dimension, minimum Hamming distance, code equivalence, and
  semilinear equivalence along a field isomorphism `e : K ≃+* L`.
* `Papers.arxiv_2107_07912.DecompCoord`, `Papers.arxiv_2107_07912.blockGenA`,
  `Papers.arxiv_2107_07912.blockGenB`, `Papers.arxiv_2107_07912.decompGenMatrixA`,
  `Papers.arxiv_2107_07912.decompGenMatrixB`, `Papers.arxiv_2107_07912.decompCodeA`,
  `Papers.arxiv_2107_07912.decompCodeB`: explicit $4$-dimensional decomposable linear codes of
  length $36$ over `GaloisField 2 2` with no zero columns and minimum distance at least $2$.
* `Papers.arxiv_2107_07912.finrank_decompCodeA`,
  `Papers.arxiv_2107_07912.two_le_hammingMinDist_decompCodeA`,
  `Papers.arxiv_2107_07912.isCodeEquivalent_decompCodeA_decompCodeB`,
  `Papers.arxiv_2107_07912.not_isSemilinearEquivalent_decompCodeA_decompCodeB`,
  `Papers.arxiv_2107_07912.exists_counterexample_mainthm_decomposable`: verification that
  `decompCodeA` and `decompCodeB` are $4$-dimensional, have minimum distance $\ge 2$ and no zero
  columns, and are equivalent as codes yet not semilinearly equivalent.
* `Papers.arxiv_2107_07912.not_mainthm`,
  `Papers.arxiv_2107_07912.not_mainthm_of_two_le_minDist`,
  `nonvacuity_mainthm`: formal Case-2 refutations of Theorem 1 and a standing-hypothesis
  non-vacuity witness.
-/

public section

open Function Matrix TauCeti

namespace Papers.arxiv_2107_07912

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Transport of linear codes and equivalences along a field isomorphism -/

section RingEquivTransport

variable {ι K L : Type*} [Field K] [Field L]

/-- Coordinatewise semilinear equivalence `(ι → K) ≃ₛₗ[(e : K →+* L)] (ι → L)` induced by a
ring isomorphism `e : K ≃+* L`. -/
def ringEquivWordEquiv (ι : Type*) (e : K ≃+* L) : (ι → K) ≃ₛₗ[(e : K →+* L)] (ι → L) where
  toFun x i := e (x i)
  invFun y i := e.symm (y i)
  left_inv x := by ext i; exact e.symm_apply_apply (x i)
  right_inv y := by ext i; exact e.apply_symm_apply (y i)
  map_add' x y := by ext i; exact map_add e (x i) (y i)
  map_smul' c x := by ext i; exact map_mul e c (x i)

/-- Pointwise evaluation of `ringEquivWordEquiv`. -/
@[simp, grind =]
theorem ringEquivWordEquiv_apply (e : K ≃+* L) (x : ι → K) (i : ι) :
    ringEquivWordEquiv ι e x i = e (x i) := by rfl

/-- Pointwise evaluation of `(ringEquivWordEquiv ι e).symm`. -/
@[simp, grind =]
theorem ringEquivWordEquiv_symm_apply (e : K ≃+* L) (y : ι → L) (i : ι) :
    (ringEquivWordEquiv ι e).symm y i = e.symm (y i) := by rfl

/-- Membership in the image of a linear code `C` under `ringEquivWordEquiv ι e`. -/
theorem mem_map_ringEquivWordEquiv_iff (e : K ≃+* L) (C : LinearCode K ι) (y : ι → L) :
    y ∈ C.map (ringEquivWordEquiv ι e).toLinearMap ↔ (ringEquivWordEquiv ι e).symm y ∈ C := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hy
    exact ⟨(ringEquivWordEquiv ι e).symm y, hy, (ringEquivWordEquiv ι e).apply_symm_apply y⟩

private lemma map_ringEquivWordEquiv_symm (e : K ≃+* L) (C : LinearCode K ι) :
    (C.map (ringEquivWordEquiv ι e).toLinearMap).map
      (ringEquivWordEquiv ι e.symm).toLinearMap = C := by
  ext x
  rw [mem_map_ringEquivWordEquiv_iff, mem_map_ringEquivWordEquiv_iff]
  have hx : (ringEquivWordEquiv ι e).symm ((ringEquivWordEquiv ι e.symm).symm x) = x := by
    ext i
    rw [ringEquivWordEquiv_symm_apply, ringEquivWordEquiv_symm_apply, RingEquiv.symm_symm,
      e.symm_apply_apply]
  rw [hx]

/-- Mapping a generator matrix `G` entrywise by `e : K ≃+* L` transports `G.generatedBy` via
`ringEquivWordEquiv ι e`. -/
theorem generatedBy_map_ringEquiv {ρ : Type*} [Fintype ρ] (e : K ≃+* L) (G : Matrix ρ ι K) :
    (G.map e).generatedBy = G.generatedBy.map (ringEquivWordEquiv ι e).toLinearMap := by
  ext y
  rw [mem_map_ringEquivWordEquiv_iff, Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨fun r ↦ e.symm (b r), ?_⟩
    ext i; simp [Matrix.vecMul_apply, dotProduct, map_sum, map_mul]
  · rintro ⟨a, ha⟩
    refine ⟨fun r ↦ e (a r), ?_⟩
    ext i
    simpa [Matrix.vecMul_apply, dotProduct, map_sum, map_mul] using congrArg e (congrFun ha i)

/-- Mapping a matrix `G` entrywise by `e : K ≃+* L` preserves nonvanishing of every column. -/
theorem col_map_ringEquiv_ne_zero {ρ : Type*} (e : K ≃+* L) (G : Matrix ρ ι K) (i : ι) :
    (G.map e).col i ≠ 0 ↔ G.col i ≠ 0 := by
  simp only [ne_eq, funext_iff, Matrix.col_apply, Matrix.map_apply, Pi.zero_apply,
    map_eq_zero_iff e e.injective]

/-- Transporting a linear code `C : LinearCode K ι` along `e : K ≃+* L` preserves its dimension
`Module.finrank`. -/
theorem finrank_map_ringEquiv [Finite ι] (e : K ≃+* L) (C : LinearCode K ι) :
    Module.finrank L (C.map (ringEquivWordEquiv ι e).toLinearMap) = Module.finrank K C := by
  classical
  let φ := ringEquivWordEquiv ι e
  let b := Module.finBasis K C
  let b' : Fin (Module.finrank K C) → C.map φ.toLinearMap :=
    fun j ↦ ⟨φ (b j), Submodule.mem_map_of_mem (b j).2⟩
  have hli : LinearIndependent L b' := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have hsum : ∑ i ∈ s, e.symm (c i) • b i = 0 := by
      apply Subtype.ext; ext k
      have hk := congrArg (fun z : C.map φ.toLinearMap ↦ e.symm ((z : ι → L) k)) hc
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, Submodule.coe_sum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b', φ,
        ringEquivWordEquiv_apply, map_sum, map_mul, e.symm_apply_apply] at hk
      simpa [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hk
    exact e.symm.injective (by
      simpa using linearIndependent_iff'.mp b.linearIndependent s (fun i ↦ e.symm (c i)) hsum j hj)
  have hspan : ⊤ ≤ Submodule.span L (Set.range b') := by
    rintro ⟨y, hy⟩ _
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hy_eq : (⟨_, hy⟩ : C.map φ.toLinearMap) =
        ∑ j : Fin (Module.finrank K C), e (b.repr ⟨x, hx⟩ j) • b' j := by
      apply Subtype.ext; ext k
      have hk := congrArg (fun z : C ↦ e ((z : ι → K) k)) (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum, map_mul] at hk
      simpa [b', φ, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hk.symm
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Fintype.card_fin]

/-- Transporting a linear code `C : LinearCode K ι` along `e : K ≃+* L` preserves its minimum
Hamming distance `Set.hammingMinDist`. -/
theorem hammingMinDist_map_ringEquiv [Fintype ι] [DecidableEq K] [DecidableEq L]
    (e : K ≃+* L) (C : LinearCode K ι) :
    ((C.map (ringEquivWordEquiv ι e).toLinearMap : LinearCode L ι) : Set (ι → L)).hammingMinDist =
      (C : Set (ι → K)).hammingMinDist := by
  rw [Submodule.map_coe]
  exact Set.hammingMinDist_image (ringEquivWordEquiv ι e) fun x _ y _ _ ↦
    hammingDist_comp (fun _ ↦ e) (fun _ ↦ e.injective)

/-- Transporting a linear code `C : LinearCode K ι` along `e : K ≃+* L` preserves non-triviality
`C ≠ ⊥`. -/
theorem map_ringEquiv_ne_bot_iff (e : K ≃+* L) (C : LinearCode K ι) :
    C.map (ringEquivWordEquiv ι e).toLinearMap ≠ ⊥ ↔ C ≠ ⊥ := by
  simp only [Submodule.ne_bot_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hx0⟩; exact ⟨x, hx, fun h ↦ hx0 (by simp [h])⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨ringEquivWordEquiv ι e x, ⟨x, hx, rfl⟩,
      fun h ↦ hx0 ((ringEquivWordEquiv ι e).injective (by simpa using h))⟩

private lemma ringEquiv_map_isCodeEquivalent_mp (e : K ≃+* L) (A B : LinearCode K ι)
    (hce : IsCodeEquivalent (A : Set (ι → K)) (B : Set (ι → K))) :
    IsCodeEquivalent
      ((A.map (ringEquivWordEquiv ι e).toLinearMap : LinearCode L ι) : Set (ι → L))
      ((B.map (ringEquivWordEquiv ι e).toLinearMap : LinearCode L ι) : Set (ι → L)) := by
  rcases isCodeEquivalent_iff.mp hce with ⟨α, σ, hα⟩
  let σ' : ι → Equiv.Perm L := fun i ↦ (e.symm.toEquiv.trans (σ i)).trans e.toEquiv
  rw [isCodeEquivalent_iff]
  refine ⟨α, σ', ?_⟩
  rw [Submodule.map_coe, Submodule.map_coe]
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxB : codeEquivMap α σ x ∈ (B : Set (ι → K)) := by
      rw [← hα]; exact Set.mem_image_of_mem _ hx
    exact ⟨codeEquivMap α σ x, hxB, funext fun i ↦ by simp [σ']⟩
  · rintro ⟨y, hyB, rfl⟩
    have hyA : y ∈ codeEquivMap α σ '' (A : Set (ι → K)) := by rwa [hα]
    rcases hyA with ⟨x, hxA, rfl⟩
    exact ⟨ringEquivWordEquiv ι e x, ⟨x, hxA, rfl⟩, funext fun i ↦ by simp [σ']⟩

/-- Transporting linear codes `A, B : LinearCode K ι` along `e : K ≃+* L` preserves general code
equivalence `IsCodeEquivalent`. -/
theorem ringEquiv_map_isCodeEquivalent (e : K ≃+* L) (A B : LinearCode K ι) :
    IsCodeEquivalent
        ((A.map (ringEquivWordEquiv ι e).toLinearMap : LinearCode L ι) : Set (ι → L))
        ((B.map (ringEquivWordEquiv ι e).toLinearMap : LinearCode L ι) : Set (ι → L)) ↔
      IsCodeEquivalent (A : Set (ι → K)) (B : Set (ι → K)) := by
  refine ⟨fun hce ↦ ?_, ringEquiv_map_isCodeEquivalent_mp e A B⟩
  have h := ringEquiv_map_isCodeEquivalent_mp e.symm _ _ hce
  rwa [map_ringEquivWordEquiv_symm, map_ringEquivWordEquiv_symm] at h

private lemma ringEquiv_map_isSemilinearEquivalent_mp (e : K ≃+* L) (A B : LinearCode K ι)
    (hsemi : IsSemilinearEquivalent A B) :
    IsSemilinearEquivalent
      (A.map (ringEquivWordEquiv ι e).toLinearMap)
      (B.map (ringEquivWordEquiv ι e).toLinearMap) := by
  rcases isSemilinearEquivalent_iff.mp hsemi with ⟨β, u, π, hmap⟩
  let β' : L ≃+* L := (e.symm.trans β).trans e
  let u' : ι → Lˣ := fun i ↦ Units.map e.toMonoidHom (u i)
  rw [isSemilinearEquivalent_iff]
  refine ⟨β', u', π, ?_⟩
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : semilinearMonomialEquiv u π β x ∈ B :=
      hmap ▸ Submodule.mem_map_of_mem hx
    refine ⟨semilinearMonomialEquiv u π β x, hx', funext fun j ↦ ?_⟩
    rw [semilinearMonomialEquiv_apply]; simp [β', u', map_mul]
  · rintro ⟨y, hyB, rfl⟩
    rw [← hmap, Submodule.mem_map] at hyB
    rcases hyB with ⟨x, hxA, rfl⟩
    refine ⟨ringEquivWordEquiv ι e x, ⟨x, hxA, rfl⟩, funext fun j ↦ ?_⟩
    rw [semilinearMonomialEquiv_apply]; simp [β', u', map_mul]

/-- Transporting linear codes `A, B : LinearCode K ι` along `e : K ≃+* L` preserves semilinear
equivalence `TauCeti.IsSemilinearEquivalent`. -/
theorem ringEquiv_map_isSemilinearEquivalent (e : K ≃+* L) (A B : LinearCode K ι) :
    IsSemilinearEquivalent
        (A.map (ringEquivWordEquiv ι e).toLinearMap)
        (B.map (ringEquivWordEquiv ι e).toLinearMap) ↔
      IsSemilinearEquivalent A B := by
  refine ⟨fun hsemi ↦ ?_, ringEquiv_map_isSemilinearEquivalent_mp e A B⟩
  have h := ringEquiv_map_isSemilinearEquivalent_mp e.symm _ _ hsemi
  rwa [map_ringEquivWordEquiv_symm, map_ringEquivWordEquiv_symm] at h

end RingEquivTransport

/-! ### Counterexample for decomposable linear codes of dimension $k = 4$ over $\mathbb{F}_4$ -/

/-- Coordinate index type $\Sigma_{m \in \mathrm{Fin}\ 8}\ \mathrm{Fin}(m + 1)$ of total block
length $\sum_{m=0}^7 (m + 1) = 36$, partitioned into $8$ projective-column fibers of distinct
cardinalities $1, 2, \ldots, 8$. -/
abbrev DecompCoord : Type :=
  Σ m : Fin 8, Fin (m.val + 1)

section CounterexampleMainThmDecomposable

private inductive F4 : Type | zero | one | omega | omegaSq

private instance : DecidableEq F4
  | .zero, .zero | .one, .one | .omega, .omega | .omegaSq, .omegaSq => isTrue rfl
  | .zero, .one | .zero, .omega | .zero, .omegaSq
  | .one, .zero | .one, .omega | .one, .omegaSq
  | .omega, .zero | .omega, .one | .omega, .omegaSq
  | .omegaSq, .zero | .omegaSq, .one | .omegaSq, .omega => isFalse (fun h ↦ F4.noConfusion h)

private instance : Fintype F4 := ⟨{.zero, .one, .omega, .omegaSq}, fun x ↦ by cases x <;> decide⟩

private def f4Add : F4 → F4 → F4
  | .zero, x | x, .zero => x
  | .one, .one | .omega, .omega | .omegaSq, .omegaSq => .zero
  | .one, .omega | .omega, .one => .omegaSq
  | .one, .omegaSq | .omegaSq, .one => .omega
  | .omega, .omegaSq | .omegaSq, .omega => .one

private def f4Mul : F4 → F4 → F4
  | .zero, _ | _, .zero => .zero
  | .one, x | x, .one => x
  | .omega, .omega => .omegaSq
  | .omega, .omegaSq | .omegaSq, .omega => .one
  | .omegaSq, .omegaSq => .omega

private def f4Inv : F4 → F4
  | .zero => .zero | .one => .one | .omega => .omegaSq | .omegaSq => .omega

private instance : Zero F4 := ⟨.zero⟩
private instance : One F4 := ⟨.one⟩
private instance : Add F4 := ⟨f4Add⟩
private instance : Neg F4 := ⟨id⟩
private instance : Sub F4 := ⟨f4Add⟩
private instance : Mul F4 := ⟨f4Mul⟩
private instance : Inv F4 := ⟨f4Inv⟩

private instance : CommRing F4 :=
  { add := f4Add, add_assoc := by decide, zero := .zero, zero_add := by decide,
    add_zero := by decide, nsmul := nsmulRec, neg := id, sub := f4Add,
    sub_eq_add_neg := by decide, zsmul := zsmulRec, neg_add_cancel := by decide,
    add_comm := by decide, mul := f4Mul, left_distrib := by decide, right_distrib := by decide,
    zero_mul := by decide, mul_zero := by decide, mul_assoc := by decide, one := .one,
    one_mul := by decide, mul_one := by decide, mul_comm := by decide }

private instance : Field F4 :=
  { inv := f4Inv, exists_pair_ne := ⟨.zero, .one, by decide⟩, mul_inv_cancel := by decide,
    inv_zero := rfl, nnqsmul := _, qsmul := _ }

private def f4Frob : F4 ≃+* F4 where
  toFun | .zero => .zero | .one => .one | .omega => .omegaSq | .omegaSq => .omega
  invFun | .zero => .zero | .one => .one | .omega => .omegaSq | .omegaSq => .omega
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_mul' := by decide
  map_add' := by decide

private def blockGenA_F4 : Matrix (Fin 4) (Fin 8) F4 :=
  !![.one, .zero, .one, .one, .zero, .zero, .zero, .zero;
     .zero, .one, .one, .omega, .zero, .zero, .zero, .zero;
     .zero, .zero, .zero, .zero, .one, .zero, .one, .one;
     .zero, .zero, .zero, .zero, .zero, .one, .one, .omega]

private def blockGenB_F4 : Matrix (Fin 4) (Fin 8) F4 :=
  !![.one, .zero, .one, .one, .zero, .zero, .zero, .zero;
     .zero, .one, .one, .omega, .zero, .zero, .zero, .zero;
     .zero, .zero, .zero, .zero, .one, .zero, .one, .one;
     .zero, .zero, .zero, .zero, .zero, .one, .one, .omegaSq]

private def decompGenMatrixA_F4 : Matrix (Fin 4) DecompCoord F4 :=
  Matrix.of fun j p ↦ blockGenA_F4 j p.1

private def decompGenMatrixB_F4 : Matrix (Fin 4) DecompCoord F4 :=
  Matrix.of fun j p ↦ blockGenB_F4 j p.1

private def decompCodeA_F4 : LinearCode F4 DecompCoord := decompGenMatrixA_F4.generatedBy
private def decompCodeB_F4 : LinearCode F4 DecompCoord := decompGenMatrixB_F4.generatedBy

private def decompPerms_F4 (p : DecompCoord) : Equiv.Perm F4 :=
  if p.1.val < 4 then Equiv.refl F4 else f4Frob.toEquiv

private def msgFrobSecondSummand (a : Fin 4 → F4) (j : Fin 4) : F4 :=
  if j.val < 2 then a j else f4Frob (a j)

private lemma decompPerms_blockGenA_F4_eq (a : Fin 4 → F4) (m : Fin 8) :
    (if m.val < 4 then Equiv.refl F4 else f4Frob.toEquiv) ((a ᵥ* blockGenA_F4) m) =
      (msgFrobSecondSummand a ᵥ* blockGenB_F4) m := by
  have h : ∀ a0 a1 a2 a3 r,
      (if r.val < 4 then Equiv.refl F4 else f4Frob.toEquiv)
        ((![a0, a1, a2, a3] ᵥ* blockGenA_F4) r) =
      (msgFrobSecondSummand ![a0, a1, a2, a3] ᵥ* blockGenB_F4) r := by decide
  simpa [show ![a 0, a 1, a 2, a 3] = a from by ext j; fin_cases j <;> rfl] using
    h (a 0) (a 1) (a 2) (a 3) m

private lemma decompPerms_blockGenB_F4_eq (b : Fin 4 → F4) (m : Fin 8) :
    (if m.val < 4 then Equiv.refl F4 else f4Frob.toEquiv)
      ((msgFrobSecondSummand b ᵥ* blockGenA_F4) m) = (b ᵥ* blockGenB_F4) m := by
  have h : ∀ b0 b1 b2 b3 r,
      (if r.val < 4 then Equiv.refl F4 else f4Frob.toEquiv)
        ((msgFrobSecondSummand ![b0, b1, b2, b3] ᵥ* blockGenA_F4) r) =
      (![b0, b1, b2, b3] ᵥ* blockGenB_F4) r := by decide
  simpa [show ![b 0, b 1, b 2, b 3] = b from by ext j; fin_cases j <;> rfl] using
    h (b 0) (b 1) (b 2) (b 3) m

private lemma isCodeEquivalent_decompCodeA_F4_decompCodeB_F4 :
    IsCodeEquivalent
      (decompCodeA_F4 : Set (DecompCoord → F4))
      (decompCodeB_F4 : Set (DecompCoord → F4)) := by
  rw [isCodeEquivalent_iff]
  refine ⟨1, decompPerms_F4, ?_⟩
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, decompCodeA_F4, decompCodeB_F4,
    Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨msgFrobSecondSummand a, funext fun p ↦ (decompPerms_blockGenA_F4_eq a p.1).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨msgFrobSecondSummand b ᵥ* decompGenMatrixA_F4, ⟨msgFrobSecondSummand b, rfl⟩,
      funext fun p ↦ decompPerms_blockGenB_F4_eq b p.1⟩

private def decompTestMsg : Fin 6 → Fin 4 → F4
  | 0 => ![.one, .zero, .zero, .zero]
  | 1 => ![.zero, .one, .zero, .zero]
  | 2 => ![.one, .one, .zero, .zero]
  | 3 => ![.zero, .zero, .one, .zero]
  | 4 => ![.zero, .zero, .zero, .one]
  | 5 => ![.zero, .zero, .one, .one]

private lemma coordZeroEquiv_F4_iff (M : Matrix (Fin 4) (Fin 8) F4)
    (hM : ∀ m₁ m₂ : Fin 8,
      (∀ t : Fin 6, ((decompTestMsg t ᵥ* M) m₁ = 0 ↔ (decompTestMsg t ᵥ* M) m₂ = 0)) →
      m₁ = m₂)
    (p q : DecompCoord) :
    (∀ x ∈ (Matrix.of fun j (r : DecompCoord) ↦ M j r.1).generatedBy,
      x p = 0 ↔ x q = 0) ↔ p.1 = q.1 := by
  constructor
  · intro h
    refine hM p.1 q.1 fun t ↦ h (decompTestMsg t ᵥ* Matrix.of fun j (r : DecompCoord) ↦ M j r.1)
      (Matrix.mem_generatedBy_iff.mpr ⟨decompTestMsg t, rfl⟩)
  · intro hpq x hx
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    change (a ᵥ* M) p.1 = 0 ↔ (a ᵥ* M) q.1 = 0
    rw [hpq]

private def blockFiber (m : Fin 8) : Finset DecompCoord :=
  Finset.univ.filter fun q : DecompCoord ↦ q.1 = m

private abbrev blockRep (m : Fin 8) : DecompCoord := ⟨m, ⟨0, Nat.zero_lt_succ _⟩⟩

private lemma blockGenB_F4_rels (b : Fin 4 → F4) :
    ((b ᵥ* blockGenB_F4) 2 = (b ᵥ* blockGenB_F4) 0 + (b ᵥ* blockGenB_F4) 1 ∧
     (b ᵥ* blockGenB_F4) 3 = (b ᵥ* blockGenB_F4) 0 + .omega * (b ᵥ* blockGenB_F4) 1) ∧
    ((b ᵥ* blockGenB_F4) 6 = (b ᵥ* blockGenB_F4) 4 + (b ᵥ* blockGenB_F4) 5 ∧
     (b ᵥ* blockGenB_F4) 7 = (b ᵥ* blockGenB_F4) 4 + .omegaSq * (b ᵥ* blockGenB_F4) 5) := by
  have h : ∀ b0 b1 b2 b3 : F4,
      ((![b0, b1, b2, b3] ᵥ* blockGenB_F4) 2 =
        (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 0 + (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 1 ∧
       (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 3 =
        (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 0 + .omega * (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 1) ∧
      ((![b0, b1, b2, b3] ᵥ* blockGenB_F4) 6 =
        (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 4 + (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 5 ∧
       (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 7 =
        (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 4 +
          .omegaSq * (![b0, b1, b2, b3] ᵥ* blockGenB_F4) 5) := by decide
  simpa [show ![b 0, b 1, b 2, b 3] = b from by ext j; fin_cases j <;> rfl] using
    h (b 0) (b 1) (b 2) (b 3)

private lemma f4_aut_eq_omega :
    ∀ u0 u1 u2 u3 w : F4, u0 ≠ 0 →
      u2 * 1 = u0 * 1 + u1 * 0 → u3 * 1 = u0 * 1 + .omega * (u1 * 0) →
      u2 * 1 = u0 * 0 + u1 * 1 → u3 * w = u0 * 0 + .omega * (u1 * 1) → w = .omega := by decide

private lemma f4_aut_eq_omegaSq :
    ∀ u4 u5 u6 u7 w : F4, u4 ≠ 0 →
      u6 * 1 = u4 * 1 + u5 * 0 → u7 * 1 = u4 * 1 + .omegaSq * (u5 * 0) →
      u6 * 1 = u4 * 0 + u5 * 1 → u7 * w = u4 * 0 + .omegaSq * (u5 * 1) → w = .omegaSq := by decide

private lemma not_isSemilinearEquivalent_decompCodeA_F4_decompCodeB_F4 :
    ¬ IsSemilinearEquivalent decompCodeA_F4 decompCodeB_F4 := by
  intro hsemi
  rcases isSemilinearEquivalent_iff.mp hsemi with ⟨β, u, e, hmap⟩
  have hzero_val : ∀ (x : DecompCoord → F4) (r : DecompCoord),
      semilinearMonomialEquiv u e β x (e r) = 0 ↔ x r = 0 := fun x r ↦ by
    simp [semilinearMonomialEquiv_apply, map_eq_zero_iff β β.injective]
  have hzero_pres : ∀ p q : DecompCoord,
      (∀ x ∈ decompCodeA_F4, x p = 0 ↔ x q = 0) ↔
      (∀ y ∈ decompCodeB_F4, y (e p) = 0 ↔ y (e q) = 0) := fun p q ↦ by
    constructor
    · intro h y hy
      rcases Submodule.mem_map.mp (hmap ▸ hy) with ⟨x, hx, rfl⟩
      simpa [hzero_val] using h x hx
    · intro h x hx
      have hy : semilinearMonomialEquiv u e β x ∈ decompCodeB_F4 :=
        hmap ▸ Submodule.mem_map_of_mem hx
      simpa [hzero_val] using h _ hy
  have hblock_iff : ∀ p q : DecompCoord, p.1 = q.1 ↔ (e p).1 = (e q).1 := fun p q ↦ by
    rw [← coordZeroEquiv_F4_iff blockGenA_F4 (by decide) p q,
      ← coordZeroEquiv_F4_iff blockGenB_F4 (by decide) (e p) (e q)]
    exact hzero_pres p q
  have he_fst : ∀ p : DecompCoord, (e p).1 = p.1 := fun p ↦ by
    have hcard_eq : (blockFiber p.1).card = (blockFiber (e p).1).card :=
      Finset.card_bij (fun q _ ↦ e q)
        (fun q hq ↦ by
          simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact (hblock_iff q p).mp hq)
        (fun _ _ _ _ h12 ↦ e.injective h12)
        (fun q' hq' ↦ ⟨e.symm q', by
          simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
          exact (hblock_iff (e.symm q') p).mpr (by simpa using hq'), e.apply_symm_apply q'⟩)
    exact ((by decide : ∀ m₁ m₂ : Fin 8,
      (blockFiber m₁).card = (blockFiber m₂).card → m₁ = m₂) p.1 (e p).1 hcard_eq).symm
  have he_symm_fst : ∀ m : Fin 8, (e.symm (blockRep m)).1 = m := fun m ↦ by
    have h := he_fst (e.symm (blockRep m)); rw [e.apply_symm_apply] at h; exact h.symm
  let um : Fin 8 → F4 := fun m ↦ (u (e.symm (blockRep m)) : F4)
  have himg_eval : ∀ (a : Fin 4 → F4) (m : Fin 8),
      semilinearMonomialEquiv u e β (a ᵥ* decompGenMatrixA_F4) (blockRep m) =
        um m * β ((a ᵥ* blockGenA_F4) m) := fun a m ↦ by
    rw [semilinearMonomialEquiv_apply]
    change um m * β ((a ᵥ* blockGenA_F4) (e.symm (blockRep m)).1) = _
    rw [he_symm_fst m]
  have hrels : ∀ a : Fin 4 → F4,
      (um 2 * β ((a ᵥ* blockGenA_F4) 2) =
        um 0 * β ((a ᵥ* blockGenA_F4) 0) + um 1 * β ((a ᵥ* blockGenA_F4) 1) ∧
       um 3 * β ((a ᵥ* blockGenA_F4) 3) =
        um 0 * β ((a ᵥ* blockGenA_F4) 0) + .omega * (um 1 * β ((a ᵥ* blockGenA_F4) 1))) ∧
      (um 6 * β ((a ᵥ* blockGenA_F4) 6) =
        um 4 * β ((a ᵥ* blockGenA_F4) 4) + um 5 * β ((a ᵥ* blockGenA_F4) 5) ∧
       um 7 * β ((a ᵥ* blockGenA_F4) 7) =
        um 4 * β ((a ᵥ* blockGenA_F4) 4) + .omegaSq * (um 5 * β ((a ᵥ* blockGenA_F4) 5))) := by
    intro a
    have hmem : semilinearMonomialEquiv u e β (a ᵥ* decompGenMatrixA_F4) ∈ decompCodeB_F4 :=
      hmap ▸ Submodule.mem_map_of_mem (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
    obtain ⟨b, hb⟩ := Matrix.mem_generatedBy_iff.mp hmem
    have hbm : ∀ m : Fin 8, um m * β ((a ᵥ* blockGenA_F4) m) = (b ᵥ* blockGenB_F4) m := fun m ↦ by
      rw [← himg_eval a m, ← hb]; rfl
    simp_rw [hbm]
    exact blockGenB_F4_rels b
  have h10 := (hrels (decompTestMsg 0)).1; have h11 := (hrels (decompTestMsg 1)).1
  have h23 := (hrels (decompTestMsg 3)).2; have h24 := (hrels (decompTestMsg 4)).2
  change (um 2 * β 1 = um 0 * β 1 + um 1 * β 0) ∧
    (um 3 * β 1 = um 0 * β 1 + .omega * (um 1 * β 0)) at h10
  change (um 2 * β 1 = um 0 * β 0 + um 1 * β 1) ∧
    (um 3 * β .omega = um 0 * β 0 + .omega * (um 1 * β 1)) at h11
  change (um 6 * β 1 = um 4 * β 1 + um 5 * β 0) ∧
    (um 7 * β 1 = um 4 * β 1 + .omegaSq * (um 5 * β 0)) at h23
  change (um 6 * β 1 = um 4 * β 0 + um 5 * β 1) ∧
    (um 7 * β .omega = um 4 * β 0 + .omegaSq * (um 5 * β 1)) at h24
  rw [map_zero, map_one] at h10 h11 h23 h24
  have hw1 := f4_aut_eq_omega (um 0) (um 1) (um 2) (um 3) (β .omega)
    (Units.ne_zero _) h10.1 h10.2 h11.1 h11.2
  have hw2 := f4_aut_eq_omegaSq (um 4) (um 5) (um 6) (um 7) (β .omega)
    (Units.ne_zero _) h23.1 h23.2 h24.1 h24.2
  exact (by decide : (F4.omega : F4) ≠ F4.omegaSq) (hw1.symm.trans hw2)

private lemma finrank_decompCodeA_F4 : Module.finrank F4 decompCodeA_F4 = 4 := by
  have hli : LinearIndependent F4 decompGenMatrixA_F4.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let p : Fin 4 → DecompCoord := ![blockRep 0, blockRep 1, blockRep 4, blockRep 5]
    have hp : ∑ i : Fin 4, c i * decompGenMatrixA_F4 i (p j) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using congrFun hc (p j)
    have hdiag : ∀ (c0 c1 c2 c3 : F4) (k : Fin 4),
        (![c0, c1, c2, c3] 0 * decompGenMatrixA_F4 0 (p k) +
         ![c0, c1, c2, c3] 1 * decompGenMatrixA_F4 1 (p k) +
         ![c0, c1, c2, c3] 2 * decompGenMatrixA_F4 2 (p k) +
         ![c0, c1, c2, c3] 3 * decompGenMatrixA_F4 3 (p k)) = ![c0, c1, c2, c3] k := by decide
    have hsum4 : ∑ i : Fin 4, c i * decompGenMatrixA_F4 i (p j) = c j := by
      rw [Fin.sum_univ_four, ← show ![c 0, c 1, c 2, c 3] = c from by ext i; fin_cases i <;> rfl]
      exact hdiag (c 0) (c 1) (c 2) (c 3) j
    exact hsum4.symm.trans hp
  rw [decompCodeA_F4, Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]

private lemma two_le_hammingMinDist_decompCodeA_F4 :
    2 ≤ (decompCodeA_F4 : Set (DecompCoord → F4)).hammingMinDist := by
  have hne : decompCodeA_F4.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hfin := finrank_decompCodeA_F4
    have hsub : decompCodeA_F4 = ⊥ := Submodule.toAddSubgroup_injective hbot
    rw [hsub, finrank_bot] at hfin
    omega
  have h2 : 2 ≤ (decompCodeA_F4.toAddSubgroup : Set (DecompCoord → F4)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne]
    rintro x hx hx0
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    have ha_ne : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 3 ≠ 0 := by
      by_contra hzero; push Not at hzero; rcases hzero with ⟨h0, h1, h2, h3⟩
      exact hx0 (by rw [show a = 0 from by ext j; fin_cases j <;> assumption, Matrix.zero_vecMul])
    obtain ⟨m₁, m₂, hm12, hm1, hm2⟩ := (by
      decide : ∀ a0 a1 a2 a3 : F4, (a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) →
        ∃ m₁ m₂ : Fin 8, m₁ ≠ m₂ ∧ (![a0, a1, a2, a3] ᵥ* blockGenA_F4) m₁ ≠ 0 ∧
          (![a0, a1, a2, a3] ᵥ* blockGenA_F4) m₂ ≠ 0) (a 0) (a 1) (a 2) (a 3) ha_ne
    have ha_vec : ![a 0, a 1, a 2, a 3] = a := by ext j; fin_cases j <;> rfl
    rw [ha_vec] at hm1 hm2
    have hp12 : blockRep m₁ ≠ blockRep m₂ := fun h ↦ hm12 (congrArg Sigma.fst h)
    have hsub : {blockRep m₁, blockRep m₂} ⊆
        Finset.univ.filter fun p : DecompCoord ↦ (a ᵥ* decompGenMatrixA_F4) p ≠ 0 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hp12] at hle
    simpa [hammingNorm] using hle
  exact h2

private noncomputable def eF4 : F4 ≃+* GaloisField 2 2 :=
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  FiniteField.ringEquivOfCardEq (by
    have h1 : Fintype.card F4 = 4 := by decide
    have h2 : Fintype.card (GaloisField 2 2) = 4 := by
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]; decide
    exact h1.trans h2.symm)

/-- The $4 \times 8$ block generator matrix of $\mathcal{A}$ over `GaloisField 2 2`. -/
noncomputable def blockGenA : Matrix (Fin 4) (Fin 8) (GaloisField 2 2) :=
  blockGenA_F4.map eF4

/-- The $4 \times 8$ block generator matrix of $\mathcal{B}$ over `GaloisField 2 2`. -/
noncomputable def blockGenB : Matrix (Fin 4) (Fin 8) (GaloisField 2 2) :=
  blockGenB_F4.map eF4

/-- Full $4 \times 36$ generator matrix of `decompCodeA` over `GaloisField 2 2`. -/
noncomputable def decompGenMatrixA : Matrix (Fin 4) DecompCoord (GaloisField 2 2) :=
  decompGenMatrixA_F4.map eF4

/-- Full $4 \times 36$ generator matrix of `decompCodeB` over `GaloisField 2 2`. -/
noncomputable def decompGenMatrixB : Matrix (Fin 4) DecompCoord (GaloisField 2 2) :=
  decompGenMatrixB_F4.map eF4

/-- First decomposable $4$-dimensional linear code
$\mathcal{A} = \mathcal{C}_1 \oplus \mathcal{C}_1$ of length $36$ over `GaloisField 2 2`. -/
noncomputable def decompCodeA : LinearCode (GaloisField 2 2) DecompCoord :=
  decompGenMatrixA.generatedBy

/-- Second decomposable $4$-dimensional linear code
$\mathcal{B} = \mathcal{C}_1 \oplus \mathcal{C}_1^{(2)}$ of length $36$ over `GaloisField 2 2`. -/
noncomputable def decompCodeB : LinearCode (GaloisField 2 2) DecompCoord :=
  decompGenMatrixB.generatedBy

private lemma decompCodeA_eq_map :
    decompCodeA = decompCodeA_F4.map (ringEquivWordEquiv DecompCoord eF4).toLinearMap :=
  generatedBy_map_ringEquiv eF4 decompGenMatrixA_F4

private lemma decompCodeB_eq_map :
    decompCodeB = decompCodeB_F4.map (ringEquivWordEquiv DecompCoord eF4).toLinearMap :=
  generatedBy_map_ringEquiv eF4 decompGenMatrixB_F4

/-- The decomposable codes `decompCodeA` and `decompCodeB` over `GaloisField 2 2` are equivalent as
codes (`IsCodeEquivalent`). -/
theorem isCodeEquivalent_decompCodeA_decompCodeB :
    IsCodeEquivalent
      (decompCodeA : Set (DecompCoord → GaloisField 2 2))
      (decompCodeB : Set (DecompCoord → GaloisField 2 2)) := by
  rw [decompCodeA_eq_map, decompCodeB_eq_map, ringEquiv_map_isCodeEquivalent]
  exact isCodeEquivalent_decompCodeA_F4_decompCodeB_F4

/-- The decomposable codes `decompCodeA` and `decompCodeB` over `GaloisField 2 2` are **not**
semilinearly equivalent (`¬ IsSemilinearEquivalent decompCodeA decompCodeB`). -/
theorem not_isSemilinearEquivalent_decompCodeA_decompCodeB :
    ¬ IsSemilinearEquivalent decompCodeA decompCodeB := by
  rw [decompCodeA_eq_map, decompCodeB_eq_map, ringEquiv_map_isSemilinearEquivalent]
  exact not_isSemilinearEquivalent_decompCodeA_F4_decompCodeB_F4

/-- The decomposable code `decompCodeA` has exact dimension $4$ over `GaloisField 2 2`. -/
theorem finrank_decompCodeA : Module.finrank (GaloisField 2 2) decompCodeA = 4 := by
  rw [decompCodeA_eq_map, finrank_map_ringEquiv]
  exact finrank_decompCodeA_F4

/-- The decomposable code `decompCodeB` has exact dimension $4$ over `GaloisField 2 2`. -/
theorem finrank_decompCodeB : Module.finrank (GaloisField 2 2) decompCodeB = 4 := by
  rw [← isCodeEquivalent_decompCodeA_decompCodeB.finrank_eq]
  exact finrank_decompCodeA

/-- The decomposable code `decompCodeA` is nonzero (`decompCodeA ≠ ⊥`). -/
theorem decompCodeA_ne_bot : decompCodeA ≠ ⊥ := fun hbot ↦ by
  have hfin := finrank_decompCodeA; rw [hbot, finrank_bot] at hfin; omega

/-- The decomposable code `decompCodeB` is nonzero (`decompCodeB ≠ ⊥`). -/
theorem decompCodeB_ne_bot : decompCodeB ≠ ⊥ := fun hbot ↦ by
  have hfin := finrank_decompCodeB; rw [hbot, finrank_bot] at hfin; omega

/-- The decomposable code `decompCodeA` over `GaloisField 2 2` has minimum Hamming distance at
least $2$. -/
theorem two_le_hammingMinDist_decompCodeA :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    2 ≤ (decompCodeA : Set (DecompCoord → GaloisField 2 2)).hammingMinDist := by
  dsimp only
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  rw [decompCodeA_eq_map, hammingMinDist_map_ringEquiv]
  exact two_le_hammingMinDist_decompCodeA_F4

/-- The decomposable code `decompCodeB` over `GaloisField 2 2` has minimum Hamming distance at
least $2$. -/
theorem two_le_hammingMinDist_decompCodeB :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    2 ≤ (decompCodeB : Set (DecompCoord → GaloisField 2 2)).hammingMinDist := by
  dsimp only
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  rw [← isCodeEquivalent_decompCodeA_decompCodeB.hammingMinDist_eq]
  exact two_le_hammingMinDist_decompCodeA

/-- **Decomposable $4$-dimensional counterexample over $\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$
to semilinear equivalence of code-equivalent linear codes**:
`decompCodeA` and `decompCodeB` are $4$-dimensional linear codes over `GaloisField 2 2` with no
zero columns and minimum distance at least $2$ that are equivalent as codes (`IsCodeEquivalent`)
yet **not** semilinearly equivalent (`¬ IsSemilinearEquivalent`). -/
theorem exists_counterexample_mainthm_decomposable :
    (∀ p : DecompCoord, decompGenMatrixA.col p ≠ 0) ∧
    (∀ p : DecompCoord, decompGenMatrixB.col p ≠ 0) ∧
    IsCodeEquivalent
      (decompCodeA : Set (DecompCoord → GaloisField 2 2))
      (decompCodeB : Set (DecompCoord → GaloisField 2 2)) ∧
    ¬ IsSemilinearEquivalent decompCodeA decompCodeB := by
  have hcolA_F4 : ∀ m : Fin 8, blockGenA_F4.col m ≠ 0 := by decide
  have hcolB_F4 : ∀ m : Fin 8, blockGenB_F4.col m ≠ 0 := by decide
  refine ⟨fun p ↦ ?_, fun p ↦ ?_,
    isCodeEquivalent_decompCodeA_decompCodeB,
    not_isSemilinearEquivalent_decompCodeA_decompCodeB⟩
  · rw [decompGenMatrixA, col_map_ringEquiv_ne_zero]
    exact fun hp ↦ hcolA_F4 p.1 (funext fun j ↦ congrFun hp j)
  · rw [decompGenMatrixB, col_map_ringEquiv_ne_zero]
    exact fun hp ↦ hcolB_F4 p.1 (funext fun j ↦ congrFun hp j)

end CounterexampleMainThmDecomposable

/-! ### Formal refutations of Theorem 1 and standing-hypothesis witness -/

section RefutationMainThm

/-- Formal refutation (`¬ ∀ ...`) of the literal universal statement of Theorem 1
(`\label{mainthm}`, `main.tex:98–100`): over finite fields of non-prime order in dimension
$k \ge 4$, code equivalence (`IsCodeEquivalent`) does not imply semilinear equivalence
(`TauCeti.IsSemilinearEquivalent`). -/
theorem not_mainthm :
    ¬ ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
      (A B : LinearCode F ι),
      IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) ↔ IsSemilinearEquivalent A B := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  intro h
  obtain ⟨_, _, hce, hnotsemi⟩ := exists_counterexample_mainthm_decomposable
  exact hnotsemi ((h decompCodeA decompCodeB).mp hce)

private lemma exists_mem_generatedBy_apply_ne_zero {F ι ρ : Type*} [Field F] [Fintype ρ]
    (G : Matrix ρ ι F) (hcol : ∀ i : ι, G.col i ≠ 0) (i : ι) :
    ∃ x ∈ G.generatedBy, x i ≠ 0 := by
  classical
  have hne : ∃ j : ρ, G j i ≠ 0 := by
    by_contra hall; push Not at hall; exact hcol i (funext hall)
  rcases hne with ⟨j, hj⟩
  refine ⟨Pi.single j (1 : F) ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨Pi.single j 1, rfl⟩, ?_⟩
  rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single j]
  · simp [hj]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hjmem; exact False.elim (hjmem (Finset.mem_univ j))

/-- Formal refutation (`¬ ∀ ...`) of Theorem 1 (`\label{mainthm}`, `main.tex:98–100`) even under
the standing assumptions from `main.tex:81` that both codes are nonzero, have minimum Hamming
distance at least $2$, and have no identically zero coordinate. -/
theorem not_mainthm_of_two_le_minDist :
    ¬ ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι]
      (A B : LinearCode F ι),
      A ≠ ⊥ →
      B ≠ ⊥ →
      2 ≤ (A : Set (ι → F)).hammingMinDist →
      2 ≤ (B : Set (ι → F)).hammingMinDist →
      (∀ i : ι, ∃ x ∈ A, x i ≠ 0) →
      (∀ i : ι, ∃ y ∈ B, y i ≠ 0) →
      (IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) ↔ IsSemilinearEquivalent A B) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  intro h
  obtain ⟨hcolA, hcolB, hce, hnotsemi⟩ := exists_counterexample_mainthm_decomposable
  exact hnotsemi ((h decompCodeA decompCodeB decompCodeA_ne_bot decompCodeB_ne_bot
    two_le_hammingMinDist_decompCodeA two_le_hammingMinDist_decompCodeB
    (exists_mem_generatedBy_apply_ne_zero decompGenMatrixA hcolA)
    (exists_mem_generatedBy_apply_ne_zero decompGenMatrixB hcolB)).mp hce)

private noncomputable def decompCoordEquivFin : Fin 36 ≃ DecompCoord :=
  (Fintype.equivFinOfCardEq (by decide : Fintype.card DecompCoord = 36)).symm

private noncomputable def decompCodeAFin : LinearCode (GaloisField 2 2) (Fin 36) :=
  TauCeti.reindex decompCodeA decompCoordEquivFin

private noncomputable def decompCodeBFin : LinearCode (GaloisField 2 2) (Fin 36) :=
  TauCeti.reindex decompCodeB decompCoordEquivFin

private lemma isCodeEquivalent_decompCodeAFin_decompCodeBFin :
    IsCodeEquivalent
      (decompCodeAFin : Set (Fin 36 → GaloisField 2 2))
      (decompCodeBFin : Set (Fin 36 → GaloisField 2 2)) := by
  let e := decompCoordEquivFin
  rcases isCodeEquivalent_iff.mp isCodeEquivalent_decompCodeA_decompCodeB with ⟨α, σ, hα⟩
  refine isCodeEquivalent_iff.mpr ⟨e.trans (α.trans e.symm), fun i ↦ σ (e i), ?_⟩
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, decompCodeAFin, mem_reindex] at hw
    rcases hw with ⟨x, hxA, hwx⟩
    have hxB : codeEquivMap α σ x ∈ (decompCodeB : Set (DecompCoord → GaloisField 2 2)) := by
      rw [← hα]
      exact Set.mem_image_of_mem _ hxA
    rw [SetLike.mem_coe, decompCodeBFin, mem_reindex]
    exact ⟨codeEquivMap α σ x, hxB, fun i ↦ by simp [e, ← hwx]⟩
  · intro hy
    rw [SetLike.mem_coe, decompCodeBFin, mem_reindex] at hy
    rcases hy with ⟨z, hzB, hzy⟩
    have hzA : z ∈ codeEquivMap α σ '' (decompCodeA : Set (DecompCoord → GaloisField 2 2)) := by
      rwa [hα]
    rcases hzA with ⟨x, hxA, rfl⟩
    refine ⟨fun i ↦ x (e i), ?_, ?_⟩
    · rw [SetLike.mem_coe, decompCodeAFin, mem_reindex]
      exact ⟨x, hxA, fun _ ↦ rfl⟩
    · ext i
      rw [← hzy i]
      simp [e]

private lemma not_isSemilinearEquivalent_decompCodeAFin_decompCodeBFin :
    ¬ IsSemilinearEquivalent decompCodeAFin decompCodeBFin := by
  intro hsemi
  have hpermA : IsPermutationEquivalent decompCodeA decompCodeAFin :=
    (isPermutationEquivalent_reindex decompCodeA decompCoordEquivFin).symm
  have hpermB : IsPermutationEquivalent decompCodeBFin decompCodeB :=
    isPermutationEquivalent_reindex decompCodeB decompCoordEquivFin
  exact not_isSemilinearEquivalent_decompCodeA_decompCodeB
    (hpermA.isMonomialEquivalent.isSemilinearEquivalent.trans
      (hsemi.trans hpermB.isMonomialEquivalent.isSemilinearEquivalent))

/-- Formal refutation (`¬ ∀ ...`) of Theorem 1 (`\label{mainthm}`, `main.tex:98–100`) on
standard coordinate spaces `Fin n → F`, witnessed by the `Fin 36` reindexing of `decompCodeA`
and `decompCodeB` over `GaloisField 2 2`. -/
theorem not_mainthm_fin :
    ¬ ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
      (A B : LinearCode F (Fin n)),
      IsCodeEquivalent (A : Set (Fin n → F)) (B : Set (Fin n →
        F)) ↔ IsSemilinearEquivalent A B := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  intro h
  exact not_isSemilinearEquivalent_decompCodeAFin_decompCodeBFin
    ((h decompCodeAFin decompCodeBFin).mp isCodeEquivalent_decompCodeAFin_decompCodeBFin)

/-- Formal refutation (`¬ ∀ ...`) of Theorem 1 (`\label{mainthm}`, `main.tex:98–100`) on
`Fin n → F` even under the standing assumptions (`main.tex:81`) that both codes are nonzero, have
minimum Hamming distance at least $2$, and have no identically zero coordinate. -/
theorem not_mainthm_fin_of_two_le_minDist :
    ¬ ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
      (A B : LinearCode F (Fin n)),
      A ≠ ⊥ →
      B ≠ ⊥ →
      2 ≤ (A : Set (Fin n → F)).hammingMinDist →
      2 ≤ (B : Set (Fin n → F)).hammingMinDist →
      (∀ i : Fin n, ∃ x ∈ A, x i ≠ 0) →
      (∀ i : Fin n, ∃ y ∈ B, y i ≠ 0) →
      (IsCodeEquivalent (A : Set (Fin n → F)) (B : Set (Fin n →
        F)) ↔ IsSemilinearEquivalent A B) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  intro h
  obtain ⟨hcolA, hcolB, _, _⟩ := exists_counterexample_mainthm_decomposable
  have hpermA : IsPermutationEquivalent decompCodeAFin decompCodeA :=
    isPermutationEquivalent_reindex decompCodeA decompCoordEquivFin
  have hpermB : IsPermutationEquivalent decompCodeBFin decompCodeB :=
    isPermutationEquivalent_reindex decompCodeB decompCoordEquivFin
  have hneA : decompCodeAFin ≠ ⊥ := fun hbot ↦ by
    have hfin := hpermA.finrank_eq
    rw [hbot, finrank_bot, finrank_decompCodeA] at hfin
    omega
  have hneB : decompCodeBFin ≠ ⊥ := fun hbot ↦ by
    have hfin := hpermB.finrank_eq
    rw [hbot, finrank_bot, finrank_decompCodeB] at hfin
    omega
  have hdA : 2 ≤ (decompCodeAFin : Set (Fin 36 → GaloisField 2 2)).hammingMinDist := by
    rw [hpermA.hammingMinDist_eq]
    exact two_le_hammingMinDist_decompCodeA
  have hdB : 2 ≤ (decompCodeBFin : Set (Fin 36 → GaloisField 2 2)).hammingMinDist := by
    rw [hpermB.hammingMinDist_eq]
    exact two_le_hammingMinDist_decompCodeB
  have hsuppA : ∀ i : Fin 36, ∃ x ∈ decompCodeAFin, x i ≠ 0 := fun i ↦ by
    obtain ⟨x, hx, hxi⟩ := exists_mem_generatedBy_apply_ne_zero decompGenMatrixA hcolA
      (decompCoordEquivFin i)
    exact ⟨fun j ↦ x (decompCoordEquivFin j), mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩, hxi⟩
  have hsuppB : ∀ i : Fin 36, ∃ y ∈ decompCodeBFin, y i ≠ 0 := fun i ↦ by
    obtain ⟨y, hy, hyi⟩ := exists_mem_generatedBy_apply_ne_zero decompGenMatrixB hcolB
      (decompCoordEquivFin i)
    exact ⟨fun j ↦ y (decompCoordEquivFin j), mem_reindex.mpr ⟨y, hy, fun _ ↦ rfl⟩, hyi⟩
  exact not_isSemilinearEquivalent_decompCodeAFin_decompCodeBFin
    ((h decompCodeAFin decompCodeBFin hneA hneB hdA hdB hsuppA hsuppB).mp
      isCodeEquivalent_decompCodeAFin_decompCodeBFin)

private lemma singleParityCheckCode_zmod2_fin3_mem_and_ne_zero :
    ∀ i : Fin 3, ∃ x ∈ singleParityCheckCode (ZMod 2) (Fin 3), x i ≠ 0 := by
  intro i
  fin_cases i
  · exact ⟨![1, 1, 0], by rw [TauCeti.mem_singleParityCheckCode]; decide, by decide⟩
  · exact ⟨![1, 1, 0], by rw [TauCeti.mem_singleParityCheckCode]; decide, by decide⟩
  · exact ⟨![0, 1, 1], by rw [TauCeti.mem_singleParityCheckCode]; decide, by decide⟩

/-- Standing-hypothesis non-vacuity witness for Theorem 1 (`\label{mainthm}`, `main.tex:98–100`):
over `ZMod 2` at length $3$, `singleParityCheckCode (ZMod 2) (Fin 3)` is nonzero, has minimum
distance $2$, has no identically zero coordinate, and satisfies
`IsCodeEquivalent A B ↔ IsSemilinearEquivalent A B`. -/
theorem nonvacuity_mainthm :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (ι : Type) (_ : Fintype ι)
      (A B : LinearCode F ι),
      A ≠ ⊥ ∧
      B ≠ ⊥ ∧
      2 ≤ (A : Set (ι → F)).hammingMinDist ∧
      2 ≤ (B : Set (ι → F)).hammingMinDist ∧
      (∀ i : ι, ∃ x ∈ A, x i ≠ 0) ∧
      (∀ i : ι, ∃ y ∈ B, y i ≠ 0) ∧
      (IsCodeEquivalent (A : Set (ι → F)) (B : Set (ι → F)) ↔ IsSemilinearEquivalent A B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
  have hmds : TauCeti.IsMDS C :=
    TauCeti.isMDS_singleParityCheckCode (F := ZMod 2) (ι := Fin 3) (by decide)
  have hne : C ≠ ⊥ := hmds.ne_bot
  have hdist : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 :=
    TauCeti.hammingMinDist_singleParityCheckCode (F := ZMod 2) (ι := Fin 3) (by decide)
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, Fin 3, inferInstance,
    C, C, hne, hne, by omega, by omega,
    singleParityCheckCode_zmod2_fin3_mem_and_ne_zero,
    singleParityCheckCode_zmod2_fin3_mem_and_ne_zero,
    iff_of_true (IsCodeEquivalent.refl _) (IsSemilinearEquivalent.refl _)⟩

end RefutationMainThm

end Papers.arxiv_2107_07912

end
