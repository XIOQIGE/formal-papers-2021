module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, Alex Iosevich, "A
   multi-linear geometric estimate", arXiv:2112.00810, https://arxiv.org/abs/2112.00810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.SubspacePower
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# Definitions, Evaluation Maps, Non-Degeneracy, and Projective Index

This module formalizes the foundational definitions, remarks, and introductory example of
Charlotte Aten and Alex Iosevich, *A multi-linear geometric estimate* (`arXiv:2112.00810v1`,
Section 1).

## Main declarations

* `Papers.arxiv_2112_00810.Form`: space $\mathrm{Form}(V, n) = \mathrm{Hom}(V^{\otimes n}, F)$
  of $n$-linear forms on an $F$-vector space $V$, with equivalence
  `ofMultilinearEquiv` to `MultilinearMap`.
* `Papers.arxiv_2112_00810.boxtimesSet` and `boxtimesFinset`: the pure-tensor image
  $E^{\boxtimes n} \subset V^{\otimes n}$ of a subset $E \subset V$, together with its
  generation and strict containment inside $W^{\otimes n}$ for subspaces $W \le V$.
* `Papers.arxiv_2112_00810.insertSlot`, `evalMap`, and `evalForm`: slot insertion and
  the $k$-th evaluation transformations $\mathrm{eval}_{k, A, B}$ and
  $\mathrm{eval}_{k, A, B}^\varpi$.
* `Papers.arxiv_2112_00810.levelSet` and `levelCount`: level sets $L_t$ and counts $\nu(t)$.
* `Papers.arxiv_2112_00810.IsABNonDegenerateAt`, `IsABNonDegenerate`, `IsNonDegenerateAt`,
  and `IsNonDegenerate`: $(A, B)$-non-degeneracy and non-degeneracy of multi-linear forms.
* `Papers.arxiv_2112_00810.HasProjectiveIndex`: projective index $\alpha$ of a finite subset
  $E \subset V$ over a finite field, together with the projective closure remark at $\alpha = 1$.
* `Papers.arxiv_2112_00810.ternaryDotForm`: the ternary dot product on $F^d$, proved
  non-degenerate and $(W^{\otimes 2}, F^d)$-degenerate for the hyperplane $W = \{x_0 = 0\}$.

## Source correspondence

* `main.tex` (`arXiv:2112.00810v1`):
  * Definition (Multi-linear form), `main.tex:110-116`: `Form`, `ofMultilinearEquiv`.
  * Remark ($E^{\boxtimes n}$ vs $E^{\otimes n}$), `main.tex:118-126`: `boxtimesSet`,
    `boxtimesFinset`, `boxtimesSet_submodule_subset_tensorPower`,
    `span_boxtimesSet_submodule_eq_tensorPower`, `exists_mem_tensorPower_notMem_boxtimesSet`.
  * Definition (Space of multi-linear forms), `main.tex:130-134`: `Form`.
  * Definition (Level set), `main.tex:136-142`: `levelSet`, `levelCount`.
  * Definition (Evaluation map), `main.tex:146-162`: `insertSlot`, `evalMap`, `evalForm`.
  * Definition ($(A,B)$-non-degenerate form), `main.tex:163-165`, `184`:
    `IsABNonDegenerateAt`, `IsABNonDegenerate`, `IsNonDegenerateAt`, `IsNonDegenerate`.
  * Example (`example:ternary_dot_product`), `main.tex:167-182`: `ternaryDotForm`,
    `ternaryDotForm_isNonDegenerate`, `ternaryDotForm_not_isABNonDegenerate_hyperplane`.
  * Definition (Projective index) and remark, `main.tex:188-195`: `HasProjectiveIndex`,
    `hasProjectiveIndex_zero`, `isProjective_of_hasProjectiveIndex_one`.
-/

namespace Papers.arxiv_2112_00810

open scoped TensorProduct

public section

/-! ### 1. Multi-linear forms and pure-tensor powers -/

section Forms

/-- The space $\mathrm{Form}(V, n) = \mathrm{Hom}_F(V^{\otimes n}, F)$ of $n$-linear forms on
an $F$-module $V$, represented canonically via `TensorPower F n V`. -/
abbrev Form (F V : Type*) [CommSemiring F] [AddCommMonoid V] [Module F V]
    (n : ℕ) : Type _ :=
  (⨂[F]^n V) →ₗ[F] F

/-- Canonical $F$-linear equivalence identifying `MultilinearMap F (fun _ : Fin n ↦ V) F`
with `Form F V n`. -/
noncomputable def ofMultilinearEquiv (F V : Type*) [CommSemiring F] [AddCommMonoid V]
    [Module F V] (n : ℕ) :
    MultilinearMap (RingHom.id F) (fun _ : Fin n ↦ V) F ≃ₗ[F] Form F V n :=
  PiTensorProduct.lift

variable {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

lemma ofMultilinearEquiv_def (n : ℕ) :
    ofMultilinearEquiv F V n = PiTensorProduct.lift := by
  rfl

@[simp]
lemma ofMultilinearEquiv_tprod (n : ℕ) (φ : MultilinearMap (RingHom.id F) (fun _ : Fin n ↦ V) F)
    (x : Fin n → V) :
    ofMultilinearEquiv F V n φ (PiTensorProduct.tprod F x) = φ x := by
  exact PiTensorProduct.lift.tprod x

@[simp]
lemma ofMultilinearEquiv_symm_apply (n : ℕ) (ϖ : Form F V n) (x : Fin n → V) :
    (ofMultilinearEquiv F V n).symm ϖ x = ϖ (PiTensorProduct.tprod F x) := by
  rfl

end Forms

/-! ### 2. Pure-tensor image $E^{\boxtimes n}$ and comparison with $E^{\otimes n}$ -/

section Boxtimes

/-- The pure-tensor image $E^{\boxtimes n} \subset V^{\otimes n}$ of a subset $E \subset V$. -/
def boxtimesSet (F : Type*) {V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    (E : Set V) (n : ℕ) : Set (⨂[F]^n V) :=
  { t | ∃ x : Fin n → V, (∀ i, x i ∈ E) ∧ PiTensorProduct.tprod F x = t }

lemma boxtimesSet_def (F : Type*) {V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    (E : Set V) (n : ℕ) :
    boxtimesSet F E n =
      { t | ∃ x : Fin n → V, (∀ i, x i ∈ E) ∧ PiTensorProduct.tprod F x = t } := by
  rfl

@[simp]
lemma mem_boxtimesSet_iff {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {E : Set V} {n : ℕ} {t : ⨂[F]^n V} :
    t ∈ boxtimesSet F E n ↔
      ∃ x : Fin n → V, (∀ i, x i ∈ E) ∧ PiTensorProduct.tprod F x = t := by
  exact Iff.rfl

lemma tprod_mem_boxtimesSet {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {E : Set V} {n : ℕ} {x : Fin n → V} (hx : ∀ i, x i ∈ E) :
    PiTensorProduct.tprod F x ∈ boxtimesSet F E n :=
  ⟨x, hx, rfl⟩

/-- The finite pure-tensor image $E^{\boxtimes n} \subset V^{\otimes n}$ of a finite subset
`E : Finset V`. -/
noncomputable def boxtimesFinset (F : Type*) {V : Type*} [CommSemiring F] [AddCommMonoid V]
    [Module F V] (E : Finset V) (n : ℕ) : Finset (⨂[F]^n V) := by
  classical
  exact (Fintype.piFinset fun _ : Fin n ↦ E).image (fun x ↦ PiTensorProduct.tprod F x)

@[simp]
lemma mem_boxtimesFinset_iff {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {E : Finset V} {n : ℕ} {t : ⨂[F]^n V} :
    t ∈ boxtimesFinset F E n ↔
      ∃ x : Fin n → V, (∀ i, x i ∈ E) ∧ PiTensorProduct.tprod F x = t := by
  classical
  change t ∈ (Fintype.piFinset fun _ : Fin n ↦ E).image (fun x ↦ PiTensorProduct.tprod F x) ↔ _
  simp [Fintype.mem_piFinset]

@[simp]
lemma coe_boxtimesFinset {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    (E : Finset V) (n : ℕ) :
    (boxtimesFinset F E n : Set (⨂[F]^n V)) = boxtimesSet F (E : Set V) n := by
  ext t
  simp

lemma tprod_mem_boxtimesFinset {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]
    {E : Finset V} {n : ℕ} {x : Fin n → V} (hx : ∀ i, x i ∈ E) :
    PiTensorProduct.tprod F x ∈ boxtimesFinset F E n :=
  (mem_boxtimesFinset_iff).2 ⟨x, hx, rfl⟩

/-- For any submodule $W \le V$, $W^{\boxtimes n} \subseteq W^{\otimes n}$. -/
theorem boxtimesSet_submodule_subset_tensorPower {F V : Type*} [CommSemiring F]
    [AddCommMonoid V] [Module F V] (W : Submodule F V) (n : ℕ) :
    boxtimesSet F (W : Set V) n ⊆ (W.tensorPower n : Set (⨂[F]^n V)) := by
  rintro t ⟨x, hx, rfl⟩
  exact Submodule.tprod_mem_tensorPower hx

/-- For any submodule $W \le V$, $W^{\otimes n}$ is spanned over $F$ by $W^{\boxtimes n}$. -/
theorem span_boxtimesSet_submodule_eq_tensorPower {F V : Type*} [CommSemiring F]
    [AddCommMonoid V] [Module F V] (W : Submodule F V) (n : ℕ) :
    Submodule.span F (boxtimesSet F (W : Set V) n) = W.tensorPower n := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (boxtimesSet_submodule_subset_tensorPower W n)
  · rw [Submodule.tensorPower_def]
    rintro _ ⟨t, rfl⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c f =>
        rw [map_smul, PiTensorProduct.map_tprod]
        exact Submodule.smul_mem _ c
          (Submodule.subset_span ⟨fun i ↦ (f i : V), fun i ↦ (f i).2, rfl⟩)
    | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy

/-- Whenever a subspace $W \le V$ over a field $F$ has dimension at least $2$ and $n \ge 2$,
the subspace tensor power $W^{\otimes n}$ strictly contains the pure-tensor set $W^{\boxtimes n}$.
-/
theorem exists_mem_tensorPower_notMem_boxtimesSet {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {W : Submodule F V} {n : ℕ}
    (hW : 2 ≤ Module.finrank F W) (hn : 2 ≤ n) :
    ∃ z ∈ W.tensorPower n, z ∉ boxtimesSet F (W : Set V) n := by
  have hpos : 0 < Module.finrank F W := by omega
  have : FiniteDimensional F W := FiniteDimensional.of_finrank_pos hpos
  let b := Module.finBasis F W
  let i0 : Fin (Module.finrank F W) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank F W) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let u0 : V := (b i0 : V)
  let u1 : V := (b i1 : V)
  have hu0 : u0 ∈ W := (b i0).2
  have hu1 : u1 ∈ W := (b i1).2
  let z : ⨂[F]^n V := (⨂ₜ[F] _ : Fin n, u0) + (⨂ₜ[F] _ : Fin n, u1)
  refine ⟨z, Submodule.add_mem _ (Submodule.tprod_mem_tensorPower fun _ ↦ hu0)
    (Submodule.tprod_mem_tensorPower fun _ ↦ hu1), ?_⟩
  rintro ⟨m, _, hm⟩
  obtain ⟨proj, hproj⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hproj_apply : ∀ w : W, proj (w : V) = w := fun w ↦ DFunLike.congr_fun hproj w
  let f0 : Module.Dual F V := (b.coord i0).comp proj
  let f1 : Module.Dual F V := (b.coord i1).comp proj
  have hf00 : f0 u0 = 1 := by simp [f0, u0, hproj_apply]
  have hf01 : f0 u1 = 0 := by simp [f0, u1, hproj_apply, hi01.symm]
  have hf10 : f1 u0 = 0 := by simp [f1, u0, hproj_apply, hi01]
  have hf11 : f1 u1 = 1 := by simp [f1, u1, hproj_apply]
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro h
    have := congrArg Fin.val h
    simp [j0, j1] at this
  have h0 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[F] _ : Fin n, f0)) hm
  have h1 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[F] _ : Fin n, f1)) hm
  let fmix : Fin n → Module.Dual F V := fun i ↦ if i = j0 then f0 else f1
  have h01 := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[F] i : Fin n, fmix i)) hm
  simp only [z, map_add, PiTensorProduct.dualDistrib_apply] at h0 h1 h01
  have hprod0 : (∏ _ : Fin n, f0 u0) = 1 := by simp [hf00]
  have hprod0' : (∏ _ : Fin n, f0 u1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j0) hf01
  have hprod1 : (∏ _ : Fin n, f1 u0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j0) hf10
  have hprod1' : (∏ _ : Fin n, f1 u1) = 1 := by simp [hf11]
  have hmix0 : (∏ i : Fin n, fmix i u0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j1) (by simp [fmix, hj01.symm, hf10])
  have hmix1 : (∏ i : Fin n, fmix i u1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [fmix, hf01])
  rw [hprod0, hprod0', add_zero] at h0
  rw [hprod1, hprod1', zero_add] at h1
  rw [hmix0, hmix1, add_zero] at h01
  have hf0_ne : f0 (m j0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (h0.symm ▸ one_ne_zero) j0 (Finset.mem_univ j0)
  have hf1_ne : ∀ i : Fin n, f1 (m i) ≠ 0 :=
    fun i ↦ Finset.prod_ne_zero_iff.mp (h1.symm ▸ one_ne_zero) i (Finset.mem_univ i)
  have hmix_ne : (∏ i : Fin n, fmix i (m i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    dsimp [fmix]
    split_ifs with hi
    · subst hi; exact hf0_ne
    · exact hf1_ne i
  exact hmix_ne h01

end Boxtimes

/-! ### 3. Slot insertion and evaluation maps -/

section Evaluation

variable {F V : Type*}

/-- Insert a vector `y : V` at coordinate `k : Fin n` into an `(n - 1)`-tuple `x`. -/
def insertVec {n : ℕ} (k : Fin n) (y : V) (x : Fin (n - 1) → V) : Fin n → V :=
  fun j ↦
    Fin.insertNth (α := fun _ : Fin ((n - 1) + 1) ↦ V)
      (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm) y x
      (j.cast (Nat.succ_pred_eq_of_pos k.pos).symm)

lemma insertVec_def {n : ℕ} (k : Fin n) (y : V) (x : Fin (n - 1) → V) :
    insertVec k y x =
      fun j ↦
        Fin.insertNth (α := fun _ : Fin ((n - 1) + 1) ↦ V)
          (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm) y x
          (j.cast (Nat.succ_pred_eq_of_pos k.pos).symm) := by
  rfl

@[simp]
lemma insertVec_self {n : ℕ} (k : Fin n) (y : V) (x : Fin (n - 1) → V) :
    insertVec k y x k = y := by
  rw [insertVec_def]
  exact Fin.insertNth_apply_same (α := fun _ : Fin ((n - 1) + 1) ↦ V)
    (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm) y x

lemma insertVec_succAbove {n : ℕ} (k : Fin n) (y : V) (x : Fin (n - 1) → V)
    (i : Fin (n - 1)) :
    insertVec k y x
      (((k.cast (Nat.succ_pred_eq_of_pos k.pos).symm).succAbove i).cast
        (Nat.succ_pred_eq_of_pos k.pos)) = x i := by
  rw [insertVec_def]
  dsimp only
  rw [Fin.cast_cast, Fin.cast_refl, id]
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin ((n - 1) + 1) ↦ V)
    (k.cast (Nat.succ_pred_eq_of_pos k.pos).symm) y x i

lemma insertVec_update_self {n : ℕ} (k : Fin n) (y y' : V) (x : Fin (n - 1) → V) :
    Function.update (insertVec k y x) k y' = insertVec k y' x := by
  classical
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · rw [Function.update_of_ne hj, insertVec_def, insertVec_def]
    dsimp only
    have h : (n - 1) + 1 = n := Nat.succ_pred_eq_of_pos k.pos
    have hj' : j.cast h.symm ≠ k.cast h.symm := fun hjk ↦
      hj (Fin.ext (by simpa using congrArg (fun t : Fin ((n - 1) + 1) ↦ t.val) hjk))
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    rw [← hi, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

lemma insertVec_update_coord {n : ℕ} [DecidableEq (Fin (n - 1))] (k : Fin n) (y : V)
    (x : Fin (n - 1) → V) (i : Fin (n - 1)) (v : V) :
    insertVec k y (Function.update x i v) =
      Function.update (insertVec k y x)
        (((k.cast (Nat.succ_pred_eq_of_pos k.pos).symm).succAbove i).cast
          (Nat.succ_pred_eq_of_pos k.pos)) v := by
  have h : (n - 1) + 1 = n := Nat.succ_pred_eq_of_pos k.pos
  ext j
  by_cases hj : j = ((k.cast h.symm).succAbove i).cast h
  · subst hj
    simp only [Function.update_self]
    simpa [h] using insertVec_succAbove k y (Function.update x i v) i
  · rw [Function.update_of_ne hj]
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [insertVec_def, insertVec_def]
      dsimp only
      have hjk' : j.cast h.symm ≠ k.cast h.symm := fun eq ↦
        hjk (Fin.ext (by simpa using congrArg (fun t : Fin ((n - 1) + 1) ↦ t.val) eq))
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk'
      have hri : r ≠ i := by
        intro heq
        subst heq
        apply hj
        ext
        exact (by simpa using congrArg (fun t : Fin ((n - 1) + 1) ↦ t.val) hr.symm)
      rw [← hr, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Function.update_of_ne hri]

lemma insertVec_last_apply {m : ℕ} (y : V) (x : Fin m → V) :
    insertVec (Fin.last m) y x = Fin.snoc x y := by
  ext j
  by_cases hj : j = Fin.last m
  · subst hj
    rw [insertVec_self, Fin.snoc_last]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    have h1 : insertVec (Fin.last m) y x ((Fin.last m).succAbove i) = x i := by
      simpa using insertVec_succAbove (Fin.last m) y x i
    rw [h1, Fin.succAbove_last, Fin.snoc_castSucc]

lemma insertVec_mem_of_mem {n : ℕ} (k : Fin n) {E : Set V} {y : V} {x : Fin (n - 1) → V}
    (hy : y ∈ E) (hx : ∀ i, x i ∈ E) : ∀ j, insertVec k y x j ∈ E := by
  intro j
  by_cases hj : j = k
  · subst hj; simpa using hy
  · rw [insertVec_def]
    dsimp only
    have h : (n - 1) + 1 = n := Nat.succ_pred_eq_of_pos k.pos
    have hj' : j.cast h.symm ≠ k.cast h.symm := fun eq ↦
      hj (Fin.ext (by simpa using congrArg (fun t : Fin ((n - 1) + 1) ↦ t.val) eq))
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    rw [← hi, Fin.insertNth_apply_succAbove]
    exact hx i

section SlotLinear

variable (F V) [CommSemiring F] [AddCommMonoid V] [Module F V]

/-- The $F$-bilinear insertion map sending `y : V` and `z : ⨂[F]^(n - 1) V` to the tensor in
`⨂[F]^n V` with `y` placed in coordinate `k : Fin n`. -/
noncomputable def insertSlot {n : ℕ} (k : Fin n) :
    V →ₗ[F] (⨂[F]^(n - 1) V) →ₗ[F] (⨂[F]^n V) where
  toFun y := PiTensorProduct.lift
    { toFun := fun x ↦ PiTensorProduct.tprod F (insertVec k y x)
      map_update_add' := fun {inst} x i v₁ v₂ ↦ by
        have hinst : inst = instDecidableEqFin (n - 1) := Subsingleton.elim _ _
        subst hinst
        rw [insertVec_update_coord, insertVec_update_coord, insertVec_update_coord,
          (PiTensorProduct.tprod F).map_update_add]
      map_update_smul' := fun {inst} x i c v ↦ by
        have hinst : inst = instDecidableEqFin (n - 1) := Subsingleton.elim _ _
        subst hinst
        rw [insertVec_update_coord, insertVec_update_coord,
          (PiTensorProduct.tprod F).map_update_smul] }
  map_add' y₁ y₂ := by
    ext x
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.coe_mk, LinearMap.add_apply]
    rw [← insertVec_update_self k y₁ (y₁ + y₂) x,
      (PiTensorProduct.tprod F).map_update_add,
      insertVec_update_self, insertVec_update_self]
  map_smul' c y := by
    ext x
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    rw [← insertVec_update_self k y (c • y) x,
      (PiTensorProduct.tprod F).map_update_smul, insertVec_update_self]
    rfl

@[simp]
lemma insertSlot_tprod {n : ℕ} (k : Fin n) (y : V) (x : Fin (n - 1) → V) :
    insertSlot F V k y (PiTensorProduct.tprod F x) =
      PiTensorProduct.tprod F (insertVec k y x) := by
  dsimp only [insertSlot]
  exact PiTensorProduct.lift.tprod x

/-- The $k$-th evaluation map $\mathrm{eval}_{k, A, B} : \mathrm{Form}(V, n) \otimes_F B \to
\mathrm{Hom}_F(A, F)$ for subspaces $A \le V^{\otimes(n - 1)}$ and $B \le V$. -/
noncomputable def evalMap {n : ℕ} (k : Fin n) (A : Submodule F (⨂[F]^(n - 1) V))
    (B : Submodule F V) :
    (Form F V n ⊗[F] B) →ₗ[F] (A →ₗ[F] F) :=
  TensorProduct.lift
    { toFun := fun ϖ ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ ϖ (insertSlot F V k (y : V) (z : ⨂[F]^(n - 1) V))
              map_add' := fun z₁ z₂ ↦ by simp
              map_smul' := fun c z ↦ by simp }
          map_add' := fun y₁ y₂ ↦ by ext z; simp
          map_smul' := fun c y ↦ by ext z; simp }
      map_add' := fun ϖ₁ ϖ₂ ↦ by ext y z; simp
      map_smul' := fun c ϖ ↦ by
        ext y z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply] }

@[simp]
lemma evalMap_tmul_apply {n : ℕ} (k : Fin n) (A : Submodule F (⨂[F]^(n - 1) V))
    (B : Submodule F V) (ϖ : Form F V n) (y : B) (z : A) :
    evalMap F V k A B (ϖ ⊗ₜ[F] y) z = ϖ (insertSlot F V k (y : V) (z : ⨂[F]^(n - 1) V)) := by
  rfl

/-- The evaluation transformation $\mathrm{eval}_{k, A, B}^\varpi : B \to \mathrm{Hom}_F(A, F)$
associated to a fixed form $\varpi \in \mathrm{Form}(V, n)$. -/
noncomputable def evalForm {n : ℕ} (k : Fin n) (A : Submodule F (⨂[F]^(n - 1) V))
    (B : Submodule F V) (ϖ : Form F V n) : B →ₗ[F] (A →ₗ[F] F) where
  toFun y :=
    { toFun := fun z ↦ ϖ (insertSlot F V k (y : V) (z : ⨂[F]^(n - 1) V))
      map_add' := fun z₁ z₂ ↦ by simp
      map_smul' := fun c z ↦ by simp }
  map_add' y₁ y₂ := by ext z; simp
  map_smul' c y := by ext z; simp

lemma evalForm_eq_evalMap {n : ℕ} (k : Fin n) (A : Submodule F (⨂[F]^(n - 1) V))
    (B : Submodule F V) (ϖ : Form F V n) (y : B) :
    evalForm F V k A B ϖ y = evalMap F V k A B (ϖ ⊗ₜ[F] y) := by
  ext z
  rfl

@[simp]
lemma evalForm_apply {n : ℕ} (k : Fin n) (A : Submodule F (⨂[F]^(n - 1) V))
    (B : Submodule F V) (ϖ : Form F V n) (y : B) (z : A) :
    evalForm F V k A B ϖ y z = ϖ (insertSlot F V k (y : V) (z : ⨂[F]^(n - 1) V)) := by
  rfl

end SlotLinear

end Evaluation

/-! ### 4. Level sets, $(A, B)$-non-degeneracy, and projective index -/

section LevelSetsAndNondegeneracy

variable {F V : Type*} [CommSemiring F] [AddCommMonoid V] [Module F V]

/-- The $t$-level set $L_t = \{(z, w) \in E^{\boxtimes(n-1)} \times E \mid \varpi(z, w) = t\}$
of an $n$-linear form $\varpi$ ($n \ge 1$) with respect to `E : Finset V`. -/
noncomputable def levelSet {n : ℕ} (hn : 1 ≤ n)
    (ϖ : Form F V n) (E : Finset V) (t : F) :
    Finset ((⨂[F]^(n - 1) V) × V) :=
  @Finset.filter _
    (fun p : (⨂[F]^(n - 1) V) × V ↦
      ϖ (insertSlot F V ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ p.2 p.1) = t)
    (Classical.decPred _)
    (boxtimesFinset F E (n - 1) ×ˢ E)

@[simp]
lemma mem_levelSet_iff {n : ℕ} (hn : 1 ≤ n) {ϖ : Form F V n} {E : Finset V} {t : F}
    {p : (⨂[F]^(n - 1) V) × V} :
    p ∈ levelSet hn ϖ E t ↔
      p.1 ∈ boxtimesFinset F E (n - 1) ∧ p.2 ∈ E ∧
        ϖ (insertSlot F V ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ p.2 p.1) = t := by
  dsimp only [levelSet]
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product, and_assoc]

/-- The level-set cardinality $\nu(t) = |L_t|$ for an $n$-linear form $\varpi$ ($n \ge 1$). -/
noncomputable def levelCount {n : ℕ} (hn : 1 ≤ n)
    (ϖ : Form F V n) (E : Finset V) (t : F) : ℕ :=
  (levelSet hn ϖ E t).card

lemma levelCount_def {n : ℕ} (hn : 1 ≤ n)
    (ϖ : Form F V n) (E : Finset V) (t : F) :
    levelCount hn ϖ E t = (levelSet hn ϖ E t).card := by
  rfl

/-- An $n$-linear form $\varpi$ is $(A, B)$-non-degenerate in coordinate $k$ when
$\ker(\mathrm{eval}_{k, A, B}^\varpi) = 0$. -/
def IsABNonDegenerateAt {n : ℕ} (ϖ : Form F V n) (A : Submodule F (⨂[F]^(n - 1) V))
    (B : Submodule F V) (k : Fin n) : Prop :=
  LinearMap.ker (evalForm F V k A B ϖ) = ⊥

@[simp]
lemma isABNonDegenerateAt_iff {n : ℕ} {ϖ : Form F V n} {A : Submodule F (⨂[F]^(n - 1) V)}
    {B : Submodule F V} {k : Fin n} :
    IsABNonDegenerateAt ϖ A B k ↔
      ∀ y ∈ B, y ≠ 0 → ∃ z ∈ A, ϖ (insertSlot F V k y z) ≠ 0 := by
  rw [IsABNonDegenerateAt, LinearMap.ker_eq_bot']
  constructor
  · intro h y hy hne
    have h0 : (⟨y, hy⟩ : B) ≠ 0 := fun heq ↦ hne (congrArg Subtype.val heq)
    by_contra! hall
    apply h0
    apply h
    ext ⟨z, hz⟩
    exact hall z hz
  · intro h ⟨y, hy⟩ heq
    ext
    by_contra hne
    obtain ⟨z, hz, hnz⟩ := h y hy hne
    exact hnz (DFunLike.congr_fun heq ⟨z, hz⟩)

/-- An $n$-linear form $\varpi$ is $(A, B)$-non-degenerate when it is $(A, B)$-non-degenerate in
some coordinate $k \in [n]$. -/
def IsABNonDegenerate {n : ℕ} (ϖ : Form F V n) (A : Submodule F (⨂[F]^(n - 1) V))
    (B : Submodule F V) : Prop :=
  ∃ k : Fin n, IsABNonDegenerateAt ϖ A B k

lemma isABNonDegenerate_iff {n : ℕ} {ϖ : Form F V n} {A : Submodule F (⨂[F]^(n - 1) V)}
    {B : Submodule F V} :
    IsABNonDegenerate ϖ A B ↔ ∃ k : Fin n, IsABNonDegenerateAt ϖ A B k :=
  Iff.rfl

/-- An $n$-linear form $\varpi$ is non-degenerate in coordinate $k$ when it is
$(V^{\otimes(n-1)}, V)$-non-degenerate in coordinate $k$. -/
def IsNonDegenerateAt {n : ℕ} (ϖ : Form F V n) (k : Fin n) : Prop :=
  IsABNonDegenerateAt ϖ ⊤ ⊤ k

lemma isNonDegenerateAt_iff {n : ℕ} {ϖ : Form F V n} {k : Fin n} :
    IsNonDegenerateAt ϖ k ↔
      ∀ y : V, y ≠ 0 → ∃ z : ⨂[F]^(n - 1) V, ϖ (insertSlot F V k y z) ≠ 0 := by
  simp [IsNonDegenerateAt]

/-- An $n$-linear form $\varpi$ is non-degenerate when it is $(V^{\otimes(n-1)}, V)$-non-degenerate
in some coordinate. -/
def IsNonDegenerate {n : ℕ} (ϖ : Form F V n) : Prop :=
  IsABNonDegenerate ϖ ⊤ ⊤

lemma isNonDegenerate_iff {n : ℕ} {ϖ : Form F V n} :
    IsNonDegenerate ϖ ↔ ∃ k : Fin n, IsNonDegenerateAt ϖ k :=
  Iff.rfl

end LevelSetsAndNondegeneracy

section ProjectiveIndex

/-- Number of pairs $(a, w) \in (F^\times \setminus \{1\}) \times V$ such that $w \in E$ and
$a \cdot w \in E$. -/
def projectivePairCount {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (E : Finset V) : ℕ :=
  (((Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) ×ˢ E).filter
    fun p ↦ p.1 • p.2 ∈ E).card

lemma projectivePairCount_def {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (E : Finset V) :
    projectivePairCount (F := F) E =
      (((Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) ×ˢ E).filter
        fun p ↦ p.1 • p.2 ∈ E).card := by
  rfl

/-- A finite subset $E \subset V$ over a finite field $F$ of size $q$ has projective index
$\alpha \in \mathbb{R}$ when
$|\{(a, w) \in (F^\times \setminus \{1\}) \times V \mid w, aw \in E\}| /
((q - 2)|E|) \ge \alpha$.
-/
def HasProjectiveIndex {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (E : Finset V) (α : ℝ) : Prop :=
  (projectivePairCount (F := F) E : ℝ) /
    (((Fintype.card F : ℝ) - 2) * (E.card : ℝ)) ≥ α

lemma hasProjectiveIndex_iff {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] {E : Finset V} {α : ℝ} :
    HasProjectiveIndex (F := F) E α ↔
      (projectivePairCount (F := F) E : ℝ) /
        (((Fintype.card F : ℝ) - 2) * (E.card : ℝ)) ≥ α :=
  Iff.rfl

/-- Every finite subset $E \subset V$ has projective index $0$. -/
theorem hasProjectiveIndex_zero {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] (E : Finset V) :
    HasProjectiveIndex (F := F) E 0 := by
  rw [hasProjectiveIndex_iff]
  apply div_nonneg (Nat.cast_nonneg _)
  have h2 : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card
  exact mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg _)

/-- Any projective index $\alpha$ of a nonempty set over a finite field with $|F| > 2$
satisfies $\alpha \le 1$, and for any finite set and field we always have
$1 - \alpha (1 - 2 / |F|) > 0$. -/
theorem one_sub_mul_one_sub_two_div_pos {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [DecidableEq V] {E : Finset V} {α : ℝ}
    (hα : HasProjectiveIndex (F := F) E α) :
    0 < 1 - α * (1 - 2 / (Fintype.card F : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 0 < Fintype.card F)
  rcases eq_or_lt_of_le hq2 with hqeq2 | hqgt2
  · have hqR : (Fintype.card F : ℝ) = 2 := by exact_mod_cast hqeq2.symm
    rw [hqR]
    norm_num
  · have hqgt2R : (2 : ℝ) < Fintype.card F := by exact_mod_cast hqgt2
    have hq2pos : 0 < (Fintype.card F : ℝ) - 2 := sub_pos.mpr hqgt2R
    have hfactor :
        1 - 2 / (Fintype.card F : ℝ) = ((Fintype.card F : ℝ) - 2) / Fintype.card F := by
      field_simp [hqpos.ne']
    have hfpos : 0 < 1 - 2 / (Fintype.card F : ℝ) := by
      rw [hfactor]
      exact div_pos hq2pos hqpos
    rcases E.eq_empty_or_nonempty with rfl | hEne
    · have h0 : projectivePairCount (F := F) (∅ : Finset V) = 0 := by
        simp [projectivePairCount]
      rw [hasProjectiveIndex_iff, h0] at hα
      simp only [Nat.cast_zero, Finset.card_empty, mul_zero, div_zero] at hα
      have : α * (1 - 2 / (Fintype.card F : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hα hfpos.le
      linarith
    · have hcard_le : projectivePairCount (F := F) E ≤ (Fintype.card F - 2) * E.card := by
        calc
          projectivePairCount (F := F) E
              ≤ ((Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) ×ˢ E).card :=
            Finset.card_filter_le _ _
          _ = (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1).card * E.card :=
            Finset.card_product _ _
          _ = (Fintype.card F - 2) * E.card := by
            congr 1
            have h01 : (0 : F) ≠ 1 := zero_ne_one
            have hsub : (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) =
                (Finset.univ.erase (0 : F)).erase (1 : F) := by
              ext a; simp [Finset.mem_erase, and_comm]
            rw [hsub,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            omega
      have hden_pos : 0 < ((Fintype.card F : ℝ) - 2) * E.card :=
        mul_pos hq2pos (by exact_mod_cast hEne.card_pos)
      have hα_le : α ≤ 1 := by
        have hleR : (projectivePairCount (F := F) E : ℝ) ≤
            ((Fintype.card F : ℝ) - 2) * E.card := by
          have := (Nat.cast_le (α := ℝ)).mpr hcard_le
          rwa [Nat.cast_mul, Nat.cast_sub hq2, Nat.cast_ofNat] at this
        exact le_trans hα ((div_le_one hden_pos).mpr hleR)
      calc
        0 < 2 / (Fintype.card F : ℝ) := div_pos (by norm_num) hqpos
        _ = 1 - 1 * (1 - 2 / (Fintype.card F : ℝ)) := by ring
        _ ≤ 1 - α * (1 - 2 / (Fintype.card F : ℝ)) := by gcongr

/-- If $|F| > 2$ and $E \subset V$ has projective index $1$, then $E \cup \{0\}$ is closed
under scalar multiplication (hence a union of lines through the origin). -/
theorem isProjective_of_hasProjectiveIndex_one {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (hq : 2 < Fintype.card F) {E : Finset V}
    (h1 : HasProjectiveIndex (F := F) E 1) :
    ∀ a : F, ∀ w : V, w ∈ (E : Set V) ∪ {0} → a • w ∈ (E : Set V) ∪ {0} := by
  intro a w hw
  rcases hw with hwE | hw0
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rcases eq_or_ne a 1 with rfl | ha1
    · exact Or.inl (by simpa using hwE)
    left
    let S := (Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ x ≠ 1) ×ˢ E
    let T := S.filter fun p : F × V ↦ p.1 • p.2 ∈ E
    have hST : T.card = S.card := by
      have hScard : S.card = (Fintype.card F - 2) * E.card := by
        rw [Finset.card_product]
        congr 1
        have hsub : (Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ x ≠ 1) =
            (Finset.univ.erase (0 : F)).erase (1 : F) := by
          ext x; simp [Finset.mem_erase, and_comm]
        rw [hsub, Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨(zero_ne_one : (0 : F) ≠ 1).symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      have hEne : E.Nonempty := ⟨w, hwE⟩
      have hden_pos : 0 < ((Fintype.card F : ℝ) - 2) * E.card := by
        have hqgt2 : (2 : ℝ) < Fintype.card F := by exact_mod_cast hq
        exact mul_pos (sub_pos.mpr hqgt2) (by exact_mod_cast hEne.card_pos)
      have hgeR : ((Fintype.card F : ℝ) - 2) * E.card ≤ (T.card : ℝ) := by
        have := (one_le_div hden_pos).mp h1
        simpa [T, S, projectivePairCount] using this
      have hge : S.card ≤ T.card := by
        have hSreal : (S.card : ℝ) = ((Fintype.card F : ℝ) - 2) * E.card := by
          rw [hScard, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ Fintype.card F), Nat.cast_ofNat]
        exact_mod_cast hSreal ▸ hgeR
      exact le_antisymm (Finset.card_filter_le _ _) hge
    have hmem : (a, w) ∈ T := by
      have hTS : T = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hST.ge
      rw [hTS]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ha1⟩, hwE⟩
    exact (Finset.mem_filter.mp hmem).2
  · rw [Set.mem_singleton_iff] at hw0
    subst hw0
    simp

end ProjectiveIndex

/-! ### 5. Example: the ternary dot product -/

section TernaryDotProduct

private lemma fin3_eq (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

private lemma ternaryDot_update_add {F : Type*} [CommSemiring F] (d : ℕ)
    (inst : DecidableEq (Fin 3)) (x : Fin 3 → (Fin d → F)) (j : Fin 3)
    (v₁ v₂ : Fin d → F) :
    (∑ i : Fin d, @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j (v₁ + v₂) 0 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j (v₁ + v₂) 1 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j (v₁ + v₂) 2 i) =
    (∑ i : Fin d, @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v₁ 0 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v₁ 1 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v₁ 2 i) +
    (∑ i : Fin d, @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v₂ 0 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v₂ 1 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v₂ 2 i) := by
  have hinst : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
  subst hinst
  rcases fin3_eq j with rfl | rfl | rfl
  · simp [add_mul, Finset.sum_add_distrib]
  · simp [add_mul, mul_add, Finset.sum_add_distrib]
  · simp [mul_add, Finset.sum_add_distrib]

private lemma ternaryDot_update_smul {F : Type*} [CommSemiring F] (d : ℕ)
    (inst : DecidableEq (Fin 3)) (x : Fin 3 → (Fin d → F)) (j : Fin 3) (c : F)
    (v : Fin d → F) :
    (∑ i : Fin d, @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j (c • v) 0 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j (c • v) 1 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j (c • v) 2 i) =
    c • (∑ i : Fin d, @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v 0 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v 1 i *
      @Function.update (Fin 3) (fun _ ↦ Fin d → F) inst x j v 2 i) := by
  have hinst : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
  subst hinst
  rcases fin3_eq j with rfl | rfl | rfl
  · simp only [Finset.mul_sum, smul_eq_mul, Function.update_self, Pi.smul_apply,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [Finset.mul_sum, smul_eq_mul, Function.update_self, Pi.smul_apply,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [Finset.mul_sum, smul_eq_mul, Function.update_self, Pi.smul_apply,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The ternary dot product form $\varpi(x, y, z) = \sum_{i=1}^d x_i y_i z_i$ on $F^d$. -/
noncomputable def ternaryDotForm (F : Type*) [CommSemiring F] (d : ℕ) :
    Form F (Fin d → F) 3 :=
  ofMultilinearEquiv F (Fin d → F) 3
    { toFun := fun x ↦ ∑ i : Fin d, x 0 i * x 1 i * x 2 i
      map_update_add' := fun {inst} x j v₁ v₂ ↦ ternaryDot_update_add d inst x j v₁ v₂
      map_update_smul' := fun {inst} x j c v ↦ ternaryDot_update_smul d inst x j c v }

@[simp]
lemma ternaryDotForm_tprod (F : Type*) [CommSemiring F] (d : ℕ)
    (x : Fin 3 → (Fin d → F)) :
    ternaryDotForm F d (PiTensorProduct.tprod F x) = ∑ i : Fin d, x 0 i * x 1 i * x 2 i := by
  dsimp only [ternaryDotForm]
  exact ofMultilinearEquiv_tprod 3 _ x

/-- The ternary dot product on $F^d$ is non-degenerate in every coordinate $k \in \{0, 1, 2\}$. -/
theorem ternaryDotForm_isNonDegenerateAt (F : Type*) [CommSemiring F]
    (d : ℕ) (k : Fin 3) :
    IsNonDegenerateAt (ternaryDotForm F d) k := by
  classical
  rw [isNonDegenerateAt_iff]
  intro y hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  refine ⟨PiTensorProduct.tprod F (fun _ : Fin 2 ↦ Pi.single i (1 : F)), ?_⟩
  rw [insertSlot_tprod, ternaryDotForm_tprod]
  have hsum : (∑ j : Fin d,
      insertVec k y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 0 j *
      insertVec k y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 1 j *
      insertVec k y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 2 j) = y i := by
    rcases fin3_eq k with rfl | rfl | rfl
    · have h0 : insertVec (0 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 0 = y :=
        insertVec_self 0 y _
      have h1 : insertVec (0 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 1 =
          Pi.single i 1 := by
        simpa using insertVec_succAbove (0 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 0
      have h2 : insertVec (0 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 2 =
          Pi.single i 1 := by
        simpa using insertVec_succAbove (0 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 1
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [h0, h1, h2]]
      simp [Pi.single_apply]
    · have h0 : insertVec (1 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 0 =
          Pi.single i 1 := by
        simpa using insertVec_succAbove (1 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 0
      have h1 : insertVec (1 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 1 = y :=
        insertVec_self 1 y _
      have h2 : insertVec (1 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 2 =
          Pi.single i 1 := by
        simpa using insertVec_succAbove (1 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 1
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [h0, h1, h2]]
      simp [Pi.single_apply]
    · have h0 : insertVec (2 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 0 =
          Pi.single i 1 := by
        simpa [Fin.succAbove_last] using
          insertVec_succAbove (2 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 0
      have h1 : insertVec (2 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 1 =
          Pi.single i 1 := by
        convert insertVec_succAbove (2 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 1
        exact Fin.ext (by simp [Fin.succAbove])
      have h2 : insertVec (2 : Fin 3) y (fun _ : Fin 2 ↦ Pi.single i (1 : F)) 2 = y :=
        insertVec_self 2 y _
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [h0, h1, h2]]
      simp [Pi.single_apply]
  rwa [hsum]

/-- The ternary dot product on $F^d$ is non-degenerate. -/
theorem ternaryDotForm_isNonDegenerate (F : Type*) [CommSemiring F] (d : ℕ) :
    IsNonDegenerate (ternaryDotForm F d) :=
  ⟨0, ternaryDotForm_isNonDegenerateAt F d 0⟩

/-- Restricting the first two slots of the ternary dot product on $F^d$ ($d \ge 1$) to
$A = W^{\otimes 2}$ where $W = \{x \in F^d \mid x_0 = 0\}$ yields an $(A, F^d)$-degenerate
form in every coordinate. -/
theorem ternaryDotForm_not_isABNonDegenerateAt_hyperplane (F : Type*) [Field F]
    {d : ℕ} (hd : 0 < d) (k : Fin 3) :
    let W : Submodule F (Fin d → F) := LinearMap.ker (LinearMap.proj ⟨0, hd⟩)
    ¬ IsABNonDegenerateAt (ternaryDotForm F d) (W.tensorPower 2) ⊤ k := by
  classical
  intro W hnd
  rw [isABNonDegenerateAt_iff] at hnd
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : Fin d → F := Pi.single i0 (1 : F)
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrFun h i0
    simp [e0] at this
  obtain ⟨z, hzA, hnz⟩ := hnd e0 Submodule.mem_top he0
  apply hnz
  have hzero : ∀ t ∈ W.tensorPower 2,
      ternaryDotForm F d (insertSlot F (Fin d → F) k e0 t) = 0 := by
    intro t ht
    rw [← span_boxtimesSet_submodule_eq_tensorPower W 2] at ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨u, huW, rfl⟩ := hx
        rw [insertSlot_tprod, ternaryDotForm_tprod]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hu0 : ∀ r : Fin 2, u r i0 = 0 := fun r ↦ by
          simpa [W, i0] using huW r
        by_cases hi : i = i0
        · subst hi
          rcases fin3_eq k with rfl | rfl | rfl
          · have h1 : insertVec (0 : Fin 3) e0 u 1 = u 0 := by
              simpa using insertVec_succAbove (0 : Fin 3) e0 u 0
            simp [h1, hu0 0]
          · have h0 : insertVec (1 : Fin 3) e0 u 0 = u 0 := by
              simpa using insertVec_succAbove (1 : Fin 3) e0 u 0
            simp [h0, hu0 0]
          · have h0 : insertVec (2 : Fin 3) e0 u 0 = u 0 := by
              simpa using insertVec_succAbove (2 : Fin 3) e0 u 0
            simp [h0, hu0 0]
        · have he0i : e0 i = 0 := Pi.single_eq_of_ne hi 1
          rcases fin3_eq k with rfl | rfl | rfl <;>
            · rw [insertVec_self]
              simp [he0i]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  exact hzero z hzA

/-- For $d \ge 1$ and $W = \{x \in F^d \mid x_0 = 0\}$, the ternary dot product is not
$(W^{\otimes 2}, F^d)$-non-degenerate. -/
theorem ternaryDotForm_not_isABNonDegenerate_hyperplane (F : Type*) [Field F]
    {d : ℕ} (hd : 0 < d) :
    let W : Submodule F (Fin d → F) := LinearMap.ker (LinearMap.proj ⟨0, hd⟩)
    ¬ IsABNonDegenerate (ternaryDotForm F d) (W.tensorPower 2) ⊤ := by
  intro W ⟨k, hk⟩
  exact ternaryDotForm_not_isABNonDegenerateAt_hyperplane F hd k hk

end TernaryDotProduct

end

end Papers.arxiv_2112_00810
