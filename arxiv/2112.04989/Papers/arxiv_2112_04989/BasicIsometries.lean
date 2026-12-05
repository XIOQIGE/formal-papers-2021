module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2112_04989.BasicMetrics

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Linear Sum-Rank Isometry Group, Classification, and Code Equivalence

Formalization of Section 2.3 (linear sum-rank isometry group, Theorem 2.4 classification,
and code equivalence) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo,
"The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023),
under standard Lean axioms.

## Main declarations

* `SumRankPermSubgroup`, `sumRankPermSubgroupMulEquiv`, `SumRankBlockGroup`, `glCast`,
  `sumRankPermAut`, `SumRankIsometryGroup`
* `sumRankPermEquiv`, `sumRankBlockAct`, `sumRankScaleEquiv`, `sumRankIsoEquiv`,
  `sumRankBlockPermAct`, `sumRankIsometryGroupToLinearEquiv`
* `isLinearSumRankIsometry_iff_dist`, `isLinearSumRankIsometry_iff_exists_action`,
  `isLinearSumRankIsometry_iff_exists_group`, `AreSumRankEquivalent`

## Source correspondence

* `main.tex` (Section 2, linear sum-rank isometry group and
  Theorem 2.4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix

/-! ### 3. Linear sum-rank isometry group and code equivalence -/

section IsometryGroup

/-- The subgroup $\mathcal{S}_{\lambda(\mathbf{n})} \le \mathcal{S}_t$ of permutations
preserving the block-length tuple $n$. -/
def SumRankPermSubgroup {t : ℕ} (n : Fin t → ℕ) : Subgroup (Equiv.Perm (Fin t)) where
  carrier := {π | ∀ i, n (π i) = n i}
  one_mem' _ := rfl
  mul_mem' hπ hσ i := (hπ _).trans (hσ i)
  inv_mem' {π} hπ i := (hπ (π⁻¹ i)).symm.trans (congrArg n (π.apply_symm_apply i))

@[simp] theorem mem_sumRankPermSubgroup_iff {t : ℕ} {n : Fin t → ℕ} {π : Equiv.Perm (Fin t)} :
    π ∈ SumRankPermSubgroup n ↔ ∀ i, n (π i) = n i := Iff.rfl

/-- Isomorphism between `SumRankPermSubgroup n` and $\prod_m \mathrm{Sym}(\{i \mid n_i = m\})$. -/
def sumRankPermSubgroupMulEquiv {t : ℕ} (n : Fin t → ℕ) :
    SumRankPermSubgroup n ≃* (∀ m : ℕ, Equiv.Perm {i : Fin t // n i = m}) where
  toFun π m :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨π.1 i, (π.2 i).trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨π.1⁻¹ i, ((π⁻¹).2 i).trans hi⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.1.symm_apply_apply i)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.1.apply_symm_apply i) }
  invFun f :=
    ⟨(Equiv.sigmaFiberEquiv n).permCongr (Equiv.Perm.sigmaCongrRight f), fun i ↦ by
      change n (f (n i) ⟨i, rfl⟩).1 = n i; exact (f (n i) ⟨i, rfl⟩).2⟩
  left_inv π := by ext i; simp [Equiv.sigmaFiberEquiv, Equiv.permCongr]
  right_inv f := by ext m ⟨i, hi⟩; subst hi; simp [Equiv.sigmaFiberEquiv, Equiv.permCongr]
  map_mul' _ _ := by ext m ⟨i, hi⟩; rfl

/-- The normal subgroup $(E^\times)^t \times \prod_{i=1}^t \mathrm{GL}_{n_i}(F)$. -/
abbrev SumRankBlockGroup (F E : Type*) [Field F] [Field E] {t : ℕ} (n : Fin t → ℕ) :=
  (Fin t → Eˣ) × (∀ i : Fin t, GL (Fin (n i)) F)

/-- Reindex `GL (Fin a) F` along `a = b`. -/
def glCast {F : Type*} [Field F] {a b : ℕ} (h : a = b) : GL (Fin a) F ≃* GL (Fin b) F :=
  Units.mapEquiv (Matrix.reindexRingEquiv F (finCongr h)).toMulEquiv

@[simp] theorem glCast_apply_val {F : Type*} [Field F] {a b : ℕ} (h : a = b)
    (A : GL (Fin a) F) (j k : Fin b) :
    (glCast h A).1 j k = A.1 (Fin.cast h.symm j) (Fin.cast h.symm k) := rfl

theorem glCast_rfl {F : Type*} [Field F] {a : ℕ} (A : GL (Fin a) F) :
    glCast rfl A = A := by ext j k; simp

theorem glCast_trans {F : Type*} [Field F] {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (A : GL (Fin a) F) : glCast h₂ (glCast h₁ A) = glCast (h₁.trans h₂) A := by subst h₁ h₂; rfl

theorem glCast_indexed {F : Type*} [Field F] {t : ℕ} {n : Fin t → ℕ}
    (A : ∀ i : Fin t, GL (Fin (n i)) F) {a b : Fin t} (hab : a = b) (h : n a = n b) :
    glCast h (A a) = A b := by subst hab; exact glCast_rfl _

theorem glCast_eq_of_eq {F : Type*} [Field F] {t : ℕ} {n : Fin t → ℕ}
    (A : ∀ i : Fin t, GL (Fin (n i)) F) {a b c : Fin t} (hab : a = b)
    (ha : n a = n c) (hb : n b = n c) : glCast ha (A a) = glCast hb (A b) := by subst hab; rfl

/-- The conjugation action of `SumRankPermSubgroup n` on `SumRankBlockGroup F E n`. -/
def sumRankPermAut (F E : Type*) [Field F] [Field E] {t : ℕ} (n : Fin t → ℕ) :
    SumRankPermSubgroup n →* MulAut (SumRankBlockGroup F E n) where
  toFun π :=
    { toFun := fun p ↦ (fun i ↦ p.1 (π.1⁻¹ i), fun i ↦ glCast ((π⁻¹).2 i) (p.2 (π.1⁻¹ i)))
      invFun := fun p ↦ (fun i ↦ p.1 (π.1 i), fun i ↦ glCast (π.2 i) (p.2 (π.1 i)))
      left_inv := fun ⟨_, _⟩ ↦ by
        refine Prod.ext (funext fun _ ↦ by simp) (funext fun i ↦ ?_)
        dsimp only; rw [glCast_trans]; exact glCast_indexed _ (by simp) _
      right_inv := fun ⟨_, _⟩ ↦ by
        refine Prod.ext (funext fun _ ↦ by simp) (funext fun i ↦ ?_)
        dsimp only; rw [glCast_trans]; exact glCast_indexed _ (by simp) _
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦
        Prod.ext rfl (funext fun i ↦ (glCast ((π⁻¹).2 i)).map_mul _ _) }
  map_one' := MulEquiv.ext fun _ ↦ Prod.ext rfl (funext fun _ ↦ glCast_indexed _ rfl rfl)
  map_mul' π₁ π₂ := MulEquiv.ext fun p ↦ by
    rw [MulAut.mul_apply]
    have hperm (i : Fin t) : π₂.1⁻¹ (π₁.1⁻¹ i) = (π₁ * π₂)⁻¹.1 i := by
      rw [_root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]; rfl
    refine Prod.ext (funext fun i ↦ by
      change p.1 ((π₁ * π₂)⁻¹.1 i) = p.1 (π₂.1⁻¹ (π₁.1⁻¹ i)); rw [hperm i]) (funext fun i ↦ ?_)
    change glCast ((π₁ * π₂)⁻¹.2 i) (p.2 ((π₁ * π₂)⁻¹.1 i)) =
      glCast ((π₁⁻¹).2 i) (glCast ((π₂⁻¹).2 (π₁.1⁻¹ i)) (p.2 (π₂.1⁻¹ (π₁.1⁻¹ i))))
    rw [glCast_trans]
    exact glCast_eq_of_eq p.2 (hperm i).symm _ _

/-- The linear sum-rank isometry group
$((E^\times)^t \times \mathrm{GL}(\mathbf{n}, F)) \rtimes \mathcal{S}_{\lambda(\mathbf{n})}$. -/
abbrev SumRankIsometryGroup (F E : Type*) [Field F] [Field E] {t : ℕ} (n : Fin t → ℕ) :=
  SumRankBlockGroup F E n ⋊[sumRankPermAut F E n] SumRankPermSubgroup n

private theorem sumRankPermAut_apply_fst {F E : Type*} [Field F] [Field E] {t : ℕ} {n : Fin t → ℕ}
    (π : SumRankPermSubgroup n) (p : SumRankBlockGroup F E n) (i : Fin t) :
    ((sumRankPermAut F E n π) p).1 i = p.1 (π.1⁻¹ i) := rfl

private theorem sumRankPermAut_apply_snd {F E : Type*} [Field F] [Field E] {t : ℕ} {n : Fin t → ℕ}
    (π : SumRankPermSubgroup n) (p : SumRankBlockGroup F E n) (i : Fin t) :
    ((sumRankPermAut F E n π) p).2 i = glCast ((π⁻¹).2 i) (p.2 (π.1⁻¹ i)) := rfl

section Actions

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {t : ℕ} {n : Fin t → ℕ}

theorem fun_fin_cast_eq {t : ℕ} {n : Fin t → ℕ} {E : Type*} (x : VecSumRank E n)
    {a b : Fin t} (hab : a = b) (p : Fin (n b)) (p' : Fin (n a)) (hp : p'.1 = p.1) :
    x a p' = x b p := by subst hab; congr 1; exact Fin.ext hp

/-- The block-permutation linear equivalence $x \mapsto (x_{\pi(i)})_{i}$ on `VecSumRank E n`. -/
def sumRankPermEquiv (π : SumRankPermSubgroup n) : VecSumRank E n ≃ₗ[E] VecSumRank E n where
  toFun x i := x (π.1 i) ∘ Fin.cast (π.2 i).symm
  invFun y j := y (π.1⁻¹ j) ∘ Fin.cast ((π⁻¹).2 j).symm
  left_inv x := funext fun i ↦ funext fun k ↦ fun_fin_cast_eq x (π.1.apply_symm_apply i) k _ rfl
  right_inv y := funext fun i ↦ funext fun k ↦ fun_fin_cast_eq y (π.1.symm_apply_apply i) k _ rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem sumRankPermEquiv_apply (π : SumRankPermSubgroup n) (x : VecSumRank E n)
    (i : Fin t) : sumRankPermEquiv π x i = x (π.1 i) ∘ Fin.cast (π.2 i).symm := rfl

/-- The blockwise matrix right-action $x \mapsto (x_i A_i)_{i}$. -/
def sumRankBlockAct (A : ∀ i : Fin t, GL (Fin (n i)) F) : VecSumRank E n ≃ₗ[E] VecSumRank E n where
  toFun x i := x i ᵥ* (A i).1.map (algebraMap F E)
  invFun y i := y i ᵥ* (A i)⁻¹.1.map (algebraMap F E)
  left_inv x := funext fun i ↦ by
    dsimp only
    have h1 : (1 : Matrix (Fin (n i)) (Fin (n i)) F).map (algebraMap F E) = 1 := by
      ext j k; simp [Matrix.one_apply, apply_ite]
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      h1, Matrix.vecMul_one]
  right_inv y := funext fun i ↦ by
    dsimp only
    have h1 : (1 : Matrix (Fin (n i)) (Fin (n i)) F).map (algebraMap F E) = 1 := by
      ext j k; simp [Matrix.one_apply, apply_ite]
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      h1, Matrix.vecMul_one]
  map_add' _ _ := funext fun _ ↦ Matrix.add_vecMul _ _ _
  map_smul' c x := funext fun i ↦ Matrix.smul_vecMul c (x i) ((A i).1.map (algebraMap F E))

@[simp] theorem sumRankBlockAct_apply (A : ∀ i : Fin t, GL (Fin (n i)) F) (x : VecSumRank E n)
    (i : Fin t) : sumRankBlockAct A x i = x i ᵥ* (A i).1.map (algebraMap F E) := rfl

/-- The blockwise unit scaling $x \mapsto (a_i x_i)_i$. -/
def sumRankScaleEquiv (a : Fin t → Eˣ) : VecSumRank E n ≃ₗ[E] VecSumRank E n where
  toFun x i := (a i : E) • x i
  invFun y i := ((a i)⁻¹ : Eˣ).1 • y i
  left_inv x := funext fun i ↦ by simp [smul_smul]
  right_inv y := funext fun i ↦ by simp [smul_smul]
  map_add' _ _ := funext fun _ ↦ by simp [smul_add]
  map_smul' c _ := funext fun _ ↦ by simp [smul_comm c]

@[simp] theorem sumRankScaleEquiv_apply (a : Fin t → Eˣ) (x : VecSumRank E n) (i : Fin t) :
    sumRankScaleEquiv a x i = (a i : E) • x i := rfl

/-- The $E$-linear isometry induced by $(a, A, \pi)$: $x \mapsto (a_i x_{\pi(i)} A_i)_{i}$. -/
def sumRankIsoEquiv (a : Fin t → Eˣ) (A : ∀ i : Fin t, GL (Fin (n i)) F)
    (π : SumRankPermSubgroup n) : VecSumRank E n ≃ₗ[E] VecSumRank E n :=
  (sumRankPermEquiv π).trans ((sumRankBlockAct A).trans (sumRankScaleEquiv a))

@[simp] theorem sumRankIsoEquiv_apply (a : Fin t → Eˣ) (A : ∀ i : Fin t, GL (Fin (n i)) F)
    (π : SumRankPermSubgroup n) (x : VecSumRank E n) (i : Fin t) :
    sumRankIsoEquiv a A π x i =
      (a i : E) • ((x (π.1 i) ∘ Fin.cast (π.2 i).symm) ᵥ* (A i).1.map (algebraMap F E)) := rfl

/-- The $(A, \pi)$-isometry on `VecSumRank E n` with unit scalars $a = 1$. -/
def sumRankBlockPermAct (A : ∀ i : Fin t, GL (Fin (n i)) F) (π : SumRankPermSubgroup n) :
    VecSumRank E n ≃ₗ[E] VecSumRank E n := sumRankIsoEquiv 1 A π

@[simp] theorem sumRankBlockPermAct_apply (A : ∀ i : Fin t, GL (Fin (n i)) F)
    (π : SumRankPermSubgroup n) (x : VecSumRank E n) (i : Fin t) :
    sumRankBlockPermAct A π x i =
      (x (π.1 i) ∘ Fin.cast (π.2 i).symm) ᵥ* (A i).1.map (algebraMap F E) := by
  simp [sumRankBlockPermAct]

theorem sumRankIsoEquiv_one_one :
    sumRankIsoEquiv (F := F) (E := E) (n := n) 1 1 1 = LinearEquiv.refl E (VecSumRank E n) := by
  ext x i j; simp [Matrix.vecMul_one]

/-- Group homomorphism from `SumRankIsometryGroup F E n` into the linear automorphism group. -/
def sumRankIsometryGroupToLinearEquiv :
    SumRankIsometryGroup F E n →* (VecSumRank E n ≃ₗ[E] VecSumRank E n) where
  toFun g := sumRankIsoEquiv g.left.1 (fun i ↦ (g.left.2 i)⁻¹) g.right⁻¹
  map_one' := by ext x i j; simp [Matrix.vecMul_one]
  map_mul' g₁ g₂ := by
    ext x i j
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_apply_eq_comp,
      sumRankIsoEquiv_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
      sumRankPermAut_apply_fst, sumRankPermAut_apply_snd, Units.val_mul, _root_.mul_inv_rev]
    have hcomp_smul : ∀ (c : E) (v : Fin (n (g₁.right⁻¹.1 i)) → E)
        (f : Fin (n i) → Fin (n (g₁.right⁻¹.1 i))), (c • v) ∘ f = c • (v ∘ f) := fun _ _ _ ↦ rfl
    rw [Pi.smul_apply, hcomp_smul, smul_vecMul, smul_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Subgroup.coe_inv]
    congr 1
    rw [← map_inv, Matrix.map_mul, ← Matrix.vecMul_vecMul]
    simp only [vecMul, dotProduct, Finset.sum_mul, Matrix.map_apply, glCast_apply_val,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Fintype.sum_equiv (finCongr ((g₁.right⁻¹).2 i).symm) _ _ fun k ↦ by congr 2

private theorem vecRank_cast {a b : ℕ} (h : a = b) (v : Fin a → E) :
    vecRank F (v ∘ Fin.cast h.symm) = vecRank F v := by subst h; rfl

@[simp] theorem vecSumRankWeight_sumRankPermEquiv (π : SumRankPermSubgroup n)
    (x : VecSumRank E n) : vecSumRankWeight F (sumRankPermEquiv π x) = vecSumRankWeight F x := by
  simp only [vecSumRankWeight_def, sumRankPermEquiv_apply]; simp_rw [vecRank_cast (π.2 _)]
  exact Fintype.sum_equiv π.1 (fun i ↦ vecRank F (x (π.1 i))) (fun i ↦ vecRank F (x i))
    (fun _ ↦ rfl)

@[simp] theorem vecSumRankWeight_sumRankBlockAct (A : ∀ i : Fin t, GL (Fin (n i)) F)
    (x : VecSumRank E n) : vecSumRankWeight F (sumRankBlockAct A x) = vecSumRankWeight F x := by
  simp [vecSumRankWeight_def]

@[simp] theorem vecSumRankWeight_sumRankScaleEquiv (a : Fin t → Eˣ) (x : VecSumRank E n) :
    vecSumRankWeight F (sumRankScaleEquiv a x) = vecSumRankWeight F x :=
  Finset.sum_congr rfl fun i _ ↦ vecRank_smul (a i).ne_zero _

@[simp] theorem vecSumRankWeight_sumRankIsoEquiv (a : Fin t → Eˣ)
    (A : ∀ i : Fin t, GL (Fin (n i)) F) (π : SumRankPermSubgroup n) (x : VecSumRank E n) :
    vecSumRankWeight F (sumRankIsoEquiv a A π x) = vecSumRankWeight F x := by
  simp [sumRankIsoEquiv]

@[simp] theorem vecSumRankDist_sumRankIsoEquiv (a : Fin t → Eˣ)
    (A : ∀ i : Fin t, GL (Fin (n i)) F) (π : SumRankPermSubgroup n) (x y : VecSumRank E n) :
    vecSumRankDist F (sumRankIsoEquiv a A π x) (sumRankIsoEquiv a A π y) =
      vecSumRankDist F x y := by
  rw [vecSumRankDist_def, ← map_sub, vecSumRankWeight_sumRankIsoEquiv, vecSumRankDist_def]

theorem isLinearSumRankIsometry_iff_dist (T : VecSumRank E n ≃ₗ[E] VecSumRank E n) :
    (∀ x, vecSumRankWeight F (T x) = vecSumRankWeight F x) ↔
      ∀ x y, vecSumRankDist F (T x) (T y) = vecSumRankDist F x y :=
  ⟨fun h x y ↦ by rw [vecSumRankDist_def, ← map_sub, h, vecSumRankDist_def],
   fun h x ↦ by simpa only [vecSumRankDist_def, map_zero, sub_zero] using h x 0⟩

end Actions

section IsometryClassification

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem singleBlock_isometry {m : ℕ} (hm : 1 ≤ m) (L : (Fin m → E) ≃ₗ[E] (Fin m → E))
    (hL : ∀ v, vecRank F (L v) = vecRank F v) :
    ∃ (c : Eˣ) (A : GL (Fin m) F), ∀ v, L v = (c : E) • (v ᵥ* A.1.map (algebraMap F E)) := by
  let r₀ : Fin m := ⟨0, hm⟩
  have hex (r : Fin m) := vecRank_eq_one_iff_exists_smul_algebraMap
    ((hL (Pi.single r (1 : E))).trans (vecRank_piSingle_one r))
  choose c u hu0 hu using hex
  let c₀ : Eˣ := c r₀
  have hd_in_F (r : Fin m) : ∃ α : F, algebraMap F E α = ((c₀⁻¹ * c r : Eˣ) : E) := by
    by_cases hr : r = r₀; · subst hr; exact ⟨1, by simp [c₀]⟩
    let d : Eˣ := c₀⁻¹ * c r
    let w : Fin m → E := (c₀⁻¹ : E) • L (Pi.single r₀ (1 : E) + Pi.single r (1 : E))
    have hw1 : vecRank F w = 1 := by
      rw [vecRank_smul (inv_ne_zero c₀.ne_zero), hL]
      have hle : vecRank F (Pi.single r₀ (1 : E) + Pi.single r (1 : E) : Fin m → E) ≤ 1 := by
        have : (Pi.single r₀ (1 : E) + Pi.single r (1 : E) : Fin m → E) =
            algebraMap F E ∘ (Pi.single r₀ (1 : F) + Pi.single r (1 : F)) := by
          ext j; by_cases hj0 : j = r₀ <;> by_cases hjr : j = r <;>
            simp [hj0, hjr, hr, Ne.symm hr]
        rw [this]; exact vecRank_algebraMap_comp_le_one _
      have hpos : 0 < vecRank F (Pi.single r₀ (1 : E) + Pi.single r (1 : E) : Fin m → E) :=
        Nat.pos_of_ne_zero fun h0 ↦ by
          have h1 := congrFun (vecRank_eq_zero_iff.mp h0) r₀; simp [hr] at h1
      omega
    obtain ⟨cw, v, hv0, hvw⟩ := vecRank_eq_one_iff_exists_smul_algebraMap hw1
    have hvw_pt (s : Fin m) :
        algebraMap F E (u r₀ s) + (d : E) * algebraMap F E (u r s) =
          (cw : E) * algebraMap F E (v s) := by
      have hw_s := congrFun hvw s
      simp only [w, map_add, smul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hu r₀, hu r, Function.comp_apply] at hw_s
      dsimp only [c₀, d] at hw_s ⊢
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      linear_combination (norm := (field_simp [c₀.ne_zero]; ring)) hw_s
    by_cases hdet : ∃ s₁ s₂ : Fin m, v s₂ * u r s₁ - v s₁ * u r s₂ ≠ 0
    · obtain ⟨s₁, s₂, hden⟩ := hdet
      have hne : algebraMap F E (v s₂ * u r s₁ - v s₁ * u r s₂) ≠ 0 :=
        fun h0 ↦ hden ((algebraMap F E).injective (by simpa using h0))
      refine ⟨-(v s₂ * u r₀ s₁ - v s₁ * u r₀ s₂) * (v s₂ * u r s₁ - v s₁ * u r s₂)⁻¹,
        mul_right_cancel₀ hne ?_⟩
      rw [map_mul, map_neg, map_inv₀, mul_assoc, inv_mul_cancel₀ hne, mul_one,
        map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
      have h1 := hvw_pt s₁; have h2 := hvw_pt s₂
      linear_combination -(algebraMap F E (v s₂) * h1 - algebraMap F E (v s₁) * h2)
    · push Not at hdet
      obtain ⟨s₁, hs₁⟩ := Function.ne_iff.mp hv0; have hs₁' : v s₁ ≠ 0 := hs₁
      have hur_ne : u r s₁ ≠ 0 := fun hz ↦ hu0 r (funext fun s ↦ by
        have h := sub_eq_zero.mp (hdet s₁ s); rw [hz, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hs₁')
      let γF : F := u r s₁ * (v s₁)⁻¹
      have hγF0 : γF ≠ 0 := mul_ne_zero hur_ne (inv_ne_zero hs₁')
      let β : E := (cw : E) - (d : E) * algebraMap F E γF
      have hur_eq (s : Fin m) : u r s = γF * v s := by
        have h := sub_eq_zero.mp (hdet s₁ s)
        dsimp only [γF]; field_simp [hs₁']; linear_combination -h
      have hur₀_eq (s : Fin m) : algebraMap F E (u r₀ s) = β * algebraMap F E (v s) := by
        have h := hvw_pt s; rw [hur_eq s, map_mul] at h; dsimp only [β]; linear_combination h
      have hdep : (algebraMap F E γF * (c₀⁻¹ : E)) • L (Pi.single r₀ (1 : E)) -
          (β * (c r : E)⁻¹) • L (Pi.single r (1 : E)) = 0 := by
        ext s
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hu r₀, hu r,
          Function.comp_apply, hur₀_eq s, hur_eq s, map_mul]
        dsimp only [c₀]; field_simp [c₀.ne_zero, (c r).ne_zero]; ring
      have hlin : (algebraMap F E γF * (c₀⁻¹ : E)) • (Pi.single r₀ (1 : E) : Fin m → E) -
          (β * (c r : E)⁻¹) • (Pi.single r (1 : E) : Fin m → E) = 0 :=
        L.injective (by rw [map_sub, map_smul, map_smul, hdep, map_zero])
      have h0 := congrFun hlin r₀
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hr), smul_eq_mul, mul_one, mul_zero, sub_zero] at h0
      exact False.elim (mul_ne_zero (fun h ↦ hγF0 ((algebraMap F E).injective (by simpa using h)))
        (inv_ne_zero c₀.ne_zero) h0)
  choose α hα using hd_in_F
  let A₀ : Matrix (Fin m) (Fin m) F := Matrix.of fun r s ↦ α r * u r s
  have hL_basis (r : Fin m) :
      L (Pi.single r (1 : E)) = (c₀ : E) • (Pi.single r (1 : E) ᵥ* A₀.map (algebraMap F E)) := by
    ext s
    have hmul : (Pi.single r (1 : E) ᵥ* A₀.map (algebraMap F E)) s =
        algebraMap F E (α r * u r s) := by
      rw [vecMul, dotProduct, Finset.sum_eq_single r]
      · simp [A₀]
      · intro b _ hb; simp [hb]
      · simp
    rw [Pi.smul_apply, smul_eq_mul, hmul, map_mul, hα r, Units.val_mul, Units.val_inv_eq_inv_val]
    have hurs := congrFun (hu r) s
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hurs
    rw [hurs]; dsimp only [c₀]; field_simp [c₀.ne_zero]
  have hL_all (v : Fin m → E) : L v = (c₀ : E) • (v ᵥ* A₀.map (algebraMap F E)) := by
    have hv_sum : v = ∑ r : Fin m, v r • Pi.single r (1 : E) := by ext s; simp [Pi.single_apply]
    conv_lhs => rw [hv_sum, map_sum]
    simp_rw [map_smul, hL_basis, smul_comm _ (c₀ : E), ← Finset.smul_sum]; congr 1; ext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct,
      Matrix.map_apply, A₀, Matrix.of_apply, map_mul]
    have hinner (r : Fin m) :
        (∑ x : Fin m, (Pi.single r (1 : E) : Fin m → E) x *
          (algebraMap F E (α x) * algebraMap F E (u x s))) =
          algebraMap F E (α r) * algebraMap F E (u r s) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simp_rw [hinner]
  have hA₀_inj : Function.Injective A₀.vecMulLinear := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hwE : L (algebraMap F E ∘ w) = 0 := by
      rw [hL_all]; ext s
      have h0 := congrFun hw s
      simp only [Matrix.vecMulLinear_apply, vecMul, dotProduct, Pi.zero_apply] at h0
      simp [vecMul, dotProduct, Function.comp_apply, ← map_mul, ← map_sum, h0]
    have hw0 : algebraMap F E ∘ w = 0 := L.injective (by rw [hwE, map_zero])
    ext s; exact (algebraMap F E).injective (by simpa using congrFun hw0 s)
  have hA₀T_inj : Function.Injective (Matrix.transpose A₀).mulVecLin := by
    simpa [Matrix.mulVecLin_transpose] using hA₀_inj
  obtain ⟨AT, hAT⟩ := Matrix.mulVec_injective_iff_isUnit.mp hA₀T_inj
  have hdet : A₀.det ≠ 0 := by
    rw [← Matrix.det_transpose, ← hAT]; exact Matrix.GeneralLinearGroup.det_ne_zero AT
  exact ⟨c₀, Matrix.GeneralLinearGroup.mkOfDetNeZero A₀ hdet, hL_all⟩

private theorem sumRank_isometry_block_structure {t : ℕ} {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i)
    (T : VecSumRank E n ≃ₗ[E] VecSumRank E n)
    (hT : ∀ x, vecSumRankWeight F (T x) = vecSumRankWeight F x) :
    ∃ τ : Equiv.Perm (Fin t), (∀ i, n (τ i) = n i) ∧
      (∀ (i : Fin t) (v : Fin (n i) → E) (k : Fin t),
        k ≠ τ i → T (LinearMap.single E (fun j ↦ Fin (n j) → E) i v) k = 0) := by
  let stdVec (i : Fin t) (j : Fin (n i)) : VecSumRank E n :=
    LinearMap.single E (fun r ↦ Fin (n r) → E) i (Pi.single j 1)
  have hwt_std (i : Fin t) (j : Fin (n i)) : vecSumRankWeight F (stdVec i j) = 1 := by
    rw [vecSumRankWeight_def, Finset.sum_eq_single i]
    · simp [stdVec, vecRank_piSingle_one]
    · intro r _ hri; simp [stdVec, hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hT_single_rk (i : Fin t) (j : Fin (n i)) :
      ∃ k : Fin t, vecRank F (T (stdVec i j) k) = 1 ∧ ∀ k' ≠ k, T (stdVec i j) k' = 0 := by
    have hsum : ∑ k : Fin t, vecRank F (T (stdVec i j) k) = 1 := by
      rw [← vecSumRankWeight_def (F := F), hT, hwt_std]
    obtain ⟨k, hk1, hk0⟩ := nat_sum_eq_one_iff hsum
    exact ⟨k, hk1, fun k' hk' ↦ vecRank_eq_zero_iff.mp (hk0 k' hk')⟩
  choose κ hκ1 hκ0 using hT_single_rk
  let τFun (i : Fin t) : Fin t := κ i ⟨0, hn i⟩
  have hκ_const (i : Fin t) (j : Fin (n i)) : κ i j = τFun i := by
    by_contra hne
    let j₀ : Fin (n i) := ⟨0, hn i⟩
    have hj : j ≠ j₀ := fun heq ↦ hne (by subst heq; rfl)
    let x := stdVec i j₀ + stdVec i j
    have hx_wt : vecSumRankWeight F x = 1 := by
      rw [vecSumRankWeight_def, Finset.sum_eq_single i]
      · have hx_i : x i = algebraMap F E ∘ (Pi.single j₀ (1 : F) + Pi.single j (1 : F)) := by
          ext s; by_cases hs₀ : s = j₀ <;> by_cases hs : s = j <;>
            simp [x, stdVec, hs₀, hs, hj, hj.symm]
        have hle : vecRank F (x i) ≤ 1 := hx_i ▸ vecRank_algebraMap_comp_le_one _
        have hne0 : x i ≠ 0 := fun h0 ↦ by
          have := congrFun h0 j₀; simp [x, stdVec, hj.symm] at this
        have hpos : 0 < vecRank F (x i) :=
          Nat.pos_of_ne_zero (fun h0 ↦ hne0 (vecRank_eq_zero_iff.mp h0))
        omega
      · intro r _ hri; simp [x, stdVec, hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hTx_wt : 2 ≤ vecSumRankWeight F (T x) := by
      rw [vecSumRankWeight_def]
      have hT1 : vecRank F (T x (τFun i)) = 1 := by
        simp only [x, map_add, Pi.add_apply, hκ0 i j (τFun i) (Ne.symm hne), add_zero]
        exact hκ1 i j₀
      have hT2 : vecRank F (T x (κ i j)) = 1 := by
        simp only [x, map_add, Pi.add_apply, hκ0 i j₀ (κ i j) hne, zero_add]; exact hκ1 i j
      calc 2 = ∑ k ∈ ({τFun i, κ i j} : Finset (Fin t)), vecRank F (T x k) := by
            rw [Finset.sum_pair (Ne.symm hne), hT1, hT2]
        _ ≤ ∑ k : Fin t, vecRank F (T x k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have heq := hT x; omega
  have hτ_inj : Function.Injective τFun := by
    intro i₁ i₂ hτeq; by_contra hi_ne
    let k := τFun i₁; let j₁ : Fin (n i₁) := ⟨0, hn i₁⟩; let j₂ : Fin (n i₂) := ⟨0, hn i₂⟩
    have h1_rk : vecRank F (T (stdVec i₁ j₁) k) = 1 := by
      rw [show k = κ i₁ j₁ from (hκ_const i₁ j₁).symm]; exact hκ1 i₁ j₁
    have h2_rk : vecRank F (T (stdVec i₂ j₂) k) = 1 := by
      rw [show k = κ i₂ j₂ from ((hκ_const i₂ j₂).trans hτeq.symm).symm]; exact hκ1 i₂ j₂
    obtain ⟨c₁, u₁, -, hu₁⟩ := vecRank_eq_one_iff_exists_smul_algebraMap h1_rk
    obtain ⟨c₂, u₂, -, hu₂⟩ := vecRank_eq_one_iff_exists_smul_algebraMap h2_rk
    let x : VecSumRank E n := (c₁⁻¹ : Eˣ).1 • stdVec i₁ j₁ - (c₂⁻¹ : Eˣ).1 • stdVec i₂ j₂
    have hx_wt : vecSumRankWeight F x = 2 := by
      rw [vecSumRankWeight_def, ← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin t)))
        (fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [x, stdVec, hr.1, hr.2]), Finset.sum_pair hi_ne]
      have hxi₁ : x i₁ = (c₁⁻¹ : Eˣ).1 • Pi.single j₁ (1 : E) := by
        ext s; simp [x, stdVec, Ne.symm hi_ne]
      have hxi₂ : x i₂ = -((c₂⁻¹ : Eˣ).1 • Pi.single j₂ (1 : E)) := by
        ext s; simp [x, stdVec, hi_ne]
      rw [hxi₁, hxi₂, vecRank_smul (Units.ne_zero _), vecRank_neg,
        vecRank_smul (Units.ne_zero _), vecRank_piSingle_one, vecRank_piSingle_one]
    have hTx_wt : vecSumRankWeight F (T x) ≤ 1 := by
      rw [vecSumRankWeight_def, Finset.sum_eq_single k]
      · have hTx_k : T x k = algebraMap F E ∘ (u₁ - u₂) := by
          simp only [x, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hu₁, hu₂]
          ext s; simp [smul_smul, sub_eq_add_neg]
        rw [hTx_k]; exact vecRank_algebraMap_comp_le_one _
      · intro r _ hrk
        have h1 : T (stdVec i₁ j₁) r = 0 := hκ0 i₁ j₁ r ((hκ_const i₁ j₁).symm ▸ hrk)
        have h2 : T (stdVec i₂ j₂) r = 0 := hκ0 i₂ j₂ r (by simpa [τFun, k, hτeq] using hrk)
        simp [x, h1, h2]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have heq := hT x; omega
  let τ : Equiv.Perm (Fin t) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hT_supp (i : Fin t) (v : Fin (n i) → E) (k : Fin t) (hk : k ≠ τ i) :
      T (LinearMap.single E (fun j ↦ Fin (n j) → E) i v) k = 0 := by
    have hv_sum : LinearMap.single E (fun j ↦ Fin (n j) → E) i v =
        ∑ j : Fin (n i), v j • stdVec i j := by
      ext r s; simp only [LinearMap.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        stdVec]
      by_cases hr : r = i
      · subst hr; simp [Pi.single_apply]
      · simp [hr]
    rw [hv_sum, map_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, hκ0 i j k (by rw [hκ_const i j]; exact hk), smul_zero]
  have hle_n (i : Fin t) : n i ≤ n (τ i) := by
    let S₁ := LinearMap.range (LinearMap.single E (fun j ↦ Fin (n j) → E) i)
    let S₂ := LinearMap.range (LinearMap.single E (fun j ↦ Fin (n j) → E) (τ i))
    have hmap : S₁.map T.toLinearMap ≤ S₂ := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨T (LinearMap.single E (fun j ↦ Fin (n j) → E) i v) (τ i), ?_⟩
      ext k s; by_cases hk : k = τ i; · subst hk; simp
      · have h0 := congrFun (hT_supp i v k hk) s; simpa [hk] using h0.symm
    have hinj (r : Fin t) : Function.Injective (LinearMap.single E (fun j ↦ Fin (n j) → E) r) :=
      fun u v h ↦ funext fun s ↦ by simpa using congrFun (congrFun h r) s
    rw [← Fintype.card_fin (n i), ← Module.finrank_fintype_fun_eq_card E,
      ← LinearMap.finrank_range_of_inj (hinj i), ← Fintype.card_fin (n (τ i)),
      ← Module.finrank_fintype_fun_eq_card E, ← LinearMap.finrank_range_of_inj (hinj (τ i)),
      ← T.finrank_map_eq S₁]
    exact Submodule.finrank_mono hmap
  have hsum_n : ∑ i : Fin t, n i = ∑ i : Fin t, n (τ i) :=
    (Fintype.sum_equiv τ _ n (fun _ ↦ rfl)).symm
  have heq_n := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle_n i)).mp hsum_n
  exact ⟨τ, fun i ↦ (heq_n i (Finset.mem_univ i)).symm, hT_supp⟩

/-- **Theorem 2.4 (`isLinearSumRankIsometry_iff_exists_action`)**: for positive block lengths, an
$E$-linear equivalence preserves sum-rank weight iff it is induced by some `(a, A, π)`. -/
theorem isLinearSumRankIsometry_iff_exists_action {t : ℕ} {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i)
    (T : VecSumRank E n ≃ₗ[E] VecSumRank E n) :
    (∀ x, vecSumRankWeight F (T x) = vecSumRankWeight F x) ↔
      ∃ (a : Fin t → Eˣ) (A : ∀ i : Fin t, GL (Fin (n i)) F) (π : SumRankPermSubgroup n),
        T = sumRankIsoEquiv a A π := by
  constructor
  · intro hT
    obtain ⟨τ, hτn, hT_supp⟩ := sumRank_isometry_block_structure hn T hT
    let π : SumRankPermSubgroup n :=
      ⟨τ.symm, fun i ↦ (hτn (τ.symm i)).symm.trans (congrArg n (τ.apply_symm_apply i))⟩
    have hblock (k : Fin t) :
        ∃ (c : Eˣ) (A : GL (Fin (n k)) F),
          ∀ v : Fin (n k) → E,
            T (LinearMap.single E (fun j ↦ Fin (n j) → E) (π.1 k) (v ∘ Fin.cast (π.2 k))) k =
              (c : E) • (v ᵥ* A.1.map (algebraMap F E)) := by
      let i := π.1 k
      have hiτ : τ i = k := τ.apply_symm_apply k
      let liftK : (Fin (n k) → E) →ₗ[E] VecSumRank E n :=
        (LinearMap.single E (fun j ↦ Fin (n j) → E) i).comp
          (LinearEquiv.funCongrLeft E E (finCongr (π.2 k))).toLinearMap
      let L : (Fin (n k) → E) →ₗ[E] (Fin (n k) → E) :=
        (LinearMap.proj (R := E) (φ := fun j ↦ Fin (n j) → E) k).comp (T.toLinearMap.comp liftK)
      have hL_inj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]; intro v hv
        have hTv0 : T (liftK v) = 0 := by
          ext r s; by_cases hr : r = k; · subst hr; exact congrFun hv s
          · exact congrFun (hT_supp i _ r (hiτ.symm ▸ hr)) s
        have hkv0 : liftK v = 0 := T.injective (by rw [hTv0, map_zero])
        ext s; simpa [liftK] using congrFun (congrFun hkv0 i) (Fin.cast (π.2 k).symm s)
      let Leq : (Fin (n k) → E) ≃ₗ[E] (Fin (n k) → E) :=
        LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
      have hLeq_rk (v : Fin (n k) → E) : vecRank F (Leq v) = vecRank F v := by
        have hwt1 : vecSumRankWeight F (T (liftK v)) = vecRank F (Leq v) := by
          rw [vecSumRankWeight_def, Finset.sum_eq_single k]
          · rfl
          · intro r _ hrk
            have h0 := hT_supp i (v ∘ Fin.cast (π.2 k)) r (hiτ.symm ▸ hrk)
            change vecRank F (T (LinearMap.single E (fun j ↦ Fin (n j) → E) i
              (v ∘ Fin.cast (π.2 k))) r) = 0
            rw [h0, vecRank_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        have hwt2 : vecSumRankWeight F (liftK v) = vecRank F v := by
          rw [vecSumRankWeight_def, Finset.sum_eq_single i]
          · have hli : liftK v i = v ∘ Fin.cast (π.2 k) := by
              simp only [liftK, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same,
                LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
              rfl
            rw [hli]; exact vecRank_cast (π.2 k).symm v
          · intro r _ hri; simp [liftK, hri]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [← hwt1, hT, hwt2]
      exact singleBlock_isometry (hn k) Leq hLeq_rk
    choose a A hA using hblock
    refine ⟨a, A, π, LinearEquiv.ext fun x ↦ funext fun k ↦ ?_⟩
    classical
    have h0 : x = ∑ i : Fin t, LinearMap.single E (fun j ↦ Fin (n j) → E) i (x i) :=
      (Finset.univ_sum_single x).symm
    have hx_perm : x = ∑ k' : Fin t,
        LinearMap.single E (fun j ↦ Fin (n j) → E) (π.1 k') (x (π.1 k')) := by
      conv_lhs => rw [h0]
      exact (Fintype.sum_equiv π.1
        (fun k' ↦ LinearMap.single E (fun j ↦ Fin (n j) → E) (π.1 k') (x (π.1 k')))
        (fun i ↦ LinearMap.single E (fun j ↦ Fin (n j) → E) i (x i)) (fun _ ↦ rfl)).symm
    conv_lhs => rw [hx_perm, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · have hcast : x (π.1 k) = (x (π.1 k) ∘ Fin.cast (π.2 k).symm) ∘ Fin.cast (π.2 k) := by
        ext s; simp
      have h1 := hA k (x (π.1 k) ∘ Fin.cast (π.2 k).symm)
      conv_lhs => rw [hcast]
      simpa [sumRankIsoEquiv_apply] using h1
    · intro k' _ hk'; exact hT_supp (π.1 k') (x (π.1 k')) k (by simpa [π] using hk'.symm)
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · rintro ⟨a, A, π, rfl⟩ x; exact vecSumRankWeight_sumRankIsoEquiv a A π x

theorem isLinearSumRankIsometry_iff_exists_group {t : ℕ} {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i)
    (T : VecSumRank E n ≃ₗ[E] VecSumRank E n) :
    (∀ x, vecSumRankWeight F (T x) = vecSumRankWeight F x) ↔
      ∃ g : SumRankIsometryGroup F E n, T = sumRankIsometryGroupToLinearEquiv g := by
  rw [isLinearSumRankIsometry_iff_exists_action hn]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨g.left.1, fun i ↦ (g.left.2 i)⁻¹, g.right⁻¹, hg⟩⟩
  rintro ⟨a, A, π, rfl⟩
  refine ⟨⟨(a, fun i ↦ (A i)⁻¹), π⁻¹⟩, ?_⟩
  ext x i j; simp [sumRankIsometryGroupToLinearEquiv]

end IsometryClassification

/-- Two codes $C_1, C_2 \le \mathrm{VecSumRank}\,E\,n$ are *sum-rank equivalent* if an $E$-linear
weight-preserving equivalence maps $C_1$ onto $C_2$. -/
def AreSumRankEquivalent (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C₁ C₂ : Submodule E (VecSumRank E n)) : Prop :=
  ∃ T : VecSumRank E n ≃ₗ[E] VecSumRank E n,
    (∀ x, vecSumRankWeight F (T x) = vecSumRankWeight F x) ∧ C₁.map T.toLinearMap = C₂

section EquivalenceLemmas

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem areSumRankEquivalent_def {t : ℕ} {n : Fin t → ℕ}
    (C₁ C₂ : Submodule E (VecSumRank E n)) :
    AreSumRankEquivalent F C₁ C₂ ↔
      ∃ T : VecSumRank E n ≃ₗ[E] VecSumRank E n,
        (∀ x, vecSumRankWeight F (T x) = vecSumRankWeight F x) ∧ C₁.map T.toLinearMap = C₂ :=
  Iff.rfl

theorem areSumRankEquivalent_iff_exists_isoEquiv {t : ℕ} {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i)
    (C₁ C₂ : Submodule E (VecSumRank E n)) :
    AreSumRankEquivalent F C₁ C₂ ↔
      ∃ (a : Fin t → Eˣ) (A : ∀ i : Fin t, GL (Fin (n i)) F) (π : SumRankPermSubgroup n),
        C₁.map (sumRankIsoEquiv a A π).toLinearMap = C₂ := by
  constructor
  · rintro ⟨T, hT, hmap⟩
    obtain ⟨a, A, π, rfl⟩ := (isLinearSumRankIsometry_iff_exists_action hn T).mp hT
    exact ⟨a, A, π, hmap⟩
  · rintro ⟨a, A, π, hmap⟩
    exact ⟨sumRankIsoEquiv a A π, vecSumRankWeight_sumRankIsoEquiv a A π, hmap⟩

theorem AreSumRankEquivalent.refl {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) : AreSumRankEquivalent F C C :=
  ⟨LinearEquiv.refl E _, fun _ ↦ rfl, Submodule.map_id C⟩

theorem AreSumRankEquivalent.symm {t : ℕ} {n : Fin t → ℕ}
    {C₁ C₂ : Submodule E (VecSumRank E n)} (h : AreSumRankEquivalent F C₁ C₂) :
    AreSumRankEquivalent F C₂ C₁ := by
  obtain ⟨T, hT, rfl⟩ := h
  refine ⟨T.symm, fun x ↦ (hT (T.symm x)).symm.trans (by simp), ?_⟩
  rw [← Submodule.map_comp, show T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id from
    LinearMap.ext fun x ↦ T.symm_apply_apply x, Submodule.map_id]

theorem AreSumRankEquivalent.trans {t : ℕ} {n : Fin t → ℕ}
    {C₁ C₂ C₃ : Submodule E (VecSumRank E n)}
    (h₁₂ : AreSumRankEquivalent F C₁ C₂) (h₂₃ : AreSumRankEquivalent F C₂ C₃) :
    AreSumRankEquivalent F C₁ C₃ := by
  obtain ⟨T₁, hT₁, rfl⟩ := h₁₂; obtain ⟨T₂, hT₂, rfl⟩ := h₂₃
  refine ⟨T₁.trans T₂, fun x ↦ (hT₂ (T₁ x)).trans (hT₁ x), ?_⟩
  rw [← Submodule.map_comp]; rfl

theorem AreSumRankEquivalent.finrank_eq {t : ℕ} {n : Fin t → ℕ}
    {C₁ C₂ : Submodule E (VecSumRank E n)} (h : AreSumRankEquivalent F C₁ C₂) :
    Module.finrank E C₁ = Module.finrank E C₂ := by
  obtain ⟨T, _, rfl⟩ := h; exact (T.finrank_map_eq C₁).symm

theorem AreSumRankEquivalent.vecCodeMinDist_eq {t : ℕ} {n : Fin t → ℕ}
    {C₁ C₂ : Submodule E (VecSumRank E n)} (h : AreSumRankEquivalent F C₁ C₂) :
    vecCodeMinDist F C₁ = vecCodeMinDist F C₂ := by
  obtain ⟨T, hT, rfl⟩ := h
  simp only [vecCodeMinDist_def]; congr 1; ext w
  refine ⟨fun ⟨x, hx, hx0, hwt⟩ ↦ ⟨T x, Submodule.mem_map_of_mem hx,
      fun h0 ↦ hx0 (T.injective (by simpa using h0)), hwt ▸ hT x⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy0, hwt⟩ ↦ ⟨x, hx, fun h0 ↦ hy0 (by simp [h0]), hwt ▸ (hT x).symm⟩⟩

end EquivalenceLemmas

end IsometryGroup

end Papers.arxiv_2112_04989
