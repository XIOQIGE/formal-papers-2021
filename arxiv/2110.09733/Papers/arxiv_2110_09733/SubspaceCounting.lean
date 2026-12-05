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

public import Papers.arxiv_2110_09733.Stabilizer
public import Papers.arxiv_2110_09733.Subspaces
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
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
# `GL (Fin n) (ZMod 2)` Flag Transitivity, Subspace Counting, and Two-Copy Verification

Provides the linear-algebraic and subspace-counting foundation used by `SchurNoCloning`,
`SuperspaceHybrid`, `AaronsonChristiano`, and `SimpleFQM`:

* `stdCoordSubspace n d` (`{x : Vec n | ∀ i, d ≤ i.1 → x i = 0}`) with membership and dimension API.
* `exists_gl_mapSubspace_flag`, `exists_gl_mapSubspace_eq`, and `exists_gl_fixing_subspace_vec`.
* Exact counting formulas `card_linIndep_in_subspaceZ2`, `card_subspaces_le_mul_gl`,
  `card_superspaces_eq`, `prob_subspace_contains_le`, and `prob_superspace_contains_vec`.
* The two-copy full verification projector `twoCopyAcceptOp A` and acceptance probability
  `twoCopyAcceptProb A Φ`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Quantum
open scoped BigOperators

/-! ### Standard coordinate subspace and `GL (Fin n) (ZMod 2)` flag transitivity -/

/-- Standard `d`-dimensional coordinate subspace `{x : Vec n | ∀ i, d ≤ i.1 → x i = 0}`. -/
def stdCoordSubspace (n d : ℕ) : SubspaceZ2 n where
  carrier := {x : Vec n | ∀ i : Fin n, d ≤ i.1 → x i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i hi := by simp [hx i hi]

theorem mem_stdCoordSubspace_iff {n d : ℕ} {x : Vec n} :
    x ∈ stdCoordSubspace n d ↔ ∀ i : Fin n, d ≤ i.1 → x i = 0 := Iff.rfl

theorem finrank_stdCoordSubspace {n d : ℕ} (hd : d ≤ n) :
    Module.finrank (ZMod 2) (stdCoordSubspace n d) = d := by
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] stdCoordSubspace n d :=
    { toFun := fun v =>
        ⟨fun i => if h : i.1 < d then v ⟨i.1, h⟩ else 0,
         fun i hi => by simp [Nat.not_lt.mpr hi]⟩
      invFun := fun x i => x.1 ⟨i.1, lt_of_lt_of_le i.2 hd⟩
      map_add' := fun u v => by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c v => by ext i; dsimp; split_ifs <;> simp
      left_inv := fun v => by ext i; simp [i.2]
      right_inv := fun x => by
        ext i; dsimp; split_ifs with h
        · rfl
        · exact (x.2 i (Nat.le_of_not_lt h)).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Build an invertible matrix in `GL (Fin n) (ZMod 2)` from a `ZMod 2`-linear equivalence of
`Vec n`. -/
private noncomputable def linearEquivToGL {n : ℕ} (e : Vec n ≃ₗ[ZMod 2] Vec n) :
    GL (Fin n) (ZMod 2) where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

private theorem linearEquivToGL_mulVec {n : ℕ} (e : Vec n ≃ₗ[ZMod 2] Vec n) (x : Vec n) :
    (linearEquivToGL e).val *ᵥ x = e x := by
  change Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap) x = e x
  rw [Matrix.toLin'_toMatrix']
  rfl

/-- Given a flag `L ≤ C` of subspaces of `ℤ₂ⁿ` with `dim L = a` and `dim C = b`, there exists an
invertible matrix `M ∈ GL (Fin n) (ZMod 2)` mapping `stdCoordSubspace n a` to `L` and
`stdCoordSubspace n b` to `C`. -/
theorem exists_gl_mapSubspace_flag {n a b : ℕ} {L C : SubspaceZ2 n} (hab : a ≤ b) (hb : b ≤ n)
    (hL : Module.finrank (ZMod 2) L = a) (hC : Module.finrank (ZMod 2) C = b) (hLC : L ≤ C) :
    ∃ M : GL (Fin n) (ZMod 2),
      mapSubspace M (stdCoordSubspace n a) = L ∧ mapSubspace M (stdCoordSubspace n b) = C := by
  classical
  by_cases hn : n = 0
  · subst hn
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    refine ⟨1, ?_, ?_⟩
    · apply Submodule.eq_of_le_of_finrank_eq
      · intro x _; have hx0 : x = 0 := by ext i; exact Fin.elim0 i
        rw [hx0]; exact L.zero_mem
      · rw [mapSubspace_one, finrank_stdCoordSubspace le_rfl, hL]
    · apply Submodule.eq_of_le_of_finrank_eq
      · intro x _; have hx0 : x = 0 := by ext i; exact Fin.elim0 i
        rw [hx0]; exact C.zero_mem
      · rw [mapSubspace_one, finrank_stdCoordSubspace le_rfl, hC]
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨Lcomp, hLcomp⟩ := Submodule.exists_isCompl (L.comap C.subtype)
  set K : SubspaceZ2 n := Lcomp.map C.subtype
  have hLK_disj : Disjoint L K := by
    rw [Submodule.disjoint_def]
    intro x hxL hxK
    rcases Submodule.mem_map.mp hxK with ⟨⟨y, hyC⟩, hyLcomp, hyx⟩
    dsimp at hyx
    subst hyx
    have hmem : (⟨y, hyC⟩ : C) ∈ L.comap C.subtype ⊓ Lcomp := ⟨hxL, hyLcomp⟩
    rw [hLcomp.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hLK_sup : L ⊔ K = C := by
    apply le_antisymm
    · exact sup_le hLC (Submodule.map_le_iff_le_comap.mpr fun x _ => x.2)
    · intro x hxC
      have htop : (⟨x, hxC⟩ : C) ∈ (L.comap C.subtype) ⊔ Lcomp := by
        rw [hLcomp.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
      have hsum : u.1 + v.1 = x := congrArg Subtype.val huv
      rw [← hsum]
      exact Submodule.add_mem_sup hu (Submodule.mem_map_of_mem hv)
  have hK_dim : Module.finrank (ZMod 2) K = b - a := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq L K
    rw [hLK_sup, hLK_disj.eq_bot, finrank_bot, add_zero, hL, hC] at hmod
    omega
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl C
  have hQ_dim : Module.finrank (ZMod 2) Q = n - b := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq C Q
    rw [hQ.sup_eq_top, hQ.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hC] at hmod
    omega
  let bL : Module.Basis (Fin a) (ZMod 2) L :=
    (Module.finBasis (ZMod 2) L).reindex (finCongr hL)
  let bK : Module.Basis (Fin (b - a)) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hK_dim)
  let bQ : Module.Basis (Fin (n - b)) (ZMod 2) Q :=
    (Module.finBasis (ZMod 2) Q).reindex (finCongr hQ_dim)
  let v : Fin n → Vec n := fun i =>
    if h1 : i.1 < a then (bL ⟨i.1, h1⟩).1
    else if h2 : i.1 < b then (bK ⟨i.1 - a, by omega⟩).1
    else (bQ ⟨i.1 - b, by have := i.isLt; omega⟩).1
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set sL : Vec n := ∑ i : Fin n with i.1 < a, c i • v i
    set sK : Vec n := ∑ i : Fin n with ¬ i.1 < a ∧ i.1 < b, c i • v i
    set sQ : Vec n := ∑ i : Fin n with ¬ i.1 < a ∧ ¬ i.1 < b, c i • v i
    have hsL : sL ∈ L := Submodule.sum_mem L fun i hi => by
      have h1 : i.1 < a := (mem_filter.mp hi).2
      refine L.smul_mem _ ?_
      simp only [v, h1, ↓reduceDIte]
      exact (bL ⟨i.1, h1⟩).2
    have hsK : sK ∈ K := Submodule.sum_mem K fun i hi => by
      rcases (mem_filter.mp hi).2 with ⟨h1, h2⟩
      refine K.smul_mem _ ?_
      simp only [v, h1, h2, ↓reduceDIte]
      exact (bK ⟨i.1 - a, by omega⟩).2
    have hsQ : sQ ∈ Q := Submodule.sum_mem Q fun i hi => by
      rcases (mem_filter.mp hi).2 with ⟨h1, h2⟩
      refine Q.smul_mem _ ?_
      simp only [v, h1, h2, ↓reduceDIte]
      exact (bQ ⟨i.1 - b, by have := i.isLt; omega⟩).2
    have hsplit : sL + sK + sQ = 0 := by
      have h1 : ∑ i : Fin n, c i • v i = sL + sK + sQ := by
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < a)]
        rw [← sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n => ¬ i.1 < a)
          (fun i : Fin n => i.1 < b)]
        simp only [sL, sK, sQ, filter_filter, add_assoc]
      rw [← h1, hc]
    have hCmem : sL + sK ∈ C := by
      rw [← hLK_sup]
      exact Submodule.add_mem_sup hsL hsK
    have hCQ0 : sL + sK = 0 ∧ sQ = 0 := by
      have hneg : sL + sK = -sQ := eq_neg_of_add_eq_zero_left hsplit
      have h0 : sL + sK = 0 := by
        have : sL + sK ∈ C ⊓ Q := ⟨hCmem, hneg ▸ Q.neg_mem hsQ⟩
        rwa [hQ.inf_eq_bot, Submodule.mem_bot] at this
      exact ⟨h0, by rw [h0, zero_add] at hsplit; exact hsplit⟩
    have hLK0 : sL = 0 ∧ sK = 0 := by
      have hneg : sL = -sK := eq_neg_of_add_eq_zero_left hCQ0.1
      have h0 : sL = 0 := by
        have : sL ∈ L ⊓ K := ⟨hsL, hneg ▸ K.neg_mem hsK⟩
        rwa [hLK_disj.eq_bot, Submodule.mem_bot] at this
      exact ⟨h0, by rw [h0, zero_add] at hCQ0; exact hCQ0.1⟩
    intro i
    by_cases h1 : i.1 < a
    · have hsumL : ∑ j : Fin a, c ⟨j.1, by have := j.isLt; omega⟩ • bL j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hLK0.1]
        symm
        refine Finset.sum_bij
          (fun k hk => (⟨k.1, (mem_filter.mp hk).2⟩ : Fin a)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro k₁ _ k₂ _ hk
          exact Fin.ext (congrArg (Fin.val : Fin a → ℕ) hk)
        · intro j _
          exact ⟨⟨j.1, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, Fin.ext rfl⟩
        · intro k hk
          have hk1 : k.1 < a := (mem_filter.mp hk).2
          simp only [v, hk1, ↓reduceDIte, Submodule.coe_smul_of_tower]
      exact Fintype.linearIndependent_iff.mp bL.linearIndependent
        (fun j : Fin a => c ⟨j.1, by have := j.isLt; omega⟩) hsumL ⟨i.1, h1⟩
    · by_cases h2 : i.1 < b
      · have hsumK : ∑ j : Fin (b - a), c ⟨a + j.1, by have := j.isLt; omega⟩ • bK j = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hLK0.2]
          symm
          refine Finset.sum_bij
            (fun k hk => (⟨k.1 - a, by have := (mem_filter.mp hk).2; omega⟩ : Fin (b - a)))
            ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro k₁ hk₁ k₂ hk₂ hk
            have h₁ := (mem_filter.mp hk₁).2
            have h₂ := (mem_filter.mp hk₂).2
            have hval := congrArg (Fin.val : Fin (b - a) → ℕ) hk
            dsimp at hval
            exact Fin.ext (by omega)
          · intro j _
            have hj := j.isLt
            refine ⟨⟨a + j.1, by omega⟩,
              mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro k hk
            rcases (mem_filter.mp hk).2 with ⟨hk1, hk2⟩
            have hidx : (⟨a + (k.1 - a), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
            simp only [v, hk1, hk2, ↓reduceDIte, Submodule.coe_smul_of_tower, hidx]
        have := Fintype.linearIndependent_iff.mp bK.linearIndependent
          (fun j : Fin (b - a) => c ⟨a + j.1, by have := j.isLt; omega⟩) hsumK ⟨i.1 - a, by omega⟩
        have hidx : (⟨a + (i.1 - a), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rwa [hidx] at this
      · have hiLt := i.isLt
        have hsumQ : ∑ j : Fin (n - b), c ⟨b + j.1, by have := j.isLt; omega⟩ • bQ j = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hCQ0.2]
          symm
          refine Finset.sum_bij
            (fun k hk => (⟨k.1 - b, by have := k.isLt; have := (mem_filter.mp hk).2; omega⟩ :
              Fin (n - b))) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro k₁ hk₁ k₂ hk₂ hk
            have h₁ := (mem_filter.mp hk₁).2
            have h₂ := (mem_filter.mp hk₂).2
            have hval := congrArg (Fin.val : Fin (n - b) → ℕ) hk
            dsimp at hval
            exact Fin.ext (by omega)
          · intro j _
            have hj := j.isLt
            refine ⟨⟨b + j.1, by omega⟩,
              mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro k hk
            rcases (mem_filter.mp hk).2 with ⟨hk1, hk2⟩
            have hkLt := k.isLt
            have hidx : (⟨b + (k.1 - b), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
            simp only [v, hk1, hk2, ↓reduceDIte, Submodule.coe_smul_of_tower, hidx]
        have := Fintype.linearIndependent_iff.mp bQ.linearIndependent
          (fun j : Fin (n - b) => c ⟨b + j.1, by have := j.isLt; omega⟩)
          hsumQ ⟨i.1 - b, by omega⟩
        have hidx : (⟨b + (i.1 - b), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rwa [hidx] at this
  let bStd : Module.Basis (Fin n) (ZMod 2) (Vec n) := Pi.basisFun (ZMod 2) (Fin n)
  let bV : Module.Basis (Fin n) (ZMod 2) (Vec n) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)
  let e : Vec n ≃ₗ[ZMod 2] Vec n := bStd.equiv bV (Equiv.refl (Fin n))
  let M : GL (Fin n) (ZMod 2) := linearEquivToGL e
  have hM_apply : ∀ x : Vec n, M.val *ᵥ x = ∑ i : Fin n, x i • v i := by
    intro x
    rw [linearEquivToGL_mulVec]
    have hx : x = ∑ i : Fin n, x i • bStd i := by
      simpa [bStd, Pi.basisFun_repr] using (bStd.sum_repr x).symm
    conv_lhs => rw [hx]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    simp [e, bV]
  refine ⟨M, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      have hx := mem_stdCoordSubspace_iff.mp ((mem_mapSubspace_iff M _ y).mp hy)
      have hy_eq : y = M.val *ᵥ ((M⁻¹).val *ᵥ y) := by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [hy_eq, hM_apply]
      refine Submodule.sum_mem L fun i _ => ?_
      by_cases hi : i.1 < a
      · refine L.smul_mem _ ?_
        simp only [v, hi, ↓reduceDIte]
        exact (bL ⟨i.1, hi⟩).2
      · rw [hx i (Nat.le_of_not_lt hi), zero_smul]
        exact L.zero_mem
    · rw [finrank_mapSubspace, finrank_stdCoordSubspace (le_trans hab hb), hL]
  · apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      have hx := mem_stdCoordSubspace_iff.mp ((mem_mapSubspace_iff M _ y).mp hy)
      have hy_eq : y = M.val *ᵥ ((M⁻¹).val *ᵥ y) := by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [hy_eq, hM_apply]
      refine Submodule.sum_mem C fun i _ => ?_
      by_cases h1 : i.1 < a
      · refine C.smul_mem _ (hLC ?_)
        simp only [v, h1, ↓reduceDIte]
        exact (bL ⟨i.1, h1⟩).2
      · by_cases h2 : i.1 < b
        · refine C.smul_mem _ ?_
          simp only [v, h1, h2, ↓reduceDIte]
          have hmem : (bK ⟨i.1 - a, by omega⟩).1 ∈ L ⊔ K :=
            Submodule.mem_sup_right (bK ⟨i.1 - a, by omega⟩).2
          rwa [hLK_sup] at hmem
        · rw [hx i (Nat.le_of_not_lt h2), zero_smul]
          exact C.zero_mem
    · rw [finrank_mapSubspace, finrank_stdCoordSubspace hb, hC]

/-- `GL (Fin n) (ZMod 2)` acts transitively on `d`-dimensional subspaces of `ℤ₂ⁿ`. -/
theorem exists_gl_mapSubspace_eq {n d : ℕ} {A B : SubspaceZ2 n}
    (hA : Module.finrank (ZMod 2) A = d) (hB : Module.finrank (ZMod 2) B = d) :
    ∃ M : GL (Fin n) (ZMod 2), mapSubspace M A = B := by
  have hd : d ≤ n := by
    have := Submodule.finrank_le A
    rw [Module.finrank_fin_fun] at this
    omega
  obtain ⟨MA, hMA, _⟩ := exists_gl_mapSubspace_flag le_rfl hd hA hA le_rfl
  obtain ⟨MB, hMB, _⟩ := exists_gl_mapSubspace_flag le_rfl hd hB hB le_rfl
  refine ⟨MB * MA⁻¹, ?_⟩
  rw [← hMA, ← mapSubspace_mul, mul_assoc, inv_mul_cancel, mul_one, hMB]

/-- Given a subspace `A ≤ ℤ₂ⁿ` and two vectors `x₁, x₂ ∉ A`, there exists `M ∈ GL (Fin n) (ZMod 2)`
fixing `A` setwise and mapping `x₁` to `x₂`. -/
theorem exists_gl_fixing_subspace_vec {n : ℕ} (A : SubspaceZ2 n) {x₁ x₂ : Vec n}
    (hx₁ : x₁ ∉ A) (hx₂ : x₂ ∉ A) :
    ∃ M : GL (Fin n) (ZMod 2), mapSubspace M A = A ∧ M.val *ᵥ x₁ = x₂ := by
  classical
  set d := Module.finrank (ZMod 2) A
  have hd_lt : d < n := by
    by_contra h
    have hle := Submodule.finrank_le A
    rw [Module.finrank_fin_fun] at hle
    have htop : A = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fin_fun]; omega)
    exact hx₁ (htop ▸ Submodule.mem_top)
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmkBasis : ∀ x : Vec n, x ∉ A →
      ∃ b : Module.Basis (Fin n) (ZMod 2) (Vec n),
        (∀ i : Fin n, i.1 < d → b i ∈ A) ∧ b ⟨d, hd_lt⟩ = x := by
    intro x hx
    set C : SubspaceZ2 n := A ⊔ Submodule.span (ZMod 2) {x}
    have hAC_disj : Disjoint A (Submodule.span (ZMod 2) {x}) := by
      rw [Submodule.disjoint_def]
      intro y hyA hyx
      rw [Submodule.mem_span_singleton] at hyx
      rcases hyx with ⟨c, rfl⟩
      have hz2 : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hz2 with rfl | rfl
      · simp
      · rw [one_smul] at hyA; exact absurd hyA hx
    have hdim_span : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({x} : Set (Vec n))) = 1 :=
      finrank_span_singleton (fun h0 => hx (h0 ▸ A.zero_mem))
    have hdimC : Module.finrank (ZMod 2) C = d + 1 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {x})
      rw [hAC_disj.eq_bot, finrank_bot, add_zero, hdim_span] at hmod
      exact hmod
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl C
    have hdimQ : Module.finrank (ZMod 2) Q = n - (d + 1) := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq C Q
      rw [hQ.sup_eq_top, hQ.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hdimC] at hmod
      omega
    let bA : Module.Basis (Fin d) (ZMod 2) A := Module.finBasis (ZMod 2) A
    let bQ : Module.Basis (Fin (n - (d + 1))) (ZMod 2) Q :=
      (Module.finBasis (ZMod 2) Q).reindex (finCongr hdimQ)
    let v : Fin n → Vec n := fun i =>
      if h1 : i.1 < d then (bA ⟨i.1, h1⟩).1
      else if h2 : i.1 = d then x
      else (bQ ⟨i.1 - (d + 1), by have := i.isLt; omega⟩).1
    have hv_li : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      set sA : Vec n := ∑ i : Fin n with i.1 < d, c i • v i
      set sX : Vec n := c ⟨d, hd_lt⟩ • x
      set sQ : Vec n := ∑ i : Fin n with d < i.1, c i • v i
      have hsA : sA ∈ A := Submodule.sum_mem A fun i hi => by
        have h1 : i.1 < d := (mem_filter.mp hi).2
        refine A.smul_mem _ ?_
        simp only [v, h1, ↓reduceDIte]
        exact (bA ⟨i.1, h1⟩).2
      have hsX : sX ∈ Submodule.span (ZMod 2) {x} :=
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hsQ : sQ ∈ Q := Submodule.sum_mem Q fun i hi => by
        have hgt : d < i.1 := (mem_filter.mp hi).2
        have h1 : ¬ i.1 < d := by omega
        have h2 : i.1 ≠ d := by omega
        refine Q.smul_mem _ ?_
        simp only [v, h1, h2, ↓reduceDIte]
        exact (bQ ⟨i.1 - (d + 1), by have := i.isLt; omega⟩).2
      have hsplit : sA + sX + sQ = 0 := by
        have hsum : ∑ i : Fin n, c i • v i = sA + sX + sQ := by
          rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < d)]
          rw [← sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n => ¬ i.1 < d)
            (fun i : Fin n => i.1 = d)]
          have heq1 : (Finset.univ.filter fun i : Fin n => ¬ i.1 < d).filter
              (fun i : Fin n => i.1 = d) = {⟨d, hd_lt⟩} := by
            ext i; simp [Fin.ext_iff]; omega
          have heq2 : (Finset.univ.filter fun i : Fin n => ¬ i.1 < d).filter
              (fun i : Fin n => i.1 ≠ d) = Finset.univ.filter (fun i : Fin n => d < i.1) := by
            ext i; simp; omega
          rw [heq1, heq2, sum_singleton]
          have hv_d : v ⟨d, hd_lt⟩ = x := by simp [v]
          rw [hv_d, add_assoc]
        rw [← hsum, hc]
      have hCmem : sA + sX ∈ C := Submodule.add_mem_sup hsA hsX
      have hCQ0 : sA + sX = 0 ∧ sQ = 0 := by
        have hneg : sA + sX = -sQ := eq_neg_of_add_eq_zero_left hsplit
        have h0 : sA + sX = 0 := by
          have : sA + sX ∈ C ⊓ Q := ⟨hCmem, hneg ▸ Q.neg_mem hsQ⟩
          rwa [hQ.inf_eq_bot, Submodule.mem_bot] at this
        exact ⟨h0, by rw [h0, zero_add] at hsplit; exact hsplit⟩
      have hAX0 : sA = 0 ∧ sX = 0 := by
        have hneg : sA = -sX := eq_neg_of_add_eq_zero_left hCQ0.1
        have h0 : sA = 0 := by
          have : sA ∈ A ⊓ Submodule.span (ZMod 2) {x} :=
            ⟨hsA, hneg ▸ (Submodule.span (ZMod 2) {x}).neg_mem hsX⟩
          rwa [hAC_disj.eq_bot, Submodule.mem_bot] at this
        exact ⟨h0, by rw [h0, zero_add] at hCQ0; exact hCQ0.1⟩
      intro i
      by_cases h1 : i.1 < d
      · have hsumA : ∑ j : Fin d, c ⟨j.1, by have := j.isLt; omega⟩ • bA j = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hAX0.1]
          symm
          refine Finset.sum_bij
            (fun k hk => (⟨k.1, (mem_filter.mp hk).2⟩ : Fin d)) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro k₁ _ k₂ _ hk; exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) hk)
          · intro j _
            exact ⟨⟨j.1, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, Fin.ext rfl⟩
          · intro k hk
            have hk1 : k.1 < d := (mem_filter.mp hk).2
            simp only [v, hk1, ↓reduceDIte, Submodule.coe_smul_of_tower]
        exact Fintype.linearIndependent_iff.mp bA.linearIndependent
          (fun j : Fin d => c ⟨j.1, by have := j.isLt; omega⟩) hsumA ⟨i.1, h1⟩
      · by_cases h2 : i.1 = d
        · have hi_eq : i = ⟨d, hd_lt⟩ := Fin.ext h2
          rw [hi_eq]
          have hx_ne : x ≠ 0 := fun h0 => hx (h0 ▸ A.zero_mem)
          exact (smul_eq_zero.mp hAX0.2).resolve_right hx_ne
        · have hiLt := i.isLt
          have hsumQ : ∑ j : Fin (n - (d + 1)),
              c ⟨d + 1 + j.1, by have := j.isLt; omega⟩ • bQ j = 0 := by
            apply Subtype.ext
            rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hCQ0.2]
            symm
            refine Finset.sum_bij
              (fun k hk => (⟨k.1 - (d + 1), by
                  have := k.isLt; have := (mem_filter.mp hk).2; omega⟩ :
                Fin (n - (d + 1)))) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro k₁ hk₁ k₂ hk₂ hk
              have h₁ := (mem_filter.mp hk₁).2
              have h₂ := (mem_filter.mp hk₂).2
              have hval := congrArg (Fin.val : Fin (n - (d + 1)) → ℕ) hk
              dsimp at hval
              exact Fin.ext (by omega)
            · intro j _
              have hj := j.isLt
              refine ⟨⟨d + 1 + j.1, by omega⟩,
                mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
            · intro k hk
              have hgt : d < k.1 := (mem_filter.mp hk).2
              have hkLt := k.isLt
              have hk1 : ¬ k.1 < d := by omega
              have hk2 : k.1 ≠ d := by omega
              have hidx : (⟨d + 1 + (k.1 - (d + 1)), by omega⟩ : Fin n) = k :=
                Fin.ext (by dsimp; omega)
              simp only [v, hk1, hk2, ↓reduceDIte, Submodule.coe_smul_of_tower, hidx]
          have := Fintype.linearIndependent_iff.mp bQ.linearIndependent
            (fun j : Fin (n - (d + 1)) => c ⟨d + 1 + j.1, by have := j.isLt; omega⟩)
            hsumQ ⟨i.1 - (d + 1), by omega⟩
          have hidx : (⟨d + 1 + (i.1 - (d + 1)), by omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at this
    let bV : Module.Basis (Fin n) (ZMod 2) (Vec n) :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)
    refine ⟨bV, ?_, ?_⟩
    · intro i hi
      simp only [bV, coe_basisOfLinearIndependentOfCardEqFinrank, v, hi, ↓reduceDIte]
      exact (bA ⟨i.1, hi⟩).2
    · simp [bV, v]
  obtain ⟨b₁, hb₁A, hb₁x⟩ := hmkBasis x₁ hx₁
  obtain ⟨b₂, hb₂A, hb₂x⟩ := hmkBasis x₂ hx₂
  let e : Vec n ≃ₗ[ZMod 2] Vec n := b₁.equiv b₂ (Equiv.refl (Fin n))
  let M : GL (Fin n) (ZMod 2) := linearEquivToGL e
  have hMb : ∀ i : Fin n, M.val *ᵥ (b₁ i) = b₂ i := by
    intro i
    rw [linearEquivToGL_mulVec]
    simp [e]
  refine ⟨M, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      have huA : (M⁻¹).val *ᵥ y ∈ A := (mem_mapSubspace_iff M A y).mp hy
      have hy_eq : y = M.val *ᵥ ((M⁻¹).val *ᵥ y) := by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [hy_eq]
      set u := (M⁻¹).val *ᵥ y
      have hu_span : u ∈ Submodule.span (ZMod 2)
          (Set.range fun j : Fin d => b₁ ⟨j.1, by have := j.isLt; omega⟩) := by
        have hsub : Submodule.span (ZMod 2)
            (Set.range fun j : Fin d => b₁ ⟨j.1, by have := j.isLt; omega⟩) = A := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact Submodule.span_le.mpr (by
              rintro _ ⟨j, rfl⟩; exact hb₁A ⟨j.1, by have := j.isLt; omega⟩ j.2)
          · have hli : LinearIndependent (ZMod 2)
                (fun j : Fin d => b₁ ⟨j.1, by have := j.isLt; omega⟩) :=
              b₁.linearIndependent.comp (fun j : Fin d => ⟨j.1, by have := j.isLt; omega⟩)
                (fun j₁ j₂ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
            rw [finrank_span_eq_card hli, Fintype.card_fin]
        rwa [hsub]
      rw [Submodule.mem_span_range_iff_exists_fun] at hu_span
      rcases hu_span with ⟨c, hc⟩
      rw [← hc, Matrix.mulVec_sum]
      refine Submodule.sum_mem A fun j _ => ?_
      rw [Matrix.mulVec_smul, hMb ⟨j.1, by have := j.isLt; omega⟩]
      exact A.smul_mem _ (hb₂A ⟨j.1, by have := j.isLt; omega⟩ j.2)
    · exact finrank_mapSubspace M A
  · rw [← hb₁x, hMb ⟨d, hd_lt⟩, hb₂x]

/-! ### Exact subspace counting and inclusion probabilities -/

/-- Count of linearly independent `r`-tuples inside a subspace `U ≤ ℤ₂ⁿ`. -/
theorem card_linIndep_in_subspaceZ2 {n : ℕ} (U : SubspaceZ2 n) (r : ℕ)
    [DecidablePred (fun u : Fin r → Vec n =>
      (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)] :
    (#(Finset.univ.filter (fun u : Fin r → Vec n =>
      (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) : ℝ) =
      ∏ i ∈ Finset.range r, ((2 : ℝ) ^ Module.finrank (ZMod 2) U - (2 : ℝ) ^ i) := by
  classical
  suffices hmain : ∀ m : ℕ,
      (#(Finset.univ.filter (fun u : Fin m → Vec n =>
        (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) : ℝ) =
        ∏ i ∈ Finset.range m, ((2 : ℝ) ^ Module.finrank (ZMod 2) U - (2 : ℝ) ^ i) by
    convert hmain r using 2
    exact congrArg Finset.card (by ext u; simp)
  intro r
  induction r with
  | zero =>
    have h1 : (Finset.univ.filter (fun u : Fin 0 → Vec n =>
        (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) = Finset.univ := by
      ext u; simp
    rw [h1]; simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    set S_r : Finset (Fin r → Vec n) :=
      Finset.univ.filter (fun g => (∀ i, g i ∈ U) ∧ LinearIndependent (ZMod 2) g)
    have hbij : #(Finset.univ.filter (fun u : Fin (r + 1) → Vec n =>
          (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) =
        ∑ g ∈ S_r, #(Finset.univ.filter (fun x : Vec n =>
          x ∈ U ∧ x ∉ Submodule.span (ZMod 2) (Set.range g))) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun u _ => ⟨fun i => u i.castSucc, u (Fin.last r)⟩) ?_ ?_ ?_
      · intro u hu
        rcases (mem_filter.mp hu).2 with ⟨huU, hli⟩
        have hli_r : LinearIndependent (ZMod 2) (fun i : Fin r => u i.castSucc) :=
          hli.comp Fin.castSucc (Fin.castSucc_injective _)
        have hnot : u (Fin.last r) ∉ Submodule.span (ZMod 2)
          (Set.range fun i : Fin r => u i.castSucc) := by
          intro hmem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          rcases hmem with ⟨c, hc⟩
          let d : Fin (r + 1) → ZMod 2 := Fin.snoc c 1
          have hd0 : ∑ i : Fin (r + 1), d i • u i = 0 := by
            rw [Fin.sum_univ_castSucc]
            simp only [d, Fin.snoc_castSucc, Fin.snoc_last, one_smul, hc]
            ext k; exact CharTwo.add_self_eq_zero (u (Fin.last r) k)
          have h0 := Fintype.linearIndependent_iff.mp hli d hd0 (Fin.last r)
          simp [d] at h0
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i => huU i.castSucc, hli_r⟩,
          mem_filter.mpr ⟨mem_univ _, huU (Fin.last r), hnot⟩⟩
      · intro u₁ _ u₂ _ h
        have h1 : (fun i : Fin r => u₁ i.castSucc) = (fun i : Fin r => u₂ i.castSucc) :=
          congrArg Sigma.fst h
        have h2 : u₁ (Fin.last r) = u₂ (Fin.last r) := by
          simpa using eq_of_heq (Sigma.mk.inj h).2
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact congrFun h2 _
        · exact congrFun (congrFun h1 j) _
      · intro ⟨g, x⟩ hgx
        rcases mem_sigma.mp hgx with ⟨hg, hx⟩
        rcases (mem_filter.mp hg).2 with ⟨hgU, hgli⟩
        rcases (mem_filter.mp hx).2 with ⟨hxU, hxnot⟩
        refine ⟨Fin.snoc g x, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hxU
          · simpa using hgU j
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
          have hlast0 : c (Fin.last r) = 0 := by
            have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
              fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
            rcases hz2 (c (Fin.last r)) with h0 | h1
            · exact h0
            · exfalso; apply hxnot
              rw [Submodule.mem_span_range_iff_exists_fun]
              refine ⟨fun i => c i.castSucc, ?_⟩
              rw [h1, one_smul] at hc
              ext k; exact CharTwo.add_eq_zero.mp (congrFun hc k)
          rw [hlast0, zero_smul, add_zero] at hc
          intro i
          refine Fin.lastCases hlast0 (fun j => ?_) i
          exact Fintype.linearIndependent_iff.mp hgli (fun j => c j.castSucc) hc j
        · apply Sigma.ext
          · funext i; simp
          · simp
    rw [hbij, Nat.cast_sum]
    have hconst : ∀ g ∈ S_r,
        (#(Finset.univ.filter (fun x : Vec n =>
          x ∈ U ∧ x ∉ Submodule.span (ZMod 2) (Set.range g))) : ℝ) =
          (2 : ℝ) ^ Module.finrank (ZMod 2) U - (2 : ℝ) ^ r := by
      intro g hg
      rcases (mem_filter.mp hg).2 with ⟨hgU, hgli⟩
      set W := Submodule.span (ZMod 2) (Set.range g)
      have hWU : W ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgU i)
      have hdimW : Module.finrank (ZMod 2) W = r := by
        rw [finrank_span_eq_card hgli, Fintype.card_fin]
      have hsdiff : Finset.univ.filter (fun x : Vec n => x ∈ U ∧ x ∉ W) =
          Finset.univ.filter (· ∈ U) \ Finset.univ.filter (· ∈ W) := by ext x; simp
      have hsub : Finset.univ.filter (· ∈ W) ⊆ Finset.univ.filter (· ∈ U) := by
        intro x hx; exact mem_filter.mpr ⟨mem_univ _, hWU (mem_filter.mp hx).2⟩
      rw [hsdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
        card_filter_mem_subspaceZ2 U, card_filter_mem_subspaceZ2 W, hdimW]
      push_cast; rfl
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]

/-- Number of `r`-dimensional subspaces contained in an `m`-dimensional subspace `U` of `ℤ₂ⁿ`. -/
theorem card_subspaces_le_mul_gl {n r : ℕ} (U : SubspaceZ2 n) [DecidablePred (· ≤ U)] :
    (#((subspacesOfDim n r).filter (· ≤ U)) : ℝ) *
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i) =
      ∏ i ∈ Finset.range r, ((2 : ℝ) ^ Module.finrank (ZMod 2) U - (2 : ℝ) ^ i) := by
  classical
  have h1 := card_linIndep_in_subspaceZ2 U r
  rw [← h1]
  have hpart : #(Finset.univ.filter (fun u : Fin r → Vec n =>
        (∀ i, u i ∈ U) ∧ LinearIndependent (ZMod 2) u)) =
      ∑ W ∈ (subspacesOfDim n r).filter (· ≤ U),
        #(Finset.univ.filter (fun u : Fin r → Vec n =>
          (∀ i, u i ∈ W) ∧ LinearIndependent (ZMod 2) u)) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun u _ => ⟨Submodule.span (ZMod 2) (Set.range u), u⟩) ?_ ?_ ?_
    · intro u hu
      rcases (mem_filter.mp hu).2 with ⟨huU, hli⟩
      have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range u)) = r := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hle : Submodule.span (ZMod 2) (Set.range u) ≤ U :=
        Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact huU i)
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_subspacesOfDim.mpr hdim, hle⟩,
        mem_filter.mpr ⟨mem_univ _, fun i => Submodule.subset_span ⟨i, rfl⟩, hli⟩⟩
    · intro u₁ _ u₂ _ h
      exact eq_of_heq (Sigma.mk.inj h).2
    · intro ⟨W, u⟩ hWu
      rcases mem_sigma.mp hWu with ⟨hW, hu⟩
      rcases mem_filter.mp hW with ⟨hWdim, hWU⟩
      rcases (mem_filter.mp hu).2 with ⟨huW, hli⟩
      have hspan : Submodule.span (ZMod 2) (Set.range u) = W := by
        apply Submodule.eq_of_le_of_finrank_eq
        · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact huW i)
        · rw [finrank_span_eq_card hli, Fintype.card_fin, mem_subspacesOfDim.mp hWdim]
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, fun i => hWU (huW i), hli⟩, ?_⟩
      exact Sigma.ext hspan (by simp)
  rw [hpart, Nat.cast_sum]
  have hterm : ∀ W ∈ (subspacesOfDim n r).filter (· ≤ U),
      (#(Finset.univ.filter (fun u : Fin r → Vec n =>
        (∀ i, u i ∈ W) ∧ LinearIndependent (ZMod 2) u)) : ℝ) =
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i) := by
    intro W hW
    rw [card_linIndep_in_subspaceZ2 W r, mem_subspacesOfDim.mp (mem_filter.mp hW).1]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]

/-- The number of `m`-dimensional superspaces of a `d`-dimensional subspace `A ≤ ℤ₂ⁿ` depends only
on `(n, d, m)`. -/
theorem card_superspaces_eq {n d m : ℕ} {A B : SubspaceZ2 n}
    [DecidablePred (A ≤ ·)] [DecidablePred (B ≤ ·)]
    (hA : Module.finrank (ZMod 2) A = d) (hB : Module.finrank (ZMod 2) B = d) :
    #((subspacesOfDim n m).filter (A ≤ ·)) = #((subspacesOfDim n m).filter (B ≤ ·)) := by
  classical
  obtain ⟨M, rfl⟩ := exists_gl_mapSubspace_eq hA hB
  refine Finset.card_bij (fun C _ => mapSubspace M C) ?_ ?_ ?_
  · intro C hC
    rcases mem_filter.mp hC with ⟨hCm, hAC⟩
    refine mem_filter.mpr ⟨mem_subspacesOfDim.mpr ?_, ?_⟩
    · rw [finrank_mapSubspace, mem_subspacesOfDim.mp hCm]
    · intro x hx
      rw [mem_mapSubspace_iff] at hx ⊢
      exact hAC hx
  · intro C₁ _ C₂ _ h
    have h' := congrArg (mapSubspace M⁻¹) h
    simpa [← mapSubspace_mul] using h'
  · intro C hC
    rcases mem_filter.mp hC with ⟨hCm, hMC⟩
    refine ⟨mapSubspace M⁻¹ C, mem_filter.mpr ⟨mem_subspacesOfDim.mpr ?_, ?_⟩, ?_⟩
    · rw [finrank_mapSubspace, mem_subspacesOfDim.mp hCm]
    · intro x hx
      rw [mem_mapSubspace_iff, inv_inv]
      exact hMC (by rw [mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]; exact hx)
    · rw [← mapSubspace_mul, mul_inv_cancel, mapSubspace_one]

/-- Exact probability upper bound for a uniformly random `k`-subspace `B ≤ ℤ₂^{2k}` containing a
fixed subspace `U ≤ ℤ₂^{2k}`: `Pr[U ≤ B] ≤ 2^{-(k * dim U)}`. -/
theorem prob_subspace_contains_le {k : ℕ} (U : SubspaceZ2 (2 * k)) [DecidablePred (U ≤ ·)] :
    (#((subspacesOfDim (2 * k) k).filter (U ≤ ·)) : ℝ) / (#(subspacesOfDim (2 * k) k) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ (k * Module.finrank (ZMod 2) U) := by
  classical
  set r := Module.finrank (ZMod 2) U
  by_cases hrk : k < r
  · have hempty : (subspacesOfDim (2 * k) k).filter (U ≤ ·) = ∅ := by
      ext B
      simp only [mem_filter, mem_subspacesOfDim, notMem_empty, iff_false, not_and]
      intro hB hUB
      have := Submodule.finrank_mono hUB
      omega
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hrk
    have hpos_card : (0 : ℝ) < (#(subspacesOfDim (2 * k) k) : ℝ) := by
      exact_mod_cast (subspacesOfDim_nonempty (n := 2 * k) (d := k) (by omega)).card_pos
    have hdc : #(subspacesOfDim (2 * k) r) * #((subspacesOfDim (2 * k) k).filter (U ≤ ·)) =
        ∑ B ∈ subspacesOfDim (2 * k) k, #((subspacesOfDim (2 * k) r).filter (· ≤ B)) := by
      have hL : ∑ W ∈ subspacesOfDim (2 * k) r, #((subspacesOfDim (2 * k) k).filter (W ≤ ·)) =
          #(subspacesOfDim (2 * k) r) * #((subspacesOfDim (2 * k) k).filter (U ≤ ·)) := by
        rw [sum_congr rfl (fun W hW => card_superspaces_eq (mem_subspacesOfDim.mp hW) rfl),
          sum_const, smul_eq_mul]
      rw [← hL]
      simp_rw [card_filter]
      rw [Finset.sum_comm]
    have hsub_const : ∀ B ∈ subspacesOfDim (2 * k) k,
        (#((subspacesOfDim (2 * k) r).filter (· ≤ B)) : ℝ) *
          ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i) =
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ k - (2 : ℝ) ^ i) := by
      intro B hB
      simpa [mem_subspacesOfDim.mp hB] using card_subspaces_le_mul_gl (n := 2 * k) (r := r) B
    have htop_card : (#(subspacesOfDim (2 * k) r) : ℝ) *
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i) =
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ i) := by
      have h := card_subspaces_le_mul_gl (n := 2 * k) (r := r) (⊤ : SubspaceZ2 (2 * k))
      have hfilt : (subspacesOfDim (2 * k) r).filter (· ≤ ⊤) = subspacesOfDim (2 * k) r := by
        ext W; simp
      rwa [hfilt, finrank_top, Module.finrank_fin_fun] at h
    have hdcR : (#(subspacesOfDim (2 * k) r) : ℝ) *
        (#((subspacesOfDim (2 * k) k).filter (U ≤ ·)) : ℝ) *
          ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i) =
        (#(subspacesOfDim (2 * k) k) : ℝ) *
          ∏ i ∈ Finset.range r, ((2 : ℝ) ^ k - (2 : ℝ) ^ i) := by
      have h1 : ((#(subspacesOfDim (2 * k) r) * #((subspacesOfDim (2 * k) k).filter (U ≤ ·)) : ℕ) :
          ℝ) = ∑ B ∈ subspacesOfDim (2 * k) k,
            (#((subspacesOfDim (2 * k) r).filter (· ≤ B)) : ℝ) := by
        exact_mod_cast hdc
      push_cast at h1
      rw [h1, sum_mul]
      rw [sum_congr rfl hsub_const, sum_const, nsmul_eq_mul]
    have hratio : (#((subspacesOfDim (2 * k) k).filter (U ≤ ·)) : ℝ) /
        (#(subspacesOfDim (2 * k) k) : ℝ) =
        (∏ i ∈ Finset.range r, ((2 : ℝ) ^ k - (2 : ℝ) ^ i)) /
          (∏ i ∈ Finset.range r, ((2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ i)) := by
      have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range r, ((2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ i) := by
        refine Finset.prod_pos fun i hi => ?_
        have hi2k : i < 2 * k := by have := mem_range.mp hi; omega
        have : (2 : ℝ) ^ i < (2 : ℝ) ^ (2 * k) := by
          exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 2) hi2k
        linarith
      rw [div_eq_div_iff hpos_card.ne' hden_pos.ne', ← htop_card]
      have : (#((subspacesOfDim (2 * k) k).filter (U ≤ ·)) : ℝ) *
          ((#(subspacesOfDim (2 * k) r) : ℝ) *
            ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i)) =
          (#(subspacesOfDim (2 * k) r) : ℝ) *
            (#((subspacesOfDim (2 * k) k).filter (U ≤ ·)) : ℝ) *
              ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r - (2 : ℝ) ^ i) := by ring
      rw [this, hdcR]; ring
    rw [hratio, ← Finset.prod_div_distrib]
    have hpow : (2 : ℝ)⁻¹ ^ (k * r) = ∏ _i ∈ Finset.range r, (2 : ℝ)⁻¹ ^ k := by
      rw [prod_const, card_range, ← pow_mul]
    rw [hpow]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro i hi
      have hik : i < k := lt_of_lt_of_le (mem_range.mp hi) hrk
      have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ k - (2 : ℝ) ^ i := by
        have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hik.le
        linarith
      have hden : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ i := by
        have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (2 * k) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        linarith
      exact div_nonneg hnum hden
    · intro i hi
      have hik : i < k := lt_of_lt_of_le (mem_range.mp hi) hrk
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ i := by
        have : (2 : ℝ) ^ i < (2 : ℝ) ^ (2 * k) := by
          exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
        linarith
      rw [div_le_iff₀ hden_pos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        rw [two_mul, pow_add]
      have h2 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ i * (2 : ℝ) ^ k := by
        have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) i]
      linarith

/-- Exact fraction of `(d + k)`-superspaces `C ⊇ A` containing a given vector `x ∉ A`:
equals `(2^k - 1) / (2^d - 1)`. -/
theorem prob_superspace_contains_vec {d k : ℕ} (hkd : k ≤ d) {A : SubspaceZ2 (2 * d)}
    (hA : Module.finrank (ZMod 2) A = d) {x : Vec (2 * d)} (hx : x ∉ A)
    [DecidablePred (fun C => A ≤ C ∧ x ∈ C)] [DecidablePred (A ≤ ·)] :
    (#((subspacesOfDim (2 * d) (d + k)).filter (fun C => A ≤ C ∧ x ∈ C)) : ℝ) /
      (#((subspacesOfDim (2 * d) (d + k)).filter (A ≤ ·)) : ℝ) =
      ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ d - 1) := by
  classical
  set S := (subspacesOfDim (2 * d) (d + k)).filter (A ≤ ·)
  have hS_ne : S.Nonempty := by
    obtain ⟨M, hM⟩ := exists_gl_mapSubspace_eq (n := 2 * d) (d := d)
      (finrank_stdCoordSubspace (by omega)) hA
    refine ⟨mapSubspace M (stdCoordSubspace (2 * d) (d + k)), mem_filter.mpr
      ⟨mem_subspacesOfDim.mpr ?_, ?_⟩⟩
    · rw [finrank_mapSubspace, finrank_stdCoordSubspace (by omega)]
    · rw [← hM]
      intro z hz
      rw [mem_mapSubspace_iff] at hz ⊢
      intro i hi; exact mem_stdCoordSubspace_iff.mp hz i (by omega)
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have : x = 0 := by ext i; exact Fin.elim0 i
    exact hx (this ▸ A.zero_mem)
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ d := by
      have := Nat.one_lt_pow hd_pos.ne' (a := 2) (by omega)
      exact_mod_cast this
    linarith
  have hconst : ∀ y : Vec (2 * d), y ∉ A →
      #(S.filter (y ∈ ·)) = #(S.filter (x ∈ ·)) := by
    intro y hy
    obtain ⟨M, hMA, hMy⟩ := exists_gl_fixing_subspace_vec A hy hx
    refine Finset.card_bij (fun C _ => mapSubspace M C) ?_ ?_ ?_
    · intro C hC
      rcases mem_filter.mp hC with ⟨hCS, hyC⟩
      rcases mem_filter.mp hCS with ⟨hCdim, hAC⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_subspacesOfDim.mpr ?_, ?_⟩, ?_⟩
      · rw [finrank_mapSubspace, mem_subspacesOfDim.mp hCdim]
      · rw [← hMA]; intro z hz; rw [mem_mapSubspace_iff] at hz ⊢; exact hAC hz
      · rw [← hMy, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]; exact hyC
    · intro C₁ _ C₂ _ h
      have := congrArg (mapSubspace M⁻¹) h
      simpa [← mapSubspace_mul] using this
    · intro C hC
      rcases mem_filter.mp hC with ⟨hCS, hxC⟩
      rcases mem_filter.mp hCS with ⟨hCdim, hAC⟩
      refine ⟨mapSubspace M⁻¹ C,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_subspacesOfDim.mpr ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [finrank_mapSubspace, mem_subspacesOfDim.mp hCdim]
      · intro z hz
        rw [mem_mapSubspace_iff, inv_inv]
        apply hAC
        rw [← hMA, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]
        exact hz
      · rw [mem_mapSubspace_iff, inv_inv, hMy]; exact hxC
      · rw [← mapSubspace_mul, mul_inv_cancel, mapSubspace_one]
  have hdc : #(Finset.univ.filter (· ∉ A)) * #(S.filter (x ∈ ·)) =
      #S * (2 ^ (d + k) - 2 ^ d) := by
    have hL : ∑ y ∈ Finset.univ.filter (· ∉ A), #(S.filter (y ∈ ·)) =
        #(Finset.univ.filter (· ∉ A)) * #(S.filter (x ∈ ·)) := by
      rw [sum_congr rfl (fun y hy => hconst y (mem_filter.mp hy).2), sum_const, smul_eq_mul]
    rw [← hL]
    simp_rw [card_filter]
    rw [Finset.sum_comm]
    have hR : ∀ C ∈ S,
        ∑ y ∈ Finset.univ.filter (· ∉ A), (if y ∈ C then 1 else 0) = 2 ^ (d + k) - 2 ^ d := by
      intro C hC
      rcases mem_filter.mp hC with ⟨hCdim, hAC⟩
      have hsum_eq : ∑ y ∈ Finset.univ.filter (· ∉ A), (if y ∈ C then 1 else 0) =
          #(Finset.univ.filter (· ∈ C) \ Finset.univ.filter (· ∈ A)) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext y; simp [and_comm]
      have hsub : Finset.univ.filter (· ∈ A) ⊆ Finset.univ.filter (· ∈ C) :=
        fun y hy => mem_filter.mpr ⟨mem_univ _, hAC (mem_filter.mp hy).2⟩
      rw [hsum_eq, card_sdiff_of_subset hsub, card_filter_mem_subspaceZ2 C,
        card_filter_mem_subspaceZ2 A, mem_subspacesOfDim.mp hCdim, hA]
    rw [sum_congr rfl hR, sum_const, smul_eq_mul]
  have hcompl : #(Finset.univ.filter (· ∉ A)) = 2 ^ (2 * d) - 2 ^ d := by
    have hsdiff : Finset.univ.filter (· ∉ A) = Finset.univ \ Finset.univ.filter (· ∈ A) := by
      ext y; simp
    rw [hsdiff, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, card_filter_mem_subspaceZ2 A, hA]
  have hfilt_eq : (subspacesOfDim (2 * d) (d + k)).filter (fun C => A ≤ C ∧ x ∈ C) =
      S.filter (x ∈ ·) := by ext C; simp [S, and_assoc]
  rw [hfilt_eq, div_eq_div_iff hS_pos.ne' h2d_pos.ne']
  have hdcR : ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (#(S.filter (x ∈ ·)) : ℝ) =
      (#S : ℝ) * ((2 : ℝ) ^ (d + k) - (2 : ℝ) ^ d) := by
    rw [hcompl] at hdc
    have h1 : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ d ≤ 2 ^ (d + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hcast : (((2 ^ (2 * d) - 2 ^ d) * #(S.filter (x ∈ ·)) : ℕ) : ℝ) =
        ((#S * (2 ^ (d + k) - 2 ^ d) : ℕ) : ℝ) := by exact_mod_cast hdc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2] at hcast
    push_cast at hcast
    exact hcast
  have hpow2d : (2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1) := by
    rw [two_mul, pow_add]; ring
  have hpowdk : (2 : ℝ) ^ (d + k) - (2 : ℝ) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ k - 1) := by
    rw [pow_add]; ring
  rw [hpow2d, hpowdk] at hdcR
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hmul : (2 : ℝ) ^ d * ((#(S.filter (x ∈ ·)) : ℝ) * ((2 : ℝ) ^ d - 1)) =
      (2 : ℝ) ^ d * (((2 : ℝ) ^ k - 1) * (#S : ℝ)) := by linarith
  exact mul_left_cancel₀ h2d_ne hmul

/-! ### Two-copy acceptance projection `Π_A = |A⟩⟨A| ⊗ |A⟩⟨A| ⊗ I_W` -/

/-- The two-copy full verification accepting projection `|A⟩⟨A| ⊗ |A⟩⟨A| ⊗ I_W` on a bipartite
banknote register plus arbitrary workspace `W`. -/
noncomputable def twoCopyAcceptOp {n : ℕ} {W : Type*} (A : SubspaceZ2 n) :
    EuclideanSpace ℂ (Vec n × Vec n × W) →ₗ[ℂ] EuclideanSpace ℂ (Vec n × Vec n × W) where
  toFun Φ := WithLp.toLp 2 fun p =>
    (subspaceState A).ofLp p.1 * (subspaceState A).ofLp p.2.1 *
      ∑ x : Vec n, ∑ y : Vec n,
        star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) * Φ.ofLp (x, y, p.2.2)
  map_add' Φ₁ Φ₂ := by
    ext ⟨x, y, w⟩
    simp only [PiLp.add_apply, mul_add, sum_add_distrib]
  map_smul' c Φ := by
    ext ⟨x, y, w⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∑ x' : Vec n, ∑ y' : Vec n,
        star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') * (c * Φ.ofLp (x', y', w)) =
        c * ∑ x' : Vec n, ∑ y' : Vec n,
          star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') * Φ.ofLp (x', y', w) := by
      simp_rw [mul_sum]
      refine sum_congr rfl fun x' _ => sum_congr rfl fun y' _ => by ring
    change (subspaceState A).ofLp x * (subspaceState A).ofLp y * _ = _
    rw [h]; ring

theorem twoCopyAcceptOp_apply {n : ℕ} {W : Type*} (A : SubspaceZ2 n)
    (Φ : EuclideanSpace ℂ (Vec n × Vec n × W)) (x y : Vec n) (w : W) :
    (twoCopyAcceptOp A Φ).ofLp (x, y, w) =
      (subspaceState A).ofLp x * (subspaceState A).ofLp y *
        ∑ x' : Vec n, ∑ y' : Vec n,
          star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') * Φ.ofLp (x', y', w) := by
  simp [twoCopyAcceptOp]

/-- Acceptance probability that two possibly entangled purported banknotes both pass full
verification for `A`: `‖(|A⟩⟨A| ⊗ |A⟩⟨A| ⊗ I_W) Φ‖²`. -/
noncomputable def twoCopyAcceptProb {n : ℕ} {W : Type*} [Fintype W] (A : SubspaceZ2 n)
    (Φ : EuclideanSpace ℂ (Vec n × Vec n × W)) : ℝ :=
  ‖twoCopyAcceptOp A Φ‖ ^ 2

theorem twoCopyAcceptProb_eq_norm_sq {n : ℕ} {W : Type*} [Fintype W] (A : SubspaceZ2 n)
    (Φ : EuclideanSpace ℂ (Vec n × Vec n × W)) :
    twoCopyAcceptProb A Φ = ‖twoCopyAcceptOp A Φ‖ ^ 2 := by
  rfl

theorem twoCopyAcceptProb_eq_sum_w {n : ℕ} {W : Type*} [Fintype W] (A : SubspaceZ2 n)
    (Φ : EuclideanSpace ℂ (Vec n × Vec n × W)) :
    twoCopyAcceptProb A Φ =
      ∑ w : W, ‖∑ x : Vec n, ∑ y : Vec n,
        star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) * Φ.ofLp (x, y, w)‖ ^ 2 := by
  rw [twoCopyAcceptProb, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, twoCopyAcceptOp_apply, norm_mul, mul_pow]
  have hswap : ∑ x : Vec n, ∑ y : Vec n, ∑ w : W,
      ‖(subspaceState A).ofLp x‖ ^ 2 * ‖(subspaceState A).ofLp y‖ ^ 2 *
        ‖∑ x' : Vec n, ∑ y' : Vec n,
          star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
            Φ.ofLp (x', y', w)‖ ^ 2 =
      ∑ w : W, (∑ x : Vec n, ‖(subspaceState A).ofLp x‖ ^ 2) *
        (∑ y : Vec n, ‖(subspaceState A).ofLp y‖ ^ 2) *
        ‖∑ x' : Vec n, ∑ y' : Vec n,
          star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
            Φ.ofLp (x', y', w)‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Vec n))) (t := (Finset.univ : Finset W))]
    refine sum_congr rfl fun w _ => ?_
    simp_rw [← sum_mul, mul_sum]
  rw [hswap]
  have hnorm : ∑ x : Vec n, ‖(subspaceState A).ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_subspaceState, one_pow]
  simp [hnorm]

theorem twoCopyAcceptOp_idempotent {n : ℕ} {W : Type*} (A : SubspaceZ2 n)
    (Φ : EuclideanSpace ℂ (Vec n × Vec n × W)) :
    twoCopyAcceptOp A (twoCopyAcceptOp A Φ) = twoCopyAcceptOp A Φ := by
  ext ⟨x, y, w⟩
  simp only [twoCopyAcceptOp_apply]
  have hnorm : ∑ x' : Vec n, ∑ y' : Vec n,
      star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
        ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') = 1 := by
    have h1 : ∀ a : Vec n, ∑ b : Vec n,
        star ((subspaceState A).ofLp a * (subspaceState A).ofLp b) *
          ((subspaceState A).ofLp a * (subspaceState A).ofLp b) =
        (star ((subspaceState A).ofLp a) * (subspaceState A).ofLp a) *
          ∑ b : Vec n, star ((subspaceState A).ofLp b) * (subspaceState A).ofLp b := by
      intro a
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp [star_mul]; ring
    simp_rw [h1, ← sum_mul]
    have hone : ∑ a : Vec n, star ((subspaceState A).ofLp a) * (subspaceState A).ofLp a = 1 := by
      have hterm : ∀ a : Vec n,
          star ((subspaceState A).ofLp a) * (subspaceState A).ofLp a =
            ((‖(subspaceState A).ofLp a‖ ^ 2 : ℝ) : ℂ) := fun a => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      simp_rw [hterm, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, norm_subspaceState,
        one_pow, Complex.ofReal_one]
    rw [hone, mul_one]
  congr 1
  have hpull : ∑ x' : Vec n, ∑ y' : Vec n,
      star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
        ((subspaceState A).ofLp x' * (subspaceState A).ofLp y' *
          ∑ x'' : Vec n, ∑ y'' : Vec n,
            star ((subspaceState A).ofLp x'' * (subspaceState A).ofLp y'') *
              Φ.ofLp (x'', y'', w)) =
      (∑ x' : Vec n, ∑ y' : Vec n,
        star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
          ((subspaceState A).ofLp x' * (subspaceState A).ofLp y')) *
        ∑ x'' : Vec n, ∑ y'' : Vec n,
          star ((subspaceState A).ofLp x'' * (subspaceState A).ofLp y'') *
            Φ.ofLp (x'', y'', w) := by
    simp_rw [← mul_assoc, sum_mul]
  rw [hpull, hnorm, one_mul]

theorem norm_twoCopyAcceptOp_le {n : ℕ} {W : Type*} [Fintype W] (A : SubspaceZ2 n)
    (Φ : EuclideanSpace ℂ (Vec n × Vec n × W)) :
    ‖twoCopyAcceptOp A Φ‖ ≤ ‖Φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change twoCopyAcceptProb A Φ ≤ ‖Φ‖ ^ 2
  rw [twoCopyAcceptProb_eq_sum_w, EuclideanSpace.norm_sq_eq]
  have hR : ∑ p : Vec n × Vec n × W, ‖Φ.ofLp p‖ ^ 2 =
      ∑ w : W, ∑ p : Vec n × Vec n, ‖Φ.ofLp (p.1, p.2, w)‖ ^ 2 := by
    let e : (Vec n × Vec n × W) ≃ (W × (Vec n × Vec n)) :=
      { toFun := fun p => (p.2.2, (p.1, p.2.1))
        invFun := fun q => (q.2.1, q.2.2, q.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e (fun p => ‖Φ.ofLp p‖ ^ 2)
      (fun q => ‖Φ.ofLp (q.2.1, q.2.2, q.1)‖ ^ 2) (fun ⟨_, _, _⟩ => rfl),
      Fintype.sum_prod_type]
  rw [hR]
  refine sum_le_sum fun w _ => ?_
  let u : EuclideanSpace ℂ (Vec n × Vec n) :=
    WithLp.toLp 2 fun p => (subspaceState A).ofLp p.1 * (subspaceState A).ofLp p.2
  let v : EuclideanSpace ℂ (Vec n × Vec n) :=
    WithLp.toLp 2 fun p => Φ.ofLp (p.1, p.2, w)
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, one_pow]
    have hnorm : ∑ x : Vec n, ‖(subspaceState A).ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_subspaceState, one_pow]
    simp_rw [u, norm_mul, mul_pow, ← mul_sum, hnorm, mul_one, hnorm]
  have hinner : inner ℂ u v = ∑ x : Vec n, ∑ y : Vec n,
      star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) * Φ.ofLp (x, y, w) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [u, v, mul_comm]
  rw [← hinner]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [hu, one_mul] at hcs
  have hv : ‖v‖ ^ 2 = ∑ p : Vec n × Vec n, ‖Φ.ofLp (p.1, p.2, w)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [← hv]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hcs

theorem twoCopyAcceptOp_self_adjoint_inner {n : ℕ} {W : Type*} [Fintype W] (A : SubspaceZ2 n)
    (Φ Ψ : EuclideanSpace ℂ (Vec n × Vec n × W)) :
    inner ℂ (twoCopyAcceptOp A Φ) Ψ = inner ℂ Φ (twoCopyAcceptOp A Ψ) := by
  let e : (Vec n × Vec n × W) ≃ (W × Vec n × Vec n) :=
    { toFun := fun p => (p.2.2, p.1, p.2.1)
      invFun := fun q => (q.2.1, q.2.2, q.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [PiLp.inner_apply, PiLp.inner_apply]
  rw [Fintype.sum_equiv e
    (fun p => inner ℂ ((twoCopyAcceptOp A Φ).ofLp p) (Ψ.ofLp p))
    (fun q => inner ℂ ((twoCopyAcceptOp A Φ).ofLp (q.2.1, q.2.2, q.1)) (Ψ.ofLp (q.2.1, q.2.2, q.1)))
    (fun ⟨_, _, _⟩ => rfl)]
  rw [Fintype.sum_equiv e
    (fun p => inner ℂ (Φ.ofLp p) ((twoCopyAcceptOp A Ψ).ofLp p))
    (fun q => inner ℂ (Φ.ofLp (q.2.1, q.2.2, q.1)) ((twoCopyAcceptOp A Ψ).ofLp (q.2.1, q.2.2, q.1)))
    (fun ⟨_, _, _⟩ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [twoCopyAcceptOp_apply, RCLike.inner_apply', ← Complex.star_def]
  have hL : ∑ x : Vec n, ∑ y : Vec n,
      star ((subspaceState A).ofLp x * (subspaceState A).ofLp y *
        ∑ x' : Vec n, ∑ y' : Vec n,
          star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') * Φ.ofLp (x', y', w)) *
        Ψ.ofLp (x, y, w) =
      (∑ x : Vec n, ∑ y : Vec n,
        star ((subspaceState A).ofLp x * (subspaceState A).ofLp y) * Ψ.ofLp (x, y, w)) *
      (∑ x' : Vec n, ∑ y' : Vec n,
        ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') * star (Φ.ofLp (x', y', w))) := by
    simp only [star_mul, star_sum, star_star]
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x' _ => sum_congr rfl fun y' _ => by ring
  have hR : ∑ x : Vec n, ∑ y : Vec n,
      star (Φ.ofLp (x, y, w)) *
        ((subspaceState A).ofLp x * (subspaceState A).ofLp y *
          ∑ x' : Vec n, ∑ y' : Vec n,
            star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') * Ψ.ofLp (x', y', w)) =
      (∑ x' : Vec n, ∑ y' : Vec n,
        star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') * Ψ.ofLp (x', y', w)) *
      (∑ x : Vec n, ∑ y : Vec n,
        ((subspaceState A).ofLp x * (subspaceState A).ofLp y) * star (Φ.ofLp (x, y, w))) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x' _ => sum_congr rfl fun y' _ => by ring
  rw [hL, hR]

/-- Applying `verAcceptOp A A⊥` to each of the two banknote registers agrees with
`twoCopyAcceptOp A` (by [AC12, Lemma 21]). -/
theorem twoCopyAcceptOp_eq_product_verAcceptOp {n : ℕ} {W : Type*} (A : SubspaceZ2 n)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Vec n)) (φ : EuclideanSpace ℂ W) :
    twoCopyAcceptOp A (WithLp.toLp 2 fun p => ψ₁.ofLp p.1 * ψ₂.ofLp p.2.1 * φ.ofLp p.2.2) =
      WithLp.toLp 2 fun p =>
        (verAcceptOp A (orthComplement A) ψ₁).ofLp p.1 *
          (verAcceptOp A (orthComplement A) ψ₂).ofLp p.2.1 * φ.ofLp p.2.2 := by
  ext ⟨x, y, w⟩
  rw [twoCopyAcceptOp_apply, ac12_lemma21_accept, ac12_lemma21_accept]
  have hsum : ∑ x' : Vec n, ∑ y' : Vec n,
      star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
        (ψ₁.ofLp x' * ψ₂.ofLp y' * φ.ofLp w) =
      inner ℂ (subspaceState A) ψ₁ * inner ℂ (subspaceState A) ψ₂ * φ.ofLp w := by
    rw [PiLp.inner_apply, PiLp.inner_apply, sum_mul, sum_mul]
    refine sum_congr rfl fun x' _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun y' _ => ?_
    simp only [RCLike.inner_apply', ← Complex.star_def, star_mul]
    ring
  change (subspaceState A).ofLp x * (subspaceState A).ofLp y * _ = _
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

end Papers.arxiv_2110_09733
