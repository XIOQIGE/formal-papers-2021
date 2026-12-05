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

public import Papers.arxiv_2110_09733.AaronsonChristiano
public import Papers.arxiv_2110_09733.SimpleFQMHybrid
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Banknote Pair Bounds and Subspace Lifting (`thm:h3` & Lifting Geometry)

This module establishes the pair-decomposition cloning bound (`lemma_h3`, `main.tex:480-486`) and
the canonical subspace-lifting geometry used in the assumption-free `h1 → h2` reduction of
Section 4 (`main.tex:436-486`):

* `reassocPair`, `sum_fullVerMultiOp_eq_twoCopyAcceptProb`, `fullMultiAcceptProb_le_sum_pairs`,
  and `lemma_h3`.
* `splitVecEquiv`, `liftSubspace`, `liftRefV`, `liftRefW`, `exists_liftSubspace_of_between`,
  `embedLiftState`, `embedLiftState_subspaceState`, and `twoCopyAcceptProb_map_liftSubspace_le`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Quantum
open scoped BigOperators NNReal ENNReal

/-! ### Part A: Multi-banknote pair decomposition & `lemma_h3` -/

private theorem ofLp_sum_eq {α : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ α) (x : α) :
    (∑ a ∈ s, f a).ofLp x = ∑ a ∈ s, (f a).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem liftSlotLin_comm {α W : Type*} {u : ℕ} [Finite α]
    {k₁ k₂ : Fin u} (hne : k₁ ≠ k₂)
    (L₁ L₂ : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) :
    FQMScheme.liftSlotLin (W := W) k₁ L₁ ∘ₗ FQMScheme.liftSlotLin k₂ L₂ =
      FQMScheme.liftSlotLin k₂ L₂ ∘ₗ FQMScheme.liftSlotLin k₁ L₁ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let eBasis : α → EuclideanSpace ℂ α := fun a =>
    WithLp.toLp 2 (Pi.single (M := fun _ : α => ℂ) a (1 : ℂ))
  have hexpand : ∀ (L : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
      (φ : EuclideanSpace ℂ α) (x : α),
      (L φ).ofLp x = ∑ a : α, φ.ofLp a * (L (eBasis a)).ofLp x := by
    intro L φ x
    have hφ : φ = ∑ a : α, φ.ofLp a • eBasis a := by
      ext y
      rw [ofLp_sum_eq]
      rw [sum_eq_single y
        (fun a _ ha => by
          rw [PiLp.smul_apply, smul_eq_mul]
          change φ.ofLp a * Pi.single (M := fun _ : α => ℂ) a (1 : ℂ) y = 0
          simp [ha.symm])
        (fun h => absurd (mem_univ _) h)]
      rw [PiLp.smul_apply, smul_eq_mul]
      change φ.ofLp y = φ.ofLp y * Pi.single (M := fun _ : α => ℂ) y (1 : ℂ) y
      simp
    conv_lhs => rw [hφ, map_sum]
    rw [ofLp_sum_eq]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  ext Φ ⟨f, w⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, FQMScheme.liftSlotLin_apply,
    FQMScheme.liftSlotLin_apply]
  rw [hexpand L₁, hexpand L₂]
  have h1 : ∀ a : α,
      (WithLp.toLp 2 fun a' : α =>
        (FQMScheme.liftSlotLin k₂ L₂ Φ).ofLp (Function.update f k₁ a', w)).ofLp a =
        ∑ b : α, Φ.ofLp (Function.update (Function.update f k₁ a) k₂ b, w) *
          (L₂ (eBasis b)).ofLp (f k₂) := by
    intro a
    change (FQMScheme.liftSlotLin k₂ L₂ Φ).ofLp (Function.update f k₁ a, w) = _
    rw [FQMScheme.liftSlotLin_apply, hexpand L₂, Function.update_of_ne hne.symm]
  have h2 : ∀ b : α,
      (WithLp.toLp 2 fun b' : α =>
        (FQMScheme.liftSlotLin k₁ L₁ Φ).ofLp (Function.update f k₂ b', w)).ofLp b =
        ∑ a : α, Φ.ofLp (Function.update (Function.update f k₂ b) k₁ a, w) *
          (L₁ (eBasis a)).ofLp (f k₁) := by
    intro b
    change (FQMScheme.liftSlotLin k₁ L₁ Φ).ofLp (Function.update f k₂ b, w) = _
    rw [FQMScheme.liftSlotLin_apply, hexpand L₁, Function.update_of_ne hne]
  have hlhs : ∑ a : α,
      (WithLp.toLp 2 fun a' : α =>
        (FQMScheme.liftSlotLin k₂ L₂ Φ).ofLp (Function.update f k₁ a', w)).ofLp a *
        (L₁ (eBasis a)).ofLp (f k₁) =
      ∑ a : α, ∑ b : α,
        Φ.ofLp (Function.update (Function.update f k₁ a) k₂ b, w) *
          (L₂ (eBasis b)).ofLp (f k₂) * (L₁ (eBasis a)).ofLp (f k₁) := by
    refine sum_congr rfl fun a _ => by rw [h1 a, sum_mul]
  have hrhs : ∑ b : α,
      (WithLp.toLp 2 fun b' : α =>
        (FQMScheme.liftSlotLin k₁ L₁ Φ).ofLp (Function.update f k₂ b', w)).ofLp b *
        (L₂ (eBasis b)).ofLp (f k₂) =
      ∑ b : α, ∑ a : α,
        Φ.ofLp (Function.update (Function.update f k₂ b) k₁ a, w) *
          (L₁ (eBasis a)).ofLp (f k₁) * (L₂ (eBasis b)).ofLp (f k₂) := by
    refine sum_congr rfl fun b _ => by rw [h2 b, sum_mul]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [Function.update_comm hne]
  ring

private theorem sum_norm_sq_liftSlotLin_verBranch {n u : ℕ} {W : Type*} [Fintype W]
    (k : Fin u) (V Wsub : SubspaceZ2 n)
    (Φ : EuclideanSpace ℂ ((Fin u → Vec n) × W)) :
    ∑ b : Bool × Bool, ‖FQMScheme.liftSlotLin k (verBranch V Wsub b.1 b.2) Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
  classical
  let e : ((Fin u → Vec n) × W) ≃ (Vec n × (({j : Fin u // j ≠ k} → Vec n) × W)) :=
    { toFun := fun p => (p.1 k, (fun j => p.1 j.1), p.2)
      invFun := fun q => ((fun i => if h : i = k then q.1 else q.2.1 ⟨i, h⟩), q.2.2)
      left_inv := fun ⟨f, w⟩ => Prod.ext (funext fun i => by by_cases h : i = k <;> simp [h]) rfl
      right_inv := fun ⟨x, frest, w⟩ =>
        Prod.ext (by simp) (Prod.ext (funext fun ⟨j, hj⟩ => by simp [hj]) rfl) }
  simp_rw [EuclideanSpace.norm_sq_eq]
  have hL : ∀ b : Bool × Bool,
      ∑ p : (Fin u → Vec n) × W,
        ‖(FQMScheme.liftSlotLin k (verBranch V Wsub b.1 b.2) Φ).ofLp p‖ ^ 2 =
      ∑ r : ({j : Fin u // j ≠ k} → Vec n) × W,
        ‖verBranch V Wsub b.1 b.2 (WithLp.toLp 2 fun x : Vec n => Φ.ofLp (e.symm (x, r)))‖ ^ 2 := by
    intro b
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun x _ => ?_
    have he_eq : e.symm (x, r) = ((fun i => if h : i = k then x else r.1 ⟨i, h⟩), r.2) := rfl
    rw [he_eq, FQMScheme.liftSlotLin_apply]
    simp only [↓reduceDIte]
    have hupd : (fun a : Vec n =>
        Φ.ofLp (Function.update (fun i => if h : i = k then x else r.1 ⟨i, h⟩) k a, r.2)) =
        (fun a : Vec n => Φ.ofLp (e.symm (a, r))) := by
      funext a
      have harg : (Function.update (fun i => if h : i = k then x else r.1 ⟨i, h⟩) k a, r.2) =
          e.symm (a, r) := by
        refine Prod.ext (funext fun i => ?_) rfl
        by_cases h : i = k <;> simp [e, Function.update, h]
      rw [harg]
    rw [hupd]
  simp_rw [hL]
  rw [Finset.sum_comm]
  have hR : ∑ p : (Fin u → Vec n) × W, ‖Φ.ofLp p‖ ^ 2 =
      ∑ r : ({j : Fin u // j ≠ k} → Vec n) × W,
        ‖WithLp.toLp 2 fun x : Vec n => Φ.ofLp (e.symm (x, r))‖ ^ 2 := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  rw [hR]
  refine sum_congr rfl fun r _ => sum_norm_sq_verBranch V Wsub _

/-- Bijection focusing on two distinct banknote slots `i ≠ j : Fin u`. -/
def reassocPairEquiv {α W : Type*} {u : ℕ} {i j : Fin u} (hij : i ≠ j) :
    ((Fin u → α) × W) ≃ (α × α × (({k : Fin u // k ≠ i ∧ k ≠ j} → α) × W)) where
  toFun p := (p.1 i, p.1 j, (fun k => p.1 k.1), p.2)
  invFun q :=
    ((fun r => if hi : r = i then q.1 else if hj : r = j then q.2.1 else q.2.2.1 ⟨r, hi, hj⟩),
      q.2.2.2)
  left_inv := fun ⟨f, w⟩ => by
    refine Prod.ext (funext fun r => ?_) rfl
    by_cases hi : r = i
    · subst hi; simp
    · by_cases hj : r = j
      · subst hj; simp [hi]
      · simp [hi, hj]
  right_inv := fun ⟨x, y, frest, w⟩ => by
    refine Prod.ext (by simp) (Prod.ext (by simp [hij.symm]) (Prod.ext ?_ rfl))
    funext ⟨k, hki, hkj⟩; simp [hki, hkj]

/-- Unitary focusing on two distinct banknote slots `i ≠ j : Fin u`. -/
noncomputable def reassocPair {α W : Type*} {u : ℕ} [Fintype α] [Fintype W]
    {i j : Fin u} (hij : i ≠ j) :
    EuclideanSpace ℂ ((Fin u → α) × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (α × α × (({k : Fin u // k ≠ i ∧ k ≠ j} → α) × W)) :=
  equivUnitary (reassocPairEquiv hij)

theorem reassocPair_apply {α W : Type*} {u : ℕ} [Fintype α] [Fintype W]
    {i j : Fin u} (hij : i ≠ j) (Φ : EuclideanSpace ℂ ((Fin u → α) × W))
    (q : α × α × (({k : Fin u // k ≠ i ∧ k ≠ j} → α) × W)) :
    (reassocPair hij Φ).ofLp q = Φ.ofLp ((reassocPairEquiv hij).symm q) := by
  rw [reassocPair, equivUnitary_apply]

private noncomputable def partialAccept {n u : ℕ} {W : Type*} [Fintype W]
    (A : SubspaceZ2 n) (i j : Fin u) :
    (k : ℕ) → k ≤ u →
      EuclideanSpace ℂ ((Fin u → Vec n) × W) →ₗ[ℂ] EuclideanSpace ℂ ((Fin u → Vec n) × W)
  | 0, _ => LinearMap.id
  | k + 1, hk =>
    (if (⟨k, hk⟩ : Fin u) = i ∨ (⟨k, hk⟩ : Fin u) = j then
      FQMScheme.liftSlotLin ⟨k, hk⟩ (verAcceptOp A (orthComplement A))
    else LinearMap.id) ∘ₗ partialAccept A i j k (Nat.le_of_succ_le hk)

private def snocBB {k : ℕ} (ω' : Fin k → Bool × Bool) (b : Bool × Bool) :
    Fin (k + 1) → Bool × Bool :=
  Fin.snoc (α := fun _ => Bool × Bool) ω' b

/-- Summing `‖fullVerMultiOp A ω Φ‖²` over all outcome profiles `ω` that accept on both slots `i`
and `j` (`i ≠ j`) equals `twoCopyAcceptProb A (reassocPair hij Φ)`. -/
theorem sum_fullVerMultiOp_eq_twoCopyAcceptProb {n u : ℕ} {W : Type*} [Fintype W]
    (A : SubspaceZ2 n) {i j : Fin u} (hij : i ≠ j)
    (Φ : EuclideanSpace ℂ ((Fin u → Vec n) × W)) :
    (∑ ω : Fin u → Bool × Bool with ω i = (true, true) ∧ ω j = (true, true),
      ‖fullVerMultiOp A ω Φ‖ ^ 2) = twoCopyAcceptProb A (reassocPair hij Φ) := by
  classical
  have hstep : ∀ (k : ℕ) (hk : k ≤ u)
      (Ψ : EuclideanSpace ℂ ((Fin u → Vec n) × W)),
      (∑ ω : Fin k → Bool × Bool with
          (∀ h : i.1 < k, ω ⟨i.1, h⟩ = (true, true)) ∧
          (∀ h : j.1 < k, ω ⟨j.1, h⟩ = (true, true)),
        ‖fullVerMultiOpAux A
            (fun r : Fin u => if hr : r.1 < k then ω ⟨r.1, hr⟩ else (false, false))
            k hk Ψ‖ ^ 2) =
        ‖partialAccept A i j k hk Ψ‖ ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      intro Ψ
      have hsub : (Finset.univ.filter fun ω : Fin 0 → Bool × Bool =>
          (∀ h : i.1 < 0, ω ⟨i.1, h⟩ = (true, true)) ∧
          (∀ h : j.1 < 0, ω ⟨j.1, h⟩ = (true, true))) = {Fin.elim0} := by
        ext ω
        simp only [mem_filter, mem_univ, mem_singleton, Nat.not_lt_zero,
          IsEmpty.forall_iff, and_self, true_iff]
        funext x; exact x.elim0
      rw [hsub, sum_singleton, fullVerMultiOpAux_zero]
      rfl
    | succ k ih =>
      intro Ψ
      let eFin : (Fin (k + 1) → Bool × Bool) ≃ ((Fin k → Bool × Bool) × (Bool × Bool)) :=
        { toFun := fun ω => (fun r => ω r.castSucc, ω (Fin.last k))
          invFun := fun p => snocBB p.1 p.2
          left_inv := fun ω => funext fun r =>
            Fin.lastCases (by simp [snocBB]) (fun r' => by simp [snocBB]) r
          right_inv := fun ⟨ω', b⟩ =>
            Prod.ext (funext fun r => by simp [snocBB]) (by simp [snocBB]) }
      have haux_eq : ∀ (ω' : Fin k → Bool × Bool) (b : Bool × Bool),
          fullVerMultiOpAux A
            (fun r : Fin u => if hr : r.1 < k + 1 then snocBB ω' b ⟨r.1, hr⟩ else (false, false))
            (k + 1) hk Ψ =
          FQMScheme.liftSlotLin ⟨k, hk⟩ (verBranch A (orthComplement A) b.1 b.2)
            (fullVerMultiOpAux A
              (fun r : Fin u => if hr : r.1 < k then ω' ⟨r.1, hr⟩ else (false, false))
              k (Nat.le_of_succ_le hk) Ψ) := by
        intro ω' b
        rw [fullVerMultiOpAux_succ, LinearMap.comp_apply]
        have hlast : (if hr : (⟨k, hk⟩ : Fin u).1 < k + 1 then
            snocBB ω' b ⟨(⟨k, hk⟩ : Fin u).1, hr⟩ else (false, false)) = b := by
          simp only [Nat.lt_succ_self, ↓reduceDIte, snocBB]
          exact Fin.snoc_last (α := fun _ => Bool × Bool) b ω'
        rw [hlast]
        congr 1
        have hcongr : ∀ (t : ℕ) (ht : t ≤ k) (ω₁ ω₂ : Fin u → Bool × Bool),
            (∀ r : Fin u, r.1 < t → ω₁ r = ω₂ r) →
            fullVerMultiOpAux (W := W) A ω₁ t (le_trans ht (Nat.le_of_succ_le hk)) =
              fullVerMultiOpAux (W := W) A ω₂ t (le_trans ht (Nat.le_of_succ_le hk)) := by
          intro t ht ω₁ ω₂ hagree
          induction t with
          | zero => rw [fullVerMultiOpAux_zero, fullVerMultiOpAux_zero]
          | succ t iht =>
            rw [fullVerMultiOpAux_succ, fullVerMultiOpAux_succ,
              iht (Nat.le_of_succ_le ht) (fun r hr => hagree r (Nat.lt_succ_of_lt hr)),
              hagree ⟨t, le_trans ht (Nat.le_of_succ_le hk)⟩ (Nat.lt_succ_self t)]
        rw [hcongr k le_rfl
          (fun r : Fin u => if hr : r.1 < k + 1 then snocBB ω' b ⟨r.1, hr⟩ else (false, false))
          (fun r : Fin u => if hr : r.1 < k then ω' ⟨r.1, hr⟩ else (false, false))
          (fun r hr => by
            have hr' : r.1 < k + 1 := Nat.lt_succ_of_lt hr
            simp only [hr, hr', ↓reduceDIte, snocBB]
            have heq : (⟨r.1, hr'⟩ : Fin (k + 1)) = (⟨r.1, hr⟩ : Fin k).castSucc := rfl
            rw [heq, Fin.snoc_castSucc])]
      rw [sum_filter, ← Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      by_cases hkij : (⟨k, hk⟩ : Fin u) = i ∨ (⟨k, hk⟩ : Fin u) = j
      · have hb_force : ∀ (ω' : Fin k → Bool × Bool) (b : Bool × Bool),
            ((∀ h : i.1 < k + 1, snocBB ω' b ⟨i.1, h⟩ = (true, true)) ∧
             (∀ h : j.1 < k + 1, snocBB ω' b ⟨j.1, h⟩ = (true, true))) ↔
            (((∀ h : i.1 < k, ω' ⟨i.1, h⟩ = (true, true)) ∧
              (∀ h : j.1 < k, ω' ⟨j.1, h⟩ = (true, true))) ∧ b = (true, true)) := by
          intro ω' b
          constructor
          · rintro ⟨hi, hj⟩
            refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
            · have := hi (Nat.lt_succ_of_lt h)
              rwa [snocBB, show (⟨i.1, Nat.lt_succ_of_lt h⟩ : Fin (k + 1)) =
                (⟨i.1, h⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc] at this
            · have := hj (Nat.lt_succ_of_lt h)
              rwa [snocBB, show (⟨j.1, Nat.lt_succ_of_lt h⟩ : Fin (k + 1)) =
                (⟨j.1, h⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc] at this
            · rcases hkij with hki | hkj
              · have hval : i.1 = k := (congrArg Fin.val hki).symm
                have := hi (by omega)
                rwa [snocBB, show (⟨i.1, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext hval,
                  Fin.snoc_last] at this
              · have hval : j.1 = k := (congrArg Fin.val hkj).symm
                have := hj (by omega)
                rwa [snocBB, show (⟨j.1, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext hval,
                  Fin.snoc_last] at this
          · rintro ⟨⟨hi, hj⟩, rfl⟩
            constructor
            · intro h
              by_cases hlt : i.1 < k
              · rw [snocBB, show (⟨i.1, h⟩ : Fin (k + 1)) = (⟨i.1, hlt⟩ : Fin k).castSucc from rfl,
                  Fin.snoc_castSucc]
                exact hi hlt
              · rw [snocBB, show (⟨i.1, h⟩ : Fin (k + 1)) = Fin.last k from
                  Fin.ext (by dsimp [Fin.last]; omega), Fin.snoc_last]
            · intro h
              by_cases hlt : j.1 < k
              · rw [snocBB, show (⟨j.1, h⟩ : Fin (k + 1)) = (⟨j.1, hlt⟩ : Fin k).castSucc from rfl,
                  Fin.snoc_castSucc]
                exact hj hlt
              · rw [snocBB, show (⟨j.1, h⟩ : Fin (k + 1)) = Fin.last k from
                  Fin.ext (by dsimp [Fin.last]; omega), Fin.snoc_last]
        have hcomm_aux : ∀ (t : ℕ) (ht : t ≤ k) (ω₀ : Fin u → Bool × Bool)
            (L : EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n)),
            FQMScheme.liftSlotLin (W := W) ⟨k, hk⟩ L ∘ₗ
              fullVerMultiOpAux A ω₀ t (le_trans ht (Nat.le_of_succ_le hk)) =
            fullVerMultiOpAux A ω₀ t (le_trans ht (Nat.le_of_succ_le hk)) ∘ₗ
              FQMScheme.liftSlotLin ⟨k, hk⟩ L := by
          intro t ht ω₀ L
          induction t with
          | zero =>
            rw [fullVerMultiOpAux_zero, LinearMap.comp_id, LinearMap.id_comp]
          | succ t iht =>
            have hne : (⟨k, hk⟩ : Fin u) ≠ ⟨t, le_trans ht (Nat.le_of_succ_le hk)⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [fullVerMultiOpAux_succ, ← LinearMap.comp_assoc, liftSlotLin_comm hne,
              LinearMap.comp_assoc, iht (Nat.le_of_succ_le ht), ← LinearMap.comp_assoc]
        have hcomm_part : ∀ (t : ℕ) (ht : t ≤ k)
            (L : EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n)),
            FQMScheme.liftSlotLin (W := W) ⟨k, hk⟩ L ∘ₗ
              partialAccept A i j t (le_trans ht (Nat.le_of_succ_le hk)) =
            partialAccept A i j t (le_trans ht (Nat.le_of_succ_le hk)) ∘ₗ
              FQMScheme.liftSlotLin ⟨k, hk⟩ L := by
          intro t ht L
          induction t with
          | zero =>
            dsimp only [partialAccept]
            rw [LinearMap.comp_id, LinearMap.id_comp]
          | succ t iht =>
            have hne : (⟨k, hk⟩ : Fin u) ≠ ⟨t, le_trans ht (Nat.le_of_succ_le hk)⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            dsimp only [partialAccept]
            split_ifs
            · rw [← LinearMap.comp_assoc, liftSlotLin_comm hne, LinearMap.comp_assoc,
                iht (Nat.le_of_succ_le ht), ← LinearMap.comp_assoc]
            · rw [LinearMap.id_comp, iht (Nat.le_of_succ_le ht)]
        have hsum_eq :
            (∑ ω' : Fin k → Bool × Bool, ∑ b : Bool × Bool,
              if (∀ h : i.1 < k + 1, snocBB ω' b ⟨i.1, h⟩ = (true, true)) ∧
                 (∀ h : j.1 < k + 1, snocBB ω' b ⟨j.1, h⟩ = (true, true)) then
                ‖fullVerMultiOpAux A (fun r : Fin u =>
                  if hr : r.1 < k + 1 then snocBB ω' b ⟨r.1, hr⟩ else (false, false))
                  (k + 1) hk Ψ‖ ^ 2 else 0) =
            ∑ ω' : Fin k → Bool × Bool with
                (∀ h : i.1 < k, ω' ⟨i.1, h⟩ = (true, true)) ∧
                (∀ h : j.1 < k, ω' ⟨j.1, h⟩ = (true, true)),
              ‖fullVerMultiOpAux A (fun r : Fin u =>
                if hr : r.1 < k then ω' ⟨r.1, hr⟩ else (false, false))
                k (Nat.le_of_succ_le hk)
                (FQMScheme.liftSlotLin ⟨k, hk⟩ (verAcceptOp A (orthComplement A)) Ψ)‖ ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun ω' _ => ?_
          rw [sum_eq_single (true, true)
            (fun b _ hne => by simp only [hb_force, hne, and_false, ↓reduceIte])
            (fun h => absurd (mem_univ _) h)]
          simp only [hb_force, and_true]
          split_ifs with hok
          · rw [haux_eq ω' (true, true), ← verAcceptOp_eq_verBranch]
            have hc := LinearMap.congr_fun
              (hcomm_aux k le_rfl (fun r => if hr : r.1 < k then ω' ⟨r.1, hr⟩ else (false, false))
                (verAcceptOp A (orthComplement A))) Ψ
            simp only [LinearMap.comp_apply] at hc
            rw [hc]
          · rfl
        have hsymm_eFin : ∀ (ω' : Fin k → Bool × Bool) (b : Bool × Bool),
            eFin.symm (ω', b) = snocBB ω' b := fun _ _ => rfl
        simp_rw [hsymm_eFin]
        rw [hsum_eq, ih (Nat.le_of_succ_le hk)
          (FQMScheme.liftSlotLin ⟨k, hk⟩ (verAcceptOp A (orthComplement A)) Ψ)]
        dsimp only [partialAccept]
        simp only [hkij, ↓reduceIte]
        have hc := LinearMap.congr_fun (hcomm_part k le_rfl (verAcceptOp A (orthComplement A))) Ψ
        simp only [LinearMap.comp_apply] at hc ⊢
        rw [hc]
      · have hki : i.1 ≠ k := fun h => hkij (Or.inl (Fin.ext h.symm))
        have hkj : j.1 ≠ k := fun h => hkij (Or.inr (Fin.ext h.symm))
        have hb_indep : ∀ (ω' : Fin k → Bool × Bool) (b : Bool × Bool),
            ((∀ h : i.1 < k + 1, snocBB ω' b ⟨i.1, h⟩ = (true, true)) ∧
             (∀ h : j.1 < k + 1, snocBB ω' b ⟨j.1, h⟩ = (true, true))) ↔
            ((∀ h : i.1 < k, ω' ⟨i.1, h⟩ = (true, true)) ∧
             (∀ h : j.1 < k, ω' ⟨j.1, h⟩ = (true, true))) := by
          intro ω' b
          constructor
          · rintro ⟨hi, hj⟩
            exact ⟨fun h => by
              have := hi (Nat.lt_succ_of_lt h)
              rwa [snocBB, show (⟨i.1, Nat.lt_succ_of_lt h⟩ : Fin (k + 1)) =
                (⟨i.1, h⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc] at this,
              fun h => by
              have := hj (Nat.lt_succ_of_lt h)
              rwa [snocBB, show (⟨j.1, Nat.lt_succ_of_lt h⟩ : Fin (k + 1)) =
                (⟨j.1, h⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc] at this⟩
          · rintro ⟨hi, hj⟩
            exact ⟨fun h => by
              have hlt : i.1 < k := by omega
              rw [snocBB, show (⟨i.1, h⟩ : Fin (k + 1)) = (⟨i.1, hlt⟩ : Fin k).castSucc from rfl,
                Fin.snoc_castSucc]
              exact hi hlt,
              fun h => by
              have hlt : j.1 < k := by omega
              rw [snocBB, show (⟨j.1, h⟩ : Fin (k + 1)) = (⟨j.1, hlt⟩ : Fin k).castSucc from rfl,
                Fin.snoc_castSucc]
              exact hj hlt⟩
        have hsum_eq :
            (∑ ω' : Fin k → Bool × Bool, ∑ b : Bool × Bool,
              if (∀ h : i.1 < k + 1, snocBB ω' b ⟨i.1, h⟩ = (true, true)) ∧
                 (∀ h : j.1 < k + 1, snocBB ω' b ⟨j.1, h⟩ = (true, true)) then
                ‖fullVerMultiOpAux A (fun r : Fin u =>
                  if hr : r.1 < k + 1 then snocBB ω' b ⟨r.1, hr⟩ else (false, false))
                  (k + 1) hk Ψ‖ ^ 2 else 0) =
            ∑ ω' : Fin k → Bool × Bool with
                (∀ h : i.1 < k, ω' ⟨i.1, h⟩ = (true, true)) ∧
                (∀ h : j.1 < k, ω' ⟨j.1, h⟩ = (true, true)),
              ‖fullVerMultiOpAux A (fun r : Fin u =>
                if hr : r.1 < k then ω' ⟨r.1, hr⟩ else (false, false))
                k (Nat.le_of_succ_le hk) Ψ‖ ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun ω' _ => ?_
          simp_rw [hb_indep]
          split_ifs with hok
          · simp_rw [haux_eq ω']
            exact sum_norm_sq_liftSlotLin_verBranch ⟨k, hk⟩ A (orthComplement A) _
          · simp
        have hsymm_eFin : ∀ (ω' : Fin k → Bool × Bool) (b : Bool × Bool),
            eFin.symm (ω', b) = snocBB ω' b := fun _ _ => rfl
        simp_rw [hsymm_eFin]
        rw [hsum_eq, ih (Nat.le_of_succ_le hk) Ψ]
        dsimp only [partialAccept]
        simp only [hkij, ↓reduceIte, LinearMap.id_comp]
  have hpart_eq : partialAccept (W := W) A i j u le_rfl =
      FQMScheme.liftSlotLin i (verAcceptOp A (orthComplement A)) ∘ₗ
        FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) := by
    have hgen : ∀ (k : ℕ) (hk : k ≤ u),
        partialAccept (W := W) A i j k hk =
          (if i.1 < k then FQMScheme.liftSlotLin i (verAcceptOp A (orthComplement A))
            else LinearMap.id) ∘ₗ
          (if j.1 < k then FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A))
            else LinearMap.id) := by
      intro k hk
      induction k with
      | zero => simp [partialAccept]
      | succ k ih =>
        dsimp only [partialAccept]
        rw [ih (Nat.le_of_succ_le hk)]
        by_cases hki : (⟨k, hk⟩ : Fin u) = i
        · have hkj : (⟨k, hk⟩ : Fin u) ≠ j := fun h => hij (hki.symm.trans h)
          have hik : ¬ i.1 < k := by rw [← hki]; exact lt_irrefl k
          have hik1 : i.1 < k + 1 := by rw [← hki]; exact Nat.lt_succ_self k
          have hjk_iff : j.1 < k + 1 ↔ j.1 < k := by
            have hne : j.1 ≠ k := fun h => hkj (Fin.ext h.symm)
            omega
          simp only [hki, true_or, ↓reduceIte, hik, hik1, hjk_iff, LinearMap.id_comp]
        · by_cases hkj : (⟨k, hk⟩ : Fin u) = j
          · have hjk : ¬ j.1 < k := by rw [← hkj]; exact lt_irrefl k
            have hjk1 : j.1 < k + 1 := by rw [← hkj]; exact Nat.lt_succ_self k
            have hik_iff : i.1 < k + 1 ↔ i.1 < k := by
              have hne : i.1 ≠ k := fun h => hki (Fin.ext h.symm)
              omega
            simp only [hkj, or_true, ↓reduceIte, hjk, hjk1, hik_iff, LinearMap.comp_id]
            by_cases hi : i.1 < k
            · simp only [hi, ↓reduceIte]
              exact liftSlotLin_comm hij.symm _ _
            · simp only [hi, ↓reduceIte, LinearMap.id_comp, LinearMap.comp_id]
          · have hik_iff : i.1 < k + 1 ↔ i.1 < k := by
              have hne : i.1 ≠ k := fun h => hki (Fin.ext h.symm)
              omega
            have hjk_iff : j.1 < k + 1 ↔ j.1 < k := by
              have hne : j.1 ≠ k := fun h => hkj (Fin.ext h.symm)
              omega
            simp only [hki, hkj, or_self, ↓reduceIte, hik_iff, hjk_iff, LinearMap.id_comp]
    have h := hgen u le_rfl
    simpa only [i.isLt, j.isLt, ↓reduceIte] using h
  have hlhs_eq :
      (∑ ω : Fin u → Bool × Bool with ω i = (true, true) ∧ ω j = (true, true),
        ‖fullVerMultiOp A ω Φ‖ ^ 2) =
      ‖partialAccept A i j u le_rfl Φ‖ ^ 2 := by
    rw [← hstep u le_rfl Φ]
    refine sum_congr ?_ fun ω _ => ?_
    · ext ω
      simp only [mem_filter, mem_univ, true_and, i.isLt, j.isLt, forall_true_left]
    · rw [fullVerMultiOp_eq]
      have hω : (fun r : Fin u => if hr : r.1 < u then ω ⟨r.1, hr⟩ else (false, false)) = ω := by
        funext r; simp [r.isLt]
      rw [hω]
  rw [hlhs_eq, hpart_eq, LinearMap.comp_apply, twoCopyAcceptProb_eq_norm_sq]
  have hvec_eq : reassocPair hij
      (FQMScheme.liftSlotLin i (verAcceptOp A (orthComplement A))
        (FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) Φ)) =
      twoCopyAcceptOp A (reassocPair hij Φ) := by
    ext ⟨x, y, frest, w⟩
    rw [reassocPair, equivUnitary_apply, twoCopyAcceptOp_apply]
    set f0 : Fin u → Vec n := (reassocPairEquiv hij).symm (x, y, frest, w) |>.1
    have hf0_i : f0 i = x := by simp [f0, reassocPairEquiv]
    have hf0_j : f0 j = y := by simp [f0, reassocPairEquiv, hij.symm]
    change (FQMScheme.liftSlotLin i (verAcceptOp A (orthComplement A))
      (FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) Φ)).ofLp (f0, w) = _
    rw [FQMScheme.liftSlotLin_apply, ac12_lemma21_accept, PiLp.smul_apply, smul_eq_mul, hf0_i,
      PiLp.inner_apply]
    have hinner : ∀ x' : Vec n,
        (WithLp.toLp 2 fun a : Vec n =>
          (FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) Φ).ofLp
            (Function.update f0 i a, w)).ofLp x' =
          inner ℂ (subspaceState A)
            (WithLp.toLp 2 fun y' : Vec n =>
              Φ.ofLp (Function.update (Function.update f0 i x') j y', w)) *
            (subspaceState A).ofLp y := by
      intro x'
      change (FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) Φ).ofLp
        (Function.update f0 i x', w) = _
      rw [FQMScheme.liftSlotLin_apply, ac12_lemma21_accept, PiLp.smul_apply, smul_eq_mul,
        Function.update_of_ne hij.symm, hf0_j]
    have hterm_eq : ∀ x' : Vec n,
        inner ℂ ((subspaceState A).ofLp x')
          ((WithLp.toLp 2 fun a : Vec n =>
            (FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) Φ).ofLp
              (Function.update f0 i a, w)).ofLp x') =
        ∑ y' : Vec n,
          star ((subspaceState A).ofLp x') *
            (star ((subspaceState A).ofLp y') *
              Φ.ofLp (Function.update (Function.update f0 i x') j y', w) *
              (subspaceState A).ofLp y) := by
      intro x'
      rw [hinner x', PiLp.inner_apply, RCLike.inner_apply', ← Complex.star_def, sum_mul, mul_sum]
      refine sum_congr rfl fun y' _ => ?_
      rw [RCLike.inner_apply', ← Complex.star_def]
    have hsum_lhs : (∑ x' : Vec n,
        inner ℂ ((subspaceState A).ofLp x')
          ((WithLp.toLp 2 fun a : Vec n =>
            (FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) Φ).ofLp
              (Function.update f0 i a, w)).ofLp x')) * (subspaceState A).ofLp x =
        (∑ x' : Vec n, ∑ y' : Vec n,
          star ((subspaceState A).ofLp x') *
            (star ((subspaceState A).ofLp y') *
              Φ.ofLp (Function.update (Function.update f0 i x') j y', w) *
              (subspaceState A).ofLp y)) * (subspaceState A).ofLp x := by
      rw [sum_congr rfl fun x' _ => hterm_eq x']
    change (∑ x' : Vec n,
        inner ℂ ((subspaceState A).ofLp x')
          ((WithLp.toLp 2 fun a : Vec n =>
            (FQMScheme.liftSlotLin j (verAcceptOp A (orthComplement A)) Φ).ofLp
              (Function.update f0 i a, w)).ofLp x')) * (subspaceState A).ofLp x = _
    rw [hsum_lhs]
    have hsymm : ∀ x' y' : Vec n,
        (Function.update (Function.update f0 i x') j y', w) =
          (reassocPairEquiv hij).symm (x', y', frest, w) := by
      intro x' y'
      refine Prod.ext (funext fun r => ?_) rfl
      by_cases hri : r = i
      · subst hri; simp [Function.update, hij, reassocPairEquiv]
      · by_cases hrj : r = j
        · subst hrj; simp [Function.update, hri, reassocPairEquiv]
        · simp [Function.update, hri, hrj, f0, reassocPairEquiv]
    have hpull : (∑ x' : Vec n, ∑ y' : Vec n,
        star ((subspaceState A).ofLp x') *
          (star ((subspaceState A).ofLp y') *
            Φ.ofLp (Function.update (Function.update f0 i x') j y', w) *
            (subspaceState A).ofLp y)) * (subspaceState A).ofLp x =
        (subspaceState A).ofLp x * (subspaceState A).ofLp y *
          ∑ x' : Vec n, ∑ y' : Vec n,
            star ((subspaceState A).ofLp x' * (subspaceState A).ofLp y') *
              (reassocPair hij Φ).ofLp (x', y', frest, w) := by
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun x' _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun y' _ => ?_
      rw [reassocPair, equivUnitary_apply, ← hsymm x' y', star_mul]
      ring
    simpa only [reassocPair, mul_assoc] using hpull
  rw [← hvec_eq, LinearIsometryEquiv.norm_map]

/-- Union bound over pairs `i < j : Fin u`: the probability that at least `2` of `u` banknotes
pass full verification is bounded by the sum of `twoCopyAcceptProb` over all pairs `i < j`. -/
theorem fullMultiAcceptProb_le_sum_pairs {n u : ℕ} {W : Type*} [Fintype W]
    (A : SubspaceZ2 n) (Φ : EuclideanSpace ℂ ((Fin u → Vec n) × W)) :
    fullMultiAcceptProb A Φ ≤
      ∑ i : Fin u, ∑ j : Fin u,
        if h : i < j then twoCopyAcceptProb A (reassocPair h.ne Φ) else 0 := by
  classical
  rw [fullMultiAcceptProb_eq]
  have hcover : ∀ ω : Fin u → Bool × Bool,
      2 ≤ #(Finset.univ.filter fun k : Fin u => ((ω k).1 && (ω k).2) = true) →
      ∃ i j : Fin u, i < j ∧ ω i = (true, true) ∧ ω j = (true, true) := by
    intro ω hcard
    have h1lt : 1 < #(Finset.univ.filter fun k : Fin u => ((ω k).1 && (ω k).2) = true) := by
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    have ha_tt : ω a = (true, true) := by
      have h := (mem_filter.mp ha).2
      rcases hωa : ω a with ⟨b₁, b₂⟩; rw [hωa] at h; cases b₁ <;> cases b₂ <;> simp at h ⊢
    have hb_tt : ω b = (true, true) := by
      have h := (mem_filter.mp hb).2
      rcases hωb : ω b with ⟨b₁, b₂⟩; rw [hωb] at h; cases b₁ <;> cases b₂ <;> simp at h ⊢
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, ha_tt, hb_tt⟩
    · exact ⟨b, a, hgt, hb_tt, ha_tt⟩
  have hterm : ∀ ω : Fin u → Bool × Bool,
      (if 2 ≤ #(Finset.univ.filter fun k : Fin u => ((ω k).1 && (ω k).2) = true) then
        ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0) ≤
      ∑ i : Fin u, ∑ j : Fin u,
        if i < j ∧ ω i = (true, true) ∧ ω j = (true, true) then
          ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0 := by
    intro ω
    split_ifs with hwin
    · obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ := hcover ω hwin
      have hinner : (if i₀ < j₀ ∧ ω i₀ = (true, true) ∧ ω j₀ = (true, true) then
          ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0) ≤
          ∑ j : Fin u, if i₀ < j ∧ ω i₀ = (true, true) ∧ ω j = (true, true) then
            ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0 :=
        Finset.single_le_sum
          (f := fun j : Fin u => if i₀ < j ∧ ω i₀ = (true, true) ∧ ω j = (true, true) then
            ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0)
          (fun j _ => by split_ifs <;> positivity) (mem_univ j₀)
      have houter : (∑ j : Fin u, if i₀ < j ∧ ω i₀ = (true, true) ∧ ω j = (true, true) then
          ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0) ≤
          ∑ i : Fin u, ∑ j : Fin u, if i < j ∧ ω i = (true, true) ∧ ω j = (true, true) then
            ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0 :=
        Finset.single_le_sum
          (f := fun i : Fin u => ∑ j : Fin u,
            if i < j ∧ ω i = (true, true) ∧ ω j = (true, true) then
              ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0)
          (fun i _ => sum_nonneg fun j _ => by split_ifs <;> positivity) (mem_univ i₀)
      have hlhs_i : (if i₀ < j₀ ∧ ω i₀ = (true, true) ∧ ω j₀ = (true, true) then
          ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0) = ‖fullVerMultiOp A ω Φ‖ ^ 2 := by
        simp [hij₀, hi₀, hj₀]
      rw [hlhs_i] at hinner
      exact hinner.trans houter
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  rw [sum_filter]
  calc ∑ ω : Fin u → Bool × Bool,
          (if 2 ≤ #(Finset.univ.filter fun k : Fin u => ((ω k).1 && (ω k).2) = true) then
            ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0)
      ≤ ∑ ω : Fin u → Bool × Bool, ∑ i : Fin u, ∑ j : Fin u,
          if i < j ∧ ω i = (true, true) ∧ ω j = (true, true) then
            ‖fullVerMultiOp A ω Φ‖ ^ 2 else 0 := sum_le_sum fun ω _ => hterm ω
    _ = ∑ i : Fin u, ∑ j : Fin u,
          if h : i < j then
            ∑ ω : Fin u → Bool × Bool with ω i = (true, true) ∧ ω j = (true, true),
              ‖fullVerMultiOp A ω Φ‖ ^ 2
          else 0 := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : i < j
        · simp only [h, true_and, ↓reduceDIte, sum_filter]
        · simp only [h, false_and, ↓reduceIte, ↓reduceDIte, sum_const_zero]
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : i < j
        · simp only [h, ↓reduceDIte, sum_fullVerMultiOp_eq_twoCopyAcceptProb A h.ne Φ]
        · simp only [h, ↓reduceDIte]

/-- **Lemma `thm:h3` (Multi-banknote `h2` cloning bound, `main.tex:480-486`)**:
for any `d ≥ 8`, `u` purported banknotes, and `T`-query quantum adversary against `acOracle A`,
the average probability over `A ∈ subspacesOfDim (2 * d) d` that at least `2` banknotes pass
full verification is at most `u^2 * (2^24 + 768^2 * T^2) * 2^{-d}`. -/
theorem lemma_h3 {d u : ℕ} (hd : 8 ≤ d) {W₀ : Type*} [Fintype W₀]
    (U : ℕ → ValueState (Bool × Vec (2 * d)) Bool ((Fin u → Vec (2 * d)) × W₀) →ₗᵢ[ℂ]
      ValueState (Bool × Vec (2 * d)) Bool ((Fin u → Vec (2 * d)) × W₀))
    (E : EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ]
      ValueState (Bool × Vec (2 * d)) Bool ((Fin u → Vec (2 * d)) × W₀))
    (T : ℕ) :
    (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
      ∑ A ∈ subspacesOfDim (2 * d) d,
        fullMultiAcceptProb A
          (equivUnitary
            { toFun := fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)
              invFun := fun q => (q.2.1, q.2.2.1, q.1, q.2.2.2)
              left_inv := fun ⟨_, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl }
            (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)) ≤
      (u : ℝ) ^ 2 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ d) := by
  classical
  let eMulti : ((Bool × Vec (2 * d)) × Bool × (Fin u → Vec (2 * d)) × W₀) ≃
      ((Fin u → Vec (2 * d)) × (Bool × Vec (2 * d)) × Bool × W₀) :=
    { toFun := fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)
      invFun := fun q => (q.2.1, q.2.2.1, q.1, q.2.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hpair : ∀ (i j : Fin u) (hij : i < j),
      (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
        ∑ A ∈ subspacesOfDim (2 * d) d,
          twoCopyAcceptProb A
            (reassocPair hij.ne (equivUnitary eMulti
              (runValue phaseStep U (E (subspaceState A)) (acOracle A) T))) ≤
        ((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ d := by
    intro i j hij
    let W' := ({k : Fin u // k ≠ i ∧ k ≠ j} → Vec (2 * d)) × W₀
    let eW : ((Fin u → Vec (2 * d)) × W₀) ≃ (Vec (2 * d) × Vec (2 * d) × W') :=
      reassocPairEquiv hij.ne
    let eState : ((Bool × Vec (2 * d)) × Bool × (Fin u → Vec (2 * d)) × W₀) ≃
        ((Bool × Vec (2 * d)) × Bool × Vec (2 * d) × Vec (2 * d) × W') :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl Bool) eW)
    let ΦE : ValueState (Bool × Vec (2 * d)) Bool ((Fin u → Vec (2 * d)) × W₀) ≃ₗᵢ[ℂ]
        OrigClonerState d W' := equivUnitary eState
    let U' : ℕ → OrigClonerState d W' →ₗᵢ[ℂ] OrigClonerState d W' := fun t =>
      (ΦE.toLinearIsometry.comp (U t)).comp ΦE.symm.toLinearIsometry
    let E' : EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ] OrigClonerState d W' :=
      ΦE.toLinearIsometry.comp E
    have hrun : ∀ A k,
        runValue phaseStep U' (E' (subspaceState A)) (acOracle A) k =
          ΦE (runValue phaseStep U (E (subspaceState A)) (acOracle A) k) := by
      intro A k
      induction k with
      | zero =>
        simp [runValue, U', E']
      | succ k ih =>
        simp only [runValue, ih]
        change ΦE (U (k + 1) (ΦE.symm (valueOracle phaseStep (acOracle A)
          (ΦE (runValue phaseStep U (E (subspaceState A)) (acOracle A) k))))) =
          ΦE (U (k + 1) (valueOracle phaseStep (acOracle A)
            (runValue phaseStep U (E (subspaceState A)) (acOracle A) k)))
        apply congrArg ΦE
        apply congrArg (U (k + 1))
        ext ⟨q, v, f, w⟩
        dsimp only [ΦE]
        rw [equivUnitary_symm_apply, valueOracle_apply, valueOracle_apply]
        apply congrArg (fun φ => (phaseStep (acOracle A q) φ).ofLp v)
        ext v'
        rw [equivUnitary_apply]
        simp [eState, eW]
    have hprob_eq : ∀ A,
        twoCopyAcceptProb A (reassocPair hij.ne (equivUnitary eMulti
          (runValue phaseStep U (E (subspaceState A)) (acOracle A) T))) =
        twoCopyAcceptProb A
          (reassocClonerState (runValue phaseStep U' (E' (subspaceState A)) (acOracle A) T)) := by
      intro A
      rw [hrun A T, twoCopyAcceptProb_eq_sum_w, twoCopyAcceptProb_eq_sum_w]
      let eSwap : (({k : Fin u // k ≠ i ∧ k ≠ j} → Vec (2 * d)) ×
            (Bool × Vec (2 * d)) × Bool × W₀) ≃
          ((Bool × Vec (2 * d)) × Bool × W') :=
        { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
          invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      refine Fintype.sum_equiv eSwap _ _ fun ⟨frest, q, v, w⟩ => ?_
      congr 2
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      congr 1
      dsimp only [ΦE]
      rw [reassocPair, equivUnitary_apply, equivUnitary_apply, reassocClonerState_apply,
        equivUnitary_apply]
      rfl
    simp_rw [hprob_eq]
    exact ac12_theorem25_prob_bound hd U' E' T
  calc (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
        ∑ A ∈ subspacesOfDim (2 * d) d,
          fullMultiAcceptProb A
            (equivUnitary eMulti (runValue phaseStep U (E (subspaceState A)) (acOracle A) T))
      ≤ (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
        ∑ A ∈ subspacesOfDim (2 * d) d,
          ∑ i : Fin u, ∑ j : Fin u,
            if h : i < j then
              twoCopyAcceptProb A (reassocPair h.ne (equivUnitary eMulti
                (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)))
            else 0 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun A _ =>
          fullMultiAcceptProb_le_sum_pairs A _) (by positivity)
    _ = ∑ i : Fin u, ∑ j : Fin u,
          if h : i < j then
            (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
              ∑ A ∈ subspacesOfDim (2 * d) d,
                twoCopyAcceptProb A (reassocPair h.ne (equivUnitary eMulti
                  (runValue phaseStep U (E (subspaceState A)) (acOracle A) T)))
          else 0 := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : i < j
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, sum_const_zero, mul_zero]
    _ ≤ ∑ _i : Fin u, ∑ _j : Fin u,
          (((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ d) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        split_ifs with h
        · exact hpair i j h
        · positivity
    _ = (u : ℝ) ^ 2 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ d) := by
        simp [sq, mul_assoc]

/-! ### Part B1: Canonical subspace lifting & acceptance projection -/

/-- Canonical lifted subspace `liftSubspace hd A₀ ≤ ℤ₂^{2m}` (`d + m' = m`):
coordinates `0 .. d - 1` vanish, coordinates `d .. 2*d - 1` are free, and coordinates
`2*d .. 2*m - 1` lie in `A₀`. -/
def liftSubspace {d m' m : ℕ} (hd : d + m' = m) (A₀ : SubspaceZ2 (2 * m')) :
    SubspaceZ2 (2 * m) where
  carrier := {x : Vec (2 * m) |
    (∀ i : Fin d, x ⟨i.1, by omega⟩ = 0) ∧
    (fun k : Fin (2 * m') => x ⟨2 * d + k.1, by omega⟩) ∈ A₀}
  add_mem' := by
    intro x y hx hy
    refine ⟨fun i => by simp [hx.1 i, hy.1 i], ?_⟩
    exact A₀.add_mem hx.2 hy.2
  zero_mem' := ⟨fun _ => rfl, A₀.zero_mem⟩
  smul_mem' := by
    intro c x hx
    refine ⟨fun i => by simp [hx.1 i], ?_⟩
    exact A₀.smul_mem c hx.2

theorem mem_liftSubspace_iff {d m' m : ℕ} (hd : d + m' = m)
    (A₀ : SubspaceZ2 (2 * m')) (x : Vec (2 * m)) :
    x ∈ liftSubspace hd A₀ ↔
      (∀ i : Fin d, x ⟨i.1, by omega⟩ = 0) ∧
      (fun k : Fin (2 * m') => x ⟨2 * d + k.1, by omega⟩) ∈ A₀ := by rfl

/-- Linear equivalence splitting `ℤ₂^{2m}` into `ℤ₂^d × ℤ₂^d × ℤ₂^{2m'}` (`d + m' = m`). -/
def splitVecLinEquiv {d m' m : ℕ} (hd : d + m' = m) :
    Vec (2 * m) ≃ₗ[ZMod 2] (Vec d × Vec d × Vec (2 * m')) where
  toFun x := (fun i => x ⟨i.1, by omega⟩, fun i => x ⟨d + i.1, by omega⟩,
    fun k => x ⟨2 * d + k.1, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := fun r =>
    if h1 : r.1 < d then q.1 ⟨r.1, h1⟩
    else if h2 : r.1 < 2 * d then q.2.1 ⟨r.1 - d, by omega⟩
    else q.2.2 ⟨r.1 - 2 * d, by omega⟩
  left_inv x := by
    funext r
    by_cases h1 : r.1 < d
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : r.1 < 2 * d
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
  right_inv := fun ⟨a, b, z⟩ => by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun k => ?_))
    · simp [i.isLt]
    · have h1 : ¬ d + i.1 < d := by omega
      have h2 : d + i.1 < 2 * d := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · have h1 : ¬ 2 * d + k.1 < d := by omega
      have h2 : ¬ 2 * d + k.1 < 2 * d := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- Underlying bijection of `splitVecLinEquiv`. -/
def splitVecEquiv {d m' m : ℕ} (hd : d + m' = m) :
    Vec (2 * m) ≃ (Vec d × Vec d × Vec (2 * m')) :=
  (splitVecLinEquiv hd).toEquiv

theorem splitVecEquiv_apply {d m' m : ℕ} (hd : d + m' = m) (x : Vec (2 * m)) :
    splitVecEquiv hd x =
      (fun i => x ⟨i.1, by omega⟩, fun i => x ⟨d + i.1, by omega⟩,
        fun k => x ⟨2 * d + k.1, by omega⟩) := by rfl

private theorem splitVecEquiv_symm_add {d m' m : ℕ} (hd : d + m' = m)
    (p q : Vec d × Vec d × Vec (2 * m')) :
    (splitVecEquiv hd).symm (p + q) = (splitVecEquiv hd).symm p + (splitVecEquiv hd).symm q :=
  (splitVecLinEquiv hd).symm.map_add p q

private theorem splitVecEquiv_symm_zero {d m' m : ℕ} (hd : d + m' = m) :
    (splitVecEquiv hd).symm 0 = 0 :=
  (splitVecLinEquiv hd).symm.map_zero

private theorem splitVecEquiv_symm_smul {d m' m : ℕ} (hd : d + m' = m) (c : ZMod 2)
    (p : Vec d × Vec d × Vec (2 * m')) :
    (splitVecEquiv hd).symm (c • p) = c • (splitVecEquiv hd).symm p :=
  (splitVecLinEquiv hd).symm.map_smul c p

private theorem dotProduct_splitVec {d m' m : ℕ} (hd : d + m' = m) (x y : Vec (2 * m)) :
    dotProduct x y =
      dotProduct (splitVecEquiv hd x).1 (splitVecEquiv hd y).1 +
      dotProduct (splitVecEquiv hd x).2.1 (splitVecEquiv hd y).2.1 +
      dotProduct (splitVecEquiv hd x).2.2 (splitVecEquiv hd y).2.2 := by
  unfold dotProduct
  rw [← sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * m) => r.1 < d),
    ← sum_filter_add_sum_filter_not (Finset.univ.filter fun r : Fin (2 * m) => ¬ r.1 < d)
      (fun r : Fin (2 * m) => r.1 < 2 * d)]
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * m) => r.1 < d), x r * y r =
      ∑ i : Fin d, (splitVecEquiv hd x).1 i * (splitVecEquiv hd y).1 i := by
    refine Finset.sum_bij (fun r hr => (⟨r.1, (mem_filter.mp hr).2⟩ : Fin d)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro r₁ _ r₂ _ h
      have hv := congrArg (Fin.val : Fin d → ℕ) h
      exact Fin.ext hv
    · intro i _; exact ⟨⟨i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩
    · intro _ _; rfl
  have h2 : ∑ r ∈ (Finset.univ.filter fun r : Fin (2 * m) => ¬ r.1 < d).filter
        (fun r : Fin (2 * m) => r.1 < 2 * d), x r * y r =
      ∑ i : Fin d, (splitVecEquiv hd x).2.1 i * (splitVecEquiv hd y).2.1 i := by
    refine Finset.sum_bij (fun r hr => (⟨r.1 - d, by
        have h := mem_filter.mp hr; have h' := mem_filter.mp h.1; omega⟩ : Fin d)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      have h₁ := mem_filter.mp hr₁; have h₁' := mem_filter.mp h₁.1
      have h₂ := mem_filter.mp hr₂; have h₂' := mem_filter.mp h₂.1
      have hv := congrArg (Fin.val : Fin d → ℕ) h; dsimp at hv
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨d + i.1, by omega⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    · intro r hr
      have h := mem_filter.mp hr; have h' := mem_filter.mp h.1
      have hid : (⟨d + (r.1 - d), by omega⟩ : Fin (2 * m)) = r := Fin.ext (by dsimp; omega)
      simp only [splitVecEquiv_apply, hid]
  have h3 : ∑ r ∈ (Finset.univ.filter fun r : Fin (2 * m) => ¬ r.1 < d).filter
        (fun r : Fin (2 * m) => ¬ r.1 < 2 * d), x r * y r =
      ∑ k : Fin (2 * m'), (splitVecEquiv hd x).2.2 k * (splitVecEquiv hd y).2.2 k := by
    refine Finset.sum_bij (fun r hr => (⟨r.1 - 2 * d, by
        have h := mem_filter.mp hr; omega⟩ : Fin (2 * m'))) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      have h₁ := mem_filter.mp hr₁; have h₂ := mem_filter.mp hr₂
      have hv := congrArg (Fin.val : Fin (2 * m') → ℕ) h; dsimp at hv
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨2 * d + k.1, by omega⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    · intro r hr
      have h := mem_filter.mp hr
      have hid : (⟨2 * d + (r.1 - 2 * d), by omega⟩ : Fin (2 * m)) = r := Fin.ext (by dsimp; omega)
      simp only [splitVecEquiv_apply, hid]
  rw [h1, h2, h3, add_assoc]

theorem mem_orthComplement_liftSubspace_iff {d m' m : ℕ} (hd : d + m' = m)
    (A₀ : SubspaceZ2 (2 * m')) (y : Vec (2 * m)) :
    y ∈ orthComplement (liftSubspace hd A₀) ↔
      (∀ i : Fin d, y ⟨d + i.1, by omega⟩ = 0) ∧
      (fun k : Fin (2 * m') => y ⟨2 * d + k.1, by omega⟩) ∈ orthComplement A₀ := by
  rw [mem_orthComplement_iff]
  constructor
  · intro hy
    refine ⟨fun i => ?_, ?_⟩
    · let x := (splitVecEquiv hd).symm (0, Pi.single i (1 : ZMod 2), 0)
      have hx : x ∈ liftSubspace hd A₀ := by
        rw [mem_liftSubspace_iff]
        refine ⟨fun r => ?_, ?_⟩
        · exact congrArg (fun p => p.1 r) ((splitVecEquiv hd).apply_symm_apply
            (0, Pi.single i (1 : ZMod 2), 0))
        · change (splitVecEquiv hd x).2.2 ∈ A₀
          rw [(splitVecEquiv hd).apply_symm_apply]; exact A₀.zero_mem
      have h0 := hy x hx
      rw [dotProduct_splitVec hd y x, (splitVecEquiv hd).apply_symm_apply] at h0
      simpa [dotProduct_single, splitVecEquiv_apply] using h0
    · rw [mem_orthComplement_iff]
      intro z hz
      let x := (splitVecEquiv hd).symm (0, 0, z)
      have hx : x ∈ liftSubspace hd A₀ := by
        rw [mem_liftSubspace_iff]
        refine ⟨fun r => ?_, ?_⟩
        · exact congrArg (fun p => p.1 r) ((splitVecEquiv hd).apply_symm_apply (0, 0, z))
        · change (splitVecEquiv hd x).2.2 ∈ A₀
          rw [(splitVecEquiv hd).apply_symm_apply]; exact hz
      have h0 := hy x hx
      rw [dotProduct_splitVec hd y x, (splitVecEquiv hd).apply_symm_apply] at h0
      simpa [splitVecEquiv_apply] using h0
  · rintro ⟨hy1, hy2⟩ x hx
    rw [mem_liftSubspace_iff] at hx
    rw [dotProduct_splitVec hd y x]
    have h1 : (splitVecEquiv hd x).1 = 0 := funext hx.1
    have h2 : (splitVecEquiv hd y).2.1 = 0 := funext hy1
    have h3 : dotProduct (splitVecEquiv hd y).2.2 (splitVecEquiv hd x).2.2 = 0 :=
      mem_orthComplement_iff.mp hy2 _ hx.2
    simp [h1, h2, h3]

theorem finrank_liftSubspace {d m' m : ℕ} (hd : d + m' = m)
    (A₀ : SubspaceZ2 (2 * m')) :
    Module.finrank (ZMod 2) (liftSubspace hd A₀) = d + Module.finrank (ZMod 2) A₀ := by
  let e : liftSubspace hd A₀ ≃ₗ[ZMod 2] (Vec d × A₀) :=
    { toFun := fun x => ((splitVecEquiv hd x.1).2.1, ⟨(splitVecEquiv hd x.1).2.2, x.2.2⟩)
      invFun := fun p => ⟨(splitVecEquiv hd).symm (0, p.1, p.2.1), by
        rw [mem_liftSubspace_iff]
        refine ⟨fun r => ?_, ?_⟩
        · exact congrArg (fun q => q.1 r) ((splitVecEquiv hd).apply_symm_apply (0, p.1, p.2.1))
        · change (splitVecEquiv hd ((splitVecEquiv hd).symm (0, p.1, p.2.1))).2.2 ∈ A₀
          rw [(splitVecEquiv hd).apply_symm_apply]; exact p.2.2⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
        have h0 : (splitVecEquiv hd x).1 = 0 := funext hx.1
        calc (splitVecEquiv hd).symm (0, (splitVecEquiv hd x).2.1, (splitVecEquiv hd x).2.2)
            = (splitVecEquiv hd).symm (splitVecEquiv hd x) := by rw [← h0]
          _ = x := (splitVecEquiv hd).symm_apply_apply x)
      right_inv := fun ⟨b, z, hz⟩ => by
        simp [(splitVecEquiv hd).apply_symm_apply]
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => by ext <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_fin_fun]

/-- Reference `d`-dimensional subspace supported on coordinates `d .. 2*d - 1`. -/
def liftRefV {d m' m : ℕ} (hd : d + m' = m) : SubspaceZ2 (2 * m) :=
  liftSubspace hd ⊥

/-- Reference `d`-dimensional subspace supported on coordinates `0 .. d - 1` (orthogonal to
`liftRefV hd`). -/
def liftRefW {d m' m : ℕ} (hd : d + m' = m) : SubspaceZ2 (2 * m) where
  carrier := {y : Vec (2 * m) |
    (∀ i : Fin d, y ⟨d + i.1, by omega⟩ = 0) ∧
    (∀ k : Fin (2 * m'), y ⟨2 * d + k.1, by omega⟩ = 0)}
  add_mem' := fun hx hy => ⟨fun i => by simp [hx.1 i, hy.1 i], fun k => by simp [hx.2 k, hy.2 k]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c _ hx => ⟨fun i => by simp [hx.1 i], fun k => by simp [hx.2 k]⟩

theorem mem_liftRefV_iff {d m' m : ℕ} (hd : d + m' = m) (x : Vec (2 * m)) :
    x ∈ liftRefV hd ↔
      (∀ i : Fin d, x ⟨i.1, by omega⟩ = 0) ∧
      (fun k : Fin (2 * m') => x ⟨2 * d + k.1, by omega⟩) = 0 := by
  rw [liftRefV, mem_liftSubspace_iff, Submodule.mem_bot]

theorem finrank_liftRefV {d m' m : ℕ} (hd : d + m' = m) :
    Module.finrank (ZMod 2) (liftRefV hd) = d := by
  rw [liftRefV, finrank_liftSubspace, finrank_bot, add_zero]

theorem orthComplement_liftRefW {d m' m : ℕ} (hd : d + m' = m) :
    orthComplement (liftRefW hd) = liftSubspace hd ⊤ := by
  ext x
  rw [mem_orthComplement_iff, mem_liftSubspace_iff]
  simp only [Submodule.mem_top, and_true]
  constructor
  · intro hx i
    let y := (splitVecEquiv hd).symm (Pi.single i (1 : ZMod 2), 0, 0)
    have hy : y ∈ liftRefW hd := by
      refine ⟨fun r => ?_, fun k => ?_⟩
      · exact congrArg (fun p => p.2.1 r) ((splitVecEquiv hd).apply_symm_apply _)
      · exact congrArg (fun p => p.2.2 k) ((splitVecEquiv hd).apply_symm_apply _)
    have h0 := hx y hy
    rw [dotProduct_splitVec hd x y, (splitVecEquiv hd).apply_symm_apply] at h0
    simpa [dotProduct_single, splitVecEquiv_apply] using h0
  · intro hx y hy
    rw [dotProduct_splitVec hd x y]
    have h1 : (splitVecEquiv hd x).1 = 0 := funext hx
    have h2 : (splitVecEquiv hd y).2.1 = 0 := funext hy.1
    have h3 : (splitVecEquiv hd y).2.2 = 0 := funext hy.2
    simp [h1, h2, h3]

theorem finrank_liftRefW {d m' m : ℕ} (hd : d + m' = m) :
    Module.finrank (ZMod 2) (liftRefW hd) = d := by
  have h1 := finrank_orthComplement (liftRefW hd)
  have hle : Module.finrank (ZMod 2) (liftRefW hd) ≤ 2 * m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (liftRefW hd)
  have htop : Module.finrank (ZMod 2) (⊤ : SubspaceZ2 (2 * m')) = 2 * m' := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [orthComplement_liftRefW, finrank_liftSubspace, htop] at h1
  omega

theorem liftSubspace_inj {d m' m : ℕ} (hd : d + m' = m) :
    Function.Injective (liftSubspace hd) := by
  intro A₁ A₂ h
  ext z
  have hz := congrArg (fun S : SubspaceZ2 (2 * m) => (splitVecEquiv hd).symm (0, 0, z) ∈ S) h
  simp only [mem_liftSubspace_iff] at hz
  have h0 : ∀ i : Fin d, ((splitVecEquiv hd).symm (0, 0, z)) ⟨i.1, by omega⟩ = 0 := fun i =>
    congrArg (fun p => p.1 i) ((splitVecEquiv hd).apply_symm_apply (0, 0, z))
  have ht : (fun k : Fin (2 * m') => ((splitVecEquiv hd).symm (0, 0, z)) ⟨2 * d + k.1, by omega⟩) =
      z := congrArg (fun p => p.2.2) ((splitVecEquiv hd).apply_symm_apply (0, 0, z))
  simpa [h0, ht] using hz

/-- Any `A ∈ subspacesOfDim (2 * m) m` sandwiched between `liftRefV hd` and `(liftRefW hd)⊥` is
uniquely of the form `liftSubspace hd A₀` with `A₀ ∈ subspacesOfDim (2 * m') m'`. -/
theorem exists_liftSubspace_of_between {d m' m : ℕ} (hd : d + m' = m)
    {A : SubspaceZ2 (2 * m)} (hA : A ∈ subspacesOfDim (2 * m) m)
    (hV : liftRefV hd ≤ A) (hW : A ≤ orthComplement (liftRefW hd)) :
    ∃ A₀ ∈ subspacesOfDim (2 * m') m', liftSubspace hd A₀ = A := by
  let A₀ : SubspaceZ2 (2 * m') :=
    { carrier := {z : Vec (2 * m') | (splitVecEquiv hd).symm (0, 0, z) ∈ A}
      add_mem' := fun {z₁ z₂} h₁ h₂ => by
        have hadd : (splitVecEquiv hd).symm (0, 0, z₁ + z₂) =
            (splitVecEquiv hd).symm (0, 0, z₁) + (splitVecEquiv hd).symm (0, 0, z₂) := by
          have hp : ((0 : Vec d), (0 : Vec d), z₁ + z₂) = (0, 0, z₁) + (0, 0, z₂) := by
            ext <;> simp
          rw [hp, splitVecEquiv_symm_add]
        rw [Set.mem_ofPred_eq, hadd]; exact A.add_mem h₁ h₂
      zero_mem' := by
        rw [Set.mem_ofPred_eq]
        change (splitVecEquiv hd).symm 0 ∈ A
        rw [splitVecEquiv_symm_zero]; exact A.zero_mem
      smul_mem' := fun c z hz => by
        have hsmul : (splitVecEquiv hd).symm (0, 0, c • z) =
            c • (splitVecEquiv hd).symm (0, 0, z) := by
          have hp : ((0 : Vec d), (0 : Vec d), c • z) = c • ((0 : Vec d), (0 : Vec d), z) := by
            ext <;> simp
          rw [hp, splitVecEquiv_symm_smul]
        rw [Set.mem_ofPred_eq, hsmul]; exact A.smul_mem c hz }
  have heq : liftSubspace hd A₀ = A := by
    ext x
    constructor
    · intro hx
      rw [mem_liftSubspace_iff] at hx
      have h1 : (splitVecEquiv hd x).1 = 0 := funext hx.1
      have hdecomp : x = (splitVecEquiv hd).symm (0, (splitVecEquiv hd x).2.1, 0) +
          (splitVecEquiv hd).symm (0, 0, (splitVecEquiv hd x).2.2) := by
        rw [← splitVecEquiv_symm_add]
        have hp : ((0 : Vec d), (splitVecEquiv hd x).2.1, (0 : Vec (2 * m'))) +
            (0, 0, (splitVecEquiv hd x).2.2) = splitVecEquiv hd x := by
          refine Prod.ext (by simp [h1]) (Prod.ext (by simp) (by simp))
        rw [hp, (splitVecEquiv hd).symm_apply_apply]
      rw [hdecomp]
      refine A.add_mem (hV ?_) hx.2
      rw [mem_liftRefV_iff]
      refine ⟨fun i => congrArg (fun p => p.1 i) ((splitVecEquiv hd).apply_symm_apply _), ?_⟩
      exact congrArg (fun p => p.2.2) ((splitVecEquiv hd).apply_symm_apply _)
    · intro hx
      have h1 : ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 := by
        have hmem := hW hx
        rw [orthComplement_liftRefW, mem_liftSubspace_iff] at hmem
        exact hmem.1
      refine ⟨h1, ?_⟩
      have hmid : (splitVecEquiv hd).symm (0, (splitVecEquiv hd x).2.1, 0) ∈ A := by
        apply hV
        rw [mem_liftRefV_iff]
        refine ⟨fun i => congrArg (fun p => p.1 i) ((splitVecEquiv hd).apply_symm_apply _), ?_⟩
        exact congrArg (fun p => p.2.2) ((splitVecEquiv hd).apply_symm_apply _)
      have hx1 : (splitVecEquiv hd x).1 = 0 := funext h1
      have hsub : (splitVecEquiv hd).symm (0, 0, (splitVecEquiv hd x).2.2) =
          x + (splitVecEquiv hd).symm (0, (splitVecEquiv hd x).2.1, 0) := by
        calc (splitVecEquiv hd).symm (0, 0, (splitVecEquiv hd x).2.2)
            = (splitVecEquiv hd).symm (splitVecEquiv hd x +
                (0, (splitVecEquiv hd x).2.1, 0)) := by
              congr 1
              refine Prod.ext (by simp [hx1]) (Prod.ext (funext fun i => ?_) (by simp))
              change 0 = (splitVecEquiv hd x).2.1 i + (splitVecEquiv hd x).2.1 i
              exact (CharTwo.add_self_eq_zero _).symm
          _ = x + (splitVecEquiv hd).symm (0, (splitVecEquiv hd x).2.1, 0) := by
              rw [splitVecEquiv_symm_add, (splitVecEquiv hd).symm_apply_apply]
      change (splitVecEquiv hd).symm (0, 0, (splitVecEquiv hd x).2.2) ∈ A
      rw [hsub]
      exact A.add_mem hx hmid
  refine ⟨A₀, ?_, heq⟩
  rw [mem_subspacesOfDim] at hA ⊢
  have hf := finrank_liftSubspace hd A₀
  rw [heq, hA] at hf
  omega

/-- Linear isometry embedding `|A₀⟩ ↦ |liftSubspace hd A₀⟩` (appending `|0⟩^{⊗ d} ⊗ |+⟩^{⊗ d}`). -/
noncomputable def embedLiftState {d m' m : ℕ} (hd : d + m' = m) :
    EuclideanSpace ℂ (Vec (2 * m')) →ₗᵢ[ℂ] EuclideanSpace ℂ (Vec (2 * m)) where
  toFun ψ := WithLp.toLp 2 fun x =>
    if ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 then
      ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * ψ.ofLp (splitVecEquiv hd x).2.2
    else 0
  map_add' ψ₁ ψ₂ := by
    ext x
    change (if ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 then
        ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * (ψ₁.ofLp _ + ψ₂.ofLp _) else 0) =
      (if ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 then
        ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * ψ₁.ofLp _ else 0) +
      (if ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 then
        ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * ψ₂.ofLp _ else 0)
    split_ifs <;> simp [mul_add]
  map_smul' c ψ := by
    ext x
    change (if ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 then
        ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * (c * ψ.ofLp _) else 0) =
      c * (if ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 then
        ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * ψ.ofLp _ else 0)
    split_ifs <;> ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Fintype.sum_equiv (splitVecEquiv hd).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hfirst : ∀ a : Vec d,
        (∑ p : Vec d × Vec (2 * m'),
          ‖(if ∀ i : Fin d, ((splitVecEquiv hd).symm (a, p)) ⟨i.1, by omega⟩ = 0 then
              ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) *
                ψ.ofLp (splitVecEquiv hd ((splitVecEquiv hd).symm (a, p))).2.2
            else 0)‖ ^ 2) =
        if a = 0 then ∑ z : Vec (2 * m'), ‖ψ.ofLp z‖ ^ 2 else 0 := by
      intro a
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte, (splitVecEquiv hd).apply_symm_apply]
        have h0 : ∀ p : Vec d × Vec (2 * m'),
            (∀ i : Fin d, ((splitVecEquiv hd).symm (0, p)) ⟨i.1, by omega⟩ = 0) := fun p i =>
          congrArg (fun q => q.1 i) ((splitVecEquiv hd).apply_symm_apply (0, p))
        have hstep : ∀ p : Vec d × Vec (2 * m'),
            ‖(if ∀ i : Fin d, ((splitVecEquiv hd).symm (0, p)) ⟨i.1, by omega⟩ = 0 then
                ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * ψ.ofLp p.2 else 0)‖ ^ 2 =
              ((2 : ℝ) ^ d)⁻¹ * ‖ψ.ofLp p.2‖ ^ 2 := fun p => by
          split_ifs with h
          · rw [norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)]
          · exact absurd (h0 p) h
        simp_rw [hstep]
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← mul_sum]
        rw [sum_const, card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card (Vec d) : ℝ) = (2 : ℝ) ^ d := by
          rw [card_vec]; push_cast; rfl
        rw [hcard, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      · simp only [ha, ↓reduceIte]
        refine sum_eq_zero fun p _ => ?_
        have hnot : ¬ ∀ i : Fin d, ((splitVecEquiv hd).symm (a, p)) ⟨i.1, by omega⟩ = 0 := by
          intro h
          apply ha; funext i
          have hi := congrArg (fun q => q.1 i) ((splitVecEquiv hd).apply_symm_apply (a, p))
          exact hi.symm.trans (h i)
        simp [hnot]
    rw [sum_eq_single (0 : Vec d) (fun a _ ha => by
      have h := hfirst a; simpa [ha] using h) (fun h => absurd (mem_univ _) h)]
    have h := hfirst 0
    simpa using h

theorem embedLiftState_subspaceState {d m' m : ℕ} (hd : d + m' = m)
    (A₀ : SubspaceZ2 (2 * m')) :
    embedLiftState hd (subspaceState A₀) = subspaceState (liftSubspace hd A₀) := by
  classical
  ext x
  change (if ∀ i : Fin d, x ⟨i.1, by omega⟩ = 0 then
      ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) * (subspaceState A₀).ofLp (splitVecEquiv hd x).2.2
    else 0) = _
  rw [subspaceState_apply, subspaceState_apply, mem_liftSubspace_iff, finrank_liftSubspace]
  split_ifs with h1 h2 h3 h4 h5
  · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      ← Real.sqrt_mul (by positivity), ← pow_add]
  · exact absurd ⟨h1, h2⟩ h3
  · exact absurd h4.2 h2
  · simp
  · exact absurd h5.1 h1
  · rfl

/-- Cauchy–Schwarz bound: applying `matrixUnitary M⁻¹` to slots `1, 2` and tracing out the
first `2 * d` bits of each slot can only increase `twoCopyAcceptProb` from
`mapSubspace M (liftSubspace hd A₀)` to `A₀`. -/
theorem twoCopyAcceptProb_map_liftSubspace_le {d m' m : ℕ} (hd : d + m' = m)
    {W : Type*} [Fintype W] (M : GL (Fin (2 * m)) (ZMod 2)) (A₀ : SubspaceZ2 (2 * m'))
    (Φ : EuclideanSpace ℂ (Vec (2 * m) × Vec (2 * m) × W)) :
    let eOut : (Vec (2 * m) × Vec (2 * m) × W) ≃
        (Vec (2 * m') × Vec (2 * m') × (Vec d × Vec d) × (Vec d × Vec d) × W) :=
      { toFun := fun p =>
          ((splitVecEquiv hd ((M⁻¹).val *ᵥ p.1)).2.2,
           (splitVecEquiv hd ((M⁻¹).val *ᵥ p.2.1)).2.2,
           ((splitVecEquiv hd ((M⁻¹).val *ᵥ p.1)).1,
            (splitVecEquiv hd ((M⁻¹).val *ᵥ p.1)).2.1),
           ((splitVecEquiv hd ((M⁻¹).val *ᵥ p.2.1)).1,
            (splitVecEquiv hd ((M⁻¹).val *ᵥ p.2.1)).2.1),
           p.2.2)
        invFun := fun q =>
          (M.val *ᵥ (splitVecEquiv hd).symm (q.2.2.1.1, q.2.2.1.2, q.1),
           M.val *ᵥ (splitVecEquiv hd).symm (q.2.2.2.1.1, q.2.2.2.1.2, q.2.1),
           q.2.2.2.2)
        left_inv := fun ⟨x, y, w⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · simp [mulVec_mulVec]
          · simp [mulVec_mulVec]
        right_inv := fun ⟨z₁, z₂, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, w⟩ => by
          simp [mulVec_mulVec] }
    twoCopyAcceptProb (mapSubspace M (liftSubspace hd A₀)) Φ ≤
      twoCopyAcceptProb A₀ (equivUnitary eOut Φ) := by
  intro eOut
  rw [twoCopyAcceptProb_eq_sum_w, twoCopyAcceptProb_eq_sum_w]
  let eW : ((Vec d × Vec d) × (Vec d × Vec d) × W) ≃ (W × ((Vec d × Vec d) × (Vec d × Vec d))) :=
    { toFun := fun p => (p.2.2, (p.1, p.2.1))
      invFun := fun q => (q.2.1, q.2.2, q.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Fintype.sum_equiv eW.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine sum_le_sum fun w _ => ?_
  let eV : Vec (2 * m) ≃ ((Vec d × Vec d) × Vec (2 * m')) :=
    { toFun := fun x => (((splitVecEquiv hd ((M⁻¹).val *ᵥ x)).1,
        (splitVecEquiv hd ((M⁻¹).val *ᵥ x)).2.1), (splitVecEquiv hd ((M⁻¹).val *ᵥ x)).2.2)
      invFun := fun q => M.val *ᵥ (splitVecEquiv hd).symm (q.1.1, q.1.2, q.2)
      left_inv := fun x => by simp [mulVec_mulVec]
      right_inv := fun ⟨⟨a, b⟩, z⟩ => by simp [mulVec_mulVec] }
  let u₁ : EuclideanSpace ℂ (Vec d × Vec d) :=
    WithLp.toLp 2 fun ab => if ab.1 = 0 then ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) else 0
  let u : EuclideanSpace ℂ ((Vec d × Vec d) × (Vec d × Vec d)) :=
    WithLp.toLp 2 fun h => u₁.ofLp h.1 * u₁.ofLp h.2
  have hu₁ : ‖u₁‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [sum_eq_single (0 : Vec d) (fun a _ ha => by simp [u₁, ha]) (fun h => absurd (mem_univ _) h)]
    simp only [u₁, ↓reduceIte, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d), sum_const, card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Vec d) : ℝ) = (2 : ℝ) ^ d := by
      rw [card_vec]; push_cast; rfl
    rw [hcard, mul_inv_cancel₀ (by positivity)]
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hn : ∑ ab : Vec d × Vec d, ‖u₁.ofLp ab‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu₁, one_pow]
    simp_rw [u, norm_mul, mul_pow, ← mul_sum, hn, mul_one, hn]
  let v : EuclideanSpace ℂ ((Vec d × Vec d) × (Vec d × Vec d)) :=
    WithLp.toLp 2 fun h =>
      ∑ z₁ : Vec (2 * m'), ∑ z₂ : Vec (2 * m'),
        star ((subspaceState A₀).ofLp z₁ * (subspaceState A₀).ofLp z₂) *
          (equivUnitary eOut Φ).ofLp (z₁, z₂, h.1, h.2, w)
  have hstate : ∀ ab z,
      (subspaceState (mapSubspace M (liftSubspace hd A₀))).ofLp (eV.symm (ab, z)) =
        u₁.ofLp ab * (subspaceState A₀).ofLp z := by
    intro ⟨a, b⟩ z
    rw [← matrixUnitary_subspaceState, ← embedLiftState_subspaceState hd, matrixUnitary_apply]
    have hinv : (M⁻¹).val *ᵥ eV.symm ((a, b), z) = (splitVecEquiv hd).symm (a, b, z) := by
      simp [eV, mulVec_mulVec]
    rw [hinv]
    change (if ∀ i : Fin d, ((splitVecEquiv hd).symm (a, b, z)) ⟨i.1, by omega⟩ = 0 then
      ((Real.sqrt ((2 : ℝ) ^ d) : ℂ)⁻¹) *
        (subspaceState A₀).ofLp (splitVecEquiv hd ((splitVecEquiv hd).symm (a, b, z))).2.2
      else 0) = _
    rw [(splitVecEquiv hd).apply_symm_apply]
    have hiff : (∀ i : Fin d, ((splitVecEquiv hd).symm (a, b, z)) ⟨i.1, by omega⟩ = 0) ↔
        a = 0 := by
      constructor
      · intro h; funext i
        have hi := congrArg (fun q => q.1 i) ((splitVecEquiv hd).apply_symm_apply (a, b, z))
        exact hi.symm.trans (h i)
      · rintro rfl i
        exact congrArg (fun q => q.1 i) ((splitVecEquiv hd).apply_symm_apply (0, b, z))
    simp only [hiff, u₁]
    split_ifs <;> simp
  have hinner_eq :
      (∑ x : Vec (2 * m), ∑ y : Vec (2 * m),
        star ((subspaceState (mapSubspace M (liftSubspace hd A₀))).ofLp x *
          (subspaceState (mapSubspace M (liftSubspace hd A₀))).ofLp y) * Φ.ofLp (x, y, w)) =
      inner ℂ u v := by
    rw [← Fintype.sum_equiv eV.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinnerY : ∀ ab₁ : Vec d × Vec d, ∀ z₁ : Vec (2 * m'),
        ∑ y : Vec (2 * m),
          star ((subspaceState (mapSubspace M (liftSubspace hd A₀))).ofLp (eV.symm (ab₁, z₁)) *
            (subspaceState (mapSubspace M (liftSubspace hd A₀))).ofLp y) *
            Φ.ofLp (eV.symm (ab₁, z₁), y, w) =
        ∑ ab₂ : Vec d × Vec d, ∑ z₂ : Vec (2 * m'),
          star (u₁.ofLp ab₁ * u₁.ofLp ab₂) *
            (star ((subspaceState A₀).ofLp z₁ * (subspaceState A₀).ofLp z₂) *
              (equivUnitary eOut Φ).ofLp (z₁, z₂, ab₁, ab₂, w)) := by
      intro ab₁ z₁
      rw [← Fintype.sum_equiv eV.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine sum_congr rfl fun ab₂ _ => sum_congr rfl fun z₂ _ => ?_
      rw [hstate ab₁ z₁, hstate ab₂ z₂]
      have hΦ : (equivUnitary eOut Φ).ofLp (z₁, z₂, ab₁, ab₂, w) =
          Φ.ofLp (eV.symm (ab₁, z₁), eV.symm (ab₂, z₂), w) := by
        rw [equivUnitary_apply]; rfl
      rw [hΦ]
      simp only [star_mul]
      ring
    simp_rw [hinnerY]
    conv_rhs => rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun ab₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun ab₂ _ => ?_
    simp only [u, v, RCLike.inner_apply', ← Complex.star_def, mul_sum]
  rw [hinner_eq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [hu, one_mul] at hcs
  have hv_sq : ‖v‖ ^ 2 = ∑ h : (Vec d × Vec d) × (Vec d × Vec d),
      ‖∑ z₁ : Vec (2 * m'), ∑ z₂ : Vec (2 * m'),
        star ((subspaceState A₀).ofLp z₁ * (subspaceState A₀).ofLp z₂) *
          (equivUnitary eOut Φ).ofLp (z₁, z₂, h.1, h.2, w)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hrhs_eq : (∑ y : (Vec d × Vec d) × (Vec d × Vec d),
      ‖∑ x : Vec (2 * m'), ∑ y₁ : Vec (2 * m'),
        star ((subspaceState A₀).ofLp x * (subspaceState A₀).ofLp y₁) *
          (equivUnitary eOut Φ).ofLp (x, y₁, eW.symm (w, y))‖ ^ 2) = ‖v‖ ^ 2 := hv_sq.symm
  rw [hrhs_eq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hcs

end Papers.arxiv_2110_09733
