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

public import Papers.arxiv_2110_09733.FullFQMDistBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair Acceptance Probability, Pigeonhole Bound, and Reduction Gadgets (`thm:h3_h4`)

Supporting infrastructure for Lemma `thm:h3_h4` (`main.tex:658-666`):

* `pairAcceptProb` and the deterministic Pigeonhole + pair union bound
  `genFullCounterfeitProb_h3_le_sum_pairs`.
* Keys-only reconstruction helpers (`isAdvEncIdxOfKeys`, `keysVecAt`, `corSVKsFromKeys`)
  showing that the `h3_full` view and ciphertext distribution depend on `msk` solely via `advKeys`.
* Linear isometries (`embedNoteIso`, `embedFullInitIso`, `dummySimpleEmbedIso`) and the `u = 2`
  acceptance identity `fullMultiAcceptProb_two`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Pair acceptance probability and Pigeonhole union bound -/

/-- Probability that slots `i` and `j` of a `u`-banknote Full FQM state both pass full subspace
verification `(Asub, Asub⊥)` (ignoring classical validity guards and all other slots). -/
noncomputable def pairAcceptProb {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*} [Fintype W]
    (Asub : SubspaceZ2 (2 * P.m lam)) (i j : Fin u)
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) : ℝ :=
  ∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
    ∑ w : W,
      ‖liftSlotVecLin j (verAcceptOp Asub (orthComplement Asub))
        (liftSlotVecLin i (verAcceptOp Asub (orthComplement Asub))
          (fullNoteSlice Φ cs w))‖ ^ 2

theorem pairAcceptProb_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*} [Fintype W]
    (Asub : SubspaceZ2 (2 * P.m lam)) (i j : Fin u)
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    pairAcceptProb Asub i j Φ =
      ∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ∑ w : W,
          ‖liftSlotVecLin j (verAcceptOp Asub (orthComplement Asub))
            (liftSlotVecLin i (verAcceptOp Asub (orthComplement Asub))
              (fullNoteSlice Φ cs w))‖ ^ 2 := by rfl

theorem pairAcceptProb_nonneg {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*} [Fintype W]
    (Asub : SubspaceZ2 (2 * P.m lam)) (i j : Fin u)
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    0 ≤ pairAcceptProb Asub i j Φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem euclideanSpace_sum_ofLp {α : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ α) (y : α) :
    (∑ a ∈ s, f a).ofLp y = ∑ a ∈ s, (f a).ofLp y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).ofLp y + (∑ b ∈ s, f b).ofLp y = _
    rw [ih]

private theorem linearMap_euclideanSpace_apply {α : Type*} [Fintype α] [DecidableEq α]
    (L : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) (x : α) :
    (L ψ).ofLp x =
      ∑ x' : α, ψ.ofLp x' *
        (L (WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) x' (1 : ℂ)))).ofLp x := by
  let e : α → EuclideanSpace ℂ α := fun x' =>
    WithLp.toLp 2 (Pi.single (M := fun _ => ℂ) x' (1 : ℂ))
  have hdec : ψ = ∑ x' : α, ψ.ofLp x' • e x' := by
    ext y
    rw [euclideanSpace_sum_ofLp]
    rw [Finset.sum_eq_single y
      (fun z _ hz => by
        change ψ.ofLp z * (Pi.single (M := fun _ => ℂ) z (1 : ℂ) y) = 0
        rw [Pi.single_eq_of_ne (Ne.symm hz), mul_zero])
      (fun h => absurd (mem_univ _) h)]
    change ψ.ofLp y = ψ.ofLp y * (Pi.single (M := fun _ => ℂ) y (1 : ℂ) y)
    simp
  conv_lhs => rw [hdec]
  rw [map_sum, euclideanSpace_sum_ofLp]
  refine sum_congr rfl fun x' _ => ?_
  rw [map_smul]
  rfl

private theorem liftSlotVecLin_zero {n u : ℕ} (k : Fin u) :
    liftSlotVecLin (n := n) (u := u) k 0 = 0 := by
  ext φ xs
  simp [liftSlotVecLin_apply]

private theorem liftSlotVecLin_comm {n u : ℕ} {i j : Fin u} (hij : i ≠ j)
    (L₁ L₂ : EuclideanSpace ℂ (Vec n) →ₗ[ℂ] EuclideanSpace ℂ (Vec n))
    (φ : EuclideanSpace ℂ (Fin u → Vec n)) :
    liftSlotVecLin i L₁ (liftSlotVecLin j L₂ φ) =
      liftSlotVecLin j L₂ (liftSlotVecLin i L₁ φ) := by
  ext xs
  rw [liftSlotVecLin_apply, liftSlotVecLin_apply,
    linearMap_euclideanSpace_apply L₁, linearMap_euclideanSpace_apply L₂]
  have hL : ∀ x₁ : Vec n,
      (WithLp.toLp 2 fun x => (liftSlotVecLin j L₂ φ).ofLp (Function.update xs i x)).ofLp x₁ *
        (L₁ (WithLp.toLp 2 (Pi.single x₁ (1 : ℂ)))).ofLp (xs i) =
      ∑ x₂ : Vec n, φ.ofLp (Function.update (Function.update xs i x₁) j x₂) *
        (L₂ (WithLp.toLp 2 (Pi.single x₂ (1 : ℂ)))).ofLp (xs j) *
        (L₁ (WithLp.toLp 2 (Pi.single x₁ (1 : ℂ)))).ofLp (xs i) := by
    intro x₁
    change (liftSlotVecLin j L₂ φ).ofLp (Function.update xs i x₁) * _ = _
    rw [liftSlotVecLin_apply, linearMap_euclideanSpace_apply L₂, Finset.sum_mul]
    refine sum_congr rfl fun x₂ _ => ?_
    have hj : Function.update xs i x₁ j = xs j := Function.update_of_ne hij.symm x₁ xs
    rw [hj]
  have hR : ∀ x₂ : Vec n,
      (WithLp.toLp 2 fun x => (liftSlotVecLin i L₁ φ).ofLp (Function.update xs j x)).ofLp x₂ *
        (L₂ (WithLp.toLp 2 (Pi.single x₂ (1 : ℂ)))).ofLp (xs j) =
      ∑ x₁ : Vec n, φ.ofLp (Function.update (Function.update xs j x₂) i x₁) *
        (L₁ (WithLp.toLp 2 (Pi.single x₁ (1 : ℂ)))).ofLp (xs i) *
        (L₂ (WithLp.toLp 2 (Pi.single x₂ (1 : ℂ)))).ofLp (xs j) := by
    intro x₂
    change (liftSlotVecLin i L₁ φ).ofLp (Function.update xs j x₂) * _ = _
    rw [liftSlotVecLin_apply, linearMap_euclideanSpace_apply L₁, Finset.sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    have hi : Function.update xs j x₂ i = xs i := Function.update_of_ne hij x₂ xs
    rw [hi]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x₂ _ => sum_congr rfl fun x₁ _ => ?_
  rw [Function.update_comm hij]
  ring

private theorem liftSlotVecLin_comp_blockMultiOpAux {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (ω : Fin u → Bool × Bool × Bool)
    (l : Fin u)
    (L : EuclideanSpace ℂ (Vec (2 * P.m lam)) →ₗ[ℂ] EuclideanSpace ℂ (Vec (2 * P.m lam)))
    (φ : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam))) :
    ∀ (k : ℕ) (hk : k ≤ u), k ≤ l.1 →
      liftSlotVecLin l L (blockMultiOpAux validPred Vfn Wfn cs ω k hk φ) =
        blockMultiOpAux validPred Vfn Wfn cs ω k hk (liftSlotVecLin l L φ) := by
  intro k hk hkl
  induction k with
  | zero => rw [blockMultiOpAux_zero]; rfl
  | succ k ih =>
    rw [blockMultiOpAux_succ, LinearMap.comp_apply, LinearMap.comp_apply]
    have hne : l ≠ ⟨k, hk⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [liftSlotVecLin_comm hne, ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkl)]

private theorem blockMultiOp_eq_zero_of_slot_zero {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (ω : Fin u → Bool × Bool × Bool) (l : Fin u)
    (hz : blockVerOp (validPred l) (Vfn l) (Wfn l) (cs l).1 (cs l).2 (ω l) = 0)
    (φ : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam))) :
    blockMultiOp validPred Vfn Wfn cs ω φ = 0 := by
  rw [blockMultiOp_eq]
  have haux : ∀ (k : ℕ) (hk : k ≤ u), l.1 < k →
      blockMultiOpAux validPred Vfn Wfn cs ω k hk φ = 0 := by
    intro k hk hlk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [blockMultiOpAux_succ, LinearMap.comp_apply]
      by_cases heq : l.1 = k
      · have hl : (⟨k, hk⟩ : Fin u) = l := Fin.ext heq.symm
        rw [hl, hz, liftSlotVecLin_zero]; rfl
      · rw [ih (Nat.le_of_succ_le hk) (by omega), map_zero]
  exact haux u le_rfl l.isLt

private theorem liftSlotVecLin_blockVerOp_complete {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) (j : Fin u)
    (ψ : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam))) :
    ∑ b : Bool × Bool × Bool,
      ‖liftSlotVecLin j (blockVerOp validPred Vfn Wfn c σ b) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  let eSplit : (Fin u → Vec (2 * P.m lam)) ≃
      (Vec (2 * P.m lam) × ({i : Fin u // i ≠ j} → Vec (2 * P.m lam))) :=
    { toFun := fun xs => (xs j, fun i => xs i.1)
      invFun := fun p i => if hi : i = j then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun xs => funext fun i => by by_cases hi : i = j <;> simp [hi]
      right_inv := fun ⟨x, rest⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
  have hstep : ∀ b : Bool × Bool × Bool,
      ‖liftSlotVecLin j (blockVerOp validPred Vfn Wfn c σ b) ψ‖ ^ 2 =
        ∑ rest : {i : Fin u // i ≠ j} → Vec (2 * P.m lam),
          ‖blockVerOp validPred Vfn Wfn c σ b
            (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
              ψ.ofLp (eSplit.symm (x, rest)))‖ ^ 2 := by
    intro b
    rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl),
      Fintype.sum_prod_type_right]
    refine sum_congr rfl fun rest _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun x _ => ?_
    rw [liftSlotVecLin_apply]
    have hj_at : eSplit.symm (x, rest) j = x := by simp [eSplit]
    have hvec : (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) =>
        ψ.ofLp (Function.update (eSplit.symm (x, rest)) j x')) =
        (WithLp.toLp 2 fun x' : Vec (2 * P.m lam) => ψ.ofLp (eSplit.symm (x', rest))) := by
      ext x'
      exact congrArg ψ.ofLp (funext fun i => by by_cases hi : i = j <;> simp [eSplit, hi])
    rw [hj_at, hvec]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hcoll : ∀ rest : {i : Fin u // i ≠ j} → Vec (2 * P.m lam),
      ∑ b : Bool × Bool × Bool,
        ‖blockVerOp validPred Vfn Wfn c σ b
          (WithLp.toLp 2 fun x : Vec (2 * P.m lam) => ψ.ofLp (eSplit.symm (x, rest)))‖ ^ 2 =
      ‖WithLp.toLp 2 fun x : Vec (2 * P.m lam) => ψ.ofLp (eSplit.symm (x, rest))‖ ^ 2 :=
    fun rest => blockVerOp_complete validPred Vfn Wfn c σ _
  simp_rw [hcoll]
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type_right]
  refine sum_congr rfl fun rest _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

private theorem blockMultiOpAux_sum_fix_two {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ}
    (validPred : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam)
    (i j : Fin u) (hij : i ≠ j) :
    ∀ (k : ℕ) (hk : k ≤ u) (φ : EuclideanSpace ℂ (Fin u → Vec (2 * P.m lam))),
      ∑ ω : Fin k → Bool × Bool × Bool with
          (∀ hi : i.1 < k, ω ⟨i.1, hi⟩ = (true, true, true)) ∧
          (∀ hj : j.1 < k, ω ⟨j.1, hj⟩ = (true, true, true)),
        ‖blockMultiOpAux validPred Vfn Wfn cs
          (fun l : Fin u => if h : l.1 < k then ω ⟨l.1, h⟩ else (false, false, false)) k hk φ‖ ^ 2 =
      ‖(if j.1 < k then
          liftSlotVecLin j (blockVerOp (validPred j) (Vfn j) (Wfn j)
            (cs j).1 (cs j).2 (true, true, true))
        else LinearMap.id)
        ((if i.1 < k then
          liftSlotVecLin i (blockVerOp (validPred i) (Vfn i) (Wfn i)
            (cs i).1 (cs i).2 (true, true, true))
        else LinearMap.id) φ)‖ ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro hk φ
    have hfilt : (Finset.univ.filter fun ω : Fin 0 → Bool × Bool × Bool =>
        (∀ hi : i.1 < 0, ω ⟨i.1, hi⟩ = (true, true, true)) ∧
        (∀ hj : j.1 < 0, ω ⟨j.1, hj⟩ = (true, true, true))) = Finset.univ := by
      ext ω; simp
    rw [hfilt, Finset.sum_eq_single (fun a : Fin 0 => Fin.elim0 a)
      (fun ω _ hne => absurd (funext fun a => Fin.elim0 a) hne)
      (fun h => absurd (mem_univ _) h)]
    rw [blockMultiOpAux_zero]
    simp
  | succ k ih =>
    intro hk φ
    set kF : Fin u := ⟨k, hk⟩
    let eFin : (Fin (k + 1) → Bool × Bool × Bool) ≃
        ((Fin k → Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
      { toFun := fun ω => (fun a => ω a.castSucc, ω (Fin.last k))
        invFun := fun p => Fin.snoc (α := fun _ => Bool × Bool × Bool) p.1 p.2
        left_inv := fun ω => funext fun a => Fin.lastCases (by simp) (fun _ => by simp) a
        right_inv := fun ⟨ω', b⟩ => Prod.ext (funext fun _ => by simp) (by simp) }
    have hprefix : ∀ (ω' : Fin k → Bool × Bool × Bool) (b : Bool × Bool × Bool)
        (m : ℕ) (hm : m ≤ k),
        blockMultiOpAux validPred Vfn Wfn cs
          (fun l : Fin u => if h : l.1 < k + 1 then
            Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨l.1, h⟩
            else (false, false, false)) m (hm.trans (Nat.le_of_succ_le hk)) =
        blockMultiOpAux validPred Vfn Wfn cs
          (fun l : Fin u => if h : l.1 < k then ω' ⟨l.1, h⟩ else (false, false, false))
          m (hm.trans (Nat.le_of_succ_le hk)) := by
      intro ω' b m hm
      induction m with
      | zero => rw [blockMultiOpAux_zero, blockMultiOpAux_zero]
      | succ m ihm =>
        have hlt : m < k := hm
        have hlt1 : m < k + 1 := Nat.lt_succ_of_lt hlt
        have hsn : Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨m, hlt1⟩ = ω' ⟨m, hlt⟩ := by
          simp [Fin.snoc, hlt]
        rw [blockMultiOpAux_succ, blockMultiOpAux_succ, ihm (Nat.le_of_succ_le hm)]
        simp [hlt, hlt1, hsn]
    have hsn_last : ∀ (ω' : Fin k → Bool × Bool × Bool) (b : Bool × Bool × Bool),
        (if h : kF.1 < k + 1 then
          Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨kF.1, h⟩
          else (false, false, false)) = b := fun ω' b => by
      have hk1 : kF.1 < k + 1 := Nat.lt_succ_self k
      simp only [hk1, ↓reduceDIte]
      change Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b (Fin.last k) = b
      simp
    have hstep_op : ∀ (ω' : Fin k → Bool × Bool × Bool) (b : Bool × Bool × Bool),
        blockMultiOpAux validPred Vfn Wfn cs
          (fun l : Fin u => if h : l.1 < k + 1 then
            Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨l.1, h⟩
            else (false, false, false)) (k + 1) hk φ =
        liftSlotVecLin kF (blockVerOp (validPred kF) (Vfn kF) (Wfn kF) (cs kF).1 (cs kF).2 b)
          (blockMultiOpAux validPred Vfn Wfn cs
            (fun l : Fin u => if h : l.1 < k then ω' ⟨l.1, h⟩ else (false, false, false))
            k (Nat.le_of_succ_le hk) φ) := fun ω' b => by
      rw [blockMultiOpAux_succ, LinearMap.comp_apply, hprefix ω' b k le_rfl, hsn_last ω' b]
    rw [Finset.sum_filter, ← Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hcond : ∀ (ω' : Fin k → Bool × Bool × Bool) (b : Bool × Bool × Bool),
        ((∀ hi : i.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, hi⟩ =
            (true, true, true)) ∧
         (∀ hj : j.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨j.1, hj⟩ =
            (true, true, true))) ↔
        ((∀ hi : i.1 < k, ω' ⟨i.1, hi⟩ = (true, true, true)) ∧
         (∀ hj : j.1 < k, ω' ⟨j.1, hj⟩ = (true, true, true)) ∧
         ((i.1 = k ∨ j.1 = k) → b = (true, true, true))) := by
      intro ω' b
      constructor
      · rintro ⟨hi, hj⟩
        refine ⟨fun h => ?_, fun h => ?_, ?_⟩
        · simpa [Fin.snoc, h] using hi (Nat.lt_succ_of_lt h)
        · simpa [Fin.snoc, h] using hj (Nat.lt_succ_of_lt h)
        · rintro (rfl | rfl)
          · simpa [Fin.snoc] using hi (Nat.lt_succ_self _)
          · simpa [Fin.snoc] using hj (Nat.lt_succ_self _)
      · rintro ⟨hi, hj, hb⟩
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_cases hlt : i.1 < k
          · simpa [Fin.snoc, hlt] using hi hlt
          · have heq : i.1 = k := by omega
            have hlast : (⟨i.1, h⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
            rw [hlast, Fin.snoc_last]; exact hb (Or.inl heq)
        · by_cases hlt : j.1 < k
          · simpa [Fin.snoc, hlt] using hj hlt
          · have heq : j.1 = k := by omega
            have hlast : (⟨j.1, h⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
            rw [hlast, Fin.snoc_last]; exact hb (Or.inr heq)
    by_cases hki : i.1 = k
    · have hkj : j.1 ≠ k := fun h => hij (Fin.ext (hki.trans h.symm))
      have hki_eq : kF = i := Fin.ext hki.symm
      have hinner : ∀ ω' : Fin k → Bool × Bool × Bool,
          (∑ b : Bool × Bool × Bool,
            if (∀ hi : i.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, hi⟩ =
                (true, true, true)) ∧
              (∀ hj : j.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨j.1, hj⟩ =
                (true, true, true)) then
              ‖blockMultiOpAux validPred Vfn Wfn cs
                (fun l : Fin u => if h : l.1 < k + 1 then
                  Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨l.1, h⟩
                  else (false, false, false)) (k + 1) hk φ‖ ^ 2
            else 0) =
          if (∀ hi : i.1 < k, ω' ⟨i.1, hi⟩ = (true, true, true)) ∧
            (∀ hj : j.1 < k, ω' ⟨j.1, hj⟩ = (true, true, true)) then
            ‖blockMultiOpAux validPred Vfn Wfn cs
              (fun l : Fin u => if h : l.1 < k then ω' ⟨l.1, h⟩ else (false, false, false))
              k (Nat.le_of_succ_le hk)
              (liftSlotVecLin i (blockVerOp (validPred i) (Vfn i) (Wfn i)
                (cs i).1 (cs i).2 (true, true, true)) φ)‖ ^ 2
          else 0 := by
        intro ω'
        simp_rw [hcond, hstep_op]
        rw [Finset.sum_eq_single (true, true, true)
          (fun b _ hb => by
            split_ifs with hc
            · exact absurd (hc.2.2 (Or.inl hki)) hb
            · rfl)
          (fun h => absurd (mem_univ _) h)]
        simp only [imp_true_iff, and_true]
        split_ifs
        · rw [hki_eq, liftSlotVecLin_comp_blockMultiOpAux _ _ _ _ _ _ _ _ k
            (Nat.le_of_succ_le hk) (by omega)]
        · rfl
      refine (Finset.sum_congr rfl fun ω' _ => hinner ω').trans ?_
      rw [← Finset.sum_filter, ih (Nat.le_of_succ_le hk)]
      have hni : ¬ (i.1 < k) := by omega
      have hsi : i.1 < k + 1 := by omega
      have hjiff : j.1 < k ↔ j.1 < k + 1 := by omega
      simp [hni, hsi, hjiff]
    · by_cases hkj : j.1 = k
      · have hkj_eq : kF = j := Fin.ext hkj.symm
        have hinner : ∀ ω' : Fin k → Bool × Bool × Bool,
            (∑ b : Bool × Bool × Bool,
              if (∀ hi : i.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, hi⟩ =
                  (true, true, true)) ∧
                (∀ hj : j.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨j.1, hj⟩ =
                  (true, true, true)) then
                ‖blockMultiOpAux validPred Vfn Wfn cs
                  (fun l : Fin u => if h : l.1 < k + 1 then
                    Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨l.1, h⟩
                    else (false, false, false)) (k + 1) hk φ‖ ^ 2
              else 0) =
            if (∀ hi : i.1 < k, ω' ⟨i.1, hi⟩ = (true, true, true)) ∧
              (∀ hj : j.1 < k, ω' ⟨j.1, hj⟩ = (true, true, true)) then
              ‖blockMultiOpAux validPred Vfn Wfn cs
                (fun l : Fin u => if h : l.1 < k then ω' ⟨l.1, h⟩ else (false, false, false))
                k (Nat.le_of_succ_le hk)
                (liftSlotVecLin j (blockVerOp (validPred j) (Vfn j) (Wfn j)
                  (cs j).1 (cs j).2 (true, true, true)) φ)‖ ^ 2
            else 0 := by
          intro ω'
          simp_rw [hcond, hstep_op]
          rw [Finset.sum_eq_single (true, true, true)
            (fun b _ hb => by
              split_ifs with hc
              · exact absurd (hc.2.2 (Or.inr hkj)) hb
              · rfl)
            (fun h => absurd (mem_univ _) h)]
          simp only [imp_true_iff, and_true]
          split_ifs
          · rw [hkj_eq, liftSlotVecLin_comp_blockMultiOpAux _ _ _ _ _ _ _ _ k
              (Nat.le_of_succ_le hk) (by omega)]
          · rfl
        refine (Finset.sum_congr rfl fun ω' _ => hinner ω').trans ?_
        rw [← Finset.sum_filter, ih (Nat.le_of_succ_le hk)]
        have hnj : ¬ (j.1 < k) := by omega
        have hsj : j.1 < k + 1 := by omega
        have hiiff : i.1 < k ↔ i.1 < k + 1 := by omega
        simp only [hnj, hsj, ↓reduceIte, LinearMap.id_apply, hiiff]
        split_ifs
        · rw [liftSlotVecLin_comm hij]
        · rfl
      · have hinner : ∀ ω' : Fin k → Bool × Bool × Bool,
            (∑ b : Bool × Bool × Bool,
              if (∀ hi : i.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨i.1, hi⟩ =
                  (true, true, true)) ∧
                (∀ hj : j.1 < k + 1, Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨j.1, hj⟩ =
                  (true, true, true)) then
                ‖blockMultiOpAux validPred Vfn Wfn cs
                  (fun l : Fin u => if h : l.1 < k + 1 then
                    Fin.snoc (α := fun _ => Bool × Bool × Bool) ω' b ⟨l.1, h⟩
                    else (false, false, false)) (k + 1) hk φ‖ ^ 2
              else 0) =
            if (∀ hi : i.1 < k, ω' ⟨i.1, hi⟩ = (true, true, true)) ∧
              (∀ hj : j.1 < k, ω' ⟨j.1, hj⟩ = (true, true, true)) then
              ‖blockMultiOpAux validPred Vfn Wfn cs
                (fun l : Fin u => if h : l.1 < k then ω' ⟨l.1, h⟩ else (false, false, false))
                k (Nat.le_of_succ_le hk) φ‖ ^ 2
            else 0 := by
          intro ω'
          simp_rw [hcond, hstep_op]
          have hnor : ¬ (i.1 = k ∨ j.1 = k) := fun h => h.elim hki hkj
          split_ifs with hc
          · have hpt_b : ∀ b : Bool × Bool × Bool,
                (if (∀ hi : i.1 < k, ω' ⟨i.1, hi⟩ = (true, true, true)) ∧
                    (∀ hj : j.1 < k, ω' ⟨j.1, hj⟩ = (true, true, true)) ∧
                    ((i.1 = k ∨ j.1 = k) → b = (true, true, true)) then
                  ‖liftSlotVecLin kF (blockVerOp (validPred kF) (Vfn kF) (Wfn kF)
                      (cs kF).1 (cs kF).2 b)
                    (blockMultiOpAux validPred Vfn Wfn cs
                      (fun l : Fin u => if h : l.1 < k then ω' ⟨l.1, h⟩ else (false, false, false))
                      k (Nat.le_of_succ_le hk) φ)‖ ^ 2
                else 0) =
                ‖liftSlotVecLin kF (blockVerOp (validPred kF) (Vfn kF) (Wfn kF)
                    (cs kF).1 (cs kF).2 b)
                  (blockMultiOpAux validPred Vfn Wfn cs
                    (fun l : Fin u => if h : l.1 < k then ω' ⟨l.1, h⟩ else (false, false, false))
                    k (Nat.le_of_succ_le hk) φ)‖ ^ 2 := fun b => by
              split_ifs with h1
              · rfl
              · exact absurd ⟨hc.1, hc.2, fun h => absurd h hnor⟩ h1
            simp_rw [hpt_b]
            exact liftSlotVecLin_blockVerOp_complete (validPred kF) (Vfn kF) (Wfn kF)
              (cs kF).1 (cs kF).2 kF _
          · refine sum_eq_zero fun b _ => ?_
            split_ifs with h1
            · exact absurd ⟨h1.1, h1.2.1⟩ hc
            · rfl
        refine (Finset.sum_congr rfl fun ω' _ => hinner ω').trans ?_
        rw [← Finset.sum_filter, ih (Nat.le_of_succ_le hk)]
        have hiiff : i.1 < k ↔ i.1 < k + 1 := by omega
        have hjiff : j.1 < k ↔ j.1 < k + 1 := by omega
        simp [hiiff, hjiff]

/-- **Pigeonhole + pair union bound in `h3_full`**: if `≥ m_notes + 1` output banknotes pass full
verification among `m_notes` minted banknotes, then summing `pairAcceptProb (bv r).A i j Φ` over
all minted banknotes `r : Fin m_notes` and ordered pairs `i < j` upper-bounds the counterfeiting
win probability. -/
theorem genFullCounterfeitProb_h3_le_sum_pairs {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam m_notes u : ℕ} {W : Type*} [Fintype W] (hm_pos : 0 < m_notes)
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (hvp : ∀ c' σ', vp c' σ' = true → (findNoteIdx validCs c').isSome = true)
    (Φ : EuclideanSpace ℂ ((Fin u → FullNoteBasis P Enc Sig lam) × W)) :
    let Vfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam) := fun c' =>
      match findNoteIdx validCs c' with | some r => (bv r).A | none => ⊥
    let Wfn : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam) := fun c' =>
      match findNoteIdx validCs c' with | some r => orthComplement (bv r).A | none => ⊥
    genFullCounterfeitProb (m_notes := m_notes) (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) Φ ≤
      ∑ r : Fin m_notes, ∑ i : Fin u, ∑ j : Fin u,
        if i < j then pairAcceptProb (bv r).A i j Φ else 0 := by
  intro Vfn Wfn
  rw [genFullCounterfeitProb_eq]
  have hslice_exp : ∀ ω : Fin u → Bool × Bool × Bool,
      ‖genFullVerMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) ω Φ‖ ^ 2 =
        ∑ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
          ∑ w : W,
            ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω
              (fullNoteSlice Φ cs w)‖ ^ 2 := by
    intro ω
    rw [norm_sq_eq_sum_fullNoteSlice]
    refine sum_congr rfl fun cs _ => sum_congr rfl fun w _ => ?_
    rw [genFullVerMultiOp_eq, genFullVerMultiOpAux_slice, blockMultiOp_eq]
  simp_rw [hslice_exp]
  rw [Finset.sum_comm]
  have hswap2 : ∀ cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin u → Bool × Bool × Bool =>
          m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
            ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true)),
        ∑ w : W, ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω
          (fullNoteSlice Φ cs w)‖ ^ 2) =
      ∑ w : W, ∑ ω ∈ Finset.univ.filter (fun ω : Fin u → Bool × Bool × Bool =>
          m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
            ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true)),
        ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω
          (fullNoteSlice Φ cs w)‖ ^ 2 := fun cs => Finset.sum_comm
  simp_rw [hswap2]
  have hpair_block : ∀ (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) (w : W),
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin u → Bool × Bool × Bool =>
          m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
            ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true)),
        ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω
          (fullNoteSlice Φ cs w)‖ ^ 2) ≤
      ∑ r : Fin m_notes, ∑ i : Fin u, ∑ j : Fin u,
        if i < j then
          ‖liftSlotVecLin j (verAcceptOp (bv r).A (orthComplement (bv r).A))
            (liftSlotVecLin i (verAcceptOp (bv r).A (orthComplement (bv r).A))
              (fullNoteSlice Φ cs w))‖ ^ 2
        else 0 := by
    intro cs w
    set φ := fullNoteSlice Φ cs w
    have hpt : ∀ ω ∈ Finset.univ.filter (fun ω : Fin u → Bool × Bool × Bool =>
        m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
          ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true)),
        ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2 ≤
        ∑ r : Fin m_notes, ∑ i : Fin u, ∑ j : Fin u,
          if i < j ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
              findNoteIdx validCs (cs i).1 = some r ∧ findNoteIdx validCs (cs j).1 = some r ∧
              ω i = (true, true, true) ∧ ω j = (true, true, true) then
            ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
          else 0 := by
      intro ω hω
      set Acc := Finset.univ.filter fun k : Fin u => ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true
      have hAcc_eq : ∀ k : Fin u, k ∈ Acc ↔ ω k = (true, true, true) := fun k => by
        rcases h : ω k with ⟨b₁, b₂, b₃⟩
        cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [Acc, h]
      by_cases hall : ∀ k ∈ Acc, vp (cs k).1 (cs k).2 = true
      · have hcard_lt : #(Finset.univ : Finset (Fin m_notes)) < #Acc := by
          rw [Finset.card_univ, Fintype.card_fin]
          have hle : m_notes + 1 ≤ #Acc := (mem_filter.mp hω).2
          omega
        let idxFn : Fin u → Fin m_notes := fun k =>
          (findNoteIdx validCs (cs k).1).getD ⟨0, hm_pos⟩
        rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
          (fun _ _ => mem_univ _) with ⟨a, ha, b, hb, hab, heq⟩
        have hlt_ab : a < b ∨ b < a := lt_or_gt_of_ne hab
        obtain ⟨i₀, j₀, hij, hi_mem, hj_mem, hidx_eq⟩ :
            ∃ i₀ j₀ : Fin u, i₀ < j₀ ∧ i₀ ∈ Acc ∧ j₀ ∈ Acc ∧ idxFn i₀ = idxFn j₀ := by
          rcases hlt_ab with h | h
          · exact ⟨a, b, h, ha, hb, heq⟩
          · exact ⟨b, a, h, hb, ha, heq.symm⟩
        set r₀ : Fin m_notes := idxFn i₀
        have hvpi : vp (cs i₀).1 (cs i₀).2 = true := hall i₀ hi_mem
        have hvpj : vp (cs j₀).1 (cs j₀).2 = true := hall j₀ hj_mem
        have hfind_i : findNoteIdx validCs (cs i₀).1 = some r₀ := by
          rcases Option.isSome_iff_exists.mp (hvp _ _ hvpi) with ⟨r', hr'⟩
          have : r₀ = r' := by simp [r₀, idxFn, hr']
          rw [this, hr']
        have hfind_j : findNoteIdx validCs (cs j₀).1 = some r₀ := by
          rcases Option.isSome_iff_exists.mp (hvp _ _ hvpj) with ⟨r', hr'⟩
          have : r₀ = r' := by simp [r₀, hidx_eq, idxFn, hr']
          rw [this, hr']
        have hωi : ω i₀ = (true, true, true) := (hAcc_eq i₀).mp hi_mem
        have hωj : ω j₀ = (true, true, true) := (hAcc_eq j₀).mp hj_mem
        have hnn : ∀ r i j, 0 ≤
            (if i < j ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
                findNoteIdx validCs (cs i).1 = some r ∧ findNoteIdx validCs (cs j).1 = some r ∧
                ω i = (true, true, true) ∧ ω j = (true, true, true) then
              ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
            else 0) := fun _ _ _ => by split_ifs <;> positivity
        calc ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
            = (if i₀ < j₀ ∧ vp (cs i₀).1 (cs i₀).2 = true ∧ vp (cs j₀).1 (cs j₀).2 = true ∧
                  findNoteIdx validCs (cs i₀).1 = some r₀ ∧
                  findNoteIdx validCs (cs j₀).1 = some r₀ ∧
                  ω i₀ = (true, true, true) ∧ ω j₀ = (true, true, true) then
                ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
              else 0) := by simp [hij, hvpi, hvpj, hfind_i, hfind_j, hωi, hωj]
          _ ≤ ∑ j : Fin u,
                if i₀ < j ∧ vp (cs i₀).1 (cs i₀).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
                    findNoteIdx validCs (cs i₀).1 = some r₀ ∧
                    findNoteIdx validCs (cs j).1 = some r₀ ∧
                    ω i₀ = (true, true, true) ∧ ω j = (true, true, true) then
                  ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
                else 0 :=
              Finset.single_le_sum (fun j _ => hnn r₀ i₀ j) (mem_univ j₀)
          _ ≤ ∑ i : Fin u, ∑ j : Fin u,
                if i < j ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
                    findNoteIdx validCs (cs i).1 = some r₀ ∧
                    findNoteIdx validCs (cs j).1 = some r₀ ∧
                    ω i = (true, true, true) ∧ ω j = (true, true, true) then
                  ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
                else 0 :=
              Finset.single_le_sum (fun i _ => sum_nonneg fun j _ => hnn r₀ i j) (mem_univ i₀)
          _ ≤ _ :=
              Finset.single_le_sum
                (fun r _ => sum_nonneg fun i _ => sum_nonneg fun j _ => hnn r i j) (mem_univ r₀)
      · push Not at hall
        rcases hall with ⟨k₀, hk₀_mem, hk₀_false⟩
        have hωk : ω k₀ = (true, true, true) := (hAcc_eq k₀).mp hk₀_mem
        have hbv0 : blockVerOp vp Vfn Wfn (cs k₀).1 (cs k₀).2 (ω k₀) = 0 := by
          rw [blockVerOp_eq, hωk]; simp [hk₀_false]
        rw [blockMultiOp_eq_zero_of_slot_zero (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω
          k₀ hbv0 φ, norm_zero, sq, mul_zero]
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
          split_ifs <;> positivity
    refine (sum_le_sum hpt).trans ?_
    have hnn_all : ∀ (ω : Fin u → Bool × Bool × Bool) (r : Fin m_notes) (i j : Fin u),
        0 ≤ (if i < j ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
            findNoteIdx validCs (cs i).1 = some r ∧ findNoteIdx validCs (cs j).1 = some r ∧
            ω i = (true, true, true) ∧ ω j = (true, true, true) then
          ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
        else 0) := fun _ _ _ _ => by split_ifs <;> positivity
    have huniv : (∑ ω ∈ Finset.univ.filter (fun ω : Fin u → Bool × Bool × Bool =>
          m_notes + 1 ≤ #(Finset.univ.filter fun k : Fin u =>
            ((ω k).1 && (ω k).2.1 && (ω k).2.2) = true)),
        ∑ r : Fin m_notes, ∑ i : Fin u, ∑ j : Fin u,
          if i < j ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
              findNoteIdx validCs (cs i).1 = some r ∧ findNoteIdx validCs (cs j).1 = some r ∧
              ω i = (true, true, true) ∧ ω j = (true, true, true) then
            ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
          else 0) ≤
        ∑ ω : Fin u → Bool × Bool × Bool, ∑ r : Fin m_notes, ∑ i : Fin u, ∑ j : Fin u,
          if i < j ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
              findNoteIdx validCs (cs i).1 = some r ∧ findNoteIdx validCs (cs j).1 = some r ∧
              ω i = (true, true, true) ∧ ω j = (true, true, true) then
            ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
          else 0 :=
      Finset.sum_le_univ_sum_of_nonneg fun ω =>
        sum_nonneg fun r _ => sum_nonneg fun i _ => sum_nonneg fun j _ => hnn_all ω r i j
    refine huniv.trans ?_
    rw [Finset.sum_comm]
    refine sum_le_sum fun r _ => ?_
    rw [Finset.sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      by_cases hcs : vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
          findNoteIdx validCs (cs i).1 = some r ∧ findNoteIdx validCs (cs j).1 = some r
      · rcases hcs with ⟨hvpi, hvpj, hfi, hfj⟩
        have hrew : (∑ ω : Fin u → Bool × Bool × Bool,
              if True ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
                  findNoteIdx validCs (cs i).1 = some r ∧
                  findNoteIdx validCs (cs j).1 = some r ∧
                  ω i = (true, true, true) ∧ ω j = (true, true, true) then
                ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
              else 0) =
            ∑ ω : Fin u → Bool × Bool × Bool with
                (∀ hi : i.1 < u, ω ⟨i.1, hi⟩ = (true, true, true)) ∧
                (∀ hj : j.1 < u, ω ⟨j.1, hj⟩ = (true, true, true)),
              ‖blockMultiOpAux (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs
                (fun l : Fin u => if h : l.1 < u then ω ⟨l.1, h⟩ else (false, false, false))
                u le_rfl φ‖ ^ 2 := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun ω _ => ?_
          have heq_fn : (fun l : Fin u =>
              if h : l.1 < u then ω ⟨l.1, h⟩ else (false, false, false)) = ω :=
            funext fun l => by simp [l.isLt]
          have hiff : (True ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
                findNoteIdx validCs (cs i).1 = some r ∧
                findNoteIdx validCs (cs j).1 = some r ∧
                ω i = (true, true, true) ∧ ω j = (true, true, true)) ↔
              ((∀ hi : i.1 < u, ω ⟨i.1, hi⟩ = (true, true, true)) ∧
                (∀ hj : j.1 < u, ω ⟨j.1, hj⟩ = (true, true, true))) := by
            simp [hvpi, hvpj, hfi, hfj, i.isLt, j.isLt]
          simp only [hiff, heq_fn, blockMultiOp_eq]
        rw [hrew, blockMultiOpAux_sum_fix_two _ _ _ cs i j (ne_of_lt hij) u le_rfl φ]
        have hbvi : blockVerOp vp Vfn Wfn (cs i).1 (cs i).2 (true, true, true) =
            verAcceptOp (bv r).A (orthComplement (bv r).A) := by
          rw [blockVerOp_eq, hvpi, ← verAcceptOp_eq_verBranch]
          simp [Vfn, Wfn, hfi]
        have hbvj : blockVerOp vp Vfn Wfn (cs j).1 (cs j).2 (true, true, true) =
            verAcceptOp (bv r).A (orthComplement (bv r).A) := by
          rw [blockVerOp_eq, hvpj, ← verAcceptOp_eq_verBranch]
          simp [Vfn, Wfn, hfj]
        simp only [i.isLt, j.isLt, ↓reduceIte, hbvi, hbvj, le_rfl]
      · have hz : (∑ ω : Fin u → Bool × Bool × Bool,
            if True ∧ vp (cs i).1 (cs i).2 = true ∧ vp (cs j).1 (cs j).2 = true ∧
                findNoteIdx validCs (cs i).1 = some r ∧ findNoteIdx validCs (cs j).1 = some r ∧
                ω i = (true, true, true) ∧ ω j = (true, true, true) then
              ‖blockMultiOp (fun _ => vp) (fun _ => Vfn) (fun _ => Wfn) cs ω φ‖ ^ 2
            else 0) = 0 := by
          refine sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩ hcs
          · rfl
        rw [hz]; positivity
    · simp only [hij, false_and, ↓reduceIte, sum_const_zero, le_rfl]
  refine (sum_le_sum fun cs _ => sum_le_sum fun w _ => hpair_block cs w).trans (le_of_eq ?_)
  have hpull1 : ∀ (cs : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam),
      (∑ w : W, ∑ r : Fin m_notes, ∑ i : Fin u, ∑ j : Fin u,
        if i < j then
          ‖liftSlotVecLin j (verAcceptOp (bv r).A (orthComplement (bv r).A))
            (liftSlotVecLin i (verAcceptOp (bv r).A (orthComplement (bv r).A))
              (fullNoteSlice Φ cs w))‖ ^ 2
        else 0) =
      ∑ r : Fin m_notes, ∑ i : Fin u, ∑ j : Fin u,
        if i < j then
          ∑ w : W, ‖liftSlotVecLin j (verAcceptOp (bv r).A (orthComplement (bv r).A))
            (liftSlotVecLin i (verAcceptOp (bv r).A (orthComplement (bv r).A))
              (fullNoteSlice Φ cs w))‖ ^ 2
        else 0 := by
    intro cs
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i < j <;> simp [hij]
  simp_rw [hpull1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte, pairAcceptProb_eq]
  · simp [hij]

/-! ### Keys-only reconstruction and reduction isometries for Lemma `thm:h3_h4` -/

/-- Auxiliary keys-only version of `isAdvEncIdx` matching `advKeys`. -/
def isAdvEncIdxOfKeys {C m : ℕ} (keys : Fin C → SimpleSVK (2 * m))
    (idx : Fin (2 * m)) : Bool :=
  if h : idx.1 < m then
    decide (∃ k : Fin C, (⟨idx.1, by omega⟩ : Fin ((2 * m) / 2)) ∈ (keys k).I)
  else
    decide (∃ k : Fin C, (⟨idx.1 - m, by omega⟩ : Fin ((2 * m) / 2)) ∈ (keys k).J)

theorem isAdvEncIdxOfKeys_advKeys {N C m t : ℕ} (hCN : C ≤ N)
    (msk : SimpleMSK N (2 * m) t) (idx : Fin (2 * m)) :
    isAdvEncIdxOfKeys (advKeys C hCN msk) idx =
      isAdvEncIdx hCN msk.toIAll msk.toJAll idx := by
  unfold isAdvEncIdxOfKeys
  rw [isAdvEncIdx_eq]
  split_ifs with h
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, advKeys_apply, extractSVK_I, userIdxI_eq, Finset.mem_image,
      mem_univ, true_and]
    constructor
    · rintro ⟨k, l, hl⟩
      refine ⟨k, l, Fin.ext ?_⟩
      simpa [SimpleMSK.toIAll_val] using congrArg Fin.val hl
    · rintro ⟨k, l, hl⟩
      refine ⟨k, l, Fin.ext ?_⟩
      have hv := congrArg Fin.val hl
      simpa [SimpleMSK.toIAll_val] using hv
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, advKeys_apply, extractSVK_J, userIdxJ_eq, Finset.mem_image,
      mem_univ, true_and]
    constructor
    · rintro ⟨k, l, hl⟩
      refine ⟨k, l, Fin.ext ?_⟩
      simpa [SimpleMSK.toJAll_val] using congrArg Fin.val hl
    · rintro ⟨k, l, hl⟩
      refine ⟨k, l, Fin.ext ?_⟩
      have hv := congrArg Fin.val hl
      simpa [SimpleMSK.toJAll_val] using hv

/-- Reconstruct the `r₀`-th banknote plaintext at adversary-revealed index `idx` purely from
`keys : Fin C → SimpleSVK (2 * m)`. -/
def keysVecAt {C m : ℕ} (keys : Fin C → SimpleSVK (2 * m))
    (idx : Fin (2 * m)) : Vec (2 * m) :=
  if h : idx.1 < m then
    ((List.finRange C).findSome? (fun k => (keys k).vMap ⟨idx.1, by omega⟩)).getD 0
  else
    ((List.finRange C).findSome? (fun k => (keys k).wMap ⟨idx.1 - m, by omega⟩)).getD 0

theorem keysVecAt_advKeys {N C m t : ℕ} (hCN : C ≤ N)
    (msk : SimpleMSK N (2 * m) t) (idx : Fin (2 * m))
    (hadv : isAdvEncIdx hCN msk.toIAll msk.toJAll idx = true) :
    keysVecAt (advKeys C hCN msk) idx = msk.toBanknoteVectors.realVec idx := by
  unfold keysVecAt
  by_cases h : idx.1 < m
  · simp only [h, ↓reduceDIte]
    rw [BanknoteVectors.realVec_lt _ _ h, SimpleMSK.toBanknoteVectors_v]
    have hex : ∃ k : Fin C, (advKeys C hCN msk k).vMap ⟨idx.1, by omega⟩ =
        some (msk.v ⟨idx.1, by omega⟩) := by
      have h1 : isAdvEncIdxOfKeys (advKeys C hCN msk) idx = true := by
        rwa [isAdvEncIdxOfKeys_advKeys]
      unfold isAdvEncIdxOfKeys at h1
      simp only [h, ↓reduceDIte, decide_eq_true_eq] at h1
      rcases h1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [advKeys_apply, extractSVK_I] at hk
      simp only [advKeys_apply, extractSVK_vMap, hk, ↓reduceIte]
    have hsome : ((List.finRange C).findSome? (fun k =>
        (advKeys C hCN msk k).vMap ⟨idx.1, by omega⟩)).isSome = true := by
      rcases hex with ⟨k, hk⟩
      rw [List.findSome?_isSome_iff]
      exact ⟨k, List.mem_finRange k, by simp [hk]⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
    have hv_eq : v = msk.v ⟨idx.1, by omega⟩ := by
      rcases List.exists_of_findSome?_eq_some hv with ⟨k, _, hk⟩
      simp only [advKeys_apply, extractSVK_vMap] at hk
      split_ifs at hk with hmem
      exact (Option.some.inj hk).symm
    simp [hv, hv_eq]
  · simp only [h, ↓reduceDIte]
    rw [BanknoteVectors.realVec_ge _ _ h, SimpleMSK.toBanknoteVectors_w]
    have hex : ∃ k : Fin C, (advKeys C hCN msk k).wMap ⟨idx.1 - m, by omega⟩ =
        some (msk.w ⟨idx.1 - m, by omega⟩) := by
      have h1 : isAdvEncIdxOfKeys (advKeys C hCN msk) idx = true := by
        rwa [isAdvEncIdxOfKeys_advKeys]
      unfold isAdvEncIdxOfKeys at h1
      simp only [h, ↓reduceDIte, decide_eq_true_eq] at h1
      rcases h1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [advKeys_apply, extractSVK_J] at hk
      simp only [advKeys_apply, extractSVK_wMap, hk, ↓reduceIte]
    have hsome : ((List.finRange C).findSome? (fun k =>
        (advKeys C hCN msk k).wMap ⟨idx.1 - m, by omega⟩)).isSome = true := by
      rcases hex with ⟨k, hk⟩
      rw [List.findSome?_isSome_iff]
      exact ⟨k, List.mem_finRange k, by simp [hk]⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨w, hw⟩
    have hw_eq : w = msk.w ⟨idx.1 - m, by omega⟩ := by
      rcases List.exists_of_findSome?_eq_some hw with ⟨k, _, hk⟩
      simp only [advKeys_apply, extractSVK_wMap] at hk
      split_ifs at hk with hmem
      exact (Option.some.inj hk).symm
    simp [hw, hw_eq]

/-- Reconstruct the `C` corrupted `FullSVK`s purely from `(pk, encKeys, keys)` where
`keys = advKeys C _ msk`. -/
def corSVKsFromKeys {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (keys : Fin (P.C lam) → SimpleSVK (2 * P.m lam)) :
    Fin (P.C lam) → FullSVK P Enc Sig lam := fun k =>
  let Ik : Finset (Fin (P.m lam)) :=
    (keys k).I.image (fun i : Fin ((2 * P.m lam) / 2) => ⟨i.1, by omega⟩)
  let Jk : Finset (Fin (P.m lam)) :=
    (keys k).J.image (fun j : Fin ((2 * P.m lam) / 2) => ⟨j.1, by omega⟩)
  { pk := pk
    I := Ik
    J := Jk
    vKeys := fun i => if i ∈ Ik then some (encKeys ⟨i.1, by omega⟩) else none
    wKeys := fun j => if j ∈ Jk then some (encKeys ⟨P.m lam + j.1, by omega⟩) else none }

theorem corSVKsFromKeys_advKeys {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    corSVKsFromKeys (P := P) (Enc := Enc) (Sig := Sig) pk encKeys
      (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) =
    mkCorruptedSVKs pk sk encKeys msk.toIAll msk.toJAll := by
  funext k
  have hI : ((advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk k).I.image
      fun i : Fin ((2 * P.m lam) / 2) => (⟨i.1, by omega⟩ : Fin (P.m lam))) =
      Finset.univ.image (msk.toIAll ⟨P.N lam - P.C lam + k.1,
        by have := P.C_lt_N lam; omega⟩) := by
    ext a
    simp only [Finset.mem_image, mem_univ, true_and, advKeys_apply, extractSVK_I, userIdxI_eq]
    constructor
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨l, Fin.ext (SimpleMSK.toIAll_val msk _ l)⟩
    · rintro ⟨l, rfl⟩
      exact ⟨msk.I ⟨P.N lam - P.C lam + k.1, by have := P.C_lt_N lam; omega⟩ l, ⟨l, rfl⟩,
        Fin.ext (SimpleMSK.toIAll_val msk _ l).symm⟩
  have hJ : ((advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk k).J.image
      fun j : Fin ((2 * P.m lam) / 2) => (⟨j.1, by omega⟩ : Fin (P.m lam))) =
      Finset.univ.image (msk.toJAll ⟨P.N lam - P.C lam + k.1,
        by have := P.C_lt_N lam; omega⟩) := by
    ext a
    simp only [Finset.mem_image, mem_univ, true_and, advKeys_apply, extractSVK_J, userIdxJ_eq]
    constructor
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨l, Fin.ext (SimpleMSK.toJAll_val msk _ l)⟩
    · rintro ⟨l, rfl⟩
      exact ⟨msk.J ⟨P.N lam - P.C lam + k.1, by have := P.C_lt_N lam; omega⟩ l, ⟨l, rfl⟩,
        Fin.ext (SimpleMSK.toJAll_val msk _ l).symm⟩
  apply FullSVK.ext
  · simp [corSVKsFromKeys, mkCorruptedSVKs_apply, mkFullSVK_pk]
  · simp [corSVKsFromKeys, mkCorruptedSVKs_apply, mkFullSVK_I, hI]
  · simp [corSVKsFromKeys, mkCorruptedSVKs_apply, mkFullSVK_J, hJ]
  · funext i
    simp [corSVKsFromKeys, mkCorruptedSVKs_apply, mkFullSVK_vKeys, hI]
  · funext j
    simp [corSVKsFromKeys, mkCorruptedSVKs_apply, mkFullSVK_wKeys, hJ]

/-- Isometry inserting a single banknote state `|A_{r₀}⟩` into slot `r₀` of `m_notes` banknotes,
tensored with fixed subspace states `|A_r⟩` for `r ≠ r₀`. -/
noncomputable def embedNoteIso {m_notes n : ℕ} (r₀ : Fin m_notes)
    (Aother : Fin m_notes → SubspaceZ2 n) :
    EuclideanSpace ℂ (Vec n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m_notes → Vec n) where
  toFun ψ := WithLp.toLp 2 fun f =>
    ψ.ofLp (f r₀) * ∏ r ∈ Finset.univ.erase r₀, (subspaceState (Aother r)).ofLp (f r)
  map_add' ψ₁ ψ₂ := by
    ext f
    change (ψ₁ + ψ₂).ofLp (f r₀) * _ = ψ₁.ofLp (f r₀) * _ + ψ₂.ofLp (f r₀) * _
    rw [PiLp.add_apply, add_mul]
  map_smul' c ψ := by
    ext f
    change (c • ψ).ofLp (f r₀) * _ = c * (ψ.ofLp (f r₀) * _)
    rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let eS : (Fin m_notes → Vec n) ≃ (Vec n × ({r : Fin m_notes // r ≠ r₀} → Vec n)) :=
      { toFun := fun f => (f r₀, fun r => f r.1)
        invFun := fun p r => if hr : r = r₀ then p.1 else p.2 ⟨r, hr⟩
        left_inv := fun f => funext fun r => by by_cases hr : r = r₀ <;> simp [hr]
        right_inv := fun ⟨x, g⟩ => Prod.ext (by simp) (funext fun ⟨r, hr⟩ => by simp [hr]) }
    rw [← Fintype.sum_equiv eS.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    have hterm : ∀ g : {r : Fin m_notes // r ≠ r₀} → Vec n,
        ‖ψ.ofLp (eS.symm (x, g) r₀) * ∏ r ∈ Finset.univ.erase r₀,
            (subspaceState (Aother r)).ofLp (eS.symm (x, g) r)‖ ^ 2 =
        ‖ψ.ofLp x‖ ^ 2 *
          ∏ r : {r : Fin m_notes // r ≠ r₀}, ‖(subspaceState (Aother r.1)).ofLp (g r)‖ ^ 2 := by
      intro g
      have h0 : eS.symm (x, g) r₀ = x := by simp [eS]
      rw [h0, norm_mul, mul_pow, norm_prod, Finset.prod_pow]
      apply congrArg (fun a : ℝ => ‖ψ.ofLp x‖ ^ 2 * a ^ 2)
      refine Finset.prod_bij (fun r hr => (⟨r, (mem_erase.mp hr).1⟩ : {r : Fin m_notes // r ≠ r₀}))
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨r, hr⟩ _ => ⟨r, mem_erase.mpr ⟨hr, mem_univ r⟩, rfl⟩)
        (fun r hr => by
          have hne : r ≠ r₀ := (mem_erase.mp hr).1
          change ‖(subspaceState (Aother r)).ofLp (if h : r = r₀ then x else g ⟨r, h⟩)‖ = _
          simp [hne])
    refine (Finset.sum_congr rfl fun g _ => hterm g).trans ?_
    rw [← Finset.mul_sum, ← Fintype.prod_sum
      (fun (r : {r : Fin m_notes // r ≠ r₀}) (y : Vec n) =>
        ‖(subspaceState (Aother r.1)).ofLp y‖ ^ 2)]
    have hprod1 : ∏ r : {r : Fin m_notes // r ≠ r₀},
        ∑ y : Vec n, ‖(subspaceState (Aother r.1)).ofLp y‖ ^ 2 = 1 :=
      Finset.prod_eq_one fun r _ => by
        rw [← EuclideanSpace.norm_sq_eq, norm_subspaceState, one_pow]
    rw [hprod1, mul_one]

theorem embedNoteIso_subspaceState {m_notes n : ℕ} (r₀ : Fin m_notes)
    (Aother : Fin m_notes → SubspaceZ2 n) (A₀ : SubspaceZ2 n) :
    embedNoteIso r₀ Aother (subspaceState A₀) =
      multiSubspaceState (Function.update Aother r₀ A₀) := by
  ext f
  rw [multiSubspaceState_apply]
  change (subspaceState A₀).ofLp (f r₀) *
      ∏ r ∈ Finset.univ.erase r₀, (subspaceState (Aother r)).ofLp (f r) =
    ∏ r : Fin m_notes, (subspaceState (Function.update Aother r₀ A₀ r)).ofLp (f r)
  rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ r₀), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (mem_erase.mp hr).1]

/-- Isometry embedding `ψ : ValueState FullVerQuery Bool W` into `ValueState DistQuery Bool
(FullVerQuery × Bool × W × PUnit)` at `(q₀, false, ·, ())`. -/
noncomputable def embedFullInitIso {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) :
    ValueState (FullVerQuery P Enc Sig lam) Bool W →ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × W × PUnit) where
  toFun ψ := WithLp.toLp 2 fun p =>
    if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2.2.2 = PUnit.unit then
      ψ.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
    else 0
  map_add' ψ₁ ψ₂ := by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let eP : (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
        FullVerQuery P Enc Sig lam × Bool × W × PUnit) ≃
        ((FullVerQuery P Enc Sig lam × Bool × W) ×
          (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × PUnit)) :=
      { toFun := fun p => ((p.2.2.1, p.2.2.2.1, p.2.2.2.2.1), (p.1, p.2.1, p.2.2.2.2.2))
        invFun := fun q => (q.2.1, q.2.2.1, q.1.1, q.1.2.1, q.1.2.2, q.2.2.2)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
    rw [← Fintype.sum_equiv eP.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single (q₀, false, PUnit.unit)
      (fun a _ hne => by
        have hnot : ¬ (a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2 = PUnit.unit) := by
          rintro ⟨h1, h2, h3⟩; exact hne (Prod.ext h1 (Prod.ext h2 h3))
        change ‖if a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2 = PUnit.unit then _ else 0‖ ^ 2 = 0
        split_ifs; simp)
      (fun h => absurd (mem_univ _) h)]
    change ‖if q₀ = q₀ ∧ false = false ∧ PUnit.unit = PUnit.unit then ψ.ofLp p₁ else 0‖ ^ 2 = _
    simp

theorem embedFullInitIso_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (ψ : ValueState (FullVerQuery P Enc Sig lam) Bool W)
    (p : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullVerQuery P Enc Sig lam × Bool × W × PUnit) :
    (embedFullInitIso q₀ ψ).ofLp p =
      if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2.2.2 = PUnit.unit then
        ψ.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      else 0 := by rfl

/-- Trivial isometry embedding `EuclideanSpace ℂ (Vec (2 * m))` into a `2`-slot
`SimpleCounterfeitState` (used on indices `l ≠ lam₀`). -/
noncomputable def dummySimpleEmbedIso {N C m : ℕ} (hCN : C < N) {W₀ : Type*} [Fintype W₀]
    [DecidableEq W₀] (w₀ : W₀) :
    EuclideanSpace ℂ (Vec (2 * m)) →ₗᵢ[ℂ] SimpleCounterfeitState N C m 2 W₀ where
  toFun ψ := WithLp.toLp 2 fun p =>
    if p.1 = (⟨0, by omega⟩, false, 0) ∧ p.2.1 = false ∧ p.2.2.1 1 = 0 ∧ p.2.2.2 = w₀ then
      ψ.ofLp (p.2.2.1 0)
    else 0
  map_add' ψ₁ ψ₂ := by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let q₀ : DistQuery N C (2 * m) := (⟨0, by omega⟩, false, 0)
    let eD : (DistQuery N C (2 * m) × Bool × (Fin 2 → Vec (2 * m)) × W₀) ≃
        (Vec (2 * m) × (DistQuery N C (2 * m) × Bool × Vec (2 * m) × W₀)) :=
      { toFun := fun p => (p.2.2.1 0, (p.1, p.2.1, p.2.2.1 1, p.2.2.2))
        invFun := fun q => (q.2.1, q.2.2.1, ![q.1, q.2.2.2.1], q.2.2.2.2)
        left_inv := fun ⟨_, _, f, _⟩ => Prod.ext rfl (Prod.ext rfl (Prod.ext
          (funext fun k => by fin_cases k <;> rfl) rfl))
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [← Fintype.sum_equiv eD.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (q₀, false, (0 : Vec (2 * m)), w₀)
      (fun a _ hne => by
        have hnot : ¬ (a.1 = q₀ ∧ a.2.1 = false ∧ a.2.2.1 = 0 ∧ a.2.2.2 = w₀) := by
          rintro ⟨h1, h2, h3, h4⟩; exact hne (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
        change ‖if a.1 = q₀ ∧ a.2.1 = false ∧
            (![x, a.2.2.1] : Fin 2 → Vec (2 * m)) 1 = 0 ∧ a.2.2.2 = w₀ then _ else 0‖ ^ 2 = 0
        have h1 : (![x, a.2.2.1] : Fin 2 → Vec (2 * m)) 1 = a.2.2.1 := rfl
        rw [h1]
        split_ifs; simp)
      (fun h => absurd (mem_univ _) h)]
    change ‖if q₀ = q₀ ∧ false = false ∧
        (![x, (0 : Vec (2 * m))] : Fin 2 → Vec (2 * m)) 1 = 0 ∧ w₀ = w₀ then
          ψ.ofLp ((![x, (0 : Vec (2 * m))] : Fin 2 → Vec (2 * m)) 0) else 0‖ ^ 2 = _
    have h0 : (![x, (0 : Vec (2 * m))] : Fin 2 → Vec (2 * m)) 0 = x := rfl
    have h1 : (![x, (0 : Vec (2 * m))] : Fin 2 → Vec (2 * m)) 1 = 0 := rfl
    rw [h0, h1]; simp

/-- For `u = 2`, `fullMultiAcceptProb` equals
`‖liftSlotLin 1 (verAcceptOp) (liftSlotLin 0 (verAcceptOp) Φ)‖^2`. -/
theorem fullMultiAcceptProb_two {n : ℕ} {W : Type*} [Fintype W]
    (A : SubspaceZ2 n) (Φ : EuclideanSpace ℂ ((Fin 2 → Vec n) × W)) :
    fullMultiAcceptProb A Φ =
      ‖FQMScheme.liftSlotLin (1 : Fin 2) (verAcceptOp A (orthComplement A))
        (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp A (orthComplement A)) Φ)‖ ^ 2 := by
  rw [fullMultiAcceptProb_eq]
  have hfilt : (Finset.univ.filter fun ω : Fin 2 → Bool × Bool =>
      2 ≤ #(Finset.univ.filter fun k : Fin 2 => ((ω k).1 && (ω k).2) = true)) =
      {fun _ : Fin 2 => (true, true)} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hle
      have hcard : #(Finset.univ.filter fun k : Fin 2 => ((ω k).1 && (ω k).2) = true) =
          #(Finset.univ : Finset (Fin 2)) :=
        le_antisymm (Finset.card_le_univ _) (by simpa using hle)
      have hall : Finset.univ.filter (fun k : Fin 2 => ((ω k).1 && (ω k).2) = true) =
          Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (le_of_eq hcard.symm)
      funext k
      have hk : ((ω k).1 && (ω k).2) = true := by
        have : k ∈ Finset.univ.filter (fun k : Fin 2 => ((ω k).1 && (ω k).2) = true) := by
          rw [hall]; exact mem_univ k
        exact (mem_filter.mp this).2
      rcases h : ω k with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [h] at hk ⊢
    · rintro rfl
      simp
  rw [hfilt, sum_singleton, fullVerMultiOp_eq, fullVerMultiOpAux_succ, fullVerMultiOpAux_succ,
    fullVerMultiOpAux_zero]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ← verAcceptOp_eq_verBranch]
  rfl

end Papers.arxiv_2110_09733
