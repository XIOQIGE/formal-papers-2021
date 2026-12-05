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

public import Papers.arxiv_2106_07763.ExpressivityInfo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Expressivity Harnesses and Wire Sorting (Section 5.2, Appendix A.4)

This module formalizes **Theorem `thm:expressivity`** of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`, `main.tex:966-975`,
Appendix A.4 `main.tex:1188-1222`):

- Wire-sorting textbook isomorphisms `toSortedCirc` and `fromSortedCirc` separating information
  and electrical wires.
- Electrical port harnesses `outPortHarness` and `inPortHarness` built solely from `junction`,
  `cojunction`, `circcounit`, `ampmeter`, `cvsource`, `swap`, and `id`.
- **Theorem `thm:expressivity`** (`expressivity_theorem`): every affine relation
  `R : AffRel (RatFunc ℝ) (semObj u) (semObj v)` respecting `RespectsRelativePotentials R` and
  `RespectsConservationCurrents R` is the semantics of an `EECirc.IsTextbookCircuit`.
-/

namespace Papers.arxiv_2106_07763

public section

section ElecVectorHelpers

/-- Extract the voltage coordinate of the `s`-th electrical wire in a vector of length `2 * p`. -/
@[expose] def elecVolt {p : ℕ} (e : Fin (2 * p) → RatFunc ℝ) (s : Fin p) : RatFunc ℝ :=
  e ⟨2 * s.1, by omega⟩

/-- Extract the current coordinate of the `s`-th electrical wire in a vector of length `2 * p`. -/
@[expose] def elecCurr {p : ℕ} (e : Fin (2 * p) → RatFunc ℝ) (s : Fin p) : RatFunc ℝ :=
  e ⟨2 * s.1 + 1, by omega⟩

/-- Pack voltage and current vectors `φ i : Fin p → RatFunc ℝ` into a vector of length `2 * p`. -/
@[expose] def elecPack {p : ℕ} (φ i : Fin p → RatFunc ℝ) : Fin (2 * p) → RatFunc ℝ :=
  fun idx ↦ if idx.1 % 2 = 0 then φ ⟨idx.1 / 2, by omega⟩ else i ⟨idx.1 / 2, by omega⟩

theorem elecVolt_apply {p : ℕ} (e : Fin (2 * p) → RatFunc ℝ) (s : Fin p) :
    elecVolt e s = e ⟨2 * s.1, by omega⟩ := rfl

theorem elecCurr_apply {p : ℕ} (e : Fin (2 * p) → RatFunc ℝ) (s : Fin p) :
    elecCurr e s = e ⟨2 * s.1 + 1, by omega⟩ := rfl

theorem elecPack_apply {p : ℕ} (φ i : Fin p → RatFunc ℝ) (idx : Fin (2 * p)) :
    elecPack φ i idx =
      if idx.1 % 2 = 0 then φ ⟨idx.1 / 2, by omega⟩ else i ⟨idx.1 / 2, by omega⟩ := rfl

theorem elecVolt_elecPack {p : ℕ} (φ i : Fin p → RatFunc ℝ) (s : Fin p) :
    elecVolt (elecPack φ i) s = φ s := by
  dsimp only [elecVolt, elecPack]
  have hmod : (2 * s.1) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]
  exact vec_congr φ (by simp)

theorem elecCurr_elecPack {p : ℕ} (φ i : Fin p → RatFunc ℝ) (s : Fin p) :
    elecCurr (elecPack φ i) s = i s := by
  dsimp only [elecCurr, elecPack]
  have hmod : (2 * s.1 + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]
  exact vec_congr i (by simp; omega)

theorem elecPack_elecVolt_elecCurr {p : ℕ} (e : Fin (2 * p) → RatFunc ℝ) :
    elecPack (elecVolt e) (elecCurr e) = e := by
  ext idx
  dsimp only [elecPack, elecVolt, elecCurr]
  split_ifs with h
  · exact vec_congr e (by simp; omega)
  · exact vec_congr e (by simp; omega)

theorem shiftVolt_replicate_elec (p : ℕ) (δ : RatFunc ℝ)
    (φ i : Fin p → RatFunc ℝ) :
    shiftVolt δ (vecCast (semObj_replicate_elec p).symm (elecPack φ i)) =
      vecCast (semObj_replicate_elec p).symm (elecPack (fun s ↦ φ s + δ) i) := by
  induction p with
  | zero => ext idx; exact idx.elim0
  | succ p ih =>
    have hrec : List.replicate (p + 1) WireType.elec =
        [WireType.elec] ++ List.replicate p .elec := by
      rw [List.replicate_succ]; rfl
    let v : Fin (semObj (List.replicate (p + 1) .elec)) → RatFunc ℝ :=
      vecCast (semObj_replicate_elec (p + 1)).symm (elecPack φ i)
    let v' : Fin (semObj ([.elec] ++ List.replicate p .elec)) → RatFunc ℝ :=
      vecCast (congrArg semObj hrec) v
    have hcast : ∀ idx,
        shiftVolt δ v idx = shiftVolt δ v' (Fin.cast (congrArg semObj hrec) idx) := by
      intro idx; cases hrec; rfl
    have hL_eq : vecLeft (vecCast (semObj_append [.elec] (List.replicate p .elec)) v') =
        vec2 (φ 0) (i 0) := by
      ext r; fin_cases r
      · dsimp only [v', v, vecLeft_apply, vecCast_apply, elecPack]; simp
      · dsimp only [v', v, vecLeft_apply, vecCast_apply, elecPack]; simp
    have hR_eq : vecRight (vecCast (semObj_append [.elec] (List.replicate p .elec)) v') =
        vecCast (semObj_replicate_elec p).symm
          (elecPack (fun s : Fin p ↦ φ s.succ) (fun s : Fin p ↦ i s.succ)) := by
      ext idx
      dsimp only [v', v, vecRight_apply, vecCast_apply, elecPack]
      have hmod : ((2 + idx.1) % 2 = 0) ↔ (idx.1 % 2 = 0) := by omega
      by_cases h : idx.1 % 2 = 0
      · have h' : (2 + idx.1) % 2 = 0 := hmod.mpr h
        simp only [Fin.val_cast, Fin.val_natAdd, h, h', ↓reduceIte, add_zero]
        exact vec_congr φ (by simp)
      · have h' : (2 + idx.1) % 2 ≠ 0 := fun hc ↦ h (hmod.mp hc)
        simp only [Fin.val_cast, Fin.val_natAdd, h, h', ↓reduceIte, add_zero]
        exact vec_congr i (by simp)
    ext idx
    rw [hcast idx]
    by_cases hlt : idx.1 < 2
    · have hL := congrFun (vecLeft_shiftVolt (u := [.elec]) (v := List.replicate p .elec) δ v')
        ⟨idx.1, hlt⟩
      rw [hL_eq, shiftVolt_elec] at hL
      have h01 : idx.1 = 0 ∨ idx.1 = 1 := by omega
      rcases h01 with h0 | h1
      · have hL' : shiftVolt δ v' (Fin.cast (congrArg semObj hrec) idx) = φ 0 + δ := by
          dsimp only [vecLeft_apply, vecCast_apply] at hL
          exact (vec_congr (shiftVolt δ v') (by simp [h0])).trans
            (hL.trans (by simp [h0]))
        rw [hL']; dsimp only [vecCast_apply, elecPack]
        have hm : idx.1 % 2 = 0 := by omega
        simp only [Fin.val_cast, hm, ↓reduceIte]
        exact congrArg (· + δ) (vec_congr φ (by simp [h0]))
      · have hL' : shiftVolt δ v' (Fin.cast (congrArg semObj hrec) idx) = i 0 := by
          dsimp only [vecLeft_apply, vecCast_apply] at hL
          exact (vec_congr (shiftVolt δ v') (by simp [h1])).trans
            (hL.trans (by simp [h1]))
        rw [hL']; dsimp only [vecCast_apply, elecPack]
        have hm : idx.1 % 2 ≠ 0 := by omega
        simp only [Fin.val_cast, hm, ↓reduceIte]
        exact vec_congr i (by simp [h1])
    · have hge : idx.1 - 2 < semObj (List.replicate p .elec) := by
        have hidx : idx.1 < 2 * (p + 1) := semObj_replicate_elec (p + 1) ▸ idx.2
        have hp : semObj (List.replicate p .elec) = 2 * p := semObj_replicate_elec p
        omega
      have hidx_lt : idx.1 < 2 * (p + 1) := semObj_replicate_elec (p + 1) ▸ idx.2
      have hR := congrFun (vecRight_shiftVolt (u := [.elec]) (v := List.replicate p .elec) δ v')
        ⟨idx.1 - 2, hge⟩
      rw [hR_eq, ih] at hR
      dsimp only [vecRight_apply, vecCast_apply, elecPack] at hR ⊢
      have hL' : shiftVolt δ v' (Fin.cast (congrArg semObj hrec) idx) =
          (if (idx.1 - 2) % 2 = 0 then φ (⟨(idx.1 - 2) / 2, by omega⟩ : Fin p).succ + δ
           else i (⟨(idx.1 - 2) / 2, by omega⟩ : Fin p).succ) :=
        (vec_congr (shiftVolt δ v') (by simp; omega)).trans hR
      rw [hL']
      have hmod : ((idx.1 - 2) % 2 = 0) ↔ (idx.1 % 2 = 0) := by omega
      by_cases h : idx.1 % 2 = 0
      · have h' : (idx.1 - 2) % 2 = 0 := hmod.mpr h
        simp only [Fin.val_cast, h, h', ↓reduceIte]
        exact congrArg (· + δ) (vec_congr φ (by simp; omega))
      · have h' : (idx.1 - 2) % 2 ≠ 0 := fun hc ↦ h (hmod.mp hc)
        simp only [Fin.val_cast, h, h', ↓reduceIte]
        exact vec_congr i (by simp; omega)

theorem sumCurrents_replicate_elec (p : ℕ) (φ i : Fin p → RatFunc ℝ) :
    sumCurrents (u := List.replicate p .elec)
      (vecCast (semObj_replicate_elec p).symm (elecPack φ i)) = ∑ s : Fin p, i s := by
  induction p with
  | zero => exact sumCurrents_nil _
  | succ p ih =>
    have hrec : List.replicate (p + 1) WireType.elec =
        [WireType.elec] ++ List.replicate p .elec := by
      rw [List.replicate_succ]; rfl
    have hsum := sumCurrents_append (u := [.elec]) (v := List.replicate p .elec)
      (vecCast (congrArg semObj hrec)
        (vecCast (semObj_replicate_elec (p + 1)).symm (elecPack φ i)))
    have hcast : sumCurrents (u := List.replicate (p + 1) .elec)
        (vecCast (semObj_replicate_elec (p + 1)).symm (elecPack φ i)) =
        sumCurrents (u := [.elec] ++ List.replicate p .elec)
          (vecCast (congrArg semObj hrec)
            (vecCast (semObj_replicate_elec (p + 1)).symm (elecPack φ i))) := by
      cases hrec; rfl
    rw [hcast, hsum, sumCurrents_elec, Fin.sum_univ_succ]
    congr 1
    · dsimp only [vecLeft_apply, vecCast_apply, elecPack]
      have h1 : (1 : ℕ) % 2 ≠ 0 := by omega
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_one, h1, ↓reduceIte]
      exact vec_congr i (by simp)
    · have hR : vecRight (vecCast (semObj_append [.elec] (List.replicate p .elec))
          (vecCast (congrArg semObj hrec)
            (vecCast (semObj_replicate_elec (p + 1)).symm (elecPack φ i)))) =
          vecCast (semObj_replicate_elec p).symm
            (elecPack (fun s : Fin p ↦ φ s.succ) (fun s : Fin p ↦ i s.succ)) := by
        ext idx
        dsimp only [vecRight_apply, vecCast_apply, elecPack]
        have hmod : ((2 + idx.1) % 2 = 0) ↔ (idx.1 % 2 = 0) := by omega
        by_cases h : idx.1 % 2 = 0
        · have h' : (2 + idx.1) % 2 = 0 := hmod.mpr h
          simp only [Fin.val_cast, Fin.val_natAdd, h, h', ↓reduceIte, add_zero]
          exact vec_congr φ (by simp)
        · have h' : (2 + idx.1) % 2 ≠ 0 := fun hc ↦ h (hmod.mp hc)
          simp only [Fin.val_cast, Fin.val_natAdd, h, h', ↓reduceIte, add_zero]
          exact vec_congr i (by simp)
      rw [hR, ih]

end ElecVectorHelpers

section WireSorting

/-- Count of `.info` wires in a wire-type list `u`. -/
def numInfo : List WireType → ℕ
  | [] => 0
  | .info :: ws => numInfo ws + 1
  | .elec :: ws => numInfo ws

/-- Count of `.elec` wires in a wire-type list `u`. -/
def numElec : List WireType → ℕ
  | [] => 0
  | .info :: ws => numElec ws
  | .elec :: ws => numElec ws + 1

theorem swap_comp_swap (u v : List WireType) :
    SemEq (.comp (.swap u v) (.swap v u)) (.id (u ++ v)) := by
  ext ⟨x, y⟩
  rw [mem_eval_circ_comp, mem_eval_circ_id]
  constructor
  · rintro ⟨w, h1, h2⟩
    have ⟨h1L, h1R⟩ := mem_eval_circ_swap.mp h1
    have ⟨h2L, h2R⟩ := mem_eval_circ_swap.mp h2
    ext r
    by_cases hr : r.1 < semObj u
    · have h := congrFun (h1L.trans h2R) ⟨r.1, hr⟩
      dsimp only [vecLeft_apply, vecCast_apply] at h
      exact (vec_congr x (by simp)).trans (h.trans (vec_congr y (by simp)))
    · have hr' : r.1 - semObj u < semObj v := by
        have : r.1 < semObj u + semObj v := semObj_append u v ▸ r.2
        omega
      have h := congrFun (h1R.trans h2L) ⟨r.1 - semObj u, hr'⟩
      dsimp only [vecRight_apply, vecCast_apply] at h
      exact (vec_congr x (by simp; omega)).trans (h.trans (vec_congr y (by simp; omega)))
  · rintro rfl
    let w : Fin (semObj (v ++ u)) → RatFunc ℝ :=
      vecCast (semObj_append v u).symm
        (vecAppend (vecRight (vecCast (semObj_append u v) x))
          (vecLeft (vecCast (semObj_append u v) x)))
    refine ⟨w, mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_swap.mpr ⟨?_, ?_⟩⟩
    · ext i; dsimp only [w, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr x (by simp)
    · ext j; dsimp only [w, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr x (by simp)
    · ext j; dsimp only [w, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr x (by simp)
    · ext i; dsimp only [w, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr x (by simp)

/-- Sort an arbitrary wire list `u` into `info^(numInfo u) ++ elec^(numElec u)` using only
`id`, `comp`, `tensor`, and `swap`. -/
def toSortedCirc :
    (u : List WireType) →
      EECirc u (List.replicate (numInfo u) .info ++ List.replicate (numElec u) .elec)
  | [] => .id []
  | .info :: ws =>
      .castHom (by simp) (by simp [numInfo, numElec, List.replicate_succ])
        (.tensor (.id [.info]) (toSortedCirc ws))
  | .elec :: ws =>
      .comp
        (.castHom (by simp) (by simp) (.tensor (.id [.elec]) (toSortedCirc ws)) :
          EECirc (.elec :: ws)
            (([.elec] ++ List.replicate (numInfo ws) .info) ++ List.replicate (numElec ws) .elec))
        (.castHom (by simp) (by simp [numInfo, numElec, List.replicate_succ])
            (.tensor (.swap [.elec] (List.replicate (numInfo ws) .info))
              (.id (List.replicate (numElec ws) .elec))) :
          EECirc
            (([.elec] ++ List.replicate (numInfo ws) .info) ++ List.replicate (numElec ws) .elec)
            (List.replicate (numInfo (.elec :: ws)) .info ++
              List.replicate (numElec (.elec :: ws)) .elec))

/-- Inverse of `toSortedCirc`, restoring the original wire ordering `u`. -/
def fromSortedCirc :
    (u : List WireType) →
      EECirc (List.replicate (numInfo u) .info ++ List.replicate (numElec u) .elec) u
  | [] => .id []
  | .info :: ws =>
      .castHom (by simp [numInfo, numElec, List.replicate_succ]) (by simp)
        (.tensor (.id [.info]) (fromSortedCirc ws))
  | .elec :: ws =>
      .comp
        (.castHom (by simp [numInfo, numElec, List.replicate_succ]) (by simp)
            (.tensor (.swap (List.replicate (numInfo ws) .info) [.elec])
              (.id (List.replicate (numElec ws) .elec))) :
          EECirc
            (List.replicate (numInfo (.elec :: ws)) .info ++
              List.replicate (numElec (.elec :: ws)) .elec)
            (([.elec] ++ List.replicate (numInfo ws) .info) ++ List.replicate (numElec ws) .elec))
        (.castHom (by simp) (by simp) (.tensor (.id [.elec]) (fromSortedCirc ws)) :
          EECirc
            (([.elec] ++ List.replicate (numInfo ws) .info) ++ List.replicate (numElec ws) .elec)
            (.elec :: ws))

theorem isTextbookCircuit_toSortedCirc (u : List WireType) :
    (toSortedCirc u).IsTextbookCircuit := by
  induction u with
  | nil => exact .id _
  | cons w ws ih =>
    cases w with
    | info => exact EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) ih)
    | elec =>
      exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) ih))
        (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.swap _ _) (.id _)))

theorem isTextbookCircuit_fromSortedCirc (u : List WireType) :
    (fromSortedCirc u).IsTextbookCircuit := by
  induction u with
  | nil => exact .id _
  | cons w ws ih =>
    cases w with
    | info => exact EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) ih)
    | elec =>
      exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.swap _ _) (.id _)))
        (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) ih))

theorem toSorted_comp_fromSorted (u : List WireType) :
    SemEq (.comp (toSortedCirc u) (fromSortedCirc u)) (.id u) := by
  induction u with
  | nil =>
    ext ⟨x, y⟩
    rw [mem_eval_circ_comp, mem_eval_circ_id]
    constructor
    · rintro ⟨w, h1, h2⟩
      exact (mem_eval_circ_id.mp h1).trans (mem_eval_circ_id.mp h2)
    · rintro rfl
      exact ⟨x, mem_eval_circ_id.mpr rfl, mem_eval_circ_id.mpr rfl⟩
  | cons w ws ih =>
    cases w with
    | info =>
      ext ⟨x, y⟩
      dsimp only [toSortedCirc, fromSortedCirc]
      rw [mem_eval_circ_comp, mem_eval_circ_id]
      constructor
      · rintro ⟨z, h1, h2⟩
        have h1' := (mem_eval_circ_castHom _ _ _).mp h1
        have h2' := (mem_eval_circ_castHom _ _ _).mp h2
        have ⟨h1L', h1R⟩ := mem_eval_circ_tensor.mp h1'
        have ⟨h2L', h2R⟩ := mem_eval_circ_tensor.mp h2'
        have h1L := mem_eval_circ_id.mp h1L'
        have h2L := mem_eval_circ_id.mp h2L'
        have hcomp : (vecRight (vecCast (semObj_append [.info] ws) x),
            vecRight (vecCast (semObj_append [.info] ws) y)) ∈
            (EECirc.comp (toSortedCirc ws) (fromSortedCirc ws)).eval := by
          rw [mem_eval_circ_comp]
          refine ⟨vecRight (vecCast (semObj_append [.info] _)
              (vecCast (by simp [numInfo, numElec, List.replicate_succ]) z)), ?_, ?_⟩
          · convert h1R using 2
            ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)
          · convert h2R using 2
            ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr y (by simp)
        rw [ih, mem_eval_circ_id] at hcomp
        ext r
        by_cases hr : r.1 < 1
        · have ha := congrFun h1L ⟨0, by decide⟩
          have hb := congrFun h2L ⟨0, by decide⟩
          dsimp only [vecLeft_apply, vecCast_apply] at ha hb
          exact (vec_congr x (by simp only [Fin.val_cast, Fin.val_castAdd]; omega)).trans
            (ha.trans ((vec_congr z (by simp only [Fin.val_cast, Fin.val_castAdd])).trans
              (hb.trans (vec_congr y (by simp only [Fin.val_cast, Fin.val_castAdd]; omega)))))
        · have hr' : r.1 - 1 < semObj ws := by
            have := r.2; change r.1 < 1 + semObj ws at this; omega
          have h := congrFun hcomp ⟨r.1 - 1, hr'⟩
          dsimp only [vecRight_apply, vecCast_apply] at h
          exact (vec_congr x (by simp; omega)).trans (h.trans (vec_congr y (by simp; omega)))
      · rintro rfl
        have hmem : (vecRight (vecCast (semObj_append [.info] ws) x),
            vecRight (vecCast (semObj_append [.info] ws) x)) ∈
            (EECirc.comp (toSortedCirc ws) (fromSortedCirc ws)).eval := by
          rw [ih, mem_eval_circ_id]
        rw [mem_eval_circ_comp] at hmem
        rcases hmem with ⟨zR, hz1, hz2⟩
        let z : Fin (semObj (List.replicate (numInfo (.info :: ws)) .info ++
            List.replicate (numElec (.info :: ws)) .elec)) → RatFunc ℝ :=
          vecCast (by simp [numInfo, numElec, List.replicate_succ])
            (vecAppend (vecLeft (vecCast (semObj_append [.info] ws) x)) zR)
        refine ⟨z, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, ?_⟩),
          (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, ?_⟩)⟩
        · ext i; fin_cases i; dsimp only [z, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr x (by simp)
        · convert hz1 using 2
          · ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)
          · ext j; dsimp only [z, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr zR (by simp)
        · ext i; fin_cases i; dsimp only [z, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr x (by simp)
        · convert hz2 using 2
          · ext j; dsimp only [z, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr zR (by simp)
          · ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)
    | elec =>
      ext ⟨x, y⟩
      dsimp only [toSortedCirc, fromSortedCirc]
      rw [mem_eval_circ_comp, mem_eval_circ_id]
      constructor
      · rintro ⟨w, h12, h34⟩
        rw [mem_eval_circ_comp] at h12 h34
        rcases h12 with ⟨z₁, h1, h2⟩
        rcases h34 with ⟨z₂, h3, h4⟩
        have h1' := (mem_eval_circ_castHom _ _ _).mp h1
        have h2' := (mem_eval_circ_castHom _ _ _).mp h2
        have h3' := (mem_eval_circ_castHom _ _ _).mp h3
        have h4' := (mem_eval_circ_castHom _ _ _).mp h4
        have hz12 : z₁ = z₂ := by
          have ⟨hs2L, hs2R'⟩ := mem_eval_circ_tensor.mp h2'
          have ⟨hs3L, hs3R'⟩ := mem_eval_circ_tensor.mp h3'
          have hs2R := mem_eval_circ_id.mp hs2R'
          have hs3R := mem_eval_circ_id.mp hs3R'
          have hsw : (vecLeft (vecCast (semObj_append _ _) z₁),
              vecLeft (vecCast (semObj_append _ _) z₂)) ∈
              (EECirc.comp (.swap [.elec] (List.replicate (numInfo ws) .info))
                (.swap (List.replicate (numInfo ws) .info) [.elec])).eval := by
            rw [mem_eval_circ_comp]
            refine ⟨vecLeft (vecCast
                (semObj_append (List.replicate (numInfo ws) .info ++ [.elec])
                  (List.replicate (numElec ws) .elec))
                (vecCast (by simp [numInfo, numElec, List.replicate_succ]) w)), ?_, ?_⟩
            · convert hs2L using 2
              ext i; dsimp only [vecLeft_apply, vecCast_apply]; exact vec_congr z₁ (by simp)
            · convert hs3L using 2
              ext i; dsimp only [vecLeft_apply, vecCast_apply]; exact vec_congr z₂ (by simp)
          rw [swap_comp_swap, mem_eval_circ_id] at hsw
          have hR : vecRight (vecCast (semObj_append _ _) z₁) =
              vecRight (vecCast (semObj_append _ _) z₂) := by
            ext j
            have ha := congrFun hs2R j
            have hb := congrFun hs3R j
            dsimp only [vecRight_apply, vecCast_apply] at ha hb ⊢
            exact (vec_congr z₁ (by simp)).trans
              (ha.trans ((vec_congr w (by simp)).trans (hb.trans (vec_congr z₂ (by simp)))))
          ext r
          by_cases hr : r.1 < semObj ([.elec] ++ List.replicate (numInfo ws) .info)
          · have h := congrFun hsw ⟨r.1, hr⟩
            dsimp only [vecLeft_apply, vecCast_apply] at h
            exact (vec_congr z₁ (by simp)).trans (h.trans (vec_congr z₂ (by simp)))
          · have hr' : r.1 - semObj ([.elec] ++ List.replicate (numInfo ws) .info) <
                semObj (List.replicate (numElec ws) .elec) := by
              have : r.1 < semObj ([.elec] ++ List.replicate (numInfo ws) .info) +
                  semObj (List.replicate (numElec ws) .elec) := semObj_append _ _ ▸ r.2
              omega
            have h := congrFun hR ⟨r.1 - semObj ([.elec] ++ List.replicate (numInfo ws) .info), hr'⟩
            dsimp only [vecRight_apply, vecCast_apply] at h
            simp at hr
            exact (vec_congr z₁ (by simp; omega)).trans (h.trans (vec_congr z₂ (by simp; omega)))
        rw [← hz12] at h4'
        have ⟨h1L', h1R⟩ := mem_eval_circ_tensor.mp h1'
        have ⟨h4L', h4R⟩ := mem_eval_circ_tensor.mp h4'
        have h1L := mem_eval_circ_id.mp h1L'
        have h4L := mem_eval_circ_id.mp h4L'
        have hcomp : (vecRight (vecCast (semObj_append [.elec] ws) x),
            vecRight (vecCast (semObj_append [.elec] ws) y)) ∈
            (EECirc.comp (toSortedCirc ws) (fromSortedCirc ws)).eval := by
          rw [mem_eval_circ_comp]
          refine ⟨vecRight (vecCast
              (semObj_append [.elec]
                (List.replicate (numInfo ws) .info ++ List.replicate (numElec ws) .elec))
              (vecCast (by simp) z₁)), ?_, ?_⟩
          · convert h1R using 2
            ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)
          · convert h4R using 2
            ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr y (by simp)
        rw [ih, mem_eval_circ_id] at hcomp
        ext r
        by_cases hr : r.1 < 2
        · have ha := congrFun h1L ⟨r.1, hr⟩
          have hb := congrFun h4L ⟨r.1, hr⟩
          dsimp only [vecLeft_apply, vecCast_apply] at ha hb
          exact (vec_congr x (by simp)).trans
            (ha.trans ((vec_congr z₁ (by simp)).trans (hb.trans (vec_congr y (by simp)))))
        · have hr' : r.1 - 2 < semObj ws := by
            have := r.2; change r.1 < 2 + semObj ws at this; omega
          have h := congrFun hcomp ⟨r.1 - 2, hr'⟩
          dsimp only [vecRight_apply, vecCast_apply] at h
          exact (vec_congr x (by simp; omega)).trans (h.trans (vec_congr y (by simp; omega)))
      · rintro rfl
        have hmem : (vecRight (vecCast (semObj_append [.elec] ws) x),
            vecRight (vecCast (semObj_append [.elec] ws) x)) ∈
            (EECirc.comp (toSortedCirc ws) (fromSortedCirc ws)).eval := by
          rw [ih, mem_eval_circ_id]
        rw [mem_eval_circ_comp] at hmem
        rcases hmem with ⟨zR, hz1, hz2⟩
        let z₁ : Fin (semObj (([.elec] ++ List.replicate (numInfo ws) .info) ++
            List.replicate (numElec ws) .elec)) → RatFunc ℝ :=
          vecCast (by simp)
            (vecAppend (vecLeft (vecCast (semObj_append [.elec] ws) x)) zR)
        let z₁L := vecLeft (vecCast (semObj_append _ _) z₁)
        let z₁R := vecRight (vecCast (semObj_append _ _) z₁)
        have hsw : (z₁L, z₁L) ∈
            (EECirc.comp (.swap [.elec] (List.replicate (numInfo ws) .info))
              (.swap (List.replicate (numInfo ws) .info) [.elec])).eval := by
          rw [swap_comp_swap, mem_eval_circ_id]
        rw [mem_eval_circ_comp] at hsw
        rcases hsw with ⟨wL, hw1, hw2⟩
        let w : Fin (semObj (List.replicate (numInfo (.elec :: ws)) .info ++
            List.replicate (numElec (.elec :: ws)) .elec)) → RatFunc ℝ :=
          vecCast (by simp [numInfo, numElec, List.replicate_succ]; omega) (vecAppend wL z₁R)
        refine ⟨w, mem_eval_circ_comp.mpr ⟨z₁,
            (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_id.mpr ?_, ?_⟩),
            (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
              ⟨?_, mem_eval_circ_id.mpr ?_⟩)⟩,
          mem_eval_circ_comp.mpr ⟨z₁,
            (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
              ⟨?_, mem_eval_circ_id.mpr ?_⟩),
            (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_id.mpr ?_, ?_⟩)⟩⟩
        · ext i; dsimp only [z₁, vecLeft_apply, vecCast_apply]
          have hi : i.1 < 2 := i.2
          rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
          exact vec_congr x (by simp)
        · convert hz1 using 2
          · ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)
          · ext j; dsimp only [z₁, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr zR (by simp)
        · convert hw1 using 2
          · ext i; dsimp only [z₁L, vecLeft_apply, vecCast_apply]; exact vec_congr z₁ (by simp)
          · ext i; dsimp only [w, vecLeft_apply, vecCast_apply]
            have hi : i.1 < numInfo ws + 2 := by simpa using i.2
            rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
            exact vec_congr wL (by simp)
        · ext j; dsimp only [w, z₁R, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact vec_congr z₁ (by simp)
        · convert hw2 using 2
          · ext i; dsimp only [w, vecLeft_apply, vecCast_apply]
            have hi : i.1 < numInfo ws + 2 := by simpa using i.2
            rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
            exact vec_congr wL (by simp)
          · ext i; dsimp only [z₁L, vecLeft_apply, vecCast_apply]; exact vec_congr z₁ (by simp)
        · ext j; dsimp only [w, z₁R, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact vec_congr z₁ (by simp)
        · ext i; dsimp only [z₁, vecLeft_apply, vecCast_apply]
          have hi : i.1 < 2 := i.2
          rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
          exact vec_congr x (by simp)
        · convert hz2 using 2
          · ext j; dsimp only [z₁, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr zR (by simp)
          · ext j; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)

end WireSorting

section PortHarnesses

/-- Output electrical port harness (`Appendix A.4`, `main.tex:1209-1212`): given `p` voltage-offset
information inputs `Δψ` and a reference electrical wire `(φ_ref, I_out)`, fans out `p` output
electrical ports `(φ_ref + Δψ_s, j_s)` and reports their currents `j_s` on `p` info outputs,
enforcing `I_out = ∑ j_s`. -/
def outPortHarness : (p : ℕ) →
    EECirc (List.replicate p .info ++ [.elec])
      (List.replicate p .info ++ List.replicate p .elec)
  | 0 => .castHom (by simp) (by simp) .circcounit
  | p + 1 =>
      .comp
        (.castHom (by simp) (by simp [List.replicate_succ])
            (.tensor (.id (List.replicate (p + 1) .info)) .junction) :
          EECirc (List.replicate (p + 1) .info ++ [.elec])
            ([.info] ++ ((List.replicate p .info ++ [.elec]) ++ [.elec])))
        (.comp
          (.castHom (by simp) (by simp)
              (.tensor (.id [.info])
                (.tensor (.swap (List.replicate p .info) [.elec]) (.id [.elec]))) :
            EECirc ([.info] ++ ((List.replicate p .info ++ [.elec]) ++ [.elec]))
              ([.info, .elec] ++ (List.replicate p .info ++ [.elec])))
          (.comp
            (.tensor (.comp .cvsource .ampmeter) (outPortHarness p))
            (.castHom (by simp) (by simp [List.replicate_succ])
                (.tensor (.id [.info])
                  (.tensor (.swap [.elec] (List.replicate p .info))
                    (.id (List.replicate p .elec)))) :
              EECirc ([.info, .elec] ++ (List.replicate p .info ++ List.replicate p .elec))
                (List.replicate (p + 1) .info ++ List.replicate (p + 1) .elec))))

theorem isTextbookCircuit_outPortHarness (p : ℕ) : (outPortHarness p).IsTextbookCircuit := by
  induction p with
  | zero => exact EECirc.isTextbookCircuit_castHom _ _ .circcounit
  | succ p ih =>
    dsimp only [outPortHarness]
    exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) .junction))
      (.comp (EECirc.isTextbookCircuit_castHom _ _
          (.tensor (.id _) (.tensor (.swap _ _) (.id _))))
        (.comp (.tensor (.comp .cvsource .ampmeter) ih)
          (EECirc.isTextbookCircuit_castHom _ _
            (.tensor (.id _) (.tensor (.swap _ _) (.id _))))))

theorem mem_eval_outPortHarness (p : ℕ)
    {x : Fin (semObj (List.replicate p .info ++ [.elec])) → RatFunc ℝ}
    {y : Fin (semObj (List.replicate p .info ++ List.replicate p .elec)) → RatFunc ℝ} :
    (x, y) ∈ (outPortHarness p).eval ↔
      let Δψ : Fin p → RatFunc ℝ :=
        vecCast (semObj_replicate_info p) (vecLeft (vecCast (semObj_append _ _) x))
      let ref : Fin 2 → RatFunc ℝ := vecRight (vecCast (semObj_append _ _) x)
      let j : Fin p → RatFunc ℝ :=
        vecCast (semObj_replicate_info p) (vecLeft (vecCast (semObj_append _ _) y))
      let out : Fin (2 * p) → RatFunc ℝ :=
        vecCast (semObj_replicate_elec p) (vecRight (vecCast (semObj_append _ _) y))
      ref 1 = ∑ s : Fin p, j s ∧
        ∀ s : Fin p, elecVolt out s = ref 0 + Δψ s ∧ elecCurr out s = j s := by
  induction p with
  | zero =>
    dsimp only [outPortHarness]
    rw [mem_eval_circ_castHom, mem_eval_circcounit]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, IsEmpty.forall_iff, and_true]
    constructor <;> (intro h; exact (vec_congr x (by simp)).trans h)
  | succ p ih =>
    dsimp only [outPortHarness]
    constructor
    · intro h
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, h1, h⟩
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, h2, h⟩
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₃, h3, h4⟩
      rw [mem_eval_circ_castHom] at h1 h2 h4
      have ⟨h1id', hj'⟩ := mem_eval_circ_tensor.mp h1
      have h1id := mem_eval_circ_id.mp h1id'
      have ⟨hj0, hj2, hji⟩ := mem_eval_junction.mp hj'
      have ⟨h2id', h2mid⟩ := mem_eval_circ_tensor.mp h2
      have h2id := mem_eval_circ_id.mp h2id'
      have ⟨h2sw', h2R'⟩ := mem_eval_circ_tensor.mp h2mid
      have ⟨h2swL, h2swR⟩ := mem_eval_circ_swap.mp h2sw'
      have h2R := mem_eval_circ_id.mp h2R'
      have ⟨hhead, htail⟩ := mem_eval_circ_tensor.mp h3
      rw [mem_eval_circ_comp] at hhead
      rcases hhead with ⟨z0, hcv', ha'⟩
      have ⟨hcv_i, hcv_v⟩ := mem_eval_cvsource.mp hcv'
      have ⟨ha_i, ha_o, ha_p⟩ := mem_eval_ampmeter.mp ha'
      have ⟨htail_sum, htail_all⟩ := ih.mp htail
      have ⟨h4id', h4mid⟩ := mem_eval_circ_tensor.mp h4
      have h4id := mem_eval_circ_id.mp h4id'
      have ⟨h4sw', h4R'⟩ := mem_eval_circ_tensor.mp h4mid
      have ⟨h4swL, h4swR⟩ := mem_eval_circ_swap.mp h4sw'
      have h4R := mem_eval_circ_id.mp h4R'
      have h_ref0 : vecRight (vecCast (semObj_append _ _) x) 0 =
          vecLeft (vecCast (semObj_append _ _) w₂) 1 := by
        have a := congrFun h2swR 0
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a hj0 ⊢
        exact (vec_congr x (by simp)).trans
          (hj0.symm.trans ((vec_congr w₁ (by simp; omega)).trans
            (a.trans (vec_congr w₂ (by simp)))))
      have h_ref0_tail : vecRight (vecCast (semObj_append _ _) x) 0 =
          vecRight (vecCast (semObj_append _ _) (vecRight (vecCast (semObj_append _ _) w₂))) 0 := by
        have a := congrFun h2R 0
        dsimp only [vecRight_apply, vecCast_apply] at a hj2 ⊢
        exact (vec_congr x (by simp)).trans
          (hj2.symm.trans ((vec_congr w₁ (by simp; omega)).trans
            (a.trans (vec_congr w₂ (by simp; omega)))))
      have h_j0 : vecCast (semObj_replicate_info (p + 1))
            (vecLeft (vecCast (semObj_append _ _) y)) 0 =
          vecLeft (vecCast (semObj_append _ _) w₂) 2 := by
        have a := (congrFun h4id 0).symm
        dsimp only [vecLeft_apply, vecCast_apply] at a ha_o hcv_i ⊢
        exact (vec_congr y (by simp)).trans (a.trans ((vec_congr w₃ (by simp)).trans
          (ha_o.trans hcv_i.symm)))
      have h_jtail : ∀ s : Fin p,
          vecCast (semObj_replicate_info (p + 1)) (vecLeft (vecCast (semObj_append _ _) y)) s.succ =
            vecCast (semObj_replicate_info p)
              (vecLeft (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₃)))) s := by
        intro s
        have a := (congrFun h4swR (Fin.cast (semObj_replicate_info p).symm s)).symm
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
        exact (vec_congr y (by simp; omega)).trans (a.trans (vec_congr w₃ (by simp; omega)))
      have h_sum : vecRight (vecCast (semObj_append _ _) x) 1 =
          ∑ s : Fin (p + 1), vecCast (semObj_replicate_info (p + 1))
            (vecLeft (vecCast (semObj_append _ _) y)) s := by
        rw [Fin.sum_univ_succ, h_j0]
        have htail_eq : (∑ s : Fin p,
            vecCast (semObj_replicate_info (p + 1))
              (vecLeft (vecCast (semObj_append _ _) y)) s.succ) =
            vecRight (vecCast (semObj_append _ _)
              (vecRight (vecCast (semObj_append _ _) w₂))) 1 := by
          rw [htail_sum]
          exact Finset.sum_congr rfl fun s _ ↦ h_jtail s
        rw [htail_eq]
        have ha : vecRight (vecCast (semObj_append (List.replicate (p + 1) .info) [.elec, .elec])
              (vecCast (by simp [List.replicate_succ]) w₁)) 1 =
            vecLeft (vecCast (semObj_append _ _) w₂) 2 := by
          have h := congrFun h2swR 1
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h ⊢
          exact (vec_congr w₁ (by simp; omega)).trans (h.trans (vec_congr w₂ (by simp)))
        have hb : vecRight (vecCast (semObj_append (List.replicate (p + 1) .info) [.elec, .elec])
              (vecCast (by simp [List.replicate_succ]) w₁)) 3 =
            vecRight (vecCast (semObj_append _ _)
              (vecRight (vecCast (semObj_append _ _) w₂))) 1 := by
          have h := congrFun h2R 1
          dsimp only [vecRight_apply, vecCast_apply] at h ⊢
          exact (vec_congr w₁ (by simp; omega)).trans (h.trans (vec_congr w₂ (by simp; omega)))
        rw [← ha, ← hb]
        exact (vec_congr x (by simp)).trans hji
      refine ⟨h_sum, fun s ↦ Fin.cases ?_ (fun s' ↦ ?_) s⟩
      · constructor
        · have hphi0 : elecVolt (vecCast (semObj_replicate_elec (p + 1))
              (vecRight (vecCast (semObj_append _ _) y))) 0 =
              vecLeft (vecCast (semObj_append _ _) w₃) 1 := by
            have a := (congrFun h4swL 0).symm
            dsimp only [elecVolt, vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
            exact (vec_congr y (by simp; omega)).trans (a.trans (vec_congr w₃ (by simp)))
          have hΔ0 : vecLeft (vecCast (semObj_append _ _) w₂) 0 =
              vecCast (semObj_replicate_info (p + 1))
                (vecLeft (vecCast (semObj_append _ _) x)) 0 := by
            have a := (congrFun h2id 0).symm
            have b := (congrFun h1id ⟨0, by simp⟩).symm
            dsimp only [vecLeft_apply, vecCast_apply] at a b ⊢
            exact (vec_congr w₂ (by simp)).trans (a.trans ((vec_congr w₁ (by simp)).trans
              (b.trans (vec_congr x (by simp)))))
          rw [hphi0, ha_p, h_ref0, ← hΔ0]
          linear_combination hcv_v
        · have hi0 : elecCurr (vecCast (semObj_replicate_elec (p + 1))
              (vecRight (vecCast (semObj_append _ _) y))) 0 =
              vecLeft (vecCast (semObj_append _ _) w₃) 2 := by
            have a := (congrFun h4swL 1).symm
            dsimp only [elecCurr, vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
            have hmod : 1 % (2 * (p + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
            exact (vec_congr y (by simp [hmod]; omega)).trans (a.trans (vec_congr w₃ (by simp)))
          rw [hi0, h_j0, ← ha_i, ← hcv_i]
      · have hs' := htail_all s'
        have hΔs : vecCast (semObj_replicate_info p)
              (vecLeft (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₂)))) s' =
            vecCast (semObj_replicate_info (p + 1))
              (vecLeft (vecCast (semObj_append _ _) x)) s'.succ := by
          have a := (congrFun h2swL (Fin.cast (semObj_replicate_info p).symm s')).symm
          have b := (congrFun h1id ⟨1 + s'.1, by simp; omega⟩).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a b ⊢
          exact (vec_congr w₂ (by simp; omega)).trans (a.trans ((vec_congr w₁ (by simp)).trans
            (b.trans (vec_congr x (by simp; omega)))))
        constructor
        · have hphis : elecVolt (vecCast (semObj_replicate_elec (p + 1))
              (vecRight (vecCast (semObj_append _ _) y))) s'.succ =
              elecVolt (vecCast (semObj_replicate_elec p)
                (vecRight (vecCast (semObj_append _ _)
                  (vecRight (vecCast (semObj_append _ _) w₃))))) s' := by
            have a := (congrFun h4R ⟨2 * s'.1, by simp⟩).symm
            dsimp only [elecVolt, vecRight_apply, vecCast_apply] at a ⊢
            exact (vec_congr y (by simp; omega)).trans (a.trans (vec_congr w₃ (by simp; omega)))
          rw [hphis, hs'.1, ← h_ref0_tail, hΔs]
        · have his : elecCurr (vecCast (semObj_replicate_elec (p + 1))
              (vecRight (vecCast (semObj_append _ _) y))) s'.succ =
              elecCurr (vecCast (semObj_replicate_elec p)
                (vecRight (vecCast (semObj_append _ _)
                  (vecRight (vecCast (semObj_append _ _) w₃))))) s' := by
            have a := (congrFun h4R ⟨2 * s'.1 + 1, by simp; omega⟩).symm
            dsimp only [elecCurr, vecRight_apply, vecCast_apply] at a ⊢
            exact (vec_congr y (by simp; omega)).trans (a.trans (vec_congr w₃ (by simp; omega)))
          rw [his, hs'.2, ← h_jtail s']
    · rintro ⟨hsum, hall⟩
      let Δψ : Fin (p + 1) → RatFunc ℝ :=
        vecCast (semObj_replicate_info (p + 1)) (vecLeft (vecCast (semObj_append _ _) x))
      let ref : Fin 2 → RatFunc ℝ := vecRight (vecCast (semObj_append _ _) x)
      let j : Fin (p + 1) → RatFunc ℝ :=
        vecCast (semObj_replicate_info (p + 1)) (vecLeft (vecCast (semObj_append _ _) y))
      let out : Fin (2 * (p + 1)) → RatFunc ℝ :=
        vecCast (semObj_replicate_elec (p + 1)) (vecRight (vecCast (semObj_append _ _) y))
      let Δψ_tail : Fin p → RatFunc ℝ := fun s ↦ Δψ s.succ
      let j_tail : Fin p → RatFunc ℝ := fun s ↦ j s.succ
      let out_tail : Fin (2 * p) → RatFunc ℝ :=
        elecPack (fun s ↦ elecVolt out s.succ) (fun s ↦ elecCurr out s.succ)
      let I_tail : RatFunc ℝ := ∑ s : Fin p, j_tail s
      let w₁ : Fin (semObj ([.info] ++ ((List.replicate p .info ++ [.elec]) ++ [.elec]))) →
          RatFunc ℝ :=
        vecCast (by simp; omega)
          (vecAppend Δψ ![ref 0, j 0, ref 0, I_tail])
      let w₂ : Fin (semObj ([.info, .elec] ++ (List.replicate p .info ++ [.elec]))) →
          RatFunc ℝ :=
        vecCast (by simp; omega)
          (vecAppend ![Δψ 0, ref 0, j 0] (vecAppend Δψ_tail (vec2 (ref 0) I_tail)))
      let w₃ : Fin (semObj ([.info, .elec] ++
          (List.replicate p .info ++ List.replicate p .elec))) → RatFunc ℝ :=
        vecCast (by simp; omega)
          (vecAppend ![j 0, ref 0 + Δψ 0, j 0] (vecAppend j_tail out_tail))
      refine mem_eval_circ_comp.mpr ⟨w₁,
        (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
          ⟨mem_eval_circ_id.mpr ?_, mem_eval_junction.mpr ⟨?_, ?_, ?_⟩⟩),
        mem_eval_circ_comp.mpr ⟨w₂,
          (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩),
        mem_eval_circ_comp.mpr ⟨w₃,
          mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_comp.mpr ⟨![ref 0 + Δψ 0, j 0],
                mem_eval_cvsource.mpr ⟨?_, ?_⟩, mem_eval_ampmeter.mpr ⟨?_, ?_, ?_⟩⟩,
              ih.mpr ⟨?_, ?_⟩⟩,
          (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩)⟩⟩⟩
      · ext r; dsimp only [w₁, Δψ, vecLeft_apply, vecCast_apply]
        have hr : r.1 < p + 1 := by simpa [semObj_replicate_info] using r.2
        rw [vecAppend_apply_lt _ _ _ (by simp [hr])]
        exact vec_congr x (by simp)
      · dsimp only [w₁, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 0) (by simp)).trans
          (vec_congr x (by simp))
      · dsimp only [w₁, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 2) (by simp)).trans
          (vec_congr x (by simp))
      · dsimp only [w₁, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        refine ((vec_congr x (by simp)).trans (hsum.trans (Fin.sum_univ_succ _))).trans ?_
        exact congrArg₂ (· + ·)
          (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 1) (by simp)).symm
          (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 3) (by simp)).symm
      · ext r; fin_cases r; dsimp only [w₁, w₂, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
      · ext r; dsimp only [w₁, w₂, Δψ_tail, vecLeft_apply, vecRight_apply, vecCast_apply]
        have hr : r.1 < p := by simpa [semObj_replicate_info] using r.2
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_ge _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp; omega)]
        exact vec_congr Δψ (by simp; omega)
      · ext r; fin_cases r
        · dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
          exact (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 0) (by simp; omega)).trans
            (vec_congr ![Δψ 0, ref 0, j 0] (j := 1) (by simp)).symm
        · dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
          exact (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 1) (by simp)).trans
            (vec_congr ![Δψ 0, ref 0, j 0] (j := 2) (by simp)).symm
      · ext r; fin_cases r
        · dsimp only [w₁, w₂, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega),
            vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 2) (by simp; omega)).trans
            (vec_congr (vec2 (ref 0) I_tail) (j := 0) (by simp; omega)).symm
        · dsimp only [w₁, w₂, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega),
            vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact (vec_congr ![ref 0, j 0, ref 0, I_tail] (j := 3) (by simp; omega)).trans
            (vec_congr (vec2 (ref 0) I_tail) (j := 1) (by simp; omega)).symm
      · dsimp only [w₂, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
      · dsimp only [w₂, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
        change (ref 0 + Δψ 0) - ref 0 = Δψ 0; ring
      · dsimp only [w₃, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
      · dsimp only [w₃, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
      · dsimp only [w₃, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]; rfl
      · dsimp only [w₂, w₃, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr (vec2 (ref 0) I_tail) (j := 1) (by simp)).trans ?_
        change ∑ s : Fin p, j_tail s = _
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr j (by simp)
      · intro s
        have hs := hall s.succ
        constructor
        · dsimp only [w₂, w₃, elecVolt, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp),
            vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp),
            vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
          refine (vec_congr out_tail (j := ⟨2 * s.1, by omega⟩) (by simp)).trans ?_
          refine (elecVolt_elecPack _ _ s).trans (hs.1.trans ?_)
          exact congrArg₂ (· + ·)
            (vec_congr (vec2 (ref 0) I_tail) (j := 0) (by simp)).symm
            (vec_congr Δψ_tail (j := s) (by simp)).symm
        · dsimp only [w₃, elecCurr, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp),
            vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
          refine (vec_congr out_tail (j := ⟨2 * s.1 + 1, by omega⟩) (by simp)).trans ?_
          exact (elecCurr_elecPack _ _ s).trans
            (hs.2.trans (vec_congr j_tail (j := s) (by simp)).symm)
      · ext r; fin_cases r; dsimp only [w₃, j, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr y (by simp)
      · ext r; fin_cases r
        · dsimp only [w₃, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          have h0 := (hall 0).1
          dsimp only [elecVolt, out, ref, Δψ, vecLeft_apply, vecRight_apply, vecCast_apply] at h0
          exact h0.symm.trans (vec_congr y (by simp; omega))
        · dsimp only [w₃, j, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          have h0 := (hall 0).2
          dsimp only [elecCurr, out, j, vecLeft_apply, vecRight_apply, vecCast_apply] at h0
          have hmod : 1 % (2 * (p + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
          exact h0.symm.trans (vec_congr y (by simp [hmod]; omega))
      · ext r; dsimp only [w₃, j_tail, j, vecLeft_apply, vecRight_apply, vecCast_apply]
        have hr : r.1 < p := by simpa [semObj_replicate_info] using r.2
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp; omega)]
        exact vec_congr y (by simp; omega)
      · ext r; dsimp only [w₃, vecRight_apply, vecCast_apply]
        have hr : r.1 < 2 * p := by simpa [semObj_replicate_elec] using r.2
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega)]
        refine (vec_congr out_tail (j := ⟨r.1, hr⟩) (by simp; omega)).trans ?_
        dsimp only [out_tail, out, elecPack, elecVolt, elecCurr, vecRight_apply, vecCast_apply]
        split_ifs with h <;> exact vec_congr y (by simp [semObj_replicate_info]; omega)

/-- Input electrical port harness (`Appendix A.4`, `main.tex:1209-1212`): given `o'` voltage-offset
inputs `Δφ`, a reference electrical wire `(φ_ref, i_ref)`, and `o'` additional electrical inputs
`(φ_r, i_r)`, measures the currents `i_r` onto `o'` info outputs and merges all electrical wires
into `(φ_ref, i_ref + ∑ i_r)`, enforcing `φ_r + Δφ_r = φ_ref`. -/
def inPortHarness : (o' : ℕ) →
    EECirc (List.replicate o' .info ++ [.elec] ++ List.replicate o' .elec)
      (List.replicate o' .info ++ [.elec])
  | 0 => .castHom (by simp) (by simp) (.id [.elec])
  | o' + 1 =>
      .comp
        (.castHom rfl (by simp [List.replicate_succ])
            (.id (List.replicate (o' + 1) .info ++ [.elec] ++ List.replicate (o' + 1) .elec)) :
          EECirc (List.replicate (o' + 1) .info ++ [.elec] ++ List.replicate (o' + 1) .elec)
            ([.info] ++ (((List.replicate o' .info ++ [.elec]) ++ [.elec]) ++
              List.replicate o' .elec)))
        (.comp
          (.castHom (by simp) (by simp)
              (.tensor (.id [.info])
                (.tensor (.swap (List.replicate o' .info ++ [.elec]) [.elec])
                  (.id (List.replicate o' .elec)))) :
            EECirc
              ([.info] ++ (((List.replicate o' .info ++ [.elec]) ++ [.elec]) ++
                List.replicate o' .elec))
              ([.info, .elec] ++ (List.replicate o' .info ++ [.elec] ++ List.replicate o' .elec)))
          (.comp
            (.tensor
              (.comp (.tensor (.id [.info]) .ampmeter)
                (.comp (.castHom (by simp) (by simp)
                    (.tensor (.swap [.info] [.info]) (.id [.elec])))
                  (.tensor (.id [.info]) .cvsource)))
              (inPortHarness o'))
            (.comp
              (.castHom (by simp) (by simp [List.replicate_succ])
                  (.tensor (.id [.info])
                    (.tensor (.swap [.elec] (List.replicate o' .info)) (.id [.elec]))) :
                EECirc ([.info, .elec] ++ (List.replicate o' .info ++ [.elec]))
                  (List.replicate (o' + 1) .info ++ [.elec, .elec]))
              (.tensor (.id (List.replicate (o' + 1) .info)) .cojunction))))

theorem isTextbookCircuit_inPortHarness (o' : ℕ) : (inPortHarness o').IsTextbookCircuit := by
  induction o' with
  | zero => exact EECirc.isTextbookCircuit_castHom _ _ (.id _)
  | succ o' ih =>
    dsimp only [inPortHarness]
    have hhead : (EECirc.comp (.tensor (.id [.info]) .ampmeter)
        (.comp (.castHom (by simp) (by simp) (.tensor (.swap [.info] [.info]) (.id [.elec])))
          (.tensor (.id [.info]) .cvsource))).IsTextbookCircuit :=
      .comp (.tensor (.id _) .ampmeter)
        (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.swap _ _) (.id _)))
          (.tensor (.id _) .cvsource))
    exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.id _))
      (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) (.tensor (.swap _ _) (.id _))))
        (.comp (.tensor hhead ih)
          (.comp (EECirc.isTextbookCircuit_castHom _ _
              (.tensor (.id _) (.tensor (.swap _ _) (.id _))))
            (.tensor (.id _) .cojunction))))

private theorem mem_eval_headMeas {u v : Fin 3 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.comp (.tensor (.id [.info]) .ampmeter)
        (.comp (.castHom (by simp) (by simp) (.tensor (.swap [.info] [.info]) (.id [.elec])))
          (.tensor (.id [.info]) .cvsource))).eval ↔
      v 0 = u 2 ∧ v 1 = u 1 + u 0 ∧ v 2 = u 2 := by
  constructor
  · intro h
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, h1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, h2, h3⟩
    change Fin 4 → RatFunc ℝ at w₁ w₂
    rw [mem_eval_circ_castHom] at h2
    have ⟨h1L', hA'⟩ := mem_eval_circ_tensor.mp h1
    have h1L := mem_eval_circ_id.mp h1L'
    have ⟨hA_i, hA_o, hA_p⟩ := mem_eval_ampmeter.mp hA'
    have ⟨hsw', h2R'⟩ := mem_eval_circ_tensor.mp h2
    have ⟨hswL, hswR⟩ := mem_eval_circ_swap.mp hsw'
    have h2R := mem_eval_circ_id.mp h2R'
    have ⟨h3L', hcv'⟩ := mem_eval_circ_tensor.mp h3
    have h3L := mem_eval_circ_id.mp h3L'
    have ⟨hcv_i, hcv_v⟩ := mem_eval_cvsource.mp hcv'
    have hv0 : v 0 = u 2 := (congrFun h3L 0).symm.trans ((congrFun hswR 0).symm.trans hA_o)
    have hw2_1 : w₂ 1 = u 0 := (congrFun hswL 0).symm.trans (congrFun h1L 0).symm
    have hw2_2 : w₂ 2 = u 1 := (congrFun h2R 0).symm.trans hA_p
    have hw2_3 : w₂ 3 = u 2 := (congrFun h2R 1).symm.trans hA_i.symm
    have hv1 : v 1 = u 1 + u 0 := by
      have h : v 1 - w₂ 2 = w₂ 1 := hcv_v
      rw [hw2_2, hw2_1] at h; linear_combination h
    exact ⟨hv0, hv1, hcv_i.symm.trans hw2_3⟩
  · rintro ⟨hv0, hv1, hv2⟩
    let w₁ : Fin 4 → RatFunc ℝ := ![u 0, u 2, u 1, u 2]
    let w₂ : Fin 4 → RatFunc ℝ := ![u 2, u 0, u 1, u 2]
    refine mem_eval_circ_comp.mpr ⟨w₁, mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
          mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩,
      mem_eval_circ_comp.mpr ⟨w₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_swap.mpr ⟨by ext r; fin_cases r; rfl, by ext r; fin_cases r; rfl⟩,
          mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩),
      mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; exact hv0.symm),
          mem_eval_cvsource.mpr ⟨hv2.symm, by change v 1 - u 1 = u 0; rw [hv1]; ring⟩⟩⟩⟩

theorem mem_eval_inPortHarness (o' : ℕ)
    {x : Fin (semObj (List.replicate o' .info ++ [.elec] ++ List.replicate o' .elec)) → RatFunc ℝ}
    {y : Fin (semObj (List.replicate o' .info ++ [.elec])) → RatFunc ℝ} :
    (x, y) ∈ (inPortHarness o').eval ↔
      let xL := vecLeft (vecCast (semObj_append (List.replicate o' .info ++ [.elec]) _) x)
      let Δφ : Fin o' → RatFunc ℝ :=
        vecCast (semObj_replicate_info o') (vecLeft (vecCast (semObj_append _ _) xL))
      let ref : Fin 2 → RatFunc ℝ := vecRight (vecCast (semObj_append _ _) xL)
      let in_e : Fin (2 * o') → RatFunc ℝ :=
        vecCast (semObj_replicate_elec o')
          (vecRight (vecCast (semObj_append (List.replicate o' .info ++ [.elec]) _) x))
      let im : Fin o' → RatFunc ℝ :=
        vecCast (semObj_replicate_info o') (vecLeft (vecCast (semObj_append _ _) y))
      let ref_out : Fin 2 → RatFunc ℝ := vecRight (vecCast (semObj_append _ _) y)
      ref_out 0 = ref 0 ∧
        ref_out 1 = ref 1 + ∑ r : Fin o', im r ∧
        ∀ r : Fin o', elecVolt in_e r + Δφ r = ref 0 ∧ elecCurr in_e r = im r := by
  induction o' with
  | zero =>
    dsimp only [inPortHarness]
    rw [mem_eval_circ_castHom, mem_eval_circ_id]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h0 h1 ⊢
      exact ⟨(vec_congr y (by simp)).trans (h0.symm.trans (vec_congr x (by simp))),
        (vec_congr y (by simp)).trans (h1.symm.trans (vec_congr x (by simp)))⟩
    · rintro ⟨h0, h1⟩
      ext r; fin_cases r
      · dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h0 ⊢
        exact (vec_congr x (by simp)).trans (h0.symm.trans (vec_congr y (by simp)))
      · dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h1 ⊢
        exact (vec_congr x (by simp)).trans (h1.symm.trans (vec_congr y (by simp)))
  | succ o' ih =>
    dsimp only [inPortHarness]
    constructor
    · intro h
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, h1, h⟩
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, h2, h⟩
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₃, h3, h⟩
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₄, h4, h5⟩
      rw [mem_eval_circ_castHom] at h1 h2 h4
      have hw1 : w₁ = vecCast (by simp [List.replicate_succ]) x := by
        have h := mem_eval_circ_id.mp h1
        ext r
        have hr := congrFun h (Fin.cast (by simp [List.replicate_succ]) r)
        dsimp only [vecCast_apply] at hr ⊢
        exact (vec_congr w₁ (by simp)).trans (hr.symm.trans (vec_congr x (by simp)))
      have ⟨h2id', h2mid⟩ := mem_eval_circ_tensor.mp h2
      have h2id := mem_eval_circ_id.mp h2id'
      have ⟨h2sw', h2R'⟩ := mem_eval_circ_tensor.mp h2mid
      have ⟨h2swL, h2swR⟩ := mem_eval_circ_swap.mp h2sw'
      have h2R := mem_eval_circ_id.mp h2R'
      have ⟨hhead', htail'⟩ := mem_eval_circ_tensor.mp h3
      have ⟨hh0, hh1, hh2⟩ := mem_eval_headMeas.mp hhead'
      have ⟨ht_p, ht_i, ht_all⟩ := ih.mp htail'
      have ⟨h4id', h4mid⟩ := mem_eval_circ_tensor.mp h4
      have h4id := mem_eval_circ_id.mp h4id'
      have ⟨h4sw', h4R'⟩ := mem_eval_circ_tensor.mp h4mid
      have ⟨h4swL, h4swR⟩ := mem_eval_circ_swap.mp h4sw'
      have h4R := mem_eval_circ_id.mp h4R'
      have ⟨h5id', hcoj'⟩ := mem_eval_circ_tensor.mp h5
      have h5id := mem_eval_circ_id.mp h5id'
      have ⟨hc0, hc2, hci⟩ := mem_eval_cojunction.mp hcoj'
      have h_ref0 : vecRight (vecCast (semObj_append _ _)
            (vecLeft (vecCast (semObj_append _ _) x))) 0 =
          vecRight (vecCast (semObj_append _ _)
            (vecLeft (vecCast (semObj_append _ _)
              (vecRight (vecCast (semObj_append _ _) w₂))))) 0 := by
        have a := congrFun h2swL ⟨o', by simp⟩
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
        rw [hw1] at a
        exact (vec_congr x (by simp; omega)).trans (a.trans (vec_congr w₂ (by simp; omega)))
      have h_ref1 : vecRight (vecCast (semObj_append _ _)
            (vecLeft (vecCast (semObj_append _ _) x))) 1 =
          vecRight (vecCast (semObj_append _ _)
            (vecLeft (vecCast (semObj_append _ _)
              (vecRight (vecCast (semObj_append _ _) w₂))))) 1 := by
        have a := congrFun h2swL ⟨o' + 1, by simp⟩
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
        rw [hw1] at a
        exact (vec_congr x (by simp; omega)).trans (a.trans (vec_congr w₂ (by simp; omega)))
      have h_out0 : vecRight (vecCast (semObj_append _ _) y) 0 =
          vecRight (vecCast (semObj_append _ _)
            (vecLeft (vecCast (semObj_append _ _) x))) 0 := by
        have a := (congrFun h4R 0).symm
        dsimp only [vecRight_apply, vecCast_apply] at a hc2 ht_p ⊢
        exact hc2.symm.trans ((vec_congr w₄ (by simp; omega)).trans
          (a.trans ((vec_congr w₃ (by simp; omega)).trans (ht_p.trans h_ref0.symm))))
      have h_im0 : vecCast (semObj_replicate_info (o' + 1))
            (vecLeft (vecCast (semObj_append _ _) y)) 0 =
          vecLeft (vecCast (semObj_append [.info, .elec]
            (List.replicate o' .info ++ [.elec])) w₃) 0 := by
        have a := (congrFun h5id ⟨0, by simp⟩).symm
        have b := (congrFun h4id 0).symm
        dsimp only [vecLeft_apply, vecCast_apply] at a b ⊢
        exact (vec_congr y (by simp)).trans (a.trans ((vec_congr w₄ (by simp)).trans
          (b.trans (vec_congr w₃ (by simp)))))
      have h_imtail : ∀ r : Fin o',
          vecCast (semObj_replicate_info (o' + 1))
              (vecLeft (vecCast (semObj_append _ _) y)) r.succ =
            vecCast (semObj_replicate_info o')
              (vecLeft (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₃)))) r := by
        intro r
        have a := (congrFun h5id ⟨1 + r.1, by simp; omega⟩).symm
        have b := (congrFun h4swR (Fin.cast (semObj_replicate_info o').symm r)).symm
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a b ⊢
        exact (vec_congr y (by simp; omega)).trans (a.trans ((vec_congr w₄ (by simp)).trans
          (b.trans (vec_congr w₃ (by simp; omega)))))
      have h_out1 : vecRight (vecCast (semObj_append _ _) y) 1 =
          vecRight (vecCast (semObj_append _ _)
              (vecLeft (vecCast (semObj_append _ _) x))) 1 +
            ∑ r : Fin (o' + 1), vecCast (semObj_replicate_info (o' + 1))
              (vecLeft (vecCast (semObj_append _ _) y)) r := by
        rw [Fin.sum_univ_succ, h_im0]
        have hsum_t : (∑ r : Fin o', vecCast (semObj_replicate_info (o' + 1))
            (vecLeft (vecCast (semObj_append _ _) y)) r.succ) =
            ∑ r : Fin o', vecCast (semObj_replicate_info o')
              (vecLeft (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₃)))) r :=
          Finset.sum_congr rfl fun r _ ↦ h_imtail r
        rw [hsum_t]
        have hw4_1 : vecRight (vecCast (semObj_append _ _) w₄) 1 =
            vecLeft (vecCast (semObj_append [.info, .elec]
              (List.replicate o' .info ++ [.elec])) w₃) 0 := by
          have a := (congrFun h4swL 1).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a hh0 hh2 ⊢
          exact (vec_congr w₄ (by simp; omega)).trans
            (a.trans ((vec_congr w₃ (by simp)).trans (hh2.trans hh0.symm)))
        have hw4_3 : vecRight (vecCast (semObj_append _ _) w₄) 3 =
            vecRight (vecCast (semObj_append _ _)
              (vecRight (vecCast (semObj_append _ _) w₃))) 1 := by
          have a := (congrFun h4R 1).symm
          dsimp only [vecRight_apply, vecCast_apply] at a ⊢
          exact (vec_congr w₄ (by simp; omega)).trans (a.trans (vec_congr w₃ (by simp; omega)))
        rw [hci, hw4_1, hw4_3, ht_i, ← h_ref1]
        ring
      refine ⟨h_out0, h_out1, fun r ↦ Fin.cases ?_ (fun r' ↦ ?_) r⟩
      · have h_in0_p : vecLeft (vecCast (semObj_append _ _) w₂) 1 =
            elecVolt (vecCast (semObj_replicate_elec (o' + 1))
              (vecRight (vecCast (semObj_append _ _) x))) 0 := by
          have a := (congrFun h2swR 0).symm
          dsimp only [elecVolt, vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
          rw [hw1] at a
          exact (vec_congr w₂ (by simp)).trans (a.trans (vec_congr x (by simp; omega)))
        have h_in0_i : vecLeft (vecCast (semObj_append _ _) w₂) 2 =
            elecCurr (vecCast (semObj_replicate_elec (o' + 1))
              (vecRight (vecCast (semObj_append _ _) x))) 0 := by
          have a := (congrFun h2swR 1).symm
          dsimp only [elecCurr, vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
          rw [hw1] at a
          have hmod : 1 % (2 * (o' + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
          exact (vec_congr w₂ (by simp)).trans (a.trans (vec_congr x (by simp [hmod]; omega)))
        have h_Δ0 : vecLeft (vecCast (semObj_append _ _) w₂) 0 =
            vecCast (semObj_replicate_info (o' + 1))
              (vecLeft (vecCast (semObj_append _ _)
                (vecLeft (vecCast (semObj_append _ _) x)))) 0 := by
          have a := (congrFun h2id 0).symm
          dsimp only [vecLeft_apply, vecCast_apply] at a ⊢
          rw [hw1] at a
          exact (vec_congr w₂ (by simp)).trans (a.trans (vec_congr x (by simp)))
        constructor
        · have hphi_eq : vecLeft (vecCast (semObj_append [.info, .elec]
                (List.replicate o' .info ++ [.elec])) w₃) 1 =
              vecRight (vecCast (semObj_append _ _) y) 0 := by
            have a := congrFun h4swL 0
            dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a hc0 ⊢
            exact (vec_congr w₃ (by simp)).trans
              (a.trans ((vec_congr w₄ (by simp; omega)).trans hc0))
          rw [← h_in0_p, ← h_Δ0, ← hh1, hphi_eq, h_out0]
        · rw [← h_in0_i, ← hh0, h_im0]
      · have hr' := ht_all r'
        have hΔr : vecCast (semObj_replicate_info o')
              (vecLeft (vecCast (semObj_append _ _)
                (vecLeft (vecCast (semObj_append _ _)
                  (vecRight (vecCast (semObj_append _ _) w₂)))))) r' =
            vecCast (semObj_replicate_info (o' + 1))
              (vecLeft (vecCast (semObj_append _ _)
                (vecLeft (vecCast (semObj_append _ _) x)))) r'.succ := by
          have a := (congrFun h2swL ⟨r'.1, by simp; omega⟩).symm
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at a ⊢
          rw [hw1] at a
          exact (vec_congr w₂ (by simp; omega)).trans (a.trans (vec_congr x (by simp; omega)))
        have h_inp : elecVolt (vecCast (semObj_replicate_elec o')
              (vecRight (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₂))))) r' =
            elecVolt (vecCast (semObj_replicate_elec (o' + 1))
              (vecRight (vecCast (semObj_append _ _) x))) r'.succ := by
          have a := (congrFun h2R ⟨2 * r'.1, by simp⟩).symm
          dsimp only [elecVolt, vecRight_apply, vecCast_apply] at a ⊢
          rw [hw1] at a
          exact (vec_congr w₂ (by simp; omega)).trans (a.trans (vec_congr x (by simp; omega)))
        have h_ini : elecCurr (vecCast (semObj_replicate_elec o')
              (vecRight (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₂))))) r' =
            elecCurr (vecCast (semObj_replicate_elec (o' + 1))
              (vecRight (vecCast (semObj_append _ _) x))) r'.succ := by
          have a := (congrFun h2R ⟨2 * r'.1 + 1, by simp; omega⟩).symm
          dsimp only [elecCurr, vecRight_apply, vecCast_apply] at a ⊢
          rw [hw1] at a
          exact (vec_congr w₂ (by simp; omega)).trans (a.trans (vec_congr x (by simp; omega)))
        rw [← h_inp, ← h_ini, ← hΔr, h_ref0, h_imtail r']
        exact hr'
    · rintro ⟨hout0, hout1, hall⟩
      let xL := vecLeft (vecCast (semObj_append (List.replicate (o' + 1) .info ++ [.elec]) _) x)
      let Δφ : Fin (o' + 1) → RatFunc ℝ :=
        vecCast (semObj_replicate_info (o' + 1)) (vecLeft (vecCast (semObj_append _ _) xL))
      let ref : Fin 2 → RatFunc ℝ := vecRight (vecCast (semObj_append _ _) xL)
      let in_e : Fin (2 * (o' + 1)) → RatFunc ℝ :=
        vecCast (semObj_replicate_elec (o' + 1))
          (vecRight (vecCast (semObj_append (List.replicate (o' + 1) .info ++ [.elec]) _) x))
      let im : Fin (o' + 1) → RatFunc ℝ :=
        vecCast (semObj_replicate_info (o' + 1)) (vecLeft (vecCast (semObj_append _ _) y))
      let Δφ_t : Fin o' → RatFunc ℝ := fun r ↦ Δφ r.succ
      let im_t : Fin o' → RatFunc ℝ := fun r ↦ im r.succ
      let in_t : Fin (2 * o') → RatFunc ℝ :=
        elecPack (fun r ↦ elecVolt in_e r.succ) (fun r ↦ elecCurr in_e r.succ)
      let I_t : RatFunc ℝ := ref 1 + ∑ r : Fin o', im_t r
      let w₁ : Fin (semObj ([.info] ++ (((List.replicate o' .info ++ [.elec]) ++ [.elec]) ++
          List.replicate o' .elec))) → RatFunc ℝ :=
        vecCast (by simp [List.replicate_succ]) x
      let w₂ : Fin (semObj ([.info, .elec] ++
          (List.replicate o' .info ++ [.elec] ++ List.replicate o' .elec))) → RatFunc ℝ :=
        vecCast (by simp; omega)
          (vecAppend ![Δφ 0, elecVolt in_e 0, elecCurr in_e 0]
            (vecAppend (vecAppend Δφ_t ref) in_t))
      let w₃ : Fin (semObj ([.info, .elec] ++ (List.replicate o' .info ++ [.elec]))) →
          RatFunc ℝ :=
        vecCast (by simp; omega)
          (vecAppend ![im 0, ref 0, im 0] (vecAppend im_t (vec2 (ref 0) I_t)))
      let w₄ : Fin (semObj (List.replicate (o' + 1) .info ++ [.elec, .elec])) → RatFunc ℝ :=
        vecCast (by simp)
          (vecAppend im ![ref 0, im 0, ref 0, I_t])
      refine mem_eval_circ_comp.mpr ⟨w₁,
        (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_id.mpr ?_),
        mem_eval_circ_comp.mpr ⟨w₂,
          (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩),
        mem_eval_circ_comp.mpr ⟨w₃,
          mem_eval_circ_tensor.mpr
            ⟨mem_eval_headMeas.mpr ⟨?_, ?_, ?_⟩, ih.mpr ⟨?_, ?_, ?_⟩⟩,
        mem_eval_circ_comp.mpr ⟨w₄,
          (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
              ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩),
          mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_,
            mem_eval_cojunction.mpr ⟨?_, ?_, ?_⟩⟩⟩⟩⟩⟩
      · ext r; dsimp only [w₁, vecCast_apply]; exact vec_congr x (by simp)
      · ext r; fin_cases r; dsimp only [w₁, w₂, Δφ, xL, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr x (by simp)
      · ext r; dsimp only [w₁, w₂, Δφ_t, Δφ, ref, xL, vecLeft_apply, vecRight_apply, vecCast_apply]
        have hr : r.1 < o' + 2 := by simpa [semObj_append, semObj_replicate_info] using r.2
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp; omega)]
        by_cases hlt : r.1 < o'
        · rw [vecAppend_apply_lt _ _ _ (by simp; omega)]
          exact vec_congr x (by simp; omega)
        · rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact vec_congr x (by simp [semObj_replicate_info]; omega)
      · ext r; fin_cases r <;>
        · dsimp only [w₁, w₂, elecVolt, elecCurr, in_e,
            vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          have hmod : 1 % (2 * (o' + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
          exact vec_congr x (by simp [semObj_replicate_info, hmod]; omega)
      · ext r; dsimp only [w₁, w₂, vecRight_apply, vecCast_apply]
        have hr : r.1 < 2 * o' := by simpa [semObj_replicate_elec] using r.2
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega)]
        refine (?_ : _ = in_t ⟨r.1, hr⟩).trans
          (vec_congr in_t (j := ⟨r.1, hr⟩) (by simp; omega)).symm
        dsimp only [in_t, in_e, elecPack, elecVolt, elecCurr, vecRight_apply, vecCast_apply]
        split_ifs with h <;> exact vec_congr x (by simp [semObj_replicate_info]; omega)
      · dsimp only [w₂, w₃, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
        exact (hall 0).2.symm
      · dsimp only [w₂, w₃, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp),
          vecAppend_apply_lt _ _ _ (by simp)]
        exact (hall 0).1.symm
      · dsimp only [w₂, w₃, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
        exact (hall 0).2.symm
      · dsimp only [w₂, w₃, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp),
          vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp),
          vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr (vec2 (ref 0) I_t) (j := 0) (by simp)).trans
          (vec_congr ref (j := 0) (by simp)).symm
      · dsimp only [w₂, w₃, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp),
          vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp),
          vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr (vec2 (ref 0) I_t) (j := 1) (by simp)).trans ?_
        change ref 1 + ∑ r : Fin o', im_t r = _
        refine congrArg₂ (· + ·) (vec_congr ref (j := 1) (by simp)).symm ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr im (by simp)
      · intro r
        have hr := hall r.succ
        constructor
        · dsimp only [w₂, elecVolt, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp),
            vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp; omega),
            vecAppend_apply_lt _ _ _ (by simp),
            vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp),
            vecAppend_apply_ge _ _ _ (by simp)]
          refine (congrArg₂ (· + ·)
              ((vec_congr in_t (j := ⟨2 * r.1, by omega⟩) (by simp)).trans
                (elecVolt_elecPack _ _ r))
              (vec_congr Δφ_t (j := r) (by simp))).trans ?_
          exact hr.1.trans (vec_congr ref (j := 0) (by simp)).symm
        · dsimp only [w₂, w₃, elecCurr, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp),
            vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]
          refine ((vec_congr in_t (j := ⟨2 * r.1 + 1, by omega⟩) (by simp)).trans
              (elecCurr_elecPack _ _ r)).trans ?_
          exact hr.2.trans (vec_congr im_t (j := r) (by simp)).symm
      · ext r; fin_cases r; dsimp only [w₃, w₄, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_lt _ _ _ (by simp)]; rfl
      · ext r; fin_cases r
        · dsimp only [w₃, w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
          exact (vec_congr ![im 0, ref 0, im 0] (j := 1) (by simp)).trans
            (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 0) (by simp; omega)).symm
        · dsimp only [w₃, w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
          exact (vec_congr ![im 0, ref 0, im 0] (j := 2) (by simp)).trans
            (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 1) (by simp)).symm
      · ext r; dsimp only [w₃, w₄, im_t, vecLeft_apply, vecRight_apply, vecCast_apply]
        have hr : r.1 < o' := by simpa [semObj_replicate_info] using r.2
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp; omega)]
        exact vec_congr im (by simp; omega)
      · ext r; fin_cases r
        · dsimp only [w₃, w₄, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega),
            vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact (vec_congr (vec2 (ref 0) I_t) (j := 0) (by simp; omega)).trans
            (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 2) (by simp; omega)).symm
        · dsimp only [w₃, w₄, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega),
            vecAppend_apply_ge _ _ _ (by simp; omega)]
          exact (vec_congr (vec2 (ref 0) I_t) (j := 1) (by simp; omega)).trans
            (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 3) (by simp; omega)).symm
      · ext r; dsimp only [w₄, im, vecLeft_apply, vecCast_apply]
        have hr : r.1 < o' + 1 := by simpa [semObj_replicate_info] using r.2
        rw [vecAppend_apply_lt _ _ _ (by simp [hr])]
        exact vec_congr y (by simp)
      · dsimp only [w₄, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 0) (by simp)).trans hout0.symm
      · dsimp only [w₄, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 2) (by simp)).trans hout0.symm
      · dsimp only [w₄, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        refine (hout1.trans ?_).trans (congrArg₂ (· + ·)
          (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 1) (by simp)).symm
          (vec_congr ![ref 0, im 0, ref 0, I_t] (j := 3) (by simp)).symm)
        rw [Fin.sum_univ_succ]
        change ref 1 + (im 0 + ∑ i : Fin o', im i.succ) = im 0 + (ref 1 + ∑ r : Fin o', im r.succ)
        ring

end PortHarnesses

end

end Papers.arxiv_2106_07763
