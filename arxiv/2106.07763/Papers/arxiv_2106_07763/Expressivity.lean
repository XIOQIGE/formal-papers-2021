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

public import Papers.arxiv_2106_07763.ExpressivityHarnesses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Expressivity Theorem (Section 5.2, Appendix A.4)

This module completes the proof of **Theorem `thm:expressivity`** of Guillaume Boisseau and Paweł
Sobociński, *String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`, `main.tex:966-975`,
Appendix A.4 `main.tex:1188-1222`): every affine relation
`R : AffRel (RatFunc ℝ) (semObj u) (semObj v)` respecting `RespectsRelativePotentials R` and
`RespectsConservationCurrents R` is denoted by an `EECirc.IsTextbookCircuit`.
-/

namespace Papers.arxiv_2106_07763

public section

section ExpressivityTheorem

/-- Sorted expressivity when `o = 0` (`u = info^m`, `v = info^n ++ elec^p`). -/
private theorem expressivity_sorted_zero {m n p : ℕ}
    (R : AffRel (RatFunc ℝ) (semObj (List.replicate m .info))
      (semObj (List.replicate n .info ++ List.replicate p .elec)))
    (hpot : RespectsRelativePotentials R)
    (hcur : RespectsConservationCurrents R) :
    ∃ C : EECirc (List.replicate m .info) (List.replicate n .info ++ List.replicate p .elec),
      C.IsTextbookCircuit ∧ C.eval = R := by
  -- Pure-info generator/copier `info^m → info^(m + p + p)`: `a ↦ (a, Δψ, Δψ)` with `Δψ` free.
  let Lgen : LinRel (RatFunc ℝ) m (m + p + p) :=
    { carrier := {q | vecLeft (m := m) (n := p) (vecLeft (m := m + p) (n := p) q.2) = q.1 ∧
        vecRight (m := m) (n := p) (vecLeft (m := m + p) (n := p) q.2) =
          vecRight (m := m + p) (n := p) q.2}
      add_mem' := fun {a b} ha hb ↦ ⟨by
        ext i
        have h1 := congrFun ha.1 i; have h2 := congrFun hb.1 i
        dsimp only [vecLeft_apply] at h1 h2 ⊢
        change a.2 _ + b.2 _ = a.1 i + b.1 i; rw [h1, h2], by
        ext i
        have h1 := congrFun ha.2 i; have h2 := congrFun hb.2 i
        dsimp only [vecLeft_apply, vecRight_apply] at h1 h2 ⊢
        change a.2 _ + b.2 _ = a.2 _ + b.2 _; rw [h1, h2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c {a} ha ↦ ⟨by
        ext i
        have h1 := congrFun ha.1 i
        dsimp only [vecLeft_apply] at h1 ⊢
        change c * a.2 _ = c * a.1 i; rw [h1], by
        ext i
        have h1 := congrFun ha.2 i
        dsimp only [vecLeft_apply, vecRight_apply] at h1 ⊢
        change c * a.2 _ = c * a.2 _; rw [h1]⟩ }
  obtain ⟨Cgen, hCgen_tb, hCgen_eval⟩ := expressivity_info Lgen.toAffRel
  -- Linear map `((a, Δψ, j), b) ↦ (a, (b, elecPack Δψ j))` to pull back `R` to pure info.
  let emb : ((Fin (m + p + p) → RatFunc ℝ) × (Fin n → RatFunc ℝ)) →ₗ[RatFunc ℝ]
      ((Fin (semObj (List.replicate m .info)) → RatFunc ℝ) ×
       (Fin (semObj (List.replicate n .info ++ List.replicate p .elec)) → RatFunc ℝ)) :=
    { toFun := fun q ↦
        let a := vecLeft (m := m) (n := p) (vecLeft (m := m + p) (n := p) q.1)
        let Δψ := vecRight (m := m) (n := p) (vecLeft (m := m + p) (n := p) q.1)
        let j := vecRight (m := m + p) (n := p) q.1
        (vecCast (semObj_replicate_info m).symm a,
          vecCast (semObj_append _ _).symm
            (vecAppend (vecCast (semObj_replicate_info n).symm q.2)
              (vecCast (semObj_replicate_elec p).symm (elecPack Δψ j))))
      map_add' := fun x y ↦ by
        apply Prod.ext
        · ext i; rfl
        · ext i
          simp only [Prod.snd_add, Pi.add_apply]
          dsimp only [vecCast_apply, vecLeft_apply, vecRight_apply]
          by_cases hi : i.1 < n
          · have hi' : (Fin.cast (semObj_append (List.replicate n .info)
                (List.replicate p .elec)) i).1 < semObj (List.replicate n .info) := by simp [hi]
            rw [vecAppend_apply_lt _ _ _ hi', vecAppend_apply_lt _ _ _ hi',
              vecAppend_apply_lt _ _ _ hi']; rfl
          · have hi' : semObj (List.replicate n .info) ≤ (Fin.cast (semObj_append
                (List.replicate n .info) (List.replicate p .elec)) i).1 := by simp; omega
            rw [vecAppend_apply_ge _ _ _ hi', vecAppend_apply_ge _ _ _ hi',
              vecAppend_apply_ge _ _ _ hi']
            dsimp only [vecCast_apply]; simp only [elecPack_apply]
            split_ifs <;> rfl
      map_smul' := fun c x ↦ by
        apply Prod.ext
        · ext i; rfl
        · ext i
          simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
          dsimp only [vecCast_apply, vecLeft_apply, vecRight_apply]
          by_cases hi : i.1 < n
          · have hi' : (Fin.cast (semObj_append (List.replicate n .info)
                (List.replicate p .elec)) i).1 < semObj (List.replicate n .info) := by simp [hi]
            rw [vecAppend_apply_lt _ _ _ hi', vecAppend_apply_lt _ _ _ hi']; rfl
          · have hi' : semObj (List.replicate n .info) ≤ (Fin.cast (semObj_append
                (List.replicate n .info) (List.replicate p .elec)) i).1 := by simp; omega
            rw [vecAppend_apply_ge _ _ _ hi', vecAppend_apply_ge _ _ _ hi']
            dsimp only [vecCast_apply]; simp only [elecPack_apply]
            split_ifs <;> rfl }
  let Rrel : AffRel (RatFunc ℝ) (m + p + p) n := R.comap emb.toAffineMap
  obtain ⟨Crel, hCrel_tb, hCrel_eval⟩ := expressivity_info Rrel
  let s1 : EECirc (List.replicate m .info)
      (List.replicate (m + p) .info ++ (List.replicate p .info ++ [.elec])) :=
    .castHom (by simp) (by simp only [List.replicate_add, List.append_assoc])
      (.tensor Cgen .circunit)
  let s2 : EECirc (List.replicate (m + p) .info ++ (List.replicate p .info ++ [.elec]))
      (List.replicate (m + p + p) .info ++ List.replicate p .elec) :=
    .castHom (by simp) (by simp only [List.replicate_add, List.append_assoc])
      (.tensor (.id (List.replicate (m + p) .info)) (outPortHarness p))
  let s3 : EECirc (List.replicate (m + p + p) .info ++ List.replicate p .elec)
      (List.replicate n .info ++ List.replicate p .elec) :=
    .tensor Crel (.id (List.replicate p .elec))
  refine ⟨.comp s1 (.comp s2 s3),
    .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor hCgen_tb .circunit))
      (.comp (EECirc.isTextbookCircuit_castHom _ _
          (.tensor (.id _) (isTextbookCircuit_outPortHarness p)))
        (.tensor hCrel_tb (.id _))), ?_⟩
  ext ⟨x, y⟩
  simp only [mem_eval_circ_comp]
  constructor
  · rintro ⟨w₁, h1, w₂, h2, h3⟩
    have ⟨hgen', hcu'⟩ := mem_eval_circ_tensor.mp ((mem_eval_circ_castHom _ _ _).mp h1)
    have ⟨hgen_a, hgen_Δ⟩ := LinRel.mem_toAffRel_iff.mp ((hCgen_eval _ _).mp hgen')
    have hcu := mem_eval_circunit.mp hcu'
    have ⟨h2id', hout'⟩ := mem_eval_circ_tensor.mp ((mem_eval_circ_castHom _ _ _).mp h2)
    have h2id := mem_eval_circ_id.mp h2id'
    have ⟨_, hout_all⟩ := (mem_eval_outPortHarness p).mp hout'
    have ⟨hrel', h3id'⟩ := mem_eval_circ_tensor.mp h3
    have hrel := AffineSubspace.mem_comap.mp ((hCrel_eval _ _).mp hrel')
    have h3id := mem_eval_circ_id.mp h3id'
    let φ₀ : RatFunc ℝ := vecRight (vecCast (semObj_append _ _)
      (vecRight (vecCast (semObj_append _ _) w₁))) 0
    have hw1_c : vecCast (congrArg semObj (rfl : List.replicate (m + p) .info ++
        (List.replicate p .info ++ [.elec]) = _)) w₁ = w₁ := by ext i; rfl
    rw [hw1_c] at hout_all
    let q₂ : (Fin (m + p + p) → RatFunc ℝ) × (Fin n → RatFunc ℝ) :=
      (vecCast (semObj_replicate_info (m + p + p)) (vecLeft (vecCast (semObj_append _ _) w₂)),
        vecCast (semObj_replicate_info n) (vecLeft (vecCast (semObj_append _ _) y)))
    have hshift := hpot φ₀ (emb q₂).1 (emb q₂).2 hrel
    convert hshift using 2
    · rw [shiftVolt_replicate_info]
      ext r
      have h1 := congrFun h2id ⟨r.1, by simp; have := r.2; simp at this; omega⟩
      have h2 := congrFun hgen_a (Fin.cast (semObj_replicate_info m) r)
      simp only [emb, q₂, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only [vecLeft_apply, vecCast_apply] at h1 h2 ⊢
      exact (vec_congr x (by simp)).trans (h2.symm.trans ((vec_congr w₁ (by simp)).trans
        (h1.trans (vec_congr w₂ (by simp)))))
    · ext r
      by_cases hr : r.1 < n
      · have hr0 : r.1 < semObj (List.replicate n .info) := by simp [hr]
        have hL := congrFun (vecLeft_shiftVolt (u := List.replicate n .info)
            (v := List.replicate p .elec) φ₀ (emb q₂).2) ⟨r.1, hr0⟩
        rw [shiftVolt_replicate_info] at hL
        simp only [emb, q₂, LinearMap.coe_mk, AddHom.coe_mk] at hL
        dsimp only [vecLeft_apply, vecCast_apply] at hL
        rw [vecAppend_apply_lt _ _ _ (by simp [hr])] at hL
        exact (vec_congr y (by simp)).trans (hL.symm.trans (vec_congr _ (by simp)))
      · have hr' : r.1 - n < 2 * p := by
          have hlt : r.1 < n + 2 * p := by simpa using r.2
          omega
        have hR := congrFun (vecRight_shiftVolt (u := List.replicate n .info)
            (v := List.replicate p .elec) φ₀ (emb q₂).2)
          ⟨r.1 - n, by rw [semObj_replicate_elec]; exact hr'⟩
        have htail_eq : vecRight (vecCast (semObj_append (List.replicate n .info)
              (List.replicate p .elec)) (emb q₂).2) =
            vecCast (semObj_replicate_elec p).symm
              (elecPack (vecRight (m := m) (n := p)
                  (vecLeft (m := m + p) (n := p) (vecCast (semObj_replicate_info (m + p + p))
                    (vecLeft (vecCast (semObj_append _ _) w₂)))))
                (vecRight (m := m + p) (n := p) (vecCast (semObj_replicate_info (m + p + p))
                  (vecLeft (vecCast (semObj_append _ _) w₂))))) := by
          ext k
          simp only [emb, q₂, LinearMap.coe_mk, AddHom.coe_mk]
          dsimp only [vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact vec_congr (elecPack _ _) (by simp)
        rw [htail_eq, shiftVolt_replicate_elec] at hR
        let s : Fin p := ⟨(r.1 - n) / 2, by omega⟩
        have hs := hout_all s
        have hw2_ty : semObj (List.replicate (m + p + p) .info ++ List.replicate p .elec) =
            semObj (List.replicate (m + p) .info ++
              (List.replicate p .info ++ List.replicate p .elec)) := by
          congr 1; simp only [List.replicate_add, List.append_assoc]
        let w₂_c := vecCast hw2_ty w₂
        have hΔs : vecRight (m := m) (n := p)
              (vecLeft (m := m + p) (n := p) (vecCast (semObj_replicate_info (m + p + p))
                (vecLeft (vecCast (semObj_append _ _) w₂)))) s =
            vecCast (semObj_replicate_info p)
              (vecLeft (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₁)))) s := by
          have ha := congrFun h2id ⟨m + s.1, by simp⟩
          have hb := congrFun hgen_Δ s
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at ha hb ⊢
          exact (vec_congr w₂ (by simp)).trans
            (ha.symm.trans ((vec_congr w₁ (by simp)).trans
              (hb.trans (vec_congr w₁ (by simp)))))
        have hjs : vecRight (m := m + p) (n := p) (vecCast (semObj_replicate_info (m + p + p))
              (vecLeft (vecCast (semObj_append _ _) w₂))) s =
            vecCast (semObj_replicate_info p)
              (vecLeft (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₂_c)))) s := by
          dsimp only [w₂_c, vecLeft_apply, vecRight_apply, vecCast_apply]
          exact vec_congr w₂ (by simp)
        have h3 := congrFun h3id ⟨r.1 - n, by rw [semObj_replicate_elec]; exact hr'⟩
        dsimp only [vecRight_apply, vecCast_apply] at hR h3 ⊢
        rw [elecPack_apply] at hR
        by_cases hmod : (r.1 - n) % 2 = 0
        · simp only [Fin.val_cast, hmod, ↓reduceIte] at hR
          have hφ : elecVolt (vecCast (semObj_replicate_elec p)
              (vecRight (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₂_c))))) s = y r := by
            rw [elecVolt_apply]; dsimp only [w₂_c, vecRight_apply, vecCast_apply]
            exact (vec_congr w₂ (by simp [s]; omega)).trans
              (h3.trans (vec_congr y (by simp; omega)))
          have hR' : shiftVolt φ₀ (emb q₂).2 r =
              vecRight (m := m) (n := p) (vecLeft (m := m + p) (n := p)
                (vecCast (semObj_replicate_info (m + p + p))
                  (vecLeft (vecCast (semObj_append _ _) w₂)))) s + φ₀ :=
            (vec_congr (shiftVolt φ₀ (emb q₂).2) (by simp; omega)).trans hR
          rw [hR', hΔs, add_comm, ← hs.1, hφ]
        · simp only [Fin.val_cast, hmod, ↓reduceIte] at hR
          have hi : elecCurr (vecCast (semObj_replicate_elec p)
              (vecRight (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₂_c))))) s = y r := by
            rw [elecCurr_apply]; dsimp only [w₂_c, vecRight_apply, vecCast_apply]
            exact (vec_congr w₂ (by simp [s]; omega)).trans
              (h3.trans (vec_congr y (by simp; omega)))
          have hR' : shiftVolt φ₀ (emb q₂).2 r =
              vecRight (m := m + p) (n := p) (vecCast (semObj_replicate_info (m + p + p))
                (vecLeft (vecCast (semObj_append _ _) w₂))) s :=
            (vec_congr (shiftVolt φ₀ (emb q₂).2) (by simp; omega)).trans hR
          rw [hR', hjs, ← hs.2, hi]
  · intro hR
    let a : Fin m → RatFunc ℝ := vecCast (semObj_replicate_info m) x
    let b : Fin n → RatFunc ℝ :=
      vecCast (semObj_replicate_info n) (vecLeft (vecCast (semObj_append _ _) y))
    let out : Fin (2 * p) → RatFunc ℝ :=
      vecCast (semObj_replicate_elec p) (vecRight (vecCast (semObj_append _ _) y))
    let Δψ : Fin p → RatFunc ℝ := elecVolt out
    let j : Fin p → RatFunc ℝ := elecCurr out
    have hsum0 : (0 : RatFunc ℝ) = ∑ s : Fin p, j s := by
      have hc := hcur x y hR
      rw [sumCurrents_replicate_info, sumCurrents_append, sumCurrents_replicate_info,
        zero_add] at hc
      have hye : vecRight (vecCast (semObj_append _ _) y) =
          vecCast (semObj_replicate_elec p).symm (elecPack Δψ j) := by
        ext k; dsimp only [Δψ, j, out, vecCast_apply]
        rw [elecPack_elecVolt_elecCurr]
        exact vec_congr (vecRight (vecCast (semObj_append _ _) y)) (by simp)
      rw [hye, sumCurrents_replicate_elec] at hc
      exact hc
    let w₁ : Fin (semObj (List.replicate (m + p) .info ++ (List.replicate p .info ++ [.elec]))) →
        RatFunc ℝ :=
      vecCast (by simp; omega) (vecAppend (vecAppend (vecAppend a Δψ) Δψ) (vec2 0 0))
    let w₂ : Fin (semObj (List.replicate (m + p + p) .info ++ List.replicate p .elec)) →
        RatFunc ℝ :=
      vecCast (by simp) (vecAppend (vecAppend (vecAppend a Δψ) j) out)
    refine ⟨w₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨(hCgen_eval _ _).mpr (LinRel.mem_toAffRel_iff.mpr ⟨?_, ?_⟩),
          mem_eval_circunit.mpr ?_⟩),
      w₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr ?_, (mem_eval_outPortHarness p).mpr ⟨?_, ?_⟩⟩),
      mem_eval_circ_tensor.mpr
        ⟨(hCrel_eval _ _).mpr (AffineSubspace.mem_comap.mpr ?_), mem_eval_circ_id.mpr ?_⟩⟩
    · ext i; dsimp only [w₁, a, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp; omega),
        vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr x (by simp)
    · ext i; dsimp only [w₁, vecLeft_apply, vecRight_apply, vecCast_apply]
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp),
          vecAppend_apply_ge _ _ _ (by simp)]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr Δψ (by simp)
    · dsimp only [w₁, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact (vec_congr (vec2 (0 : RatFunc ℝ) 0) (j := 1) (by simp)).trans rfl
    · ext i; dsimp only [w₁, w₂, vecLeft_apply, vecCast_apply]
      have hi : i.1 < m + p := by simpa [semObj_replicate_info] using i.2
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp [hi])]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp [hi])]
      exact vec_congr (vecAppend a Δψ) (by simp)
    · dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      refine (vec_congr (vec2 (0 : RatFunc ℝ) 0) (j := 1) (by simp; omega)).trans ?_
      change (0 : RatFunc ℝ) = _
      rw [hsum0]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr j (by simp)
    · intro s
      constructor
      · rw [elecVolt_apply]
        dsimp only [w₁, w₂, Δψ, j, vecLeft_apply, vecRight_apply, vecCast_apply]
        conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
        conv_rhs =>
          arg 1
          rw [vecAppend_apply_ge _ _ _ (by simp)]
        conv_rhs =>
          arg 2
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr out (j := ⟨2 * s.1, by omega⟩) (by simp; omega)).trans ?_
        refine (zero_add _).symm.trans ?_
        exact congrArg₂ (· + ·)
          (vec_congr (vec2 (0 : RatFunc ℝ) 0) (j := 0) (by simp)).symm
          (by rw [elecVolt_apply]; exact (vec_congr out (j := ⟨2 * s.1, by omega⟩) (by simp)).symm)
      · rw [elecCurr_apply]
        dsimp only [w₁, w₂, Δψ, j, vecLeft_apply, vecRight_apply, vecCast_apply]
        conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
        conv_rhs =>
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        rw [elecCurr_apply]
        exact vec_congr out (by simp; omega)
    · convert hR using 2
      · ext i
        have hi : i.1 < m := by simpa [semObj_replicate_info] using i.2
        dsimp only [LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
          emb, w₂, a, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp [hi])]
        exact vec_congr x (by simp)
      · ext i
        dsimp only [LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
          emb, w₂, b, Δψ, j, out, vecLeft_apply, vecRight_apply, vecCast_apply]
        by_cases hi : i.1 < n
        · have hi' : (Fin.cast (semObj_append (List.replicate n .info)
              (List.replicate p .elec)) i).1 < semObj (List.replicate n .info) := by simp [hi]
          rw [vecAppend_apply_lt _ _ _ hi']
          exact vec_congr y (by simp)
        · have hi' : semObj (List.replicate n .info) ≤ (Fin.cast (semObj_append
              (List.replicate n .info) (List.replicate p .elec)) i).1 := by simp; omega
          rw [vecAppend_apply_ge _ _ _ hi']
          have hΔ : vecRight (m := m) (n := p)
              (vecLeft (m := m + p) (n := p) (vecCast (semObj_replicate_info (m + p + p))
                (vecLeft (vecCast (semObj_append _ _) w₂)))) = elecVolt out := by
            ext s; dsimp only [w₂, Δψ, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp; omega),
              vecAppend_apply_lt _ _ _ (by simp),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr (elecVolt out) (by simp)
          have hj : vecRight (m := m + p) (n := p) (vecCast (semObj_replicate_info (m + p + p))
              (vecLeft (vecCast (semObj_append _ _) w₂))) = elecCurr out := by
            ext s; dsimp only [w₂, j, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr (elecCurr out) (by simp)
          rw [hΔ, hj, elecPack_elecVolt_elecCurr]
          exact vec_congr y (by simp; omega)
    · ext i; dsimp only [w₂, out, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr y (by simp)

/-- Sorted expressivity when `o = o' + 1` (`u = info^m ++ elec^(o' + 1)`,
`v = info^n ++ elec^p`). -/
private theorem expressivity_sorted_succ {m n o' p : ℕ}
    (R : AffRel (RatFunc ℝ)
      (semObj (List.replicate m .info ++ List.replicate (o' + 1) .elec))
      (semObj (List.replicate n .info ++ List.replicate p .elec)))
    (hpot : RespectsRelativePotentials R)
    (hcur : RespectsConservationCurrents R) :
    ∃ C : EECirc (List.replicate m .info ++ List.replicate (o' + 1) .elec)
      (List.replicate n .info ++ List.replicate p .elec),
      C.IsTextbookCircuit ∧ C.eval = R := by
  let q₁ : ℕ := m + o' + p
  -- Pure-info generator `info^m → info^(q₁ + p + o')`: `a ↦ (a, Δφ, Δψ, Δψ, Δφ)`.
  let Lgen : LinRel (RatFunc ℝ) m (q₁ + p + o') :=
    { carrier := {q |
        let pre := vecLeft (m := q₁) (n := p) (vecLeft (m := q₁ + p) (n := o') q.2)
        let a' := vecLeft (m := m) (n := o') (vecLeft (m := m + o') (n := p) pre)
        let Δφ₁ := vecRight (m := m) (n := o') (vecLeft (m := m + o') (n := p) pre)
        let Δψ₁ := vecRight (m := m + o') (n := p) pre
        let Δψ₂ := vecRight (m := q₁) (n := p) (vecLeft (m := q₁ + p) (n := o') q.2)
        let Δφ₂ := vecRight (m := q₁ + p) (n := o') q.2
        a' = q.1 ∧ Δφ₁ = Δφ₂ ∧ Δψ₁ = Δψ₂}
      add_mem' := fun {x y} hx hy ↦ ⟨by
        ext i
        have h1 := congrFun hx.1 i; have h2 := congrFun hy.1 i
        dsimp only [vecLeft_apply] at h1 h2 ⊢
        change x.2 _ + y.2 _ = x.1 i + y.1 i; rw [h1, h2], by
        ext i
        have h1 := congrFun hx.2.1 i; have h2 := congrFun hy.2.1 i
        dsimp only [vecLeft_apply, vecRight_apply] at h1 h2 ⊢
        change x.2 _ + y.2 _ = x.2 _ + y.2 _; rw [h1, h2], by
        ext i
        have h1 := congrFun hx.2.2 i; have h2 := congrFun hy.2.2 i
        dsimp only [vecLeft_apply, vecRight_apply] at h1 h2 ⊢
        change x.2 _ + y.2 _ = x.2 _ + y.2 _; rw [h1, h2]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun c {x} hx ↦ ⟨by
        ext i
        have h1 := congrFun hx.1 i
        dsimp only [vecLeft_apply] at h1 ⊢
        change c * x.2 _ = c * x.1 i; rw [h1], by
        ext i
        have h1 := congrFun hx.2.1 i
        dsimp only [vecLeft_apply, vecRight_apply] at h1 ⊢
        change c * x.2 _ = c * x.2 _; rw [h1], by
        ext i
        have h1 := congrFun hx.2.2 i
        dsimp only [vecLeft_apply, vecRight_apply] at h1 ⊢
        change c * x.2 _ = c * x.2 _; rw [h1]⟩ }
  obtain ⟨Cgen, hCgen_tb, hCgen_eval⟩ := expressivity_info Lgen.toAffRel
  -- Linear map `((a, Δφ, Δψ, im, j), b) ↦ ((a, (0, ∑ j - ∑ im), (-Δφ, im)), (b, (Δψ, j)))`.
  let emb : ((Fin (q₁ + o' + p) → RatFunc ℝ) × (Fin n → RatFunc ℝ)) →ₗ[RatFunc ℝ]
      ((Fin (semObj (List.replicate m .info ++ List.replicate (o' + 1) .elec)) → RatFunc ℝ) ×
       (Fin (semObj (List.replicate n .info ++ List.replicate p .elec)) → RatFunc ℝ)) :=
    { toFun := fun q ↦
        let pre := vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) q.1)
        let a := vecLeft (m := m) (n := o') (vecLeft (m := m + o') (n := p) pre)
        let Δφ := vecRight (m := m) (n := o') (vecLeft (m := m + o') (n := p) pre)
        let Δψ := vecRight (m := m + o') (n := p) pre
        let im := vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) q.1)
        let j := vecRight (m := q₁ + o') (n := p) q.1
        let φ_in : Fin (o' + 1) → RatFunc ℝ := Fin.cases 0 (fun r ↦ -Δφ r)
        let i_in : Fin (o' + 1) → RatFunc ℝ :=
          Fin.cases ((∑ s : Fin p, j s) - (∑ r : Fin o', im r)) im
        (vecCast (semObj_append _ _).symm
            (vecAppend (vecCast (semObj_replicate_info m).symm a)
              (vecCast (semObj_replicate_elec (o' + 1)).symm (elecPack φ_in i_in))),
          vecCast (semObj_append _ _).symm
            (vecAppend (vecCast (semObj_replicate_info n).symm q.2)
              (vecCast (semObj_replicate_elec p).symm (elecPack Δψ j))))
      map_add' := fun x y ↦ by
        apply Prod.ext
        · ext i
          simp only [Prod.fst_add, Pi.add_apply]
          dsimp only [vecCast_apply, vecLeft_apply, vecRight_apply]
          by_cases hi : i.1 < m
          · have hi' : (Fin.cast (semObj_append (List.replicate m .info)
                (List.replicate (o' + 1) .elec)) i).1 < semObj (List.replicate m .info) := by
              simp [hi]
            rw [vecAppend_apply_lt _ _ _ hi', vecAppend_apply_lt _ _ _ hi',
              vecAppend_apply_lt _ _ _ hi']; rfl
          · have hi' : semObj (List.replicate m .info) ≤ (Fin.cast (semObj_append
                (List.replicate m .info) (List.replicate (o' + 1) .elec)) i).1 := by simp; omega
            rw [vecAppend_apply_ge _ _ _ hi', vecAppend_apply_ge _ _ _ hi',
              vecAppend_apply_ge _ _ _ hi']
            dsimp only [vecCast_apply]; simp only [elecPack_apply]
            have hlt : (i.1 - semObj (List.replicate m .info)) / 2 < o' + 1 := by
              have h1 : i.1 < m + 2 * (o' + 1) := by simpa using i.2
              have h2 : semObj (List.replicate m .info) = m := semObj_replicate_info m
              omega
            split_ifs
            · refine Fin.cases (by simp) (fun r ↦ by simp; ring)
                (⟨(i.1 - semObj (List.replicate m .info)) / 2, hlt⟩ : Fin (o' + 1))
            · refine Fin.cases ?_ (fun r ↦ by simp)
                (⟨(i.1 - semObj (List.replicate m .info)) / 2, hlt⟩ : Fin (o' + 1))
              simp only [Fin.cases_zero, Pi.add_apply, Finset.sum_add_distrib]
              ring
        · ext i
          simp only [Prod.snd_add, Pi.add_apply]
          dsimp only [vecCast_apply, vecLeft_apply, vecRight_apply]
          by_cases hi : i.1 < n
          · have hi' : (Fin.cast (semObj_append (List.replicate n .info)
                (List.replicate p .elec)) i).1 < semObj (List.replicate n .info) := by simp [hi]
            rw [vecAppend_apply_lt _ _ _ hi', vecAppend_apply_lt _ _ _ hi',
              vecAppend_apply_lt _ _ _ hi']; rfl
          · have hi' : semObj (List.replicate n .info) ≤ (Fin.cast (semObj_append
                (List.replicate n .info) (List.replicate p .elec)) i).1 := by simp; omega
            rw [vecAppend_apply_ge _ _ _ hi', vecAppend_apply_ge _ _ _ hi',
              vecAppend_apply_ge _ _ _ hi']
            dsimp only [vecCast_apply]; simp only [elecPack_apply]
            split_ifs <;> rfl
      map_smul' := fun c x ↦ by
        apply Prod.ext
        · ext i
          simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
          dsimp only [vecCast_apply, vecLeft_apply, vecRight_apply]
          by_cases hi : i.1 < m
          · have hi' : (Fin.cast (semObj_append (List.replicate m .info)
                (List.replicate (o' + 1) .elec)) i).1 < semObj (List.replicate m .info) := by
              simp [hi]
            rw [vecAppend_apply_lt _ _ _ hi', vecAppend_apply_lt _ _ _ hi']; rfl
          · have hi' : semObj (List.replicate m .info) ≤ (Fin.cast (semObj_append
                (List.replicate m .info) (List.replicate (o' + 1) .elec)) i).1 := by simp; omega
            rw [vecAppend_apply_ge _ _ _ hi', vecAppend_apply_ge _ _ _ hi']
            dsimp only [vecCast_apply]; simp only [elecPack_apply]
            have hlt : (i.1 - semObj (List.replicate m .info)) / 2 < o' + 1 := by
              have h1 : i.1 < m + 2 * (o' + 1) := by simpa using i.2
              have h2 : semObj (List.replicate m .info) = m := semObj_replicate_info m
              omega
            split_ifs
            · refine Fin.cases (by simp) (fun r ↦ by simp)
                (⟨(i.1 - semObj (List.replicate m .info)) / 2, hlt⟩ : Fin (o' + 1))
            · refine Fin.cases ?_ (fun r ↦ by simp)
                (⟨(i.1 - semObj (List.replicate m .info)) / 2, hlt⟩ : Fin (o' + 1))
              simp only [Fin.cases_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              ring
        · ext i
          simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
          dsimp only [vecCast_apply, vecLeft_apply, vecRight_apply]
          by_cases hi : i.1 < n
          · have hi' : (Fin.cast (semObj_append (List.replicate n .info)
                (List.replicate p .elec)) i).1 < semObj (List.replicate n .info) := by simp [hi]
            rw [vecAppend_apply_lt _ _ _ hi', vecAppend_apply_lt _ _ _ hi']; rfl
          · have hi' : semObj (List.replicate n .info) ≤ (Fin.cast (semObj_append
                (List.replicate n .info) (List.replicate p .elec)) i).1 := by simp; omega
            rw [vecAppend_apply_ge _ _ _ hi', vecAppend_apply_ge _ _ _ hi']
            dsimp only [vecCast_apply]; simp only [elecPack_apply]
            split_ifs <;> rfl }
  let Rrel : AffRel (RatFunc ℝ) (q₁ + o' + p) n := R.comap emb.toAffineMap
  obtain ⟨Crel, hCrel_tb, hCrel_eval⟩ := expressivity_info Rrel
  -- Wire the 5 feed-forward textbook stages:
  let s1 : EECirc (List.replicate m .info ++ List.replicate (o' + 1) .elec)
      (List.replicate (q₁ + p) .info ++
        (List.replicate o' .info ++ [.elec] ++ List.replicate o' .elec)) :=
    .castHom (by simp)
      (by simp only [List.replicate_add, List.replicate_succ, List.append_assoc]; rfl)
      (.tensor Cgen (.id (List.replicate (o' + 1) .elec)))
  let s2 : EECirc
      (List.replicate (q₁ + p) .info ++
        (List.replicate o' .info ++ [.elec] ++ List.replicate o' .elec))
      (List.replicate (q₁ + p) .info ++ (List.replicate o' .info ++ [.elec])) :=
    .tensor (.id (List.replicate (q₁ + p) .info)) (inPortHarness o')
  let s3 : EECirc
      (List.replicate (q₁ + p) .info ++ (List.replicate o' .info ++ [.elec]))
      (List.replicate (q₁ + o') .info ++ (List.replicate p .info ++ [.elec])) :=
    .castHom (by simp only [List.replicate_add, List.append_assoc])
      (by simp only [List.replicate_add, List.append_assoc])
      (.tensor (.id (List.replicate q₁ .info))
        (.tensor (.swap (List.replicate p .info) (List.replicate o' .info)) (.id [.elec])))
  let s4 : EECirc (List.replicate (q₁ + o') .info ++ (List.replicate p .info ++ [.elec]))
      (List.replicate (q₁ + o' + p) .info ++ List.replicate p .elec) :=
    .castHom (by simp) (by simp only [List.replicate_add, List.append_assoc])
      (.tensor (.id (List.replicate (q₁ + o') .info)) (outPortHarness p))
  let s5 : EECirc (List.replicate (q₁ + o' + p) .info ++ List.replicate p .elec)
      (List.replicate n .info ++ List.replicate p .elec) :=
    .tensor Crel (.id (List.replicate p .elec))
  refine ⟨.comp s1 (.comp s2 (.comp s3 (.comp s4 s5))),
    .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor hCgen_tb (.id _)))
      (.comp (.tensor (.id _) (isTextbookCircuit_inPortHarness o'))
        (.comp (EECirc.isTextbookCircuit_castHom _ _
            (.tensor (.id _) (.tensor (.swap _ _) (.id _))))
          (.comp (EECirc.isTextbookCircuit_castHom _ _
              (.tensor (.id _) (isTextbookCircuit_outPortHarness p)))
            (.tensor hCrel_tb (.id _))))), ?_⟩
  ext ⟨x, y⟩
  simp only [mem_eval_circ_comp]
  constructor
  · rintro ⟨w₁, h1, w₂, h2, w₃, h3, w₄, h4, h5⟩
    have ⟨hgen', h1id'⟩ := mem_eval_circ_tensor.mp ((mem_eval_circ_castHom _ _ _).mp h1)
    have ⟨hgen_a, hgen_Δφ, hgen_Δψ⟩ := LinRel.mem_toAffRel_iff.mp ((hCgen_eval _ _).mp hgen')
    have h1id := mem_eval_circ_id.mp h1id'
    have ⟨h2id', hin'⟩ := mem_eval_circ_tensor.mp h2
    have h2id := mem_eval_circ_id.mp h2id'
    have ⟨hin_p, hin_i, hin_all⟩ := (mem_eval_inPortHarness o').mp hin'
    have ⟨h3id', h3mid⟩ := mem_eval_circ_tensor.mp ((mem_eval_circ_castHom _ _ _).mp h3)
    have h3id := mem_eval_circ_id.mp h3id'
    have ⟨h3sw', h3R'⟩ := mem_eval_circ_tensor.mp h3mid
    have ⟨h3swL, h3swR⟩ := mem_eval_circ_swap.mp h3sw'
    have h3R := mem_eval_circ_id.mp h3R'
    have ⟨h4id', hout'⟩ := mem_eval_circ_tensor.mp ((mem_eval_circ_castHom _ _ _).mp h4)
    have h4id := mem_eval_circ_id.mp h4id'
    have ⟨hout_sum, hout_all⟩ := (mem_eval_outPortHarness p).mp hout'
    have ⟨hrel', h5id'⟩ := mem_eval_circ_tensor.mp h5
    have hrel := AffineSubspace.mem_comap.mp ((hCrel_eval _ _).mp hrel')
    have h5id := mem_eval_circ_id.mp h5id'
    let x_e : Fin (2 * (o' + 1)) → RatFunc ℝ :=
      vecCast (semObj_replicate_elec (o' + 1)) (vecRight (vecCast (semObj_append _ _) x))
    let φ₀ : RatFunc ℝ := elecVolt x_e 0
    let w4L : Fin (q₁ + o' + p) → RatFunc ℝ :=
      vecCast (semObj_replicate_info (q₁ + o' + p)) (vecLeft (vecCast (semObj_append _ _) w₄))
    have h_ref0 : vecRight (vecCast (semObj_append _ _)
        (vecLeft (vecCast (semObj_append _ _) (vecRight (vecCast (semObj_append _ _) w₁))))) 0 =
        φ₀ := by
      have h := (congrFun h1id ⟨0, by simp⟩).symm
      dsimp only [φ₀]
      rw [elecVolt_apply]
      dsimp only [x_e, vecLeft_apply, vecRight_apply, vecCast_apply] at h ⊢
      exact (vec_congr w₁ (by simp)).trans (h.trans (vec_congr x (by simp)))
    have h_ref1 : vecRight (vecCast (semObj_append _ _)
        (vecLeft (vecCast (semObj_append _ _) (vecRight (vecCast (semObj_append _ _) w₁))))) 1 =
        elecCurr x_e 0 := by
      have h := (congrFun h1id ⟨1, by simp; omega⟩).symm
      rw [elecCurr_apply]
      dsimp only [x_e, vecLeft_apply, vecRight_apply, vecCast_apply] at h ⊢
      have hmod : 1 % (2 * (o' + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
      exact (vec_congr w₁ (by simp; omega)).trans (h.trans (vec_congr x (by simp [hmod])))
    have h_w3_ref0 : vecRight (vecCast (semObj_append _ _)
        (vecRight (vecCast (semObj_append _ _) w₃))) 0 = φ₀ := by
      have h := (congrFun h3R 0).symm
      dsimp only [vecRight_apply, vecCast_apply] at h hin_p ⊢
      exact (vec_congr w₃ (by simp; omega)).trans
        (h.trans ((vec_congr w₂ (by simp; omega)).trans (hin_p.trans h_ref0)))
    have h_w3_ref1 : vecRight (vecCast (semObj_append _ _)
        (vecRight (vecCast (semObj_append _ _) w₃))) 1 =
        elecCurr x_e 0 + ∑ r : Fin o',
          vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L) r := by
      have h := (congrFun h3R 1).symm
      have heq : vecRight (vecCast (semObj_append _ _)
          (vecRight (vecCast (semObj_append _ _) w₃))) 1 =
          vecRight (vecCast (semObj_append _ _) (vecRight (vecCast (semObj_append _ _) w₂))) 1 := by
        dsimp only [vecRight_apply, vecCast_apply] at h ⊢
        exact (vec_congr w₃ (by simp; omega)).trans
          (h.trans (vec_congr w₂ (by simp; omega)))
      rw [heq, hin_i, h_ref1]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have ha := congrFun h3swR (Fin.cast (semObj_replicate_info o').symm r)
      have hb := congrFun h4id ⟨q₁ + r.1, by simp⟩
      dsimp only [w4L, vecLeft_apply, vecRight_apply, vecCast_apply] at ha hb ⊢
      exact (vec_congr w₂ (by simp; omega)).trans
        (ha.trans ((vec_congr w₃ (by simp)).trans
          (hb.trans (vec_congr w₄ (by simp)))))
    have h_w4_a : vecLeft (m := m) (n := o') (vecLeft (m := m + o') (n := p)
        (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L))) =
        vecCast (semObj_replicate_info m) (vecLeft (vecCast (semObj_append _ _) x)) := by
      ext i
      have ha := congrFun h4id ⟨i.1, by simp; omega⟩
      have hb := congrFun h3id ⟨i.1, by simp; omega⟩
      have hc := congrFun h2id ⟨i.1, by simp; omega⟩
      have hd := congrFun hgen_a i
      dsimp only [w4L, vecLeft_apply, vecCast_apply] at ha hb hc hd ⊢
      exact (vec_congr w₄ (by simp)).trans (ha.symm.trans ((vec_congr w₃ (by simp)).trans
        (hb.symm.trans ((vec_congr w₂ (by simp)).trans (hc.symm.trans
          ((vec_congr w₁ (by simp)).trans (hd.trans (vec_congr x (by simp)))))))))
    have h_w4_Δφ : ∀ r : Fin o',
        vecRight (m := m) (n := o') (vecLeft (m := m + o') (n := p)
          (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L))) r =
        vecCast (semObj_replicate_info o') (vecLeft (vecCast (semObj_append _ _)
          (vecLeft (vecCast (semObj_append _ _)
            (vecRight (vecCast (semObj_append _ _) w₁)))))) r := by
      intro r
      have ha := congrFun h4id ⟨m + r.1, by simp; omega⟩
      have hb := congrFun h3id ⟨m + r.1, by simp; omega⟩
      have hc := congrFun h2id ⟨m + r.1, by simp; omega⟩
      have hd := congrFun hgen_Δφ r
      dsimp only [w4L, vecLeft_apply, vecRight_apply, vecCast_apply] at ha hb hc hd ⊢
      exact (vec_congr w₄ (by simp)).trans (ha.symm.trans ((vec_congr w₃ (by simp)).trans
        (hb.symm.trans ((vec_congr w₂ (by simp)).trans (hc.symm.trans
          ((vec_congr w₁ (by simp)).trans (hd.trans
            (vec_congr w₁ (by simp [q₁])))))))))
    have h_w4_Δψ : ∀ s : Fin p,
        vecRight (m := m + o') (n := p)
          (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L)) s =
        vecCast (semObj_replicate_info p) (vecLeft (vecCast (semObj_append _ _)
          (vecRight (vecCast (semObj_append _ _) w₃)))) s := by
      intro s
      have ha := congrFun h4id ⟨m + o' + s.1, by simp [q₁]; omega⟩
      have hb := congrFun h3id ⟨m + o' + s.1, by simp [q₁]⟩
      have hc := congrFun h2id ⟨m + o' + s.1, by simp [q₁]; omega⟩
      have hd := congrFun hgen_Δψ s
      have he := congrFun h2id ⟨q₁ + s.1, by simp⟩
      have hf := congrFun h3swL (Fin.cast (semObj_replicate_info p).symm s)
      dsimp only [w4L, vecLeft_apply, vecRight_apply, vecCast_apply] at ha hb hc hd he hf ⊢
      exact (vec_congr w₄ (by simp)).trans (ha.symm.trans ((vec_congr w₃ (by simp)).trans
        (hb.symm.trans ((vec_congr w₂ (by simp)).trans (hc.symm.trans
          ((vec_congr w₁ (by simp)).trans (hd.trans
            ((vec_congr w₁ (by simp)).trans (he.trans
              ((vec_congr w₂ (by simp)).trans (hf.trans
                (vec_congr w₃ (by simp; omega)))))))))))))
    have h_w4_im : ∀ r : Fin o',
        vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L) r =
        vecCast (semObj_replicate_info o')
          (vecLeft (vecCast (semObj_append _ _)
            (vecRight (vecCast (semObj_append _ _) w₂)))) r := by
      intro r
      have ha := congrFun h4id ⟨q₁ + r.1, by simp⟩
      have hb := congrFun h3swR (Fin.cast (semObj_replicate_info o').symm r)
      dsimp only [w4L, vecLeft_apply, vecRight_apply, vecCast_apply] at ha hb ⊢
      exact (vec_congr w₄ (by simp)).trans (ha.symm.trans ((vec_congr w₃ (by simp)).trans
        (hb.symm.trans (vec_congr w₂ (by simp; omega)))))
    have hw3_c : vecCast (congrArg semObj (rfl : List.replicate (q₁ + o') .info ++
        (List.replicate p .info ++ [.elec]) = _)) w₃ = w₃ := by ext i; rfl
    rw [hw3_c] at hout_sum hout_all
    have hw4_ty : semObj (List.replicate (q₁ + o' + p) .info ++ List.replicate p .elec) =
        semObj (List.replicate (q₁ + o') .info ++
          (List.replicate p .info ++ List.replicate p .elec)) := by
      congr 1; simp only [List.replicate_add, List.append_assoc]
    let w₄_c := vecCast hw4_ty w₄
    have h_w4_j : ∀ s : Fin p,
        vecRight (m := q₁ + o') (n := p) w4L s =
        vecCast (semObj_replicate_info p)
          (vecLeft (vecCast (semObj_append _ _)
            (vecRight (vecCast (semObj_append _ _) w₄_c)))) s := by
      intro s
      dsimp only [w4L, w₄_c, vecLeft_apply, vecRight_apply, vecCast_apply]
      exact vec_congr w₄ (by simp)
    let q₄ : (Fin (q₁ + o' + p) → RatFunc ℝ) × (Fin n → RatFunc ℝ) :=
      (w4L, vecCast (semObj_replicate_info n) (vecLeft (vecCast (semObj_append _ _) y)))
    have hshift := hpot φ₀ (emb q₄).1 (emb q₄).2 hrel
    convert hshift using 2
    · ext idx
      by_cases hi : idx.1 < m
      · have hi0 : idx.1 < semObj (List.replicate m .info) := by simp [hi]
        have hL := congrFun (vecLeft_shiftVolt (u := List.replicate m .info)
            (v := List.replicate (o' + 1) .elec) φ₀ (emb q₄).1) ⟨idx.1, hi0⟩
        rw [shiftVolt_replicate_info] at hL
        have ha := congrFun h_w4_a ⟨idx.1, hi⟩
        simp only [emb, q₄, LinearMap.coe_mk, AddHom.coe_mk] at hL
        dsimp only [w4L, vecLeft_apply, vecCast_apply] at hL ha
        rw [vecAppend_apply_lt _ _ _ (by simp [hi])] at hL
        exact (vec_congr x (by simp)).trans
          (ha.symm.trans ((vec_congr _ (by simp)).trans (hL.symm.trans (vec_congr _ (by simp)))))
      · have hi' : idx.1 - m < 2 * (o' + 1) := by
          have h1 : idx.1 < m + 2 * (o' + 1) := by simpa using idx.2
          omega
        have hR := congrFun (vecRight_shiftVolt (u := List.replicate m .info)
            (v := List.replicate (o' + 1) .elec) φ₀ (emb q₄).1)
          ⟨idx.1 - m, by rw [semObj_replicate_elec]; exact hi'⟩
        have htail_eq : vecRight (vecCast (semObj_append (List.replicate m .info)
              (List.replicate (o' + 1) .elec)) (emb q₄).1) =
            vecCast (semObj_replicate_elec (o' + 1)).symm
              (elecPack
                (Fin.cases (0 : RatFunc ℝ) (fun r ↦ -(vecRight (m := m) (n := o')
                  (vecLeft (m := m + o') (n := p)
                    (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L))) r)))
                (Fin.cases ((∑ s : Fin p, vecRight (m := q₁ + o') (n := p) w4L s) -
                    ∑ r : Fin o',
                      vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L) r)
                  (vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L)))) := by
          ext k
          simp only [emb, q₄, LinearMap.coe_mk, AddHom.coe_mk]
          dsimp only [vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact vec_congr (elecPack _ _) (by simp)
        rw [htail_eq, shiftVolt_replicate_elec] at hR
        let r_idx : Fin (o' + 1) := ⟨(idx.1 - m) / 2, by omega⟩
        dsimp only [vecRight_apply, vecCast_apply] at hR ⊢
        rw [elecPack_apply] at hR
        by_cases hmod : (idx.1 - m) % 2 = 0
        · simp only [Fin.val_cast, hmod, ↓reduceIte] at hR
          have hR' : shiftVolt φ₀ (emb q₄).1 idx =
              Fin.cases (0 : RatFunc ℝ) (fun r ↦ -(vecRight (m := m) (n := o')
                (vecLeft (m := m + o') (n := p)
                  (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L))) r)) r_idx +
                φ₀ :=
            (vec_congr (shiftVolt φ₀ (emb q₄).1) (by simp; omega)).trans hR
          rw [hR']
          rcases Fin.eq_zero_or_eq_succ r_idx with hr0 | ⟨r', hr'⟩
          · have hdiv : (idx.1 - m) / 2 = 0 := by
              simpa [r_idx] using congrArg Fin.val hr0
            rw [hr0, Fin.cases_zero, zero_add]
            dsimp only [φ₀]; rw [elecVolt_apply]
            dsimp only [x_e, vecRight_apply, vecCast_apply]
            exact vec_congr x (by simp; omega)
          · have hdiv : (idx.1 - m) / 2 = r'.1 + 1 := by
              simpa [r_idx] using congrArg Fin.val hr'
            rw [hr', Fin.cases_succ]
            have hr := (hin_all r').1
            rw [h_ref0, ← h_w4_Δφ r'] at hr
            have hx_eq : elecVolt (vecCast (semObj_replicate_elec o')
                (vecRight (vecCast (semObj_append _ _)
                  (vecRight (vecCast (semObj_append _ _) w₁))))) r' = x idx := by
              have h := (congrFun h1id ⟨2 + 2 * r'.1, by simp; omega⟩).symm
              rw [elecVolt_apply]
              dsimp only [vecRight_apply, vecCast_apply] at h ⊢
              exact (vec_congr w₁ (by simp; omega)).trans
                (h.trans (vec_congr x (by simp; omega)))
            rw [hx_eq] at hr
            linear_combination hr
        · simp only [Fin.val_cast, hmod, ↓reduceIte] at hR
          have hR' : shiftVolt φ₀ (emb q₄).1 idx =
              Fin.cases ((∑ s : Fin p, vecRight (m := q₁ + o') (n := p) w4L s) -
                  ∑ r : Fin o',
                    vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L) r)
                (vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L)) r_idx :=
            (vec_congr (shiftVolt φ₀ (emb q₄).1) (by simp; omega)).trans hR
          rw [hR']
          rcases Fin.eq_zero_or_eq_succ r_idx with hr0 | ⟨r', hr'⟩
          · have hdiv : (idx.1 - m) / 2 = 0 := by
              simpa [r_idx] using congrArg Fin.val hr0
            rw [hr0, Fin.cases_zero]
            have hsum_j : (∑ s : Fin p, vecRight (m := q₁ + o') (n := p) w4L s) =
                elecCurr x_e 0 + ∑ r : Fin o',
                  vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L) r := by
              rw [← h_w3_ref1, hout_sum]
              exact Finset.sum_congr rfl fun s _ ↦ h_w4_j s
            rw [hsum_j]
            have hxi : x idx = elecCurr x_e 0 := by
              rw [elecCurr_apply]; dsimp only [x_e, vecRight_apply, vecCast_apply]
              have hmod1 : 1 % (2 * (o' + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
              exact vec_congr x (by simp [hmod1]; omega)
            rw [hxi]; ring
          · have hdiv : (idx.1 - m) / 2 = r'.1 + 1 := by
              simpa [r_idx] using congrArg Fin.val hr'
            rw [hr', Fin.cases_succ]
            have hr := (hin_all r').2
            rw [← h_w4_im r'] at hr
            have hxi : elecCurr (vecCast (semObj_replicate_elec o')
                (vecRight (vecCast (semObj_append _ _)
                  (vecRight (vecCast (semObj_append _ _) w₁))))) r' = x idx := by
              have h := (congrFun h1id ⟨2 + (2 * r'.1 + 1), by simp; omega⟩).symm
              rw [elecCurr_apply]
              dsimp only [vecRight_apply, vecCast_apply] at h ⊢
              exact (vec_congr w₁ (by simp; omega)).trans
                (h.trans (vec_congr x (by simp; omega)))
            exact hxi.symm.trans hr
    · ext idx
      by_cases hi : idx.1 < n
      · have hi0 : idx.1 < semObj (List.replicate n .info) := by simp [hi]
        have hL := congrFun (vecLeft_shiftVolt (u := List.replicate n .info)
            (v := List.replicate p .elec) φ₀ (emb q₄).2) ⟨idx.1, hi0⟩
        rw [shiftVolt_replicate_info] at hL
        simp only [emb, q₄, LinearMap.coe_mk, AddHom.coe_mk] at hL
        dsimp only [vecLeft_apply, vecCast_apply] at hL
        rw [vecAppend_apply_lt _ _ _ (by simp [hi])] at hL
        exact (vec_congr y (by simp)).trans (hL.symm.trans (vec_congr _ (by simp)))
      · have hi' : idx.1 - n < 2 * p := by
          have h1 : idx.1 < n + 2 * p := by simpa using idx.2
          omega
        have hR := congrFun (vecRight_shiftVolt (u := List.replicate n .info)
            (v := List.replicate p .elec) φ₀ (emb q₄).2)
          ⟨idx.1 - n, by rw [semObj_replicate_elec]; exact hi'⟩
        have htail_eq : vecRight (vecCast (semObj_append (List.replicate n .info)
              (List.replicate p .elec)) (emb q₄).2) =
            vecCast (semObj_replicate_elec p).symm
              (elecPack
                (vecRight (m := m + o') (n := p)
                  (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L)))
                (vecRight (m := q₁ + o') (n := p) w4L)) := by
          ext k
          simp only [emb, q₄, LinearMap.coe_mk, AddHom.coe_mk]
          dsimp only [vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp)]
          exact vec_congr (elecPack _ _) (by simp)
        rw [htail_eq, shiftVolt_replicate_elec] at hR
        let s : Fin p := ⟨(idx.1 - n) / 2, by omega⟩
        have hs := hout_all s
        have h5 := congrFun h5id ⟨idx.1 - n, by rw [semObj_replicate_elec]; exact hi'⟩
        dsimp only [vecRight_apply, vecCast_apply] at hR h5 ⊢
        rw [elecPack_apply] at hR
        by_cases hmod : (idx.1 - n) % 2 = 0
        · simp only [Fin.val_cast, hmod, ↓reduceIte] at hR
          have hR' : shiftVolt φ₀ (emb q₄).2 idx =
              vecRight (m := m + o') (n := p)
                (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p) w4L)) s + φ₀ :=
            (vec_congr (shiftVolt φ₀ (emb q₄).2) (by simp; omega)).trans hR
          have hφ : elecVolt (vecCast (semObj_replicate_elec p)
              (vecRight (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₄_c))))) s = y idx := by
            rw [elecVolt_apply]; dsimp only [w₄_c, vecRight_apply, vecCast_apply]
            exact (vec_congr w₄ (by simp [s]; omega)).trans
              (h5.trans (vec_congr y (by simp; omega)))
          rw [hR', h_w4_Δψ s, add_comm, ← h_w3_ref0, ← hs.1, hφ]
        · simp only [Fin.val_cast, hmod, ↓reduceIte] at hR
          have hR' : shiftVolt φ₀ (emb q₄).2 idx = vecRight (m := q₁ + o') (n := p) w4L s :=
            (vec_congr (shiftVolt φ₀ (emb q₄).2) (by simp; omega)).trans hR
          have hi_eq : elecCurr (vecCast (semObj_replicate_elec p)
              (vecRight (vecCast (semObj_append _ _)
                (vecRight (vecCast (semObj_append _ _) w₄_c))))) s = y idx := by
            rw [elecCurr_apply]; dsimp only [w₄_c, vecRight_apply, vecCast_apply]
            exact (vec_congr w₄ (by simp [s]; omega)).trans
              (h5.trans (vec_congr y (by simp; omega)))
          rw [hR', h_w4_j s, ← hs.2, hi_eq]
  · intro hR
    let a : Fin m → RatFunc ℝ :=
      vecCast (semObj_replicate_info m) (vecLeft (vecCast (semObj_append _ _) x))
    let x_e : Fin (2 * (o' + 1)) → RatFunc ℝ :=
      vecCast (semObj_replicate_elec (o' + 1)) (vecRight (vecCast (semObj_append _ _) x))
    let φ₀ : RatFunc ℝ := elecVolt x_e 0
    let i₀ : RatFunc ℝ := elecCurr x_e 0
    let Δφ : Fin o' → RatFunc ℝ := fun r ↦ φ₀ - elecVolt x_e r.succ
    let im : Fin o' → RatFunc ℝ := fun r ↦ elecCurr x_e r.succ
    let b : Fin n → RatFunc ℝ :=
      vecCast (semObj_replicate_info n) (vecLeft (vecCast (semObj_append _ _) y))
    let y_e : Fin (2 * p) → RatFunc ℝ :=
      vecCast (semObj_replicate_elec p) (vecRight (vecCast (semObj_append _ _) y))
    let Δψ : Fin p → RatFunc ℝ := fun s ↦ elecVolt y_e s - φ₀
    let j : Fin p → RatFunc ℝ := elecCurr y_e
    have hcons : i₀ + ∑ r : Fin o', im r = ∑ s : Fin p, j s := by
      have hc := hcur x y hR
      rw [sumCurrents_append, sumCurrents_append, sumCurrents_replicate_info,
        sumCurrents_replicate_info, zero_add, zero_add] at hc
      have hxe : vecRight (vecCast (semObj_append _ _) x) =
          vecCast (semObj_replicate_elec (o' + 1)).symm
            (elecPack (elecVolt x_e) (elecCurr x_e)) := by
        ext k; dsimp only [x_e, vecCast_apply]
        rw [elecPack_elecVolt_elecCurr]
        exact vec_congr (vecRight (vecCast (semObj_append _ _) x)) (by simp)
      have hye : vecRight (vecCast (semObj_append _ _) y) =
          vecCast (semObj_replicate_elec p).symm (elecPack (elecVolt y_e) (elecCurr y_e)) := by
        ext k; dsimp only [y_e, vecCast_apply]
        rw [elecPack_elecVolt_elecCurr]
        exact vec_congr (vecRight (vecCast (semObj_append _ _) y)) (by simp)
      rw [hxe, hye, sumCurrents_replicate_elec, sumCurrents_replicate_elec, Fin.sum_univ_succ] at hc
      exact hc
    let pre : Fin q₁ → RatFunc ℝ := vecAppend (vecAppend a Δφ) Δψ
    let w₁ : Fin (semObj (List.replicate (q₁ + p) .info ++
        (List.replicate o' .info ++ [.elec] ++ List.replicate o' .elec))) → RatFunc ℝ :=
      vecCast (by simp; omega) (vecAppend (vecAppend (vecAppend pre Δψ) Δφ) x_e)
    let w₂ : Fin (semObj (List.replicate (q₁ + p) .info ++
        (List.replicate o' .info ++ [.elec]))) → RatFunc ℝ :=
      vecCast (by simp; omega)
        (vecAppend (vecAppend (vecAppend pre Δψ) im) (vec2 φ₀ (i₀ + ∑ r : Fin o', im r)))
    let w₃ : Fin (semObj (List.replicate (q₁ + o') .info ++
        (List.replicate p .info ++ [.elec]))) → RatFunc ℝ :=
      vecCast (by simp; omega)
        (vecAppend (vecAppend (vecAppend pre im) Δψ) (vec2 φ₀ (i₀ + ∑ r : Fin o', im r)))
    let w₄ : Fin (semObj (List.replicate (q₁ + o' + p) .info ++ List.replicate p .elec)) →
        RatFunc ℝ :=
      vecCast (by simp) (vecAppend (vecAppend (vecAppend pre im) j) y_e)
    refine ⟨w₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨(hCgen_eval _ _).mpr (LinRel.mem_toAffRel_iff.mpr ⟨?_, ?_, ?_⟩),
          mem_eval_circ_id.mpr ?_⟩),
      w₂, mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr ?_, (mem_eval_inPortHarness o').mpr ⟨?_, ?_, ?_⟩⟩,
      w₃, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr ?_, mem_eval_circ_tensor.mpr
          ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_circ_id.mpr ?_⟩⟩),
      w₄, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr ?_, (mem_eval_outPortHarness p).mpr ⟨?_, ?_⟩⟩),
      mem_eval_circ_tensor.mpr
        ⟨(hCrel_eval _ _).mpr (AffineSubspace.mem_comap.mpr ?_), mem_eval_circ_id.mpr ?_⟩⟩
    · ext i; dsimp only [w₁, pre, a, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
        vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
        vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
        vecAppend_apply_lt _ _ _ (by simp; omega),
        vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr x (by simp)
    · ext r; dsimp only [w₁, pre, vecLeft_apply, vecRight_apply, vecCast_apply]
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
          vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
          vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
          vecAppend_apply_lt _ _ _ (by simp),
          vecAppend_apply_ge _ _ _ (by simp)]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr Δφ (by simp)
    · ext s; dsimp only [w₁, pre, vecLeft_apply, vecRight_apply, vecCast_apply]
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
          vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
          vecAppend_apply_lt _ _ _ (by simp [q₁]),
          vecAppend_apply_ge _ _ _ (by simp)]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp),
          vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr Δψ (by simp)
    · ext k; dsimp only [w₁, x_e, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr x (by simp)
    · ext k; dsimp only [w₁, w₂, vecLeft_apply, vecCast_apply]
      have hk : k.1 < q₁ + p := by simpa [semObj_replicate_info] using k.2
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp [hk])]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp [hk])]
      exact vec_congr (vecAppend pre Δψ) (by simp)
    · dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
      conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
      conv_rhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
      refine (vec_congr (vec2 φ₀ (i₀ + ∑ r : Fin o', im r)) (j := 0) (by simp)).trans ?_
      dsimp only [φ₀]; rw [elecVolt_apply]
      exact (vec_congr x_e (j := ⟨0, by omega⟩) (by simp)).symm
    · dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
      conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
      conv_rhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
      refine (vec_congr (vec2 φ₀ (i₀ + ∑ r : Fin o', im r)) (j := 1) (by simp; omega)).trans ?_
      change i₀ + ∑ r : Fin o', im r = _
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [i₀]; rw [elecCurr_apply]
        exact (vec_congr x_e (j := ⟨1, by omega⟩) (by simp; omega)).symm
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr im (by simp)
    · intro r
      constructor
      · rw [elecVolt_apply]
        dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
        conv_lhs =>
          arg 1
          rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        conv_lhs =>
          arg 2
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        conv_rhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
        refine (congrArg₂ (· + ·)
            (vec_congr x_e (j := ⟨2 * r.succ.1, by omega⟩) (by simp; omega))
            (vec_congr Δφ (j := r) (by simp))).trans ?_
        dsimp only [Δφ, φ₀]
        rw [elecVolt_apply, elecVolt_apply]
        have hring : x_e ⟨2 * r.succ.1, by omega⟩ +
            (x_e ⟨2 * (0 : Fin (o' + 1)).1, by omega⟩ - x_e ⟨2 * r.succ.1, by omega⟩) =
            x_e ⟨2 * (0 : Fin (o' + 1)).1, by omega⟩ := by ring
        exact hring.trans (vec_congr x_e (by simp)).symm
      · rw [elecCurr_apply]
        dsimp only [w₁, w₂, vecLeft_apply, vecRight_apply, vecCast_apply]
        conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        conv_rhs =>
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr x_e (j := ⟨2 * r.succ.1 + 1, by omega⟩) (by simp; omega)).trans ?_
        exact (by dsimp only [im]; rw [elecCurr_apply] :
            x_e ⟨2 * r.succ.1 + 1, by omega⟩ = im r).trans
          (vec_congr im (j := r) (by simp)).symm
    · ext k; dsimp only [w₂, w₃, vecLeft_apply, vecCast_apply]
      have hk : k.1 < q₁ := by simpa [semObj_replicate_info] using k.2
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp [hk])]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp [hk])]
      exact vec_congr pre (by simp)
    · ext s; dsimp only [w₂, w₃, vecLeft_apply, vecRight_apply, vecCast_apply]
      have hs : s.1 < p := by simpa [semObj_replicate_info] using s.2
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_ge _ _ _ (by simp)]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr Δψ (by simp; omega)
    · ext r; dsimp only [w₂, w₃, vecLeft_apply, vecRight_apply, vecCast_apply]
      have hr : r.1 < o' := by simpa [semObj_replicate_info] using r.2
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_ge _ _ _ (by simp)]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_lt _ _ _ (by simp; omega),
          vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr im (by simp; omega)
    · ext k; fin_cases k <;>
      · dsimp only [w₂, w₃, vecRight_apply, vecCast_apply]
        conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        conv_rhs => rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        exact vec_congr (vec2 _ _) (by simp; omega)
    · ext k; dsimp only [w₃, w₄, vecLeft_apply, vecCast_apply]
      have hk : k.1 < q₁ + o' := by simpa [semObj_replicate_info] using k.2
      conv_lhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp [hk])]
      conv_rhs =>
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp [hk])]
      exact vec_congr (vecAppend pre im) (by simp)
    · dsimp only [w₃, w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      refine (vec_congr (vec2 φ₀ (i₀ + ∑ r : Fin o', im r)) (j := 1) (by simp; omega)).trans ?_
      change i₀ + ∑ r : Fin o', im r = _
      rw [hcons]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr j (by simp)
    · intro s
      constructor
      · rw [elecVolt_apply]
        dsimp only [w₃, w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
        conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
        conv_rhs =>
          arg 1
          rw [vecAppend_apply_ge _ _ _ (by simp)]
        conv_rhs =>
          arg 2
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr y_e (j := ⟨2 * s.1, by omega⟩) (by simp; omega)).trans ?_
        have hring : y_e ⟨2 * s.1, by omega⟩ =
            φ₀ + (y_e ⟨2 * s.1, by omega⟩ - φ₀) := by ring
        refine hring.trans (congrArg₂ (· + ·)
          (vec_congr (vec2 φ₀ (i₀ + ∑ r : Fin o', im r)) (j := 0) (by simp)).symm ?_)
        exact (by dsimp only [Δψ]; rw [elecVolt_apply] :
            y_e ⟨2 * s.1, by omega⟩ - φ₀ = Δψ s).trans
          (vec_congr Δψ (j := s) (by simp)).symm
      · rw [elecCurr_apply]
        dsimp only [w₃, w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
        conv_lhs => rw [vecAppend_apply_ge _ _ _ (by simp)]
        conv_rhs =>
          rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr y_e (j := ⟨2 * s.1 + 1, by omega⟩) (by simp; omega)).trans ?_
        exact (by dsimp only [j]; rw [elecCurr_apply] :
            y_e ⟨2 * s.1 + 1, by omega⟩ = j s).trans
          (vec_congr j (j := s) (by simp)).symm
    · have hshift := hpot (-φ₀) x y hR
      convert hshift using 2
      · dsimp only [LinearMap.coe_toAffineMap]
        ext idx
        by_cases hi : idx.1 < m
        · have hi0 : idx.1 < semObj (List.replicate m .info) := by simp [hi]
          have hL := congrFun (vecLeft_shiftVolt (u := List.replicate m .info)
              (v := List.replicate (o' + 1) .elec) (-φ₀) x) ⟨idx.1, hi0⟩
          rw [shiftVolt_replicate_info] at hL
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, emb, w₄, pre, a,
            vecLeft_apply, vecCast_apply] at hL ⊢
          rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
          dsimp only [vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
            vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
            vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
            vecAppend_apply_lt _ _ _ (by simp; omega),
            vecAppend_apply_lt _ _ _ (by simp [hi])]
          exact (vec_congr x (by simp)).trans (hL.symm.trans (vec_congr _ (by simp)))
        · have hi' : idx.1 - semObj (List.replicate m .info) < 2 * (o' + 1) := by
            have h1 : idx.1 < m + 2 * (o' + 1) := by simpa using idx.2
            have h2 : semObj (List.replicate m .info) = m := semObj_replicate_info m
            omega
          have hR_x := congrFun (vecRight_shiftVolt (u := List.replicate m .info)
              (v := List.replicate (o' + 1) .elec) (-φ₀) x)
            ⟨idx.1 - semObj (List.replicate m .info), by rw [semObj_replicate_elec]; exact hi'⟩
          have hxe : vecRight (vecCast (semObj_append _ _) x) =
              vecCast (semObj_replicate_elec (o' + 1)).symm
                (elecPack (elecVolt x_e) (elecCurr x_e)) := by
            ext k; dsimp only [x_e, vecCast_apply]
            rw [elecPack_elecVolt_elecCurr]
            exact vec_congr (vecRight (vecCast (semObj_append _ _) x)) (by simp)
          rw [hxe, shiftVolt_replicate_elec] at hR_x
          have hw4_Δφ : vecRight (m := m) (n := o') (vecLeft (m := m + o') (n := p)
              (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p)
                (vecCast (semObj_replicate_info (q₁ + o' + p))
                  (vecLeft (vecCast (semObj_append _ _) w₄)))))) = Δφ := by
            ext r; dsimp only [w₄, pre, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
              vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
              vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
              vecAppend_apply_lt _ _ _ (by simp),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr Δφ (by simp)
          have hw4_im : vecRight (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p)
              (vecCast (semObj_replicate_info (q₁ + o' + p))
                (vecLeft (vecCast (semObj_append _ _) w₄)))) = im := by
            ext r; dsimp only [w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp; omega),
              vecAppend_apply_lt _ _ _ (by simp),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr im (by simp)
          have hw4_j : vecRight (m := q₁ + o') (n := p)
              (vecCast (semObj_replicate_info (q₁ + o' + p))
                (vecLeft (vecCast (semObj_append _ _) w₄))) = j := by
            ext s; dsimp only [w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr j (by simp)
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, emb, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), hw4_Δφ, hw4_im, hw4_j]
          have hR_x' : shiftVolt (-φ₀) x idx =
              elecPack (fun s ↦ elecVolt x_e s + -φ₀) (elecCurr x_e)
                ⟨idx.1 - semObj (List.replicate m .info), hi'⟩ :=
            (vec_congr (shiftVolt (-φ₀) x) (by simp; omega)).trans hR_x
          rw [hR_x']
          dsimp only [vecCast_apply]; simp only [elecPack_apply, Fin.val_cast]
          generalize (⟨(idx.1 - semObj (List.replicate m .info)) / 2, by omega⟩ : Fin (o' + 1)) =
            r_idx
          by_cases hmod : (idx.1 - semObj (List.replicate m .info)) % 2 = 0
          · simp only [hmod, ↓reduceIte]
            refine Fin.cases ?_ (fun r' ↦ ?_) r_idx
            · simp only [Fin.cases_zero]; dsimp only [φ₀]; ring
            · simp only [Fin.cases_succ]; dsimp only [Δφ]; ring
          · simp only [hmod, ↓reduceIte]
            refine Fin.cases ?_ (fun r' ↦ ?_) r_idx
            · simp only [Fin.cases_zero]; rw [← hcons]; dsimp only [i₀]; ring
            · simp only [Fin.cases_succ]; rfl
      · dsimp only [LinearMap.coe_toAffineMap]
        ext idx
        by_cases hi : idx.1 < n
        · have hi0 : idx.1 < semObj (List.replicate n .info) := by simp [hi]
          have hL := congrFun (vecLeft_shiftVolt (u := List.replicate n .info)
              (v := List.replicate p .elec) (-φ₀) y) ⟨idx.1, hi0⟩
          rw [shiftVolt_replicate_info] at hL
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, emb, vecLeft_apply, vecCast_apply] at hL ⊢
          rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
          exact (vec_congr y (by simp)).trans (hL.symm.trans (vec_congr _ (by simp)))
        · have hi' : idx.1 - semObj (List.replicate n .info) < 2 * p := by
            have h1 : idx.1 < n + 2 * p := by simpa using idx.2
            have h2 : semObj (List.replicate n .info) = n := semObj_replicate_info n
            omega
          have hR_y := congrFun (vecRight_shiftVolt (u := List.replicate n .info)
              (v := List.replicate p .elec) (-φ₀) y)
            ⟨idx.1 - semObj (List.replicate n .info), by rw [semObj_replicate_elec]; exact hi'⟩
          have hye : vecRight (vecCast (semObj_append _ _) y) =
              vecCast (semObj_replicate_elec p).symm (elecPack (elecVolt y_e) (elecCurr y_e)) := by
            ext k; dsimp only [y_e, vecCast_apply]
            rw [elecPack_elecVolt_elecCurr]
            exact vec_congr (vecRight (vecCast (semObj_append _ _) y)) (by simp)
          rw [hye, shiftVolt_replicate_elec] at hR_y
          have hw4_Δψ : vecRight (m := m + o') (n := p)
              (vecLeft (m := q₁) (n := o') (vecLeft (m := q₁ + o') (n := p)
                (vecCast (semObj_replicate_info (q₁ + o' + p))
                  (vecLeft (vecCast (semObj_append _ _) w₄))))) = Δψ := by
            ext s; dsimp only [w₄, pre, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
              vecAppend_apply_lt _ _ _ (by simp [q₁]; omega),
              vecAppend_apply_lt _ _ _ (by simp [q₁]),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr Δψ (by simp)
          have hw4_j : vecRight (m := q₁ + o') (n := p)
              (vecCast (semObj_replicate_info (q₁ + o' + p))
                (vecLeft (vecCast (semObj_append _ _) w₄))) = j := by
            ext s; dsimp only [w₄, vecLeft_apply, vecRight_apply, vecCast_apply]
            rw [vecAppend_apply_lt _ _ _ (by simp),
              vecAppend_apply_ge _ _ _ (by simp)]
            exact vec_congr j (by simp)
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, emb, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega), hw4_Δψ, hw4_j]
          have hR_y' : shiftVolt (-φ₀) y idx =
              elecPack (fun s ↦ elecVolt y_e s + -φ₀) (elecCurr y_e)
                ⟨idx.1 - semObj (List.replicate n .info), hi'⟩ :=
            (vec_congr (shiftVolt (-φ₀) y) (by simp; omega)).trans hR_y
          rw [hR_y']
          dsimp only [Δψ, j, vecCast_apply]; simp only [elecPack_apply, Fin.val_cast]
          split_ifs
          · ring
          · rfl
    · ext k; dsimp only [w₄, y_e, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact vec_congr y (by simp)

/-- **Theorem `thm:expressivity` (Expressivity Theorem; `main.tex:966-975`, Appendix A.4
`main.tex:1188-1222`)**: using ONLY basic circuit elements, meters, and controlled sources
(`EECirc.IsTextbookCircuit`, with no raw `GAA` generators or impedance boxes), we can express
every affine relation `R : AffRel (RatFunc ℝ) (semObj u) (semObj v)` that respects
**Proposition `prop:relativePotentials`** and **Proposition `prop:conservationCurrents`**. -/
theorem expressivity_theorem {u v : List WireType}
    (R : AffRel (RatFunc ℝ) (semObj u) (semObj v))
    (hpot : RespectsRelativePotentials R)
    (hcur : RespectsConservationCurrents R) :
    ∃ C : EECirc u v, C.IsTextbookCircuit ∧ C.eval = R := by
  let R_sorted : AffRel (RatFunc ℝ)
      (semObj (List.replicate (numInfo u) .info ++ List.replicate (numElec u) .elec))
      (semObj (List.replicate (numInfo v) .info ++ List.replicate (numElec v) .elec)) :=
    AffRel.comp (fromSortedCirc u).eval (AffRel.comp R (toSortedCirc v).eval)
  have hpot_s : RespectsRelativePotentials R_sorted := by
    intro δ x y h
    rw [AffRel.mem_comp_iff] at h ⊢
    rcases h with ⟨a, ha, h2⟩
    rw [AffRel.mem_comp_iff] at h2
    rcases h2 with ⟨b, hab, hb⟩
    refine ⟨shiftVolt δ a, relativity_of_potentials (fromSortedCirc u) δ x a ha, ?_⟩
    rw [AffRel.mem_comp_iff]
    exact ⟨shiftVolt δ b, hpot δ a b hab, relativity_of_potentials (toSortedCirc v) δ b y hb⟩
  have hcur_s : RespectsConservationCurrents R_sorted := by
    intro x y h
    rw [AffRel.mem_comp_iff] at h
    rcases h with ⟨a, ha, h2⟩
    rw [AffRel.mem_comp_iff] at h2
    rcases h2 with ⟨b, hab, hb⟩
    exact (conservation_of_currents (fromSortedCirc u) x a ha).trans
      ((hcur a b hab).trans (conservation_of_currents (toSortedCirc v) b y hb))
  have hsorted : ∃ C_s : EECirc
      (List.replicate (numInfo u) .info ++ List.replicate (numElec u) .elec)
      (List.replicate (numInfo v) .info ++ List.replicate (numElec v) .elec),
      C_s.IsTextbookCircuit ∧ C_s.eval = R_sorted := by
    rcases Nat.eq_zero_or_pos (numElec u) with ho | hpos
    · let castIn0 : EECirc (List.replicate (numInfo u) .info)
          (List.replicate (numInfo u) .info ++ List.replicate (numElec u) .elec) :=
        .castHom rfl (by simp [ho]) (.id _)
      let R₀ : AffRel (RatFunc ℝ) (semObj (List.replicate (numInfo u) .info))
          (semObj (List.replicate (numInfo v) .info ++ List.replicate (numElec v) .elec)) :=
        AffRel.comp castIn0.eval R_sorted
      have hpot₀ : RespectsRelativePotentials R₀ := by
        intro δ x y h
        rw [AffRel.mem_comp_iff] at h ⊢
        rcases h with ⟨z, hz, hRs⟩
        exact ⟨shiftVolt δ z, relativity_of_potentials _ δ x z hz, hpot_s δ z y hRs⟩
      have hcur₀ : RespectsConservationCurrents R₀ := by
        intro x y h
        rw [AffRel.mem_comp_iff] at h
        rcases h with ⟨z, hz, hRs⟩
        exact (conservation_of_currents _ x z hz).trans (hcur_s z y hRs)
      obtain ⟨C₀, hC₀_tb, hC₀_eval⟩ := expressivity_sorted_zero R₀ hpot₀ hcur₀
      refine ⟨C₀.castHom (by simp [ho]) rfl,
        EECirc.isTextbookCircuit_castHom _ _ hC₀_tb, ?_⟩
      ext ⟨x, y⟩
      rw [mem_eval_circ_castHom, hC₀_eval, AffRel.mem_comp_iff]
      simp only [castIn0, mem_eval_circ_castHom, mem_eval_circ_id]
      constructor
      · rintro ⟨z, hz, hRs⟩
        have hxz : z = x := by
          ext i; have hi := congrFun hz (Fin.cast (by simp [ho]) i)
          dsimp only [vecCast_apply] at hi
          exact (vec_congr z (by simp)).trans (hi.symm.trans (vec_congr x (by simp)))
        rw [← hxz]; exact hRs
      · intro hRs
        exact ⟨x, by ext i; dsimp only [vecCast_apply]; exact vec_congr x (by simp), hRs⟩
    · obtain ⟨o', ho⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      let castIn : EECirc (List.replicate (numInfo u) .info ++ List.replicate (o' + 1) .elec)
          (List.replicate (numInfo u) .info ++ List.replicate (numElec u) .elec) :=
        .castHom rfl (by rw [ho]) (.id _)
      let R₁ : AffRel (RatFunc ℝ)
          (semObj (List.replicate (numInfo u) .info ++ List.replicate (o' + 1) .elec))
          (semObj (List.replicate (numInfo v) .info ++ List.replicate (numElec v) .elec)) :=
        AffRel.comp castIn.eval R_sorted
      have hpot₁ : RespectsRelativePotentials R₁ := by
        intro δ x y h
        rw [AffRel.mem_comp_iff] at h ⊢
        rcases h with ⟨z, hz, hRs⟩
        exact ⟨shiftVolt δ z, relativity_of_potentials _ δ x z hz, hpot_s δ z y hRs⟩
      have hcur₁ : RespectsConservationCurrents R₁ := by
        intro x y h
        rw [AffRel.mem_comp_iff] at h
        rcases h with ⟨z, hz, hRs⟩
        exact (conservation_of_currents _ x z hz).trans (hcur_s z y hRs)
      obtain ⟨C₁, hC₁_tb, hC₁_eval⟩ := expressivity_sorted_succ R₁ hpot₁ hcur₁
      refine ⟨C₁.castHom (by rw [ho]) rfl,
        EECirc.isTextbookCircuit_castHom _ _ hC₁_tb, ?_⟩
      ext ⟨x, y⟩
      rw [mem_eval_circ_castHom, hC₁_eval, AffRel.mem_comp_iff]
      simp only [castIn, mem_eval_circ_castHom, mem_eval_circ_id]
      constructor
      · rintro ⟨z, hz, hRs⟩
        have hxz : z = x := by
          ext i; have hi := congrFun hz (Fin.cast (by rw [ho]) i)
          dsimp only [vecCast_apply] at hi
          exact (vec_congr z (by simp)).trans (hi.symm.trans (vec_congr x (by simp)))
        rw [← hxz]; exact hRs
      · intro hRs
        exact ⟨x, by ext i; dsimp only [vecCast_apply]; exact vec_congr x (by simp), hRs⟩
  obtain ⟨C_s, hC_s_tb, hC_s_eval⟩ := hsorted
  refine ⟨.comp (toSortedCirc u) (.comp C_s (fromSortedCirc v)),
    .comp (isTextbookCircuit_toSortedCirc u)
      (.comp hC_s_tb (isTextbookCircuit_fromSortedCirc v)), ?_⟩
  ext ⟨x, y⟩
  simp only [EECirc.eval_comp, hC_s_eval, R_sorted]
  have hL : AffRel.comp (toSortedCirc u).eval (fromSortedCirc u).eval = AffRel.id (semObj u) := by
    rw [← EECirc.eval_comp, toSorted_comp_fromSorted, EECirc.eval_id]
  have hR : AffRel.comp (toSortedCirc v).eval (fromSortedCirc v).eval = AffRel.id (semObj v) := by
    rw [← EECirc.eval_comp, toSorted_comp_fromSorted, EECirc.eval_id]
  rw [← AffRel.comp_assoc, ← AffRel.comp_assoc, hL, AffRel.id_comp, AffRel.comp_assoc, hR,
    AffRel.comp_id]

end ExpressivityTheorem

end

end Papers.arxiv_2106_07763
