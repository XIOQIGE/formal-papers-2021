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

public import Papers.arxiv_2106_07763.Structural

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Expressivity on Information Wires and Measurement-Controlled Sources (Section 5.2, Part 1)

This module formalizes the realization of every `GAA (RatFunc ℝ)` generator as an
`EECirc.IsTextbookCircuit` (using only basic circuit elements, meters, and controlled sources —
no raw `GAA` generators or impedance boxes), together with the measurement-controlled source
constructions from Section 5.2 of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`, `main.tex:910-998`):

- Every generator of `GAA (RatFunc ℝ)` (`bunit`, `wunit`, `bcounit`, `wcounit`, `bcomult`,
  `bmult`, `wmult`, `wcomult`, `one`, `antipode`, `scalar f`, `coscalar f`) is explicitly built
  as an `EECirc.IsTextbookCircuit`.
- `exists_textbookCircuit_ofGAA` and `expressivity_info`: every `GAA (RatFunc ℝ)` diagram and
  every affine relation on information wires is denoted by an `EECirc.IsTextbookCircuit`.
- `vccsource` and `ccvsource`: textbook voltage-controlled current source and current-controlled
  voltage source constructions (`main.tex:984-990`).
-/

namespace Papers.arxiv_2106_07763

public section

section ClosureCombinators

private theorem mem_eval_cup' {u : Fin 0 → RatFunc ℝ} {v : Fin 4 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.comp .circunit .junction).eval ↔ v 0 = v 2 ∧ v 1 + v 3 = 0 := by
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨w, hw, hj⟩
    rw [mem_eval_circunit] at hw
    have ⟨h0, h2, hi⟩ := mem_eval_junction.mp hj
    exact ⟨h0.trans h2.symm, by rw [← hi, hw]⟩
  · rintro ⟨hphi, hi⟩
    exact ⟨![v 0, 0], mem_eval_circunit.mpr rfl, mem_eval_junction.mpr ⟨rfl, hphi.symm, hi.symm⟩⟩

private theorem mem_eval_cap' {u : Fin 4 → RatFunc ℝ} {v : Fin 0 → RatFunc ℝ} :
    (u, v) ∈ (EECirc.comp .cojunction .circcounit).eval ↔ u 0 = u 2 ∧ u 1 + u 3 = 0 := by
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨w, hcoj, hw⟩
    rw [mem_eval_circcounit] at hw
    have ⟨h0, h2, hi⟩ := mem_eval_cojunction.mp hcoj
    exact ⟨h0.trans h2.symm, by rw [← hi, hw]⟩
  · rintro ⟨hphi, hi⟩
    exact ⟨![u 0, 0], mem_eval_cojunction.mpr ⟨rfl, hphi.symm, hi.symm⟩,
      mem_eval_circcounit.mpr rfl⟩

/-- Close the trailing electrical wire of `C : EECirc (u ++ [.elec]) (v ++ [.elec])` in a feedback
loop using `cup`, `wire`, and `cap`. -/
def loopInfo {u v : List WireType} (C : EECirc (u ++ [.elec]) (v ++ [.elec])) : EECirc u v :=
  .comp
    (.castHom (by simp) (by simp) (.tensor (.id u) (.comp .circunit .junction)) :
      EECirc u (u ++ [.elec, .elec]))
    (.comp
      (.castHom (by simp) (by simp) (.tensor C (.id [.elec])) :
        EECirc (u ++ [.elec, .elec]) (v ++ [.elec, .elec]))
      (.castHom (by simp) (by simp) (.tensor (.id v) (.comp .cojunction .circcounit)) :
        EECirc (v ++ [.elec, .elec]) v))

theorem isTextbookCircuit_loopInfo {u v : List WireType}
    {C : EECirc (u ++ [.elec]) (v ++ [.elec])} (hC : C.IsTextbookCircuit) :
    (loopInfo C).IsTextbookCircuit := by
  dsimp only [loopInfo]
  exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id u) (.comp .circunit .junction)))
    (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor hC (.id [.elec])))
      (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id v) (.comp .cojunction .circcounit))))

theorem mem_eval_loopInfo {u v : List WireType} (C : EECirc (u ++ [.elec]) (v ++ [.elec]))
    {a : Fin (semObj u) → RatFunc ℝ} {b : Fin (semObj v) → RatFunc ℝ} :
    (a, b) ∈ (loopInfo C).eval ↔
      ∃ φ i : RatFunc ℝ,
        (vecCast (semObj_append u [.elec]).symm (vecAppend a (vec2 φ i)),
          vecCast (semObj_append v [.elec]).symm (vecAppend b (vec2 φ i))) ∈ C.eval := by
  dsimp only [loopInfo]
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨w₁, h1, h23⟩
    rw [mem_eval_circ_comp] at h23
    rcases h23 with ⟨w₂, h2, h3⟩
    rw [mem_eval_circ_castHom] at h1 h2 h3
    have ⟨h1id', h1cup'⟩ := mem_eval_circ_tensor.mp h1
    have h1id := mem_eval_circ_id.mp h1id'
    have ⟨hcup_phi, hcup_i⟩ := mem_eval_cup'.mp h1cup'
    have ⟨hC, hW'⟩ := mem_eval_circ_tensor.mp h2
    have hW := mem_eval_circ_id.mp hW'
    have hW_phi := congrFun hW 0
    have hW_i := congrFun hW 1
    have ⟨h3id', h3cap'⟩ := mem_eval_circ_tensor.mp h3
    have h3id := mem_eval_circ_id.mp h3id'
    have ⟨hcap_phi, hcap_i⟩ := mem_eval_cap'.mp h3cap'
    let φ : RatFunc ℝ := vecRight (vecCast (semObj_append u [.elec, .elec]) w₁) 0
    let i : RatFunc ℝ := vecRight (vecCast (semObj_append u [.elec, .elec]) w₁) 1
    refine ⟨φ, i, ?_⟩
    have hphi_eq : vecRight (vecCast (semObj_append v [.elec, .elec]) w₂) 0 = φ := by
      have ha : vecRight (vecCast (semObj_append u [.elec, .elec]) w₁) 2 = φ := hcup_phi.symm
      have hb : vecRight (vecCast (semObj_append u [.elec, .elec]) w₁) 2 =
          vecRight (vecCast (semObj_append v [.elec, .elec]) w₂) 2 := by
        dsimp only [vecRight_apply, vecCast_apply] at hW_phi ⊢
        exact (vec_congr w₁ (by simp)).trans (hW_phi.trans (vec_congr w₂ (by simp)))
      exact hcap_phi.trans (hb.symm.trans ha)
    have hi_eq : vecRight (vecCast (semObj_append v [.elec, .elec]) w₂) 1 = i := by
      have ha : i + vecRight (vecCast (semObj_append u [.elec, .elec]) w₁) 3 = 0 := hcup_i
      have hb : vecRight (vecCast (semObj_append u [.elec, .elec]) w₁) 3 =
          vecRight (vecCast (semObj_append v [.elec, .elec]) w₂) 3 := by
        dsimp only [vecRight_apply, vecCast_apply] at hW_i ⊢
        exact (vec_congr w₁ (by simp)).trans (hW_i.trans (vec_congr w₂ (by simp)))
      have hc : vecRight (vecCast (semObj_append v [.elec, .elec]) w₂) 1 +
          vecRight (vecCast (semObj_append v [.elec, .elec]) w₂) 3 = 0 := hcap_i
      linear_combination hc - ha + hb
    convert hC using 2
    · ext r
      dsimp only [vecLeft_apply, vecCast_apply]
      by_cases hr : r.1 < semObj u
      · rw [vecAppend_apply_lt _ _ _ (by simp [hr])]
        have h := congrFun h1id ⟨r.1, hr⟩
        dsimp only [vecLeft_apply, vecCast_apply] at h
        exact (vec_congr a (by simp)).trans (h.trans (vec_congr w₁ (by simp)))
      · rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        have hr_lt : r.1 < semObj u + 2 :=
          calc r.1 < semObj (u ++ [.elec]) := r.2
            _ = semObj u + 2 := semObj_append u [.elec]
        have h01 : r.1 = semObj u ∨ r.1 = semObj u + 1 := by omega
        rcases h01 with h0 | h1'
        · have hz : (Fin.cast (semObj_append u [.elec]) r).1 - semObj u = (0 : Fin 2).1 := by
            simp [h0]
          change vec2 φ i ⟨_, _⟩ = _
          exact (vec_congr (vec2 φ i) (j := 0) hz).trans
            (show φ = _ by
              dsimp only [φ, vecRight_apply, vecCast_apply]; exact vec_congr w₁ (by simp [h0]))
        · have hz : (Fin.cast (semObj_append u [.elec]) r).1 - semObj u = (1 : Fin 2).1 := by
            simp [h1']
          change vec2 φ i ⟨_, _⟩ = _
          exact (vec_congr (vec2 φ i) (j := 1) hz).trans
            (show i = _ by
              dsimp only [i, vecRight_apply, vecCast_apply]; exact vec_congr w₁ (by simp [h1']))
    · ext r
      dsimp only [vecLeft_apply, vecCast_apply]
      by_cases hr : r.1 < semObj v
      · rw [vecAppend_apply_lt _ _ _ (by simp [hr])]
        have h := congrFun h3id ⟨r.1, hr⟩
        dsimp only [vecLeft_apply, vecCast_apply] at h
        exact (vec_congr b (by simp)).trans (h.symm.trans (vec_congr w₂ (by simp)))
      · rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        have hr_lt : r.1 < semObj v + 2 :=
          calc r.1 < semObj (v ++ [.elec]) := r.2
            _ = semObj v + 2 := semObj_append v [.elec]
        have h01 : r.1 = semObj v ∨ r.1 = semObj v + 1 := by omega
        rcases h01 with h0 | h1'
        · have hz : (Fin.cast (semObj_append v [.elec]) r).1 - semObj v = (0 : Fin 2).1 := by
            simp [h0]
          change vec2 φ i ⟨_, _⟩ = _
          exact (vec_congr (vec2 φ i) (j := 0) hz).trans
            (hphi_eq.symm.trans (by
              dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr w₂ (by simp [h0])))
        · have hz : (Fin.cast (semObj_append v [.elec]) r).1 - semObj v = (1 : Fin 2).1 := by
            simp [h1']
          change vec2 φ i ⟨_, _⟩ = _
          exact (vec_congr (vec2 φ i) (j := 1) hz).trans
            (hi_eq.symm.trans (by
              dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr w₂ (by simp [h1'])))
  · rintro ⟨φ, i, hC⟩
    let w₁ : Fin (semObj (u ++ [.elec, .elec])) → RatFunc ℝ :=
      vecCast (semObj_append u [.elec, .elec]).symm (vecAppend a ![φ, i, φ, -i])
    let w₂ : Fin (semObj (v ++ [.elec, .elec])) → RatFunc ℝ :=
      vecCast (semObj_append v [.elec, .elec]).symm (vecAppend b ![φ, i, φ, -i])
    refine ⟨w₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr ?_, mem_eval_cup'.mpr ⟨?_, ?_⟩⟩),
      mem_eval_circ_comp.mpr ⟨w₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
          ⟨?_, mem_eval_circ_id.mpr ?_⟩),
        (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
          ⟨mem_eval_circ_id.mpr ?_, mem_eval_cap'.mpr ⟨?_, ?_⟩⟩)⟩⟩
    · ext r; dsimp only [w₁, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr a (by simp)
    · dsimp only [w₁, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      have h2 : (semObj u + 2) - semObj u = 2 := by omega
      simp [h2]
    · dsimp only [w₁, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      have h1 : (semObj u + 1) - semObj u = 1 := by omega
      have h3 : (semObj u + 3) - semObj u = 3 := by omega
      simp [h1, h3]
    · convert hC using 2
      · ext r; dsimp only [w₁, vecLeft_apply, vecCast_apply]
        by_cases hr : r.1 < semObj u
        · rw [vecAppend_apply_lt _ _ _ (by simp [hr]), vecAppend_apply_lt _ _ _ (by simp [hr])]
          exact vec_congr a (by simp)
        · rw [vecAppend_apply_ge _ _ _ (by simp; omega),
            vecAppend_apply_ge _ _ _ (by simp; omega)]
          have hr_lt : r.1 < semObj u + 2 :=
            calc r.1 < semObj (u ++ [.elec]) := r.2
              _ = semObj u + 2 := semObj_append u [.elec]
          have h01 : r.1 = semObj u ∨ r.1 = semObj u + 1 := by omega
          rcases h01 with h0 | h1'
          · simp [h0]
          · simp [h1']
      · ext r; dsimp only [w₂, vecLeft_apply, vecCast_apply]
        by_cases hr : r.1 < semObj v
        · rw [vecAppend_apply_lt _ _ _ (by simp [hr]), vecAppend_apply_lt _ _ _ (by simp [hr])]
          exact vec_congr b (by simp)
        · rw [vecAppend_apply_ge _ _ _ (by simp; omega),
            vecAppend_apply_ge _ _ _ (by simp; omega)]
          have hr_lt : r.1 < semObj v + 2 :=
            calc r.1 < semObj (v ++ [.elec]) := r.2
              _ = semObj v + 2 := semObj_append v [.elec]
          have h01 : r.1 = semObj v ∨ r.1 = semObj v + 1 := by omega
          rcases h01 with h0 | h1'
          · simp [h0]
          · simp [h1']
    · ext r; fin_cases r
      · dsimp only [w₁, w₂, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        have hu : semObj (u ++ [.elec]) + 0 - semObj u = 2 := by rw [semObj_append]; simp
        have hv : semObj (v ++ [.elec]) + 0 - semObj v = 2 := by rw [semObj_append]; simp
        simp only [Fin.val_cast, Fin.val_natAdd, hu, hv]
      · dsimp only [w₁, w₂, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp; omega), vecAppend_apply_ge _ _ _ (by simp; omega)]
        have hu : semObj (u ++ [.elec]) + 1 - semObj u = 3 := by rw [semObj_append]; simp; omega
        have hv : semObj (v ++ [.elec]) + 1 - semObj v = 3 := by rw [semObj_append]; simp; omega
        simp only [Fin.val_cast, Fin.val_natAdd, hu, hv]
    · ext r; dsimp only [w₂, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr b (by simp)
    · dsimp only [w₂, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      have h2 : (semObj v + 2) - semObj v = 2 := by omega
      simp [h2]
    · dsimp only [w₂, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
      have h1 : (semObj v + 1) - semObj v = 1 := by omega
      have h3 : (semObj v + 3) - semObj v = 3 := by omega
      simp [h1, h3]

/-- Close the trailing electrical wire of `C : EECirc (u ++ [.elec]) (v ++ [.elec])` with dead-end
`circunit` on the left and `circcounit` on the right. -/
def deadEndInfo {u v : List WireType} (C : EECirc (u ++ [.elec]) (v ++ [.elec])) : EECirc u v :=
  .comp
    (.castHom (by simp) (by simp) (.tensor (.id u) .circunit) : EECirc u (u ++ [.elec]))
    (.comp C
      (.castHom (by simp) (by simp) (.tensor (.id v) .circcounit) : EECirc (v ++ [.elec]) v))

theorem isTextbookCircuit_deadEndInfo {u v : List WireType}
    {C : EECirc (u ++ [.elec]) (v ++ [.elec])} (hC : C.IsTextbookCircuit) :
    (deadEndInfo C).IsTextbookCircuit := by
  dsimp only [deadEndInfo]
  exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id u) .circunit))
    (.comp hC (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id v) .circcounit)))

theorem mem_eval_deadEndInfo {u v : List WireType} (C : EECirc (u ++ [.elec]) (v ++ [.elec]))
    {a : Fin (semObj u) → RatFunc ℝ} {b : Fin (semObj v) → RatFunc ℝ} :
    (a, b) ∈ (deadEndInfo C).eval ↔
      ∃ φ₁ φ₂ : RatFunc ℝ,
        (vecCast (semObj_append u [.elec]).symm (vecAppend a (vec2 φ₁ 0)),
          vecCast (semObj_append v [.elec]).symm (vecAppend b (vec2 φ₂ 0))) ∈ C.eval := by
  dsimp only [deadEndInfo]
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨w₁, h1, h23⟩
    rw [mem_eval_circ_comp] at h23
    rcases h23 with ⟨w₂, hC, h3⟩
    rw [mem_eval_circ_castHom] at h1 h3
    have ⟨h1id', h1u'⟩ := mem_eval_circ_tensor.mp h1
    have h1id := mem_eval_circ_id.mp h1id'
    have h1u := mem_eval_circunit.mp h1u'
    have ⟨h3id', h3c'⟩ := mem_eval_circ_tensor.mp h3
    have h3id := mem_eval_circ_id.mp h3id'
    have h3c := mem_eval_circcounit.mp h3c'
    refine ⟨vecRight (vecCast (semObj_append u [.elec]) w₁) 0,
      vecRight (vecCast (semObj_append v [.elec]) w₂) 0, ?_⟩
    convert hC using 2
    · ext r; dsimp only [vecCast_apply]
      by_cases hr : r.1 < semObj u
      · rw [vecAppend_apply_lt _ _ _ (by simp [hr])]
        have h := congrFun h1id ⟨r.1, hr⟩
        dsimp only [vecLeft_apply, vecCast_apply] at h
        exact (vec_congr a (by simp)).trans (h.trans (vec_congr w₁ (by simp)))
      · rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        have hr_lt : r.1 < semObj u + 2 :=
          calc r.1 < semObj (u ++ [.elec]) := r.2
            _ = semObj u + 2 := semObj_append u [.elec]
        have h01 : r.1 = semObj u ∨ r.1 = semObj u + 1 := by omega
        rcases h01 with h0 | h1'
        · have hz : (Fin.cast (semObj_append u [.elec]) r).1 - semObj u = (0 : Fin 2).1 := by
            simp [h0]
          exact (vec_congr (vec2 _ _) (j := 0) hz).trans
            (by
              dsimp only [vec2_apply, vecRight_apply, vecCast_apply]
              exact vec_congr w₁ (by simp [h0]))
        · have hz : (Fin.cast (semObj_append u [.elec]) r).1 - semObj u = (1 : Fin 2).1 := by
            simp [h1']
          exact (vec_congr (vec2 _ _) (j := 1) hz).trans
            (h1u.symm.trans (by
              dsimp only [vecRight_apply, vecCast_apply]
              exact vec_congr w₁ (by simp [h1'])))
    · ext r; dsimp only [vecCast_apply]
      by_cases hr : r.1 < semObj v
      · rw [vecAppend_apply_lt _ _ _ (by simp [hr])]
        have h := congrFun h3id ⟨r.1, hr⟩
        dsimp only [vecLeft_apply, vecCast_apply] at h
        exact (vec_congr b (by simp)).trans (h.symm.trans (vec_congr w₂ (by simp)))
      · rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        have hr_lt : r.1 < semObj v + 2 :=
          calc r.1 < semObj (v ++ [.elec]) := r.2
            _ = semObj v + 2 := semObj_append v [.elec]
        have h01 : r.1 = semObj v ∨ r.1 = semObj v + 1 := by omega
        rcases h01 with h0 | h1'
        · have hz : (Fin.cast (semObj_append v [.elec]) r).1 - semObj v = (0 : Fin 2).1 := by
            simp [h0]
          exact (vec_congr (vec2 _ _) (j := 0) hz).trans
            (by
              dsimp only [vec2_apply, vecRight_apply, vecCast_apply]
              exact vec_congr w₂ (by simp [h0]))
        · have hz : (Fin.cast (semObj_append v [.elec]) r).1 - semObj v = (1 : Fin 2).1 := by
            simp [h1']
          exact (vec_congr (vec2 _ _) (j := 1) hz).trans
            (h3c.symm.trans (by
              dsimp only [vecRight_apply, vecCast_apply]
              exact vec_congr w₂ (by simp [h1'])))
  · rintro ⟨φ₁, φ₂, hC⟩
    let w₁ : Fin (semObj (u ++ [.elec])) → RatFunc ℝ :=
      vecCast (semObj_append u [.elec]).symm (vecAppend a (vec2 φ₁ 0))
    let w₂ : Fin (semObj (v ++ [.elec])) → RatFunc ℝ :=
      vecCast (semObj_append v [.elec]).symm (vecAppend b (vec2 φ₂ 0))
    refine ⟨w₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr ?_, mem_eval_circunit.mpr ?_⟩),
      mem_eval_circ_comp.mpr ⟨w₂, hC, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr ?_, mem_eval_circcounit.mpr ?_⟩)⟩⟩
    · ext r; dsimp only [w₁, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr a (by simp)
    · dsimp only [w₁, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      simp
    · ext r; dsimp only [w₂, vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact vec_congr b (by simp)
    · dsimp only [w₂, vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      simp

/-- Feed a controlled current `a 0` into a 1-port circuit `Z` in parallel with a `voltmeter` inside
a closed loop (`main.tex:949-960`): outputs `b 0 = φ₂ - φ₁` for `(vec2 φ₁ (a 0), vec2 φ₂ (a 0)) ∈
Z.eval`. -/
def measureOnePortCirc (Z : EECirc [.elec] [.elec]) : EECirc [.info] [.info] :=
  loopInfo (.comp .ccsource (.comp .junction
    (.comp
      (.castHom (by simp) (by simp) (.tensor Z .voltmeter) :
        EECirc [.elec, .elec] ([.elec, .info] ++ [.elec]))
      (.comp
        (.castHom (by simp) (by simp) (.tensor (.swap [.elec] [.info]) (.id [.elec])) :
          EECirc ([.elec, .info] ++ [.elec]) ([.info] ++ [.elec, .elec]))
        (.castHom (by simp) (by simp) (.tensor (.id [.info]) .cojunction) :
          EECirc ([.info] ++ [.elec, .elec]) [.info, .elec])))))

theorem isTextbookCircuit_measureOnePortCirc {Z : EECirc [.elec] [.elec]}
    (hZ : Z.IsTextbookCircuit) : (measureOnePortCirc Z).IsTextbookCircuit := by
  dsimp only [measureOnePortCirc]
  exact isTextbookCircuit_loopInfo (.comp .ccsource (.comp .junction
    (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor hZ .voltmeter))
      (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.swap _ _) (.id _)))
        (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) .cojunction))))))

theorem mem_eval_measureOnePortCirc (Z : EECirc [.elec] [.elec])
    {a b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ (measureOnePortCirc Z).eval ↔
      ∃ φ₁ φ₂ : RatFunc ℝ, (vec2 φ₁ (a 0), vec2 φ₂ (a 0)) ∈ Z.eval ∧ b 0 = φ₂ - φ₁ := by
  dsimp only [measureOnePortCirc]
  rw [mem_eval_loopInfo]
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₁, hcc, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₂, hj, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₃, hs1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₄, hs2, hs3⟩
    change Fin 5 → RatFunc ℝ at z₃ z₄
    rw [mem_eval_circ_castHom] at hs1 hs2 hs3
    have ⟨hcc_i, hcc_a⟩ := mem_eval_ccsource.mp hcc
    have ⟨hj0, hj2, hji⟩ := mem_eval_junction.mp hj
    have ⟨hZ, hV'⟩ := mem_eval_circ_tensor.mp hs1
    have ⟨hV_i1, hV_i2, hV_diff⟩ := mem_eval_voltmeter.mp hV'
    have ⟨hsw', hs2R'⟩ := mem_eval_circ_tensor.mp hs2
    have ⟨hswL, hswR⟩ := mem_eval_circ_swap.mp hsw'
    have hs2R := mem_eval_circ_id.mp hs2R'
    have ⟨hs3L', hcoj'⟩ := mem_eval_circ_tensor.mp hs3
    have hs3L := mem_eval_circ_id.mp hs3L'
    have ⟨hc0, hc2, _⟩ := mem_eval_cojunction.mp hcoj'
    have hi_a : z₁ 1 = a 0 := hcc_i.symm.trans hcc_a
    have hiz : z₂ 1 = a 0 := by
      have hv : z₂ 3 = 0 := hV_i1
      linear_combination -hji + hi_a - hv
    have hZ_cons : z₂ 1 = z₃ 1 := by
      have hc := conservation_of_currents Z _ _ hZ
      rw [sumCurrents_elec, sumCurrents_elec] at hc
      exact hc
    have hphi_Z : z₃ 0 = z₃ 3 := by
      have ha : z₃ 0 = z₄ 1 := congrFun hswL 0
      have hb : z₃ 3 = z₄ 3 := congrFun hs2R 0
      exact ha.trans (hc0.trans (hc2.symm.trans hb.symm))
    have hb0 : b 0 = z₃ 3 - z₁ 0 := by
      have ha : z₃ 2 = z₄ 0 := congrFun hswR 0
      have hb : z₄ 0 = b 0 := congrFun hs3L 0
      have hc : z₂ 2 = z₁ 0 := hj2
      have hVd : z₃ 2 = z₃ 3 - z₂ 2 := hV_diff
      rw [← hb, ← ha, hVd, hc]
    refine ⟨z₁ 0, z₃ 3, ?_, hb0⟩
    convert hZ using 2
    · ext r; fin_cases r
      · exact hj0.symm
      · exact hiz.symm
    · ext r; fin_cases r
      · exact hphi_Z.symm
      · exact hiz.symm.trans hZ_cons
  · rintro ⟨φ₁, φ₂, hZ, hb0⟩
    let z₁ : Fin 2 → RatFunc ℝ := ![φ₁, a 0]
    let z₂ : Fin 4 → RatFunc ℝ := ![φ₁, a 0, φ₁, 0]
    let z₃ : Fin 5 → RatFunc ℝ := ![φ₂, a 0, b 0, φ₂, 0]
    let z₄ : Fin 5 → RatFunc ℝ := ![b 0, φ₂, a 0, φ₂, 0]
    refine ⟨φ₂, a 0, mem_eval_circ_comp.mpr ⟨z₁, mem_eval_ccsource.mpr ⟨rfl, rfl⟩,
      mem_eval_circ_comp.mpr ⟨z₂, mem_eval_junction.mpr ⟨rfl, rfl, by change a 0 = a 0 + 0; ring⟩,
      mem_eval_circ_comp.mpr ⟨z₃, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨?_, mem_eval_voltmeter.mpr ⟨rfl, rfl, hb0⟩⟩),
      mem_eval_circ_comp.mpr ⟨z₄, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_swap.mpr ⟨by ext r; fin_cases r <;> rfl, by ext r; fin_cases r; rfl⟩,
          mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩),
      (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
          mem_eval_cojunction.mpr ⟨rfl, rfl, by change a 0 = a 0 + 0; ring⟩⟩)⟩⟩⟩⟩⟩
    convert hZ using 2 <;> (ext r; fin_cases r <;> rfl)

end ClosureCombinators

section TextbookGAABlocks

/-- `bunit` (`[] → [.info]`, unconstrained output) as an `IsTextbookCircuit` (`main.tex:942`). -/
def bunitCirc : EECirc [] [.info] := loopInfo .ampmeter

theorem isTextbookCircuit_bunitCirc : bunitCirc.IsTextbookCircuit :=
  isTextbookCircuit_loopInfo .ampmeter

theorem mem_eval_bunitCirc {a : Fin 0 → RatFunc ℝ} {b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ bunitCirc.eval := by
  dsimp only [bunitCirc]
  rw [mem_eval_loopInfo]
  refine ⟨0, b 0, mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩

/-- `wunit` (`[] → [.info]`, output `0`) as an `IsTextbookCircuit` (`main.tex:929`). -/
def wunitCirc : EECirc [] [.info] := deadEndInfo .ampmeter

theorem isTextbookCircuit_wunitCirc : wunitCirc.IsTextbookCircuit :=
  isTextbookCircuit_deadEndInfo .ampmeter

theorem mem_eval_wunitCirc {a : Fin 0 → RatFunc ℝ} {b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ wunitCirc.eval ↔ b 0 = 0 := by
  dsimp only [wunitCirc]
  rw [mem_eval_deadEndInfo]
  constructor
  · rintro ⟨_, _, h⟩
    exact (mem_eval_ampmeter.mp h).2.1
  · intro hb
    exact ⟨0, 0, mem_eval_ampmeter.mpr ⟨rfl, hb, rfl⟩⟩

/-- `bcounit` (`[.info] → []`, unconstrained input) as an `IsTextbookCircuit` (`main.tex:933`). -/
def bcounitCirc : EECirc [.info] [] := deadEndInfo .cvsource

theorem isTextbookCircuit_bcounitCirc : bcounitCirc.IsTextbookCircuit :=
  isTextbookCircuit_deadEndInfo .cvsource

theorem mem_eval_bcounitCirc {a : Fin 1 → RatFunc ℝ} {b : Fin 0 → RatFunc ℝ} :
    (a, b) ∈ bcounitCirc.eval := by
  dsimp only [bcounitCirc]
  rw [mem_eval_deadEndInfo]
  exact ⟨0, a 0, mem_eval_cvsource.mpr ⟨rfl, by change a 0 - 0 = a 0; ring⟩⟩

/-- `wcounit` (`[.info] → []`, input `0`) as an `IsTextbookCircuit` (`main.tex:938`). -/
def wcounitCirc : EECirc [.info] [] := loopInfo .cvsource

theorem isTextbookCircuit_wcounitCirc : wcounitCirc.IsTextbookCircuit :=
  isTextbookCircuit_loopInfo .cvsource

theorem mem_eval_wcounitCirc {a : Fin 1 → RatFunc ℝ} {b : Fin 0 → RatFunc ℝ} :
    (a, b) ∈ wcounitCirc.eval ↔ a 0 = 0 := by
  dsimp only [wcounitCirc]
  rw [mem_eval_loopInfo]
  constructor
  · rintro ⟨φ, _, h⟩
    have hv := (mem_eval_cvsource.mp h).2
    change φ - φ = a 0 at hv
    linear_combination -hv
  · intro ha
    exact ⟨0, 0, mem_eval_cvsource.mpr ⟨rfl, by change (0 : RatFunc ℝ) - 0 = a 0; rw [ha]; ring⟩⟩

/-- `bcomult` (`[.info] → [.info, .info]`, copy) as an `IsTextbookCircuit` (`main.tex:931`). -/
def bcomultCirc : EECirc [.info] [.info, .info] :=
  loopInfo (.comp .ccsource (.comp .ampmeter (.tensor (.id [.info]) .ampmeter)))

theorem isTextbookCircuit_bcomultCirc : bcomultCirc.IsTextbookCircuit :=
  isTextbookCircuit_loopInfo (.comp .ccsource (.comp .ampmeter (.tensor (.id _) .ampmeter)))

theorem mem_eval_bcomultCirc {a : Fin 1 → RatFunc ℝ} {b : Fin 2 → RatFunc ℝ} :
    (a, b) ∈ bcomultCirc.eval ↔ b 0 = a 0 ∧ b 1 = a 0 := by
  dsimp only [bcomultCirc]
  rw [mem_eval_loopInfo]
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₁, hcc, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₂, ha1, h2⟩
    have ⟨hcc_i, hcc_a⟩ := mem_eval_ccsource.mp hcc
    have ⟨ha1_i, ha1_o, _⟩ := mem_eval_ampmeter.mp ha1
    have ⟨hid', ha2'⟩ := mem_eval_circ_tensor.mp h2
    have hid := mem_eval_circ_id.mp hid'
    have ⟨_, ha2_o, _⟩ := mem_eval_ampmeter.mp ha2'
    have hb0 : b 0 = a 0 := (congrFun hid 0).symm.trans (ha1_o.trans (hcc_i.symm.trans hcc_a))
    have hb1 : b 1 = a 0 := ha2_o.trans (ha1_i.symm.trans (hcc_i.symm.trans hcc_a))
    exact ⟨hb0, hb1⟩
  · rintro ⟨hb0, hb1⟩
    let z₁ : Fin 2 → RatFunc ℝ := ![0, a 0]
    let z₂ : Fin 3 → RatFunc ℝ := ![a 0, 0, a 0]
    refine ⟨0, a 0, mem_eval_circ_comp.mpr ⟨z₁, mem_eval_ccsource.mpr ⟨rfl, rfl⟩,
      mem_eval_circ_comp.mpr ⟨z₂, mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩,
      mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; exact hb0.symm),
        mem_eval_ampmeter.mpr ⟨rfl, hb1, rfl⟩⟩⟩⟩⟩

/-- `bmult` (`[.info, .info] → [.info]`, equality) as an `IsTextbookCircuit` (`main.tex:940`). -/
def bmultCirc : EECirc [.info, .info] [.info] :=
  loopInfo (.comp
    (.castHom (by simp) (by simp) (.tensor (.id [.info]) .ccsource) :
      EECirc ([.info, .info] ++ [.elec]) [.info, .elec])
    (.comp .ccsource .ampmeter))

theorem isTextbookCircuit_bmultCirc : bmultCirc.IsTextbookCircuit :=
  isTextbookCircuit_loopInfo (.comp
    (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) .ccsource))
    (.comp .ccsource .ampmeter))

theorem mem_eval_bmultCirc {a : Fin 2 → RatFunc ℝ} {b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ bmultCirc.eval ↔ a 0 = b 0 ∧ a 1 = b 0 := by
  dsimp only [bmultCirc]
  rw [mem_eval_loopInfo]
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₁, h1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₂, hcc2, ha⟩
    rw [mem_eval_circ_castHom] at h1
    have ⟨hid', hcc1'⟩ := mem_eval_circ_tensor.mp h1
    have hid := mem_eval_circ_id.mp hid'
    have ⟨h1_i, h1_a⟩ := mem_eval_ccsource.mp hcc1'
    have ⟨h2_i, h2_a⟩ := mem_eval_ccsource.mp hcc2
    have ⟨_, ha_o, _⟩ := mem_eval_ampmeter.mp ha
    have ha0 : a 0 = b 0 := (congrFun hid 0).trans (h2_a.symm.trans (h2_i.trans ha_o.symm))
    have ha1 : a 1 = b 0 := h1_a.symm.trans (h1_i.trans (h2_i.trans ha_o.symm))
    exact ⟨ha0, ha1⟩
  · rintro ⟨ha0, ha1⟩
    let z₁ : Fin 3 → RatFunc ℝ := ![b 0, 0, b 0]
    let z₂ : Fin 2 → RatFunc ℝ := ![0, b 0]
    refine ⟨0, b 0, mem_eval_circ_comp.mpr ⟨z₁,
      (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; exact ha0),
          mem_eval_ccsource.mpr ⟨rfl, ha1.symm⟩⟩),
      mem_eval_circ_comp.mpr ⟨z₂, mem_eval_ccsource.mpr ⟨rfl, rfl⟩,
        mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩⟩⟩

/-- `wmult` (`[.info, .info] → [.info]`, addition) as an `IsTextbookCircuit` (`main.tex:927`). -/
def wmultCirc : EECirc [.info, .info] [.info] :=
  loopInfo (.comp
    (.castHom (by simp) (by simp) (.tensor (.id [.info, .info]) .junction) :
      EECirc ([.info, .info] ++ [.elec]) ([.info] ++ (([.info] ++ [.elec]) ++ [.elec])))
    (.comp
      (.castHom (by simp) (by simp)
          (.tensor (.id [.info]) (.tensor (.swap [.info] [.elec]) (.id [.elec]))) :
        EECirc ([.info] ++ (([.info] ++ [.elec]) ++ [.elec])) ([.info, .elec] ++ [.info, .elec]))
      (.comp (.tensor .ccsource .ccsource) (.comp .cojunction .ampmeter))))

theorem isTextbookCircuit_wmultCirc : wmultCirc.IsTextbookCircuit := by
  dsimp only [wmultCirc]
  exact isTextbookCircuit_loopInfo (.comp (EECirc.isTextbookCircuit_castHom _ _
      (.tensor (.id _) .junction))
    (.comp (EECirc.isTextbookCircuit_castHom _ _
        (.tensor (.id _) (.tensor (.swap _ _) (.id _))))
      (.comp (.tensor .ccsource .ccsource) (.comp .cojunction .ampmeter))))

theorem mem_eval_wmultCirc {a : Fin 2 → RatFunc ℝ} {b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ wmultCirc.eval ↔ b 0 = a 0 + a 1 := by
  dsimp only [wmultCirc]
  rw [mem_eval_loopInfo]
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₁, hs1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₂, hs2, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₃, hcc, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₄, hcoj, ha⟩
    change Fin 6 → RatFunc ℝ at z₁ z₂
    change Fin 4 → RatFunc ℝ at z₃
    rw [mem_eval_circ_castHom] at hs1 hs2
    have ⟨h1id', _⟩ := mem_eval_circ_tensor.mp hs1
    have h1id := mem_eval_circ_id.mp h1id'
    have ⟨h2id', h2mid⟩ := mem_eval_circ_tensor.mp hs2
    have h2id := mem_eval_circ_id.mp h2id'
    have ⟨hsw', _⟩ := mem_eval_circ_tensor.mp h2mid
    have ⟨hswL, _⟩ := mem_eval_circ_swap.mp hsw'
    have ⟨hcc1', hcc2'⟩ := mem_eval_circ_tensor.mp hcc
    have ⟨hc1_i, hc1_a⟩ := mem_eval_ccsource.mp hcc1'
    have ⟨hc2_i, hc2_a⟩ := mem_eval_ccsource.mp hcc2'
    have ⟨_, _, hcoj_i⟩ := mem_eval_cojunction.mp hcoj
    have ⟨_, ha_o, _⟩ := mem_eval_ampmeter.mp ha
    have hz2_0 : z₂ 0 = a 0 := (congrFun h2id 0).symm.trans (congrFun h1id 0).symm
    have hz2_3 : z₂ 3 = a 1 := (congrFun hswL 0).symm.trans (congrFun h1id 1).symm
    have hz3_1 : z₃ 1 = a 0 := hc1_i.symm.trans (hc1_a.trans hz2_0)
    have hz3_3 : z₃ 3 = a 1 := hc2_i.symm.trans (hc2_a.trans hz2_3)
    have hb0 : b 0 = z₄ 1 := ha_o
    rw [hb0, hcoj_i, hz3_1, hz3_3]
  · intro hb
    let z₁ : Fin 6 → RatFunc ℝ := ![a 0, a 1, 0, a 0, 0, a 1]
    let z₂ : Fin 6 → RatFunc ℝ := ![a 0, 0, a 0, a 1, 0, a 1]
    let z₃ : Fin 4 → RatFunc ℝ := ![0, a 0, 0, a 1]
    let z₄ : Fin 2 → RatFunc ℝ := ![0, a 0 + a 1]
    refine ⟨0, a 0 + a 1, mem_eval_circ_comp.mpr ⟨z₁,
      (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl),
          mem_eval_junction.mpr ⟨rfl, rfl, rfl⟩⟩),
      mem_eval_circ_comp.mpr ⟨z₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
          mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_swap.mpr ⟨by ext r; fin_cases r; rfl, by ext r; fin_cases r <;> rfl⟩,
              mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩⟩),
      mem_eval_circ_comp.mpr ⟨z₃, mem_eval_circ_tensor.mpr
        ⟨mem_eval_ccsource.mpr ⟨rfl, rfl⟩, mem_eval_ccsource.mpr ⟨rfl, rfl⟩⟩,
      mem_eval_circ_comp.mpr ⟨z₄, mem_eval_cojunction.mpr ⟨rfl, rfl, rfl⟩,
        mem_eval_ampmeter.mpr ⟨rfl, hb, rfl⟩⟩⟩⟩⟩⟩

/-- `wcomult` (`[.info] → [.info, .info]`, splitting) as an `IsTextbookCircuit`
(`main.tex:936`). -/
def wcomultCirc : EECirc [.info] [.info, .info] :=
  loopInfo (.comp .ccsource (.comp .junction (.comp (.tensor .ampmeter .ampmeter)
    (.comp
      (.castHom (by simp) (by simp) (.id ([.info, .elec] ++ [.info, .elec])) :
        EECirc ([.info, .elec] ++ [.info, .elec]) ([.info] ++ (([.elec] ++ [.info]) ++ [.elec])))
      (.comp
        (.castHom (by simp) (by simp)
            (.tensor (.id [.info]) (.tensor (.swap [.elec] [.info]) (.id [.elec]))) :
          EECirc ([.info] ++ (([.elec] ++ [.info]) ++ [.elec]))
            ([.info, .info] ++ [.elec, .elec]))
        (.tensor (.id [.info, .info]) .cojunction))))))

theorem isTextbookCircuit_wcomultCirc : wcomultCirc.IsTextbookCircuit := by
  dsimp only [wcomultCirc]
  exact isTextbookCircuit_loopInfo (.comp .ccsource (.comp .junction
    (.comp (.tensor .ampmeter .ampmeter)
      (.comp (EECirc.isTextbookCircuit_castHom _ _ (.id _))
        (.comp (EECirc.isTextbookCircuit_castHom _ _
            (.tensor (.id _) (.tensor (.swap _ _) (.id _))))
          (.tensor (.id _) .cojunction))))))

theorem mem_eval_wcomultCirc {a : Fin 1 → RatFunc ℝ} {b : Fin 2 → RatFunc ℝ} :
    (a, b) ∈ wcomultCirc.eval ↔ a 0 = b 0 + b 1 := by
  dsimp only [wcomultCirc]
  rw [mem_eval_loopInfo]
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₁, hcc, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₂, hj, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₃, haa, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₄, hs1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z₅, hs2, hcoj⟩
    change Fin 6 → RatFunc ℝ at z₃ z₄ z₅
    rw [mem_eval_circ_castHom] at hs1 hs2
    have ⟨hcc_i, hcc_a⟩ := mem_eval_ccsource.mp hcc
    have ⟨_, _, hj_i⟩ := mem_eval_junction.mp hj
    have ⟨ha1', ha2'⟩ := mem_eval_circ_tensor.mp haa
    have ⟨_, ha1_o, _⟩ := mem_eval_ampmeter.mp ha1'
    have ⟨_, ha2_o, _⟩ := mem_eval_ampmeter.mp ha2'
    have hz34 : z₃ = z₄ := mem_eval_circ_id.mp hs1
    have ⟨h2id', h2mid⟩ := mem_eval_circ_tensor.mp hs2
    have h2id := mem_eval_circ_id.mp h2id'
    have ⟨hsw', _⟩ := mem_eval_circ_tensor.mp h2mid
    have ⟨_, hswR⟩ := mem_eval_circ_swap.mp hsw'
    have ⟨h3id', _⟩ := mem_eval_circ_tensor.mp hcoj
    have h3id := mem_eval_circ_id.mp h3id'
    have hb0 : b 0 = z₂ 1 := (congrFun h3id 0).symm.trans
      ((congrFun h2id 0).symm.trans ((congrFun hz34 0).symm.trans ha1_o))
    have hb1 : b 1 = z₂ 3 := (congrFun h3id 1).symm.trans
      ((congrFun hswR 0).symm.trans ((congrFun hz34 3).symm.trans ha2_o))
    have ha0 : a 0 = z₁ 1 := hcc_a.symm.trans hcc_i
    rw [ha0, hj_i, hb0, hb1]
  · intro ha
    let z₁ : Fin 2 → RatFunc ℝ := ![0, b 0 + b 1]
    let z₂ : Fin 4 → RatFunc ℝ := ![0, b 0, 0, b 1]
    let z₃ : Fin 6 → RatFunc ℝ := ![b 0, 0, b 0, b 1, 0, b 1]
    let z₅ : Fin 6 → RatFunc ℝ := ![b 0, b 1, 0, b 0, 0, b 1]
    refine ⟨0, b 0 + b 1, mem_eval_circ_comp.mpr ⟨z₁, mem_eval_ccsource.mpr ⟨rfl, ha.symm⟩,
      mem_eval_circ_comp.mpr ⟨z₂, mem_eval_junction.mpr ⟨rfl, rfl, rfl⟩,
      mem_eval_circ_comp.mpr ⟨z₃, mem_eval_circ_tensor.mpr
        ⟨mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩, mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩,
      mem_eval_circ_comp.mpr ⟨z₃, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_id.mpr rfl),
      mem_eval_circ_comp.mpr ⟨z₅, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
          mem_eval_circ_tensor.mpr
            ⟨mem_eval_circ_swap.mpr ⟨by ext r; fin_cases r <;> rfl, by ext r; fin_cases r; rfl⟩,
              mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩⟩),
      mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl),
          mem_eval_cojunction.mpr ⟨rfl, rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩

/-- `one` (`[] → [.info]`, constant `1`) as an `IsTextbookCircuit` (`main.tex:945`). -/
def oneCirc : EECirc [] [.info] := loopInfo (.comp (.csource 1) .ampmeter)

theorem isTextbookCircuit_oneCirc : oneCirc.IsTextbookCircuit :=
  isTextbookCircuit_loopInfo (.comp (.csource 1) .ampmeter)

theorem mem_eval_oneCirc {a : Fin 0 → RatFunc ℝ} {b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ oneCirc.eval ↔ b 0 = 1 := by
  dsimp only [oneCirc]
  rw [mem_eval_loopInfo]
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨z, hcs, ha⟩
    have ⟨hcs_i, hcs_1⟩ := (mem_eval_csource 1).mp hcs
    have ⟨_, ha_o, _⟩ := mem_eval_ampmeter.mp ha
    have h1 : RatFunc.C (1 : ℝ) = 1 := map_one _
    have hb0 : b 0 = z 1 := ha_o
    rw [hb0, ← hcs_i, hcs_1, h1]
  · intro hb
    refine ⟨0, 1, mem_eval_circ_comp.mpr ⟨![0, 1],
      (mem_eval_csource 1).mpr ⟨rfl, (map_one _).symm⟩,
      mem_eval_ampmeter.mpr ⟨rfl, hb, rfl⟩⟩⟩

/-- `antipode` (`[.info] → [.info]`, negation `b 0 = -a 0`) as an `IsTextbookCircuit`
(`main.tex:947`). -/
def antipodeCirc : EECirc [.info] [.info] :=
  .comp
    (.castHom (by simp) (by simp) (.tensor (.id [.info]) (.comp .circunit .junction)) :
      EECirc [.info] ([.info, .elec] ++ [.elec]))
    (.comp
      (.castHom (by simp) (by simp) (.tensor .ccsource .ampmeter) :
        EECirc ([.info, .elec] ++ [.elec]) ([.elec, .info] ++ [.elec]))
      (.comp
        (.castHom (by simp) (by simp) (.tensor (.swap [.elec] [.info]) (.id [.elec])) :
          EECirc ([.elec, .info] ++ [.elec]) ([.info] ++ [.elec, .elec]))
        (.castHom (by simp) (by simp) (.tensor (.id [.info]) (.comp .cojunction .circcounit)) :
          EECirc ([.info] ++ [.elec, .elec]) [.info])))

theorem isTextbookCircuit_antipodeCirc : antipodeCirc.IsTextbookCircuit := by
  dsimp only [antipodeCirc]
  exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) (.comp .circunit .junction)))
    (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor .ccsource .ampmeter))
      (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.swap _ _) (.id _)))
        (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) (.comp .cojunction .circcounit)))))

theorem mem_eval_antipodeCirc {a b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ antipodeCirc.eval ↔ b 0 = -a 0 := by
  dsimp only [antipodeCirc]
  constructor
  · intro h
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, h1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, h2, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₃, h3, h4⟩
    change Fin 5 → RatFunc ℝ at w₁ w₂ w₃
    rw [mem_eval_circ_castHom] at h1 h2 h3 h4
    have ⟨h1id', h1cup'⟩ := mem_eval_circ_tensor.mp h1
    have h1id := mem_eval_circ_id.mp h1id'
    have ⟨_, hcup_i⟩ := mem_eval_cup'.mp h1cup'
    have ⟨hcc', ha'⟩ := mem_eval_circ_tensor.mp h2
    have ⟨_, hcc_a⟩ := mem_eval_ccsource.mp hcc'
    have ⟨_, ha_o, _⟩ := mem_eval_ampmeter.mp ha'
    have ⟨hsw', _⟩ := mem_eval_circ_tensor.mp h3
    have ⟨_, hswR⟩ := mem_eval_circ_swap.mp hsw'
    have ⟨h4id', _⟩ := mem_eval_circ_tensor.mp h4
    have h4id := mem_eval_circ_id.mp h4id'
    have ha0 : w₁ 0 = a 0 := (congrFun h1id 0).symm
    have hi1 : w₁ 2 = a 0 := hcc_a.trans ha0
    have hi2 : w₁ 4 = b 0 := ha_o.symm.trans ((congrFun hswR 0).trans (congrFun h4id 0))
    have hsum : w₁ 2 + w₁ 4 = 0 := hcup_i
    rw [hi1, hi2] at hsum
    linear_combination hsum
  · intro hb
    let w₁ : Fin 5 → RatFunc ℝ := ![a 0, 0, a 0, 0, -a 0]
    let w₂ : Fin 5 → RatFunc ℝ := ![0, a 0, -a 0, 0, -a 0]
    let w₃ : Fin 5 → RatFunc ℝ := ![-a 0, 0, a 0, 0, -a 0]
    refine mem_eval_circ_comp.mpr ⟨w₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
          mem_eval_cup'.mpr ⟨rfl, by change a 0 + -a 0 = 0; ring⟩⟩),
      mem_eval_circ_comp.mpr ⟨w₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_ccsource.mpr ⟨rfl, rfl⟩, mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩),
      mem_eval_circ_comp.mpr ⟨w₃, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_swap.mpr ⟨by ext r; fin_cases r <;> rfl, by ext r; fin_cases r; rfl⟩,
          mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩),
      (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; exact hb.symm),
          mem_eval_cap'.mpr ⟨rfl, by change a 0 + -a 0 = 0; ring⟩⟩)⟩⟩⟩

/-- `scalar (RatFunc.C (r : ℝ))` for `r : NNReal` as an `IsTextbookCircuit` (`main.tex:949-960`). -/
def scalarNNRealCirc (r : NNReal) : EECirc [.info] [.info] :=
  measureOnePortCirc (.resistor r)

theorem isTextbookCircuit_scalarNNRealCirc (r : NNReal) :
    (scalarNNRealCirc r).IsTextbookCircuit :=
  isTextbookCircuit_measureOnePortCirc (.resistor r)

theorem mem_eval_scalarNNRealCirc (r : NNReal) {a b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ (scalarNNRealCirc r).eval ↔ b 0 = RatFunc.C (r : ℝ) * a 0 := by
  dsimp only [scalarNNRealCirc]
  rw [mem_eval_measureOnePortCirc]
  constructor
  · rintro ⟨φ₁, φ₂, hR, hb⟩
    have h := (mem_eval_resistor r).mp hR
    simp only [vec2_zero, vec2_one] at h
    rw [hb, h.2]
  · intro hb
    refine ⟨0, RatFunc.C (r : ℝ) * a 0, (mem_eval_resistor r).mpr ⟨rfl, by
      change RatFunc.C (r : ℝ) * a 0 - 0 = RatFunc.C (r : ℝ) * a 0; ring⟩, by rw [hb]; ring⟩

/-- `scalar RatFunc.X` as an `IsTextbookCircuit` using a unit inductor (`main.tex:957-959`). -/
def scalarXCirc : EECirc [.info] [.info] :=
  measureOnePortCirc (.inductor 1)

theorem isTextbookCircuit_scalarXCirc : scalarXCirc.IsTextbookCircuit :=
  isTextbookCircuit_measureOnePortCirc (.inductor 1)

theorem mem_eval_scalarXCirc {a b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ scalarXCirc.eval ↔ b 0 = RatFunc.X * a 0 := by
  dsimp only [scalarXCirc]
  rw [mem_eval_measureOnePortCirc]
  have h1 : RatFunc.C ((1 : NNReal) : ℝ) = 1 := map_one _
  constructor
  · rintro ⟨φ₁, φ₂, hL, hb⟩
    have h := (mem_eval_inductor 1).mp hL
    simp only [vec2_zero, vec2_one] at h
    rw [hb, h.2, h1, one_mul]
  · intro hb
    refine ⟨0, RatFunc.X * a 0, (mem_eval_inductor 1).mpr ⟨rfl, by
      change RatFunc.X * a 0 - 0 = RatFunc.C ((1 : NNReal) : ℝ) * RatFunc.X * a 0
      rw [h1]; ring⟩, by rw [hb]; ring⟩

/-- `coscalar RatFunc.X` as an `IsTextbookCircuit` using a unit capacitor (`main.tex:953-955`). -/
def coscalarXCirc : EECirc [.info] [.info] :=
  measureOnePortCirc (.capacitor 1)

theorem isTextbookCircuit_coscalarXCirc : coscalarXCirc.IsTextbookCircuit :=
  isTextbookCircuit_measureOnePortCirc (.capacitor 1)

theorem mem_eval_coscalarXCirc {a b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ coscalarXCirc.eval ↔ a 0 = RatFunc.X * b 0 := by
  dsimp only [coscalarXCirc]
  rw [mem_eval_measureOnePortCirc]
  have h1 : RatFunc.C ((1 : NNReal) : ℝ) = 1 := map_one _
  constructor
  · rintro ⟨φ₁, φ₂, hC, hb⟩
    have h := (mem_eval_capacitor 1).mp hC
    simp only [vec2_zero, vec2_one] at h
    rw [hb, h.2, h1, one_mul]
  · intro ha
    refine ⟨0, b 0, (mem_eval_capacitor 1).mpr ⟨rfl, by
      change a 0 = RatFunc.C ((1 : NNReal) : ℝ) * RatFunc.X * (b 0 - 0)
      rw [h1, ha]; ring⟩, by ring⟩

/-- Converse (relational transpose) of a 1-to-1 information circuit `C : EECirc [.info] [.info]`,
built purely from `bunitCirc`, `bcomultCirc`, `bmultCirc`, and `bcounitCirc`
(`main.tex:949-951`). -/
def invertInfoCirc (C : EECirc [.info] [.info]) : EECirc [.info] [.info] :=
  .comp
    (.castHom (by simp) (by simp) (.tensor (.id [.info]) bunitCirc) :
      EECirc [.info] ([.info] ++ [.info]))
    (.comp (.tensor (.id [.info]) bcomultCirc)
      (.comp
        (.castHom (by simp) (by simp) (.tensor (.id [.info]) (.tensor C (.id [.info]))) :
          EECirc ([.info] ++ [.info, .info]) ([.info, .info] ++ [.info]))
        (.comp (.tensor bmultCirc (.id [.info]))
          (.castHom (by simp) (by simp) (.tensor bcounitCirc (.id [.info])) :
            EECirc ([.info] ++ [.info]) [.info]))))

theorem isTextbookCircuit_invertInfoCirc {C : EECirc [.info] [.info]} (hC : C.IsTextbookCircuit) :
    (invertInfoCirc C).IsTextbookCircuit := by
  dsimp only [invertInfoCirc]
  exact .comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) isTextbookCircuit_bunitCirc))
    (.comp (.tensor (.id _) isTextbookCircuit_bcomultCirc)
      (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.id _) (.tensor hC (.id _))))
        (.comp (.tensor isTextbookCircuit_bmultCirc (.id _))
          (EECirc.isTextbookCircuit_castHom _ _ (.tensor isTextbookCircuit_bcounitCirc (.id _))))))

theorem mem_eval_invertInfoCirc (C : EECirc [.info] [.info]) {a b : Fin 1 → RatFunc ℝ} :
    (a, b) ∈ (invertInfoCirc C).eval ↔ (b, a) ∈ C.eval := by
  dsimp only [invertInfoCirc]
  constructor
  · intro h
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, h1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, h2, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₃, h3, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₄, h4, h5⟩
    change Fin 2 → RatFunc ℝ at w₁ w₄
    change Fin 3 → RatFunc ℝ at w₂ w₃
    rw [mem_eval_circ_castHom] at h1 h3 h5
    have ⟨h1id', _⟩ := mem_eval_circ_tensor.mp h1
    have h1id := mem_eval_circ_id.mp h1id'
    have ⟨h2id', h2bc'⟩ := mem_eval_circ_tensor.mp h2
    have h2id := mem_eval_circ_id.mp h2id'
    have ⟨hbc0, hbc1⟩ := mem_eval_bcomultCirc.mp h2bc'
    have ⟨h3id', h3R⟩ := mem_eval_circ_tensor.mp h3
    have h3id := mem_eval_circ_id.mp h3id'
    have ⟨hC, h3Rid'⟩ := mem_eval_circ_tensor.mp h3R
    have h3Rid := mem_eval_circ_id.mp h3Rid'
    have ⟨hbm', h4id'⟩ := mem_eval_circ_tensor.mp h4
    have ⟨hbm0, hbm1⟩ := mem_eval_bmultCirc.mp hbm'
    have h4id := mem_eval_circ_id.mp h4id'
    have ⟨_, h5id'⟩ := mem_eval_circ_tensor.mp h5
    have h5id := mem_eval_circ_id.mp h5id'
    have h_in : w₂ 1 = b 0 :=
      hbc0.trans (hbc1.symm.trans ((congrFun h3Rid 0).trans
        ((congrFun h4id 0).trans (congrFun h5id 0))))
    have h_out : w₃ 1 = a 0 :=
      hbm1.trans (hbm0.symm.trans ((congrFun h3id 0).symm.trans
        ((congrFun h2id 0).symm.trans (congrFun h1id 0).symm)))
    convert hC using 2
    · ext r; fin_cases r; exact h_in.symm
    · ext r; fin_cases r; exact h_out.symm
  · intro hC
    let w₁ : Fin 2 → RatFunc ℝ := ![a 0, b 0]
    let w₂ : Fin 3 → RatFunc ℝ := ![a 0, b 0, b 0]
    let w₃ : Fin 3 → RatFunc ℝ := ![a 0, a 0, b 0]
    let w₄ : Fin 2 → RatFunc ℝ := ![a 0, b 0]
    refine mem_eval_circ_comp.mpr ⟨w₁, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl), mem_eval_bunitCirc⟩),
      mem_eval_circ_comp.mpr ⟨w₂, mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
          mem_eval_bcomultCirc.mpr ⟨rfl, rfl⟩⟩,
      mem_eval_circ_comp.mpr ⟨w₃, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl),
          mem_eval_circ_tensor.mpr
            ⟨by convert hC using 2 <;> (ext r; fin_cases r; rfl),
              mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl)⟩⟩),
      mem_eval_circ_comp.mpr ⟨w₄, mem_eval_circ_tensor.mpr
        ⟨mem_eval_bmultCirc.mpr ⟨rfl, rfl⟩, mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl)⟩,
      (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_bcounitCirc, mem_eval_circ_id.mpr (by ext r; fin_cases r; rfl)⟩)⟩⟩⟩⟩

theorem exists_textbookCircuit_scalar_real (r : ℝ) :
    ∃ C : EECirc [.info] [.info], C.IsTextbookCircuit ∧
      ∀ a b : Fin 1 → RatFunc ℝ, (a, b) ∈ C.eval ↔ b 0 = RatFunc.C r * a 0 := by
  by_cases hr : 0 ≤ r
  · refine ⟨scalarNNRealCirc ⟨r, hr⟩, isTextbookCircuit_scalarNNRealCirc _, fun a b ↦ ?_⟩
    exact mem_eval_scalarNNRealCirc ⟨r, hr⟩
  · have hneg : 0 ≤ -r := by linarith
    let rn : NNReal := ⟨-r, hneg⟩
    refine ⟨.comp (scalarNNRealCirc rn) antipodeCirc,
      .comp (isTextbookCircuit_scalarNNRealCirc rn) isTextbookCircuit_antipodeCirc, fun a b ↦ ?_⟩
    rw [mem_eval_circ_comp]
    constructor
    · rintro ⟨w, h1, h2⟩
      have h1' : w 0 = RatFunc.C (-r) * a 0 := (mem_eval_scalarNNRealCirc rn).mp h1
      have h2' := mem_eval_antipodeCirc.mp h2
      have hCneg : RatFunc.C (-r) = -RatFunc.C r := map_neg _ r
      rw [h2', h1', hCneg]
      ring
    · intro hb
      refine ⟨vec1 (RatFunc.C (-r) * a 0), (mem_eval_scalarNNRealCirc rn).mpr rfl,
        mem_eval_antipodeCirc.mpr ?_⟩
      have hCneg : RatFunc.C (-r) = -RatFunc.C r := map_neg _ r
      change b 0 = -(RatFunc.C (-r) * a 0)
      rw [hCneg, hb]; ring

theorem exists_textbookCircuit_scalar_poly (p : Polynomial ℝ) :
    ∃ C : EECirc [.info] [.info], C.IsTextbookCircuit ∧
      ∀ a b : Fin 1 → RatFunc ℝ,
        (a, b) ∈ C.eval ↔ b 0 = algebraMap (Polynomial ℝ) (RatFunc ℝ) p * a 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨Cp, hCp_tb, hCp_eval⟩
    rcases ihq with ⟨Cq, hCq_tb, hCq_eval⟩
    refine ⟨.comp bcomultCirc (.comp (.tensor Cp Cq) wmultCirc),
      .comp isTextbookCircuit_bcomultCirc
        (.comp (.tensor hCp_tb hCq_tb) isTextbookCircuit_wmultCirc),
      fun a b ↦ ?_⟩
    constructor
    · intro h
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, hbc, h⟩
      rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, ht, hwm⟩
      change Fin 2 → RatFunc ℝ at w₁ w₂
      have ⟨hbc0, hbc1⟩ := mem_eval_bcomultCirc.mp hbc
      have ⟨hp, hq⟩ := mem_eval_circ_tensor.mp ht
      have hwm' := mem_eval_wmultCirc.mp hwm
      have hp' : w₂ 0 = algebraMap (Polynomial ℝ) (RatFunc ℝ) p * w₁ 0 := (hCp_eval _ _).mp hp
      have hq' : w₂ 1 = algebraMap (Polynomial ℝ) (RatFunc ℝ) q * w₁ 1 := (hCq_eval _ _).mp hq
      rw [map_add, add_mul, hwm', hp', hq', hbc0, hbc1]
    · intro hb
      let vp : RatFunc ℝ := algebraMap (Polynomial ℝ) (RatFunc ℝ) p * a 0
      let vq : RatFunc ℝ := algebraMap (Polynomial ℝ) (RatFunc ℝ) q * a 0
      refine mem_eval_circ_comp.mpr ⟨vec2 (a 0) (a 0), mem_eval_bcomultCirc.mpr ⟨rfl, rfl⟩,
        mem_eval_circ_comp.mpr ⟨vec2 vp vq, mem_eval_circ_tensor.mpr
          ⟨(hCp_eval _ _).mpr rfl, (hCq_eval _ _).mpr rfl⟩,
        mem_eval_wmultCirc.mpr ?_⟩⟩
      change b 0 = vp + vq
      rw [hb, map_add, add_mul]
  | monomial n r =>
    induction n with
    | zero =>
      rcases exists_textbookCircuit_scalar_real r with ⟨Cr, hCr_tb, hCr_eval⟩
      refine ⟨Cr, hCr_tb, fun a b ↦ ?_⟩
      rw [hCr_eval, Polynomial.monomial_zero_left, RatFunc.algebraMap_C]
    | succ n ih =>
      rcases ih with ⟨Cn, hCn_tb, hCn_eval⟩
      refine ⟨.comp Cn scalarXCirc, .comp hCn_tb isTextbookCircuit_scalarXCirc, fun a b ↦ ?_⟩
      rw [mem_eval_circ_comp]
      have hmon : Polynomial.monomial (n + 1) r = Polynomial.X * Polynomial.monomial n r := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
        ring
      constructor
      · rintro ⟨w, h1, h2⟩
        have h1' := (hCn_eval a w).mp h1
        have h2' := mem_eval_scalarXCirc.mp h2
        rw [h2', h1', hmon, map_mul, RatFunc.algebraMap_X, mul_assoc]
      · intro hb
        refine ⟨vec1 (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.monomial n r) * a 0),
          (hCn_eval _ _).mpr rfl, mem_eval_scalarXCirc.mpr ?_⟩
        change b 0 = RatFunc.X *
          (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.monomial n r) * a 0)
        rw [hb, hmon, map_mul, RatFunc.algebraMap_X, mul_assoc]

theorem exists_textbookCircuit_scalar (f : RatFunc ℝ) :
    ∃ C : EECirc [.info] [.info], C.IsTextbookCircuit ∧
      ∀ a b : Fin 1 → RatFunc ℝ, (a, b) ∈ C.eval ↔ b 0 = f * a 0 := by
  rcases exists_textbookCircuit_scalar_poly (RatFunc.num f) with ⟨Cnum, hnum_tb, hnum_eval⟩
  rcases exists_textbookCircuit_scalar_poly (RatFunc.denom f) with ⟨Cden, hden_tb, hden_eval⟩
  have hden_ne : algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.denom f) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  refine ⟨.comp Cnum (invertInfoCirc Cden),
    .comp hnum_tb (isTextbookCircuit_invertInfoCirc hden_tb), fun a b ↦ ?_⟩
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨w, h1, h2⟩
    have h1' := (hnum_eval a w).mp h1
    have h2' := (hden_eval b w).mp ((mem_eval_invertInfoCirc Cden).mp h2)
    have hmul : algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.denom f) * b 0 =
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.num f) * a 0 :=
      h2'.symm.trans h1'
    rw [← RatFunc.num_div_denom f, div_mul_eq_mul_div, eq_div_iff hden_ne]
    linear_combination hmul
  · intro hb
    refine ⟨vec1 (algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.num f) * a 0),
      (hnum_eval _ _).mpr rfl, (mem_eval_invertInfoCirc Cden).mpr ((hden_eval _ _).mpr ?_)⟩
    change algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.num f) * a 0 =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.denom f) * b 0
    have hf : algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.denom f) * f =
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (RatFunc.num f) := by
      conv_lhs => rhs; rw [← RatFunc.num_div_denom f]
      exact mul_div_cancel₀ _ hden_ne
    rw [hb, ← mul_assoc, hf]

theorem exists_textbookCircuit_coscalar (f : RatFunc ℝ) :
    ∃ C : EECirc [.info] [.info], C.IsTextbookCircuit ∧
      ∀ a b : Fin 1 → RatFunc ℝ, (a, b) ∈ C.eval ↔ a 0 = f * b 0 := by
  rcases exists_textbookCircuit_scalar f with ⟨C, hC_tb, hC_eval⟩
  refine ⟨invertInfoCirc C, isTextbookCircuit_invertInfoCirc hC_tb, fun a b ↦ ?_⟩
  rw [mem_eval_invertInfoCirc, hC_eval]

/-- Every `GAA (RatFunc ℝ)` diagram is semantically realized on information wires by an
`EECirc.IsTextbookCircuit` (`main.tex:923-963`). -/
theorem exists_textbookCircuit_ofGAA {m n : ℕ} (d : GAA (RatFunc ℝ) m n) :
    ∃ C : EECirc (List.replicate m .info) (List.replicate n .info),
      C.IsTextbookCircuit ∧ SemEq C (.ofGAA d) := by
  induction d with
  | id m =>
    refine ⟨.id (List.replicate m .info), .id _, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_circ_id, mem_eval_ofGAA, mem_eval_id]
    constructor
    · intro h; rw [h]
    · intro h; ext i
      have hi := congrFun h (Fin.cast (semObj_replicate_info m) i)
      dsimp only [vecCast_apply] at hi
      exact (vec_congr x (by simp)).trans (hi.trans (vec_congr y (by simp)))
  | comp d₁ d₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨C₁, h₁, he₁⟩
    rcases ih₂ with ⟨C₂, h₂, he₂⟩
    refine ⟨.comp C₁ C₂, .comp h₁ h₂, ?_⟩
    ext ⟨x, z⟩
    rw [mem_eval_circ_comp, mem_eval_ofGAA, mem_eval_comp]
    constructor
    · rintro ⟨y, hy1, hy2⟩
      rw [he₁, mem_eval_ofGAA] at hy1
      rw [he₂, mem_eval_ofGAA] at hy2
      exact ⟨vecCast (semObj_replicate_info _) y, hy1, hy2⟩
    · rintro ⟨y, hy1, hy2⟩
      refine ⟨vecCast (semObj_replicate_info _).symm y, ?_, ?_⟩
      · rw [he₁, mem_eval_ofGAA]; convert hy1 using 2; ext i; simp [vecCast_apply]
      · rw [he₂, mem_eval_ofGAA]; convert hy2 using 2; ext i; simp [vecCast_apply]
  | tensor d₁ d₂ ih₁ ih₂ =>
    rename_i m₁ n₁ m₂ n₂
    rcases ih₁ with ⟨C₁, h₁, he₁⟩
    rcases ih₂ with ⟨C₂, h₂, he₂⟩
    refine ⟨.castHom (List.replicate_add m₁ m₂ WireType.info).symm
        (List.replicate_add n₁ n₂ WireType.info).symm (.tensor C₁ C₂),
      EECirc.isTextbookCircuit_castHom _ _ (.tensor h₁ h₂), ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_circ_castHom, mem_eval_circ_tensor, he₁, he₂, mem_eval_ofGAA, mem_eval_ofGAA,
      mem_eval_ofGAA, mem_eval_tensor]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨?_, ?_⟩
      · convert hL using 2
        · ext i; dsimp only [vecLeft_apply, vecCast_apply]; exact vec_congr x (by simp)
        · ext i; dsimp only [vecLeft_apply, vecCast_apply]; exact vec_congr y (by simp)
      · convert hR using 2
        · ext i; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)
        · ext i; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr y (by simp)
    · rintro ⟨hL, hR⟩
      refine ⟨?_, ?_⟩
      · convert hL using 2
        · ext i; dsimp only [vecLeft_apply, vecCast_apply]; exact vec_congr x (by simp)
        · ext i; dsimp only [vecLeft_apply, vecCast_apply]; exact vec_congr y (by simp)
      · convert hR using 2
        · ext i; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr x (by simp)
        · ext i; dsimp only [vecRight_apply, vecCast_apply]; exact vec_congr y (by simp)
  | swap m n =>
    refine ⟨.castHom (List.replicate_add m n WireType.info).symm
        (List.replicate_add n m WireType.info).symm
        (.swap (List.replicate m .info) (List.replicate n .info)),
      EECirc.isTextbookCircuit_castHom _ _ (.swap _ _), ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_circ_castHom, mem_eval_circ_swap, mem_eval_ofGAA, mem_eval_swap]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨?_, ?_⟩
      · ext i
        have hi := congrFun hL (Fin.cast (semObj_replicate_info m).symm i)
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at hi ⊢
        exact (vec_congr x (by simp)).trans (hi.trans (vec_congr y (by simp)))
      · ext j
        have hj := congrFun hR (Fin.cast (semObj_replicate_info n).symm j)
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at hj ⊢
        exact (vec_congr x (by simp)).trans (hj.trans (vec_congr y (by simp)))
    · rintro ⟨hL, hR⟩
      refine ⟨?_, ?_⟩
      · ext i
        have hi := congrFun hL (Fin.cast (semObj_replicate_info m) i)
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at hi ⊢
        exact (vec_congr x (by simp)).trans (hi.trans (vec_congr y (by simp)))
      · ext j
        have hj := congrFun hR (Fin.cast (semObj_replicate_info n) j)
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at hj ⊢
        exact (vec_congr x (by simp)).trans (hj.trans (vec_congr y (by simp)))
  | bcomult =>
    refine ⟨bcomultCirc, isTextbookCircuit_bcomultCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_bcomultCirc, mem_eval_ofGAA, mem_eval_bcomult]
    rfl
  | bcounit =>
    refine ⟨bcounitCirc, isTextbookCircuit_bcounitCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_ofGAA, mem_eval_bcounit]
    exact iff_true_intro mem_eval_bcounitCirc
  | bmult =>
    refine ⟨bmultCirc, isTextbookCircuit_bmultCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_bmultCirc, mem_eval_ofGAA, mem_eval_bmult]
    rfl
  | bunit =>
    refine ⟨bunitCirc, isTextbookCircuit_bunitCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_ofGAA, mem_eval_bunit]
    exact iff_true_intro mem_eval_bunitCirc
  | wmult =>
    refine ⟨wmultCirc, isTextbookCircuit_wmultCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_wmultCirc, mem_eval_ofGAA, mem_eval_wmult]
    rfl
  | wunit =>
    refine ⟨wunitCirc, isTextbookCircuit_wunitCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_wunitCirc, mem_eval_ofGAA, mem_eval_wunit]
    rfl
  | wcomult =>
    refine ⟨wcomultCirc, isTextbookCircuit_wcomultCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_wcomultCirc, mem_eval_ofGAA, mem_eval_wcomult]
    rfl
  | wcounit =>
    refine ⟨wcounitCirc, isTextbookCircuit_wcounitCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_wcounitCirc, mem_eval_ofGAA, mem_eval_wcounit]
    rfl
  | scalar f =>
    rcases exists_textbookCircuit_scalar f with ⟨C, hC_tb, hC_eval⟩
    refine ⟨C, hC_tb, ?_⟩
    ext ⟨x, y⟩
    rw [hC_eval, mem_eval_ofGAA, mem_eval_scalar]
    rfl
  | coscalar f =>
    rcases exists_textbookCircuit_coscalar f with ⟨C, hC_tb, hC_eval⟩
    refine ⟨C, hC_tb, ?_⟩
    ext ⟨x, y⟩
    rw [hC_eval, mem_eval_ofGAA, mem_eval_coscalar]
    rfl
  | one =>
    refine ⟨oneCirc, isTextbookCircuit_oneCirc, ?_⟩
    ext ⟨x, y⟩
    rw [mem_eval_oneCirc, mem_eval_ofGAA, mem_eval_one]
    rfl

/-- Expressivity on pure information wires (`main.tex:963`, `main.tex:971`): every affine relation
`R : AffRel (RatFunc ℝ) m n` is realized by an `EECirc.IsTextbookCircuit` on `info^m → info^n`. -/
theorem expressivity_info {m n : ℕ} (R : AffRel (RatFunc ℝ) m n) :
    ∃ C : EECirc (List.replicate m .info) (List.replicate n .info),
      C.IsTextbookCircuit ∧
      ∀ (x : Fin (semObj (List.replicate m .info)) → RatFunc ℝ)
        (y : Fin (semObj (List.replicate n .info)) → RatFunc ℝ),
        (x, y) ∈ C.eval ↔
          (vecCast (semObj_replicate_info m) x, vecCast (semObj_replicate_info n) y) ∈ R := by
  obtain ⟨d, hd⟩ := GAA.exists_eval_eq R
  obtain ⟨C, hC_tb, hC_eq⟩ := exists_textbookCircuit_ofGAA d
  refine ⟨C, hC_tb, fun x y ↦ ?_⟩
  rw [hC_eq, mem_eval_ofGAA, hd]

end TextbookGAABlocks

section MeasurementControlledSources

/-- Textbook voltage-controlled current source (`main.tex:984-990`): measures the voltage across
the first electrical wire via `voltmeter` and feeds the reading directly to a `ccsource` on the
second electrical wire. -/
def vccsource : EECirc [.elec, .elec] [.elec, .elec] :=
  .comp (.tensor .voltmeter (.id [.elec]) : EECirc ([.elec] ++ [.elec]) ([.info, .elec] ++ [.elec]))
    (.comp
      (.castHom (by simp) (by simp) (.tensor (.swap [.info] [.elec]) (.id [.elec])) :
        EECirc ([.info, .elec] ++ [.elec]) ([.elec] ++ [.info, .elec]))
      (.tensor (.id [.elec]) .ccsource))

theorem isTextbookCircuit_vccsource : vccsource.IsTextbookCircuit := by
  dsimp only [vccsource]
  exact .comp (.tensor .voltmeter (.id _))
    (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.swap _ _) (.id _)))
      (.tensor (.id _) .ccsource))

theorem mem_eval_vccsource {u v : Fin 4 → RatFunc ℝ} :
    (u, v) ∈ vccsource.eval ↔ u 1 = 0 ∧ v 1 = 0 ∧ u 3 = v 3 ∧ u 3 = v 0 - u 0 := by
  dsimp only [vccsource]
  constructor
  · intro h
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, h1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, h2, h3⟩
    change Fin 5 → RatFunc ℝ at w₁ w₂
    rw [mem_eval_circ_castHom] at h2
    have ⟨hV', hW1'⟩ := mem_eval_circ_tensor.mp h1
    have ⟨hV_i1, hV_i2, hV_diff⟩ := mem_eval_voltmeter.mp hV'
    have hW1 := mem_eval_circ_id.mp hW1'
    have hW1_i := congrFun hW1 1
    have ⟨hsw', h2R'⟩ := mem_eval_circ_tensor.mp h2
    have ⟨hswL, hswR⟩ := mem_eval_circ_swap.mp hsw'
    have h2R := mem_eval_circ_id.mp h2R'
    have ⟨hW2', hcc'⟩ := mem_eval_circ_tensor.mp h3
    have hW2 := mem_eval_circ_id.mp hW2'
    have hW2_p := congrFun hW2 0
    have hW2_i := congrFun hW2 1
    have ⟨hcc_i, hcc_a⟩ := mem_eval_ccsource.mp hcc'
    have hv0 : w₁ 1 = v 0 := (congrFun hswR 0).trans hW2_p
    have hv1 : w₁ 2 = v 1 := (congrFun hswR 1).trans hW2_i
    have hw2_2 : w₂ 2 = w₁ 0 := (congrFun hswL 0).symm
    have hw2_4 : w₂ 4 = u 3 := (congrFun h2R 1).symm.trans hW1_i.symm
    refine ⟨hV_i1, hv1.symm.trans hV_i2, hw2_4.symm.trans hcc_i, ?_⟩
    have hcc_a' : w₂ 4 = w₂ 2 := hcc_a
    have hV_diff' : w₁ 0 = w₁ 1 - u 0 := hV_diff
    rw [← hw2_4, hcc_a', hw2_2, hV_diff', hv0]
  · rintro ⟨hu1, hv1, hi3, hrel⟩
    let w₁ : Fin 5 → RatFunc ℝ := ![v 0 - u 0, v 0, 0, u 2, u 3]
    let w₂ : Fin 5 → RatFunc ℝ := ![v 0, 0, v 0 - u 0, u 2, u 3]
    refine mem_eval_circ_comp.mpr ⟨w₁, mem_eval_circ_tensor.mpr
        ⟨mem_eval_voltmeter.mpr ⟨hu1, rfl, rfl⟩,
          mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩,
      mem_eval_circ_comp.mpr ⟨w₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_swap.mpr ⟨by ext r; fin_cases r; rfl, by ext r; fin_cases r <;> rfl⟩,
          mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩),
      mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by
            ext r; fin_cases r
            · rfl
            · exact hv1.symm),
          mem_eval_ccsource.mpr ⟨hi3, hrel⟩⟩⟩⟩

/-- Textbook current-controlled voltage source (`main.tex:985`): measures the current on the first
electrical wire via `ampmeter` and feeds the reading directly to a `cvsource` on the second
electrical wire. -/
def ccvsource : EECirc [.elec, .elec] [.elec, .elec] :=
  .comp (.tensor .ampmeter (.id [.elec]) : EECirc ([.elec] ++ [.elec]) ([.info, .elec] ++ [.elec]))
    (.comp
      (.castHom (by simp) (by simp) (.tensor (.swap [.info] [.elec]) (.id [.elec])) :
        EECirc ([.info, .elec] ++ [.elec]) ([.elec] ++ [.info, .elec]))
      (.tensor (.id [.elec]) .cvsource))

theorem isTextbookCircuit_ccvsource : ccvsource.IsTextbookCircuit := by
  dsimp only [ccvsource]
  exact .comp (.tensor .ampmeter (.id _))
    (.comp (EECirc.isTextbookCircuit_castHom _ _ (.tensor (.swap _ _) (.id _)))
      (.tensor (.id _) .cvsource))

theorem mem_eval_ccvsource {u v : Fin 4 → RatFunc ℝ} :
    (u, v) ∈ ccvsource.eval ↔ u 1 = v 1 ∧ v 0 = u 0 ∧ u 3 = v 3 ∧ v 2 - u 2 = u 1 := by
  dsimp only [ccvsource]
  constructor
  · intro h
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₁, h1, h⟩
    rw [mem_eval_circ_comp] at h; rcases h with ⟨w₂, h2, h3⟩
    change Fin 5 → RatFunc ℝ at w₁ w₂
    rw [mem_eval_circ_castHom] at h2
    have ⟨hA', hW1'⟩ := mem_eval_circ_tensor.mp h1
    have ⟨hA_i, hA_o, hA_p⟩ := mem_eval_ampmeter.mp hA'
    have hW1 := mem_eval_circ_id.mp hW1'
    have hW1_p := congrFun hW1 0
    have hW1_i := congrFun hW1 1
    have ⟨hsw', h2R'⟩ := mem_eval_circ_tensor.mp h2
    have ⟨hswL, hswR⟩ := mem_eval_circ_swap.mp hsw'
    have h2R := mem_eval_circ_id.mp h2R'
    have ⟨hW2', hcv'⟩ := mem_eval_circ_tensor.mp h3
    have hW2 := mem_eval_circ_id.mp hW2'
    have hW2_p := congrFun hW2 0
    have hW2_i := congrFun hW2 1
    have ⟨hcv_i, hcv_v⟩ := mem_eval_cvsource.mp hcv'
    have hv0 : w₁ 1 = v 0 := (congrFun hswR 0).trans hW2_p
    have hv1 : w₁ 2 = v 1 := (congrFun hswR 1).trans hW2_i
    have hw2_2 : w₂ 2 = w₁ 0 := (congrFun hswL 0).symm
    have hw2_3 : w₂ 3 = u 2 := (congrFun h2R 0).symm.trans hW1_p.symm
    have hw2_4 : w₂ 4 = u 3 := (congrFun h2R 1).symm.trans hW1_i.symm
    refine ⟨hA_i.trans hv1, hv0.symm.trans hA_p, hw2_4.symm.trans hcv_i, ?_⟩
    have hcv_v' : v 2 - w₂ 3 = w₂ 2 := hcv_v
    have hA_o' : w₁ 0 = u 1 := hA_o
    rw [← hw2_3, hcv_v', hw2_2, hA_o']
  · rintro ⟨hi1, hp0, hi3, hrel⟩
    let w₁ : Fin 5 → RatFunc ℝ := ![u 1, u 0, u 1, u 2, u 3]
    let w₂ : Fin 5 → RatFunc ℝ := ![u 0, u 1, u 1, u 2, u 3]
    refine mem_eval_circ_comp.mpr ⟨w₁, mem_eval_circ_tensor.mpr
        ⟨mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩,
          mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩,
      mem_eval_circ_comp.mpr ⟨w₂, (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_swap.mpr ⟨by ext r; fin_cases r; rfl, by ext r; fin_cases r <;> rfl⟩,
          mem_eval_circ_id.mpr (by ext r; fin_cases r <;> rfl)⟩),
      mem_eval_circ_tensor.mpr
        ⟨mem_eval_circ_id.mpr (by
            ext r; fin_cases r
            · exact hp0.symm
            · exact hi1),
          mem_eval_cvsource.mpr ⟨hi3, hrel⟩⟩⟩⟩

end MeasurementControlledSources

end

end Papers.arxiv_2106_07763
