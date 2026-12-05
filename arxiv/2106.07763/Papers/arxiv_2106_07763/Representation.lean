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
import Mathlib.Tactic.Ring

/-!
# Representation Theorem (Section 5.1, Appendix A.3)

This module formalizes **Theorem `thm:representation`** of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`, `main.tex:896-908`,
Appendix A.3 `main.tex:1154-1185`):

- `onePortImpedanceGAA`: explicit `GAA (RatFunc ℝ) 1 1` impedance diagram obtained by grounding
  the input potential (`wunit`) and discarding the output current (`bcounit`).
- `representation_onePort` (**Theorem `thm:representation`**): every one-port circuit
  `C : EECirc [.elec] [.elec]` is semantically equivalent to `EECirc.impedanceBox
  (onePortImpedanceGAA C)`.
- `genOnePortImpedanceGAA` and `representation_genOnePort`: generalized one-port representation
  for circuits with additional input/output information wires.
-/

namespace Papers.arxiv_2106_07763

public section

section RepresentationTheorem

/-- Explicit `GAA` impedance diagram extracted from an arbitrary 1-port circuit
`C : EECirc [.elec] [.elec]` by grounding the input potential (`wunit`) and discarding the output
current (`bcounit`) (`main.tex:900-903`, Appendix A.3 `main.tex:1154-1185`). -/
noncomputable def onePortImpedanceGAA (C : EECirc [.elec] [.elec]) : GAA (RatFunc ℝ) 1 1 :=
  .comp (GAA.castHom (by decide : 0 + 1 = 1) (by decide : 1 + 1 = 2) (.tensor .wunit (.id 1)))
    (.comp C.toGAA
      (GAA.castHom (by decide : 1 + 1 = 2) (by decide : 1 + 0 = 1) (.tensor (.id 1) .bcounit)))

theorem isLinear_onePortImpedanceGAA {C : EECirc [.elec] [.elec]} (hC : C.IsSourceFree) :
    (onePortImpedanceGAA C).IsLinear := by
  dsimp only [onePortImpedanceGAA]
  exact .comp (GAA.isLinear_castHom _ _ (.tensor .wunit (.id 1)))
    (.comp (EECirc.isLinear_toGAA_of_isSourceFree hC)
      (GAA.isLinear_castHom _ _ (.tensor (.id 1) .bcounit)))

theorem mem_eval_onePortImpedanceGAA (C : EECirc [.elec] [.elec])
    {i d : Fin 1 → RatFunc ℝ} :
    (i, d) ∈ (onePortImpedanceGAA C).eval ↔
      ∃ i₂ : RatFunc ℝ, (vec2 0 (i 0), vec2 (d 0) i₂) ∈ C.eval := by
  dsimp only [onePortImpedanceGAA]
  simp only [mem_eval_comp, mem_eval_castHom, mem_eval_tensor, mem_eval_wunit, mem_eval_id,
    mem_eval_bcounit, and_true]
  constructor
  · rintro ⟨w₁, ⟨hw1_0, hw1_1⟩, w₂, hC, hw2_0⟩
    have hw1 : w₁ = vec2 0 (i 0) := by
      ext r; fin_cases r
      · exact hw1_0
      · exact (congrFun hw1_1 0).symm
    have hw2 : w₂ = vec2 (d 0) (w₂ 1) := by
      ext r; fin_cases r
      · exact congrFun hw2_0 0
      · rfl
    refine ⟨w₂ 1, ?_⟩
    rw [← hw1, ← hw2, EECirc.eval_eq_toGAA_eval]
    exact hC
  · rintro ⟨i₂, hC⟩
    rw [EECirc.eval_eq_toGAA_eval] at hC
    refine ⟨vec2 0 (i 0), ⟨rfl, by ext r; fin_cases r; rfl⟩, vec2 (d 0) i₂, hC,
      by ext r; fin_cases r; rfl⟩

/-- **Theorem `thm:representation` (Representation Theorem; `main.tex:896-908`)**:
every one-port circuit `C : EECirc [.elec] [.elec]` is semantically equivalent to the impedance
box `EECirc.impedanceBox (onePortImpedanceGAA C)`. -/
theorem representation_onePort (C : EECirc [.elec] [.elec]) :
    SemEq C (.impedanceBox (onePortImpedanceGAA C)) := by
  ext ⟨u, v⟩
  rw [mem_eval_impedanceBox, mem_eval_onePortImpedanceGAA]
  constructor
  · intro hC
    have hi : u 1 = v 1 := by
      have h := conservation_of_currents C u v hC
      rwa [sumCurrents_elec, sumCurrents_elec] at h
    refine ⟨hi, v 1, ?_⟩
    have hshift := relativity_of_potentials C (-u 0) u v hC
    rw [shiftVolt_elec, shiftVolt_elec] at hshift
    convert hshift using 2
    · ext r; fin_cases r
      · change 0 = u 0 + -u 0; ring
      · rfl
    · ext r; fin_cases r
      · change v 0 - u 0 = v 0 + -u 0; ring
      · rfl
  · rintro ⟨hi, i₂, hC⟩
    have hi₂ : u 1 = i₂ := by
      have h := conservation_of_currents C _ _ hC
      rwa [sumCurrents_elec, sumCurrents_elec] at h
    have hshift := relativity_of_potentials C (u 0) _ _ hC
    rw [shiftVolt_elec, shiftVolt_elec] at hshift
    convert hshift using 2
    · ext r; fin_cases r
      · change u 0 = 0 + u 0; ring
      · rfl
    · ext r; fin_cases r
      · change v 0 = v 0 - u 0 + u 0; ring
      · change v 1 = i₂; exact hi.symm.trans hi₂

/-- Generalized impedance `GAA` diagram extracted from a circuit `C : EECirc (info^m ++ [elec])
(info^n ++ [elec])` by grounding the input potential (`wunit`) and discarding the output current
(`bcounit`). -/
noncomputable def genOnePortImpedanceGAA {m n : ℕ}
    (C : EECirc (List.replicate m .info ++ [.elec]) (List.replicate n .info ++ [.elec])) :
    GAA (RatFunc ℝ) (m + 1) (n + 1) :=
  let pre : GAA (RatFunc ℝ) (m + 1) (semObj (List.replicate m .info ++ [.elec])) :=
    GAA.castHom (by omega : m + 1 = m + 1)
      (by simp : m + 2 = semObj (List.replicate m .info ++ [.elec]))
      (.tensor (.id m) (GAA.castHom (by decide : 0 + 1 = 1) (by decide : 1 + 1 = 2)
        (.tensor .wunit (.id 1))))
  let post : GAA (RatFunc ℝ) (semObj (List.replicate n .info ++ [.elec])) (n + 1) :=
    GAA.castHom (by simp : n + 2 = semObj (List.replicate n .info ++ [.elec]))
      (by omega : n + 1 = n + 1)
      (.tensor (.id n) (GAA.castHom (by decide : 1 + 1 = 2) (by decide : 1 + 0 = 1)
        (.tensor (.id 1) .bcounit)))
  .comp pre (.comp C.toGAA post)

theorem isLinear_genOnePortImpedanceGAA {m n : ℕ}
    {C : EECirc (List.replicate m .info ++ [.elec]) (List.replicate n .info ++ [.elec])}
    (hC : C.IsSourceFree) :
    (genOnePortImpedanceGAA C).IsLinear := by
  dsimp only [genOnePortImpedanceGAA]
  exact .comp (GAA.isLinear_castHom _ _
      (.tensor (.id m) (GAA.isLinear_castHom _ _ (.tensor .wunit (.id 1)))))
    (.comp (EECirc.isLinear_toGAA_of_isSourceFree hC)
      (GAA.isLinear_castHom _ _
        (.tensor (.id n) (GAA.isLinear_castHom _ _ (.tensor (.id 1) .bcounit)))))

/-- Generalized Representation Theorem for one-port circuits carrying `m` input and `n` output
information wires. -/
theorem representation_genOnePort {m n : ℕ}
    (C : EECirc (List.replicate m .info ++ [.elec]) (List.replicate n .info ++ [.elec])) :
    SemEq C (.genImpedance (genOnePortImpedanceGAA C)) := by
  ext ⟨u, v⟩
  rw [mem_eval_genImpedance]
  dsimp only [genOnePortImpedanceGAA]
  simp only [mem_eval_comp, mem_eval_castHom, mem_eval_tensor, mem_eval_id, mem_eval_wunit,
    mem_eval_bcounit, and_true, ← EECirc.eval_eq_toGAA_eval]
  have hm2 : semObj (List.replicate m .info ++ [.elec]) = m + 2 := by simp
  have hn2 : semObj (List.replicate n .info ++ [.elec]) = n + 2 := by simp
  let u' : Fin (m + 2) → RatFunc ℝ := vecCast hm2 u
  let v' : Fin (n + 2) → RatFunc ℝ := vecCast hn2 v
  have hshift_info_u : ∀ δ,
      vecLeft (m := m) (n := 2) (vecCast hm2 (shiftVolt δ u)) =
        vecLeft (m := m) (n := 2) u' := fun δ ↦ by
    have h1 := vecLeft_shiftVolt (u := List.replicate m .info) (v := [.elec]) δ u
    rw [shiftVolt_replicate_info] at h1
    ext i
    have hi := congrFun h1 (Fin.cast (semObj_replicate_info m).symm i)
    dsimp only [u', vecLeft_apply, vecCast_apply] at hi ⊢
    exact (vec_congr (shiftVolt δ u) (by simp)).trans (hi.trans (vec_congr u (by simp)))
  have hshift_info_v : ∀ δ,
      vecLeft (m := n) (n := 2) (vecCast hn2 (shiftVolt δ v)) =
        vecLeft (m := n) (n := 2) v' := fun δ ↦ by
    have h1 := vecLeft_shiftVolt (u := List.replicate n .info) (v := [.elec]) δ v
    rw [shiftVolt_replicate_info] at h1
    ext i
    have hi := congrFun h1 (Fin.cast (semObj_replicate_info n).symm i)
    dsimp only [v', vecLeft_apply, vecCast_apply] at hi ⊢
    exact (vec_congr (shiftVolt δ v) (by simp)).trans (hi.trans (vec_congr v (by simp)))
  constructor
  · intro hC
    have hi : u' (Fin.natAdd m 1) = v' (Fin.natAdd n 1) := by
      have h := conservation_of_currents C u v hC
      rw [sumCurrents_append, sumCurrents_append, sumCurrents_replicate_info,
        sumCurrents_replicate_info, zero_add, zero_add, sumCurrents_elec, sumCurrents_elec] at h
      dsimp only [u', v', vecRight_apply, vecCast_apply] at h ⊢
      exact (vec_congr u (by simp)).trans (h.trans (vec_congr v (by simp)))
    let δ : RatFunc ℝ := -u' (Fin.natAdd m 0)
    have hshift : (shiftVolt δ u, shiftVolt δ v) ∈ C.eval :=
      relativity_of_potentials C δ u v hC
    have hRu := vecRight_shiftVolt (u := List.replicate m .info) (v := [.elec]) δ u
    have hRv := vecRight_shiftVolt (u := List.replicate n .info) (v := [.elec]) δ v
    rw [shiftVolt_elec] at hRu hRv
    refine ⟨hi, shiftVolt δ u, ⟨?_, ?_, ?_⟩, shiftVolt δ v, hshift, ?_, ?_⟩
    · ext i
      have h := congrFun (hshift_info_u δ) i
      dsimp only [u', vecLeft_apply, vecCast_apply] at h ⊢
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact (vec_congr u (by simp)).trans (h.symm.trans (vec_congr (shiftVolt δ u) (by simp)))
    · have h0 := congrFun hRu 0
      dsimp only [δ, u', vecLeft_apply, vecRight_apply, vecCast_apply, vec2_apply] at h0 ⊢
      have hval : shiftVolt (-vecCast hm2 u (Fin.natAdd m 0)) u
          (Fin.cast (semObj_append (List.replicate m .info) [.elec]).symm
            (Fin.natAdd (semObj (List.replicate m .info)) (0 : Fin 2))) =
          vecCast hm2 u (Fin.natAdd m 0) + -vecCast hm2 u (Fin.natAdd m 0) :=
        h0.trans (congrArg (· + _) (vec_congr u (by simp)))
      calc shiftVolt (-vecCast hm2 u (Fin.natAdd m 0)) u _
          = shiftVolt (-vecCast hm2 u (Fin.natAdd m 0)) u
              (Fin.cast (semObj_append (List.replicate m .info) [.elec]).symm
                (Fin.natAdd (semObj (List.replicate m .info)) (0 : Fin 2))) :=
            vec_congr (shiftVolt _ u) (by simp)
        _ = _ := hval
        _ = 0 := by ring
    · ext i; fin_cases i
      have h1 := congrFun hRu 1
      dsimp only [δ, u', vecRight_apply, vecCast_apply, vec2_apply] at h1 ⊢
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      exact (vec_congr u (by simp)).trans
        (h1.symm.trans (vec_congr (shiftVolt _ u) (by simp)))
    · ext j
      have h := congrFun (hshift_info_v δ) j
      dsimp only [v', vecLeft_apply, vecCast_apply] at h ⊢
      rw [vecAppend_apply_lt _ _ _ (by simp)]
      exact (vec_congr (shiftVolt δ v) (by simp)).trans (h.trans (vec_congr v (by simp)))
    · ext j; fin_cases j
      have h0 := congrFun hRv 0
      dsimp only [δ, u', v', vecLeft_apply, vecRight_apply, vecCast_apply, vec2_apply] at h0 ⊢
      rw [vecAppend_apply_ge _ _ _ (by simp)]
      have hval : shiftVolt (-vecCast hm2 u (Fin.natAdd m 0)) v
          (Fin.cast (semObj_append (List.replicate n .info) [.elec]).symm
            (Fin.natAdd (semObj (List.replicate n .info)) (0 : Fin 2))) =
          vecCast hn2 v (Fin.natAdd n 0) + -vecCast hm2 u (Fin.natAdd m 0) :=
        h0.trans (congrArg (· + _) (vec_congr v (by simp)))
      calc shiftVolt (-vecCast hm2 u (Fin.natAdd m 0)) v _
          = shiftVolt (-vecCast hm2 u (Fin.natAdd m 0)) v
              (Fin.cast (semObj_append (List.replicate n .info) [.elec]).symm
                (Fin.natAdd (semObj (List.replicate n .info)) (0 : Fin 2))) :=
            vec_congr (shiftVolt _ v) (by simp)
        _ = _ := hval
        _ = _ := by dsimp only [vec1_apply, vecCast_apply]; ring
  · rintro ⟨hi, w₁, ⟨hw1_L, hw1_0, hw1_1⟩, w₂, hC, hw2_L, hw2_0⟩
    have hcons : vecCast hm2 w₁ (Fin.natAdd m 1) = vecCast hn2 w₂ (Fin.natAdd n 1) := by
      have h := conservation_of_currents C w₁ w₂ hC
      rw [sumCurrents_append, sumCurrents_append, sumCurrents_replicate_info,
        sumCurrents_replicate_info, zero_add, zero_add, sumCurrents_elec, sumCurrents_elec] at h
      dsimp only [vecRight_apply, vecCast_apply] at h ⊢
      exact (vec_congr w₁ (by simp)).trans (h.trans (vec_congr w₂ (by simp)))
    let δ : RatFunc ℝ := u' (Fin.natAdd m 0)
    have hshift : (shiftVolt δ w₁, shiftVolt δ w₂) ∈ C.eval :=
      relativity_of_potentials C δ w₁ w₂ hC
    have hRw1 := vecRight_shiftVolt (u := List.replicate m .info) (v := [.elec]) δ w₁
    have hRw2 := vecRight_shiftVolt (u := List.replicate n .info) (v := [.elec]) δ w₂
    rw [shiftVolt_elec] at hRw1 hRw2
    have hLw1 := vecLeft_shiftVolt (u := List.replicate m .info) (v := [.elec]) δ w₁
    have hLw2 := vecLeft_shiftVolt (u := List.replicate n .info) (v := [.elec]) δ w₂
    rw [shiftVolt_replicate_info] at hLw1 hLw2
    have hu_eq : shiftVolt δ w₁ = u := by
      ext r
      by_cases hr : r.1 < m
      · have h1 := congrFun hLw1 ⟨r.1, by simp [hr]⟩
        have h2 := congrFun hw1_L ⟨r.1, hr⟩
        dsimp only [u', vecLeft_apply, vecCast_apply] at h1 h2
        rw [vecAppend_apply_lt _ _ _ (by simp [hr])] at h2
        exact (vec_congr (shiftVolt δ w₁) (by simp)).trans
          (h1.trans ((vec_congr w₁ (by simp)).trans (h2.symm.trans (vec_congr u (by simp)))))
      · have hr_lt : r.1 < m + 2 := by
          have := r.2; simp only [semObj_append, semObj_replicate_info] at this; exact this
        have h01 : r.1 = m ∨ r.1 = m + 1 := by omega
        rcases h01 with h0 | h1
        · have hs := congrFun hRw1 0
          dsimp only [δ, u', vecRight_apply, vecCast_apply, vec2_apply] at hs
          have hw10' : w₁ (Fin.cast (semObj_append (List.replicate m .info) [.elec]).symm
              (Fin.natAdd (semObj (List.replicate m .info)) 0)) = 0 :=
            (vec_congr w₁ (by simp)).trans hw1_0
          calc shiftVolt δ w₁ r
              = shiftVolt δ w₁ (Fin.cast (semObj_append (List.replicate m .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate m .info)) 0)) :=
                vec_congr (shiftVolt δ w₁) (by simp [h0])
            _ = w₁ (Fin.cast (semObj_append (List.replicate m .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate m .info)) 0)) + δ := hs
            _ = 0 + δ := by rw [hw10']
            _ = u r := by
              rw [zero_add]; exact vec_congr u (by simp [h0])
        · have hs := congrFun hRw1 1
          have h1' := congrFun hw1_1 0
          dsimp only [u', vecRight_apply, vecCast_apply, vec2_apply] at hs h1'
          rw [vecAppend_apply_ge _ _ _ (by simp)] at h1'
          calc shiftVolt δ w₁ r
              = shiftVolt δ w₁ (Fin.cast (semObj_append (List.replicate m .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate m .info)) 1)) :=
                vec_congr (shiftVolt δ w₁) (by simp [h1])
            _ = w₁ (Fin.cast (semObj_append (List.replicate m .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate m .info)) 1)) := hs
            _ = u r :=
              (vec_congr w₁ (by simp)).trans (h1'.symm.trans (vec_congr u (by simp [h1])))
    have hv_eq : shiftVolt δ w₂ = v := by
      ext r
      by_cases hr : r.1 < n
      · have h1 := congrFun hLw2 ⟨r.1, by simp [hr]⟩
        have h2 := congrFun hw2_L ⟨r.1, hr⟩
        dsimp only [v', vecLeft_apply, vecCast_apply] at h1 h2
        rw [vecAppend_apply_lt _ _ _ (by simp [hr])] at h2
        exact (vec_congr (shiftVolt δ w₂) (by simp)).trans
          (h1.trans ((vec_congr w₂ (by simp)).trans (h2.trans (vec_congr v (by simp)))))
      · have hr_lt : r.1 < n + 2 := by
          have := r.2; simp only [semObj_append, semObj_replicate_info] at this; exact this
        have h01 : r.1 = n ∨ r.1 = n + 1 := by omega
        rcases h01 with h0 | h1
        · have hs := congrFun hRw2 0
          have h0' := congrFun hw2_0 0
          dsimp only [δ, u', v', vecLeft_apply, vecRight_apply, vecCast_apply, vec2_apply] at hs h0'
          rw [vecAppend_apply_ge _ _ _ (by simp)] at h0'
          have hw20' : w₂ (Fin.cast (semObj_append (List.replicate n .info) [.elec]).symm
              (Fin.natAdd (semObj (List.replicate n .info)) 0)) =
              v' (Fin.natAdd n 0) - u' (Fin.natAdd m 0) :=
            (vec_congr w₂ (by simp)).trans h0'
          calc shiftVolt δ w₂ r
              = shiftVolt δ w₂ (Fin.cast (semObj_append (List.replicate n .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate n .info)) 0)) :=
                vec_congr (shiftVolt δ w₂) (by simp [h0])
            _ = w₂ (Fin.cast (semObj_append (List.replicate n .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate n .info)) 0)) + δ := hs
            _ = (v' (Fin.natAdd n 0) - u' (Fin.natAdd m 0)) + u' (Fin.natAdd m 0) := by
                rw [hw20']
            _ = v' (Fin.natAdd n 0) := by ring
            _ = v r := vec_congr v (by simp [h0])
        · have hs := congrFun hRw2 1
          have h1' := congrFun hw1_1 0
          dsimp only [u', v', vecRight_apply, vecCast_apply, vec2_apply] at hs h1' hi hcons
          rw [vecAppend_apply_ge _ _ _ (by simp)] at h1'
          calc shiftVolt δ w₂ r
              = shiftVolt δ w₂ (Fin.cast (semObj_append (List.replicate n .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate n .info)) 1)) :=
                vec_congr (shiftVolt δ w₂) (by simp [h1])
            _ = w₂ (Fin.cast (semObj_append (List.replicate n .info) [.elec]).symm
                  (Fin.natAdd (semObj (List.replicate n .info)) 1)) := hs
            _ = vecCast hn2 w₂ (Fin.natAdd n 1) := vec_congr w₂ (by simp)
            _ = vecCast hm2 w₁ (Fin.natAdd m 1) := hcons.symm
            _ = u' (Fin.natAdd m 1) :=
                (vec_congr w₁ (by simp)).trans (h1'.symm.trans (vec_congr u (by simp)))
            _ = v' (Fin.natAdd n 1) := hi
            _ = v r := vec_congr v (by simp [h1])
    rw [← hu_eq, ← hv_eq]
    exact hshift

end RepresentationTheorem

end

end Papers.arxiv_2106_07763
