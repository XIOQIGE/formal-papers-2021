module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.BasisConstruction

/-!
# Worked Basis Example and Erratum Witness on `K_4`

Formalizes the worked `K_4` flow-up basis example, stage star-LCM verification, and compiled-source
erratum counterexample `(0, 0, 60, 0) ∉ S_{K_4}` (Section 4 of Lauren L. Rose and Jeff Suzuki,
*Generalized Integer Splines on Arbitrary Graphs*, `arXiv:2111.02471`,
`journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.k4Graph`, `Papers.arxiv_2111_02471.vertexSet_k4Graph`,
  `Papers.arxiv_2111_02471.k4Graph_isLink_iff`, `Papers.arxiv_2111_02471.k4Graph_simple`,
  `Papers.arxiv_2111_02471.k4Graph_connected`: the complete graph `K_4` on `Fin 4`.
* `Papers.arxiv_2111_02471.k4Weight`, `Papers.arxiv_2111_02471.k4Weight_01`–`k4Weight_23`,
  `Papers.arxiv_2111_02471.k4Weight_pos`: positive edge weights on `k4Graph`.
* `Papers.arxiv_2111_02471.k4_flowUpBasis_example`: explicit minimal flow-up basis
  `(1, 1, 1, 1)`, `(0, 12, 12, 12)`, `(0, 0, 60, 60)`, `(0, 0, 0, 120)`.
* `Papers.arxiv_2111_02471.k4_collapseStage_stLcm`: stage star-LCM verification `1, 12, 60, 120`.
* `Papers.arxiv_2111_02471.k4_erratum_0_0_60_0_not_mem`: proof that `(0, 0, 60, 0)` is not a
  spline on `(k4Graph, k4Weight)`.

## Source correspondence

Anchored strictly to `journal.tex` (Section 4, lines 557–605):

* Example `\label{example:k4}` and Figure `\label{fig:basis}` (`k4collapse1.png`–`k4collapse5.png`):
  `k4Graph`, `k4Weight`, `k4_flowUpBasis_example`, `k4_collapseStage_stLcm`,
  `k4_erratum_0_0_60_0_not_mem`.

## Formalization Notes

* Example `\label{example:k4}` (`journal.tex`, line 599,
  `arXiv:2111.02471`): setting `g_4 = 0` yields `M_3 = (0, 0, 60, 0)`, which is not a spline in
  `S_{K_4}` because edge `{v_3, v_4}` (Figure `\label{fig:basis}`a / `k4collapse1.png`) has
  weight `8` and `60 ≢ 0 [ZMOD 8]` (`k4_erratum_0_0_60_0_not_mem`). Setting `g_4 = 60` gives the
  valid minimal flow-up spline `M_3 = (0, 0, 60, 60)` (`k4_flowUpBasis_example`).
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section ExampleK4

/-- The complete graph `K_4` on `Fin 4`. -/
@[expose]
def k4Graph : Graph (Fin 4) (Sym2 (Fin 4)) where
  vertexSet := Set.univ
  IsLink e u v := u ≠ v ∧ e = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' :=
    (Sym2.eq_iff.mp (h.2.symm.trans h'.2)).elim (fun h1 ↦ Or.inl h1.1) (fun h1 ↦ Or.inr h1.1)
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem vertexSet_k4Graph : V(k4Graph) = Set.univ := rfl

/-- Incidence characterization for `k4Graph`. -/
theorem k4Graph_isLink_iff (e : Sym2 (Fin 4)) (u v : Fin 4) :
    k4Graph.IsLink e u v ↔ u ≠ v ∧ e = s(u, v) := Iff.rfl

/-- `k4Graph` is simple. -/
theorem k4Graph_simple : k4Graph.Simple where
  not_isLoopAt _ _ h := h.1 rfl
  eq_of_isLink _ _ _ _ he hf := he.2.trans hf.2.symm

/-- `k4Graph` is connected. -/
theorem k4Graph_connected : k4Graph.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact Reachable.refl (Set.mem_univ x)
  · exact ((k4Graph_isLink_iff s(x, y) x y).mpr ⟨hxy, rfl⟩).reachable

private def k4PairWeight (i j : Fin 4) : ℕ :=
  if i = j then 1
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 6
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 6
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 12
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 20
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 15
  else 8

private theorem k4PairWeight_symm (i j : Fin 4) : k4PairWeight i j = k4PairWeight j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Edge weights on `k4Graph`: `{0,1} ↦ 6`, `{0,2} ↦ 6`, `{0,3} ↦ 12`, `{1,2} ↦ 20`,
`{1,3} ↦ 15`, `{2,3} ↦ 8`. -/
def k4Weight : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨k4PairWeight, k4PairWeight_symm⟩

@[simp]
theorem k4Weight_01 : k4Weight s(0, 1) = 6 := by rw [k4Weight, Sym2.lift_mk]; rfl

@[simp]
theorem k4Weight_02 : k4Weight s(0, 2) = 6 := by rw [k4Weight, Sym2.lift_mk]; rfl

@[simp]
theorem k4Weight_03 : k4Weight s(0, 3) = 12 := by rw [k4Weight, Sym2.lift_mk]; rfl

@[simp]
theorem k4Weight_12 : k4Weight s(1, 2) = 20 := by rw [k4Weight, Sym2.lift_mk]; rfl

@[simp]
theorem k4Weight_13 : k4Weight s(1, 3) = 15 := by rw [k4Weight, Sym2.lift_mk]; rfl

@[simp]
theorem k4Weight_23 : k4Weight s(2, 3) = 8 := by rw [k4Weight, Sym2.lift_mk]; rfl

/-- `k4Weight` is strictly positive on every edge of `k4Graph`. -/
theorem k4Weight_pos : IsPosWeight k4Graph k4Weight := by
  intro e he
  obtain ⟨u, v, _, rfl⟩ := k4Graph.exists_isLink_of_mem_edgeSet he
  rw [k4Weight, Sym2.lift_mk]
  change 0 < k4PairWeight u v
  fin_cases u <;> fin_cases v <;> decide

private def k4Ordering : Fin 4 ≃ V(k4Graph) :=
  (Equiv.Set.univ (Fin 4)).symm

private theorem k4Vec_mem_splineSubmodule (f : Fin 4 → ℤ)
    (hf : ∀ u v : Fin 4, u ≠ v → f u ≡ f v [ZMOD (k4PairWeight u v : ℤ)]) :
    (fun x : V(k4Graph) ↦ f x.1) ∈ splineSubmodule k4Graph k4Weight := by
  rw [mem_splineSubmodule_iff]
  rintro e u v ⟨huv, rfl⟩
  rw [k4Weight, Sym2.lift_mk]
  exact hf u v huv

private def k4BasisVecs : Fin 4 → splineSubmodule k4Graph k4Weight
  | 0 => onesSpline k4Graph k4Weight
  | 1 => ⟨fun x ↦ (![0, 12, 12, 12] : Fin 4 → ℤ) x.1,
      k4Vec_mem_splineSubmodule ![0, 12, 12, 12] (by decide)⟩
  | 2 => ⟨fun x ↦ (![0, 0, 60, 60] : Fin 4 → ℤ) x.1,
      k4Vec_mem_splineSubmodule ![0, 0, 60, 60] (by decide)⟩
  | 3 => ⟨fun x ↦ (![0, 0, 0, 120] : Fin 4 → ℤ) x.1,
      k4Vec_mem_splineSubmodule ![0, 0, 0, 120] (by decide)⟩

private theorem k4_mul_le_abs {c x : ℤ} (hc : 0 < c) (hdvd : c ∣ x) (hx : x ≠ 0) :
    c ≤ |x| := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [abs_of_neg (mul_neg_of_pos_of_neg hc hq), neg_mul_eq_mul_neg]
    exact le_mul_of_one_le_right hc.le (by omega)
  · simp at hx
  · rw [abs_of_pos (mul_pos hc hq)]
    exact le_mul_of_one_le_right hc.le (by omega)

private theorem k4BasisVecs_isMinimalFlowUp (i : Fin 4) :
    IsMinimalFlowUp k4Graph k4Weight k4Ordering i (k4BasisVecs i) := by
  have h01 : k4Graph.IsLink s(0, 1) 0 1 := ⟨by decide, rfl⟩
  have h02 : k4Graph.IsLink s(0, 2) 0 2 := ⟨by decide, rfl⟩
  have h03 : k4Graph.IsLink s(0, 3) 0 3 := ⟨by decide, rfl⟩
  have h12 : k4Graph.IsLink s(1, 2) 1 2 := ⟨by decide, rfl⟩
  have h13 : k4Graph.IsLink s(1, 3) 1 3 := ⟨by decide, rfl⟩
  have h23 : k4Graph.IsLink s(2, 3) 2 3 := ⟨by decide, rfl⟩
  match i with
  | 0 =>
    exact onesSpline_isMinimalFlowUp k4Graph k4Weight (by decide) k4Ordering
  | 1 =>
    refine ⟨(mem_flowUpClass_lt_iff (by decide)).mpr ⟨fun j hj ↦ ?_, by decide⟩, by decide,
      fun F hF ↦ ?_⟩
    · have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      rfl
    · obtain ⟨hF0, hF1⟩ := (mem_flowUpClass_lt_iff (by decide)).mp hF
      have hF1' : F.1 ⟨1, trivial⟩ ≠ 0 := hF1
      have hz0 : F.1 ⟨0, trivial⟩ = 0 := hF0 0 (by decide)
      have m01 := F.2 h01
      have m03 := F.2 h03
      have m23 := F.2 h23
      have m12 := F.2 h12
      rw [hz0, k4Weight_01] at m01
      rw [hz0, k4Weight_03] at m03
      rw [k4Weight_23] at m23
      rw [k4Weight_12] at m12
      have h6_dvd : (6 : ℤ) ∣ F.1 ⟨1, trivial⟩ := Int.modEq_zero_iff_dvd.mp m01.symm
      obtain ⟨q3, hq3⟩ := Int.modEq_zero_iff_dvd.mp m03.symm
      obtain ⟨q23, hq23⟩ := m23.dvd
      obtain ⟨q12, hq12⟩ := m12.dvd
      have h4_dvd : (4 : ℤ) ∣ F.1 ⟨1, trivial⟩ := ⟨3 * q3 - 2 * q23 - 5 * q12, by omega⟩
      have h12_dvd : (12 : ℤ) ∣ F.1 ⟨1, trivial⟩ := Int.natCast_dvd.mpr <|
        show Nat.lcm 6 4 ∣ (F.1 ⟨1, trivial⟩).natAbs from
          Nat.lcm_dvd (Int.natCast_dvd.mp h6_dvd) (Int.natCast_dvd.mp h4_dvd)
      have hF1_eq : leadingTerm k4Ordering 1 F = F.1 ⟨1, trivial⟩ := rfl
      have hB1_eq : leadingTerm k4Ordering 1 (k4BasisVecs 1) = 12 := rfl
      rw [hF1_eq, hB1_eq]
      exact k4_mul_le_abs (by decide) h12_dvd hF1'
  | 2 =>
    refine ⟨(mem_flowUpClass_lt_iff (by decide)).mpr ⟨fun j hj ↦ ?_, by decide⟩, by decide,
      fun F hF ↦ ?_⟩
    · have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp at hj ⊢
      rcases hj_cases with rfl | rfl <;> rfl
    · obtain ⟨hF0, hF2⟩ := (mem_flowUpClass_lt_iff (by decide)).mp hF
      have hF2' : F.1 ⟨2, trivial⟩ ≠ 0 := hF2
      have hz0 : F.1 ⟨0, trivial⟩ = 0 := hF0 0 (by decide)
      have hz1 : F.1 ⟨1, trivial⟩ = 0 := hF0 1 (by decide)
      have m02 := F.2 h02
      have m12 := F.2 h12
      rw [hz0, k4Weight_02] at m02
      rw [hz1, k4Weight_12] at m12
      have h6_dvd : (6 : ℤ) ∣ F.1 ⟨2, trivial⟩ := Int.modEq_zero_iff_dvd.mp m02.symm
      have h20_dvd : (20 : ℤ) ∣ F.1 ⟨2, trivial⟩ := Int.modEq_zero_iff_dvd.mp m12.symm
      have h60_dvd : (60 : ℤ) ∣ F.1 ⟨2, trivial⟩ := Int.natCast_dvd.mpr <|
        show Nat.lcm 6 20 ∣ (F.1 ⟨2, trivial⟩).natAbs from
          Nat.lcm_dvd (Int.natCast_dvd.mp h6_dvd) (Int.natCast_dvd.mp h20_dvd)
      have hF2_eq : leadingTerm k4Ordering 2 F = F.1 ⟨2, trivial⟩ := rfl
      have hB2_eq : leadingTerm k4Ordering 2 (k4BasisVecs 2) = 60 := rfl
      rw [hF2_eq, hB2_eq]
      exact k4_mul_le_abs (by decide) h60_dvd hF2'
  | 3 =>
    refine ⟨(mem_flowUpClass_lt_iff (by decide)).mpr ⟨fun j hj ↦ ?_, by decide⟩, by decide,
      fun F hF ↦ ?_⟩
    · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp at hj ⊢
      rcases hj_cases with rfl | rfl | rfl <;> rfl
    · obtain ⟨hF0, hF3⟩ := (mem_flowUpClass_lt_iff (by decide)).mp hF
      have hF3' : F.1 ⟨3, trivial⟩ ≠ 0 := hF3
      have hz0 : F.1 ⟨0, trivial⟩ = 0 := hF0 0 (by decide)
      have hz1 : F.1 ⟨1, trivial⟩ = 0 := hF0 1 (by decide)
      have hz2 : F.1 ⟨2, trivial⟩ = 0 := hF0 2 (by decide)
      have m03 := F.2 h03
      have m13 := F.2 h13
      have m23 := F.2 h23
      rw [hz0, k4Weight_03] at m03
      rw [hz1, k4Weight_13] at m13
      rw [hz2, k4Weight_23] at m23
      have h12_dvd : (12 : ℤ) ∣ F.1 ⟨3, trivial⟩ := Int.modEq_zero_iff_dvd.mp m03.symm
      have h15_dvd : (15 : ℤ) ∣ F.1 ⟨3, trivial⟩ := Int.modEq_zero_iff_dvd.mp m13.symm
      have h8_dvd : (8 : ℤ) ∣ F.1 ⟨3, trivial⟩ := Int.modEq_zero_iff_dvd.mp m23.symm
      have h60_dvd : Nat.lcm 12 15 ∣ (F.1 ⟨3, trivial⟩).natAbs :=
        Nat.lcm_dvd (Int.natCast_dvd.mp h12_dvd) (Int.natCast_dvd.mp h15_dvd)
      have h120_dvd : (120 : ℤ) ∣ F.1 ⟨3, trivial⟩ := Int.natCast_dvd.mpr <|
        show Nat.lcm (Nat.lcm 12 15) 8 ∣ (F.1 ⟨3, trivial⟩).natAbs from
          Nat.lcm_dvd h60_dvd (Int.natCast_dvd.mp h8_dvd)
      have hF3_eq : leadingTerm k4Ordering 3 F = F.1 ⟨3, trivial⟩ := rfl
      have hB3_eq : leadingTerm k4Ordering 3 (k4BasisVecs 3) = 120 := rfl
      rw [hF3_eq, hB3_eq]
      exact k4_mul_le_abs (by decide) h120_dvd hF3'

/-- Explicit minimal flow-up basis on `(k4Graph, k4Weight)` consisting of `M₁ = ![1,1,1,1]`,
`M₂ = ![0,12,12,12]`, `M₃ = ![0,0,60,60]`, and `M₄ = ![0,0,0,120]`. -/
theorem k4_flowUpBasis_example :
    let v : Fin 4 ≃ V(k4Graph) := (Equiv.Set.univ (Fin 4)).symm
    ∃ (b : Module.Basis (Fin 4) ℤ (splineSubmodule k4Graph k4Weight)),
      (∀ i : Fin 4, IsMinimalFlowUp k4Graph k4Weight v i (b i)) ∧
      (∀ x : V(k4Graph), (b 0).1 x = (![1, 1, 1, 1] : Fin 4 → ℤ) x.1) ∧
      (∀ x : V(k4Graph), (b 1).1 x = (![0, 12, 12, 12] : Fin 4 → ℤ) x.1) ∧
      (∀ x : V(k4Graph), (b 2).1 x = (![0, 0, 60, 60] : Fin 4 → ℤ) x.1) ∧
      (∀ x : V(k4Graph), (b 3).1 x = (![0, 0, 0, 120] : Fin 4 → ℤ) x.1) := by
  let b := flowUpBasisOfMinimal k4Graph k4Weight k4Ordering k4BasisVecs k4BasisVecs_isMinimalFlowUp
  refine ⟨b, fun i ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [flowUpBasisOfMinimal_apply]
    exact k4BasisVecs_isMinimalFlowUp i
  · rw [flowUpBasisOfMinimal_apply]
    rcases x with ⟨x, hx⟩
    fin_cases x <;> rfl
  · rw [flowUpBasisOfMinimal_apply]; rfl
  · rw [flowUpBasisOfMinimal_apply]; rfl
  · rw [flowUpBasisOfMinimal_apply]; rfl

/-- Stage star-LCMs on `(k4Graph, k4Weight)` along the standard ordering match the leading terms
`1, 12, 60, 120`. -/
theorem k4_collapseStage_stLcm :
    let v : Fin 4 ≃ V(k4Graph) := (Equiv.Set.univ (Fin 4)).symm
    stLcm (collapseStageGraph k4Graph k4Weight v 0)
        (collapseStageWeight k4Graph k4Weight v 0) (v 0).1 = 1 ∧
      stLcm (collapseStageGraph k4Graph k4Weight v 1)
        (collapseStageWeight k4Graph k4Weight v 1) (v 1).1 = 12 ∧
      stLcm (collapseStageGraph k4Graph k4Weight v 2)
        (collapseStageWeight k4Graph k4Weight v 2) (v 2).1 = 60 ∧
      stLcm (collapseStageGraph k4Graph k4Weight v 3)
        (collapseStageWeight k4Graph k4Weight v 3) (v 3).1 = 120 := by
  intro v
  have hS := k4Graph_simple
  obtain ⟨b, hb_min, _, hb1, hb2, hb3⟩ := k4_flowUpBasis_example
  have h0 : stLcm (collapseStageGraph k4Graph k4Weight v 0)
      (collapseStageWeight k4Graph k4Weight v 0) (v 0).1 = 1 :=
    collapseStageGraph_zero_stLcm_eq_one k4Graph k4Weight v rfl
  have h1 := @leadingTerm_eq_stLcm_of_isMinimalFlowUp _ _ k4Graph hS k4Weight k4Weight_pos _ v
    1 (b 1) (hb_min 1)
  have h2 := @leadingTerm_eq_stLcm_of_isMinimalFlowUp _ _ k4Graph hS k4Weight k4Weight_pos _ v
    2 (b 2) (hb_min 2)
  have h3 := @leadingTerm_eq_stLcm_of_isMinimalFlowUp _ _ k4Graph hS k4Weight k4Weight_pos _ v
    3 (b 3) (hb_min 3)
  have h1_ne : ((1 : Fin 4) : ℕ) ≠ 0 := by decide
  have h2_ne : ((2 : Fin 4) : ℕ) ≠ 0 := by decide
  have h3_ne : ((3 : Fin 4) : ℕ) ≠ 0 := by decide
  simp only [leadingTerm_apply, h1_ne, ↓reduceIte] at h1
  simp only [leadingTerm_apply, h2_ne, ↓reduceIte] at h2
  simp only [leadingTerm_apply, h3_ne, ↓reduceIte] at h3
  have h1_val : (![0, 12, 12, 12] : Fin 4 → ℤ) (v 1).1 = 12 := rfl
  have h2_val : (![0, 0, 60, 60] : Fin 4 → ℤ) (v 2).1 = 60 := rfl
  have h3_val : (![0, 0, 0, 120] : Fin 4 → ℤ) (v 3).1 = 120 := rfl
  rw [hb1 (v 1), h1_val] at h1
  rw [hb2 (v 2), h2_val] at h2
  rw [hb3 (v 3), h3_val] at h3
  refine ⟨h0, ?_, ?_, ?_⟩ <;> omega

/-- Erratum witness for the `K_4` example: `(0, 0, 60, 0)` does not belong to
`splineSubmodule k4Graph k4Weight` because `60 ≢ 0 [ZMOD 8]` along the edge `{2, 3}`. -/
theorem k4_erratum_0_0_60_0_not_mem :
    (fun x : V(k4Graph) ↦ (![0, 0, 60, 0] : Fin 4 → ℤ) x.1) ∉
      splineSubmodule k4Graph k4Weight := by
  intro hmem
  have h23 : k4Graph.IsLink s(2, 3) 2 3 := ⟨by decide, rfl⟩
  have hmod := (mem_splineSubmodule_iff.mp hmem) h23
  rw [k4Weight_23] at hmod
  have hmod' : (60 : ℤ) ≡ 0 [ZMOD 8] := hmod
  exact absurd hmod' (by decide)

end ExampleK4

end Papers.arxiv_2111_02471

end
