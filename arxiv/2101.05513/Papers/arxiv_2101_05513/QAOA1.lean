module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.ProductStateTrace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-$1$ QAOA Formula, Term $A$ of Appendix B.1, and Exact Optimum (`arXiv:2101.05513`)

This module proves the depth-$1$ QAOA expected cut probability formula on triangle-free
$D$-regular graphs (`3 < G.egirth`, Corollary 1 of Wang et al. 2018; used in Appendix B.1,
`main.tex:202-206`), together with the exact analytical optimum of `qaoa1Formula D` for all
$D \ge 2$, which serves as the baseline for proving QAOA$_2$ strictly outperforms QAOA$_1$.

## Main results

* `Papers.«arxiv-2101.05513».trace_qaoa1_zz`:
  $\mathrm{Tr}[\rho_0 U_1^\dagger \sigma_u^z \sigma_v^z U_1] =
  -2 \cos(2\beta_1)\sin(2\beta_1)\cos^{D-1}(\gamma_1)\sin(\gamma_1)$.
* `Papers.«arxiv-2101.05513».qaoa1_edgeCutProb_eq`, `qaoa1_expectedCutFraction_eq`:
  expected edge cut probability and cut fraction of QAOA$_1$ on triangle-free $D$-regular graphs.
* `Papers.«arxiv-2101.05513».qaoa1Formula_le_opt`, `qaoa1Formula_attains_opt`:
  exact maximum $\frac{1}{2} + \frac{1}{2\sqrt{D}}\left(\frac{D-1}{D}\right)^{(D-1)/2}$
  of QAOA$_1$ for all $D \ge 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section QAOA1Trace

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma commute_zzOpSym2_sigmaY_sigmaZ_of_not_mem {u v : V} {e : Sym2 V} (hu : u ∉ e) :
    Commute (zzOpSym2 e) (sigmaY u * sigmaZ v) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hau : a ≠ u := fun h ↦ hu (by simp [h])
    have hbu : b ≠ u := fun h ↦ hu (by simp [h])
    rw [zzOpSym2_mk]
    change (sigmaZ a * sigmaZ b) * (sigmaY u * sigmaZ v) =
      (sigmaY u * sigmaZ v) * (sigmaZ a * sigmaZ b)
    calc
      sigmaZ a * sigmaZ b * (sigmaY u * sigmaZ v)
          = sigmaZ a * (sigmaZ b * sigmaY u) * sigmaZ v := by simp only [Matrix.mul_assoc]
      _ = sigmaZ a * (sigmaY u * sigmaZ b) * sigmaZ v := by rw [sigmaZ_mul_sigmaY_of_ne hbu]
      _ = (sigmaZ a * sigmaY u) * (sigmaZ b * sigmaZ v) := by simp only [Matrix.mul_assoc]
      _ = (sigmaY u * sigmaZ a) * (sigmaZ v * sigmaZ b) := by
            rw [sigmaZ_mul_sigmaY_of_ne hau, sigmaZ_comm b v]
      _ = sigmaY u * (sigmaZ a * sigmaZ v) * sigmaZ b := by simp only [Matrix.mul_assoc]
      _ = sigmaY u * (sigmaZ v * sigmaZ a) * sigmaZ b := by rw [sigmaZ_comm a v]
      _ = sigmaY u * sigmaZ v * (sigmaZ a * sigmaZ b) := by simp only [Matrix.mul_assoc]

private lemma commute_zzOpSym2_sigmaY_sigmaY_of_not_mem {u v : V} {e : Sym2 V}
    (huv : u ≠ v) (h : (u ∉ e ∧ v ∉ e) ∨ e = s(u, v)) :
    Commute (zzOpSym2 e) (sigmaY u * sigmaY v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases h with ⟨hu, hv⟩ | heq
    · have hau : a ≠ u := fun h' ↦ hu (by simp [h'])
      have hbu : b ≠ u := fun h' ↦ hu (by simp [h'])
      have hav : a ≠ v := fun h' ↦ hv (by simp [h'])
      have hbv : b ≠ v := fun h' ↦ hv (by simp [h'])
      rw [zzOpSym2_mk]
      change (sigmaZ a * sigmaZ b) * (sigmaY u * sigmaY v) =
        (sigmaY u * sigmaY v) * (sigmaZ a * sigmaZ b)
      calc
        sigmaZ a * sigmaZ b * (sigmaY u * sigmaY v)
            = sigmaZ a * (sigmaZ b * sigmaY u) * sigmaY v := by simp only [Matrix.mul_assoc]
        _ = sigmaZ a * (sigmaY u * sigmaZ b) * sigmaY v := by rw [sigmaZ_mul_sigmaY_of_ne hbu]
        _ = (sigmaZ a * sigmaY u) * (sigmaZ b * sigmaY v) := by simp only [Matrix.mul_assoc]
        _ = (sigmaY u * sigmaZ a) * (sigmaY v * sigmaZ b) := by
              rw [sigmaZ_mul_sigmaY_of_ne hau, sigmaZ_mul_sigmaY_of_ne hbv]
        _ = sigmaY u * (sigmaZ a * sigmaY v) * sigmaZ b := by simp only [Matrix.mul_assoc]
        _ = sigmaY u * (sigmaY v * sigmaZ a) * sigmaZ b := by rw [sigmaZ_mul_sigmaY_of_ne hav]
        _ = sigmaY u * sigmaY v * (sigmaZ a * sigmaZ b) := by simp only [Matrix.mul_assoc]
    · rw [heq, zzOpSym2_mk]
      change (sigmaZ u * sigmaZ v) * (sigmaY u * sigmaY v) =
        (sigmaY u * sigmaY v) * (sigmaZ u * sigmaZ v)
      have hantiU : sigmaZ u * sigmaY u = -(sigmaY u * sigmaZ u) := by
        rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
      have hantiV : sigmaZ v * sigmaY v = -(sigmaY v * sigmaZ v) := by
        rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
      calc
        sigmaZ u * sigmaZ v * (sigmaY u * sigmaY v)
            = sigmaZ u * (sigmaZ v * sigmaY u) * sigmaY v := by simp only [Matrix.mul_assoc]
        _ = sigmaZ u * (sigmaY u * sigmaZ v) * sigmaY v := by
              rw [sigmaZ_mul_sigmaY_of_ne huv.symm]
        _ = (sigmaZ u * sigmaY u) * (sigmaZ v * sigmaY v) := by simp only [Matrix.mul_assoc]
        _ = (-(sigmaY u * sigmaZ u)) * (-(sigmaY v * sigmaZ v)) := by rw [hantiU, hantiV]
        _ = (sigmaY u * sigmaZ u) * (sigmaY v * sigmaZ v) := by rw [Matrix.neg_mul, Matrix.mul_neg,
              neg_neg]
        _ = sigmaY u * (sigmaZ u * sigmaY v) * sigmaZ v := by simp only [Matrix.mul_assoc]
        _ = sigmaY u * (sigmaY v * sigmaZ u) * sigmaZ v := by rw [sigmaZ_mul_sigmaY_of_ne huv]
        _ = sigmaY u * sigmaY v * (sigmaZ u * sigmaZ v) := by simp only [Matrix.mul_assoc]

private lemma trace_zzExpProd_sigmaY_sigmaZ {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) {u v : V} (huv : G.Adj u v) (γ : ℝ) :
    (initialState V *
        (zzExpProd G.edgeFinset (γ / 2) * (sigmaY u * sigmaZ v) *
          zzExpProd G.edgeFinset (-(γ / 2)))).trace =
      -((Real.cos γ : ℂ) ^ (D - 1) * (Real.sin γ : ℂ)) := by
  let W : Finset V := otherNeighbors G u v
  let EW : Finset (Sym2 V) := W.image (fun w ↦ s(u, w))
  let E_act : Finset (Sym2 V) := insert s(u, v) EW
  let E_rest : Finset (Sym2 V) := G.edgeFinset \ E_act
  have huv_mem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hEW_sub : EW ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hw).1
  have hE_act_sub : E_act ⊆ G.edgeFinset := Finset.insert_subset huv_mem hEW_sub
  have hE_split : G.edgeFinset = E_act ∪ E_rest :=
    (Finset.union_sdiff_of_subset hE_act_sub).symm
  have hE_disj : Disjoint E_act E_rest := Finset.disjoint_sdiff
  have huv_not_EW : s(u, v) ∉ EW := by
    simp only [EW, Finset.mem_image, not_exists, not_and]
    intro w hw heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hwu⟩ | ⟨huv', _⟩
    · exact (mem_otherNeighbors.mp hw).2 hwu
    · exact huv.ne huv'
  have hrest_comm : ∀ e ∈ E_rest, Commute (zzOpSym2 e) (sigmaY u * sigmaZ v) := by
    intro e he
    have heG : e ∈ G.edgeFinset := (Finset.mem_sdiff.mp he).1
    have heNot : e ∉ E_act := (Finset.mem_sdiff.mp he).2
    refine commute_zzOpSym2_sigmaY_sigmaZ_of_not_mem ?_
    intro hu
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
      simp only [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · by_cases hbv : b = v
        · subst hbv; exact heNot (Finset.mem_insert_self _ _)
        · exact heNot (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj, hbv⟩)))
      · by_cases hav : a = v
        · subst hav
          rw [Sym2.eq_swap] at heNot
          exact heNot (Finset.mem_insert_self _ _)
        · rw [Sym2.eq_swap] at heNot
          exact heNot (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj.symm, hav⟩)))
  -- Cancel E_rest
  have hcancel_rest :
      zzExpProd G.edgeFinset (γ / 2) * (sigmaY u * sigmaZ v) *
          zzExpProd G.edgeFinset (-(γ / 2)) =
        zzExpProd EW (γ / 2) *
          (NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
            (sigmaY u * sigmaZ v) *
            NormedSpace.exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v))) *
          zzExpProd EW (-(γ / 2)) := by
    rw [hE_split, zzExpProd_union hE_disj (γ / 2), zzExpProd_union hE_disj (-(γ / 2))]
    have hstep1 :
        zzExpProd E_act (γ / 2) * zzExpProd E_rest (γ / 2) * (sigmaY u * sigmaZ v) *
          (zzExpProd E_act (-(γ / 2)) * zzExpProd E_rest (-(γ / 2))) =
        zzExpProd E_act (γ / 2) * (sigmaY u * sigmaZ v) * zzExpProd E_act (-(γ / 2)) := by
      have hcommR : Commute (zzExpProd E_act (-(γ / 2))) (zzExpProd E_rest (-(γ / 2))) :=
        zzExpProd_comm _ _ _ _
      calc
        zzExpProd E_act (γ / 2) * zzExpProd E_rest (γ / 2) * (sigmaY u * sigmaZ v) *
            (zzExpProd E_act (-(γ / 2)) * zzExpProd E_rest (-(γ / 2)))
            = zzExpProd E_act (γ / 2) *
                (zzExpProd E_rest (γ / 2) * (sigmaY u * sigmaZ v) *
                  zzExpProd E_rest (-(γ / 2))) *
                zzExpProd E_act (-(γ / 2)) := by
                rw [hcommR.eq]; simp only [Matrix.mul_assoc]
        _ = zzExpProd E_act (γ / 2) * (sigmaY u * sigmaZ v) * zzExpProd E_act (-(γ / 2)) := by
              rw [zzExpProd_conj_of_commute hrest_comm (γ / 2)]
    rw [hstep1]
    simp only [E_act]
    rw [zzExpProd_insert huv_not_EW (γ / 2), zzExpProd_insert huv_not_EW (-(γ / 2)),
      zzOpSym2_mk]
    have hcomm1 : Commute
        (NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)))
        (zzExpProd EW (γ / 2)) := by
      rw [← zzOpSym2_mk, ← zzExpProd_singleton]; exact zzExpProd_comm _ _ _ _
    have hneg_ang : (-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) = Complex.I * ((γ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcomm1.eq, hneg_ang]
    simp only [Matrix.mul_assoc]
  rw [hcancel_rest]
  -- Evaluate the inner edge {u, v} conjugation
  have hanti_uv : (sigmaZ u * sigmaZ v) * (sigmaY u * sigmaZ v) =
      -((sigmaY u * sigmaZ v) * (sigmaZ u * sigmaZ v)) := by
    have hantiU : sigmaZ u * sigmaY u = -(sigmaY u * sigmaZ u) := by
      rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
    calc
      sigmaZ u * sigmaZ v * (sigmaY u * sigmaZ v)
          = sigmaZ u * (sigmaZ v * sigmaY u) * sigmaZ v := by simp only [Matrix.mul_assoc]
      _ = sigmaZ u * (sigmaY u * sigmaZ v) * sigmaZ v := by
            rw [sigmaZ_mul_sigmaY_of_ne huv.ne.symm]
      _ = (sigmaZ u * sigmaY u) * (sigmaZ v * sigmaZ v) := by simp only [Matrix.mul_assoc]
      _ = -(sigmaY u * sigmaZ u) * (sigmaZ v * sigmaZ v) := by rw [hantiU]
      _ = -(sigmaY u * (sigmaZ u * sigmaZ v) * sigmaZ v) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sigmaY u * (sigmaZ v * sigmaZ u) * sigmaZ v) := by rw [sigmaZ_comm u v]
      _ = -((sigmaY u * sigmaZ v) * (sigmaZ u * sigmaZ v)) := by simp only [Matrix.mul_assoc]
  have hinner_uv :
      NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
          (sigmaY u * sigmaZ v) *
          NormedSpace.exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) =
        (Real.cos γ : ℂ) • (sigmaY u * sigmaZ v) - (Real.sin γ : ℂ) • sigmaX u := by
    have hconj := exp_conj_of_anticommute (sigmaZ_mul_sigmaZ_mul_self u v) hanti_uv (-(γ / 2))
    have he1 : Complex.I * ((-(γ / 2) : ℝ) : ℂ) = -Complex.I * ((γ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have he2 : -Complex.I * ((-(γ / 2) : ℝ) : ℂ) = Complex.I * ((γ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have he3 : (2 * -(γ / 2) : ℝ) = -γ := by ring
    rw [he1, he2, he3] at hconj
    rw [hconj, exp_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u v) (-γ),
      Real.cos_neg, Real.sin_neg]
    push_cast
    rw [mul_neg, neg_smul, ← sub_eq_add_neg, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
    have hprod : (sigmaZ u * sigmaZ v) * (sigmaY u * sigmaZ v) = (-Complex.I) • sigmaX u := by
      calc
        sigmaZ u * sigmaZ v * (sigmaY u * sigmaZ v)
            = sigmaZ u * (sigmaZ v * sigmaY u) * sigmaZ v := by simp only [Matrix.mul_assoc]
        _ = sigmaZ u * (sigmaY u * sigmaZ v) * sigmaZ v := by
              rw [sigmaZ_mul_sigmaY_of_ne huv.ne.symm]
        _ = (sigmaZ u * sigmaY u) * (sigmaZ v * sigmaZ v) := by simp only [Matrix.mul_assoc]
        _ = (-Complex.I) • sigmaX u := by rw [sigmaZ_mul_sigmaY_self, sigmaZ_mul_self, mul_one]
    have hcoeff : Complex.I * Complex.sin (γ : ℂ) * -Complex.I = Complex.sin (γ : ℂ) := by
      calc
        Complex.I * Complex.sin (γ : ℂ) * -Complex.I
            = -(Complex.I * Complex.I) * Complex.sin (γ : ℂ) := by ring
        _ = Complex.sin (γ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hprod, smul_smul, hcoeff]
  rw [hinner_uv]
  -- Eliminate EW via iterated crossover dephasing at u
  have hacts_inner : ActsOn ({u, v} : Finset V)
      ((Real.cos γ : ℂ) • (sigmaY u * sigmaZ v) - (Real.sin γ : ℂ) • sigmaX u) := by
    have hu : ({u} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
    have hv : ({v} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
    exact (((actsOn_sigmaY u).mono hu).mul ((actsOn_sigmaZ v).mono hv) |>.smul _).sub
      (((actsOn_sigmaX u).mono hu).smul _)
  have hdisj_W : Disjoint ({u, v} : Finset V) W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_otherNeighbors.mp hxW).1.ne rfl
    · exact (mem_otherNeighbors.mp hxW).2 rfl
  rw [trace_initialState_crossover_finset hacts_inner (by simp) hdisj_W γ,
    card_otherNeighbors hreg huv]
  -- Apply (dephaseOp u γ)^[D - 1]
  have hanti_y : sigmaZ u * (sigmaY u * sigmaZ v) = -((sigmaY u * sigmaZ v) * sigmaZ u) := by
    calc
      sigmaZ u * (sigmaY u * sigmaZ v) = (sigmaZ u * sigmaY u) * sigmaZ v := by
        simp only [Matrix.mul_assoc]
      _ = (-(sigmaY u * sigmaZ u)) * sigmaZ v := by
            rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
      _ = -(sigmaY u * (sigmaZ u * sigmaZ v)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sigmaY u * (sigmaZ v * sigmaZ u)) := by rw [sigmaZ_comm u v]
      _ = -((sigmaY u * sigmaZ v) * sigmaZ u) := by simp only [Matrix.mul_assoc]
  rw [sub_eq_add_neg, dephaseOp_iterate_add, ← neg_smul, dephaseOp_iterate_smul,
    dephaseOp_iterate_smul, dephaseOp_iterate_of_anticommute hanti_y,
    dephaseOp_iterate_of_anticommute (sigmaZ_mul_sigmaX_self u), smul_smul, smul_smul]
  rw [mul_add, trace_add, mul_smul_comm, mul_smul_comm, trace_smul, trace_smul]
  have htr_yz : (initialState V * (sigmaY u * sigmaZ v)).trace = 0 := by
    rw [(actsOn_sigmaY u).trace_initialState_mul_of_disjoint
      (Finset.disjoint_singleton.mpr huv.ne) (actsOn_sigmaZ v),
      trace_initialState_sigmaY, zero_mul]
  rw [htr_yz, trace_initialState_sigmaX]
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
  ring

private lemma trace_zzExpProd_sigmaY_sigmaY {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : (3 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v) (γ : ℝ) :
    (initialState V *
        (zzExpProd G.edgeFinset (γ / 2) * (sigmaY u * sigmaY v) *
          zzExpProd G.edgeFinset (-(γ / 2)))).trace = 0 := by
  let W : Finset V := otherNeighbors G u v
  let X : Finset V := otherNeighbors G v u
  let EW : Finset (Sym2 V) := W.image (fun w ↦ s(u, w))
  let EX : Finset (Sym2 V) := X.image (fun x ↦ s(v, x))
  let E_act : Finset (Sym2 V) := EW ∪ EX
  let E_rest : Finset (Sym2 V) := G.edgeFinset \ E_act
  have hWX : Disjoint W X := disjoint_otherNeighbors hg huv
  have hEW_sub : EW ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hw).1
  have hEX_sub : EX ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hx).1
  have hE_act_sub : E_act ⊆ G.edgeFinset := Finset.union_subset hEW_sub hEX_sub
  have hEW_EX_disj : Disjoint EW EX := by
    rw [Finset.disjoint_left]
    intro e heW heX
    rcases Finset.mem_image.mp heW with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp heX with ⟨x, hx, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvu, _⟩ | ⟨hvw, _⟩
    · exact huv.ne hvu.symm
    · exact (mem_otherNeighbors.mp hw).2 hvw.symm
  have hE_split : G.edgeFinset = E_act ∪ E_rest :=
    (Finset.union_sdiff_of_subset hE_act_sub).symm
  have hE_disj : Disjoint E_act E_rest := Finset.disjoint_sdiff
  have hrest_comm : ∀ e ∈ E_rest, Commute (zzOpSym2 e) (sigmaY u * sigmaY v) := by
    intro e he
    have heG : e ∈ G.edgeFinset := (Finset.mem_sdiff.mp he).1
    have heNot : e ∉ E_act := (Finset.mem_sdiff.mp he).2
    refine commute_zzOpSym2_sigmaY_sigmaY_of_not_mem huv.ne ?_
    by_cases heuv : e = s(u, v)
    · exact Or.inr heuv
    · left
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
        constructor
        · intro hu
          simp only [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · have hbv : b ≠ v := fun h ↦ heuv (by rw [h])
            exact heNot (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj, hbv⟩)))
          · have hav : a ≠ v := fun h ↦ heuv (by rw [h, Sym2.eq_swap])
            rw [Sym2.eq_swap] at heNot
            exact heNot (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj.symm, hav⟩)))
        · intro hv
          simp only [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · have hbu : b ≠ u := fun h ↦ heuv (by rw [h, Sym2.eq_swap])
            exact heNot (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj, hbu⟩)))
          · have hau : a ≠ u := fun h ↦ heuv (by rw [h])
            rw [Sym2.eq_swap] at heNot
            exact heNot (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj.symm, hau⟩)))
  have hcancel :
      zzExpProd G.edgeFinset (γ / 2) * (sigmaY u * sigmaY v) *
          zzExpProd G.edgeFinset (-(γ / 2)) =
        zzExpProd EX (γ / 2) *
          (zzExpProd EW (γ / 2) * (sigmaY u * sigmaY v) * zzExpProd EW (-(γ / 2))) *
          zzExpProd EX (-(γ / 2)) := by
    rw [hE_split, zzExpProd_union hE_disj (γ / 2), zzExpProd_union hE_disj (-(γ / 2))]
    have hcommR : Commute (zzExpProd E_act (-(γ / 2))) (zzExpProd E_rest (-(γ / 2))) :=
      zzExpProd_comm _ _ _ _
    have hstep1 :
        zzExpProd E_act (γ / 2) * zzExpProd E_rest (γ / 2) * (sigmaY u * sigmaY v) *
            (zzExpProd E_act (-(γ / 2)) * zzExpProd E_rest (-(γ / 2))) =
          zzExpProd E_act (γ / 2) * (sigmaY u * sigmaY v) * zzExpProd E_act (-(γ / 2)) := by
      calc
        zzExpProd E_act (γ / 2) * zzExpProd E_rest (γ / 2) * (sigmaY u * sigmaY v) *
            (zzExpProd E_act (-(γ / 2)) * zzExpProd E_rest (-(γ / 2)))
            = zzExpProd E_act (γ / 2) *
                (zzExpProd E_rest (γ / 2) * (sigmaY u * sigmaY v) *
                  zzExpProd E_rest (-(γ / 2))) *
                zzExpProd E_act (-(γ / 2)) := by
                rw [hcommR.eq]; simp only [Matrix.mul_assoc]
        _ = zzExpProd E_act (γ / 2) * (sigmaY u * sigmaY v) * zzExpProd E_act (-(γ / 2)) := by
              rw [zzExpProd_conj_of_commute hrest_comm (γ / 2)]
    rw [hstep1]
    simp only [E_act]
    rw [zzExpProd_union hEW_EX_disj (γ / 2), zzExpProd_union hEW_EX_disj (-(γ / 2))]
    rw [(zzExpProd_comm EW EX (γ / 2) (γ / 2)).eq]
    simp only [Matrix.mul_assoc]
  rw [hcancel]
  -- Eliminate EX via dephasing at v
  have hdisj_W : Disjoint ({u, v} : Finset V) W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_otherNeighbors.mp hxW).1.ne rfl
    · exact (mem_otherNeighbors.mp hxW).2 rfl
  have hdisj_X : Disjoint ({u, v} ∪ W) X := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, hWX⟩
    rw [Finset.disjoint_left]
    intro x hx hxX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_otherNeighbors.mp hxX).2 rfl
    · exact (mem_otherNeighbors.mp hxX).1.ne rfl
  have hacts_yy : ActsOn ({u, v} : Finset V) (sigmaY u * sigmaY v) := by
    have hu : ({u} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
    have hv : ({v} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
    exact ((actsOn_sigmaY u).mono hu).mul ((actsOn_sigmaY v).mono hv)
  have hacts_inner : ActsOn ({u, v} ∪ W)
      (zzExpProd EW (γ / 2) * (sigmaY u * sigmaY v) * zzExpProd EW (-(γ / 2))) :=
    (((actsOn_zzExpProd_star (by simp) hdisj_W (γ / 2)).mul
      (hacts_yy.mono Finset.subset_union_left)).mul
      (actsOn_zzExpProd_star (by simp) hdisj_W (-(γ / 2))))
  rw [trace_initialState_crossover_finset hacts_inner (Finset.mem_union_left W (by simp))
    hdisj_X γ]
  rw [dephaseOp_iterate_mul_of_commute_right (commute_sigmaZ_zzExpProd v EW (-(γ / 2))),
    dephaseOp_iterate_mul_of_commute_left (commute_sigmaZ_zzExpProd v EW (γ / 2))]
  have hanti_v : sigmaZ v * (sigmaY u * sigmaY v) = -((sigmaY u * sigmaY v) * sigmaZ v) := by
    calc
      sigmaZ v * (sigmaY u * sigmaY v) = (sigmaZ v * sigmaY u) * sigmaY v := by
        simp only [Matrix.mul_assoc]
      _ = (sigmaY u * sigmaZ v) * sigmaY v := by rw [sigmaZ_mul_sigmaY_of_ne huv.ne.symm]
      _ = sigmaY u * (sigmaZ v * sigmaY v) := by simp only [Matrix.mul_assoc]
      _ = sigmaY u * (-(sigmaY v * sigmaZ v)) := by
            rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
      _ = -((sigmaY u * sigmaY v) * sigmaZ v) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  rw [dephaseOp_iterate_of_anticommute hanti_v, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, trace_smul]
  rw [trace_initialState_crossover_finset hacts_yy (by simp) hdisj_W γ]
  have hanti_u : sigmaZ u * (sigmaY u * sigmaY v) = -((sigmaY u * sigmaY v) * sigmaZ u) := by
    calc
      sigmaZ u * (sigmaY u * sigmaY v) = (sigmaZ u * sigmaY u) * sigmaY v := by
        simp only [Matrix.mul_assoc]
      _ = (-(sigmaY u * sigmaZ u)) * sigmaY v := by
            rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
      _ = -(sigmaY u * (sigmaZ u * sigmaY v)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sigmaY u * (sigmaY v * sigmaZ u)) := by rw [sigmaZ_mul_sigmaY_of_ne huv.ne]
      _ = -((sigmaY u * sigmaY v) * sigmaZ u) := by simp only [Matrix.mul_assoc]
  rw [dephaseOp_iterate_of_anticommute hanti_u, mul_smul_comm, trace_smul]
  rw [(actsOn_sigmaY u).trace_initialState_mul_of_disjoint
    (Finset.disjoint_singleton.mpr huv.ne) (actsOn_sigmaY v),
    trace_initialState_sigmaY, zero_mul, smul_zero, smul_zero]

/-- Exact depth-$1$ QAOA expectation of $\sigma_u^z \sigma_v^z$ on any triangle-free
$D$-regular graph (`3 < G.egirth`, Appendix B.1, `main.tex:202-206`):
$\mathrm{Tr}[\rho_0 U_1^\dagger \sigma_u^z \sigma_v^z U_1] =
-2 \cos(2\beta_1)\sin(2\beta_1)\cos^{D-1}(\gamma_1)\sin(\gamma_1)$. -/
theorem trace_qaoa1_zz {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (3 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v)
    (γ₁ β₁ : ℝ) :
    (initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ * (sigmaZ u * sigmaZ v) *
        qaoa1Unitary G γ₁ β₁).trace =
      -2 * (Real.cos (2 * β₁) : ℂ) * (Real.sin (2 * β₁) : ℂ) *
        (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) := by
  rw [qaoa1Unitary_eq, conjTranspose_qaoaStage, qaoaStage_eq]
  have hrearr :
      initialState V *
          (NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
            NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V)) *
          (sigmaZ u * sigmaZ v) *
          (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G)) =
        initialState V *
          (NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
            (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
              (sigmaZ u * sigmaZ v) *
              NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V)) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G)) := by
    simp only [Matrix.mul_assoc]
  rw [hrearr, exp_mixing_conj_zzOp, exp_problem_conj_eq_zzExpProd]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul]
  -- Term 1: sigmaZ u * sigmaZ v commutes with zzExpProd
  have h1 : (initialState V *
      (zzExpProd G.edgeFinset (γ₁ / 2) * (sigmaZ u * sigmaZ v) *
        zzExpProd G.edgeFinset (-(γ₁ / 2)))).trace = 0 := by
    rw [zzExpProd_conj_of_commute (fun e _ ↦ by
      rw [← zzOpSym2_mk u v]; exact zzOpSym2_comm e s(u, v))]
    rw [(actsOn_sigmaZ u).trace_initialState_mul_of_disjoint
      (Finset.disjoint_singleton.mpr huv.ne) (actsOn_sigmaZ v),
      trace_initialState_sigmaZ, zero_mul]
  -- Term 2: sigmaY u * sigmaZ v
  have h2 := trace_zzExpProd_sigmaY_sigmaZ hreg huv γ₁
  -- Term 3: sigmaZ u * sigmaY v = sigmaY v * sigmaZ u
  have h3 : (initialState V *
      (zzExpProd G.edgeFinset (γ₁ / 2) * (sigmaZ u * sigmaY v) *
        zzExpProd G.edgeFinset (-(γ₁ / 2)))).trace =
      -((Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) := by
    rw [sigmaZ_mul_sigmaY_of_ne huv.ne]
    exact trace_zzExpProd_sigmaY_sigmaZ hreg huv.symm γ₁
  -- Term 4: sigmaY u * sigmaY v
  have h4 := trace_zzExpProd_sigmaY_sigmaY hg huv γ₁
  rw [h1, h2, h3, h4]
  ring

/-- Depth-$1$ QAOA edge cut probability on any triangle-free $D$-regular graph
(`3 < G.egirth`, Corollary 1 of Wang et al. 2018; `main.tex:202-206, 594`). -/
theorem qaoa1_edgeCutProb_eq {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (3 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v)
    (γ₁ β₁ : ℝ) :
    qaoaEdgeCutProb (qaoa1Unitary G γ₁ β₁) u v = (qaoa1Formula D γ₁ β₁ : ℂ) := by
  rw [qaoaEdgeCutProb_eq, edgeCutOp_eq]
  have hU_unitary : (qaoa1Unitary G γ₁ β₁)ᴴ * qaoa1Unitary G γ₁ β₁ = 1 := by
    rw [qaoa1Unitary_eq, conjTranspose_qaoaStage, qaoaStage_eq]
    have hnegJ : (-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V =
        -((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) := by rw [← neg_smul]; congr 1; ring
    have hnegC : (-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G =
        -((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) := by rw [← neg_smul]; congr 1; ring
    calc
      NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
          NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
          (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G))
          = NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
              (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
                NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V)) *
              NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) := by
              simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) := by
            rw [hnegJ, exp_mul_exp_neg, mul_one]
      _ = 1 := by rw [hnegC, exp_mul_exp_neg]
  have hdecomp :
      initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ *
          ((1 / 2 : ℂ) • ((1 : Matrix (V → Bool) (V → Bool) ℂ) - sigmaZ u * sigmaZ v)) *
          qaoa1Unitary G γ₁ β₁ =
        (1 / 2 : ℂ) • (initialState V * 1) -
          (1 / 2 : ℂ) • (initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ *
            (sigmaZ u * sigmaZ v) * qaoa1Unitary G γ₁ β₁) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ← smul_sub]
    congr 1
    rw [Matrix.mul_assoc (initialState V), hU_unitary, mul_one]
  rw [hdecomp, trace_sub, trace_smul, trace_smul, trace_initialState_one,
    trace_qaoa1_zz hreg hg huv γ₁ β₁, qaoa1Formula_eq]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- Depth-$1$ QAOA expected cut fraction on any nonempty-edge triangle-free $D$-regular graph. -/
theorem qaoa1_expectedCutFraction_eq {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (3 : ℕ∞) < G.egirth) (hE : G.edgeFinset.Nonempty)
    (γ₁ β₁ : ℝ) :
    qaoaExpectedCutFraction G (qaoa1Unitary G γ₁ β₁) = (qaoa1Formula D γ₁ β₁ : ℂ) :=
  qaoaExpectedCutFraction_eq_of_const G _ _ hE fun _ _ huv ↦
    qaoa1_edgeCutProb_eq hreg hg huv γ₁ β₁

end QAOA1Trace

section QAOA1Optimality

/-- Exact maximum expected cut fraction of QAOA$_1$ on triangle-free $D$-regular graphs
($D \ge 2$):
$\frac{1}{2} + \frac{1}{2\sqrt{D}}\left(\frac{D - 1}{D}\right)^{(D - 1)/2}$. -/
def qaoa1OptValue (D : ℕ) : ℝ :=
  1 / 2 + (1 / (2 * Real.sqrt D)) * Real.sqrt (((D - 1 : ℝ) / D) ^ (D - 1))

/-- Upper bound: for all $D \ge 2$ and all $(\gamma, \beta) \in \mathbb{R}^2$,
$f_1(D, \gamma, \beta) \le \mathrm{qaoa1OptValue}(D)$. -/
theorem qaoa1Formula_le_opt {D : ℕ} (hD : 2 ≤ D) (γ β : ℝ) :
    qaoa1Formula D γ β ≤ qaoa1OptValue D := by
  rw [qaoa1Formula_eq]
  unfold qaoa1OptValue
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  -- Step 1: |sin(2β) cos(2β)| ≤ 1/2
  have hbeta : |Real.sin (2 * β) * Real.cos (2 * β)| ≤ 1 / 2 := by
    have h2 : Real.sin (2 * β) * Real.cos (2 * β) = Real.sin (4 * β) / 2 := by
      have hs := Real.sin_two_mul (2 * β)
      rw [show 2 * (2 * β) = 4 * β by ring] at hs
      linarith
    rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_sin_le_one (4 * β)]
  -- Step 2: sin²γ * (cos²γ)^(D-1) ≤ (1/D) * ((D-1)/D)^(D-1) via weighted AM-GM
  have hgamma_sq : Real.sin γ ^ 2 * (Real.cos γ ^ 2) ^ (D - 1) ≤
      (1 / (D : ℝ)) * (((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1) := by
    have hw1 : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
    have hw2 : (0 : ℝ) ≤ ((D : ℝ) - 1) / (D : ℝ) := by positivity
    have hw_sum : 1 / (D : ℝ) + ((D : ℝ) - 1) / (D : ℝ) = 1 := by field_simp; ring
    have hp1 : (0 : ℝ) ≤ ((D : ℝ) - 1) * Real.sin γ ^ 2 := by positivity
    have hp2 : (0 : ℝ) ≤ Real.cos γ ^ 2 := by positivity
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 hp2 hw_sum
    have hrhs : (1 / (D : ℝ)) * (((D : ℝ) - 1) * Real.sin γ ^ 2) +
        (((D : ℝ) - 1) / (D : ℝ)) * Real.cos γ ^ 2 = ((D : ℝ) - 1) / (D : ℝ) := by
      have hsc := Real.sin_sq_add_cos_sq γ
      field_simp
      nlinarith
    rw [hrhs] at hamgm
    have hpow1 : ((((D : ℝ) - 1) * Real.sin γ ^ 2) ^ ((1 : ℝ) / (D : ℝ))) ^ D =
        ((D : ℝ) - 1) * Real.sin γ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp1]
      have h1 : (1 / (D : ℝ)) * (D : ℝ) = 1 := one_div_mul_cancel hDpos.ne'
      rw [h1, Real.rpow_one]
    have hpow2 : ((Real.cos γ ^ 2) ^ (((D : ℝ) - 1) / (D : ℝ))) ^ D =
        (Real.cos γ ^ 2) ^ (D - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp2]
      have h1 : (((D : ℝ) - 1) / (D : ℝ)) * (D : ℝ) = ((D - 1 : ℕ) : ℝ) := by
        rw [div_mul_cancel₀ _ hDpos.ne', Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      rw [h1, Real.rpow_natCast]
    have hmul_pow : ((((D : ℝ) - 1) * Real.sin γ ^ 2) ^ ((1 : ℝ) / (D : ℝ))) ^ D *
        ((Real.cos γ ^ 2) ^ (((D : ℝ) - 1) / (D : ℝ))) ^ D ≤
        (((D : ℝ) - 1) / (D : ℝ)) ^ D := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hamgm D
    rw [hpow1, hpow2] at hmul_pow
    have hD_pow : (((D : ℝ) - 1) / (D : ℝ)) ^ D =
        (((D : ℝ) - 1) / (D : ℝ)) * (((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1) := by
      rw [← pow_succ', show D - 1 + 1 = D by omega]
    rw [hD_pow] at hmul_pow
    have hdiv : ((D : ℝ) - 1) * (Real.sin γ ^ 2 * (Real.cos γ ^ 2) ^ (D - 1)) ≤
        ((D : ℝ) - 1) * ((1 / (D : ℝ)) * (((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) := by
      calc
        ((D : ℝ) - 1) * (Real.sin γ ^ 2 * (Real.cos γ ^ 2) ^ (D - 1))
            = ((D : ℝ) - 1) * Real.sin γ ^ 2 * (Real.cos γ ^ 2) ^ (D - 1) := by ring
        _ ≤ (((D : ℝ) - 1) / (D : ℝ)) * (((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1) := hmul_pow
        _ = ((D : ℝ) - 1) * ((1 / (D : ℝ)) * (((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) := by ring
    exact le_of_mul_le_mul_left hdiv hDm1_pos
  -- Step 3: Take square roots and combine
  have hgamma : |Real.sin γ * Real.cos γ ^ (D - 1)| ≤
      (1 / Real.sqrt D) * Real.sqrt ((((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) := by
    have hsq_eq : (Real.sin γ * Real.cos γ ^ (D - 1)) ^ 2 =
        Real.sin γ ^ 2 * (Real.cos γ ^ 2) ^ (D - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (D - 1) 2, pow_mul]
    rw [← Real.sqrt_sq_eq_abs, hsq_eq]
    calc
      Real.sqrt (Real.sin γ ^ 2 * (Real.cos γ ^ 2) ^ (D - 1))
          ≤ Real.sqrt ((1 / (D : ℝ)) * (((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) :=
            Real.sqrt_le_sqrt hgamma_sq
      _ = Real.sqrt (1 / (D : ℝ)) * Real.sqrt ((((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) :=
            Real.sqrt_mul (by positivity) _
      _ = (1 / Real.sqrt D) * Real.sqrt ((((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hprod : Real.sin (2 * β) * Real.cos (2 * β) * Real.sin γ * Real.cos γ ^ (D - 1) ≤
      (1 / (2 * Real.sqrt D)) * Real.sqrt ((((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) := by
    calc
      Real.sin (2 * β) * Real.cos (2 * β) * Real.sin γ * Real.cos γ ^ (D - 1)
          = (Real.sin (2 * β) * Real.cos (2 * β)) * (Real.sin γ * Real.cos γ ^ (D - 1)) := by ring
      _ ≤ |(Real.sin (2 * β) * Real.cos (2 * β)) * (Real.sin γ * Real.cos γ ^ (D - 1))| :=
            le_abs_self _
      _ = |Real.sin (2 * β) * Real.cos (2 * β)| * |Real.sin γ * Real.cos γ ^ (D - 1)| :=
            abs_mul _ _
      _ ≤ (1 / 2) * ((1 / Real.sqrt D) * Real.sqrt ((((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1))) :=
            mul_le_mul hbeta hgamma (abs_nonneg _) (by norm_num)
      _ = (1 / (2 * Real.sqrt D)) * Real.sqrt ((((D : ℝ) - 1) / (D : ℝ)) ^ (D - 1)) := by ring
  linarith

/-- Attainment: for all $D \ge 2$, QAOA$_1$ attains `qaoa1OptValue D` at
$\gamma = \arcsin(1/\sqrt{D})$ and $\beta = \pi/8$. -/
theorem qaoa1Formula_attains_opt {D : ℕ} (hD : 2 ≤ D) :
    qaoa1Formula D (Real.arcsin (1 / Real.sqrt D)) (Real.pi / 8) = qaoa1OptValue D := by
  rw [qaoa1Formula_eq]
  unfold qaoa1OptValue
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDge1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt D := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDge1
  have hinv_le1 : 1 / Real.sqrt D ≤ 1 := div_le_one_of_le₀ hsqrt_ge1 (by positivity)
  have hinv_ge : -1 ≤ 1 / Real.sqrt D := by
    have h0 : (0 : ℝ) ≤ 1 / Real.sqrt D := by positivity
    linarith
  have hsin_g : Real.sin (Real.arcsin (1 / Real.sqrt D)) = 1 / Real.sqrt D :=
    Real.sin_arcsin hinv_ge hinv_le1
  have hcos_g : Real.cos (Real.arcsin (1 / Real.sqrt D)) = Real.sqrt (((D : ℝ) - 1) / D) := by
    rw [Real.cos_arcsin, one_div, inv_pow, Real.sq_sqrt hDpos.le]
    congr 1; field_simp
  have h2b : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2b, Real.sin_pi_div_four, Real.cos_pi_div_four, hsin_g, hcos_g]
  have hpow_sqrt : Real.sqrt (((D : ℝ) - 1) / D) ^ (D - 1) =
      Real.sqrt ((((D : ℝ) - 1) / D) ^ (D - 1)) := by
    have hnonneg : (0 : ℝ) ≤ ((D : ℝ) - 1) / D := by
      have hDm1 : (0 : ℝ) ≤ (D : ℝ) - 1 := by linarith
      exact div_nonneg hDm1 hDpos.le
    induction (D - 1) with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg hnonneg k)]
  rw [hpow_sqrt]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhalf : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    calc
      Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
      _ = 2 / 4 := by rw [hsq2]
      _ = 1 / 2 := by norm_num
  have hmul : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) * (1 / Real.sqrt D) *
      Real.sqrt ((((D : ℝ) - 1) / D) ^ (D - 1)) =
      1 / (2 * Real.sqrt D) * Real.sqrt ((((D : ℝ) - 1) / D) ^ (D - 1)) := by
    rw [hhalf]; ring
  rw [hmul]

end QAOA1Optimality

end Papers.arxiv_2101_05513
