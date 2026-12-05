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

public import Papers.arxiv_2101_05513.QAOA2TermB

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-!
# Depth-$2$ QAOA Exact Formula on High-Girth Regular Graphs (`arXiv:2101.05513`)

This module proves Term $E$ (Appendix B.3, `main.tex:411-564`) and the Main Theorem (Section 2,
`main.tex:67-89`) of Kunal Marwaha, *"Local classical MAX-CUT algorithm outperforms $p=2$ QAOA
on high-girth regular graphs"* (`arXiv:2101.05513`): on every finite $D$-regular simple graph $G$
of girth $> 5$ (`(5 : ℕ∞) < G.egirth`), every edge $(u, v)$ has depth-$2$ QAOA cut probability
equal to `qaoa2Formula D γ₁ β₁ γ₂ β₂`.

## Main results

* `Papers.«arxiv-2101.05513».qaoa2_termE_eq`: exact evaluation of Term $E$ of Appendix B.3
  (`main.tex:411-564`) as $\frac{1}{2}\sin(2\beta_1)\sin(\gamma_1)\kappa_D$.
* `Papers.«arxiv-2101.05513».qaoa2_edgeCutProb_eq`: Main Theorem (`main.tex:67-89`) for the
  edge cut probability of QAOA$_2$ on $D$-regular graphs of girth $> 5$.
* `Papers.«arxiv-2101.05513».qaoa2_expectedCutFraction_eq`: Main Theorem for the expected cut
  fraction on nonempty-edge $D$-regular graphs of girth $> 5$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section QAOA2TermEAndMain

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma commute_zz_sigmaY_sigmaY_same {u v : V} (huv : u ≠ v) :
    Commute (sigmaZ u * sigmaZ v) (sigmaY u * sigmaY v) := by
  have hantiU : sigmaZ u * sigmaY u = -(sigmaY u * sigmaZ u) := by
    rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
  have hantiV : sigmaZ v * sigmaY v = -(sigmaY v * sigmaZ v) := by
    rw [sigmaZ_mul_sigmaY_self, sigmaY_mul_sigmaZ_self, neg_smul]
  change (sigmaZ u * sigmaZ v) * (sigmaY u * sigmaY v) =
    (sigmaY u * sigmaY v) * (sigmaZ u * sigmaZ v)
  calc
    sigmaZ u * sigmaZ v * (sigmaY u * sigmaY v)
        = sigmaZ u * (sigmaZ v * sigmaY u) * sigmaY v := by simp only [Matrix.mul_assoc]
    _ = (sigmaZ u * sigmaY u) * (sigmaZ v * sigmaY v) := by
          rw [sigmaZ_mul_sigmaY_of_ne huv.symm]; simp only [Matrix.mul_assoc]
    _ = (-(sigmaY u * sigmaZ u)) * (-(sigmaY v * sigmaZ v)) := by rw [hantiU, hantiV]
    _ = sigmaY u * (sigmaZ u * sigmaY v) * sigmaZ v := by
          rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; simp only [Matrix.mul_assoc]
    _ = sigmaY u * sigmaY v * (sigmaZ u * sigmaZ v) := by
          rw [sigmaZ_mul_sigmaY_of_ne huv]; simp only [Matrix.mul_assoc]

private lemma zzOpSym2_anticommute_sigmaY_sigmaY_left {u v w : V} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) :
    zzOpSym2 s(u, w) * (sigmaY u * sigmaY v) = -((sigmaY u * sigmaY v) * zzOpSym2 s(u, w)) := by
  have hY := zzOpSym2_anticommute_sigmaY (u := u) (e := s(u, w)) (by simp)
    (by simpa [Sym2.mk_isDiag_iff] using huw)
  have hYv : Commute (zzOpSym2 s(u, w)) (sigmaY v) := by
    rw [zzOpSym2_mk]
    exact (show Commute (sigmaZ u) (sigmaY v) from sigmaZ_mul_sigmaY_of_ne huv).mul_left
      (sigmaZ_mul_sigmaY_of_ne hvw.symm)
  calc
    zzOpSym2 s(u, w) * (sigmaY u * sigmaY v) = (zzOpSym2 s(u, w) * sigmaY u) * sigmaY v := by
      simp only [Matrix.mul_assoc]
    _ = -(sigmaY u * (zzOpSym2 s(u, w) * sigmaY v)) := by
          rw [hY]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -((sigmaY u * sigmaY v) * zzOpSym2 s(u, w)) := by
          rw [hYv.eq]; simp only [Matrix.mul_assoc]

private lemma zzOpSym2_anticommute_sigmaY_sigmaY_right {u v x : V} (huv : u ≠ v)
    (hvx : v ≠ x) (hux : u ≠ x) :
    zzOpSym2 s(v, x) * (sigmaY u * sigmaY v) = -((sigmaY u * sigmaY v) * zzOpSym2 s(v, x)) := by
  have hY := zzOpSym2_anticommute_sigmaY (u := v) (e := s(v, x)) (by simp)
    (by simpa [Sym2.mk_isDiag_iff] using hvx)
  have hYu : Commute (zzOpSym2 s(v, x)) (sigmaY u) := by
    rw [zzOpSym2_mk]
    exact (show Commute (sigmaZ v) (sigmaY u) from sigmaZ_mul_sigmaY_of_ne huv.symm).mul_left
      (sigmaZ_mul_sigmaY_of_ne hux.symm)
  calc
    zzOpSym2 s(v, x) * (sigmaY u * sigmaY v) = (zzOpSym2 s(v, x) * sigmaY u) * sigmaY v := by
      simp only [Matrix.mul_assoc]
    _ = sigmaY u * (zzOpSym2 s(v, x) * sigmaY v) := by rw [hYu.eq]; simp only [Matrix.mul_assoc]
    _ = -((sigmaY u * sigmaY v) * zzOpSym2 s(v, x)) := by
          rw [hY]; simp only [Matrix.mul_neg, Matrix.mul_assoc]

/-- Exact evaluation of Term $E$ (Appendix B.3, `main.tex:411-564`) on any $D$-regular graph of
girth $> 5$ (`5 < G.egirth`):
$\mathrm{Tr}[\rho_0 U_1^\dagger e^{i\gamma_2 C} (\sigma_u^y \sigma_v^y) e^{-i\gamma_2 C} U_1]
= \frac{1}{2} \sin(2\beta_1) \sin(\gamma_1) \kappa_D(\gamma_1, \beta_1, \gamma_2)$. -/
theorem qaoa2_termE_eq {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (5 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v)
    (γ₁ β₁ γ₂ : ℝ) :
    (initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ *
        (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
          (sigmaY u * sigmaY v) *
          NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
        qaoa1Unitary G γ₁ β₁).trace =
      ((Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) / 2) * qaoa2Kappa D γ₁ β₁ γ₂ := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 5) hg
  have hg4 : (4 : ℕ∞) < G.egirth := lt_trans (by decide : (4 : ℕ∞) < 5) hg
  let W : Finset V := otherNeighbors G u v
  let X : Finset V := otherNeighbors G v u
  let YW : V → Finset V := fun w ↦ otherNeighbors G w u
  let YX : V → Finset V := fun x ↦ otherNeighbors G x v
  let EW : Finset (Sym2 V) := W.image (fun w ↦ s(u, w))
  let EX : Finset (Sym2 V) := X.image (fun x ↦ s(v, x))
  let E_inner : Finset (Sym2 V) := insert s(u, v) (EW ∪ EX)
  let EY_W : Finset (Sym2 V) := W.biUnion (fun w ↦ (YW w).image (fun y ↦ s(w, y)))
  let EY_X : Finset (Sym2 V) := X.biUnion (fun x ↦ (YX x).image (fun y ↦ s(x, y)))
  let S_E : Finset V := {u, v} ∪ W ∪ X
  have hu_not_W : u ∉ W := fun h ↦ (mem_otherNeighbors.mp h).1.ne rfl
  have hv_not_W : v ∉ W := fun h ↦ (mem_otherNeighbors.mp h).2 rfl
  have hu_not_X : u ∉ X := fun h ↦ (mem_otherNeighbors.mp h).2 rfl
  have hv_not_X : v ∉ X := fun h ↦ (mem_otherNeighbors.mp h).1.ne rfl
  have h_u_ne_W : ∀ w ∈ W, u ≠ w := by rintro w hw rfl; exact hu_not_W hw
  have h_v_ne_W : ∀ w ∈ W, v ≠ w := by rintro w hw rfl; exact hv_not_W hw
  have h_u_ne_X : ∀ x ∈ X, u ≠ x := by rintro x hx rfl; exact hu_not_X hx
  have h_v_ne_X : ∀ x ∈ X, v ≠ x := by rintro x hx rfl; exact hv_not_X hx
  have hWX : Disjoint W X := disjoint_otherNeighbors hg3 huv
  have hEW_sub : EW ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hw).1
  have hEX_sub : EX ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hx).1
  have hEW_EX_disj : Disjoint EW EX := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨x, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvu, _⟩ | ⟨hvw, _⟩
    · exact huv.ne hvu.symm
    · exact h_v_ne_W w hw hvw
  have huv_not_EWEX : s(u, v) ∉ EW ∪ EX := by
    simp only [EW, EX, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun w hw heq ↦ ?_, fun x hx heq ↦ ?_⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hwu⟩ | ⟨huv', _⟩
      · exact h_v_ne_W w hw hwu.symm
      · exact huv.ne huv'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨_, hxu⟩
      · exact huv.ne hvu.symm
      · exact h_u_ne_X x hx hxu.symm
  -- Step 1: Conjugate sigmaY u * sigmaY v by exp(i γ₂ C)
  have hstep1 :
      NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
          (sigmaY u * sigmaY v) *
          NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) =
        zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v) := by
    rw [exp_problem_conj_eq_zzExpProd]
    have hcomm_rest : ∀ e ∈ G.edgeFinset \ (EW ∪ EX),
        Commute (zzOpSym2 e) (sigmaY u * sigmaY v) := by
      intro e he
      have heG := (Finset.mem_sdiff.mp he).1
      have heNot := (Finset.mem_sdiff.mp he).2
      by_cases heuv : e = s(u, v)
      · rw [heuv, zzOpSym2_mk]; exact commute_zz_sigmaY_sigmaY_same huv.ne
      · refine commute_zzOpSym2_of_disjoint (S := ({u, v} : Finset V)) (fun z hz hzuv ↦ ?_)
          (((actsOn_sigmaY u).mono (Finset.singleton_subset_iff.mpr (by simp))).mul
            ((actsOn_sigmaY v).mono (Finset.singleton_subset_iff.mpr (by simp))))
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzuv
          simp only [Sym2.mem_iff] at hz
          rcases hzuv with rfl | rfl
          · rcases hz with rfl | rfl
            · exact heNot (Finset.mem_union_left _ (Finset.mem_image_of_mem _
                (mem_otherNeighbors.mpr ⟨hadj, fun h ↦ heuv (by rw [h])⟩)))
            · rw [Sym2.eq_swap] at heNot
              exact heNot (Finset.mem_union_left _ (Finset.mem_image_of_mem _
                (mem_otherNeighbors.mpr ⟨hadj.symm, fun h ↦ heuv (by rw [h, Sym2.eq_swap])⟩)))
          · rcases hz with rfl | rfl
            · exact heNot (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (mem_otherNeighbors.mpr ⟨hadj, fun h ↦ heuv (by rw [h, Sym2.eq_swap])⟩)))
            · rw [Sym2.eq_swap] at heNot
              exact heNot (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (mem_otherNeighbors.mpr ⟨hadj.symm, fun h ↦ heuv (by rw [h])⟩)))
    rw [zzExpProd_cancel_sdiff (Finset.union_subset hEW_sub hEX_sub) hcomm_rest]
    have hanti : ∀ e ∈ EW ∪ EX, zzOpSym2 e * (sigmaY u * sigmaY v) =
        -((sigmaY u * sigmaY v) * zzOpSym2 e) := by
      intro e he
      rcases Finset.mem_union.mp he with heW | heX
      · rcases Finset.mem_image.mp heW with ⟨w, hw, rfl⟩
        exact zzOpSym2_anticommute_sigmaY_sigmaY_left huv.ne (h_u_ne_W w hw) (h_v_ne_W w hw)
      · rcases Finset.mem_image.mp heX with ⟨x, hx, rfl⟩
        exact zzOpSym2_anticommute_sigmaY_sigmaY_right huv.ne (h_v_ne_X x hx) (h_u_ne_X x hx)
    rw [zzExpProd_conj_of_anticommute hanti γ₂, zzExpProd_union hEW_EX_disj γ₂]
  -- Step 2: Conjugate by exp(i β₁ J)
  have hcommMW : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (mFactor u w₁ β₁ γ₂) (mFactor u w₂ β₁ γ₂)) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ commute_mFactor (h_u_ne_W w₁ hw₁) (h_u_ne_W w₂ hw₂) hne β₁ γ₂
  have hcommMX : (X : Set V).Pairwise (fun x₁ x₂ ↦
      Commute (mFactor v x₁ β₁ γ₂) (mFactor v x₂ β₁ γ₂)) :=
    fun x₁ hx₁ x₂ hx₂ hne ↦ commute_mFactor (h_v_ne_X x₁ hx₁) (h_v_ne_X x₂ hx₂) hne β₁ γ₂
  have hdisj_uv_WX : Disjoint ({u, v} : Finset V) (W ∪ X) := by
    rw [Finset.disjoint_left]; intro z hz hzWX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases Finset.mem_union.mp hzWX with hzW | hzX
    · rcases hz with rfl | rfl
      · exact hu_not_W hzW
      · exact hv_not_W hzW
    · rcases hz with rfl | rfl
      · exact hu_not_X hzX
      · exact hv_not_X hzX
  have hneg_u : (-Complex.I * (β₁ : ℂ)) • sigmaX u = (Complex.I * ((-β₁ : ℝ) : ℂ)) • sigmaX u := by
    congr 1; push_cast; ring
  have hneg_v : (-Complex.I * (β₁ : ℂ)) • sigmaX v = (Complex.I * ((-β₁ : ℝ) : ℂ)) • sigmaX v := by
    congr 1; push_cast; ring
  have hstep2 :
      NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
          (zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v)) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) =
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
            NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
          (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW *
            X.noncommProd (fun x ↦ mFactor v x β₁ γ₂) hcommMX *
            (sigmaY u * sigmaY v)) *
          (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
            NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) := by
    have hact_EW : ActsOn ({u} ∪ W) (zzExpProd EW γ₂) :=
      actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hu_not_W) γ₂
    have hact_EX : ActsOn ({v} ∪ X) (zzExpProd EX γ₂) :=
      actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hv_not_X) γ₂
    have hact_M : ActsOn S_E (zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v)) := by
      have h1 : ({u} ∪ W : Finset V) ⊆ S_E := by
        intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢; tauto
      have h2 : ({v} ∪ X : Finset V) ⊆ S_E := by
        intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢; tauto
      have hu_s : ({u} : Finset V) ⊆ S_E := Finset.singleton_subset_iff.mpr (by simp [S_E])
      have hv_s : ({v} : Finset V) ⊆ S_E := Finset.singleton_subset_iff.mpr (by simp [S_E])
      exact ((hact_EW.mono h1).mul (hact_EX.mono h2)).mul
        (((actsOn_sigmaY u).mono hu_s).mul ((actsOn_sigmaY v).mono hv_s))
    rw [xExpProd_cancel_sdiff hact_M]
    have hSE_eq : S_E = ({u, v} : Finset V) ∪ (W ∪ X) := by
      ext z; simp only [S_E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hSE_eq, xExpProd_union hdisj_uv_WX β₁, xExpProd_union hdisj_uv_WX (-β₁),
      xExpProd_union hWX β₁, xExpProd_union hWX (-β₁)]
    have hpair : ∀ θ : ℝ, xExpProd ({u, v} : Finset V) θ =
        NormedSpace.exp ((Complex.I * (θ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((Complex.I * (θ : ℂ)) • sigmaX v) := fun θ ↦ by
      rw [xExpProd_insert (Finset.notMem_singleton.mpr huv.ne), xExpProd_singleton]
    rw [hpair β₁, hpair (-β₁), ← hneg_u, ← hneg_v]
    have hcomm_XX_EW : Commute (xExpProd X β₁) (zzExpProd EW γ₂) := by
      rw [xExpProd_eq]
      open scoped Matrix.Norms.Operator in
      refine ((Commute.sum_left X _ _ fun x hx ↦ ?_).smul_left _).exp_left
      exact (actsOn_sigmaX x).commute_of_disjoint
        (by rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton]
            exact not_or.mpr ⟨(h_u_ne_X x hx).symm, Finset.disjoint_right.mp hWX hx⟩)
        hact_EW
    have hcomm_XWm_EX : Commute (xExpProd W (-β₁)) (zzExpProd EX γ₂) := by
      rw [xExpProd_eq]
      open scoped Matrix.Norms.Operator in
      refine ((Commute.sum_left W _ _ fun w hw ↦ ?_).smul_left _).exp_left
      exact (actsOn_sigmaX w).commute_of_disjoint
        (by rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton]
            exact not_or.mpr ⟨(h_v_ne_W w hw).symm, Finset.disjoint_left.mp hWX hw⟩)
        hact_EX
    have hcomm_XWm_XX : Commute (xExpProd W (-β₁)) (xExpProd X β₁) := xExpProd_comm _ _ _ _
    have hcomm_XWX_YY : Commute (xExpProd W (-β₁) * xExpProd X (-β₁)) (sigmaY u * sigmaY v) := by
      rw [← xExpProd_union hWX (-β₁), xExpProd_eq]
      open scoped Matrix.Norms.Operator in
      refine ((Commute.sum_left (W ∪ X) _ _ fun z hz ↦ ?_).smul_left _).exp_left
      exact (actsOn_sigmaX z).commute_of_disjoint
        (Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj_uv_WX hz))
        (((actsOn_sigmaY u).mono (Finset.singleton_subset_iff.mpr (by simp))).mul
          ((actsOn_sigmaY v).mono (Finset.singleton_subset_iff.mpr (by simp))))
    have hcomm_Xuv_WX : Commute
        (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v))
        (xExpProd W (-β₁) * xExpProd X (-β₁)) := by
      rw [hneg_u, hneg_v, ← hpair (-β₁), ← xExpProd_union hWX (-β₁)]
      exact xExpProd_comm _ _ _ _
    have hinner :
        (xExpProd W β₁ * xExpProd X β₁) *
            (zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v)) *
            (xExpProd W (-β₁) * xExpProd X (-β₁)) =
          W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW *
            X.noncommProd (fun x ↦ mFactor v x β₁ γ₂) hcommMX *
            (sigmaY u * sigmaY v) := by
      calc
        (xExpProd W β₁ * xExpProd X β₁) *
            (zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v)) *
            (xExpProd W (-β₁) * xExpProd X (-β₁))
            = (xExpProd W β₁ * zzExpProd EW γ₂) * (xExpProd X β₁ * zzExpProd EX γ₂) *
                ((sigmaY u * sigmaY v) * (xExpProd W (-β₁) * xExpProd X (-β₁))) := by
                have hmv : xExpProd X β₁ * (zzExpProd EW γ₂ * zzExpProd EX γ₂) =
                    zzExpProd EW γ₂ * (xExpProd X β₁ * zzExpProd EX γ₂) := by
                  rw [← Matrix.mul_assoc, hcomm_XX_EW.eq, Matrix.mul_assoc]
                calc
                  (xExpProd W β₁ * xExpProd X β₁) *
                      (zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v)) *
                      (xExpProd W (-β₁) * xExpProd X (-β₁))
                      = xExpProd W β₁ * (xExpProd X β₁ * (zzExpProd EW γ₂ * zzExpProd EX γ₂)) *
                          ((sigmaY u * sigmaY v) * (xExpProd W (-β₁) * xExpProd X (-β₁))) := by
                          simp only [Matrix.mul_assoc]
                  _ = _ := by rw [hmv]; simp only [Matrix.mul_assoc]
        _ = (xExpProd W β₁ * zzExpProd EW γ₂) *
              (xExpProd X β₁ * (zzExpProd EX γ₂ * xExpProd W (-β₁))) *
              xExpProd X (-β₁) * (sigmaY u * sigmaY v) := by
              rw [← hcomm_XWX_YY.eq]; simp only [Matrix.mul_assoc]
        _ = (xExpProd W β₁ * zzExpProd EW γ₂) *
              ((xExpProd X β₁ * xExpProd W (-β₁)) * zzExpProd EX γ₂) *
              xExpProd X (-β₁) * (sigmaY u * sigmaY v) := by
              rw [← hcomm_XWm_EX.eq]; simp only [Matrix.mul_assoc]
        _ = (xExpProd W β₁ * zzExpProd EW γ₂ * xExpProd W (-β₁)) *
              (xExpProd X β₁ * zzExpProd EX γ₂ * xExpProd X (-β₁)) *
              (sigmaY u * sigmaY v) := by
              rw [← hcomm_XWm_XX.eq]; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [xExpProd_conj_zzExpProd_star hu_not_W β₁ γ₂ hcommMW,
                xExpProd_conj_zzExpProd_star hv_not_X β₁ γ₂ hcommMX]
    calc
      (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
            NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
          (xExpProd W β₁ * xExpProd X β₁) *
          (zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v)) *
          ((NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
              NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
            (xExpProd W (-β₁) * xExpProd X (-β₁)))
          = (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
                NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
              ((xExpProd W β₁ * xExpProd X β₁) *
                (zzExpProd EW γ₂ * zzExpProd EX γ₂ * (sigmaY u * sigmaY v)) *
                (xExpProd W (-β₁) * xExpProd X (-β₁))) *
              (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
                NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) := by
              rw [hcomm_Xuv_WX.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinner]
  -- Combine Step 1 and Step 2 inside the trace
  rw [qaoa1Unitary_eq, conjTranspose_qaoaStage, qaoaStage_eq]
  have hrearr1 :
      initialState V *
          (NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
            NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V)) *
          (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
            (sigmaY u * sigmaY v) *
            NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
          (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G)) =
        initialState V *
          (NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
            (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
              (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
                (sigmaY u * sigmaY v) *
                NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
              NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V)) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G)) := by
    simp only [Matrix.mul_assoc]
  rw [hrearr1, hstep1, hstep2, exp_problem_conj_eq_zzExpProd]
  -- Step 3: Partition G.edgeFinset into E_inner ∪ EY_W ∪ EY_X ∪ E_rest
  set Q := (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
      NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
    (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW *
      X.noncommProd (fun x ↦ mFactor v x β₁ γ₂) hcommMX *
      (sigmaY u * sigmaY v)) *
    (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
      NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v))
  have hu_SE : ({u} : Finset V) ⊆ S_E := Finset.singleton_subset_iff.mpr (by simp [S_E])
  have hv_SE : ({v} : Finset V) ⊆ S_E := Finset.singleton_subset_iff.mpr (by simp [S_E])
  have hact_prodW : ActsOn S_E (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW) :=
    (actsOn_noncommProd_union (S₀ := ({u} : Finset V)) (W := W)
      (fun w _ ↦ (actsOn_mFactor u w β₁ γ₂).mono (by
        intro z hz; simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢; tauto)) hcommMW).mono
      (by intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢; tauto)
  have hact_prodX : ActsOn S_E (X.noncommProd (fun x ↦ mFactor v x β₁ γ₂) hcommMX) :=
    (actsOn_noncommProd_union (S₀ := ({v} : Finset V)) (W := X)
      (fun x _ ↦ (actsOn_mFactor v x β₁ γ₂).mono (by
        intro z hz; simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢; tauto)) hcommMX).mono
      (by intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢; tauto)
  have hact_XuR : ActsOn S_E (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u)) := by
    rw [hneg_u]; exact (actsOn_exp_I_sigmaX u (-β₁)).mono hu_SE
  have hact_XvR : ActsOn S_E (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) := by
    rw [hneg_v]; exact (actsOn_exp_I_sigmaX v (-β₁)).mono hv_SE
  have hact_Q : ActsOn S_E Q :=
    ((((actsOn_exp_I_sigmaX u β₁).mono hu_SE).mul ((actsOn_exp_I_sigmaX v β₁).mono hv_SE)).mul
      ((hact_prodW.mul hact_prodX).mul
        (((actsOn_sigmaY u).mono hu_SE).mul ((actsOn_sigmaY v).mono hv_SE)))).mul
      (hact_XuR.mul hact_XvR)
  have hE_inner_sub : E_inner ⊆ G.edgeFinset :=
    Finset.insert_subset (G.mem_edgeFinset.mpr huv) (Finset.union_subset hEW_sub hEX_sub)
  have hEYW_sub : EY_W ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨w, _, hew⟩
    rcases Finset.mem_image.mp hew with ⟨y, hy, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hy).1
  have hEYX_sub : EY_X ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨x, _, hex⟩
    rcases Finset.mem_image.mp hex with ⟨y, hy, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hy).1
  let E_act := E_inner ∪ EY_W ∪ EY_X
  have hE_act_sub : E_act ⊆ G.edgeFinset :=
    Finset.union_subset (Finset.union_subset hE_inner_sub hEYW_sub) hEYX_sub
  have hrest_comm : ∀ e ∈ G.edgeFinset \ E_act, Commute (zzOpSym2 e) Q := by
    intro e he
    have heG := (Finset.mem_sdiff.mp he).1
    have heNot := (Finset.mem_sdiff.mp he).2
    refine commute_zzOpSym2_of_disjoint (fun z hz hzS ↦ ?_) hact_Q
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
      have hmem_pair : ∀ p q : V, G.Adj p q → p ∈ S_E → s(p, q) ∈ E_act := by
        intro p q hpq hp
        simp only [S_E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ((rfl | rfl) | hpW) | hpX
        · by_cases hqv : q = v
          · subst hqv; exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hpq, hqv⟩)))))
        · by_cases hqu : q = u
          · subst hqu; rw [Sym2.eq_swap]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hpq, hqu⟩)))))
        · by_cases hqu : q = u
          · subst hqu; rw [Sym2.eq_swap]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpW))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨p, hpW,
                Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hpq, hqu⟩)⟩))
        · by_cases hqv : q = v
          · subst hqv; rw [Sym2.eq_swap]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ hpX))))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpX,
              Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hpq, hqv⟩)⟩)
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact heNot (hmem_pair z b hadj hzS)
      · rw [Sym2.eq_swap] at heNot; exact heNot (hmem_pair z a hadj.symm hzS)
  have hdisj_SE_YW : ∀ w ∈ W, Disjoint S_E (YW w) := by
    intro w hw; rw [Finset.disjoint_left]; intro z hzS hzY
    have hnot := not_mem_radius1_of_mem_outer hg4 huv hw hzY
    simp only [S_E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with ((rfl | rfl) | hzW) | hzX
    · exact hnot.1 rfl
    · exact hnot.2.1 rfl
    · exact hnot.2.2.1 hzW
    · exact hnot.2.2.2 hzX
  have hdisj_SE_YX : ∀ x ∈ X, Disjoint S_E (YX x) := by
    intro x hx; rw [Finset.disjoint_left]; intro z hzS hzY
    have hnot := not_mem_radius1_of_mem_outer hg4 huv.symm hx hzY
    simp only [S_E, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with ((rfl | rfl) | hzW) | hzX
    · exact hnot.2.1 rfl
    · exact hnot.1 rfl
    · exact hnot.2.2.2 hzW
    · exact hnot.2.2.1 hzX
  have hEinner_in_SE : ∀ e ∈ E_inner, ∀ z ∈ e, z ∈ S_E := by
    intro e he z hz
    rcases Finset.mem_insert.mp he with rfl | heu
    · simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [S_E]
    · rcases Finset.mem_union.mp heu with heW' | heX'
      · rcases Finset.mem_image.mp heW' with ⟨w', hw', rfl⟩
        simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [S_E, hw']
      · rcases Finset.mem_image.mp heX' with ⟨x', hx', rfl⟩
        simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [S_E, hx']
  have hdisj_Einner_EYW : Disjoint E_inner EY_W := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_biUnion.mp he2 with ⟨w, hw, hew⟩
    rcases Finset.mem_image.mp hew with ⟨y, hy, rfl⟩
    exact Finset.disjoint_right.mp (hdisj_SE_YW w hw) hy (hEinner_in_SE _ he1 y (by simp))
  have hdisj_EinnerEYW_EYX : Disjoint (E_inner ∪ EY_W) EY_X := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_biUnion.mp he2 with ⟨x, hx, hex⟩
    rcases Finset.mem_image.mp hex with ⟨y, hy, rfl⟩
    have hy_not_SE : y ∉ S_E := Finset.disjoint_right.mp (hdisj_SE_YX x hx) hy
    rcases Finset.mem_union.mp he1 with he_in | he_yw
    · exact hy_not_SE (hEinner_in_SE _ he_in y (by simp))
    · rcases Finset.mem_biUnion.mp he_yw with ⟨w, hw, hew⟩
      rcases Finset.mem_image.mp hew with ⟨y', _, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hwx, _⟩ | ⟨hwy, _⟩
      · exact Finset.disjoint_left.mp hWX hw (hwx ▸ hx)
      · exact hy_not_SE (hwy ▸ (by simp [S_E, hw]))
  rw [zzExpProd_cancel_sdiff hE_act_sub hrest_comm]
  have hsplit_Eact :
      zzExpProd E_act (γ₁ / 2) * Q * zzExpProd E_act (-(γ₁ / 2)) =
        zzExpProd EY_X (γ₁ / 2) *
          ((zzExpProd EY_W (γ₁ / 2) * zzExpProd E_inner (γ₁ / 2) *
              (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
                NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
              W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW) *
            X.noncommProd (fun x ↦ mFactor v x β₁ γ₂) hcommMX *
            ((sigmaY u * sigmaY v) *
              (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
                NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
              zzExpProd E_inner (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2)))) *
          zzExpProd EY_X (-(γ₁ / 2)) := by
    simp only [E_act]
    rw [zzExpProd_union hdisj_EinnerEYW_EYX, zzExpProd_union hdisj_EinnerEYW_EYX,
      zzExpProd_union hdisj_Einner_EYW, zzExpProd_union hdisj_Einner_EYW]
    have hL : zzExpProd E_inner (γ₁ / 2) * zzExpProd EY_W (γ₁ / 2) * zzExpProd EY_X (γ₁ / 2) =
        zzExpProd EY_X (γ₁ / 2) * zzExpProd EY_W (γ₁ / 2) * zzExpProd E_inner (γ₁ / 2) := by
      rw [(zzExpProd_comm E_inner EY_W (γ₁ / 2) (γ₁ / 2)).eq, Matrix.mul_assoc,
        (zzExpProd_comm E_inner EY_X (γ₁ / 2) (γ₁ / 2)).eq, ← Matrix.mul_assoc,
        (zzExpProd_comm EY_W EY_X (γ₁ / 2) (γ₁ / 2)).eq]
    rw [hL]; simp only [Q, Matrix.mul_assoc]
  rw [hsplit_Eact]
  -- Step 4: Eliminate EY_X via trace_initialState_crossover_biUnion on S_base_X
  let S_base_X : Finset V := S_E ∪ W.biUnion YW
  have hW_SE : W ⊆ S_E := fun w hw ↦ by simp [S_E, hw]
  have hX_SE : X ⊆ S_E := fun x hx ↦ by simp [S_E, hx]
  have hact_Einner : ∀ θ : ℝ, ActsOn S_E (zzExpProd E_inner θ) := fun θ ↦ by
    rw [show E_inner = insert s(u, v) (EW ∪ EX) from rfl, zzExpProd_insert huv_not_EWEX,
      zzOpSym2_mk, zzExpProd_union hEW_EX_disj]
    have huv_sub : ({u, v} : Finset V) ⊆ S_E := by
      intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢; tauto
    have hEW_act : ActsOn S_E (zzExpProd EW θ) :=
      (actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hu_not_W) θ).mono
        (by intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢; tauto)
    have hEX_act : ActsOn S_E (zzExpProd EX θ) :=
      (actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hv_not_X) θ).mono
        (by intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢; tauto)
    exact ((actsOn_exp_neg_I_zzOp u v θ).mono huv_sub).mul (hEW_act.mul hEX_act)
  have hcommMXT : (X : Set V).Pairwise (fun x₁ x₂ ↦
      Commute (mTildeFactor v x₁ β₁ γ₁ γ₂ D) (mTildeFactor v x₂ β₁ γ₁ γ₂ D)) :=
    fun x₁ hx₁ x₂ hx₂ hne ↦ commute_mTildeFactor (h_v_ne_X x₁ hx₁) (h_v_ne_X x₂ hx₂) hne β₁ γ₁ γ₂ D
  have hcommMX_deph : (X : Set V).Pairwise (fun x₁ x₂ ↦
      Commute ((dephaseOp x₁ γ₁)^[(YX x₁).card] (mFactor v x₁ β₁ γ₂))
        ((dephaseOp x₂ γ₁)^[(YX x₂).card] (mFactor v x₂ β₁ γ₂))) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [card_otherNeighbors hreg (mem_otherNeighbors.mp hx₁).1.symm,
      card_otherNeighbors hreg (mem_otherNeighbors.mp hx₂).1.symm,
      dephaseOp_iterate_mFactor, dephaseOp_iterate_mFactor]
    exact hcommMXT hx₁ hx₂ hne
  have hdisj_SbaseX_YX : ∀ x ∈ X, Disjoint S_base_X (YX x) := by
    intro x hx; rw [Finset.disjoint_union_left]
    refine ⟨hdisj_SE_YX x hx, ?_⟩
    rw [Finset.disjoint_biUnion_left]; intro w hw
    exact disjoint_outer_opposite_side hg huv hw hx
  have hEYW_act : ∀ θ : ℝ, ActsOn S_base_X (zzExpProd EY_W θ) := fun θ ↦
    actsOn_zzExpProd_biUnion hW_SE hdisj_SE_YW θ
  have hLX_act : ActsOn S_base_X
      (zzExpProd EY_W (γ₁ / 2) * zzExpProd E_inner (γ₁ / 2) *
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
        W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW) :=
    (((hEYW_act (γ₁ / 2)).mul ((hact_Einner (γ₁ / 2)).mono Finset.subset_union_left)).mul
      ((((actsOn_exp_I_sigmaX u β₁).mono hu_SE).mul
        ((actsOn_exp_I_sigmaX v β₁).mono hv_SE)).mono Finset.subset_union_left)).mul
      (hact_prodW.mono Finset.subset_union_left)
  have hRX_act : ActsOn S_base_X
      ((sigmaY u * sigmaY v) *
        (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
        zzExpProd E_inner (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2))) :=
    ((((((actsOn_sigmaY u).mono hu_SE).mul ((actsOn_sigmaY v).mono hv_SE)).mul
      (hact_XuR.mul hact_XvR)).mul (hact_Einner (-(γ₁ / 2)))).mono Finset.subset_union_left).mul
      (hEYW_act (-(γ₁ / 2)))
  have hFX_act : ∀ x ∈ X, ActsOn S_base_X (mFactor v x β₁ γ₂) := fun x hx ↦
    (actsOn_mFactor v x β₁ γ₂).mono (by
      intro z hz; simp only [S_base_X, S_E, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · left; left; left; right; rfl
      · left; right; exact hx)
  have hLX_comm : ∀ x ∈ X, Commute (sigmaZ x)
      (zzExpProd EY_W (γ₁ / 2) * zzExpProd E_inner (γ₁ / 2) *
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
        W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW) := by
    intro x hx
    have h3 : Commute (sigmaZ x) (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
        NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) :=
      ((actsOn_sigmaZ x).commute_of_disjoint
        (Finset.disjoint_singleton.mpr (h_u_ne_X x hx).symm) (actsOn_exp_I_sigmaX u β₁)).mul_right
        ((actsOn_sigmaZ x).commute_of_disjoint
          (Finset.disjoint_singleton.mpr (h_v_ne_X x hx).symm) (actsOn_exp_I_sigmaX v β₁))
    have h4 : Commute (sigmaZ x) (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW) := by
      refine Finset.noncommProd_induction (p := fun M ↦ Commute (sigmaZ x) M) _ _ _
        (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _) fun w hw ↦ ?_
      have hxw : x ≠ w := by rintro rfl; exact Finset.disjoint_left.mp hWX hw hx
      exact (actsOn_sigmaZ x).commute_of_disjoint
        (by rw [Finset.disjoint_singleton_left]; simp [(h_u_ne_X x hx).symm, hxw])
        (actsOn_mFactor u w β₁ γ₂)
    exact (((commute_sigmaZ_zzExpProd x EY_W (γ₁ / 2)).mul_right
      (commute_sigmaZ_zzExpProd x E_inner (γ₁ / 2))).mul_right h3).mul_right h4
  have hRX_comm : ∀ x ∈ X, Commute (sigmaZ x)
      ((sigmaY u * sigmaY v) *
        (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
        zzExpProd E_inner (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2))) := by
    intro x hx
    have h1 : Commute (sigmaZ x) (sigmaY u * sigmaY v) :=
      (show Commute (sigmaZ x) (sigmaY u) from
        sigmaZ_mul_sigmaY_of_ne (h_u_ne_X x hx).symm).mul_right
        (sigmaZ_mul_sigmaY_of_ne (h_v_ne_X x hx).symm)
    have h2 : Commute (sigmaZ x) (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
        NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) := by
      rw [hneg_u, hneg_v]
      exact ((actsOn_sigmaZ x).commute_of_disjoint
        (Finset.disjoint_singleton.mpr (h_u_ne_X x hx).symm)
        (actsOn_exp_I_sigmaX u (-β₁))).mul_right
        ((actsOn_sigmaZ x).commute_of_disjoint
          (Finset.disjoint_singleton.mpr (h_v_ne_X x hx).symm) (actsOn_exp_I_sigmaX v (-β₁)))
    exact ((h1.mul_right h2).mul_right (commute_sigmaZ_zzExpProd x E_inner (-(γ₁ / 2)))).mul_right
      (commute_sigmaZ_zzExpProd x EY_W (-(γ₁ / 2)))
  have hFX_commZ : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → Commute (sigmaZ x₁) (mFactor v x₂ β₁ γ₂) := by
    intro x₁ hx₁ x₂ _ hne
    exact (actsOn_sigmaZ x₁).commute_of_disjoint
      (by rw [Finset.disjoint_singleton_left]; simp [(h_v_ne_X x₁ hx₁).symm, hne])
      (actsOn_mFactor v x₂ β₁ γ₂)
  rw [trace_initialState_crossover_biUnion (Finset.Subset.trans hX_SE Finset.subset_union_left)
    hdisj_SbaseX_YX (fun x₁ hx₁ x₂ hx₂ hne ↦ disjoint_outer_same_side hg4 hx₁ hx₂ hne)
    hLX_act hRX_act hFX_act hLX_comm hRX_comm hFX_commZ hcommMX γ₁ hcommMX_deph]
  have hprod_MXT :
      X.noncommProd (fun x ↦ (dephaseOp x γ₁)^[(YX x).card] (mFactor v x β₁ γ₂)) hcommMX_deph =
        X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT :=
    Finset.noncommProd_congr rfl (fun x hx ↦ by
      dsimp only [YX]
      rw [card_otherNeighbors hreg (mem_otherNeighbors.mp hx).1.symm, dephaseOp_iterate_mFactor])
      hcommMX_deph
  rw [hprod_MXT]
  -- Step 5: Eliminate EY_W via trace_initialState_crossover_biUnion on S_E
  have hrearr_W :
      zzExpProd EY_W (γ₁ / 2) * zzExpProd E_inner (γ₁ / 2) *
          (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
            NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v)) *
          W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW *
          X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
          ((sigmaY u * sigmaY v) *
            (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
              NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
            zzExpProd E_inner (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2))) =
        zzExpProd EY_W (γ₁ / 2) *
          ((zzExpProd E_inner (γ₁ / 2) *
              (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
                NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v))) *
            W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommMW *
            (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
              (sigmaY u * sigmaY v) *
              (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
                NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
              zzExpProd E_inner (-(γ₁ / 2)))) *
          zzExpProd EY_W (-(γ₁ / 2)) := by
    simp only [Matrix.mul_assoc]
  rw [hrearr_W]
  have hcommMWT : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (mTildeFactor u w₁ β₁ γ₁ γ₂ D) (mTildeFactor u w₂ β₁ γ₁ γ₂ D)) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ commute_mTildeFactor (h_u_ne_W w₁ hw₁) (h_u_ne_W w₂ hw₂) hne β₁ γ₁ γ₂ D
  have hcommMW_deph : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute ((dephaseOp w₁ γ₁)^[(YW w₁).card] (mFactor u w₁ β₁ γ₂))
        ((dephaseOp w₂ γ₁)^[(YW w₂).card] (mFactor u w₂ β₁ γ₂))) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [card_otherNeighbors hreg (mem_otherNeighbors.mp hw₁).1.symm,
      card_otherNeighbors hreg (mem_otherNeighbors.mp hw₂).1.symm,
      dephaseOp_iterate_mFactor, dephaseOp_iterate_mFactor]
    exact hcommMWT hw₁ hw₂ hne
  have hact_prodXT : ActsOn S_E (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT) :=
    (actsOn_noncommProd_union (S₀ := ({v} : Finset V)) (W := X)
      (fun x _ ↦ (actsOn_mTildeFactor v x β₁ γ₁ γ₂ D).mono (by
        intro z hz; simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢; tauto)) hcommMXT).mono
      (by intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢; tauto)
  have hLW_act : ActsOn S_E
      (zzExpProd E_inner (γ₁ / 2) *
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v))) :=
    (hact_Einner (γ₁ / 2)).mul
      (((actsOn_exp_I_sigmaX u β₁).mono hu_SE).mul ((actsOn_exp_I_sigmaX v β₁).mono hv_SE))
  have hRW_act : ActsOn S_E
      (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
        (sigmaY u * sigmaY v) *
        (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
        zzExpProd E_inner (-(γ₁ / 2))) :=
    ((hact_prodXT.mul (((actsOn_sigmaY u).mono hu_SE).mul ((actsOn_sigmaY v).mono hv_SE))).mul
      (hact_XuR.mul hact_XvR)).mul (hact_Einner (-(γ₁ / 2)))
  have hFW_act : ∀ w ∈ W, ActsOn S_E (mFactor u w β₁ γ₂) := fun w hw ↦
    (actsOn_mFactor u w β₁ γ₂).mono (by
      intro z hz; simp only [S_E, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · left; left; left; rfl
      · left; right; exact hw)
  have hLW_comm : ∀ w ∈ W, Commute (sigmaZ w)
      (zzExpProd E_inner (γ₁ / 2) *
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v))) := fun w hw ↦
    (commute_sigmaZ_zzExpProd w E_inner (γ₁ / 2)).mul_right
      (((actsOn_sigmaZ w).commute_of_disjoint
        (Finset.disjoint_singleton.mpr (h_u_ne_W w hw).symm) (actsOn_exp_I_sigmaX u β₁)).mul_right
        ((actsOn_sigmaZ w).commute_of_disjoint
          (Finset.disjoint_singleton.mpr (h_v_ne_W w hw).symm) (actsOn_exp_I_sigmaX v β₁)))
  have hRW_comm : ∀ w ∈ W, Commute (sigmaZ w)
      (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
        (sigmaY u * sigmaY v) *
        (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
        zzExpProd E_inner (-(γ₁ / 2))) := by
    intro w hw
    have h1 : Commute (sigmaZ w)
        (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT) := by
      refine Finset.noncommProd_induction (p := fun M ↦ Commute (sigmaZ w) M) _ _ _
        (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _) fun x hx ↦ ?_
      have hwx : w ≠ x := by rintro rfl; exact Finset.disjoint_left.mp hWX hw hx
      exact (actsOn_sigmaZ w).commute_of_disjoint
        (by rw [Finset.disjoint_singleton_left]; simp [(h_v_ne_W w hw).symm, hwx])
        (actsOn_mTildeFactor v x β₁ γ₁ γ₂ D)
    have h2 : Commute (sigmaZ w) (sigmaY u * sigmaY v) :=
      (show Commute (sigmaZ w) (sigmaY u) from
        sigmaZ_mul_sigmaY_of_ne (h_u_ne_W w hw).symm).mul_right
        (sigmaZ_mul_sigmaY_of_ne (h_v_ne_W w hw).symm)
    have h3 : Commute (sigmaZ w) (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
        NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) := by
      rw [hneg_u, hneg_v]
      exact ((actsOn_sigmaZ w).commute_of_disjoint
        (Finset.disjoint_singleton.mpr (h_u_ne_W w hw).symm)
        (actsOn_exp_I_sigmaX u (-β₁))).mul_right
        ((actsOn_sigmaZ w).commute_of_disjoint
          (Finset.disjoint_singleton.mpr (h_v_ne_W w hw).symm) (actsOn_exp_I_sigmaX v (-β₁)))
    exact ((h1.mul_right h2).mul_right h3).mul_right
      (commute_sigmaZ_zzExpProd w E_inner (-(γ₁ / 2)))
  have hFW_commZ : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Commute (sigmaZ w₁) (mFactor u w₂ β₁ γ₂) := by
    intro w₁ hw₁ w₂ _ hne
    exact (actsOn_sigmaZ w₁).commute_of_disjoint
      (by rw [Finset.disjoint_singleton_left]; simp [(h_u_ne_W w₁ hw₁).symm, hne])
      (actsOn_mFactor u w₂ β₁ γ₂)
  rw [trace_initialState_crossover_biUnion hW_SE hdisj_SE_YW
    (fun w₁ hw₁ w₂ hw₂ hne ↦ disjoint_outer_same_side hg4 hw₁ hw₂ hne)
    hLW_act hRW_act hFW_act hLW_comm hRW_comm hFW_commZ hcommMW γ₁ hcommMW_deph]
  have hprod_MWT :
      W.noncommProd (fun w ↦ (dephaseOp w γ₁)^[(YW w).card] (mFactor u w β₁ γ₂)) hcommMW_deph =
        W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT :=
    Finset.noncommProd_congr rfl (fun w hw ↦ by
      dsimp only [YW]
      rw [card_otherNeighbors hreg (mem_otherNeighbors.mp hw).1.symm, dephaseOp_iterate_mFactor])
      hcommMW_deph
  rw [hprod_MWT]
  -- Step 6: Expand the 4 mixing exponentials into 16 (bu₁, bu₂, bv₁, bv₂) terms
  rw [exp_I_sigmaX_eq_sum_bool u β₁, exp_I_sigmaX_eq_sum_bool v β₁,
    exp_neg_I_sigmaX_eq_sum_bool u β₁, exp_neg_I_sigmaX_eq_sum_bool v β₁]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul,
    smul_eq_mul]
  conv_lhs =>
    arg 2; ext bu₁
    rw [Finset.sum_comm]
    arg 2; ext bu₂
    rw [Finset.sum_comm]
  have hanti_EW_Xu : ∀ e ∈ EW, zzOpSym2 e * sigmaX u = -(sigmaX u * zzOpSym2 e) := by
    intro e he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact zzOpSym2_anticommute_sigmaX (by simp)
      (by simpa [Sym2.mk_isDiag_iff] using h_u_ne_W w hw)
  have hanti_EX_Xv : ∀ e ∈ EX, zzOpSym2 e * sigmaX v = -(sigmaX v * zzOpSym2 e) := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact zzOpSym2_anticommute_sigmaX (by simp)
      (by simpa [Sym2.mk_isDiag_iff] using h_v_ne_X x hx)
  have hcomm_EW_Xv : ∀ (θ : ℝ) (b : Bool), Commute (zzExpProd EW θ) (xSignOp v b) := fun θ b ↦ by
    cases b
    · rw [xSignOp_false]; exact Commute.one_right _
    · rw [xSignOp_true]
      exact (actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hu_not_W)
        θ).commute_of_disjoint
        (by rw [Finset.disjoint_singleton_right]; simp [huv.ne.symm, hv_not_W])
        (actsOn_sigmaX v)
  have hcomm_EX_Xu : ∀ (θ : ℝ) (b : Bool), Commute (zzExpProd EX θ) (xSignOp u b) := fun θ b ↦ by
    cases b
    · rw [xSignOp_false]; exact Commute.one_right _
    · rw [xSignOp_true]
      exact (actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hv_not_X)
        θ).commute_of_disjoint
        (by rw [Finset.disjoint_singleton_right]; simp [huv.ne, hu_not_X])
        (actsOn_sigmaX u)
  have hu_a : ∀ e ∈ ({s(u, v)} : Finset (Sym2 V)),
      zzOpSym2 e * sigmaX u = -(sigmaX u * zzOpSym2 e) := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]
    exact zzOpSym2_anticommute_sigmaX (by simp) (by simpa [Sym2.mk_isDiag_iff] using huv.ne)
  have hv_a : ∀ e ∈ ({s(u, v)} : Finset (Sym2 V)),
      zzOpSym2 e * sigmaX v = -(sigmaX v * zzOpSym2 e) := fun e he ↦ by
    rw [Finset.mem_singleton.mp he]
    exact zzOpSym2_anticommute_sigmaX (by simp) (by simpa [Sym2.mk_isDiag_iff] using huv.ne)
  have hEuv_mul_X : ∀ (θ : ℝ) (bu bv : Bool),
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ v)) *
          (xSignOp u bu * xSignOp v bv) =
        (xSignOp u bu * xSignOp v bv) *
          NormedSpace.exp ((-Complex.I * ((boolSign bu * boolSign bv * θ : ℝ) : ℂ)) •
            (sigmaZ u * sigmaZ v)) := fun θ bu bv ↦ by
    have h1 := zzExpProd_mul_xSignOp_of_anticommute hu_a θ bu
    have h2 := zzExpProd_mul_xSignOp_of_anticommute hv_a (boolSign bu * θ) bv
    simp only [zzExpProd_singleton, zzOpSym2_mk] at h1 h2
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
    have hs : boolSign bv * (boolSign bu * θ) = boolSign bu * boolSign bv * θ := by ring
    rw [hs]
  have hX_mul_Euv : ∀ (θ : ℝ) (bu bv : Bool),
      (xSignOp u bu * xSignOp v bv) *
          NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ v)) =
        NormedSpace.exp ((-Complex.I * ((boolSign bu * boolSign bv * θ : ℝ) : ℂ)) •
            (sigmaZ u * sigmaZ v)) *
          (xSignOp u bu * xSignOp v bv) := fun θ bu bv ↦ by
    have h1 := xSignOp_mul_zzExpProd_of_anticommute hv_a θ bv
    have h2 := xSignOp_mul_zzExpProd_of_anticommute hu_a (boolSign bv * θ) bu
    simp only [zzExpProd_singleton, zzOpSym2_mk] at h1 h2
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
    have hs : boolSign bu * (boolSign bv * θ) = boolSign bu * boolSign bv * θ := by ring
    rw [hs]
  have hterm16 : ∀ bu₁ bu₂ bv₁ bv₂ : Bool,
      xExpCoeffL β₁ bu₁ * (xExpCoeffR β₁ bu₂ * (xExpCoeffL β₁ bv₁ * (xExpCoeffR β₁ bv₂ *
        (initialState V *
          (zzExpProd E_inner (γ₁ / 2) * (xSignOp u bu₁ * xSignOp v bv₁) *
            W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
            (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
              (sigmaY u * sigmaY v) * (xSignOp u bu₂ * xSignOp v bv₂) *
              zzExpProd E_inner (-(γ₁ / 2))))).trace))) =
        xExpCoeffL β₁ bu₁ * xExpCoeffR β₁ bu₂ * xExpCoeffL β₁ bv₁ * xExpCoeffR β₁ bv₂ *
          (Complex.I * (Real.sin ((boolSign bu₁ * boolSign bv₁ -
              boolSign bu₂ * boolSign bv₂) * (γ₁ / 2)) : ℂ)) *
          gWeight bu₁ bu₂ β₁ γ₁ γ₂ D ^ (D - 1) *
          gWeight bv₁ bv₂ β₁ γ₁ γ₂ D ^ (D - 1) := by
    intro bu₁ bu₂ bv₁ bv₂
    have hEinner_L :
        zzExpProd E_inner (γ₁ / 2) * (xSignOp u bu₁ * xSignOp v bv₁) =
          (xSignOp u bu₁ * xSignOp v bv₁) *
            (zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
              NormedSpace.exp ((-Complex.I * ((boolSign bu₁ * boolSign bv₁ * (γ₁ / 2) : ℝ) : ℂ)) •
                (sigmaZ u * sigmaZ v))) := by
      rw [show E_inner = insert s(u, v) (EW ∪ EX) from rfl, zzExpProd_insert huv_not_EWEX,
        zzOpSym2_mk, zzExpProd_union hEW_EX_disj]
      have hcomm1 : Commute
          (NormedSpace.exp ((-Complex.I * ((γ₁ / 2 : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)))
          (zzExpProd EW (γ₁ / 2) * zzExpProd EX (γ₁ / 2)) := by
        rw [← zzOpSym2_mk, ← zzExpProd_singleton, ← zzExpProd_union hEW_EX_disj]
        exact zzExpProd_comm _ _ _ _
      rw [hcomm1.eq]
      calc
        zzExpProd EW (γ₁ / 2) * zzExpProd EX (γ₁ / 2) *
            NormedSpace.exp ((-Complex.I * ((γ₁ / 2 : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
            (xSignOp u bu₁ * xSignOp v bv₁)
            = zzExpProd EW (γ₁ / 2) * (zzExpProd EX (γ₁ / 2) * xSignOp u bu₁) *
                xSignOp v bv₁ *
                NormedSpace.exp ((-Complex.I *
                  ((boolSign bu₁ * boolSign bv₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) := by
                rw [Matrix.mul_assoc (zzExpProd EW (γ₁ / 2) * zzExpProd EX (γ₁ / 2)),
                  hEuv_mul_X]; simp only [Matrix.mul_assoc]
        _ = (zzExpProd EW (γ₁ / 2) * xSignOp u bu₁) * (zzExpProd EX (γ₁ / 2) * xSignOp v bv₁) *
              NormedSpace.exp ((-Complex.I *
                ((boolSign bu₁ * boolSign bv₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) := by
              rw [(hcomm_EX_Xu (γ₁ / 2) bu₁).eq]; simp only [Matrix.mul_assoc]
        _ = xSignOp u bu₁ * (zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) * xSignOp v bv₁) *
              zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
              NormedSpace.exp ((-Complex.I *
                ((boolSign bu₁ * boolSign bv₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) := by
              rw [zzExpProd_mul_xSignOp_of_anticommute hanti_EW_Xu,
                zzExpProd_mul_xSignOp_of_anticommute hanti_EX_Xv]
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [(hcomm_EW_Xv _ bv₁).eq]; simp only [Matrix.mul_assoc]
    have hEinner_R :
        (xSignOp u bu₂ * xSignOp v bv₂) * zzExpProd E_inner (-(γ₁ / 2)) =
          (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) * zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2))) *
            NormedSpace.exp ((-Complex.I * ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ)) •
              (sigmaZ u * sigmaZ v))) *
          (xSignOp u bu₂ * xSignOp v bv₂) := by
      rw [show E_inner = insert s(u, v) (EW ∪ EX) from rfl, zzExpProd_insert huv_not_EWEX,
        zzOpSym2_mk, zzExpProd_union hEW_EX_disj]
      calc
        (xSignOp u bu₂ * xSignOp v bv₂) *
            (NormedSpace.exp ((-Complex.I * ((-(γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
              (zzExpProd EW (-(γ₁ / 2)) * zzExpProd EX (-(γ₁ / 2))))
            = NormedSpace.exp ((-Complex.I *
                ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
              ((xSignOp u bu₂ * xSignOp v bv₂) *
                (zzExpProd EW (-(γ₁ / 2)) * zzExpProd EX (-(γ₁ / 2)))) := by
                rw [← Matrix.mul_assoc, hX_mul_Euv, mul_neg]; simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp ((-Complex.I *
                ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
              ((xSignOp u bu₂ * zzExpProd EW (-(γ₁ / 2))) *
                (xSignOp v bv₂ * zzExpProd EX (-(γ₁ / 2)))) := by
              rw [← Matrix.mul_assoc (xSignOp u bu₂ * xSignOp v bv₂),
                Matrix.mul_assoc (xSignOp u bu₂), ← (hcomm_EW_Xv (-(γ₁ / 2)) bv₂).eq]
              simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp ((-Complex.I *
                ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
              (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                (xSignOp u bu₂ * zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2)))) *
                xSignOp v bv₂) := by
              rw [xSignOp_mul_zzExpProd_of_anticommute hanti_EW_Xu,
                xSignOp_mul_zzExpProd_of_anticommute hanti_EX_Xv, mul_neg, mul_neg]
              simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp ((-Complex.I *
                ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
              (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2)))) *
              (xSignOp u bu₂ * xSignOp v bv₂) := by
              rw [← (hcomm_EX_Xu _ bu₂).eq]; simp only [Matrix.mul_assoc]
        _ = _ := by
              have hcomm2 : Commute
                  (NormedSpace.exp ((-Complex.I *
                    ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ)) •
                    (sigmaZ u * sigmaZ v)))
                  (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                    zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2)))) := by
                rw [← zzOpSym2_mk, ← zzExpProd_singleton]
                exact (zzExpProd_comm _ _ _ _).mul_right (zzExpProd_comm _ _ _ _)
              rw [hcomm2.eq]
    have htr_16 :
        (initialState V *
          (zzExpProd E_inner (γ₁ / 2) * (xSignOp u bu₁ * xSignOp v bv₁) *
            W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
            (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
              (sigmaY u * sigmaY v) * (xSignOp u bu₂ * xSignOp v bv₂) *
              zzExpProd E_inner (-(γ₁ / 2))))).trace =
          (Complex.I * (Real.sin ((boolSign bu₁ * boolSign bv₁ -
              boolSign bu₂ * boolSign bv₂) * (γ₁ / 2)) : ℂ)) *
          gWeight bu₁ bu₂ β₁ γ₁ γ₂ D ^ (D - 1) *
          gWeight bv₁ bv₂ β₁ γ₁ γ₂ D ^ (D - 1) := by
      have hcommGW : (W : Set V).Pairwise (fun w₁ w₂ ↦
          Commute (gFactor u w₁ bu₁ bu₂ β₁ γ₁ γ₂ D) (gFactor u w₂ bu₁ bu₂ β₁ γ₁ γ₂ D)) :=
        fun w₁ hw₁ w₂ hw₂ hne ↦ commute_gFactor (h_u_ne_W w₁ hw₁) (h_u_ne_W w₂ hw₂) hne
          bu₁ bu₂ β₁ γ₁ γ₂ D
      have hcommGX : (X : Set V).Pairwise (fun x₁ x₂ ↦
          Commute (gFactor v x₁ bv₁ bv₂ β₁ γ₁ γ₂ D) (gFactor v x₂ bv₁ bv₂ β₁ γ₁ γ₂ D)) :=
        fun x₁ hx₁ x₂ hx₂ hne ↦ commute_gFactor (h_v_ne_X x₁ hx₁) (h_v_ne_X x₂ hx₂) hne
          bv₁ bv₂ β₁ γ₁ γ₂ D
      set Euv_L := NormedSpace.exp
        ((-Complex.I * ((boolSign bu₁ * boolSign bv₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v))
      set Euv_R := NormedSpace.exp
        ((-Complex.I * ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ)) •
          (sigmaZ u * sigmaZ v))
      have habs :
          (initialState V *
            (zzExpProd E_inner (γ₁ / 2) * (xSignOp u bu₁ * xSignOp v bv₁) *
              W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
              (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                (sigmaY u * sigmaY v) * (xSignOp u bu₂ * xSignOp v bv₂) *
                zzExpProd E_inner (-(γ₁ / 2))))).trace =
          (initialState V *
            ((zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
                Euv_L) *
              W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
              X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
              ((sigmaY u * sigmaY v) *
                (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                  zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2))) * Euv_R)))).trace := by
        rw [hEinner_L, Matrix.mul_assoc (X.noncommProd _ _ * (sigmaY u * sigmaY v)), hEinner_R]
        calc
          (initialState V *
              ((xSignOp u bu₁ * xSignOp v bv₁) *
                (zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
                  Euv_L) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                  (sigmaY u * sigmaY v) *
                  ((zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                    zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2))) * Euv_R) *
                    (xSignOp u bu₂ * xSignOp v bv₂))))).trace
              = (initialState V * (xSignOp u bu₁ * (xSignOp v bv₁ *
                  (((zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) *
                      zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) * Euv_L) *
                    W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                    X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                    ((sigmaY u * sigmaY v) *
                      (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                        zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2))) * Euv_R))) *
                    xSignOp u bu₂ * xSignOp v bv₂)))).trace := by simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [trace_initialState_mul_xSignOp_left, trace_initialState_mul_xSignOp_left,
                  trace_initialState_mul_xSignOp_right, trace_initialState_mul_xSignOp_right]
      rw [habs]
      have hYY_EW : ∀ e ∈ EW, zzOpSym2 e * (sigmaY u * sigmaY v) =
          -((sigmaY u * sigmaY v) * zzOpSym2 e) := fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
        exact zzOpSym2_anticommute_sigmaY_sigmaY_left huv.ne (h_u_ne_W w hw) (h_v_ne_W w hw)
      have hYY_EX : ∀ e ∈ EX, zzOpSym2 e * (sigmaY u * sigmaY v) =
          -((sigmaY u * sigmaY v) * zzOpSym2 e) := fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
        exact zzOpSym2_anticommute_sigmaY_sigmaY_right huv.ne (h_v_ne_X x hx) (h_u_ne_X x hx)
      have hYY_Euv : Commute Euv_R (sigmaY u * sigmaY v) := by
        open scoped Matrix.Norms.Operator in
        exact ((commute_zz_sigmaY_sigmaY_same huv.ne).smul_left _).exp_left
      have hpass_YY :
          (sigmaY u * sigmaY v) *
              (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2))) * Euv_R) =
            zzExpProd EW (boolSign bu₂ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₂ * (γ₁ / 2)) *
              Euv_R * (sigmaY u * sigmaY v) := by
        calc
          (sigmaY u * sigmaY v) *
              (zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2))) *
                zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2))) * Euv_R)
              = ((sigmaY u * sigmaY v) * zzExpProd EW (-(boolSign bu₂ * (γ₁ / 2)))) *
                  zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2))) * Euv_R := by
                  simp only [Matrix.mul_assoc]
          _ = zzExpProd EW (boolSign bu₂ * (γ₁ / 2)) *
                ((sigmaY u * sigmaY v) * zzExpProd EX (-(boolSign bv₂ * (γ₁ / 2)))) * Euv_R := by
                rw [mul_zzExpProd_of_anticommute hYY_EW, neg_neg]; simp only [Matrix.mul_assoc]
          _ = zzExpProd EW (boolSign bu₂ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₂ * (γ₁ / 2)) *
                ((sigmaY u * sigmaY v) * Euv_R) := by
                rw [mul_zzExpProd_of_anticommute hYY_EX, neg_neg]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hYY_Euv.eq]; simp only [Matrix.mul_assoc]
      rw [hpass_YY]
      have hEuv_comb : Euv_L * Euv_R =
          NormedSpace.exp ((-Complex.I *
            (((boolSign bu₁ * boolSign bv₁ - boolSign bu₂ * boolSign bv₂) * (γ₁ / 2) : ℝ) : ℂ)) •
            (sigmaZ u * sigmaZ v)) := by
        dsimp only [Euv_L, Euv_R]
        rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
          ← add_smul]
        have hs : -Complex.I * ((boolSign bu₁ * boolSign bv₁ * (γ₁ / 2) : ℝ) : ℂ) +
            -Complex.I * ((-(boolSign bu₂ * boolSign bv₂ * (γ₁ / 2)) : ℝ) : ℂ) =
            -Complex.I *
              (((boolSign bu₁ * boolSign bv₁ - boolSign bu₂ * boolSign bv₂) *
                (γ₁ / 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hs]
      have hdisj_uW_vX : Disjoint (({u} ∪ W : Finset V)) ({v} ∪ X) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_union, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | hzW
        · rcases hz2 with h | hzX
          · exact huv.ne h
          · exact hu_not_X hzX
        · rcases hz2 with rfl | hzX
          · exact hv_not_W hzW
          · exact Finset.disjoint_left.mp hWX hzW hzX
      have hact_prodWT_uW : ActsOn ({u} ∪ W)
          (W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT) :=
        actsOn_noncommProd_union (S₀ := {u}) (W := W)
          (fun w _ ↦ (actsOn_mTildeFactor u w β₁ γ₁ γ₂ D).mono (by
            intro z hz; simp only [Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hz ⊢; tauto)) hcommMWT
      have hact_prodXT_vX : ActsOn ({v} ∪ X)
          (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT) :=
        actsOn_noncommProd_union (S₀ := {v}) (W := X)
          (fun x _ ↦ (actsOn_mTildeFactor v x β₁ γ₁ γ₂ D).mono (by
            intro z hz; simp only [Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hz ⊢; tauto)) hcommMXT
      have hcomm_EX1_WT : Commute (zzExpProd EX (boolSign bv₁ * (γ₁ / 2)))
          (W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT) :=
        (actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hv_not_X)
          _).commute_of_disjoint hdisj_uW_vX.symm hact_prodWT_uW
      have hcomm_EW2_XT : Commute (zzExpProd EW (boolSign bu₂ * (γ₁ / 2)))
          (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT) :=
        (actsOn_zzExpProd_star (by simp) (Finset.disjoint_singleton_left.mpr hu_not_W)
          _).commute_of_disjoint hdisj_uW_vX hact_prodXT_vX
      have hcomm_EuvL_WT : Commute Euv_L
          (W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT) := by
        refine Finset.noncommProd_induction (p := fun M ↦ Commute Euv_L M) _ _ _
          (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _) fun w hw ↦ ?_
        exact commute_exp_zz_mTildeFactor huv.ne (h_u_ne_W w hw) (h_v_ne_W w hw) _ β₁ γ₁ γ₂ D
      have hcomm_EuvL_XT : Commute Euv_L
          (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT) := by
        refine Finset.noncommProd_induction (p := fun M ↦ Commute Euv_L M) _ _ _
          (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _) fun x hx ↦ ?_
        have heq : Euv_L = NormedSpace.exp
            ((-Complex.I * ((boolSign bu₁ * boolSign bv₁ * (γ₁ / 2) : ℝ) : ℂ)) •
              (sigmaZ v * sigmaZ u)) := by rw [sigmaZ_comm v u]
        rw [heq]
        exact commute_exp_zz_mTildeFactor huv.ne.symm (h_v_ne_X x hx) (h_u_ne_X x hx) _ β₁ γ₁ γ₂ D
      have hcomm_EuvL_EW2 : Commute Euv_L (zzExpProd EW (boolSign bu₂ * (γ₁ / 2))) := by
        dsimp only [Euv_L]; rw [← zzOpSym2_mk, ← zzExpProd_singleton]
        exact zzExpProd_comm _ _ _ _
      have hcomm_EuvL_EX2 : Commute Euv_L (zzExpProd EX (boolSign bv₂ * (γ₁ / 2))) := by
        dsimp only [Euv_L]; rw [← zzOpSym2_mk, ← zzExpProd_singleton]
        exact zzExpProd_comm _ _ _ _
      have hcomm_EW2_EX1 : Commute (zzExpProd EW (boolSign bu₂ * (γ₁ / 2)))
          (zzExpProd EX (boolSign bv₁ * (γ₁ / 2))) := zzExpProd_comm _ _ _ _
      have hregroup :
          (zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
              Euv_L) *
            W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
            X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
            (zzExpProd EW (boolSign bu₂ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₂ * (γ₁ / 2)) *
              Euv_R * (sigmaY u * sigmaY v)) =
          W.noncommProd (fun w ↦ gFactor u w bu₁ bu₂ β₁ γ₁ γ₂ D) hcommGW *
            (X.noncommProd (fun x ↦ gFactor v x bv₁ bv₂ β₁ γ₁ γ₂ D) hcommGX *
              (NormedSpace.exp ((-Complex.I *
                (((boolSign bu₁ * boolSign bv₁ - boolSign bu₂ * boolSign bv₂) *
                  (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
                (sigmaY u * sigmaY v))) := by
        calc
          (zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
              Euv_L) *
            W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
            X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
            (zzExpProd EW (boolSign bu₂ * (γ₁ / 2)) * zzExpProd EX (boolSign bv₂ * (γ₁ / 2)) *
              Euv_R * (sigmaY u * sigmaY v))
              = zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) *
                  (zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
                    W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT) *
                  (Euv_L * X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT) *
                  zzExpProd EW (boolSign bu₂ * (γ₁ / 2)) *
                  zzExpProd EX (boolSign bv₂ * (γ₁ / 2)) * Euv_R * (sigmaY u * sigmaY v) := by
                  rw [Matrix.mul_assoc (zzExpProd EW _ * zzExpProd EX _), hcomm_EuvL_WT.eq]
                  simp only [Matrix.mul_assoc]
          _ = zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
                X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                (Euv_L * zzExpProd EW (boolSign bu₂ * (γ₁ / 2))) *
                zzExpProd EX (boolSign bv₂ * (γ₁ / 2)) * Euv_R * (sigmaY u * sigmaY v) := by
                rw [hcomm_EX1_WT.eq, hcomm_EuvL_XT.eq]; simp only [Matrix.mul_assoc]
          _ = zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
                (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                  zzExpProd EW (boolSign bu₂ * (γ₁ / 2))) *
                (Euv_L * zzExpProd EX (boolSign bv₂ * (γ₁ / 2))) *
                Euv_R * (sigmaY u * sigmaY v) := by
                rw [hcomm_EuvL_EW2.eq]; simp only [Matrix.mul_assoc]
          _ = zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                (zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
                  zzExpProd EW (boolSign bu₂ * (γ₁ / 2))) *
                X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                zzExpProd EX (boolSign bv₂ * (γ₁ / 2)) *
                (Euv_L * Euv_R) * (sigmaY u * sigmaY v) := by
                rw [← hcomm_EW2_XT.eq, hcomm_EuvL_EX2.eq]; simp only [Matrix.mul_assoc]
          _ = (zzExpProd EW (boolSign bu₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                zzExpProd EW (boolSign bu₂ * (γ₁ / 2))) *
                ((zzExpProd EX (boolSign bv₁ * (γ₁ / 2)) *
                  X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                  zzExpProd EX (boolSign bv₂ * (γ₁ / 2))) *
                  ((Euv_L * Euv_R) * (sigmaY u * sigmaY v))) := by
                rw [← hcomm_EW2_EX1.eq]; simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [zzExpProd_star_sandwich_mTilde hu_not_W bu₁ bu₂ β₁ γ₁ γ₂ D hcommMWT hcommGW,
                  zzExpProd_star_sandwich_mTilde hv_not_X bv₁ bv₂ β₁ γ₁ γ₂ D hcommMXT hcommGX,
                  hEuv_comb]
      rw [hregroup]
      have hact_Quv : ActsOn ({u, v} : Finset V)
          (NormedSpace.exp ((-Complex.I *
            (((boolSign bu₁ * boolSign bv₁ - boolSign bu₂ * boolSign bv₂) *
              (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
            (sigmaY u * sigmaY v)) :=
        (actsOn_exp_neg_I_zzOp u v _).mul
          (((actsOn_sigmaY u).mono (Finset.singleton_subset_iff.mpr (by simp))).mul
            ((actsOn_sigmaY v).mono (Finset.singleton_subset_iff.mpr (by simp))))
      have hact_GX_Quv : ActsOn ({u, v} ∪ X)
          (X.noncommProd (fun x ↦ gFactor v x bv₁ bv₂ β₁ γ₁ γ₂ D) hcommGX *
            (NormedSpace.exp ((-Complex.I *
              (((boolSign bu₁ * boolSign bv₁ - boolSign bu₂ * boolSign bv₂) *
                (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
              (sigmaY u * sigmaY v))) :=
        (actsOn_noncommProd_union (S₀ := {u, v}) (W := X)
          (fun x _ ↦ (actsOn_gFactor v x bv₁ bv₂ β₁ γ₁ γ₂ D).mono (by
            intro z hz; simp only [Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hz ⊢; tauto)) hcommGX).mul
          (hact_Quv.mono Finset.subset_union_left)
      have hdisj_uvX_W : Disjoint ({u, v} ∪ X) W := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, hWX.symm⟩
        rw [Finset.disjoint_left]; intro z hz hzW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu_not_W hzW
        · exact hv_not_W hzW
      have hdisj_uv_X : Disjoint ({u, v} : Finset V) X := by
        rw [Finset.disjoint_left]; intro z hz hzX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu_not_X hzX
        · exact hv_not_X hzX
      rw [trace_noncommProd_gFactor_mul (S₀ := {u, v} ∪ X)
            (Finset.mem_union_left X (by simp)) hdisj_uvX_W hact_GX_Quv
            bu₁ bu₂ β₁ γ₁ γ₂ D hcommGW,
          trace_noncommProd_gFactor_mul (S₀ := {u, v}) (by simp) hdisj_uv_X hact_Quv
            bv₁ bv₂ β₁ γ₁ γ₂ D hcommGX,
          trace_initialState_exp_zz_sigmaY_sigmaY huv.ne,
          card_otherNeighbors hreg huv, card_otherNeighbors hreg huv.symm]
      ring
    rw [htr_16]; ring
  have hsum16 :
      ∑ bu₁ : Bool, ∑ bu₂ : Bool, ∑ bv₁ : Bool, ∑ bv₂ : Bool,
          xExpCoeffL β₁ bu₁ * (xExpCoeffR β₁ bu₂ * (xExpCoeffL β₁ bv₁ * (xExpCoeffR β₁ bv₂ *
            (initialState V *
              (zzExpProd E_inner (γ₁ / 2) * (xSignOp u bu₁ * xSignOp v bv₁) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                  (sigmaY u * sigmaY v) * (xSignOp u bu₂ * xSignOp v bv₂) *
                  zzExpProd E_inner (-(γ₁ / 2))))).trace))) =
        ∑ bu₁ : Bool, ∑ bu₂ : Bool, ∑ bv₁ : Bool, ∑ bv₂ : Bool,
          xExpCoeffL β₁ bu₁ * xExpCoeffR β₁ bu₂ * xExpCoeffL β₁ bv₁ * xExpCoeffR β₁ bv₂ *
            (Complex.I * (Real.sin ((boolSign bu₁ * boolSign bv₁ -
                boolSign bu₂ * boolSign bv₂) * (γ₁ / 2)) : ℂ)) *
            gWeight bu₁ bu₂ β₁ γ₁ γ₂ D ^ (D - 1) *
            gWeight bv₁ bv₂ β₁ γ₁ γ₂ D ^ (D - 1) :=
    Finset.sum_congr rfl fun bu₁ _ ↦ Finset.sum_congr rfl fun bu₂ _ ↦
      Finset.sum_congr rfl fun bv₁ _ ↦ Finset.sum_congr rfl fun bv₂ _ ↦
        hterm16 bu₁ bu₂ bv₁ bv₂
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext bv₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext bu₁; arg 2; ext bv₁; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext bu₁; rw [Finset.sum_comm]
  have hreord :
      (∑ bu₁ : Bool, ∑ bu₂ : Bool, ∑ bv₁ : Bool, ∑ bv₂ : Bool,
          xExpCoeffR β₁ bv₂ * (xExpCoeffR β₁ bu₂ * (xExpCoeffL β₁ bv₁ * (xExpCoeffL β₁ bu₁ *
            (initialState V *
              (zzExpProd E_inner (γ₁ / 2) * (xSignOp u bu₁ * xSignOp v bv₁) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                  (sigmaY u * sigmaY v) * (xSignOp u bu₂ * xSignOp v bv₂) *
                  zzExpProd E_inner (-(γ₁ / 2))))).trace)))) =
      (∑ bu₁ : Bool, ∑ bu₂ : Bool, ∑ bv₁ : Bool, ∑ bv₂ : Bool,
          xExpCoeffL β₁ bu₁ * (xExpCoeffR β₁ bu₂ * (xExpCoeffL β₁ bv₁ * (xExpCoeffR β₁ bv₂ *
            (initialState V *
              (zzExpProd E_inner (γ₁ / 2) * (xSignOp u bu₁ * xSignOp v bv₁) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMWT *
                (X.noncommProd (fun x ↦ mTildeFactor v x β₁ γ₁ γ₂ D) hcommMXT *
                  (sigmaY u * sigmaY v) * (xSignOp u bu₂ * xSignOp v bv₂) *
                  zzExpProd E_inner (-(γ₁ / 2))))).trace)))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hreord, hsum16, sum_bool_e_eq_qaoa2Kappa]

/-- **Main Theorem (`arXiv:2101.05513`, Section 2, `main.tex:67-89`)**:
On any finite $D$-regular simple graph $G$ of girth $> 5$ (`(5 : ℕ∞) < G.egirth`), the depth-$2$
QAOA edge cut probability of every edge $(u, v)$ is independent of the graph size and equals
`qaoa2Formula D γ₁ β₁ γ₂ β₂`. -/
theorem qaoa2_edgeCutProb_eq {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (5 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v)
    (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoaEdgeCutProb (qaoa2Unitary G γ₁ β₁ γ₂ β₂) u v = qaoa2Formula D γ₁ β₁ γ₂ β₂ := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 5) hg
  have hg4 : (4 : ℕ∞) < G.egirth := lt_trans (by decide : (4 : ℕ∞) < 5) hg
  rw [qaoaEdgeCutProb_eq, edgeCutOp_eq]
  have hU2_unitary : (qaoa2Unitary G γ₁ β₁ γ₂ β₂)ᴴ * qaoa2Unitary G γ₁ β₁ γ₂ β₂ = 1 := by
    rw [qaoa2Unitary_eq, conjTranspose_mul]
    calc
      (qaoaStage G γ₁ β₁)ᴴ * (qaoaStage G γ₂ β₂)ᴴ * (qaoaStage G γ₂ β₂ * qaoaStage G γ₁ β₁)
          = (qaoaStage G γ₁ β₁)ᴴ * ((qaoaStage G γ₂ β₂)ᴴ * qaoaStage G γ₂ β₂) *
              qaoaStage G γ₁ β₁ := by simp only [Matrix.mul_assoc]
      _ = (qaoaStage G γ₁ β₁)ᴴ * qaoaStage G γ₁ β₁ := by rw [qaoaStage_unitary, mul_one]
      _ = 1 := qaoaStage_unitary G γ₁ β₁
  have hdecomp :
      initialState V * (qaoa2Unitary G γ₁ β₁ γ₂ β₂)ᴴ *
          ((1 / 2 : ℂ) • ((1 : Matrix (V → Bool) (V → Bool) ℂ) - sigmaZ u * sigmaZ v)) *
          qaoa2Unitary G γ₁ β₁ γ₂ β₂ =
        (1 / 2 : ℂ) • (initialState V * 1) -
          (1 / 2 : ℂ) • (initialState V * (qaoa2Unitary G γ₁ β₁ γ₂ β₂)ᴴ *
            (sigmaZ u * sigmaZ v) * qaoa2Unitary G γ₁ β₁ γ₂ β₂) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ← smul_sub]
    congr 1
    rw [Matrix.mul_assoc (initialState V), hU2_unitary, mul_one]
  rw [hdecomp, trace_sub, trace_smul, trace_smul, trace_initialState_one]
  have hzz :
      (initialState V * (qaoa2Unitary G γ₁ β₁ γ₂ β₂)ᴴ * (sigmaZ u * sigmaZ v) *
          qaoa2Unitary G γ₁ β₁ γ₂ β₂).trace =
        (Real.cos (2 * β₂) : ℂ) ^ 2 *
            (-2 * (Real.cos (2 * β₁) : ℂ) * (Real.sin (2 * β₁) : ℂ) *
              (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) +
          ((Real.cos (2 * β₂) : ℂ) * (Real.sin (2 * β₂) : ℂ)) *
            ((1 / 2 : ℂ) * qaoa2Alpha D γ₁ β₁ γ₂ + (1 / 2 : ℂ) * qaoa2Alpha D γ₁ β₁ γ₂) +
          (Real.sin (2 * β₂) : ℂ) ^ 2 *
            (((Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) / 2) * qaoa2Kappa D γ₁ β₁ γ₂) := by
    rw [qaoa2Unitary_eq, conjTranspose_mul, conjTranspose_qaoaStage G γ₂ β₂, qaoaStage_eq G γ₂ β₂]
    have hrearr :
        initialState V *
            ((qaoaStage G γ₁ β₁)ᴴ *
              (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
                NormedSpace.exp ((Complex.I * (β₂ : ℂ)) • mixingHamiltonian V))) *
            (sigmaZ u * sigmaZ v) *
            (NormedSpace.exp ((-Complex.I * (β₂ : ℂ)) • mixingHamiltonian V) *
              NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
              qaoaStage G γ₁ β₁) =
          initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ *
            (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
              (NormedSpace.exp ((Complex.I * (β₂ : ℂ)) • mixingHamiltonian V) *
                (sigmaZ u * sigmaZ v) *
                NormedSpace.exp ((-Complex.I * (β₂ : ℂ)) • mixingHamiltonian V)) *
              NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
            qaoa1Unitary G γ₁ β₁ := by
      rw [qaoa1Unitary_eq]; simp only [Matrix.mul_assoc]
    rw [hrearr, exp_mixing_conj_zzOp]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul]
    have htermA :
        (initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ *
            (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
              (sigmaZ u * sigmaZ v) *
              NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
            qaoa1Unitary G γ₁ β₁).trace =
          -2 * (Real.cos (2 * β₁) : ℂ) * (Real.sin (2 * β₁) : ℂ) *
            (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) := by
      rw [exp_problem_conj_eq_zzExpProd,
        zzExpProd_conj_of_commute (fun e _ ↦ by
          rw [← zzOpSym2_mk u v]; exact zzOpSym2_comm e s(u, v))]
      exact trace_qaoa1_zz hreg hg3 huv γ₁ β₁
    rw [htermA, qaoa2_termB1_eq hreg hg4 huv γ₁ β₁ γ₂, qaoa2_termB2_eq hreg hg4 huv γ₁ β₁ γ₂,
      qaoa2_termE_eq hreg hg huv γ₁ β₁ γ₂]
  rw [hzz, qaoa2Formula_eq]
  simp only [smul_eq_mul]
  ring

/-- **Main Theorem (graph cut-fraction form, `arXiv:2101.05513`, Section 2, `main.tex:67-89`)**:
On any finite $D$-regular simple graph $G$ of girth $> 5$ with nonempty edge set, the depth-$2$
QAOA expected cut fraction equals `qaoa2Formula D γ₁ β₁ γ₂ β₂`. -/
theorem qaoa2_expectedCutFraction_eq {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (5 : ℕ∞) < G.egirth) (hE : G.edgeFinset.Nonempty)
    (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoaExpectedCutFraction G (qaoa2Unitary G γ₁ β₁ γ₂ β₂) = qaoa2Formula D γ₁ β₁ γ₂ β₂ :=
  qaoaExpectedCutFraction_eq_of_const G _ _ hE fun _ _ huv ↦
    qaoa2_edgeCutProb_eq hreg hg huv γ₁ β₁ γ₂ β₂

end QAOA2TermEAndMain

end Papers.arxiv_2101_05513
