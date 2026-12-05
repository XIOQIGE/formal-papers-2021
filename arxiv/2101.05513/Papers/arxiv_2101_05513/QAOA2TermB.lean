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

public import Papers.arxiv_2101_05513.QAOA2Factors

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-!
# Appendix B.2: Terms $B_1$ and $B_2$ of the Depth-$2$ QAOA Formula (`arXiv:2101.05513`)

This module proves the exact closed-form evaluation of Terms $B_1$ and $B_2$ from Appendix B.2
(`main.tex:208-408`) of `arXiv:2101.05513` on every finite $D$-regular graph of girth $> 4$:

* `Papers.«arxiv-2101.05513».qaoa2_termB1_eq`:
  $\mathrm{Tr}[\rho_0 U_1^\dagger e^{i\gamma_2 C} (\sigma_u^y \sigma_v^z)
  e^{-i\gamma_2 C} U_1] = \frac{1}{2} \alpha_D(\gamma_1, \beta_1, \gamma_2)$.
* `Papers.«arxiv-2101.05513».qaoa2_termB2_eq`: symmetric evaluation for $\sigma_u^z \sigma_v^y$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section QAOA2TermB

variable {V : Type*} [Fintype V] [DecidableEq V]

private def mvFactor (u v : V) (β₁ γ₂ : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  (Real.cos γ₂ : ℂ) •
      (NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX v) * sigmaZ v) -
    (Complex.I * (Real.sin γ₂ : ℂ)) • sigmaZ u

private lemma exp_sigmaX_conj_exp_zz_mul_sigmaZ {u v : V} (huv : u ≠ v) (β₁ γ₂ : ℝ) :
    NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v) *
        (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
        NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v) =
      mvFactor u v β₁ γ₂ := by
  unfold mvFactor
  rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u v), sub_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul, Matrix.mul_assoc (sigmaZ u), sigmaZ_mul_self, mul_one, mul_sub,
    sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  have hantiV : sigmaX v * sigmaZ v = -(sigmaZ v * sigmaX v) := by
    rw [sigmaZ_mul_sigmaX_self, neg_neg]
  have hcommZu : Commute ((Complex.I * (β₁ : ℂ)) • sigmaX v) (sigmaZ u) :=
    (show Commute (sigmaX v) (sigmaZ u) from sigmaX_mul_sigmaZ_of_ne huv.symm).smul_left _
  have hneg : (-Complex.I * (β₁ : ℂ)) • sigmaX v = -((Complex.I * (β₁ : ℂ)) • sigmaX v) := by
    rw [← neg_smul]; congr 1; ring
  rw [exp_conj_of_anticommute (sigmaX_mul_self v) hantiV β₁, hneg, exp_conj_of_commute hcommZu]

private lemma actsOn_mvFactor (u v : V) (β₁ γ₂ : ℝ) :
    ActsOn ({u, v} : Finset V) (mvFactor u v β₁ γ₂) := by
  unfold mvFactor
  have hu : ({u} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
  have hv : ({v} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
  exact (((actsOn_exp_I_sigmaX v (2 * β₁)).mono hv).mul ((actsOn_sigmaZ v).mono hv) |>.smul _).sub
    (((actsOn_sigmaZ u).mono hu).smul _)

private lemma dephaseOp_iterate_mvFactor (u v : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    (dephaseOp v γ₁)^[D - 1] (mvFactor u v β₁ γ₂) = mvTildeFactor u v β₁ γ₁ γ₂ D := by
  rw [mvFactor, mvTildeFactor_eq, sub_eq_add_neg, dephaseOp_iterate_add, ← neg_smul,
    dephaseOp_iterate_smul, dephaseOp_iterate_smul,
    dephaseOp_iterate_mul_of_commute_right (Commute.refl _), dephaseOp_iterate_exp_two_beta,
    dephaseOp_iterate_of_commute (show Commute (sigmaZ v) (sigmaZ u) from sigmaZ_comm v u),
    neg_smul, ← sub_eq_add_neg]

/-- Exact evaluation of Term $B_1$ (Appendix B.2, `main.tex:208-408`) on any $D$-regular graph of
girth $> 4$ (`4 < G.egirth`):
$\mathrm{Tr}[\rho_0 U_1^\dagger e^{i\gamma_2 C} (\sigma_u^y \sigma_v^z) e^{-i\gamma_2 C} U_1]
= \frac{1}{2} \alpha_D(\gamma_1, \beta_1, \gamma_2)$. -/
theorem qaoa2_termB1_eq {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (4 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v)
    (γ₁ β₁ γ₂ : ℝ) :
    (initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ *
        (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
          (sigmaY u * sigmaZ v) *
          NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
        qaoa1Unitary G γ₁ β₁).trace =
      (1 / 2 : ℂ) * qaoa2Alpha D γ₁ β₁ γ₂ := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 4) hg
  let W : Finset V := otherNeighbors G u v
  let X : Finset V := otherNeighbors G v u
  let Y : V → Finset V := fun w ↦ otherNeighbors G w u
  let EW : Finset (Sym2 V) := W.image (fun w ↦ s(u, w))
  let EX : Finset (Sym2 V) := X.image (fun x ↦ s(v, x))
  let E_uv : Finset (Sym2 V) := insert s(u, v) EW
  let EY_W : Finset (Sym2 V) := W.biUnion (fun w ↦ (Y w).image (fun y ↦ s(w, y)))
  let S_B1 : Finset V := insert u (insert v W)
  have hu_not_W : u ∉ W := fun h ↦ (mem_otherNeighbors.mp h).1.ne rfl
  have hv_not_W : v ∉ W := fun h ↦ (mem_otherNeighbors.mp h).2 rfl
  have h_u_ne_W : ∀ w ∈ W, u ≠ w := by rintro w hw rfl; exact hu_not_W hw
  have h_v_ne_W : ∀ w ∈ W, v ≠ w := by rintro w hw rfl; exact hv_not_W hw
  have hWX : Disjoint W X := disjoint_otherNeighbors hg3 huv
  have huv_not_EW : s(u, v) ∉ EW := by
    simp only [EW, Finset.mem_image, not_exists, not_and]
    intro w hw heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hwu⟩ | ⟨huv', _⟩
    · exact h_v_ne_W w hw hwu.symm
    · exact huv.ne huv'
  -- Step 1: Conjugate sigmaY u * sigmaZ v by exp(i γ₂ C)
  have hE_uv_sub : E_uv ⊆ G.edgeFinset := by
    refine Finset.insert_subset (G.mem_edgeFinset.mpr huv) ?_
    intro e he; rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hw).1
  have hstep1 :
      NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
          (sigmaY u * sigmaZ v) *
          NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) =
        zzExpProd EW γ₂ *
          (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
          sigmaY u := by
    rw [exp_problem_conj_eq_zzExpProd]
    have hcomm_rest : ∀ e ∈ G.edgeFinset \ E_uv, Commute (zzOpSym2 e) (sigmaY u * sigmaZ v) := by
      intro e he
      have heG := (Finset.mem_sdiff.mp he).1
      have heNot := (Finset.mem_sdiff.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
        have hau : a ≠ u := by
          rintro rfl
          by_cases hbv : b = v
          · subst hbv; exact heNot (Finset.mem_insert_self _ _)
          · exact heNot (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj, hbv⟩)))
        have hbu : b ≠ u := by
          rintro rfl
          by_cases hav : a = v
          · subst hav; rw [Sym2.eq_swap] at heNot; exact heNot (Finset.mem_insert_self _ _)
          · rw [Sym2.eq_swap] at heNot
            exact heNot (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hadj.symm, hav⟩)))
        rw [zzOpSym2_mk]
        exact ((show Commute (sigmaZ a) (sigmaY u) from sigmaZ_mul_sigmaY_of_ne hau).mul_left
          (sigmaZ_mul_sigmaY_of_ne hbu)).mul_right
          ((show Commute (sigmaZ a) (sigmaZ v) from sigmaZ_comm a v).mul_left (sigmaZ_comm b v))
    rw [zzExpProd_cancel_sdiff hE_uv_sub hcomm_rest]
    have hanti : ∀ e ∈ E_uv, zzOpSym2 e * (sigmaY u * sigmaZ v) =
        -((sigmaY u * sigmaZ v) * zzOpSym2 e) := by
      intro e he
      have hu_mem : u ∈ e := by
        rcases Finset.mem_insert.mp he with rfl | heW
        · simp
        · rcases Finset.mem_image.mp heW with ⟨w, _, rfl⟩; simp
      have hY := zzOpSym2_anticommute_sigmaY hu_mem (G.not_isDiag_of_mem_edgeFinset (hE_uv_sub he))
      have hZ : Commute (zzOpSym2 e) (sigmaZ v) := by
        induction e using Sym2.ind with
        | _ a b =>
          rw [zzOpSym2_mk]
          exact (show Commute (sigmaZ a) (sigmaZ v) from sigmaZ_comm a v).mul_left
            (sigmaZ_comm b v)
      calc
        zzOpSym2 e * (sigmaY u * sigmaZ v) = (zzOpSym2 e * sigmaY u) * sigmaZ v := by
          simp only [Matrix.mul_assoc]
        _ = -(sigmaY u * (zzOpSym2 e * sigmaZ v)) := by
              rw [hY]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((sigmaY u * sigmaZ v) * zzOpSym2 e) := by
              rw [hZ.eq]; simp only [Matrix.mul_assoc]
    rw [zzExpProd_conj_of_anticommute hanti γ₂, zzExpProd_insert huv_not_EW γ₂, zzOpSym2_mk]
    have hcomm_EW : Commute
        (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)))
        (zzExpProd EW γ₂) := by
      rw [← zzOpSym2_mk, ← zzExpProd_singleton]; exact zzExpProd_comm _ _ _ _
    rw [hcomm_EW.eq, ← sigmaZ_mul_sigmaY_of_ne huv.ne.symm]
    simp only [Matrix.mul_assoc]
  -- Step 2: Conjugate by exp(i β₁ J)
  have hcommM : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (mFactor u w₁ β₁ γ₂) (mFactor u w₂ β₁ γ₂)) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ commute_mFactor (h_u_ne_W w₁ hw₁) (h_u_ne_W w₂ hw₂) hne β₁ γ₂
  have hdisj_uv_W : Disjoint ({u, v} : Finset V) W := by
    rw [Finset.disjoint_left]; intro x hx hxW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu_not_W hxW
    · exact hv_not_W hxW
  have hstep2 :
      NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
          (zzExpProd EW γ₂ *
            (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
            sigmaY u) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) =
        NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
          (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM *
            mvFactor u v β₁ γ₂ * sigmaY u) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) := by
    have hact_M : ActsOn S_B1
        (zzExpProd EW γ₂ *
          (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
          sigmaY u) := by
      have hEW_act : ActsOn S_B1 (zzExpProd EW γ₂) :=
        (actsOn_zzExpProd_star (S := ({u, v} : Finset V)) (K := W) (j := u) (by simp)
          hdisj_uv_W γ₂).mono (by intro x hx; simp only [S_B1, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      have huv_sub : ({u, v} : Finset V) ⊆ S_B1 := by
        intro x hx; simp only [S_B1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hv_sub : ({v} : Finset V) ⊆ S_B1 := Finset.singleton_subset_iff.mpr (by simp [S_B1])
      have hu_sub : ({u} : Finset V) ⊆ S_B1 := Finset.singleton_subset_iff.mpr (by simp [S_B1])
      exact (hEW_act.mul (((actsOn_exp_neg_I_zzOp u v γ₂).mono huv_sub).mul
        ((actsOn_sigmaZ v).mono hv_sub))).mul ((actsOn_sigmaY u).mono hu_sub)
    rw [xExpProd_cancel_sdiff hact_M]
    have hu_not_vW : u ∉ insert v W := by simp [huv.ne, hu_not_W]
    rw [show S_B1 = insert u (insert v W) from rfl,
      xExpProd_insert hu_not_vW β₁, xExpProd_insert hu_not_vW (-β₁),
      xExpProd_insert hv_not_W β₁, xExpProd_insert hv_not_W (-β₁)]
    have hneg_u : (Complex.I * ((-β₁ : ℝ) : ℂ)) • sigmaX u =
        (-Complex.I * (β₁ : ℂ)) • sigmaX u := by
      congr 1; push_cast; ring
    have hneg_v : (Complex.I * ((-β₁ : ℝ) : ℂ)) • sigmaX v =
        (-Complex.I * (β₁ : ℂ)) • sigmaX v := by
      congr 1; push_cast; ring
    rw [hneg_u, hneg_v]
    have hcomm_XW_Yu : Commute (xExpProd W (-β₁)) (sigmaY u) := by
      rw [xExpProd_eq]
      open scoped Matrix.Norms.Operator in
      refine ((Commute.sum_left W _ _ fun w hw ↦ ?_).smul_left _).exp_left
      exact sigmaX_mul_sigmaY_of_ne (h_u_ne_W w hw).symm
    have hcomm_Xv_EW : Commute (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v))
        (zzExpProd EW γ₂) := by
      have hact : ActsOn (insert u W) (zzExpProd EW γ₂) := by
        simpa [Finset.singleton_union] using
          actsOn_zzExpProd_star (S := ({u} : Finset V)) (K := W) (j := u) (by simp)
            (Finset.disjoint_singleton_left.mpr hu_not_W) γ₂
      exact (actsOn_exp_I_sigmaX v β₁).commute_of_disjoint
        (Finset.disjoint_singleton_left.mpr (by simp [huv.ne.symm, hv_not_W])) hact
    have hcomm_Xv_Yu :
        Commute (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) (sigmaY u) := by
      rw [← hneg_v]
      exact (actsOn_exp_I_sigmaX v (-β₁)).commute_of_disjoint
        (Finset.disjoint_singleton.mpr huv.ne.symm) (actsOn_sigmaY u)
    have hcomm_Xv_XW : Commute (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v))
        (xExpProd W β₁) := by
      rw [← xExpProd_singleton]; exact xExpProd_comm _ _ _ _
    have hcomm_mv_XWm : Commute (mvFactor u v β₁ γ₂) (xExpProd W (-β₁)) := by
      rw [xExpProd_eq]
      open scoped Matrix.Norms.Operator in
      refine ((Commute.sum_right W _ _ fun w hw ↦ ?_).smul_right _).exp_right
      exact (actsOn_mvFactor u v β₁ γ₂).commute_of_disjoint
        (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj_uv_W hw))
        (actsOn_sigmaX w)
    have hmiddle :
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W β₁) *
            (zzExpProd EW γ₂ *
              (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
              sigmaY u) *
            (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W (-β₁)) =
          W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM * mvFactor u v β₁ γ₂ * sigmaY u := by
      calc
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W β₁) *
            (zzExpProd EW γ₂ *
              (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
              sigmaY u) *
            (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W (-β₁))
            = xExpProd W β₁ *
                ((NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v) * zzExpProd EW γ₂) *
                  (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v)) *
                (sigmaY u * NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
                xExpProd W (-β₁) := by
                rw [hcomm_Xv_XW.eq]; simp only [Matrix.mul_assoc]
        _ = (xExpProd W β₁ * zzExpProd EW γ₂) *
              (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v) *
                (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
                NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v)) *
              (sigmaY u * xExpProd W (-β₁)) := by
              rw [hcomm_Xv_EW.eq, ← hcomm_Xv_Yu.eq]; simp only [Matrix.mul_assoc]
        _ = (xExpProd W β₁ * zzExpProd EW γ₂) *
              (mvFactor u v β₁ γ₂ * xExpProd W (-β₁)) * sigmaY u := by
              rw [exp_sigmaX_conj_exp_zz_mul_sigmaZ huv.ne β₁ γ₂, ← hcomm_XW_Yu.eq]
              simp only [Matrix.mul_assoc]
        _ = (xExpProd W β₁ * zzExpProd EW γ₂ * xExpProd W (-β₁)) *
              mvFactor u v β₁ γ₂ * sigmaY u := by
              rw [hcomm_mv_XWm.eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [xExpProd_conj_zzExpProd_star hu_not_W β₁ γ₂ hcommM]
    have hcomm_Xu_rest : Commute (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u))
        (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W (-β₁)) := by
      rw [← hneg_u, ← hneg_v, ← xExpProd_singleton, ← xExpProd_singleton]
      exact (xExpProd_comm _ _ _ _).mul_right (xExpProd_comm _ _ _ _)
    calc
      NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
          (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W β₁) *
          (zzExpProd EW γ₂ *
            (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
            sigmaY u) *
          (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
            (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W (-β₁)))
          = NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
              ((NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W β₁) *
                (zzExpProd EW γ₂ *
                  (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ v)) * sigmaZ v) *
                  sigmaY u) *
                (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX v) * xExpProd W (-β₁))) *
              NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) := by
              rw [hcomm_Xu_rest.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmiddle]
  -- Combine Step 1 and Step 2 inside the trace
  rw [qaoa1Unitary_eq, conjTranspose_qaoaStage, qaoaStage_eq]
  have hrearr1 :
      initialState V *
          (NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
            NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V)) *
          (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
            (sigmaY u * sigmaZ v) *
            NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
          (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G)) =
        initialState V *
          (NormedSpace.exp ((Complex.I * (γ₁ : ℂ)) • problemHamiltonian G) *
            (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • mixingHamiltonian V) *
              (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
                (sigmaY u * sigmaZ v) *
                NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
              NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • mixingHamiltonian V)) *
            NormedSpace.exp ((-Complex.I * (γ₁ : ℂ)) • problemHamiltonian G)) := by
    simp only [Matrix.mul_assoc]
  rw [hrearr1, hstep1, hstep2, exp_problem_conj_eq_zzExpProd]
  -- Step 3: Partition G.edgeFinset into E_uv ∪ EX ∪ EY_W ∪ E_rest
  set Q := NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
    (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM * mvFactor u v β₁ γ₂ * sigmaY u) *
    NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u)
  have hu_SB1 : ({u} : Finset V) ⊆ S_B1 := Finset.singleton_subset_iff.mpr (by simp [S_B1])
  have huv_SB1 : ({u, v} : Finset V) ⊆ S_B1 := by
    intro x hx; simp only [S_B1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hneg_u : (-Complex.I * (β₁ : ℂ)) • sigmaX u = (Complex.I * ((-β₁ : ℝ) : ℂ)) • sigmaX u := by
    congr 1; push_cast; ring
  have hXuR_act : ActsOn S_B1 (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u)) := by
    rw [hneg_u]; exact (actsOn_exp_I_sigmaX u (-β₁)).mono hu_SB1
  have hact_Q : ActsOn S_B1 Q := by
    have hprod_act : ActsOn S_B1 (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM) :=
      (actsOn_noncommProd_union (S₀ := ({u, v} : Finset V)) (W := W)
        (fun w _ ↦ (actsOn_mFactor u w β₁ γ₂).mono (by
          intro x hx; simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢; tauto)) hcommM).mono
        (by intro x hx; simp only [S_B1, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢; tauto)
    exact (((actsOn_exp_I_sigmaX u β₁).mono hu_SB1).mul
      ((hprod_act.mul ((actsOn_mvFactor u v β₁ γ₂).mono huv_SB1)).mul
        ((actsOn_sigmaY u).mono hu_SB1))).mul hXuR_act
  have hEX_sub : EX ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hx).1
  have hEYW_sub : EY_W ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_biUnion.mp he with ⟨w, _, hew⟩
    rcases Finset.mem_image.mp hew with ⟨y, hy, rfl⟩
    exact G.mem_edgeFinset.mpr (mem_otherNeighbors.mp hy).1
  let E_act := E_uv ∪ EX ∪ EY_W
  have hE_act_sub : E_act ⊆ G.edgeFinset :=
    Finset.union_subset (Finset.union_subset hE_uv_sub hEX_sub) hEYW_sub
  have hrest_comm : ∀ e ∈ G.edgeFinset \ E_act, Commute (zzOpSym2 e) Q := by
    intro e he
    have heG := (Finset.mem_sdiff.mp he).1
    have heNot := (Finset.mem_sdiff.mp he).2
    refine commute_zzOpSym2_of_disjoint (fun z hz hzS ↦ ?_) hact_Q
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
      have hmem_pair : ∀ p q : V, G.Adj p q → p ∈ S_B1 → s(p, q) ∈ E_act := by
        intro p q hpq hp
        simp only [S_B1, Finset.mem_insert] at hp
        rcases hp with rfl | rfl | hpW
        · by_cases hqv : q = v
          · subst hqv; exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
                (mem_otherNeighbors.mpr ⟨hpq, hqv⟩))))
        · by_cases hqu : q = u
          · subst hqu; rw [Sym2.eq_swap]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hpq, hqu⟩)))
        · by_cases hqu : q = u
          · subst hqu; rw [Sym2.eq_swap]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpW)))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpW,
              Finset.mem_image_of_mem _ (mem_otherNeighbors.mpr ⟨hpq, hqu⟩)⟩)
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact heNot (hmem_pair z b hadj hzS)
      · rw [Sym2.eq_swap] at heNot; exact heNot (hmem_pair z a hadj.symm hzS)
  have hdisj_Euv_EX : Disjoint E_uv EX := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨x, hx, rfl⟩
    rcases Finset.mem_insert.mp he1 with heq | heW
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨_, hxu⟩
      · exact huv.ne hvu.symm
      · exact (mem_otherNeighbors.mp hx).2 hxu
    · rcases Finset.mem_image.mp heW with ⟨w, hw, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huv', _⟩ | ⟨_, hwv⟩
      · exact huv.ne huv'
      · exact h_v_ne_W w hw hwv.symm
  have hdisj_EuvEX_EYW : Disjoint (E_uv ∪ EX) EY_W := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_biUnion.mp he2 with ⟨w, hw, hew⟩
    rcases Finset.mem_image.mp hew with ⟨y, hy, rfl⟩
    have hnot := not_mem_radius1_of_mem_outer hg huv hw hy
    rcases Finset.mem_union.mp he1 with he_uv | he_x
    · rcases Finset.mem_insert.mp he_uv with heq | heW
      · have hy_mem : y ∈ s(u, v) := heq ▸ (by simp)
        simp only [Sym2.mem_iff] at hy_mem
        rcases hy_mem with rfl | rfl
        · exact hnot.1 rfl
        · exact hnot.2.1 rfl
      · rcases Finset.mem_image.mp heW with ⟨w', hw', heq⟩
        have hy_mem : y ∈ s(u, w') := heq ▸ (by simp)
        simp only [Sym2.mem_iff] at hy_mem
        rcases hy_mem with rfl | rfl
        · exact hnot.1 rfl
        · exact hnot.2.2.1 hw'
    · rcases Finset.mem_image.mp he_x with ⟨x, hx, heq⟩
      have hy_mem : y ∈ s(v, x) := heq ▸ (by simp)
      simp only [Sym2.mem_iff] at hy_mem
      rcases hy_mem with rfl | rfl
      · exact hnot.2.1 rfl
      · exact hnot.2.2.2 hx
  rw [zzExpProd_cancel_sdiff hE_act_sub hrest_comm]
  have hsplit_Eact :
      zzExpProd E_act (γ₁ / 2) * Q * zzExpProd E_act (-(γ₁ / 2)) =
        zzExpProd EX (γ₁ / 2) *
          (zzExpProd EY_W (γ₁ / 2) * (zzExpProd E_uv (γ₁ / 2) * Q * zzExpProd E_uv (-(γ₁ / 2))) *
            zzExpProd EY_W (-(γ₁ / 2))) *
          zzExpProd EX (-(γ₁ / 2)) := by
    simp only [E_act]
    rw [zzExpProd_union hdisj_EuvEX_EYW, zzExpProd_union hdisj_EuvEX_EYW,
      zzExpProd_union hdisj_Euv_EX, zzExpProd_union hdisj_Euv_EX]
    have hL : zzExpProd E_uv (γ₁ / 2) * zzExpProd EX (γ₁ / 2) * zzExpProd EY_W (γ₁ / 2) =
        zzExpProd EX (γ₁ / 2) * zzExpProd EY_W (γ₁ / 2) * zzExpProd E_uv (γ₁ / 2) := by
      rw [(zzExpProd_comm E_uv EX (γ₁ / 2) (γ₁ / 2)).eq, Matrix.mul_assoc,
        (zzExpProd_comm E_uv EY_W (γ₁ / 2) (γ₁ / 2)).eq, ← Matrix.mul_assoc]
    have hR : zzExpProd E_uv (-(γ₁ / 2)) * zzExpProd EX (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2)) =
        zzExpProd E_uv (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2)) * zzExpProd EX (-(γ₁ / 2)) := by
      rw [Matrix.mul_assoc, (zzExpProd_comm EX EY_W (-(γ₁ / 2)) (-(γ₁ / 2))).eq, ← Matrix.mul_assoc]
    rw [hL, hR]; simp only [Matrix.mul_assoc]
  rw [hsplit_Eact]
  -- Step 4: Eliminate EX via trace_initialState_crossover_finset at v
  have hW_sub_S : W ⊆ S_B1 := fun w hw ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
  have hdisj_S_Y : ∀ w ∈ W, Disjoint S_B1 (Y w) := by
    intro w hw; rw [Finset.disjoint_left]; intro z hzS hzY
    have hnot := not_mem_radius1_of_mem_outer hg huv hw hzY
    simp only [S_B1, Finset.mem_insert] at hzS
    rcases hzS with rfl | rfl | hzW
    · exact hnot.1 rfl
    · exact hnot.2.1 rfl
    · exact hnot.2.2.1 hzW
  have hact_Euv : ∀ θ : ℝ, ActsOn S_B1 (zzExpProd E_uv θ) := fun θ ↦ by
    rw [show E_uv = insert s(u, v) EW from rfl, zzExpProd_insert huv_not_EW, zzOpSym2_mk]
    have hEW_act : ActsOn S_B1 (zzExpProd EW θ) :=
      (actsOn_zzExpProd_star (S := ({u, v} : Finset V)) (K := W) (j := u) (by simp)
        hdisj_uv_W θ).mono (by intro x hx; simp only [S_B1, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    exact ((actsOn_exp_neg_I_zzOp u v θ).mono huv_SB1).mul hEW_act
  have hact_before_EX : ActsOn (S_B1 ∪ W.biUnion Y)
      (zzExpProd EY_W (γ₁ / 2) * (zzExpProd E_uv (γ₁ / 2) * Q * zzExpProd E_uv (-(γ₁ / 2))) *
        zzExpProd EY_W (-(γ₁ / 2))) :=
    ((actsOn_zzExpProd_biUnion hW_sub_S hdisj_S_Y (γ₁ / 2)).mul
      ((((hact_Euv (γ₁ / 2)).mul hact_Q).mul (hact_Euv (-(γ₁ / 2)))).mono
        Finset.subset_union_left)).mul (actsOn_zzExpProd_biUnion hW_sub_S hdisj_S_Y (-(γ₁ / 2)))
  have hdisj_EX_base : Disjoint (S_B1 ∪ W.biUnion Y) X := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro z hzS hzX
      simp only [S_B1, Finset.mem_insert] at hzS
      rcases hzS with rfl | rfl | hzW
      · exact (mem_otherNeighbors.mp hzX).2 rfl
      · exact (mem_otherNeighbors.mp hzX).1.ne rfl
      · exact Finset.disjoint_left.mp hWX hzW hzX
    · rw [Finset.disjoint_biUnion_left]; intro w hw; rw [Finset.disjoint_left]
      intro y hy hyX; exact (not_mem_radius1_of_mem_outer hg huv hw hy).2.2.2 hyX
  rw [trace_initialState_crossover_finset hact_before_EX
    (Finset.mem_union_left _ (by simp [S_B1])) hdisj_EX_base γ₁,
    card_otherNeighbors hreg huv.symm]
  have hcommZv_L : Commute (sigmaZ v)
      (zzExpProd EY_W (γ₁ / 2) * zzExpProd E_uv (γ₁ / 2) *
        NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
        W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM) := by
    have h4 : Commute (sigmaZ v) (W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM) := by
      refine Finset.noncommProd_induction (p := fun M ↦ Commute (sigmaZ v) M) _ _ _
        (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _) fun w hw ↦ ?_
      exact (actsOn_sigmaZ v).commute_of_disjoint
        (by rw [Finset.disjoint_singleton_left]; simp [huv.ne.symm, h_v_ne_W w hw])
        (actsOn_mFactor u w β₁ γ₂)
    exact (((commute_sigmaZ_zzExpProd v EY_W (γ₁ / 2)).mul_right
      (commute_sigmaZ_zzExpProd v E_uv (γ₁ / 2))).mul_right
      ((actsOn_sigmaZ v).commute_of_disjoint (Finset.disjoint_singleton.mpr huv.ne.symm)
        (actsOn_exp_I_sigmaX u β₁))).mul_right h4
  have hcommZv_R : Commute (sigmaZ v)
      (sigmaY u * NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
        zzExpProd E_uv (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2))) := by
    have h2 : Commute (sigmaZ v) (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u)) := by
      rw [hneg_u]
      exact (actsOn_sigmaZ v).commute_of_disjoint (Finset.disjoint_singleton.mpr huv.ne.symm)
        (actsOn_exp_I_sigmaX u (-β₁))
    exact (((show Commute (sigmaZ v) (sigmaY u) from sigmaZ_mul_sigmaY_of_ne huv.ne.symm).mul_right
      h2).mul_right (commute_sigmaZ_zzExpProd v E_uv (-(γ₁ / 2)))).mul_right
      (commute_sigmaZ_zzExpProd v EY_W (-(γ₁ / 2)))
  have hpush_v :
      (dephaseOp v γ₁)^[D - 1]
          (zzExpProd EY_W (γ₁ / 2) * (zzExpProd E_uv (γ₁ / 2) * Q * zzExpProd E_uv (-(γ₁ / 2))) *
            zzExpProd EY_W (-(γ₁ / 2))) =
        zzExpProd EY_W (γ₁ / 2) *
          ((zzExpProd E_uv (γ₁ / 2) * NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u)) *
            W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM *
            (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u *
              NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
              zzExpProd E_uv (-(γ₁ / 2)))) *
          zzExpProd EY_W (-(γ₁ / 2)) := by
    have hgroup :
        zzExpProd EY_W (γ₁ / 2) * (zzExpProd E_uv (γ₁ / 2) * Q * zzExpProd E_uv (-(γ₁ / 2))) *
            zzExpProd EY_W (-(γ₁ / 2)) =
          (zzExpProd EY_W (γ₁ / 2) * zzExpProd E_uv (γ₁ / 2) *
            NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) *
            W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM) *
          (mvFactor u v β₁ γ₂ *
            (sigmaY u * NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) *
              zzExpProd E_uv (-(γ₁ / 2)) * zzExpProd EY_W (-(γ₁ / 2)))) := by
      simp only [Q, Matrix.mul_assoc]
    rw [hgroup, dephaseOp_iterate_mul_of_commute_left hcommZv_L,
      dephaseOp_iterate_mul_of_commute_right hcommZv_R, dephaseOp_iterate_mvFactor]
    simp only [Matrix.mul_assoc]
  rw [hpush_v]
  -- Step 5: Eliminate EY_W via trace_initialState_crossover_biUnion
  have hcommMT : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (mTildeFactor u w₁ β₁ γ₁ γ₂ D) (mTildeFactor u w₂ β₁ γ₁ γ₂ D)) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ commute_mTildeFactor (h_u_ne_W w₁ hw₁) (h_u_ne_W w₂ hw₂) hne β₁ γ₁ γ₂ D
  have hcommM_deph : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute ((dephaseOp w₁ γ₁)^[(Y w₁).card] (mFactor u w₁ β₁ γ₂))
        ((dephaseOp w₂ γ₁)^[(Y w₂).card] (mFactor u w₂ β₁ γ₂))) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [card_otherNeighbors hreg (mem_otherNeighbors.mp hw₁).1.symm,
      card_otherNeighbors hreg (mem_otherNeighbors.mp hw₂).1.symm,
      dephaseOp_iterate_mFactor, dephaseOp_iterate_mFactor]
    exact hcommMT hw₁ hw₂ hne
  have hL_act : ActsOn S_B1
      (zzExpProd E_uv (γ₁ / 2) * NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u)) :=
    (hact_Euv (γ₁ / 2)).mul ((actsOn_exp_I_sigmaX u β₁).mono hu_SB1)
  have hR_act : ActsOn S_B1
      (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u *
        NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) * zzExpProd E_uv (-(γ₁ / 2))) :=
    ((((actsOn_mvTildeFactor u v β₁ γ₁ γ₂ D).mono huv_SB1).mul
      ((actsOn_sigmaY u).mono hu_SB1)).mul hXuR_act).mul (hact_Euv (-(γ₁ / 2)))
  have hF_act : ∀ w ∈ W, ActsOn S_B1 (mFactor u w β₁ γ₂) := fun w hw ↦
    (actsOn_mFactor u w β₁ γ₂).mono (by
      intro x hx; simp only [S_B1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · left; rfl
      · right; right; exact hw)
  have hL_comm : ∀ w ∈ W, Commute (sigmaZ w)
      (zzExpProd E_uv (γ₁ / 2) * NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u)) := fun w hw ↦
    (commute_sigmaZ_zzExpProd w E_uv (γ₁ / 2)).mul_right
      ((actsOn_sigmaZ w).commute_of_disjoint
        (Finset.disjoint_singleton.mpr (h_u_ne_W w hw).symm) (actsOn_exp_I_sigmaX u β₁))
  have hR_comm : ∀ w ∈ W, Commute (sigmaZ w)
      (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u *
        NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) * zzExpProd E_uv (-(γ₁ / 2))) := by
    intro w hw
    have hw_not_uv : Disjoint ({w} : Finset V) {u, v} :=
      Finset.disjoint_singleton_left.mpr (by simp [(h_u_ne_W w hw).symm, (h_v_ne_W w hw).symm])
    have h3 : Commute (sigmaZ w) (NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u)) := by
      rw [hneg_u]
      exact (actsOn_sigmaZ w).commute_of_disjoint
        (Finset.disjoint_singleton.mpr (h_u_ne_W w hw).symm) (actsOn_exp_I_sigmaX u (-β₁))
    exact ((((actsOn_sigmaZ w).commute_of_disjoint hw_not_uv
      (actsOn_mvTildeFactor u v β₁ γ₁ γ₂ D)).mul_right
      (sigmaZ_mul_sigmaY_of_ne (h_u_ne_W w hw).symm)).mul_right h3).mul_right
      (commute_sigmaZ_zzExpProd w E_uv (-(γ₁ / 2)))
  have hF_commZ : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Commute (sigmaZ w₁) (mFactor u w₂ β₁ γ₂) := by
    intro w₁ hw₁ w₂ _ hne
    exact (actsOn_sigmaZ w₁).commute_of_disjoint
      (by rw [Finset.disjoint_singleton_left]; simp [(h_u_ne_W w₁ hw₁).symm, hne])
      (actsOn_mFactor u w₂ β₁ γ₂)
  rw [trace_initialState_crossover_biUnion hW_sub_S hdisj_S_Y
    (fun w₁ hw₁ w₂ hw₂ hne ↦ disjoint_outer_same_side hg hw₁ hw₂ hne)
    hL_act hR_act hF_act hL_comm hR_comm hF_commZ hcommM γ₁ hcommM_deph]
  have hprod_mTilde :
      W.noncommProd (fun w ↦ (dephaseOp w γ₁)^[(Y w).card] (mFactor u w β₁ γ₂)) hcommM_deph =
        W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT :=
    Finset.noncommProd_congr rfl (fun w hw ↦ by
      dsimp only [Y]
      rw [card_otherNeighbors hreg (mem_otherNeighbors.mp hw).1.symm, dephaseOp_iterate_mFactor])
      hcommM_deph
  rw [hprod_mTilde]
  -- Step 6: Expand exp(±i β₁ X_u) into 4 (b₁, b₂) terms and apply Master Factorization
  rw [exp_I_sigmaX_eq_sum_bool, exp_neg_I_sigmaX_eq_sum_bool]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul,
    smul_eq_mul]
  have hanti_Xu : ∀ e ∈ E_uv, zzOpSym2 e * sigmaX u = -(sigmaX u * zzOpSym2 e) := fun e he ↦ by
    have hu_mem : u ∈ e := by
      rcases Finset.mem_insert.mp he with rfl | heW
      · simp
      · rcases Finset.mem_image.mp heW with ⟨w, _, rfl⟩; simp
    exact zzOpSym2_anticommute_sigmaX hu_mem (G.not_isDiag_of_mem_edgeFinset (hE_uv_sub he))
  have hanti_Yu : ∀ e ∈ E_uv, zzOpSym2 e * sigmaY u = -(sigmaY u * zzOpSym2 e) := fun e he ↦ by
    have hu_mem : u ∈ e := by
      rcases Finset.mem_insert.mp he with rfl | heW
      · simp
      · rcases Finset.mem_image.mp heW with ⟨w, _, rfl⟩; simp
    exact zzOpSym2_anticommute_sigmaY hu_mem (G.not_isDiag_of_mem_edgeFinset (hE_uv_sub he))
  have hterm_b : ∀ b₁ b₂ : Bool,
      xExpCoeffL β₁ b₁ * (xExpCoeffR β₁ b₂ *
        (initialState V *
          (zzExpProd E_uv (γ₁ / 2) * xSignOp u b₁ *
            W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
            (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u * xSignOp u b₂ *
              zzExpProd E_uv (-(γ₁ / 2))))).trace) =
        xExpCoeffL β₁ b₁ * xExpCoeffR β₁ b₂ *
          fvTrace b₁ b₂ β₁ γ₁ γ₂ D * gWeight b₁ b₂ β₁ γ₁ γ₂ D ^ (D - 1) := by
    intro b₁ b₂
    have htr_b :
        (initialState V *
          (zzExpProd E_uv (γ₁ / 2) * xSignOp u b₁ *
            W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
            (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u * xSignOp u b₂ *
              zzExpProd E_uv (-(γ₁ / 2))))).trace =
          fvTrace b₁ b₂ β₁ γ₁ γ₂ D * gWeight b₁ b₂ β₁ γ₁ γ₂ D ^ (D - 1) := by
      have hcommG : (W : Set V).Pairwise (fun w₁ w₂ ↦
          Commute (gFactor u w₁ b₁ b₂ β₁ γ₁ γ₂ D) (gFactor u w₂ b₁ b₂ β₁ γ₁ γ₂ D)) :=
        fun w₁ hw₁ w₂ hw₂ hne ↦ commute_gFactor (h_u_ne_W w₁ hw₁) (h_u_ne_W w₂ hw₂) hne
          b₁ b₂ β₁ γ₁ γ₂ D
      have hstep_abs :
          (initialState V *
            (zzExpProd E_uv (γ₁ / 2) * xSignOp u b₁ *
              W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
              (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u * xSignOp u b₂ *
                zzExpProd E_uv (-(γ₁ / 2))))).trace =
          (initialState V *
            (zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
              W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
              mvTildeFactor u v β₁ γ₁ γ₂ D *
              zzExpProd E_uv (boolSign b₂ * (γ₁ / 2)) * sigmaY u)).trace := by
        rw [zzExpProd_mul_xSignOp_of_anticommute hanti_Xu (γ₁ / 2) b₁]
        have hpassR : xSignOp u b₂ * zzExpProd E_uv (-(γ₁ / 2)) =
            zzExpProd E_uv (-(boolSign b₂ * (γ₁ / 2))) * xSignOp u b₂ := by
          rw [xSignOp_mul_zzExpProd_of_anticommute hanti_Xu (-(γ₁ / 2)) b₂, mul_neg]
        have hre :
            zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u *
                  (xSignOp u b₂ * zzExpProd E_uv (-(γ₁ / 2)))) =
              (zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                mvTildeFactor u v β₁ γ₁ γ₂ D *
                (sigmaY u * zzExpProd E_uv (-(boolSign b₂ * (γ₁ / 2))))) * xSignOp u b₂ := by
          rw [hpassR]; simp only [Matrix.mul_assoc]
        calc
          (initialState V *
              (xSignOp u b₁ * zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u * xSignOp u b₂ *
                  zzExpProd E_uv (-(γ₁ / 2))))).trace
              = (initialState V * (xSignOp u b₁ *
                  (zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
                    W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                    (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u *
                      (xSignOp u b₂ * zzExpProd E_uv (-(γ₁ / 2))))))).trace := by
                  simp only [Matrix.mul_assoc]
          _ = (initialState V *
                ((zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
                  W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                  mvTildeFactor u v β₁ γ₁ γ₂ D *
                  (sigmaY u * zzExpProd E_uv (-(boolSign b₂ * (γ₁ / 2))))) *
                  xSignOp u b₂)).trace := by
                rw [trace_initialState_mul_xSignOp_left, hre]
          _ = (initialState V *
                (zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
                  W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                  mvTildeFactor u v β₁ γ₁ γ₂ D *
                  (sigmaY u * zzExpProd E_uv (-(boolSign b₂ * (γ₁ / 2)))))).trace :=
                trace_initialState_mul_xSignOp_right u b₂ _
          _ = _ := by
                rw [mul_zzExpProd_of_anticommute hanti_Yu, neg_neg]
                simp only [Matrix.mul_assoc]
      rw [hstep_abs]
      have hregroup :
          zzExpProd E_uv (boolSign b₁ * (γ₁ / 2)) *
              W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
              mvTildeFactor u v β₁ γ₁ γ₂ D *
              zzExpProd E_uv (boolSign b₂ * (γ₁ / 2)) * sigmaY u =
            W.noncommProd (fun w ↦ gFactor u w b₁ b₂ β₁ γ₁ γ₂ D) hcommG *
              fvFactor u v b₁ b₂ β₁ γ₁ γ₂ D := by
        rw [show E_uv = insert s(u, v) EW from rfl,
          zzExpProd_insert huv_not_EW, zzExpProd_insert huv_not_EW, zzOpSym2_mk]
        set Euv₁ := NormedSpace.exp
          ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v))
        set Euv₂ := NormedSpace.exp
          ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v))
        have hcomm_Euv1_EW1 : Commute Euv₁ (zzExpProd EW (boolSign b₁ * (γ₁ / 2))) := by
          dsimp only [Euv₁]; rw [← zzOpSym2_mk, ← zzExpProd_singleton]
          exact zzExpProd_comm _ _ _ _
        have hcomm_Euv1_M : Commute Euv₁
            (W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT) := by
          refine Finset.noncommProd_induction (p := fun M ↦ Commute Euv₁ M) _ _ _
            (fun _ _ ha hb ↦ ha.mul_right hb) (Commute.one_right _) fun w hw ↦ ?_
          exact commute_exp_zz_mTildeFactor huv.ne (h_u_ne_W w hw) (h_v_ne_W w hw) _ β₁ γ₁ γ₂ D
        have hcomm_EW2_mv : Commute (zzExpProd EW (boolSign b₂ * (γ₁ / 2)))
            (mvTildeFactor u v β₁ γ₁ γ₂ D) := by
          have hstar : zzExpProd EW (boolSign b₂ * (γ₁ / 2)) =
              W.noncommProd (fun w ↦ NormedSpace.exp
                ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ w)))
                (fun _ _ _ _ _ ↦ by
                  dsimp only [Function.onFun]
                  rw [← zzOpSym2_mk, ← zzOpSym2_mk, ← zzExpProd_singleton, ← zzExpProd_singleton]
                  exact zzExpProd_comm _ _ _ _) :=
            zzExpProd_star_eq_noncommProd hu_not_W _ _
          rw [hstar]
          refine Finset.noncommProd_induction
            (p := fun M ↦ Commute M (mvTildeFactor u v β₁ γ₁ γ₂ D)) _ _ _
            (fun _ _ ha hb ↦ ha.mul_left hb) (Commute.one_left _) fun w hw ↦ ?_
          rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u w)]
          have hZw_mv : Commute (sigmaZ w) (mvTildeFactor u v β₁ γ₁ γ₂ D) :=
            (actsOn_sigmaZ w).commute_of_disjoint
              (Finset.disjoint_singleton_left.mpr
                (by simp [(h_u_ne_W w hw).symm, (h_v_ne_W w hw).symm]))
              (actsOn_mvTildeFactor u v β₁ γ₁ γ₂ D)
          have hZu_mv : Commute (sigmaZ u) (mvTildeFactor u v β₁ γ₁ γ₂ D) := by
            rw [mvTildeFactor_eq]
            have h1 := (actsOn_sigmaZ u).commute_of_disjoint
              (Finset.disjoint_singleton.mpr huv.ne)
              ((actsOn_tildeXExp v β₁ γ₁ D).mul (actsOn_sigmaZ v))
            exact (h1.smul_right _).sub_right ((Commute.refl _).smul_right _)
          exact ((Commute.one_left _).smul_left _).sub_left ((hZu_mv.mul_left hZw_mv).smul_left _)
        have hcomm_EW2_Euv2 : Commute (zzExpProd EW (boolSign b₂ * (γ₁ / 2))) Euv₂ := by
          dsimp only [Euv₂]; rw [← zzOpSym2_mk, ← zzExpProd_singleton]
          exact zzExpProd_comm _ _ _ _
        have hcomm_EW2_Euv1 : Commute (zzExpProd EW (boolSign b₂ * (γ₁ / 2))) Euv₁ := by
          dsimp only [Euv₁]; rw [← zzOpSym2_mk, ← zzExpProd_singleton]
          exact zzExpProd_comm _ _ _ _
        calc
          Euv₁ * zzExpProd EW (boolSign b₁ * (γ₁ / 2)) *
              W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
              mvTildeFactor u v β₁ γ₁ γ₂ D *
              (Euv₂ * zzExpProd EW (boolSign b₂ * (γ₁ / 2))) * sigmaY u
              = zzExpProd EW (boolSign b₁ * (γ₁ / 2)) *
                  (Euv₁ * W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT) *
                  (mvTildeFactor u v β₁ γ₁ γ₂ D * zzExpProd EW (boolSign b₂ * (γ₁ / 2))) *
                  Euv₂ * sigmaY u := by
                  rw [hcomm_Euv1_EW1.eq, ← hcomm_EW2_Euv2.eq]; simp only [Matrix.mul_assoc]
          _ = zzExpProd EW (boolSign b₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                (Euv₁ * zzExpProd EW (boolSign b₂ * (γ₁ / 2))) *
                mvTildeFactor u v β₁ γ₁ γ₂ D * Euv₂ * sigmaY u := by
                rw [hcomm_Euv1_M.eq, ← hcomm_EW2_mv.eq]; simp only [Matrix.mul_assoc]
          _ = (zzExpProd EW (boolSign b₁ * (γ₁ / 2)) *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                zzExpProd EW (boolSign b₂ * (γ₁ / 2))) *
                (Euv₁ * mvTildeFactor u v β₁ γ₁ γ₂ D * Euv₂ * sigmaY u) := by
                rw [← hcomm_EW2_Euv1.eq]; simp only [Matrix.mul_assoc]
          _ = W.noncommProd (fun w ↦ gFactor u w b₁ b₂ β₁ γ₁ γ₂ D) hcommG *
                fvFactor u v b₁ b₂ β₁ γ₁ γ₂ D := by
                rw [zzExpProd_star_sandwich_mTilde hu_not_W b₁ b₂ β₁ γ₁ γ₂ D hcommMT hcommG,
                  fvFactor_eq]
      rw [hregroup, trace_noncommProd_gFactor_mul (S₀ := {u, v}) (by simp) hdisj_uv_W
        (actsOn_fvFactor u v b₁ b₂ β₁ γ₁ γ₂ D) b₁ b₂ β₁ γ₁ γ₂ D hcommG,
        trace_initialState_fvFactor huv.ne, card_otherNeighbors hreg huv, mul_comm]
    rw [htr_b]; ring
  have hsum_eq :
      ∑ b₁ : Bool, ∑ b₂ : Bool,
          xExpCoeffL β₁ b₁ * (xExpCoeffR β₁ b₂ *
            (initialState V *
              (zzExpProd E_uv (γ₁ / 2) * xSignOp u b₁ *
                W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommMT *
                (mvTildeFactor u v β₁ γ₁ γ₂ D * sigmaY u * xSignOp u b₂ *
                  zzExpProd E_uv (-(γ₁ / 2))))).trace) =
        ∑ b₁ : Bool, ∑ b₂ : Bool,
          xExpCoeffL β₁ b₁ * xExpCoeffR β₁ b₂ *
            fvTrace b₁ b₂ β₁ γ₁ γ₂ D * gWeight b₁ b₂ β₁ γ₁ γ₂ D ^ (D - 1) :=
    Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ hterm_b b₁ b₂
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (xExpCoeffR β₁ _)]
  rw [hsum_eq, sum_bool_b1_eq_half_qaoa2Alpha]

/-- Exact evaluation of Term $B_2$ by $u \leftrightarrow v$ symmetry. -/
theorem qaoa2_termB2_eq {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hg : (4 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v)
    (γ₁ β₁ γ₂ : ℝ) :
    (initialState V * (qaoa1Unitary G γ₁ β₁)ᴴ *
        (NormedSpace.exp ((Complex.I * (γ₂ : ℂ)) • problemHamiltonian G) *
          (sigmaZ u * sigmaY v) *
          NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • problemHamiltonian G)) *
        qaoa1Unitary G γ₁ β₁).trace =
      (1 / 2 : ℂ) * qaoa2Alpha D γ₁ β₁ γ₂ := by
  rw [sigmaZ_mul_sigmaY_of_ne huv.ne]
  exact qaoa2_termB1_eq hreg hg huv.symm γ₁ β₁ γ₂

end QAOA2TermB

end Papers.arxiv_2101_05513
