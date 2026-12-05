module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_00336.Models

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Upper-Triangular Nilpotent Novikov Normal Form and Branch A Reductions

Normal form reduction (`arXiv:2106.00336`, Section 2.3) for 4-dimensional complex nilpotent
Novikov algebras to the 14-parameter strictly upper-triangular structure tensor `UpperTriNovikov`,
shared Zariski-closure and parametrized-basis helpers, and direct proofs (under standard Lean
axioms) that Branch A1 (`a1 ≠ 0, r = 0`), Branch `F_M100` (`a1 = b2 = c2 = d2 = q1 = q2 = r = 0`),
and Branch A2 (`a1 ≠ 0, r ≠ 0`) lie in `MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ)`
or `MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ)`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety

public section

/-! ### 1. Strictly Upper-Triangular 4D Nilpotent Novikov Structure Tensor -/

section UpperTriangular

/-- 14-parameter strictly upper-triangular 4-dimensional structure tensor over `ℂ`. -/
def UpperTriNovikov (a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, a1), (0, 0, 2, a2), (0, 1, 2, b2), (1, 0, 2, c2), (1, 1, 2, d2),
      (0, 0, 3, a3), (0, 1, 3, b3), (1, 0, 3, c3), (1, 1, 3, d3),
      (0, 2, 3, p1), (2, 0, 3, p2), (1, 2, 3, q1), (2, 1, 3, q2), (2, 2, 3, r)]

/-- Definitional unfolding of `UpperTriNovikov`. -/
theorem UpperTriNovikov_def (a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r : ℂ) :
    UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r =
      mkAlgStruct ℂ 4
        [(0, 0, 1, a1), (0, 0, 2, a2), (0, 1, 2, b2), (1, 0, 2, c2), (1, 1, 2, d2),
          (0, 0, 3, a3), (0, 1, 3, b3), (1, 0, 3, c3), (1, 1, 3, d3),
          (0, 2, 3, p1), (2, 0, 3, p2), (1, 2, 3, q1), (2, 1, 3, q2), (2, 2, 3, r)] := by rfl

/-- Coordinate evaluation formula for `UpperTriNovikov`. -/
@[simp] theorem UpperTriNovikov_apply (a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r : ℂ)
    (i j k : Fin 4) :
    UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then a1
      else if i = 0 ∧ j = 0 ∧ k = 2 then a2
      else if i = 0 ∧ j = 1 ∧ k = 2 then b2
      else if i = 1 ∧ j = 0 ∧ k = 2 then c2
      else if i = 1 ∧ j = 1 ∧ k = 2 then d2
      else if i = 0 ∧ j = 0 ∧ k = 3 then a3
      else if i = 0 ∧ j = 1 ∧ k = 3 then b3
      else if i = 1 ∧ j = 0 ∧ k = 3 then c3
      else if i = 1 ∧ j = 1 ∧ k = 3 then d3
      else if i = 0 ∧ j = 2 ∧ k = 3 then p1
      else if i = 2 ∧ j = 0 ∧ k = 3 then p2
      else if i = 1 ∧ j = 2 ∧ k = 3 then q1
      else if i = 2 ∧ j = 1 ∧ k = 3 then q2
      else if i = 2 ∧ j = 2 ∧ k = 3 then r
      else 0 := by
  rw [UpperTriNovikov_def, mkAlgStruct_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- The 10 polynomial relations characterizing `UpperTriNovikov ... ∈ nilpotentNovikovVariety`. -/
def UpperTriNovikovRel (a1 a2 b2 c2 d2 d3 p1 p2 q1 q2 r : ℂ) : Prop :=
  a1 * d2 = 0 ∧ b2 * r = 0 ∧ c2 * r = 0 ∧ d2 * r = 0 ∧
    a1 * q1 + a2 * r = 0 ∧ a1 * q2 + a2 * r = 0 ∧
    c2 * q2 - d2 * p2 = 0 ∧ a1 * d3 + a2 * q2 - b2 * p2 = 0 ∧
    b2 * q1 + (b2 - c2) * q2 - d2 * p1 = 0 ∧
    a1 * d3 + a2 * q1 + b2 * p2 - c2 * (p1 + p2) = 0

/-- Definitional unfolding of `UpperTriNovikovRel`. -/
theorem UpperTriNovikovRel_def (a1 a2 b2 c2 d2 d3 p1 p2 q1 q2 r : ℂ) :
    UpperTriNovikovRel a1 a2 b2 c2 d2 d3 p1 p2 q1 q2 r ↔
      a1 * d2 = 0 ∧ b2 * r = 0 ∧ c2 * r = 0 ∧ d2 * r = 0 ∧
        a1 * q1 + a2 * r = 0 ∧ a1 * q2 + a2 * r = 0 ∧
        c2 * q2 - d2 * p2 = 0 ∧ a1 * d3 + a2 * q2 - b2 * p2 = 0 ∧
        b2 * q1 + (b2 - c2) * q2 - d2 * p1 = 0 ∧
        a1 * d3 + a2 * q1 + b2 * p2 - c2 * (p1 + p2) = 0 := Iff.rfl

private lemma upperAnnihilatingSeries_four_eq_top {c : AlgStruct ℂ 4}
    (hnil : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 4 = ⊥) :
    NonAssocAlgebra.upperAnnihilatingSeries ℂ c.Alg 4 = ⊤ := by
  have hle : ∀ m ≤ 4,
      NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (4 - m) ≤
        NonAssocAlgebra.upperAnnihilatingSeries ℂ c.Alg m := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.sub_zero, hnil, NonAssocAlgebra.upperAnnihilatingSeries_zero]
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      intro x hx
      rw [NonAssocAlgebra.mem_upperAnnihilatingSeries_succ_iff]
      intro y
      have hsub : 4 - m = (4 - (m + 1)) + 1 := by omega
      have h1 : x * y ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (4 - m) := by
        rw [hsub, NonAssocAlg.lowerCentralSubmodule_succ]
        exact Submodule.mem_sup_left (NonAssocAlg.mul_mem_mulSubmodule hx Submodule.mem_top)
      have h2 : y * x ∈ NonAssocAlg.lowerCentralSubmodule ℂ c.Alg (4 - m) := by
        rw [hsub, NonAssocAlg.lowerCentralSubmodule_succ]
        exact Submodule.mem_sup_right (NonAssocAlg.mul_mem_mulSubmodule Submodule.mem_top hx)
      exact ⟨ih' h1, ih' h2⟩
  rw [eq_top_iff, ← NonAssocAlg.lowerCentralSubmodule_zero (R := ℂ) (A := c.Alg)]
  exact hle 4 le_rfl

private lemma exists_upper_step_not_mem {c : AlgStruct ℂ 4}
    (htop : NonAssocAlgebra.upperAnnihilatingSeries ℂ c.Alg 4 = ⊤)
    (S : Submodule ℂ c.Alg) (hS : S ≠ ⊤) :
    ∃ v : c.Alg, v ∉ S ∧ ∀ y : c.Alg, v * y ∈ S ∧ y * v ∈ S := by
  classical
  have hex : ∃ k : ℕ, ¬(NonAssocAlgebra.upperAnnihilatingSeries ℂ c.Alg k ≤ S) :=
    ⟨4, fun h ↦ hS (eq_top_iff.mpr (htop ▸ h))⟩
  let k := Nat.find hex
  have hk_not : ¬(NonAssocAlgebra.upperAnnihilatingSeries ℂ c.Alg k ≤ S) := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    apply hk_not
    rw [hk0, NonAssocAlgebra.upperAnnihilatingSeries_zero]
    exact bot_le
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hm_le : NonAssocAlgebra.upperAnnihilatingSeries ℂ c.Alg m ≤ S := by
    by_contra hnot
    exact Nat.find_min hex (show m < k by omega) hnot
  rw [hm, IsConcreteLE.not_le_iff_exists] at hk_not
  rcases hk_not with ⟨v, hv, hvS⟩
  refine ⟨v, hvS, fun y ↦ ?_⟩
  rw [NonAssocAlgebra.mem_upperAnnihilatingSeries_succ_iff] at hv
  exact ⟨hm_le (hv y).1, hm_le (hv y).2⟩

private lemma basis_four_upper_li {c : AlgStruct ℂ 4} {e0 e1 e2 e3 : c.Alg}
    (h3 : e3 ∉ (⊥ : Submodule ℂ c.Alg))
    (h2 : e2 ∉ Submodule.span ℂ ({e3} : Set c.Alg))
    (h1 : e1 ∉ Submodule.span ℂ ({e3, e2} : Set c.Alg))
    (h0 : e0 ∉ Submodule.span ℂ ({e3, e2, e1} : Set c.Alg)) :
    LinearIndependent ℂ (fun i : Fin 4 ↦
      match i with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • e0 + g 1 • e1 + g 2 • e2 + g 3 • e3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hg
  have hg0 : g 0 = 0 := by
    by_contra hc0
    have hsc := congrArg (fun x : c.Alg ↦ (g 0)⁻¹ • x) hsum
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_zero, add_assoc] at hsc
    have heq :
        e0 = -(((g 0)⁻¹ * g 1) • e1 + (((g 0)⁻¹ * g 2) • e2 + ((g 0)⁻¹ * g 3) • e3)) :=
      eq_neg_of_add_eq_zero_left hsc
    apply h0
    rw [heq]
    refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  rw [hg0, zero_smul, zero_add] at hsum
  have hg1 : g 1 = 0 := by
    by_contra hc1
    have hsc := congrArg (fun x : c.Alg ↦ (g 1)⁻¹ • x) hsum
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_zero, add_assoc] at hsc
    have heq : e1 = -(((g 1)⁻¹ * g 2) • e2 + ((g 1)⁻¹ * g 3) • e3) :=
      eq_neg_of_add_eq_zero_left hsc
    apply h1
    rw [heq]
    refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  rw [hg1, zero_smul, zero_add] at hsum
  have hg2 : g 2 = 0 := by
    by_contra hc2
    have hsc := congrArg (fun x : c.Alg ↦ (g 2)⁻¹ • x) hsum
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_zero] at hsc
    have heq : e2 = -(((g 2)⁻¹ * g 3) • e3) := eq_neg_of_add_eq_zero_left hsc
    apply h2
    rw [heq]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  rw [hg2, zero_smul, zero_add] at hsum
  have he3_ne : e3 ≠ 0 := fun hz ↦ h3 (hz ▸ Submodule.zero_mem _)
  have hg3 : g 3 = 0 := (smul_eq_zero.mp hsum).resolve_right he3_ne
  intro i
  fin_cases i <;> assumption

private lemma finrank_span_lt_four {c : AlgStruct ℂ 4} (s : Set c.Alg)
    (hs : ∃ l : List c.Alg, l.length < 4 ∧ ∀ x ∈ s, x ∈ l) :
    Submodule.span ℂ s ≠ ⊤ := by
  classical
  let _ : Module.Finite ℂ c.Alg := Module.Finite.of_basis c.basis
  rcases hs with ⟨l, hlen, hl⟩
  intro htop
  have hle : Submodule.span ℂ s ≤ Submodule.span ℂ (l.toFinset : Set c.Alg) :=
    Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span (List.mem_toFinset.mpr (hl x hx))
  have hfr := Submodule.finrank_mono hle
  rw [htop, finrank_top, finrank_algStruct_alg c] at hfr
  have hcard : Module.finrank ℂ (Submodule.span ℂ (l.toFinset : Set c.Alg)) ≤ l.toFinset.card := by
    simpa using finrank_span_le_card (l.toFinset : Set c.Alg)
  have hlen2 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  omega

private lemma eq_upperTriNovikov_of_strictUpper (d : AlgStruct ℂ 4)
    (hsu : ∀ i j k : Fin 4, k ≤ i ∨ k ≤ j → d (i, j, k) = 0) :
    d = UpperTriNovikov (d (0, 0, 1)) (d (0, 0, 2)) (d (0, 0, 3)) (d (0, 1, 2)) (d (0, 1, 3))
      (d (1, 0, 2)) (d (1, 0, 3)) (d (1, 1, 2)) (d (1, 1, 3)) (d (0, 2, 3)) (d (2, 0, 3))
      (d (1, 2, 3)) (d (2, 1, 3)) (d (2, 2, 3)) := by
  have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  ext ⟨i, j, k⟩
  rcases hfin i with rfl | rfl | rfl | rfl <;>
    rcases hfin j with rfl | rfl | rfl | rfl <;>
    rcases hfin k with rfl | rfl | rfl | rfl <;>
    simp only [UpperTriNovikov_apply] <;>
    first | (simp; done) | exact hsu _ _ _ (by decide)

/-- Every 4-dimensional complex nilpotent Novikov algebra `c` lies in the `GL₄(ℂ)`-orbit of an
`UpperTriNovikov` algebra whose parameters satisfy `UpperTriNovikovRel`. -/
theorem exists_upperTriNovikov_of_mem_nilpotentNovikovVariety {c : AlgStruct ℂ 4}
    (hc : c ∈ nilpotentNovikovVariety ℂ 4) :
    ∃ a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r : ℂ,
      c ∈ orbit (UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r) ∧
        UpperTriNovikovRel a1 a2 b2 c2 d2 d3 p1 p2 q1 q2 r := by
  have hnil := (mem_nilpotentNovikovVariety_iff_lowerCentral.mp hc).2.2
  have htop := upperAnnihilatingSeries_four_eq_top hnil
  have hbot_ne : (⊥ : Submodule ℂ c.Alg) ≠ ⊤ := by
    intro h
    have hfr := congrArg (fun S : Submodule ℂ c.Alg ↦ Module.finrank ℂ S) h
    rw [finrank_bot, finrank_top, finrank_algStruct_alg c] at hfr
    omega
  obtain ⟨e3, he3_not, he3_mul⟩ := exists_upper_step_not_mem htop ⊥ hbot_ne
  have hs1_ne : Submodule.span ℂ ({e3} : Set c.Alg) ≠ ⊤ :=
    finrank_span_lt_four {e3} ⟨[e3], by simp, fun x hx ↦ by simpa using hx⟩
  obtain ⟨e2, he2_not, he2_mul⟩ := exists_upper_step_not_mem htop _ hs1_ne
  have hs2_ne : Submodule.span ℂ ({e3, e2} : Set c.Alg) ≠ ⊤ :=
    finrank_span_lt_four {e3, e2} ⟨[e3, e2], by simp, fun x hx ↦ by simpa using hx⟩
  obtain ⟨e1, he1_not, he1_mul⟩ := exists_upper_step_not_mem htop _ hs2_ne
  have hs3_ne : Submodule.span ℂ ({e3, e2, e1} : Set c.Alg) ≠ ⊤ :=
    finrank_span_lt_four {e3, e2, e1} ⟨[e3, e2, e1], by simp, fun x hx ↦ by simpa using hx⟩
  obtain ⟨e0, he0_not, he0_mul⟩ := exists_upper_step_not_mem htop _ hs3_ne
  let b := basisOfLinearIndependentOfCardEqFinrank
    (basis_four_upper_li he3_not he2_not he1_not he0_not)
    (by rw [finrank_algStruct_alg c, Fintype.card_fin])
  have hb0 : b 0 = e0 := by simp [b]
  have hb1 : b 1 = e1 := by simp [b]
  have hb2 : b 2 = e2 := by simp [b]
  have hb3 : b 3 = e3 := by simp [b]
  let d : AlgStruct ℂ 4 := fun p ↦ b.equivFun (b p.1 * b p.2.1) p.2.2
  have hsu : ∀ i j k : Fin 4, k ≤ i ∨ k ≤ j → d (i, j, k) = 0 := by
    have hcoord (m k : Fin 4) (hmk : k ≠ m) : b.equivFun (b m) k = 0 := by
      rw [b.equivFun_self, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hmk)]
    have hzero_bot (x : c.Alg) (hx : x ∈ (⊥ : Submodule ℂ c.Alg)) (k : Fin 4) :
        b.equivFun x k = 0 := by
      rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; rfl
    have hzero_s1 (x : c.Alg) (hx : x ∈ Submodule.span ℂ ({e3} : Set c.Alg))
        {k : Fin 4} (hk : k ≤ 2) : b.equivFun x k = 0 := by
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero, Pi.zero_apply]
      | add _ _ _ _ ih1 ih2 => rw [map_add, Pi.add_apply, ih1, ih2, add_zero]
      | smul _ _ _ ih1 => rw [map_smul, Pi.smul_apply, ih1, smul_zero]
      | mem v hv => rw [Set.mem_singleton_iff.mp hv, ← hb3]; exact hcoord 3 k (by omega)
    have hzero_s2 (x : c.Alg) (hx : x ∈ Submodule.span ℂ ({e3, e2} : Set c.Alg))
        {k : Fin 4} (hk : k ≤ 1) : b.equivFun x k = 0 := by
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero, Pi.zero_apply]
      | add _ _ _ _ ih1 ih2 => rw [map_add, Pi.add_apply, ih1, ih2, add_zero]
      | smul _ _ _ ih1 => rw [map_smul, Pi.smul_apply, ih1, smul_zero]
      | mem v hv =>
        rcases hv with hve | hve
        · rw [hve, ← hb3]; exact hcoord 3 k (by omega)
        · rw [Set.mem_singleton_iff.mp hve, ← hb2]; exact hcoord 2 k (by omega)
    have hzero_s3 (x : c.Alg) (hx : x ∈ Submodule.span ℂ ({e3, e2, e1} : Set c.Alg)) :
        b.equivFun x 0 = 0 := by
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero, Pi.zero_apply]
      | add _ _ _ _ ih1 ih2 => rw [map_add, Pi.add_apply, ih1, ih2, add_zero]
      | smul _ _ _ ih1 => rw [map_smul, Pi.smul_apply, ih1, smul_zero]
      | mem v hv =>
        rcases hv with hve | hve | hve
        · rw [hve, ← hb3]; exact hcoord 3 0 (by decide)
        · rw [hve, ← hb2]; exact hcoord 2 0 (by decide)
        · rw [Set.mem_singleton_iff.mp hve, ← hb1]; exact hcoord 1 0 (by decide)
    have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    intro i j k hijk
    change b.equivFun (b i * b j) k = 0
    rcases hijk with hki | hkj
    · rcases hfin i with rfl | rfl | rfl | rfl
      · have h0 : k = 0 := by omega
        subst h0; rw [hb0]; exact hzero_s3 _ (he0_mul _).1
      · rw [hb1]; exact hzero_s2 _ (he1_mul _).1 hki
      · rw [hb2]; exact hzero_s1 _ (he2_mul _).1 hki
      · rw [hb3]; exact hzero_bot _ (he3_mul _).1 k
    · rcases hfin j with rfl | rfl | rfl | rfl
      · have h0 : k = 0 := by omega
        subst h0; rw [hb0]; exact hzero_s3 _ (he0_mul _).2
      · rw [hb1]; exact hzero_s2 _ (he1_mul _).2 hkj
      · rw [hb2]; exact hzero_s1 _ (he2_mul _).2 hkj
      · rw [hb3]; exact hzero_bot _ (he3_mul _).2 k
  let eLin : c.Alg ≃ₗ[ℂ] d.Alg := b.equivFun.trans (LinearMap.toBilinAlg d.toBilinMap)
  have heAlg : Nonempty (c.Alg ≃ₙₐ[ℂ] d.Alg) := by
    refine ⟨NonUnitalAlgEquiv.mk
      { toEquiv := eLin.toEquiv, map_add' := eLin.map_add, map_mul' := fun x y ↦ ?_ }
      eLin.map_smul⟩
    change eLin (x * y) = eLin x * eLin y
    have hmul (i j : Fin 4) : b i * b j = ∑ k, d (i, j, k) • b k :=
      (b.sum_equivFun (b i * b j)).symm
    conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      hmul, Finset.smul_sum]
    ext k
    have hb (i m : Fin 4) : (eLin (b i)).val m = if i = m then 1 else 0 := b.equivFun_self i m
    have hex (z : c.Alg) (i : Fin 4) : b.equivFun z i = (eLin z).val i := rfl
    have hL : (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        b.equivFun y i • b.equivFun x j • d (j, i, l) • eLin (b l)).val =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          b.equivFun y i • b.equivFun x j • d (j, i, l) • (eLin (b l)).val := by
      simp only [← LinearMap.ofBilinAlg_apply, map_sum, map_smul]
    rw [hL, LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero, hex]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hiso : Isomorphic d c := (isomorphic_iff_nonempty_algEquiv.mpr heAlg).symm
  have hd_mem : d ∈ nilpotentNovikovVariety ℂ 4 := by
    rcases hiso with ⟨g, hg⟩
    dsimp only at hg
    rw [← isInvariant_nilpotentNovikovVariety (g := g), hg]
    exact hc
  obtain ⟨hd_ls, hd_rc, _⟩ := mem_nilpotentNovikovVariety_iff_lowerCentral.mp hd_mem
  refine ⟨d (0, 0, 1), d (0, 0, 2), d (0, 0, 3), d (0, 1, 2), d (0, 1, 3),
    d (1, 0, 2), d (1, 0, 3), d (1, 1, 2), d (1, 1, 3),
    d (0, 2, 3), d (2, 0, 3), d (1, 2, 3), d (2, 1, 3), d (2, 2, 3), ?_, ?_⟩
  · rw [← eq_upperTriNovikov_of_strictUpper d hsu]
    exact mem_orbit_iff.mpr hiso
  · have hrc_coord (i j k m : Fin 4) :
        ∑ r : Fin 4, d (i, j, r) * d (r, k, m) = ∑ r : Fin 4, d (i, k, r) * d (r, j, m) := by
      have hm := congrFun (rightComm_alg_iff_basis.mp hd_rc i j k) m
      simpa only [AlgStruct.toBilinMap_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hm
    have hls_coord (i j k m : Fin 4) :
        ∑ r : Fin 4, d (i, j, r) * d (r, k, m) - ∑ r : Fin 4, d (j, k, r) * d (i, r, m) =
          ∑ r : Fin 4, d (j, i, r) * d (r, k, m) - ∑ r : Fin 4, d (i, k, r) * d (j, r, m) := by
      have hm := congrFun (isLeftSymmetric_toBilinMap_iff_basis.mp hd_ls i j k) m
      simp only [LinearMap.mulAssociator_apply, Pi.sub_apply, AlgStruct.toBilinMap_apply,
        Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
      rw [Finset.sum_comm] at hm
      conv_rhs at hm => rw [Finset.sum_comm]
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hm
    have e1 := hrc_coord 0 0 1 2
    have e2 := hrc_coord 0 1 2 3
    have e3 := hrc_coord 1 0 2 3
    have e4 := hrc_coord 1 1 2 3
    have e5 := hrc_coord 0 0 2 3
    have e6 := hls_coord 0 2 0 3
    have e7 := hrc_coord 1 0 1 3
    have e8 := hrc_coord 0 0 1 3
    have e9 := hls_coord 0 1 1 3
    have e10 := hls_coord 0 1 0 3
    simp only [Fin.sum_univ_four, hsu _ _ 0 (Or.inl (Fin.zero_le _)),
      hsu 2 _ 2 (Or.inl le_rfl), hsu 3 _ 2 (Or.inl (by decide)),
      hsu 3 _ 3 (Or.inl le_rfl), hsu _ 3 3 (Or.inr le_rfl),
      hsu 2 _ 1 (Or.inl (by decide)), hsu 1 2 2 (Or.inr le_rfl),
      hsu 1 2 1 (Or.inl le_rfl), hsu 0 2 1 (Or.inr (by decide)),
      hsu 0 2 2 (Or.inr le_rfl), hsu 0 1 1 (Or.inr le_rfl),
      hsu 1 0 1 (Or.inl le_rfl), hsu 1 1 1 (Or.inl le_rfl)] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination e1
    · linear_combination e2
    · linear_combination e3
    · linear_combination e4
    · linear_combination e5
    · linear_combination e6
    · linear_combination e7
    · linear_combination e8
    · linear_combination e9
    · linear_combination e10

end UpperTriangular

/-! ### 2. Shared Zariski-Closure, Matrix Basis, and Polynomial Density Helpers -/

section ClosureHelpers

/-- If a curve `f : ℂ → AlgStruct ℂ 4` lies in `S` on a punctured neighborhood of `0` and
converges coordinatewise to `c` as `t → 0`, then `c ∈ MvPolynomial.zariskiClosure ℂ S`. -/
theorem mem_zariskiClosure_of_tendsto {S : Set (AlgStruct ℂ 4)} {f : ℂ → AlgStruct ℂ 4}
    {c : AlgStruct ℂ 4} (hf : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ S)
    (htend : ∀ p : Fin 4 × Fin 4 × Fin 4,
      Filter.Tendsto (fun t ↦ f t p) (nhdsWithin 0 {0}ᶜ) (nhds (c p))) :
    c ∈ MvPolynomial.zariskiClosure ℂ S := by
  rw [MvPolynomial.mem_zariskiClosure_iff]
  intro p hp
  have htend_f : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds c) := tendsto_pi_nhds.mpr htend
  have hcont : Continuous (fun x : AlgStruct ℂ 4 ↦ MvPolynomial.aeval x p) := by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.continuous_eval (p := p)
  exact tendsto_nhds_unique ((hcont.tendsto c).comp htend_f)
    (tendsto_const_nhds.congr' (by filter_upwards [hf] with t ht; exact (hp _ ht).symm))

/-- Variant of `mem_zariskiClosure_of_tendsto` when the curve values lie in
`MvPolynomial.zariskiClosure ℂ S`. -/
theorem mem_zariskiClosure_of_tendsto_closure {S : Set (AlgStruct ℂ 4)}
    {f : ℂ → AlgStruct ℂ 4} {c : AlgStruct ℂ 4}
    (hf : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ MvPolynomial.zariskiClosure ℂ S)
    (htend : ∀ p : Fin 4 × Fin 4 × Fin 4,
      Filter.Tendsto (fun t ↦ f t p) (nhdsWithin 0 {0}ᶜ) (nhds (c p))) :
    c ∈ MvPolynomial.zariskiClosure ℂ S := by
  have hmem := mem_zariskiClosure_of_tendsto hf htend
  rwa [(MvPolynomial.zariskiClosure ℂ).idempotent] at hmem

/-- Membership in `MvPolynomial.zariskiClosure ℂ (orbitUnion μ I)` is invariant under algebra
isomorphism. -/
theorem mem_zariskiClosure_orbitUnion_of_isomorphic {α : Type*} {μ : α → AlgStruct ℂ 4}
    {I : Set α} {c d : AlgStruct ℂ 4} (hiso : Isomorphic c d)
    (hd : d ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ I)) :
    c ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ I) := by
  rw [← familyDegeneratesTo_def] at hd ⊢
  exact (FamilyDegeneratesTo.congr_right hiso).mpr hd

/-- If `c` is isomorphic to `d` and `d` lies in `orbitUnion μ I`, then `c` lies in
`MvPolynomial.zariskiClosure ℂ (orbitUnion μ I)`. -/
theorem mem_zariskiClosure_orbitUnion_of_isomorphic_mem {α : Type*} {μ : α → AlgStruct ℂ 4}
    {I : Set α} {c d : AlgStruct ℂ 4} (hiso : Isomorphic c d) (hd : d ∈ orbitUnion μ I) :
    c ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ I) :=
  mem_zariskiClosure_orbitUnion_of_isomorphic hiso
    ((MvPolynomial.zariskiClosure ℂ).le_closure _ hd)

/-- Constructs `Isomorphic c d` directly from a `4 × 4` basis matrix `M` (`M.det ≠ 0`) whose rows
`M i` multiply in `c` with structure constants `d`. -/
theorem isomorphic_of_rows_mul {c d : AlgStruct ℂ 4} {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hdet : M.det ≠ 0)
    (hmul : ∀ i j : Fin 4, c.toBilinMap (M i) (M j) = ∑ k, d (i, j, k) • M k) :
    Isomorphic c d := by
  have hmem : paramBasisStruct c (fun _ ↦ M) 0 ∈ orbit c := paramBasisStruct_mem_orbit hdet
  have heq : paramBasisStruct c (fun _ ↦ M) 0 = d := (paramBasisStruct_eq_iff hdet).mpr hmul
  rw [heq] at hmem
  exact isomorphic_iff.mpr (mem_orbit_iff.mp hmem)

/-- Zariski density on polynomial families: if `δ ≠ 0` in `MvPolynomial σ ℂ` and every parameter
point `x` with `aeval x δ ≠ 0` has `polyFamily P x ∈ Z` (where `Z = zariskiClosure ℂ (orbitUnion
μ I)`), then `polyFamily P x ∈ Z` for every `x : σ → ℂ`. -/
theorem polyFamily_mem_zariskiClosure_of_aeval_ne_zero {σ α : Type*}
    {μ : α → AlgStruct ℂ 4} {I : Set α}
    (P : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial σ ℂ) {δ : MvPolynomial σ ℂ} (hδ : δ ≠ 0)
    (hopen : ∀ x : σ → ℂ, MvPolynomial.aeval x δ ≠ 0 →
      polyFamily P x ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ I))
    (x : σ → ℂ) :
    polyFamily P x ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ I) := by
  let Z := MvPolynomial.zariskiClosure ℂ (orbitUnion μ I)
  have hsub_open : orbitUnion (polyFamily P) {y : σ → ℂ | MvPolynomial.aeval y δ ≠ 0} ⊆ Z := by
    intro c hc
    rcases mem_orbitUnion_iff.mp hc with ⟨y, hy, g, rfl⟩
    exact conjAction_mem_zariskiClosure_orbitUnion g (hopen y hy)
  have hcl_mono : MvPolynomial.zariskiClosure ℂ
      (orbitUnion (polyFamily P) {y : σ → ℂ | MvPolynomial.aeval y δ ≠ 0}) ⊆ Z := by
    have h1 := (MvPolynomial.zariskiClosure ℂ).monotone hsub_open
    rwa [(MvPolynomial.zariskiClosure ℂ).idempotent] at h1
  rw [zariskiClosure_orbitUnion_polyFamily_aeval_ne_zero P hδ] at hcl_mono
  exact hcl_mono ((MvPolynomial.zariskiClosure ℂ).le_closure _
    (mem_orbitUnion_iff.mpr ⟨x, Set.mem_univ x, 1, conjAction_one _⟩))

/-- `Polynomial` degeneration helper: if `Filter.Tendsto` holds for `cₜ t` when `t → 0` (`t ≠ 0`)
on `N4_20` or `N4_22`, this wraps `familyDegeneratesTo_of_basisMul_tendsto`. -/
theorem mem_zariskiClosure_orbitUnion_of_basisMul_tendsto {μ : ℂ → AlgStruct ℂ 4}
    {c : AlgStruct ℂ 4} (a : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (f : ℂ → ℂ)
    (hdet : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, (a t).det ≠ 0)
    (cₜ : ℂ → AlgStruct ℂ 4)
    (hmul : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, ∀ i j : Fin 4,
      (μ (f t)).toBilinMap (a t i) (a t j) = ∑ k, cₜ t (i, j, k) • a t k)
    (htend : ∀ i j k : Fin 4,
      Filter.Tendsto (fun t ↦ cₜ t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (c (i, j, k)))) :
    c ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ Set.univ) := by
  rw [← familyDegeneratesTo_def]
  exact familyDegeneratesTo_of_basisMul_tendsto
    (hvalid := by filter_upwards [hdet] with t ht; exact ⟨Set.mem_univ _, ht⟩)
    cₜ hmul htend

end ClosureHelpers

/-! ### 3. Branch A1 (`a1 ≠ 0, r = 0`) and Branch `F_M100` (`⊆ Cl(N4_22)`) -/

section BranchA1

private lemma tendsto_zero_nhdsWithin {g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 0) (h0 : g 0 = L) :
    Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds L) :=
  (h0 ▸ hg.tendsto).mono_left nhdsWithin_le_nhds

private lemma eventually_ne_zero_of_continuousAt {g : ℂ → ℂ}
    (hg : ContinuousAt g 0) (hne : g 0 ≠ 0) :
    ∀ᶠ t in nhdsWithin 0 {0}ᶜ, g t ≠ 0 :=
  (hg.eventually_ne hne).filter_mono nhdsWithin_le_nhds

private lemma branchA1_open_iso_N4_22 {a1 a2 a3 b2 b3 c3 p1 p2 : ℂ}
    (ha1 : a1 ≠ 0) (hb2 : b2 ≠ 0) (hp12 : p1 + p2 ≠ 0) (hp2 : p2 ≠ 0) (hpne : p1 ≠ p2) :
    let c2 : ℂ := 2 * b2 * p2 / (p1 + p2)
    let d3 : ℂ := b2 * p2 / a1
    let lam : ℂ := 2 * p2 / (p1 + p2)
    Isomorphic (UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 0 d3 p1 p2 0 0 0) (N4_22 lam) := by
  intro c2 d3 lam
  set s : ℂ := (p1 + p2) / 2
  have hs : s ≠ 0 := div_ne_zero hp12 (by norm_num)
  have hlam0 : lam ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hp2) hp12
  have hlam1 : lam ≠ 1 := by
    intro h
    have heq : 2 * p2 = p1 + p2 := (div_eq_one_iff_eq hp12).mp h
    exact hpne (by linear_combination -heq)
  have hlam1' : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hp1_eq : p1 = (2 - lam) * s := by dsimp [lam, s]; field_simp [hp12]; ring
  have hp2_eq : p2 = lam * s := by dsimp [lam, s]; field_simp [hp12]
  have hc2_eq : c2 = lam * b2 := by dsimp [c2, lam]; ring
  have hd3_eq : d3 = b2 * lam * s / a1 := by dsimp [d3, lam, s]; field_simp [hp12]
  let x : ℂ := (a1 * b3 * lam - a1 * c3 - a2 * lam ^ 2 * s + a2 * lam * s) /
    (b2 * lam ^ 2 * s * (lam - 1))
  let c := UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 0 d3 p1 p2 0 0 0
  let v0 : Fin 4 → ℂ := ![1, x, 0, 0]
  let v1 : Fin 4 → ℂ := c.toBilinMap v0 v0
  let v2 : Fin 4 → ℂ := c.toBilinMap v0 v1
  let v3 : Fin 4 → ℂ := lam⁻¹ • c.toBilinMap v1 v1
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![v0, v1, v2, v3]
  have hmul_c (u w : Fin 4 → ℂ) :
      c.toBilinMap u w =
        ![0, a1 * u 0 * w 0,
          a2 * u 0 * w 0 + b2 * u 0 * w 1 + c2 * u 1 * w 0,
          a3 * u 0 * w 0 + b3 * u 0 * w 1 + c3 * u 1 * w 0 + d3 * u 1 * w 1 +
            p1 * u 0 * w 2 + p2 * u 2 * w 0] := by
    ext k
    rw [AlgStruct.toBilinMap_apply]
    simp only [Fin.sum_univ_four, c, UpperTriNovikov_apply]
    fin_cases k <;> simp <;> ring
  have hv1_eq : v1 = ![0, a1, a2 + (b2 + c2) * x,
      a3 + (b3 + c3) * x + d3 * x ^ 2] := by
    dsimp [v1]; rw [hmul_c]
    ext k; fin_cases k <;> simp [v0] <;> ring
  have hv2_eq : v2 = ![0, 0, a1 * b2,
      a1 * b3 + p1 * (a2 + (b2 + c2) * x) + a1 * d3 * x] := by
    dsimp [v2]; rw [hmul_c, hv1_eq]
    ext k; fin_cases k <;> simp [v0] <;> ring
  have hv3_eq : v3 = ![0, 0, 0, a1 * b2 * s] := by
    dsimp [v3]; rw [hmul_c, hv1_eq]
    ext k; fin_cases k <;> simp [hd3_eq]
    field_simp [ha1, hlam0]
  have hdet : M.det ≠ 0 := by
    have hdet_val : M.det = a1 ^ 3 * b2 ^ 2 * s := by
      rw [Matrix.det_fin_four]
      simp [M, v0, hv1_eq, hv2_eq, hv3_eq]
      ring
    rw [hdet_val]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ha1) (pow_ne_zero 2 hb2)) hs
  refine isomorphic_of_rows_mul hdet fun i j ↦ ?_
  have hm00 : c.toBilinMap v0 v0 = v1 := rfl
  have hm01 : c.toBilinMap v0 v1 = v2 := rfl
  have hm02 : c.toBilinMap v0 v2 = (2 - lam) • v3 := by
    rw [hmul_c, hv2_eq, hv3_eq, hp1_eq]
    ext k; fin_cases k <;> dsimp [v0] <;> simp
    ring
  have hm03 : c.toBilinMap v0 v3 = 0 := by
    rw [hmul_c, hv3_eq]
    ext k; fin_cases k <;> dsimp [v0] <;> simp
  have hm10 : c.toBilinMap v1 v0 = lam • v2 := by
    rw [hmul_c, hv1_eq, hv2_eq, hc2_eq, hp2_eq, hd3_eq, hp1_eq]
    ext k; fin_cases k <;> dsimp [v0] <;> simp
    · ring
    · dsimp [x]; field_simp [ha1, hb2, hlam0, hs, hlam1']; ring
  have hm11 : c.toBilinMap v1 v1 = lam • v3 := by
    rw [hmul_c, hv1_eq, hv3_eq, hc2_eq, hd3_eq]
    ext k; fin_cases k <;> dsimp [v0] <;> simp
    field_simp [ha1, hlam0]
  have hm12 : c.toBilinMap v1 v2 = 0 := by
    rw [hmul_c, hv1_eq, hv2_eq]; ext k; fin_cases k <;> simp
  have hm13 : c.toBilinMap v1 v3 = 0 := by
    rw [hmul_c, hv1_eq, hv3_eq]; ext k; fin_cases k <;> simp
  have hm20 : c.toBilinMap v2 v0 = lam • v3 := by
    rw [hmul_c, hv2_eq, hv3_eq, hp2_eq]
    ext k; fin_cases k <;> dsimp [v0] <;> simp
    ring
  have hm21 : c.toBilinMap v2 v1 = 0 := by
    rw [hmul_c, hv2_eq, hv1_eq]; ext k; fin_cases k <;> simp
  have hm22 : c.toBilinMap v2 v2 = 0 := by
    rw [hmul_c, hv2_eq]; ext k; fin_cases k <;> simp
  have hm23 : c.toBilinMap v2 v3 = 0 := by
    rw [hmul_c, hv2_eq, hv3_eq]; ext k; fin_cases k <;> simp
  have hm30 : c.toBilinMap v3 v0 = 0 := by
    rw [hmul_c, hv3_eq]; ext k; fin_cases k <;> dsimp [v0] <;> simp
  have hm31 : c.toBilinMap v3 v1 = 0 := by
    rw [hmul_c, hv3_eq, hv1_eq]; ext k; fin_cases k <;> simp
  have hm32 : c.toBilinMap v3 v2 = 0 := by
    rw [hmul_c, hv3_eq, hv2_eq]; ext k; fin_cases k <;> simp
  have hm33 : c.toBilinMap v3 v3 = 0 := by
    rw [hmul_c, hv3_eq]; ext k; fin_cases k <;> simp
  have hM0 : M 0 = v0 := rfl
  have hM1 : M 1 = v1 := rfl
  have hM2 : M 2 = v2 := rfl
  have hM3 : M 3 = v3 := rfl
  change c.toBilinMap (M i) (M j) = ∑ k, N4_22 lam (i, j, k) • M k
  have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
  · rw [Fin.sum_univ_four, hM0]; simpa [hM1] using hm00
  · rw [Fin.sum_univ_four, hM0, hM1]; simpa [hM2] using hm01
  · rw [Fin.sum_univ_four, hM0, hM2]; simpa [hM3] using hm02
  · rw [Fin.sum_univ_four, hM0, hM3]; simpa using hm03
  · rw [Fin.sum_univ_four, hM1, hM0]; simpa [hM2] using hm10
  · rw [Fin.sum_univ_four, hM1]; simpa [hM3] using hm11
  · rw [Fin.sum_univ_four, hM1, hM2]; simpa using hm12
  · rw [Fin.sum_univ_four, hM1, hM3]; simpa using hm13
  · rw [Fin.sum_univ_four, hM2, hM0]; simpa [hM3] using hm20
  · rw [Fin.sum_univ_four, hM2, hM1]; simpa using hm21
  · rw [Fin.sum_univ_four, hM2]; simpa using hm22
  · rw [Fin.sum_univ_four, hM2, hM3]; simpa using hm23
  · rw [Fin.sum_univ_four, hM3, hM0]; simpa using hm30
  · rw [Fin.sum_univ_four, hM3, hM1]; simpa using hm31
  · rw [Fin.sum_univ_four, hM3, hM2]; simpa using hm32
  · rw [Fin.sum_univ_four, hM3]; simpa using hm33

private lemma branchA1_open_mem {a1 a2 a3 b2 b3 c3 p1 p2 : ℂ}
    (ha1 : a1 ≠ 0) (hb2 : b2 ≠ 0) (hp12 : p1 + p2 ≠ 0) (hp2 : p2 ≠ 0) (hpne : p1 ≠ p2) :
    UpperTriNovikov a1 a2 a3 b2 b3 (2 * b2 * p2 / (p1 + p2)) c3 0 (b2 * p2 / a1) p1 p2 0 0 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) :=
  mem_zariskiClosure_orbitUnion_of_isomorphic_mem
    (branchA1_open_iso_N4_22 ha1 hb2 hp12 hp2 hpne)
    (mem_orbitUnion_iff.mpr ⟨_, Set.mem_univ _, 1, conjAction_one _⟩)

/-- Every algebra in Branch A1 (`a1 ≠ 0 ∧ r = 0`) lies in
`zariskiClosure ℂ (orbitUnion N4_22 Set.univ)`. -/
theorem branchA1_mem_zariskiClosure_N4_22 {a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 : ℂ}
    (ha1 : a1 ≠ 0)
    (hrel : UpperTriNovikovRel a1 a2 b2 c2 d2 d3 p1 p2 q1 q2 0) :
    UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  rw [UpperTriNovikovRel_def] at hrel
  rcases hrel with ⟨hd2_mul, _, _, _, hq1_mul, hq2_mul, _, hd3_eq, _, hc2_eq⟩
  have hd2 : d2 = 0 := (mul_eq_zero.mp hd2_mul).resolve_left ha1
  have hq1 : q1 = 0 := (mul_eq_zero.mp (by simpa using hq1_mul)).resolve_left ha1
  have hq2 : q2 = 0 := (mul_eq_zero.mp (by simpa using hq2_mul)).resolve_left ha1
  subst hd2 hq1 hq2
  simp only [mul_zero, add_zero] at hd3_eq hc2_eq
  have hd3 : d3 = b2 * p2 / a1 := (eq_div_iff ha1).mpr (by linear_combination hd3_eq)
  have hc2p : 2 * b2 * p2 = c2 * (p1 + p2) := by
    linear_combination hc2_eq - hd3_eq
  by_cases hp12 : p1 + p2 ≠ 0
  · let f : ℂ → AlgStruct ℂ 4 := fun t ↦
      UpperTriNovikov a1 a2 a3 (b2 + t) b3
        (2 * (b2 + t) * (p2 + t) / (p1 + p2 + 3 * t)) c3 0
        ((b2 + t) * (p2 + t) / a1) (p1 + 2 * t) (p2 + t) 0 0 0
    refine mem_zariskiClosure_of_tendsto_closure (f := f) ?_ ?_
    · have hb_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, b2 + t ≠ 0 := by
        by_cases hb : b2 = 0
        · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [hb] using ht
        · exact eventually_ne_zero_of_continuousAt (continuousAt_const.add continuousAt_id)
            (by simpa using hb)
      have hp2_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, p2 + t ≠ 0 := by
        by_cases hp2 : p2 = 0
        · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [hp2] using ht
        · exact eventually_ne_zero_of_continuousAt (continuousAt_const.add continuousAt_id)
            (by simpa using hp2)
      have hp12_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, (p1 + 2 * t) + (p2 + t) ≠ 0 :=
        eventually_ne_zero_of_continuousAt
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
            (continuousAt_const.add continuousAt_id))
          (by simpa using hp12)
      have hpne_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, p1 + 2 * t ≠ p2 + t := by
        by_cases hpne : p1 - p2 = 0
        · filter_upwards [self_mem_nhdsWithin] with t ht heq
          exact ht (Set.mem_singleton_iff.mpr (by linear_combination heq - hpne))
        · filter_upwards [eventually_ne_zero_of_continuousAt
            ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sub
              (continuousAt_const.add continuousAt_id)) (by simpa using hpne)] with t ht heq
          exact ht (sub_eq_zero.mpr heq)
      filter_upwards [hb_ev, hp2_ev, hp12_ev, hpne_ev] with t hbt hp2t hp12t hpnet
      have hden : p1 + p2 + 3 * t = (p1 + 2 * t) + (p2 + t) := by ring
      simpa only [f, ← hden] using branchA1_open_mem ha1 hbt hp12t hp2t hpnet
    · intro p
      rcases p with ⟨i, j, k⟩
      have hc2_eq' : c2 = 2 * b2 * p2 / (p1 + p2) := (eq_div_iff hp12).mpr hc2p.symm
      have hc_tend : Filter.Tendsto
          (fun t ↦ 2 * (b2 + t) * (p2 + t) / (p1 + p2 + 3 * t))
          (nhdsWithin 0 {0}ᶜ) (nhds c2) :=
        tendsto_zero_nhdsWithin
          (((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
            (continuousAt_const.add continuousAt_id)).div
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simpa using hp12))
          (by rw [hc2_eq']; simp)
      have hd3_tend : Filter.Tendsto (fun t ↦ (b2 + t) * (p2 + t) / a1)
          (nhdsWithin 0 {0}ᶜ) (nhds d3) :=
        tendsto_zero_nhdsWithin
          (((continuousAt_const.add continuousAt_id).mul
            (continuousAt_const.add continuousAt_id)).div_const a1)
          (by rw [hd3]; simp)
      have hb_tend : Filter.Tendsto (fun t : ℂ ↦ b2 + t) (nhdsWithin 0 {0}ᶜ) (nhds b2) :=
        tendsto_zero_nhdsWithin (continuousAt_const.add continuousAt_id) (by simp)
      have hp1_tend : Filter.Tendsto (fun t : ℂ ↦ p1 + 2 * t) (nhdsWithin 0 {0}ᶜ) (nhds p1) :=
        tendsto_zero_nhdsWithin
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp)
      have hp2_tend : Filter.Tendsto (fun t : ℂ ↦ p2 + t) (nhdsWithin 0 {0}ᶜ) (nhds p2) :=
        tendsto_zero_nhdsWithin (continuousAt_const.add continuousAt_id) (by simp)
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [f, UpperTriNovikov_apply]
      all_goals first | exact hb_tend | exact hc_tend | exact hd3_tend | exact hp1_tend |
        exact hp2_tend | exact tendsto_const_nhds
  · push Not at hp12
    by_cases hp2 : p2 ≠ 0
    · have hb2 : b2 = 0 := by
        rw [hp12, mul_zero] at hc2p
        rcases mul_eq_zero.mp hc2p with h2b | hp2z
        · exact (mul_eq_zero.mp h2b).resolve_left (by norm_num)
        · exact absurd hp2z hp2
      have hd3z : d3 = 0 := by rw [hd3, hb2, zero_mul, zero_div]
      subst hb2 hd3z
      let f : ℂ → AlgStruct ℂ 4 := fun t ↦
        UpperTriNovikov a1 a2 a3 ((c2 + t) * t / (2 * p2)) b3
          (c2 + t) c3 0 (((c2 + t) * t / (2 * p2)) * p2 / a1) (-p2 + t) p2 0 0 0
      refine mem_zariskiClosure_of_tendsto_closure (f := f) ?_ ?_
      · have hc2_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, c2 + t ≠ 0 := by
          by_cases hc20 : c2 = 0
          · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [hc20] using ht
          · exact eventually_ne_zero_of_continuousAt (continuousAt_const.add continuousAt_id)
              (by simpa using hc20)
        have hpne_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, -p2 + t ≠ p2 := by
          have hne0 : -p2 + (0 : ℂ) - p2 ≠ 0 := by
            intro h; apply hp2; linear_combination -h / 2
          filter_upwards [eventually_ne_zero_of_continuousAt
            ((continuousAt_const.add continuousAt_id).sub continuousAt_const) hne0] with t ht heq
          exact ht (sub_eq_zero.mpr heq)
        filter_upwards [self_mem_nhdsWithin, hc2_ev, hpne_ev] with t ht hct hpnet
        have hbt : (c2 + t) * t / (2 * p2) ≠ 0 :=
          div_ne_zero (mul_ne_zero hct ht) (mul_ne_zero (by norm_num) hp2)
        have hp12t : (-p2 + t) + p2 ≠ 0 := by simpa using ht
        have hc2_form : 2 * ((c2 + t) * t / (2 * p2)) * p2 / ((-p2 + t) + p2) = c2 + t := by
          field_simp [hp2, ht]; ring
        have hmem := branchA1_open_mem (a2 := a2) (a3 := a3) (b3 := b3) (c3 := c3)
          ha1 hbt hp12t hp2 hpnet
        rwa [hc2_form] at hmem
      · intro p
        rcases p with ⟨i, j, k⟩
        have hp1_eq : p1 = -p2 := eq_neg_of_add_eq_zero_left hp12
        have hb_tend : Filter.Tendsto (fun t ↦ (c2 + t) * t / (2 * p2))
            (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
          tendsto_zero_nhdsWithin
            (((continuousAt_const.add continuousAt_id).mul continuousAt_id).div_const _) (by simp)
        have hd3_tend : Filter.Tendsto (fun t ↦ ((c2 + t) * t / (2 * p2)) * p2 / a1)
            (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
          tendsto_zero_nhdsWithin
            ((((continuousAt_const.add continuousAt_id).mul continuousAt_id).div_const _).mul_const
              _ |>.div_const _) (by simp)
        have hc_tend : Filter.Tendsto (fun t : ℂ ↦ c2 + t) (nhdsWithin 0 {0}ᶜ) (nhds c2) :=
          tendsto_zero_nhdsWithin (continuousAt_const.add continuousAt_id) (by simp)
        have hp1_tend : Filter.Tendsto (fun t : ℂ ↦ -p2 + t) (nhdsWithin 0 {0}ᶜ) (nhds p1) := by
          rw [hp1_eq]
          exact tendsto_zero_nhdsWithin (continuousAt_const.add continuousAt_id) (by simp)
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp only [f, UpperTriNovikov_apply]
        all_goals first | exact hb_tend | exact hc_tend | exact hd3_tend | exact hp1_tend |
          exact tendsto_const_nhds
    · push Not at hp2
      have hp1z : p1 = 0 := by linear_combination hp12 - hp2
      have hd3z : d3 = 0 := by rw [hd3, hp2, mul_zero, zero_div]
      subst hp1z hp2 hd3z
      let f : ℂ → AlgStruct ℂ 4 := fun t ↦
        UpperTriNovikov a1 a2 a3 (b2 + t) b3
          (c2 + 2 * t) c3 0 ((b2 + t) * ((c2 + 2 * t) * t ^ 2) / a1)
          ((2 * (b2 + t) - (c2 + 2 * t)) * t ^ 2) ((c2 + 2 * t) * t ^ 2) 0 0 0
      refine mem_zariskiClosure_of_tendsto_closure (f := f) ?_ ?_
      · have hb_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, b2 + t ≠ 0 := by
          by_cases hb : b2 = 0
          · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [hb] using ht
          · exact eventually_ne_zero_of_continuousAt (continuousAt_const.add continuousAt_id)
              (by simpa using hb)
        have hc_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, c2 + 2 * t ≠ 0 := by
          by_cases hc : c2 = 0
          · filter_upwards [self_mem_nhdsWithin] with t ht h
            exact ht (Set.mem_singleton_iff.mpr (by linear_combination (h - hc) / 2))
          · exact eventually_ne_zero_of_continuousAt
              (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
              (by simpa using hc)
        have hbc_ev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, (b2 + t) - (c2 + 2 * t) ≠ 0 := by
          by_cases hbc : b2 - c2 = 0
          · filter_upwards [self_mem_nhdsWithin] with t ht h
            exact ht (Set.mem_singleton_iff.mpr (by linear_combination hbc - h))
          · exact eventually_ne_zero_of_continuousAt
              ((continuousAt_const.add continuousAt_id).sub
                (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
              (by simpa using hbc)
        filter_upwards [self_mem_nhdsWithin, hb_ev, hc_ev, hbc_ev] with t ht hbt hct hbct
        have ht0 : t ≠ 0 := ht
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
        have hp2t : (c2 + 2 * t) * t ^ 2 ≠ 0 := mul_ne_zero hct ht2
        have hden : (2 * (b2 + t) - (c2 + 2 * t)) * t ^ 2 + (c2 + 2 * t) * t ^ 2 =
            2 * (b2 + t) * t ^ 2 := by ring
        have hp12t : (2 * (b2 + t) - (c2 + 2 * t)) * t ^ 2 + (c2 + 2 * t) * t ^ 2 ≠ 0 := by
          rw [hden]; exact mul_ne_zero (mul_ne_zero (by norm_num) hbt) ht2
        have hpnet : (2 * (b2 + t) - (c2 + 2 * t)) * t ^ 2 ≠ (c2 + 2 * t) * t ^ 2 := by
          intro heq; apply hbct
          have heq2 : 2 * ((b2 + t) - (c2 + 2 * t)) * t ^ 2 = 0 := by linear_combination heq
          rcases mul_eq_zero.mp heq2 with h2b | ht2z
          · exact (mul_eq_zero.mp h2b).resolve_left (by norm_num)
          · exact absurd ht2z ht2
        have hc2_form : 2 * (b2 + t) * ((c2 + 2 * t) * t ^ 2) /
            ((2 * (b2 + t) - (c2 + 2 * t)) * t ^ 2 + (c2 + 2 * t) * t ^ 2) = c2 + 2 * t := by
          rw [hden]; field_simp [hbt, ht0]
        have hmem := branchA1_open_mem (a2 := a2) (a3 := a3) (b3 := b3) (c3 := c3)
          ha1 hbt hp12t hp2t hpnet
        rwa [hc2_form] at hmem
      · intro p
        rcases p with ⟨i, j, k⟩
        have hb_tend : Filter.Tendsto (fun t : ℂ ↦ b2 + t) (nhdsWithin 0 {0}ᶜ) (nhds b2) :=
          tendsto_zero_nhdsWithin (continuousAt_const.add continuousAt_id) (by simp)
        have hc_tend : Filter.Tendsto (fun t : ℂ ↦ c2 + 2 * t) (nhdsWithin 0 {0}ᶜ) (nhds c2) :=
          tendsto_zero_nhdsWithin
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp)
        have hd3_tend : Filter.Tendsto
            (fun t : ℂ ↦ (b2 + t) * ((c2 + 2 * t) * t ^ 2) / a1)
            (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
          tendsto_zero_nhdsWithin
            (((continuousAt_const.add continuousAt_id).mul
              ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
                (continuousAt_id.pow 2))).div_const _) (by simp)
        have hp1_tend : Filter.Tendsto
            (fun t : ℂ ↦ (2 * (b2 + t) - (c2 + 2 * t)) * t ^ 2)
            (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
          tendsto_zero_nhdsWithin
            (((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sub
              (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).mul
              (continuousAt_id.pow 2)) (by simp)
        have hp2_tend : Filter.Tendsto (fun t : ℂ ↦ (c2 + 2 * t) * t ^ 2)
            (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
          tendsto_zero_nhdsWithin
            ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
              (continuousAt_id.pow 2)) (by simp)
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp only [f, UpperTriNovikov_apply]
        all_goals first | exact hb_tend | exact hc_tend | exact hd3_tend | exact hp1_tend |
          exact hp2_tend | exact tendsto_const_nhds

private noncomputable def familyFM100Poly :
    (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 7) ℂ :=
  mkAlgStruct (MvPolynomial (Fin 7) ℂ) 4
    [(0, 0, 2, MvPolynomial.X 0), (0, 0, 3, MvPolynomial.X 1),
      (0, 1, 3, MvPolynomial.X 2), (1, 0, 3, MvPolynomial.X 3),
      (1, 1, 3, MvPolynomial.X 4), (0, 2, 3, MvPolynomial.X 5),
      (2, 0, 3, MvPolynomial.X 6)]

private lemma polyFamily_familyFM100Poly (x : Fin 7 → ℂ) :
    polyFamily familyFM100Poly x =
      UpperTriNovikov 0 (x 0) (x 1) 0 (x 2) 0 (x 3) 0 (x 4) (x 5) (x 6) 0 0 0 := by
  ext ⟨i, j, k⟩
  rw [polyFamily_apply, familyFM100Poly, mkAlgStruct_apply, UpperTriNovikov_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Every algebra in Branch `F_M100` (`a1 = b2 = c2 = d2 = q1 = q2 = r = 0`) lies in
`zariskiClosure ℂ (orbitUnion N4_22 Set.univ)`. -/
theorem branchFM100_mem_zariskiClosure_N4_22 (a2 a3 b3 c3 d3 p1 p2 : ℂ) :
    UpperTriNovikov 0 a2 a3 0 b3 0 c3 0 d3 p1 p2 0 0 0 ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) := by
  let δ : MvPolynomial (Fin 7) ℂ := MvPolynomial.X 6 * (MvPolynomial.X 5 + MvPolynomial.X 6)
  have hδ : δ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.aeval (fun i : Fin 7 ↦ if i = 6 then (1 : ℂ) else 0)) h0
    simp [δ] at hev
  let x : Fin 7 → ℂ := ![a2, a3, b3, c3, d3, p1, p2]
  have hx : UpperTriNovikov 0 a2 a3 0 b3 0 c3 0 d3 p1 p2 0 0 0 = polyFamily familyFM100Poly x := by
    rw [polyFamily_familyFM100Poly]; rfl
  rw [hx]
  refine polyFamily_mem_zariskiClosure_of_aeval_ne_zero familyFM100Poly hδ (fun y hy ↦ ?_) x
  rw [polyFamily_familyFM100Poly]
  have hy' : y 6 ≠ 0 ∧ y 5 + y 6 ≠ 0 := by
    simpa [δ, mul_eq_zero] using hy
  rcases hy' with ⟨hp2, hp12⟩
  let f : ℂ → AlgStruct ℂ 4 := fun t ↦
    UpperTriNovikov t (y 0) (y 1) (y 4 * t / y 6) (y 2)
      (2 * y 4 * t / (y 5 + y 6)) (y 3) 0 (y 4) (y 5) (y 6) 0 0 0
  refine mem_zariskiClosure_of_tendsto_closure (f := f) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine branchA1_mem_zariskiClosure_N4_22 ht ?_
    rw [UpperTriNovikovRel_def]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, ?_, by ring, ?_⟩
    · field_simp [hp2]; ring
    · field_simp [hp2, hp12]; ring
  · intro p
    rcases p with ⟨i, j, k⟩
    have hbt : Filter.Tendsto (fun t : ℂ ↦ y 4 * t / y 6) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_zero_nhdsWithin ((continuousAt_const.mul continuousAt_id).div_const _) (by simp)
    have hct : Filter.Tendsto (fun t : ℂ ↦ 2 * y 4 * t / (y 5 + y 6))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_zero_nhdsWithin ((continuousAt_const.mul continuousAt_id).div_const _) (by simp)
    have hat : Filter.Tendsto (fun t : ℂ ↦ t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_zero_nhdsWithin continuousAt_id rfl
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [f, UpperTriNovikov_apply]
    all_goals first | exact hat | exact hbt | exact hct | exact tendsto_const_nhds

end BranchA1

/-! ### 4. Branch A2 (`a1 ≠ 0, r ≠ 0`, `⊆ Cl(N4_20)`) -/

section BranchA2

private lemma branchA2_reduce_a2_zero {a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r : ℂ}
    (ha1 : a1 ≠ 0) (hr : r ≠ 0)
    (hrel : UpperTriNovikovRel a1 a2 b2 c2 d2 d3 p1 p2 q1 q2 r) :
    Isomorphic (UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r)
      (UpperTriNovikov a1 0 a3 0 (b3 + a2 * p1 / a1) 0 (c3 + a2 * p2 / a1) 0 0 p1 p2 0 0 r) := by
  rw [UpperTriNovikovRel_def] at hrel
  rcases hrel with ⟨hd2m, hb2m, hc2m, _, hq1m, hq2m, _, hd3m, _, _⟩
  have hb2 : b2 = 0 := (mul_eq_zero.mp hb2m).resolve_right hr
  have hc2 : c2 = 0 := (mul_eq_zero.mp hc2m).resolve_right hr
  have hd2 : d2 = 0 := (mul_eq_zero.mp hd2m).resolve_left ha1
  have hq1 : q1 = -(a2 * r) / a1 := (eq_div_iff ha1).mpr (by linear_combination hq1m)
  have hq2 : q2 = -(a2 * r) / a1 := (eq_div_iff ha1).mpr (by linear_combination hq2m)
  have hd3 : d3 = a2 ^ 2 * r / a1 ^ 2 := by
    have heq : a1 * d3 + a2 * (-(a2 * r) / a1) = 0 := by
      rw [← hq2]; linear_combination hd3m + hb2 * p2
    field_simp [ha1] at heq ⊢
    linear_combination heq
  let c := UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r
  let d := UpperTriNovikov a1 0 a3 0 (b3 + a2 * p1 / a1) 0 (c3 + a2 * p2 / a1) 0 0 p1 p2 0 0 r
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, a2 / a1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  have hdet : M.det ≠ 0 := by
    have hdet1 : M.det = 1 := by
      rw [Matrix.det_fin_four]
      simp [M]
    rw [hdet1]
    exact one_ne_zero
  refine isomorphic_of_rows_mul hdet fun i j ↦ ?_
  have hmul_c (u w : Fin 4 → ℂ) :
      c.toBilinMap u w =
        ![0, a1 * u 0 * w 0,
          a2 * u 0 * w 0,
          a3 * u 0 * w 0 + b3 * u 0 * w 1 + c3 * u 1 * w 0 + (a2 ^ 2 * r / a1 ^ 2) * u 1 * w 1 +
            p1 * u 0 * w 2 + p2 * u 2 * w 0 - (a2 * r / a1) * u 1 * w 2 -
            (a2 * r / a1) * u 2 * w 1 + r * u 2 * w 2] := by
    ext k
    rw [AlgStruct.toBilinMap_apply]
    simp only [Fin.sum_univ_four, c, UpperTriNovikov_apply]
    fin_cases k <;> simp [hb2, hc2, hd2, hq1, hq2, hd3] <;> ring
  have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
    rw [Fin.sum_univ_four, hmul_c] <;> dsimp [M, d] <;> ext k <;> fin_cases k <;> simp <;>
    field_simp [ha1] <;> ring

private lemma branchA2_norm_degen_N4_20 {b1 a3 p1 p2 h3 : ℂ}
    (hb1 : b1 ≠ 0) (hb1_half : 2 * b1 + 1 ≠ 0) (hh3 : h3 ≠ 0) :
    UpperTriNovikov 1 0 a3 0 (b1 * (b1 + 1)) 0 (-b1 ^ 2) 0 0 p1 p2 0 0 (h3 ^ 2) ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) := by
  let alp : ℂ := b1 * (b1 + 1)
  let g2 : ℂ := (b1 * p1 + (b1 + 1) * p2) / ((2 * b1 + 1) * h3)
  let f2 : ℂ := -p2 / b1
  let a : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s ↦
    Matrix.of ![
      ![s ^ 2, b1 * s ^ 2 + g2 * s ^ 3, 0, 0],
      ![0, 0, b1 * s ^ 4 + g2 * s ^ 5,
        b1 * (2 * b1 + 1) * s ^ 4 + 2 * b1 * g2 * s ^ 5 + (g2 ^ 2 - a3) * s ^ 6],
      ![0, h3 * s ^ 3, h3 * s ^ 3 + f2 * s ^ 4, 0],
      ![0, 0, 0, s ^ 6]]
  let d := UpperTriNovikov 1 0 a3 0 (b1 * (b1 + 1)) 0 (-b1 ^ 2) 0 0 p1 p2 0 0 (h3 ^ 2)
  let c01_3 (s : ℂ) : ℂ := b1 * (b1 + 1) + g2 * (2 * b1 + 1) * s + g2 ^ 2 * s ^ 2
  let c10_3 (s : ℂ) : ℂ := -b1 ^ 2 - 2 * b1 * g2 * s - g2 ^ 2 * s ^ 2
  let c02_1 (s : ℂ) : ℂ := h3 * s / (b1 + g2 * s)
  let c02_3 (s : ℂ) : ℂ :=
    b1 * f2 + f2 + 2 * g2 * h3 + g2 * f2 * s + (h3 / (b1 + g2 * s)) * (g2 - (g2 ^ 2 - a3) * s)
  let c20_3 (s : ℂ) : ℂ := p2 - g2 * f2 * s
  let c12_3 (s : ℂ) : ℂ := -(b1 * h3 * s + g2 * h3 * s ^ 2)
  let c21_3 (s : ℂ) : ℂ := b1 * h3 * s + g2 * h3 * s ^ 2
  let c_curve : ℂ → AlgStruct ℂ 4 := fun s ijk ↦
    if ijk = (0, 1, 3) then c01_3 s
    else if ijk = (1, 0, 3) then c10_3 s
    else if ijk = (0, 2, 1) then c02_1 s
    else if ijk = (0, 2, 3) then c02_3 s
    else if ijk = (2, 0, 3) then c20_3 s
    else if ijk = (1, 2, 3) then c12_3 s
    else if ijk = (2, 1, 3) then c21_3 s
    else d ijk
  have hc01_3_tend : Filter.Tendsto c01_3 (nhdsWithin 0 {0}ᶜ) (nhds (b1 * (b1 + 1))) :=
    tendsto_zero_nhdsWithin
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
        (continuousAt_const.mul (continuousAt_id.pow 2))) (by simp [c01_3])
  have hc10_3_tend : Filter.Tendsto c10_3 (nhdsWithin 0 {0}ᶜ) (nhds (-b1 ^ 2)) :=
    tendsto_zero_nhdsWithin
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub
        (continuousAt_const.mul (continuousAt_id.pow 2))) (by simp [c10_3])
  have hc02_1_tend : Filter.Tendsto c02_1 (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_zero_nhdsWithin
      ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simpa using hb1))
      (by simp [c02_1])
  have hc02_3_tend : Filter.Tendsto c02_3 (nhdsWithin 0 {0}ᶜ) (nhds p1) := by
    have hcont : ContinuousAt c02_3 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
        ((continuousAt_const.div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by simpa using hb1)).mul
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
    have hval0 : c02_3 0 = p1 := by
      have hg2 : (2 * b1 + 1) * h3 * g2 = b1 * p1 + (b1 + 1) * p2 :=
        mul_div_cancel₀ _ (mul_ne_zero hb1_half hh3)
      have hf2 : b1 * f2 = -p2 := mul_div_cancel₀ _ hb1
      have hdiv : b1 * (h3 * g2 / b1) = h3 * g2 := mul_div_cancel₀ _ hb1
      have hc0 : c02_3 0 = b1 * f2 + f2 + 2 * g2 * h3 + h3 * g2 / b1 := by
        dsimp [c02_3]; ring
      apply mul_left_cancel₀ (mul_ne_zero hb1 (mul_ne_zero hb1_half hh3))
      rw [hc0]
      linear_combination (2 * b1 + 1) * h3 * (b1 + 1) * hf2 + (2 * b1 + 1) * h3 * hg2 +
        (2 * b1 + 1) * h3 * hdiv
    exact tendsto_zero_nhdsWithin hcont hval0
  have hc20_3_tend : Filter.Tendsto c20_3 (nhdsWithin 0 {0}ᶜ) (nhds p2) :=
    tendsto_zero_nhdsWithin (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (by simp [c20_3])
  have hc12_3_tend : Filter.Tendsto c12_3 (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_zero_nhdsWithin
      (((continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (continuousAt_id.pow 2))).neg) (by simp [c12_3])
  have hc21_3_tend : Filter.Tendsto c21_3 (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_zero_nhdsWithin
      ((continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (continuousAt_id.pow 2))) (by simp [c21_3])
  have hdet_formula (s : ℂ) :
      (a s).det = -(b1 * h3 * s ^ 15 + g2 * h3 * s ^ 16) := by
    rw [Matrix.det_fin_four]
    simp [a]
    ring
  have hdet_ev : ∀ᶠ s in nhdsWithin (0 : ℂ) {0}ᶜ, (a s).det ≠ 0 := by
    have hlin := eventually_ne_zero_of_continuousAt
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by simpa using mul_ne_zero hb1 hh3 : b1 * h3 + g2 * h3 * 0 ≠ 0)
    filter_upwards [self_mem_nhdsWithin, hlin] with s hs hnz
    rw [hdet_formula]
    intro heq
    have hfac : s ^ 15 * (b1 * h3 + g2 * h3 * s) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with hs15 | hnz2
    · exact pow_ne_zero 15 hs hs15
    · exact hnz hnz2
  have hb_nz_ev : ∀ᶠ s in nhdsWithin (0 : ℂ) {0}ᶜ, b1 + g2 * s ≠ 0 :=
    eventually_ne_zero_of_continuousAt
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simpa using hb1)
  have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  refine mem_zariskiClosure_orbitUnion_of_basisMul_tendsto a (fun _ ↦ alp) hdet_ev c_curve ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hb_nz_ev] with s _ hbz i j
    have hmul_N (u w : Fin 4 → ℂ) :
        (N4_20 alp).toBilinMap u w =
          ![0, 0, u 0 * w 1,
            alp * u 0 * w 0 + u 0 * w 2 + u 1 * w 1 + u 1 * w 2 - u 2 * w 1] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, N4_20_apply]
      fin_cases k <;> simp; ring
    have hbz' : s * g2 + b1 ≠ 0 := fun h ↦ hbz (by linear_combination h)
    have hinv : (s * g2 + b1) * (s * g2 + b1)⁻¹ = 1 := mul_inv_cancel₀ hbz'
    by_cases hij : i = 0 ∧ j = 2
    · rcases hij with ⟨rfl, rfl⟩
      rw [Fin.sum_univ_four, hmul_N]
      ext k
      fin_cases k
      · dsimp [a, c_curve, d]; simp
      · dsimp [a, c_curve, d]; simp
      · dsimp [a, c_curve, d, c02_1]; simp; field_simp; linear_combination -s ^ 5 * hinv
      · dsimp [a, c_curve, d, c02_1, c02_3, f2]; simp; field_simp
        linear_combination -(s ^ 5 * h3 * b1 + 2 * s ^ 5 * h3 * b1 ^ 2) * hinv
    · rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd ⟨rfl, rfl⟩ hij
        | (rw [Fin.sum_univ_four, hmul_N]; ext k; fin_cases k <;>
            dsimp [a, c_curve, d, c01_3, c10_3, c20_3, c12_3, c21_3, alp, f2])
      all_goals simp
      all_goals field_simp
      all_goals ring
  · intro i j k
    have hc_const (h : (i, j, k) ≠ (0, 1, 3) ∧ (i, j, k) ≠ (1, 0, 3) ∧
        (i, j, k) ≠ (0, 2, 1) ∧ (i, j, k) ≠ (0, 2, 3) ∧ (i, j, k) ≠ (2, 0, 3) ∧
        (i, j, k) ≠ (1, 2, 3) ∧ (i, j, k) ≠ (2, 1, 3)) :
        Filter.Tendsto (fun s ↦ c_curve s (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (d (i, j, k))) := by
      have heq : (fun s ↦ c_curve s (i, j, k)) = fun _ ↦ d (i, j, k) := by
        funext s
        rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        simp only [c_curve, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
      rw [heq]
      exact tendsto_const_nhds
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
      rcases hfin k with rfl | rfl | rfl | rfl <;> try exact hc_const (by decide)
    · simpa [c_curve, d] using hc01_3_tend
    · simpa [c_curve, d] using hc02_1_tend
    · simpa [c_curve, d] using hc02_3_tend
    · simpa [c_curve, d] using hc10_3_tend
    · simpa [c_curve, d] using hc12_3_tend
    · simpa [c_curve, d] using hc20_3_tend
    · simpa [c_curve, d] using hc21_3_tend

private noncomputable def familyBranchA2Poly :
    (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 7) ℂ :=
  mkAlgStruct (MvPolynomial (Fin 7) ℂ) 4
    [(0, 0, 1, MvPolynomial.X 0), (0, 0, 3, MvPolynomial.X 1),
      (0, 1, 3, MvPolynomial.X 2), (1, 0, 3, MvPolynomial.X 3),
      (0, 2, 3, MvPolynomial.X 4), (2, 0, 3, MvPolynomial.X 5),
      (2, 2, 3, MvPolynomial.X 6)]

private lemma polyFamily_familyBranchA2Poly (x : Fin 7 → ℂ) :
    polyFamily familyBranchA2Poly x =
      UpperTriNovikov (x 0) 0 (x 1) 0 (x 2) 0 (x 3) 0 0 (x 4) (x 5) 0 0 (x 6) := by
  ext ⟨i, j, k⟩
  rw [polyFamily_apply, familyBranchA2Poly, mkAlgStruct_apply, UpperTriNovikov_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private lemma branchA2_reduced_mem_closure (a1 a3 b3 c3 p1 p2 r : ℂ) :
    UpperTriNovikov a1 0 a3 0 b3 0 c3 0 0 p1 p2 0 0 r ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) := by
  let δ : MvPolynomial (Fin 7) ℂ :=
    MvPolynomial.X 0 * MvPolynomial.X 3 * (MvPolynomial.X 2 + MvPolynomial.X 3) *
      (MvPolynomial.X 2 - MvPolynomial.X 3) * MvPolynomial.X 6
  have hδ : δ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.aeval (![1, 0, 2, 1, 0, 0, 1] : Fin 7 → ℂ)) h0
    simp [δ] at hev
    norm_num at hev
  let x : Fin 7 → ℂ := ![a1, a3, b3, c3, p1, p2, r]
  have hx : UpperTriNovikov a1 0 a3 0 b3 0 c3 0 0 p1 p2 0 0 r =
      polyFamily familyBranchA2Poly x := by
    rw [polyFamily_familyBranchA2Poly]; rfl
  rw [hx]
  refine polyFamily_mem_zariskiClosure_of_aeval_ne_zero familyBranchA2Poly hδ (fun y hy ↦ ?_) x
  rw [polyFamily_familyBranchA2Poly]
  have hy' : y 0 ≠ 0 ∧ y 3 ≠ 0 ∧ y 2 + y 3 ≠ 0 ∧ y 2 - y 3 ≠ 0 ∧ y 6 ≠ 0 := by
    simp only [δ, map_mul, map_add, map_sub, MvPolynomial.aeval_X] at hy
    exact ⟨fun h ↦ hy (by simp [h]), fun h ↦ hy (by simp [h]), fun h ↦ hy (by simp [h]),
      fun h ↦ hy (by simp [h]), fun h ↦ hy (by simp [h])⟩
  rcases hy' with ⟨ha1, hc3, hbc, hne, hr⟩
  let b1 : ℂ := -y 3 / (y 2 + y 3)
  have hb1 : b1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc3) hbc
  have hb1_half : 2 * b1 + 1 ≠ 0 := by
    have heq : 2 * b1 + 1 = (y 2 - y 3) / (y 2 + y 3) := by dsimp [b1]; field_simp [hbc]; ring
    rw [heq]
    exact div_ne_zero hne hbc
  let u3 : ℂ := -y 0 * (y 2 + y 3) ^ 2 / y 3
  have hu3 : u3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha1) (pow_ne_zero 2 hbc)) hc3
  obtain ⟨h3, hh3_sq⟩ := IsAlgClosed.exists_pow_nat_eq (y 6 / u3) (by omega : 0 < 2)
  have hh3 : h3 ≠ 0 := fun hz ↦ (div_ne_zero hr hu3) (by rw [← hh3_sq, hz]; norm_num)
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![1, 0, 0, 0], ![0, y 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, u3]]
  have hdet : M.det ≠ 0 := by
    have hdet1 : M.det = y 0 * u3 := by rw [Matrix.det_fin_four]; simp [M]
    rw [hdet1]
    exact mul_ne_zero ha1 hu3
  let target :=
    UpperTriNovikov 1 0 (y 1 / u3) 0 (b1 * (b1 + 1)) 0 (-b1 ^ 2) 0 0
      (y 4 / u3) (y 5 / u3) 0 0 (h3 ^ 2)
  have hiso : Isomorphic (UpperTriNovikov (y 0) 0 (y 1) 0 (y 2) 0 (y 3) 0 0 (y 4) (y 5) 0 0 (y 6))
      target := by
    refine isomorphic_of_rows_mul hdet fun i j ↦ ?_
    have hmul_y (u w : Fin 4 → ℂ) :
        (UpperTriNovikov (y 0) 0 (y 1) 0 (y 2) 0 (y 3) 0 0 (y 4) (y 5) 0 0 (y 6)).toBilinMap u w =
          ![0, y 0 * u 0 * w 0, 0,
            y 1 * u 0 * w 0 + y 2 * u 0 * w 1 + y 3 * u 1 * w 0 +
              y 4 * u 0 * w 2 + y 5 * u 2 * w 0 + y 6 * u 2 * w 2] := by
      ext k
      rw [AlgStruct.toBilinMap_apply]
      simp only [Fin.sum_univ_four, UpperTriNovikov_apply]
      fin_cases k <;> simp <;> ring
    have hb3_rel : b1 * (b1 + 1) * u3 = y 0 * y 2 := by
      dsimp [b1, u3]; field_simp [hc3, hbc]; ring
    have hc3_rel : (-b1 ^ 2) * u3 = y 0 * y 3 := by
      dsimp [b1, u3]; field_simp [hc3, hbc]
    have hr_rel : h3 ^ 2 * u3 = y 6 := by
      rw [hh3_sq]; exact div_mul_cancel₀ _ hu3
    have hfin (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    have hmul_rhs (i j : Fin 4) :
        ∑ k, target (i, j, k) • M k =
          ![0, if i = 0 ∧ j = 0 then y 0 else 0, 0,
            (if i = 0 ∧ j = 0 then y 1 / u3
             else if i = 0 ∧ j = 1 then b1 * (b1 + 1)
             else if i = 1 ∧ j = 0 then -b1 ^ 2
             else if i = 0 ∧ j = 2 then y 4 / u3
             else if i = 2 ∧ j = 0 then y 5 / u3
             else if i = 2 ∧ j = 2 then h3 ^ 2 else 0) * u3] := by
      rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        rw [Fin.sum_univ_four] <;> ext k <;> fin_cases k <;> dsimp [M, target] <;> simp
    have hLHS (i j : Fin 4) :
        (UpperTriNovikov (y 0) 0 (y 1) 0 (y 2) 0 (y 3) 0 0 (y 4) (y 5) 0 0 (y 6)).toBilinMap
          (M i) (M j) =
          ![0, if i = 0 ∧ j = 0 then y 0 else 0, 0,
            if i = 0 ∧ j = 0 then y 1
            else if i = 0 ∧ j = 1 then y 0 * y 2
            else if i = 1 ∧ j = 0 then y 0 * y 3
            else if i = 0 ∧ j = 2 then y 4
            else if i = 2 ∧ j = 0 then y 5
            else if i = 2 ∧ j = 2 then y 6 else 0] := by
      rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        rw [hmul_y] <;> ext k <;> fin_cases k <;> dsimp [M] <;> simp <;> ring
    rw [hmul_rhs, hLHS]
    refine congrArg (fun d' ↦ ![0, if i = 0 ∧ j = 0 then y 0 else 0, 0, d']) ?_
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, zero_mul]
    · exact (div_mul_cancel₀ _ hu3).symm
    · exact hb3_rel.symm
    · exact (div_mul_cancel₀ _ hu3).symm
    · linear_combination -hc3_rel
    · exact (div_mul_cancel₀ _ hu3).symm
    · exact hr_rel.symm
  exact mem_zariskiClosure_orbitUnion_of_isomorphic hiso
    (branchA2_norm_degen_N4_20 hb1 hb1_half hh3)

/-- Every algebra in Branch A2 (`a1 ≠ 0 ∧ r ≠ 0`) lies in
`zariskiClosure ℂ (orbitUnion N4_20 Set.univ)`. -/
theorem branchA2_mem_zariskiClosure_N4_20 {a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r : ℂ}
    (ha1 : a1 ≠ 0) (hr : r ≠ 0)
    (hrel : UpperTriNovikovRel a1 a2 b2 c2 d2 d3 p1 p2 q1 q2 r) :
    UpperTriNovikov a1 a2 a3 b2 b3 c2 c3 d2 d3 p1 p2 q1 q2 r ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) :=
  mem_zariskiClosure_orbitUnion_of_isomorphic
    (branchA2_reduce_a2_zero ha1 hr hrel)
    (branchA2_reduced_mem_closure a1 a3 (b3 + a2 * p1 / a1) (c3 + a2 * p2 / a1) p1 p2 r)

end BranchA2

end

end Papers.arxiv_2106_00336
