module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16763.CyclicFibers
public import Papers.arxiv_2103_16763.Defs
public import Papers.arxiv_2103_16763.ExceptionalTriangle
public import Papers.arxiv_2103_16763.PlanarFourMinDist

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signatures and Minimum Distances for Dimension 5 Toric Codes

This module formalizes Section 4 and Section 4.1 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* **Polytope signatures (`tab:1width`, `tab:2width`, `eq:affdep`)**:
  `hasPolytopeSignature_polytope21`, `hasPolytopeSignature_polytope22`,
  `hasPolytopeSignature_polytope31`, `hasPolytopeSignature_polytope32`, and
  `hasPolytopeSignature_width2`.
* **Theorem `thm:mindist5` (`eq:mindist21`–`ineq:mindist32up`)**:
  - `hammingMinDist_polytope21`: $d(C_{P^{(2,1)}(s,t)}) = (q - 1)^3 - 2(q - 1)^2$ for $q \ge 4$.
  - `hammingMinDist_polytope22`: $d(C_{P^{(2,2)}}) = (q - 1)^3 - (2 q^2 - 5 q + 3)$ for $q \ge 3$.
  - `hammingMinDist_polytope31_ge`:
    $d(C_{P^{(3,1)}}) \ge (q - 1)^3 - (q - 1)(1 + q + 2\sqrt{q})$ for $q \ge 3$.
  - `hammingMinDist_polytope32_ge`:
    $d(C_{P^{(3,2)}(s,t)}) \ge (q - 1)^3 - (q - 2)^2 - (s + t) q$ for $q \ge 3$.
  - `hammingMinDist_polytope32_le`:
    $d(C_{P^{(3,2)}(s,t)}) \le (q - 1)^3 - (q - 1)(q - 3) - q \gcd(s + t, q - 1)$ for $q \ge 3$.
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

/-! ### 1. Alternating affine dependence signatures (`tab:1width`, `tab:2width`) -/

section PolytopeSignatures

/-- The ordered five-point tuple of $P^{(2,1)}(s, t)$ (`tab:1width`) has signature $(2, 1)$
whenever $t > 0$. -/
theorem hasPolytopeSignature_polytope21 {s t : ℤ} (ht : 0 < t) :
    HasPolytopeSignature ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] 2 1 := by
  have hf2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have hc0 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] 0 = -2 * t := by
    have hs1 : (0 : Fin 5).succAbove 1 = 2 := rfl
    have hs2 : (0 : Fin 5).succAbove 2 = 3 := rfl
    have hs3 : (0 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  have hc1 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] 1 = t := by
    have hs1 : (1 : Fin 5).succAbove 1 = 2 := rfl
    have hs2 : (1 : Fin 5).succAbove 2 = 3 := rfl
    have hs3 : (1 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  have hc2 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] 2 = 0 := by
    have hs1 : (2 : Fin 5).succAbove 1 = 1 := rfl
    have hs2 : (2 : Fin 5).succAbove 2 = 3 := rfl
    have hs3 : (2 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  have hc3 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] 3 = t := by
    have hs1 : (3 : Fin 5).succAbove 1 = 1 := rfl
    have hs2 : (3 : Fin 5).succAbove 2 = 2 := rfl
    have hs3 : (3 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  have hc4 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] 4 = 0 := by
    have hs1 : (4 : Fin 5).succAbove 1 = 1 := rfl
    have hs2 : (4 : Fin 5).succAbove 2 = 2 := rfl
    have hs3 : (4 : Fin 5).succAbove 3 = 3 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4]; ring
  · intro r; fin_cases r <;> simp [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4]
  · left
    have hpos : (Finset.univ.filter fun k : Fin 5 ↦
        0 < affineDependenceCoeffs
          ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] k) = {1, 3} := by
      ext k; fin_cases k <;> simp [hc0, hc1, hc2, hc3, hc4] <;> omega
    have hneg : (Finset.univ.filter fun k : Fin 5 ↦
        affineDependenceCoeffs
          ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1] ] k < 0) = {0} := by
      ext k; fin_cases k <;> simp [hc0, hc1, hc2, hc3, hc4] <;> omega
    rw [hpos, hneg]
    decide

/-- The ordered five-point tuple of $P^{(2,2)}$ (`tab:1width`) has signature $(2, 2)$. -/
theorem hasPolytopeSignature_polytope22 :
    HasPolytopeSignature ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1] ] 2 2 := by
  rw [hasPolytopeSignature_iff]
  decide

/-- The ordered five-point tuple of $P^{(3,1)}$ (`tab:1width`) has signature $(3, 1)$. -/
theorem hasPolytopeSignature_polytope31 :
    HasPolytopeSignature ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![0, 0, 1] ] 3 1 := by
  rw [hasPolytopeSignature_iff]
  decide

/-- The ordered five-point tuple of $P^{(3,2)}(s, t)$ (`tab:1width`) has signature $(3, 2)$
whenever $s > 0$ and $t > 0$. -/
theorem hasPolytopeSignature_polytope32 {s t : ℤ} (hs : 0 < s) (ht : 0 < t) :
    HasPolytopeSignature ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] 3 2 := by
  have hf2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have hc0 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] 0 = s + t := by
    have hs1 : (0 : Fin 5).succAbove 1 = 2 := rfl
    have hs2 : (0 : Fin 5).succAbove 2 = 3 := rfl
    have hs3 : (0 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
    ring
  have hc1 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] 1 = -s := by
    have hs1 : (1 : Fin 5).succAbove 1 = 2 := rfl
    have hs2 : (1 : Fin 5).succAbove 2 = 3 := rfl
    have hs3 : (1 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  have hc2 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] 2 = -t := by
    have hs1 : (2 : Fin 5).succAbove 1 = 1 := rfl
    have hs2 : (2 : Fin 5).succAbove 2 = 3 := rfl
    have hs3 : (2 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  have hc3 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] 3 = -1 := by
    have hs1 : (3 : Fin 5).succAbove 1 = 1 := rfl
    have hs2 : (3 : Fin 5).succAbove 2 = 2 := rfl
    have hs3 : (3 : Fin 5).succAbove 3 = 4 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  have hc4 : affineDependenceCoeffs
      ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] 4 = 1 := by
    have hs1 : (4 : Fin 5).succAbove 1 = 1 := rfl
    have hs2 : (4 : Fin 5).succAbove 2 = 2 := rfl
    have hs3 : (4 : Fin 5).succAbove 3 = 3 := rfl
    simp only [affineDependenceCoeffs_def, Matrix.det_fin_three, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2]
    rw [hs1, hs2, hs3]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4]
  · intro r; fin_cases r <;> simp [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4]
  · right
    have hpos : (Finset.univ.filter fun k : Fin 5 ↦
        0 < affineDependenceCoeffs
          ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] k) = {0, 4} := by
      ext k; fin_cases k <;> simp [hc0, hc1, hc2, hc3, hc4] <;> omega
    have hneg : (Finset.univ.filter fun k : Fin 5 ↦
        affineDependenceCoeffs
          ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1] ] k < 0) = {1, 2, 3} := by
      ext k; fin_cases k <;> simp [hc0, hc1, hc2, hc3, hc4] <;> omega
    rw [hpos, hneg]
    decide

/-- All nine width-$2$ five-point polytopes in Table 2 (`tab:2width`) have their listed
signatures: $(3, 1)$ for the first row and $(4, 1)$ for rows $2$ through $9$. -/
theorem hasPolytopeSignature_width2 (i : Fin 9) :
    let pts : Fin 5 → (Fin 3 → ℤ) :=
      match i with
      | 0 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![1, 2, 3] ]
      | 1 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 1, 1], ![-2, -1, -2] ]
      | 2 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 2, 1], ![-1, -1, -1] ]
      | 3 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 3, 1], ![-1, -2, -1] ]
      | 4 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-1, -2, -1] ]
      | 5 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-1, -1, -1] ]
      | 6 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 7, 1], ![-1, -2, -1] ]
      | 7 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![3, 7, 1], ![-2, -3, -1] ]
      | 8 => ![ ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![2, 5, 1], ![-3, -5, -2] ]
    HasPolytopeSignature pts (if i = 0 then 3 else 4) 1 := by
  fin_cases i <;> rw [hasPolytopeSignature_iff] <;> decide

end PolytopeSignatures

/-! ### 2. Minimum distances for $P^{(2,2)}$ and $P^{(3,1)}$ (`eq:mindist22`, `ineq:mindist31`) -/

section PyramidDim5MinDist

variable (F : Type*) [Field F] [Fintype F]

private lemma polytope22Vertices_eq_pyramid :
    polytope22Vertices =
      insert (![0, 0, 1] : Fin 3 → ℤ)
        ((planarFourVertices 2).image fun p ↦ ![p 0, p 1, 0]) := by
  ext v
  simp only [polytope22Vertices_def, planarFourVertices_def, Finset.image_insert,
    Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

private lemma polytope31Vertices_eq_pyramid :
    polytope31Vertices =
      insert (![0, 0, 1] : Fin 3 → ℤ)
        ((planarFourVertices 3).image fun p ↦ ![p 0, p 1, 0]) := by
  ext v
  simp only [polytope31Vertices_def, planarFourVertices_def, Finset.image_insert,
    Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

/-- **Theorem `thm:mindist5`, equation `eq:mindist22`**: for $q \ge 3$,
$d(C_{P^{(2,2)}}) = (q - 1)^3 - (2 q^2 - 5 q + 3)$. -/
theorem hammingMinDist_polytope22 [DecidableEq F] (hq : 3 ≤ Fintype.card F) :
    Set.hammingMinDist (toricCode F polytope22Vertices : Set ((Fin 3 → Fˣ) → F)) =
      (Fintype.card F - 1) ^ 3 - (2 * Fintype.card F ^ 2 - 5 * Fintype.card F + 3) := by
  classical
  have hS_ne : polytope22Vertices.Nonempty := ⟨![0, 0, 0], by simp [polytope22Vertices_def]⟩
  have hqZ : (3 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have h1' : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
  have h3' : ((2 * Fintype.card F - 3 : ℕ) : ℤ) = 2 * (Fintype.card F : ℤ) - 3 := by omega
  have hquad_eq : 2 * Fintype.card F ^ 2 - 5 * Fintype.card F + 3 =
      (Fintype.card F - 1) * (2 * Fintype.card F - 3) := by
    have hle5 : 5 * Fintype.card F ≤ 2 * Fintype.card F ^ 2 := by nlinarith [hq]
    have hsub2 : ((2 * Fintype.card F ^ 2 - 5 * Fintype.card F : ℕ) : ℤ) =
        2 * (Fintype.card F : ℤ) ^ 2 - 5 * (Fintype.card F : ℤ) := by
      rw [Nat.cast_sub hle5]
      push_cast
      ring
    exact_mod_cast (by
      push_cast [h1', h3', hsub2]
      ring :
        ((2 * Fintype.card F ^ 2 - 5 * Fintype.card F + 3 : ℕ) : ℤ) =
          (((Fintype.card F - 1) * (2 * Fintype.card F - 3) : ℕ) : ℤ))
  have hM_lt : (Fintype.card F - 1) * (2 * Fintype.card F - 3) < (Fintype.card F - 1) ^ 3 := by
    exact_mod_cast (by
      push_cast [h1', h3']
      nlinarith [hqZ, sq_nonneg ((Fintype.card F : ℤ) - 2)] :
        (((Fintype.card F - 1) * (2 * Fintype.card F - 3) : ℕ) : ℤ) <
          (((Fintype.card F - 1) ^ 3 : ℕ) : ℤ))
  have hd_four :
      Set.hammingMinDist
          (toricCode F (embeddedFourVertices 2) : Set ((Fin 3 → Fˣ) → F)) =
        (Fintype.card F - 1) ^ 3 - (2 * Fintype.card F - 3) * (Fintype.card F - 1) :=
    hammingMinDist_embeddedFour_two F hq
  rw [hquad_eq]
  refine hammingMinDist_toricCode_eq_sub_of_bound F polytope22Vertices hS_ne
    ((Fintype.card F - 1) * (2 * Fintype.card F - 3)) hM_lt ?_ ?_
  · intro c hc
    have hemb : ∀ c₀ : planarFourVertices 2 → F, c₀ ≠ 0 →
        toricZeroCount F (planarFourVertices 2) c₀ ≤ 2 * Fintype.card F - 3 := by
      intro c₀ hc₀
      let c₁ : embeddedFourVertices 2 → F := fun q ↦
        c₀ ⟨![q.1 0, q.1 1], by
          have hq := q.2
          simp only [embeddedFourVertices_def, Finset.mem_image] at hq
          rcases hq with ⟨p, hp, hpq⟩
          have hp2 : ![p 0, p 1] = p := by ext i; fin_cases i <;> simp
          rw [← hpq]
          simpa [hp2] using hp⟩
      have heval : ∀ v : Fin 3 → Fˣ,
          toricPolyEval F c₁ v = toricPolyEval F c₀ ![v 0, v 1] := by
        intro v
        simp only [toricPolyEval_apply]
        refine Finset.sum_bij (fun (q : embeddedFourVertices 2) _ ↦
          (⟨![q.1 0, q.1 1], by
            have hq := q.2
            simp only [embeddedFourVertices_def, Finset.mem_image] at hq
            rcases hq with ⟨p, hp, hpq⟩
            have hp2 : ![p 0, p 1] = p := by ext i; fin_cases i <;> simp
            rw [← hpq]
            simpa [hp2] using hp⟩ : planarFourVertices 2)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro q₁ _ q₂ _ hq
          apply Subtype.ext
          have hq1 := q₁.2; have hq2 := q₂.2
          simp only [embeddedFourVertices_def, Finset.mem_image] at hq1 hq2
          rcases hq1 with ⟨p₁, _, hp₁⟩; rcases hq2 with ⟨p₂, _, hp₂⟩
          have hvec : (![q₁.1 0, q₁.1 1] : Fin 2 → ℤ) = ![q₂.1 0, q₂.1 1] := Subtype.mk.inj hq
          have h0 : q₁.1 0 = q₂.1 0 := congrFun hvec 0
          have h1 : q₁.1 1 = q₂.1 1 := congrFun hvec 1
          rw [← hp₁, ← hp₂] at h0 h1 ⊢
          ext i; fin_cases i <;> simp_all
        · intro p _
          refine ⟨⟨![p.1 0, p.1 1, 0], Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩,
            Finset.mem_univ _, ?_⟩
          ext i; fin_cases i <;> simp
        · intro q _
          have hq := q.2
          simp only [embeddedFourVertices_def, Finset.mem_image] at hq
          rcases hq with ⟨p, _, hp⟩
          dsimp only [c₁]
          congr 1
          rw [← hp]
          simp [toricMonomialUnit_def, Fin.prod_univ_three, Fin.prod_univ_two]
      have hcount_emb : toricZeroCount F (embeddedFourVertices 2) c₁ =
          (Fintype.card F - 1) * toricZeroCount F (planarFourVertices 2) c₀ := by
        let e3 : (Fin 3 → Fˣ) ≃ (Fin 2 → Fˣ) × Fˣ :=
          { toFun := fun v ↦ (![v 0, v 1], v 2)
            invFun := fun p ↦ ![p.1 0, p.1 1, p.2]
            left_inv := fun v ↦ by ext i; fin_cases i <;> simp
            right_inv := fun p ↦ Prod.ext (by ext i; fin_cases i <;> simp) rfl }
        simp only [toricZeroCount_def]
        rw [← Finset.card_map e3.toEmbedding]
        have hset : (Finset.univ.filter fun v : Fin 3 → Fˣ ↦
            toricPolyEval F c₁ v = 0).map e3.toEmbedding =
            (Finset.univ.filter fun u : Fin 2 → Fˣ ↦ toricPolyEval F c₀ u = 0) ×ˢ
              (Finset.univ : Finset Fˣ) := by
          ext ⟨u, z⟩
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product, and_true, e3]
          constructor
          · rintro ⟨v, hv, hvu⟩
            have hu : u = ![v 0, v 1] := (Prod.mk.inj hvu).1.symm
            rw [hu, ← heval v]
            exact hv
          · intro hu
            refine ⟨![u 0, u 1, z], ?_, Prod.ext (by ext i; fin_cases i <;> simp) rfl⟩
            have hu2 : ![![u 0, u 1, z] 0, ![u 0, u 1, z] 1] = u := by
              ext i; fin_cases i <;> simp
            rw [heval, hu2]
            exact hu
        rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_units, mul_comm]
      have hev_ne : toricPolyEval F c₁ ≠ 0 := by
        intro h0
        have heval2 : ∀ x y : Fˣ, toricPolyEval F c₀ ![x, y] =
            c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
            c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
            c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩ * (y : F) +
            c₀ ⟨![1, 1], by simp [planarFourVertices_def]⟩ * (x : F) * (y : F) := by
          intro x y
          simp only [toricPolyEval_apply, Finset.univ_eq_attach]
          have hsum : (∑ q ∈ (planarFourVertices 2).attach,
              c₀ q * toricMonomial F q.1 ![x, y]) =
              ∑ q ∈ planarFourVertices 2,
                (if hq : q ∈ planarFourVertices 2 then c₀ ⟨q, hq⟩ else 0) *
                  toricMonomial F q ![x, y] := by
            rw [← Finset.sum_attach (planarFourVertices 2)]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            simp
          rw [hsum]
          simp [planarFourVertices_def, toricMonomialUnit_def, Fin.prod_univ_two]
          ring
        have h1lt : 1 < Fintype.card Fˣ := by
          rw [Fintype.card_units]; omega
        obtain ⟨u₁, u₂, hu12⟩ := Fintype.exists_pair_of_one_lt_card h1lt
        have hne12 : (u₁ : F) - (u₂ : F) ≠ 0 :=
          sub_ne_zero.mpr (Units.ext_iff.not.mp hu12)
        have hpt : ∀ x y : Fˣ,
            c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ +
            c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ * (x : F) +
            c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩ * (y : F) +
            c₀ ⟨![1, 1], by simp [planarFourVertices_def]⟩ * (x : F) * (y : F) = 0 := by
          intro x y
          have h1 := congrFun h0 ![x, y, 1]
          rw [heval] at h1
          have hxy : ![![x, y, (1 : Fˣ)] 0, ![x, y, (1 : Fˣ)] 1] = ![x, y] := by
            ext i; fin_cases i <;> simp
          rw [hxy, heval2] at h1
          exact h1
        have h11 := hpt u₁ u₁
        have h21 := hpt u₂ u₁
        have h12 := hpt u₁ u₂
        have h22 := hpt u₂ u₂
        have hd0 : c₀ ⟨![1, 1], by simp [planarFourVertices_def]⟩ = 0 := by
          have hmul : c₀ ⟨![1, 1], by simp [planarFourVertices_def]⟩ *
              ((u₁ : F) - (u₂ : F)) * ((u₁ : F) - (u₂ : F)) = 0 := by
            linear_combination h11 - h21 - h12 + h22
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne12)).resolve_right hne12
        have hb0 : c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ = 0 := by
          have hmul : c₀ ⟨![1, 0], by simp [planarFourVertices_def]⟩ *
              ((u₁ : F) - (u₂ : F)) = 0 := by
            linear_combination h11 - h21 - hd0 * (u₁ : F) * ((u₁ : F) - (u₂ : F))
          exact (mul_eq_zero.mp hmul).resolve_right hne12
        have hc0' : c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩ = 0 := by
          have hmul : c₀ ⟨![0, 1], by simp [planarFourVertices_def]⟩ *
              ((u₁ : F) - (u₂ : F)) = 0 := by
            linear_combination h11 - h12 - hd0 * (u₁ : F) * ((u₁ : F) - (u₂ : F))
          exact (mul_eq_zero.mp hmul).resolve_right hne12
        have ha0 : c₀ ⟨![0, 0], by simp [planarFourVertices_def]⟩ = 0 := by
          linear_combination h11 - hb0 * (u₁ : F) - hc0' * (u₁ : F) - hd0 * (u₁ : F) * (u₁ : F)
        apply hc₀
        ext ⟨q, hq⟩
        simp only [planarFourVertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ha0
        · exact hb0
        · exact hc0'
        · exact hd0
      have hset_eq : (toricCode F (embeddedFourVertices 2) : Set ((Fin 3 → Fˣ) → F)) =
          ((toricCode F (embeddedFourVertices 2)).toAddSubgroup : Set ((Fin 3 → Fˣ) → F)) := rfl
      have hdist_le :
          Set.hammingMinDist
              (toricCode F (embeddedFourVertices 2) : Set ((Fin 3 → Fˣ) → F)) ≤
            hammingNorm (toricPolyEval F c₁) := by
        rw [hset_eq, Set.hammingMinDist_eq_sInf_hammingNorm]
        exact Nat.sInf_le ⟨toricPolyEval F c₁, (mem_toricCode_iff F).mpr ⟨c₁, rfl⟩, hev_ne, rfl⟩
      have hnorm_add := hammingNorm_toricPolyEval_add_toricZeroCount F (embeddedFourVertices 2) c₁
      rw [hd_four] at hdist_le
      rw [hcount_emb] at hnorm_add
      have hbe : (Fintype.card F - 1) * toricZeroCount F (planarFourVertices 2) c₀ ≤
          (2 * Fintype.card F - 3) * (Fintype.card F - 1) := by omega
      rw [mul_comm (2 * Fintype.card F - 3)] at hbe
      exact Nat.le_of_mul_le_mul_left hbe (by omega)
    have hpyr := unitPyramid_zeroCount_le F (planarFourVertices 2)
      (2 * Fintype.card F - 3) (by omega) hemb
    revert c hc
    rw [polytope22Vertices_eq_pyramid]
    intro c hc
    exact (hpyr c hc).trans (by ring_nf; exact le_rfl)
  · let c : polytope22Vertices → F := fun q ↦
      if q.1 = ![0, 0, 0] ∨ q.1 = ![1, 1, 0] then 1
      else if q.1 = ![1, 0, 0] ∨ q.1 = ![0, 1, 0] then -1
      else 0
    have hc : c ≠ 0 := by
      intro h0
      have h := congrFun h0 ⟨![0, 0, 0], by simp [polytope22Vertices_def]⟩
      simp [c] at h
    refine ⟨c, hc, ?_⟩
    have heval : ∀ v : Fin 3 → Fˣ,
        toricPolyEval F c v = ((v 0 : F) - 1) * ((v 1 : F) - 1) := by
      intro v
      simp only [toricPolyEval_apply, Finset.univ_eq_attach]
      have hsum : (∑ q ∈ polytope22Vertices.attach, c q * toricMonomial F q.1 v) =
          ∑ q ∈ polytope22Vertices,
            (if q = ![0, 0, 0] ∨ q = ![1, 1, 0] then (1 : F)
             else if q = ![1, 0, 0] ∨ q = ![0, 1, 0] then -1
             else 0) * toricMonomial F q v := by
        rw [← Finset.sum_attach polytope22Vertices]
      rw [hsum]
      norm_num [polytope22Vertices_def, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton, Finset.sum_singleton, toricMonomial_def, toricMonomialUnit_def,
        Fin.prod_univ_three]
      ring
    let e3 : (Fin 3 → Fˣ) ≃ (Fˣ × Fˣ) × Fˣ :=
      { toFun := fun v ↦ ((v 0, v 1), v 2)
        invFun := fun p ↦ ![p.1.1, p.1.2, p.2]
        left_inv := fun v ↦ by ext i; fin_cases i <;> simp
        right_inv := fun p ↦ by ext <;> rfl }
    simp only [toricZeroCount_def]
    rw [← Finset.card_map e3.toEmbedding]
    have hset : (Finset.univ.filter fun v : Fin 3 → Fˣ ↦
        toricPolyEval F c v = 0).map e3.toEmbedding =
        (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = 1 ∨ xy.2 = 1) ×ˢ
          (Finset.univ : Finset Fˣ) := by
      ext ⟨⟨x, y⟩, z⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, e3, heval, mul_eq_zero, sub_eq_zero, Units.val_eq_one]
      constructor
      · rintro ⟨v, hv, hxyz⟩
        have hx : v 0 = x := (Prod.mk.inj (Prod.mk.inj hxyz).1).1
        have hy : v 1 = y := (Prod.mk.inj (Prod.mk.inj hxyz).1).2
        rw [← hx, ← hy]
        exact hv
      · intro hxy
        exact ⟨![x, y, z], hxy, rfl⟩
    have hcard_or : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = 1 ∨ xy.2 = 1).card =
        2 * Fintype.card F - 3 := by
      have hunion : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = 1 ∨ xy.2 = 1) =
          ({1} ×ˢ (Finset.univ : Finset Fˣ)) ∪ ((Finset.univ : Finset Fˣ) ×ˢ {1}) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, Finset.mem_singleton, and_true]
      have hinter : (({1} : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ)) ∩
          ((Finset.univ : Finset Fˣ) ×ˢ ({1} : Finset Fˣ)) = {((1 : Fˣ), (1 : Fˣ))} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq,
          Finset.mem_univ, and_true, true_and]
      have hcard_u := Finset.card_union_add_card_inter
        ({1} ×ˢ (Finset.univ : Finset Fˣ)) ((Finset.univ : Finset Fˣ) ×ˢ {1})
      rw [← hunion, hinter, Finset.card_product, Finset.card_product, Finset.card_singleton,
        Finset.card_singleton, Finset.card_univ, Fintype.card_units] at hcard_u
      omega
    rw [hset, Finset.card_product, hcard_or, Finset.card_univ, Fintype.card_units, mul_comm]

/-- **Theorem `thm:mindist5`, inequality `ineq:mindist31`**: for $q \ge 3$,
$d(C_{P^{(3,1)}}) \ge (q - 1)^3 - (q - 1)(1 + q + 2\sqrt{q})$. -/
theorem hammingMinDist_polytope31_ge [DecidableEq F] (hq : 3 ≤ Fintype.card F) :
    ((Fintype.card F - 1) ^ 3 : ℝ) -
        ((Fintype.card F - 1 : ℕ) : ℝ) *
          (1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F)) ≤
      (Set.hammingMinDist
        (toricCode F polytope31Vertices : Set ((Fin 3 → Fˣ) → F)) : ℝ) := by
  classical
  have hS_ne : polytope31Vertices.Nonempty := ⟨![0, 0, 0], by simp [polytope31Vertices_def]⟩
  by_cases hq4 : 4 ≤ Fintype.card F
  · let M := min (Nat.floor (1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F)))
      ((Fintype.card F - 1) ^ 2 - 1)
    have hq_real : (4 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq4
    have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hq1_3 : 3 ≤ Fintype.card F - 1 := by omega
    have hM_ge : Fintype.card F - 1 ≤ M := by
      refine le_min ?_ ?_
      · rw [Nat.le_floor_iff (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      · exact Nat.le_sub_of_add_le (by nlinarith [hq1_3])
    have hM_le_real : (M : ℝ) ≤ 1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have hM_lt : (Fintype.card F - 1) * M < (Fintype.card F - 1) ^ 3 := by
      have hM_lt_sq : M < (Fintype.card F - 1) ^ 2 := by
        have h1 : M ≤ (Fintype.card F - 1) ^ 2 - 1 := min_le_right _ _
        have h2 : 1 ≤ (Fintype.card F - 1) ^ 2 := by nlinarith [hq1_3]
        omega
      have hpos : 0 < Fintype.card F - 1 := by omega
      calc
        (Fintype.card F - 1) * M < (Fintype.card F - 1) * (Fintype.card F - 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hM_lt_sq hpos
        _ = (Fintype.card F - 1) ^ 3 := by ring
    have hbound : ∀ c : polytope31Vertices → F, c ≠ 0 →
        toricZeroCount F polytope31Vertices c ≤ (Fintype.card F - 1) * M := by
      intro c hc
      have hpyr := unitPyramid_zeroCount_le F (planarFourVertices 3) M hM_ge fun c₀ hc₀ ↦ by
        refine le_min ?_ ?_
        · rw [Nat.le_floor_iff (by positivity)]
          exact (toricZeroCount_planarFour_three_lt F hq c₀ hc₀).le
        · have h2sqrt : 2 * Real.sqrt (Fintype.card F) ≤
              (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 3) := by
            rw [← Real.sqrt_sq (by nlinarith [hq_real] :
                (0 : ℝ) ≤ (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 3)),
              show 2 * Real.sqrt (Fintype.card F) = Real.sqrt (4 * (Fintype.card F : ℝ)) by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
                  Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((Fintype.card F : ℝ) - 4)])
          have hlt_real : (toricZeroCount F (planarFourVertices 3) c₀ : ℝ) <
              (((Fintype.card F - 1) ^ 2 : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
            have hquad : 1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) ≤
                ((Fintype.card F : ℝ) - 1) ^ 2 := by
              nlinarith [h2sqrt]
            exact lt_of_lt_of_le (toricZeroCount_planarFour_three_lt F hq c₀ hc₀) hquad
          have hlt_nat : toricZeroCount F (planarFourVertices 3) c₀ < (Fintype.card F - 1) ^ 2 :=
            Nat.cast_lt.mp hlt_real
          omega
      revert c hc
      rw [polytope31Vertices_eq_pyramid]
      intro c hc
      exact hpyr c hc
    have hdist_ge := hammingMinDist_toricCode_ge_sub_of_bound F polytope31Vertices hS_ne
      ((Fintype.card F - 1) * M) hM_lt hbound
    have hdist_real : (((Fintype.card F - 1) ^ 3 - (Fintype.card F - 1) * M : ℕ) : ℝ) ≤
        (Set.hammingMinDist
          (toricCode F polytope31Vertices : Set ((Fin 3 → Fˣ) → F)) : ℝ) := by
      exact_mod_cast hdist_ge
    have h1_nonneg : (0 : ℝ) ≤ ((Fintype.card F - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod_le : ((Fintype.card F - 1 : ℕ) : ℝ) * (M : ℝ) ≤
        ((Fintype.card F - 1 : ℕ) : ℝ) *
          (1 + (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F)) :=
      mul_le_mul_of_nonneg_left hM_le_real h1_nonneg
    have hq1_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [Nat.cast_sub hM_lt.le, Nat.cast_pow, Nat.cast_mul, hq1_cast] at hdist_real
    rw [hq1_cast] at hprod_le
    rw [hq1_cast]
    linarith
  · have hq3 : Fintype.card F = 3 := by omega
    have hnonneg : (0 : ℝ) ≤ (Set.hammingMinDist
        (toricCode F polytope31Vertices : Set ((Fin 3 → Fˣ) → F)) : ℝ) :=
      Nat.cast_nonneg _
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [hq3]
    norm_num
    linarith

end PyramidDim5MinDist

/-! ### 3. Minimum distance for $P^{(2,1)}(s, t)$ (`eq:mindist21`) -/

section Polytope21MinDist

variable (F : Type*) [Field F]

private def polytope21Coeff (s t : ℤ) (a b c d e : F) : polytope21Vertices s t → F := fun p ↦
  if p.1 = ![0, 0, 0] then a
  else if p.1 = ![1, 0, 0] then b
  else if p.1 = ![-1, 0, 0] then c
  else if p.1 = ![0, 0, 1] then d
  else e

private lemma toricPolyEval_polytope21Coeff {s t : ℤ} (ht : t ≠ 0) (a b c d e : F)
    (x y z : Fˣ) :
    toricPolyEval F (polytope21Coeff F s t a b c d e) ![x, y, z] =
      a + b * (x : F) + c * ((x⁻¹ : Fˣ) : F) +
        (d + e * ((x ^ s * y ^ t : Fˣ) : F)) * (z : F) := by
  have h01 : (![0, 0, 0] : Fin 3 → ℤ) ∉
      ({![1, 0, 0], ![0, 0, 1], ![-1, 0, 0], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; exact absurd (congrFun h 2) (by decide)
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h12 : (![1, 0, 0] : Fin 3 → ℤ) ∉
      ({![0, 0, 1], ![-1, 0, 0], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact absurd (congrFun h 2) (by decide)
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h23 : (![0, 0, 1] : Fin 3 → ℤ) ∉ ({![-1, 0, 0], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro h; exact absurd (congrFun h 2) (by decide)
    · intro h
      have h1 : (0 : ℤ) = t := by simpa using congrFun h 1
      exact ht h1.symm
  have h34 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![s, t, 1] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have hm10 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have hm11 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h001_0 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_m1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![-1, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have hst_0 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_1 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_m1 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![-1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_001 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
    intro h
    have h1 : t = 0 := by simpa using congrFun h 1
    exact ht h1
  have hsum : (∑ p : polytope21Vertices s t,
      polytope21Coeff F s t a b c d e p * toricMonomial F p.1 ![x, y, z]) =
      ∑ p ∈ polytope21Vertices s t,
        (if p = ![0, 0, 0] then a
         else if p = ![1, 0, 0] then b
         else if p = ![-1, 0, 0] then c
         else if p = ![0, 0, 1] then d
         else e) * toricMonomial F p ![x, y, z] := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (polytope21Vertices s t)]
    rfl
  rw [toricPolyEval_apply, hsum]
  simp only [polytope21Vertices_def, Finset.sum_insert, Finset.mem_singleton, h01, h12, h23, h34,
    not_false_eq_true, Finset.sum_singleton, ↓reduceIte, h10, hm10, hm11, h001_0, h001_1,
    h001_m1, hst_0, hst_1, hst_m1, hst_001, toricMonomial_def, toricMonomialUnit_def,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zpow_zero, zpow_one, zpow_neg_one, Units.val_mul,
    Units.val_one]
  ring

private lemma eq_polytope21Coeff {s t : ℤ} (ht : t ≠ 0)
    (coeff : polytope21Vertices s t → F) :
    ∃ a b c d e : F, coeff = polytope21Coeff F s t a b c d e ∧
      (coeff ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) := by
  let p₀ : polytope21Vertices s t := ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₁ : polytope21Vertices s t := ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₂ : polytope21Vertices s t := ⟨![-1, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₃ : polytope21Vertices s t := ⟨![0, 0, 1], by simp [polytope21Vertices_def]⟩
  let p₄ : polytope21Vertices s t := ⟨![s, t, 1], by simp [polytope21Vertices_def]⟩
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have hm10 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have hm11 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h001_0 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_m1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![-1, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have hst_0 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_1 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_m1 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![-1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_001 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
    intro h
    have h1 : t = 0 := by simpa using congrFun h 1
    exact ht h1
  refine ⟨coeff p₀, coeff p₁, coeff p₂, coeff p₃, coeff p₄, ?_, ?_⟩
  · ext q
    have hq := q.2
    simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h | h | h
    · have : q = p₀ := Subtype.ext h; subst this; simp [polytope21Coeff, p₀]
    · have : q = p₁ := Subtype.ext h; subst this; simp [polytope21Coeff, p₁, h10]
    · have : q = p₃ := Subtype.ext h; subst this
      simp [polytope21Coeff, p₃, h001_0, h001_1, h001_m1]
    · have : q = p₂ := Subtype.ext h; subst this; simp [polytope21Coeff, p₂, hm10, hm11]
    · have : q = p₄ := Subtype.ext h; subst this
      simp [polytope21Coeff, p₄, hst_0, hst_1, hst_m1, hst_001]
  · constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      ext q
      have hq := q.2
      simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h | h | h
      · have : q = p₀ := Subtype.ext h; subst this; exact hall.1
      · have : q = p₁ := Subtype.ext h; subst this; exact hall.2.1
      · have : q = p₃ := Subtype.ext h; subst this; exact hall.2.2.2.1
      · have : q = p₂ := Subtype.ext h; subst this; exact hall.2.2.1
      · have : q = p₄ := Subtype.ext h; subst this; exact hall.2.2.2.2
    · intro hor h0
      rcases hor with ha | hb | hc | hd | he
      · exact ha (congrFun h0 p₀)
      · exact hb (congrFun h0 p₁)
      · exact hc (congrFun h0 p₂)
      · exact hd (congrFun h0 p₃)
      · exact he (congrFun h0 p₄)

/-- Exact zero-count identity for polynomials linear in $z$ on $(\mathbb{F}_q^*)^3$:
for $f(x, y, z) = P(x, y) + Q(x, y) z$,
$Z(f) + Z(P) + Z(Q) = (q - 1)^2 + q \, |\{(x, y) : P(x, y) = Q(x, y) = 0\}|$. -/
theorem card_torus_linear_z_eq [Fintype F] [DecidableEq F] (P Q : Fˣ × Fˣ → F) :
    (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) +
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0).card +
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ Q xy = 0).card =
    (Fintype.card F - 1) ^ 2 +
      (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0).card * Fintype.card F := by
  have h1 : (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
      if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) =
      ∑ xy : Fˣ × Fˣ, ∑ z : Fˣ, if P xy + Q xy * (z : F) = 0 then 1 else 0 :=
    (Fintype.sum_prod_type
      (fun xy : Fˣ × Fˣ ↦ ∑ z : Fˣ, if P xy + Q xy * (z : F) = 0 then (1 : ℕ) else 0)).symm
  rw [h1, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
  have hrhs : (Fintype.card F - 1) ^ 2 = ∑ _xy : Fˣ × Fˣ, (1 : ℕ) := by
    simp [Fintype.card_units, sq]
  rw [hrhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  by_cases hP : P xy = 0 <;> by_cases hQ : Q xy = 0
  · have hz : (∑ z : Fˣ, if P xy + Q xy * (z : F) = 0 then 1 else 0) = Fintype.card F - 1 := by
      simp [hP, hQ, Fintype.card_units]
    rw [hz]
    simp only [hP, hQ, and_self, ↓reduceIte, one_mul]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  · have hz : (∑ z : Fˣ, if P xy + Q xy * (z : F) = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hne : P xy + Q xy * (z : F) ≠ 0 := by
        rw [hP, zero_add]
        exact mul_ne_zero hQ (Units.ne_zero z)
      simp [hne]
    rw [hz]
    simp [hP, hQ]
  · have hz : (∑ z : Fˣ, if P xy + Q xy * (z : F) = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [hP, hQ]
    rw [hz]
    simp [hP, hQ]
  · let z₀ : Fˣ :=
      Units.mk0 (-P xy * (Q xy)⁻¹) (mul_ne_zero (neg_ne_zero.mpr hP) (inv_ne_zero hQ))
    have hz : (∑ z : Fˣ, if P xy + Q xy * (z : F) = 0 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single z₀]
      · have h0 : P xy + Q xy * (z₀ : F) = 0 := by
          simp only [z₀, Units.val_mk0]
          field_simp [hQ]
          ring
        simp [h0]
      · intro z _ hne
        have h0 : P xy + Q xy * (z : F) ≠ 0 := by
          intro h
          apply hne
          apply Units.ext
          simp only [z₀, Units.val_mk0]
          have h1 : Q xy * (z : F) = -P xy := by linear_combination h
          calc
            (z : F) = (Q xy)⁻¹ * (Q xy * (z : F)) := by rw [inv_mul_cancel_left₀ hQ]
            _ = -P xy * (Q xy)⁻¹ := by rw [h1]; ring
        simp [h0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hz]
    simp [hP, hQ]

/-- **Theorem `thm:mindist5`, equation `eq:mindist21`**: for $q \ge 4$, $t \ge 1$, and
$\gcd(s, t) = 1$, $d(C_{P^{(2,1)}(s,t)}) = (q - 1)^3 - 2(q - 1)^2$. -/
theorem hammingMinDist_polytope21 [Fintype F] [DecidableEq F] (hq : 4 ≤ Fintype.card F)
    {s t : ℤ} (ht : 1 ≤ t) (hcop : IsCoprime s t) :
    Set.hammingMinDist
        (toricCode F (polytope21Vertices s t) : Set ((Fin 3 → Fˣ) → F)) =
      (Fintype.card F - 1) ^ 3 - 2 * (Fintype.card F - 1) ^ 2 := by
  classical
  have ht0 : t ≠ 0 := by omega
  have hS_ne : (polytope21Vertices s t).Nonempty := ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩
  have hqZ : (4 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have h1' : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
  have hM_lt : 2 * (Fintype.card F - 1) ^ 2 < (Fintype.card F - 1) ^ 3 := by
    exact_mod_cast (by
      push_cast [h1']
      nlinarith [hqZ] :
        ((2 * (Fintype.card F - 1) ^ 2 : ℕ) : ℤ) < (((Fintype.card F - 1) ^ 3 : ℕ) : ℤ))
  refine hammingMinDist_toricCode_eq_sub_of_bound F (polytope21Vertices s t) hS_ne
    (2 * (Fintype.card F - 1) ^ 2) hM_lt ?_ ?_
  · intro coeff hcoeff
    obtain ⟨a, b, c, d, e, rfl, hne_iff⟩ := eq_polytope21Coeff F ht0 coeff
    have hne := hne_iff.mp hcoeff
    let e3 : (Fin 3 → Fˣ) ≃ (Fˣ × Fˣ) × Fˣ :=
      { toFun := fun v ↦ ((v 0, v 1), v 2)
        invFun := fun p ↦ ![p.1.1, p.1.2, p.2]
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    let P : Fˣ → F := fun x ↦ a + b * (x : F) + c * ((x⁻¹ : Fˣ) : F)
    let Q : Fˣ → Fˣ → F := fun x y ↦ d + e * ((x ^ s * y ^ t : Fˣ) : F)
    have hcount : toricZeroCount F (polytope21Vertices s t) (polytope21Coeff F s t a b c d e) =
        ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P x + Q x y * (z : F) = 0 then 1 else 0 := by
      simp only [toricZeroCount_def, Finset.card_filter]
      rw [← e3.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun z _ ↦ ?_
      change (if toricPolyEval F (polytope21Coeff F s t a b c d e) ![x, y, z] = 0 then 1 else 0) =
        if P x + Q x y * (z : F) = 0 then 1 else 0
      rw [toricPolyEval_polytope21Coeff F ht0]
    rw [hcount]
    have hid := card_torus_linear_z_eq F (fun xy ↦ P xy.1) (fun xy ↦ Q xy.1 xy.2)
    let ZP := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy.1 = 0).card
    let ZQ := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ Q xy.1 xy.2 = 0).card
    let N := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy.1 = 0 ∧ Q xy.1 xy.2 = 0).card
    change (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P x + Q x y * (z : F) = 0 then 1 else 0) +
      ZP + ZQ = (Fintype.card F - 1) ^ 2 + N * Fintype.card F at hid
    have hZP_eq : ZP = (Finset.univ.filter fun x : Fˣ ↦ P x = 0).card * (Fintype.card F - 1) := by
      have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy.1 = 0) =
          (Finset.univ.filter fun x : Fˣ ↦ P x = 0) ×ˢ (Finset.univ : Finset Fˣ) := by
        ext ⟨x, y⟩; simp
      dsimp only [ZP]
      rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_units]
    have hrootP : (Finset.univ.filter fun x : Fˣ ↦ P x = 0).card ≤ 2 ∨
        (a = 0 ∧ b = 0 ∧ c = 0) := by
      by_cases habc : a = 0 ∧ b = 0 ∧ c = 0
      · exact Or.inr habc
      · left
        let polyP : Polynomial F :=
          Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c
        have hpolyP_ne : polyP ≠ 0 := by
          intro h0
          apply habc
          have hb : b = 0 := by
            simpa [polyP] using congrArg (fun p : Polynomial F ↦ p.coeff 2) h0
          have ha : a = 0 := by
            simpa [polyP] using congrArg (fun p : Polynomial F ↦ p.coeff 1) h0
          have hc : c = 0 := by
            simpa [polyP] using congrArg (fun p : Polynomial F ↦ p.coeff 0) h0
          exact ⟨ha, hb, hc⟩
        have hdegP : polyP.natDegree ≤ 2 := by
          dsimp only [polyP]
          compute_degree!
        have hsub : (Finset.univ.filter fun x : Fˣ ↦ P x = 0).map
            ⟨Units.val, Units.val_injective⟩ ⊆ polyP.roots.toFinset := by
          intro u hu
          rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
          have hPx : P x = 0 := (Finset.mem_filter.mp hx).2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpolyP_ne, Polynomial.IsRoot]
          have hmul : (x : F) * P x = 0 := by rw [hPx, mul_zero]
          have hx_inv : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := by
            rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero x)]
          simp only [polyP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, P] at hmul hx_inv ⊢
          linear_combination hmul - c * hx_inv
        calc
          (Finset.univ.filter fun x : Fˣ ↦ P x = 0).card
            = ((Finset.univ.filter fun x : Fˣ ↦ P x = 0).map
                ⟨Units.val, Units.val_injective⟩).card := (Finset.card_map _).symm
          _ ≤ polyP.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ polyP.roots.card := Multiset.toFinset_card_le _
          _ ≤ polyP.natDegree := Polynomial.card_roots' polyP
          _ ≤ 2 := hdegP
    by_cases he0 : e = 0
    · by_cases hd0 : d = 0
      · have hnot0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
          rintro ⟨rfl, rfl, rfl⟩; simp [he0, hd0] at hne
        have hle2 : (Finset.univ.filter fun x : Fˣ ↦ P x = 0).card ≤ 2 :=
          hrootP.resolve_right hnot0
        have hZQ_eq : ZQ = (Fintype.card F - 1) ^ 2 := by
          have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ Q xy.1 xy.2 = 0) = Finset.univ := by
            ext ⟨x, y⟩; simp [Q, he0, hd0]
          dsimp only [ZQ]; rw [hset, Finset.card_univ, Fintype.card_prod, Fintype.card_units, sq]
        have hN_eq : N = ZP := by
          dsimp only [N, ZP]; congr 1; ext ⟨x, y⟩; simp [Q, he0, hd0]
        rw [hZQ_eq, hN_eq] at hid
        have hq1 : 1 ≤ Fintype.card F := by omega
        have hmul_sub : ZP * Fintype.card F - ZP = ZP * (Fintype.card F - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hcnt_eq :
            (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P x + Q x y * (z : F) = 0 then 1 else 0) =
              ZP * (Fintype.card F - 1) := by omega
        rw [hcnt_eq, hZP_eq, mul_assoc, ← sq]
        exact Nat.mul_le_mul_right _ hle2
      · have hZQ0 : ZQ = 0 := by
          dsimp only [ZQ]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨x, y⟩ _; simp [Q, he0, hd0]
        have hN0 : N = 0 := by
          dsimp only [N]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨x, y⟩ _; simp [Q, he0, hd0]
        rw [hZQ0, hN0, zero_mul, add_zero, add_zero] at hid
        have hle_sq :
            (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P x + Q x y * (z : F) = 0 then 1 else 0) ≤
              (Fintype.card F - 1) ^ 2 := by omega
        exact hle_sq.trans (Nat.le_mul_of_pos_left _ (by decide))
    · by_cases hd0 : d = 0
      · have hZQ0 : ZQ = 0 := by
          dsimp only [ZQ]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨x, y⟩ _
          simp only [Q, hd0, zero_add, mul_eq_zero, he0, Units.ne_zero, or_self, not_false_eq_true]
        have hN0 : N = 0 := by
          dsimp only [N]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨x, y⟩ _
          simp only [Q, hd0, zero_add, mul_eq_zero, he0, Units.ne_zero, or_self, and_false,
            not_false_eq_true]
        rw [hZQ0, hN0, zero_mul, add_zero, add_zero] at hid
        have hle_sq :
            (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P x + Q x y * (z : F) = 0 then 1 else 0) ≤
              (Fintype.card F - 1) ^ 2 := by omega
        exact hle_sq.trans (Nat.le_mul_of_pos_left _ (by decide))
      · have hZQ_eq : ZQ = Fintype.card F - 1 := by
          dsimp only [ZQ, Q]
          rw [Finset.card_filter, Fintype.sum_prod_type]
          simp_rw [← Finset.card_filter]
          exact sum_fiber_bezout_torus_eq F hcop hd0 he0
        have hN_le : N ≤ ZQ := by
          refine Finset.card_le_card fun xy hxy ↦ ?_
          simp only [Finset.mem_filter] at hxy ⊢
          exact ⟨hxy.1, hxy.2.2⟩
        rw [hZQ_eq] at hid hN_le
        have hbound1 :
            (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P x + Q x y * (z : F) = 0 then 1 else 0) +
              (Fintype.card F - 1) ≤
            (Fintype.card F - 1) ^ 2 + (Fintype.card F - 1) * Fintype.card F := by
          have hmul : N * Fintype.card F ≤ (Fintype.card F - 1) * Fintype.card F :=
            Nat.mul_le_mul_right _ hN_le
          omega
        have hrhs : (Fintype.card F - 1) ^ 2 + (Fintype.card F - 1) * Fintype.card F =
            2 * (Fintype.card F - 1) ^ 2 + (Fintype.card F - 1) := by
          exact_mod_cast (by
            push_cast [h1']
            ring :
              (((Fintype.card F - 1) ^ 2 + (Fintype.card F - 1) * Fintype.card F : ℕ) : ℤ) =
                ((2 * (Fintype.card F - 1) ^ 2 + (Fintype.card F - 1) : ℕ) : ℤ))
        omega
  · -- Witness `-(α + α⁻¹) + x + x⁻¹ = x⁻¹ (x - α)(x - α⁻¹)` with `α ∈ Fˣ`, `α^2 ≠ 1` (`q ≥ 4`)
    let poly2 : Polynomial F := Polynomial.X ^ 2 - 1
    have hpoly2_ne : poly2 ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun p : Polynomial F ↦ p.coeff 2) h0
      simp [poly2, Polynomial.coeff_one] at hc2
    have hroots_lt : poly2.roots.toFinset.card < (Finset.univ.map
        (⟨Units.val, Units.val_injective⟩ : Fˣ ↪ F)).card := by
      have h1 : poly2.roots.toFinset.card ≤ 2 :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly2).trans (by
          dsimp only [poly2]; compute_degree!))
      rw [Finset.card_map, Finset.card_univ, Fintype.card_units]
      omega
    obtain ⟨u, hu_mem, hu_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hroots_lt
    rcases Finset.mem_map.mp hu_mem with ⟨α, _, rfl⟩
    have hα_sq : (α : F) ^ 2 ≠ 1 := by
      intro hsq
      apply hu_nmem
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly2_ne, Polynomial.IsRoot]
      simp [poly2, hsq]
    have hα_ne_inv : α ≠ α⁻¹ := by
      intro heq
      apply hα_sq
      have h1 : (α : F) = ((α⁻¹ : Fˣ) : F) := congrArg Units.val heq
      calc
        (α : F) ^ 2 = (α : F) * ((α⁻¹ : Fˣ) : F) := by rw [sq, ← h1]
        _ = 1 := by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero α)]
    let coeff := polytope21Coeff F s t (-((α : F) + ((α⁻¹ : Fˣ) : F))) 1 1 0 0
    have hcoeff_ne : coeff ≠ 0 := by
      intro h0
      have hc := congrFun h0 ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩
      have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
        intro h; exact absurd (congrFun h 0) (by decide)
      simp only [coeff, polytope21Coeff, h10, ↓reduceIte, Pi.zero_apply, one_ne_zero] at hc
    refine ⟨coeff, hcoeff_ne, ?_⟩
    let e3 : (Fin 3 → Fˣ) ≃ Fˣ × (Fˣ × Fˣ) :=
      { toFun := fun v ↦ (v 0, (v 1, v 2))
        invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    simp only [toricZeroCount_def]
    rw [← Finset.card_map e3.toEmbedding]
    have hset : (Finset.univ.filter fun v : Fin 3 → Fˣ ↦
        toricPolyEval F coeff v = 0).map e3.toEmbedding =
        ({α, α⁻¹} : Finset Fˣ) ×ˢ
          ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ)) := by
      ext ⟨x, ⟨y, z⟩⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, Finset.mem_insert, Finset.mem_singleton, e3]
      constructor
      · rintro ⟨v, hv, hxyz⟩
        have hx : v 0 = x := (Prod.mk.inj hxyz).1
        rw [← hx]
        have hv' : -((α : F) + ((α⁻¹ : Fˣ) : F)) + 1 * (v 0 : F) +
            1 * ((v 0)⁻¹ : Fˣ) = 0 := by
          have hv0 : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
          rw [hv0, toricPolyEval_polytope21Coeff F ht0] at hv
          simpa [coeff] using hv
        have hfac : ((v 0 : F) - (α : F)) * ((v 0 : F) - ((α⁻¹ : Fˣ) : F)) = 0 := by
          have hv0_inv : (v 0 : F) * ((v 0)⁻¹ : Fˣ) = 1 := by
            rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _)]
          have hα_inv : (α : F) * ((α⁻¹ : Fˣ) : F) = 1 := by
            rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero α)]
          linear_combination (v 0 : F) * hv' - hv0_inv + hα_inv
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact Units.ext (sub_eq_zero.mp h1)
        · right; exact Units.ext (sub_eq_zero.mp h2)
      · intro hx
        refine ⟨![x, y, z], ?_, rfl⟩
        rw [toricPolyEval_polytope21Coeff F ht0]
        simp only [one_mul, zero_mul, add_zero]
        rcases hx with hx1 | hx2
        · rw [hx1]; ring
        · rw [hx2, inv_inv]; ring
    rw [hset, Finset.card_product, Finset.card_product, Finset.card_pair hα_ne_inv,
      Finset.card_univ, Fintype.card_units, sq]

end Polytope21MinDist

end

end Papers.arxiv_2103_16763
