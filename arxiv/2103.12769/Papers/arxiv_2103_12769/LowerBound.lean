module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Bozóki, Gábor Domokos, Flórián
   Kovács, Krisztina Regős, "Mono-monostatic polyhedra with uniform point masses have at least 8
   vertices", arXiv:2103.12769, https://arxiv.org/abs/2103.12769, DOI:
   https://doi.org/10.1016/j.ijsolstr.2021.111276. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.RegularPolytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2103_12769.Algorithm
public import Papers.arxiv_2103_12769.Basic
public import Papers.arxiv_2103_12769.DualSimplex
public import Papers.arxiv_2103_12769.FaceShadowing
public import Papers.arxiv_2103_12769.QuadraticCert

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Certificates, Corollary `cor:7`, Theorem `thm:7` ($V^U_0 \ge 8$), and Lemma `lem:main`

Formalization of Sections 1.2–1.3 (`e:1`, `thm:7`, `lem:main`), Section 5 (`cor:7`), and
Appendices 1–4 (`V = 4, 5, 6, 7`) of Bozóki, Domokos, Kovács, and Regős, *Mono-monostatic
polyhedra with uniform point masses have at least 8 vertices* (`arXiv:2103.12769`):
- exact integer weight certificates from Appendices 1–4 for all `4, 9, 20, 48` canonical rooted
  trees on `V = 4, 5, 6, 7` vertices (plus `V = 2, 3`), kernel-verified via `checkCertForTree`,
- unsolvability of every `(d, 0, V)` shadowing system for `2 ≤ V ≤ 7` in any real inner product
  space `E`, specializing to Corollary `cor:7` for `(3, 0, {5, 6, 7})`,
- positive definiteness of the `(3V - 7) × (3V - 7)` Hessian `shadowHessian3D` and strictly
  positive global minimum of `reducedShadowFunc3D` for every Appendix 1–4 canonical system,
- minimal vertex and facet numbers `V^U, V^S, V^*, F^U, F^S, F^*` in `ℕ∞` and inequalities `(e:1)`,
- Theorem `thm:7` (`V^U_0 ≥ 8`) and Lemma `lem:main` (`V^*_0 ≥ 8`), both as universal vertex-count
  lower bounds and as `ℕ∞` infimum inequalities,
- a concrete 3-simplex witness `degenerateStableTetrahedron_witness` demonstrating intended-domain
  non-vacuity of `IsStableEquilibrium` and the dual right-angle boundary degeneracy for `lem:1_dual`
  and `lem:2_dual`.

## Main declarations

- `smallCert2`, `smallCert3`, `appendix1Cert`, `appendix2Cert`, `appendix3Cert`, `appendix4Cert`
- `no_balanced_shadowingSystem_of_le_seven`, `cor_seven_no_solution_3D`,
  `hessian_posDef_and_min_pos_of_appendix_cert`
- `IsMonoStable`, `IsMonoMonostatic`, `minVerticesMonoUnstable`, `minVerticesMonoStable`,
  `minVerticesMonoMonostatic`, `minFacetsMonoUnstable`, `minFacetsMonoStable`,
  `minFacetsMonoMonostatic`
- `minVerticesMonoUnstable_le_minVerticesMonoMonostatic`,
  `minVerticesMonoStable_le_minVerticesMonoMonostatic`,
  `minFacetsMonoUnstable_le_minFacetsMonoMonostatic`,
  `minFacetsMonoStable_le_minFacetsMonoMonostatic`
- `no_monoUnstable_zeroSkeleton_of_card_le_seven`,
  `eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton`,
  `eight_le_minVerticesMonoUnstable_zeroSkeleton`,
  `eight_le_card_vertices_of_isMonoMonostatic_zeroSkeleton`,
  `eight_le_minVerticesMonoMonostatic_zeroSkeleton`
- `degenerateStableTetrahedron_witness`
-/

@[expose] public section

namespace Papers.arxiv_2103_12769

open scoped RealInnerProductSpace
open Convex Set

/-! ### 1. Exact integer weight certificates for `V = 2, 3` and Appendices 1–4 (`V = 4, 5, 6, 7`) -/

section AppendixCertificates

/-- Exact integer weight certificate for the unique canonical rooted tree on `V = 2` vertices. -/
def smallCert2 (t : RTree) : List ℤ :=
  match t.toParentList with
  | [0, 0] => [0, 1]
  | _ => []

/-- Exact integer weight certificates for the 2 canonical rooted trees on `V = 3` vertices. -/
def smallCert3 (t : RTree) : List ℤ :=
  match t.toParentList with
  | [0, 0, 0] => [0, 1, 1]
  | [0, 0, 1] => [0, 2, 1]
  | _ => []

/-- Exact integer weight certificates from Appendix 1 (`appendix1.tex`, `V = 4`) for all 4 canonical
rooted trees on 4 vertices (covering all `3! = 6` shadowing systems). -/
def appendix1Cert (t : RTree) : List ℤ :=
  match t.toParentList with
  | [0, 0, 0, 0] => [0, 94, 46, 97]
  | [0, 0, 0, 2] => [0, 70, 28, 97]
  | [0, 0, 1, 1] => [0, 19, 53, 57]
  | [0, 0, 1, 2] => [0, 44, 84, 26]
  | _ => []

/-- Exact integer weight certificates from Appendix 2 (`appendix2.tex`, `V = 5`) for all 9 canonical
rooted trees on 5 vertices (covering all `4! = 24` shadowing systems). -/
def appendix2Cert (t : RTree) : List ℤ :=
  match t.toParentList with
  | [0, 0, 0, 0, 0] => [0, 99, 60, 45, 101]
  | [0, 0, 0, 0, 3] => [0, 53, 57, 44, 84]
  | [0, 0, 0, 2, 2] => [0, 13, 53, 26, 73]
  | [0, 0, 0, 2, 3] => [0, 41, 18, 71, 53]
  | [0, 0, 1, 0, 3] => [0, 4, 6, 12, 38]
  | [0, 0, 1, 1, 1] => [0, 12, 31, 7, 33]
  | [0, 0, 1, 1, 3] => [0, 59, 68, 82, 66]
  | [0, 0, 1, 2, 2] => [0, 60, 67, 13, 50]
  | [0, 0, 1, 2, 3] => [0, 41, 72, 75, 50]
  | _ => []

/-- Exact integer weight certificates from Appendix 3 (`appendix3.tex`, `V = 6`) for all 20
canonical rooted trees on 6 vertices (covering all `5! = 120` shadowing systems). -/
def appendix3Cert (t : RTree) : List ℤ :=
  match t.toParentList with
  | [0, 0, 0, 0, 0, 0] => [0, 60, 45, 101, 39, 70]
  | [0, 0, 0, 0, 0, 4] => [0, 65, 10, 13, 53, 26]
  | [0, 0, 0, 0, 3, 3] => [0, 34, 78, 99, 59, 99]
  | [0, 0, 0, 0, 3, 4] => [0, 35, 67, 45, 61, 84]
  | [0, 0, 0, 2, 0, 4] => [0, 43, 70, 74, 92, 45]
  | [0, 0, 0, 2, 2, 2] => [0, 16, 73, 11, 74, 56]
  | [0, 0, 0, 2, 2, 4] => [0, 32, 42, 90, 64, 15]
  | [0, 0, 0, 2, 3, 3] => [0, 36, 58, 67, 81, 51]
  | [0, 0, 0, 2, 3, 4] => [0, 20, 60, 93, 90, 63]
  | [0, 0, 1, 0, 3, 3] => [0, 83, 70, 59, 55, 45]
  | [0, 0, 1, 0, 3, 4] => [0, 33, 50, 38, 91, 19]
  | [0, 0, 1, 1, 1, 1] => [0, 48, 68, 81, 26, 21]
  | [0, 0, 1, 1, 1, 4] => [0, 39, 93, 20, 69, 63]
  | [0, 0, 1, 1, 3, 3] => [0, 62, 72, 67, 60, 77]
  | [0, 0, 1, 1, 3, 4] => [0, 42, 98, 48, 42, 76]
  | [0, 0, 1, 2, 1, 4] => [0, 38, 47, 20, 78, 48]
  | [0, 0, 1, 2, 2, 2] => [0, 66, 75, 32, 46, 66]
  | [0, 0, 1, 2, 2, 4] => [0, 13, 43, 54, 61, 70]
  | [0, 0, 1, 2, 3, 3] => [0, 19, 47, 36, 25, 65]
  | [0, 0, 1, 2, 3, 4] => [0, 18, 72, 65, 64, 21]
  | _ => []

/-- Exact integer weight certificates from Appendix 4 (`appendix4.tex`, `V = 7`) for all 48
canonical rooted trees on 7 vertices (covering all `6! = 720` shadowing systems). -/
def appendix4Cert (t : RTree) : List ℤ :=
  match t.toParentList with
  | [0, 0, 0, 0, 0, 0, 0] => [0, 45, 101, 39, 70, 28, 97]
  | [0, 0, 0, 0, 0, 0, 5] => [0, 44, 54, 62, 48, 29, 76]
  | [0, 0, 0, 0, 0, 4, 4] => [0, 95, 29, 85, 90, 67, 38]
  | [0, 0, 0, 0, 0, 4, 5] => [0, 56, 42, 83, 56, 98, 97]
  | [0, 0, 0, 0, 3, 0, 5] => [0, 68, 23, 100, 99, 46, 31]
  | [0, 0, 0, 0, 3, 3, 3] => [0, 32, 49, 80, 28, 25, 97]
  | [0, 0, 0, 0, 3, 3, 5] => [0, 28, 76, 58, 76, 79, 77]
  | [0, 0, 0, 0, 3, 4, 4] => [0, 10, 39, 41, 79, 41, 12]
  | [0, 0, 0, 0, 3, 4, 5] => [0, 33, 34, 36, 69, 69, 31]
  | [0, 0, 0, 2, 0, 4, 4] => [0, 77, 73, 21, 79, 83, 71]
  | [0, 0, 0, 2, 0, 4, 5] => [0, 24, 50, 28, 23, 75, 22]
  | [0, 0, 0, 2, 2, 2, 2] => [0, 22, 99, 24, 101, 40, 54]
  | [0, 0, 0, 2, 2, 2, 5] => [0, 28, 77, 41, 65, 45, 24]
  | [0, 0, 0, 2, 2, 4, 4] => [0, 34, 63, 82, 92, 59, 90]
  | [0, 0, 0, 2, 2, 4, 5] => [0, 33, 55, 29, 91, 61, 55]
  | [0, 0, 0, 2, 3, 2, 5] => [0, 12, 63, 78, 93, 55, 101]
  | [0, 0, 0, 2, 3, 3, 3] => [0, 29, 30, 81, 33, 64, 84]
  | [0, 0, 0, 2, 3, 3, 5] => [0, 10, 35, 79, 75, 21, 31]
  | [0, 0, 0, 2, 3, 4, 4] => [0, 37, 28, 94, 97, 32, 59]
  | [0, 0, 0, 2, 3, 4, 5] => [0, 6, 40, 67, 88, 96, 90]
  | [0, 0, 1, 0, 3, 0, 5] => [0, 76, 30, 81, 59, 91, 53]
  | [0, 0, 1, 0, 3, 3, 3] => [0, 56, 45, 77, 56, 50, 71]
  | [0, 0, 1, 0, 3, 3, 5] => [0, 30, 55, 93, 67, 84, 27]
  | [0, 0, 1, 0, 3, 4, 4] => [0, 31, 56, 33, 84, 62, 23]
  | [0, 0, 1, 0, 3, 4, 5] => [0, 22, 68, 26, 88, 56, 61]
  | [0, 0, 1, 1, 0, 4, 4] => [0, 83, 37, 49, 59, 100, 48]
  | [0, 0, 1, 2, 0, 4, 4] => [0, 19, 60, 48, 42, 61, 11]
  | [0, 0, 1, 2, 0, 4, 5] => [0, 40, 67, 48, 37, 76, 28]
  | [0, 0, 1, 1, 1, 1, 1] => [0, 23, 69, 54, 14, 19, 81]
  | [0, 0, 1, 1, 1, 1, 5] => [0, 69, 55, 29, 43, 78, 72]
  | [0, 0, 1, 1, 1, 4, 4] => [0, 30, 83, 86, 97, 16, 62]
  | [0, 0, 1, 1, 1, 4, 5] => [0, 25, 48, 42, 83, 38, 38]
  | [0, 0, 1, 1, 3, 1, 5] => [0, 41, 100, 60, 83, 30, 53]
  | [0, 0, 1, 1, 3, 3, 3] => [0, 23, 43, 65, 59, 61, 74]
  | [0, 0, 1, 1, 3, 3, 5] => [0, 15, 33, 51, 96, 70, 28]
  | [0, 0, 1, 1, 3, 4, 4] => [0, 25, 85, 59, 69, 83, 63]
  | [0, 0, 1, 1, 3, 4, 5] => [0, 15, 33, 49, 61, 82, 67]
  | [0, 0, 1, 2, 1, 4, 4] => [0, 50, 92, 65, 73, 10, 82]
  | [0, 0, 1, 2, 1, 4, 5] => [0, 81, 89, 75, 84, 84, 79]
  | [0, 0, 1, 2, 2, 2, 2] => [0, 32, 83, 46, 7, 67, 27]
  | [0, 0, 1, 2, 2, 2, 5] => [0, 12, 93, 50, 47, 16, 32]
  | [0, 0, 1, 2, 2, 4, 4] => [0, 19, 96, 50, 60, 53, 29]
  | [0, 0, 1, 2, 2, 4, 5] => [0, 14, 91, 74, 62, 62, 81]
  | [0, 0, 1, 2, 3, 2, 5] => [0, 38, 94, 73, 61, 98, 48]
  | [0, 0, 1, 2, 3, 3, 3] => [0, 17, 41, 96, 22, 43, 50]
  | [0, 0, 1, 2, 3, 3, 5] => [0, 14, 67, 57, 33, 82, 12]
  | [0, 0, 1, 2, 3, 4, 4] => [0, 15, 62, 74, 96, 57, 95]
  | [0, 0, 1, 2, 3, 4, 5] => [0, 28, 66, 70, 94, 29, 19]
  | _ => []

/-- Kernel verification of the `V = 2` certificate. -/
theorem smallCert2_valid :
    (allSortedRTrees 2).all (fun t ↦ checkCertForTree 1 t (smallCert2 t)) = true := by
  decide

/-- Kernel verification of all `V = 3` certificates. -/
theorem smallCert3_valid :
    (allSortedRTrees 3).all (fun t ↦ checkCertForTree 2 t (smallCert3 t)) = true := by
  decide

/-- Kernel verification of all 4 Appendix 1 (`V = 4`) certificates. -/
theorem appendix1Cert_valid :
    (allSortedRTrees 4).all (fun t ↦ checkCertForTree 3 t (appendix1Cert t)) = true := by
  decide

/-- Kernel verification of all 9 Appendix 2 (`V = 5`) certificates. -/
theorem appendix2Cert_valid :
    (allSortedRTrees 5).all (fun t ↦ checkCertForTree 4 t (appendix2Cert t)) = true := by
  decide

/-- Kernel verification of all 20 Appendix 3 (`V = 6`) certificates. -/
theorem appendix3Cert_valid :
    (allSortedRTrees 6).all (fun t ↦ checkCertForTree 5 t (appendix3Cert t)) = true := by
  decide

/-- Kernel verification of all 48 Appendix 4 (`V = 7`) certificates. -/
theorem appendix4Cert_valid :
    (allSortedRTrees 7).all (fun t ↦ checkCertForTree 6 t (appendix4Cert t)) = true := by
  decide

end AppendixCertificates

/-! ### 2. Unsolvability of `(d, 0, V)` systems for `2 ≤ V ≤ 7` and Corollary `cor:7` -/

section UnsolvabilityLeSeven

/-- Exact Section 5 certificate selector for `V = m + 1 ∈ {4, 5, 6, 7}` using Appendices 1–4. -/
def appendixCert (V : ℕ) : RTree → List ℤ
  | t => match V with
    | 4 => appendix1Cert t
    | 5 => appendix2Cert t
    | 6 => appendix3Cert t
    | 7 => appendix4Cert t
    | _ => []

/-- Every Appendix 1–4 canonical tree (`V = m + 1 ∈ {4, 5, 6, 7}`) yields a positive-definite
`(3V - 7) × (3V - 7)` Hessian `shadowHessian3D` and a strictly positive global minimum of
`reducedShadowFunc3D` (`main.tex:709-728`). -/
theorem hessian_posDef_and_min_pos_of_appendix_cert {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6)
    (t : RTree) (ht : t ∈ allSortedRTrees (m + 1)) :
    let pList := t.toParentList
    let cList := appendixCert (m + 1) t
    let parent : Fin (m + 1) → Fin (m + 1) := fun i ↦
      if hi : 0 < i.val then
        ⟨pList.getD i.val 0, by
          have hs : t.size = m + 1 := by
            have hsz : ∀ u ∈ allSortedRTrees (m + 1), u.size = m + 1 := by
              interval_cases m <;> decide
            exact hsz t ht
          exact lt_trans (t.toParentList_getD_lt hi (by rw [hs]; exact i.isLt)) i.isLt⟩
      else 0
    let c : Fin (m + 1) → ℤ := fun i ↦ cList.getD i.val 0
    (∀ i : Fin (m + 1), 0 < i.val → 0 < c i) ∧
    (shadowHessian3D (by omega) parent c).PosDef ∧
    ∃ x₀ : FreeIdx3D m → ℝ, 0 < reducedShadowFunc3D (by omega) parent c x₀ ∧
      ∀ x : FreeIdx3D m → ℝ,
        reducedShadowFunc3D (by omega) parent c x₀ ≤ reducedShadowFunc3D (by omega) parent c x := by
  have hall : (allSortedRTrees (m + 1)).all
      (fun u ↦ checkCertForTree m u (appendixCert (m + 1) u)) = true := by
    interval_cases m
    · exact appendix1Cert_valid
    · exact appendix2Cert_valid
    · exact appendix3Cert_valid
    · exact appendix4Cert_valid
  obtain ⟨_, hcpos_list, hschur⟩ :=
    checkCertForTree_eq_true_iff.mp ((List.all_eq_true.mp hall) t ht)
  have hsz : t.size = m + 1 := by
    have hmem : ∀ u ∈ allSortedRTrees (m + 1), u.size = m + 1 := by
      interval_cases m <;> decide
    exact hmem t ht
  dsimp only
  set parent : Fin (m + 1) → Fin (m + 1) := fun i ↦
    if hi : 0 < i.val then
      ⟨t.toParentList.getD i.val 0,
        lt_trans (t.toParentList_getD_lt hi (by rw [hsz]; exact i.isLt)) i.isLt⟩
    else 0
  set c : Fin (m + 1) → ℤ := fun i ↦ (appendixCert (m + 1) t).getD i.val 0
  have hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val := fun i hi ↦ by
    simp only [parent, hi, ↓reduceDIte]
    exact t.toParentList_getD_lt hi (by rw [hsz]; exact i.isLt)
  have hp_match : ∀ i : Fin (m + 1), t.toParentList.getD i.val 0 = (parent i).val := fun i ↦ by
    dsimp only [parent]
    split_ifs with hi
    · rfl
    · rw [show i.val = 0 by omega]; cases t; rfl
  have hM : (shadowQuadMatrix parent c).PosDef :=
    posDef_shadowQuadMatrix_of_checkSchurPD parent c t.toParentList (appendixCert (m + 1) t)
      hp_match (fun _ ↦ rfl) hschur
  refine ⟨fun i hi ↦ ?_,
    hessian_posDef_and_min_pos_of_posDef (by omega) parent hpar c hM⟩
  simpa [c, show i.val - 1 + 1 = i.val by omega] using hcpos_list (i.val - 1) (by omega)

/-- **Unsolvability of all `(d, 0, V)` shadowing systems for `2 ≤ V ≤ 7`**: in any real inner
product space `E`, no lower-triangular shadowing system `sys : ShadowingSystem V` admits a nonzero
0-skeleton balanced solution satisfying `(s2)` and `(s3)`. -/
theorem no_balanced_shadowingSystem_of_le_seven
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : ℕ} (hV2 : 2 ≤ V) (hV7 : V ≤ 7) (sys : ShadowingSystem V) :
    ¬ ∃ r : Fin V → E,
      r ⟨0, by omega⟩ ≠ 0 ∧ IsZeroSkeletonBalanced r ∧ SatisfiesShadowingSystem sys r := by
  interval_cases V
  · exact no_balanced_solution_of_cert_all_trees (E := E) (m := 1) le_rfl smallCert2
      smallCert2_valid sys.parent sys.parent_lt
  · exact no_balanced_solution_of_cert_all_trees (E := E) (m := 2) (by omega) smallCert3
      smallCert3_valid sys.parent sys.parent_lt
  · exact no_balanced_solution_of_cert_all_trees (E := E) (m := 3) (by omega) appendix1Cert
      appendix1Cert_valid sys.parent sys.parent_lt
  · exact no_balanced_solution_of_cert_all_trees (E := E) (m := 4) (by omega) appendix2Cert
      appendix2Cert_valid sys.parent sys.parent_lt
  · exact no_balanced_solution_of_cert_all_trees (E := E) (m := 5) (by omega) appendix3Cert
      appendix3Cert_valid sys.parent sys.parent_lt
  · exact no_balanced_solution_of_cert_all_trees (E := E) (m := 6) (by omega) appendix4Cert
      appendix4Cert_valid sys.parent sys.parent_lt

/-- **Corollary `cor:7`** (`main.tex:666-668`): none of the `(d, h, V) = (3, 0, {5, 6, 7})`
normalized shadowing systems `(s2)`–`(43)` has a solution in `ℝ³`. -/
theorem cor_seven_no_solution_3D {V : ℕ} (hV : V = 5 ∨ V = 6 ∨ V = 7) (sys : ShadowingSystem V) :
    ¬ ∃ r : Fin V → EuclideanSpace ℝ (Fin 3),
      HasInitialConditions3D (by omega) r ∧
      IsZeroSkeletonBalanced r ∧
      SatisfiesShadowingSystem sys r := by
  rintro ⟨r, hinit, hbal, hsat⟩
  have hr0 : r ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) (hinit.1.symm.trans h0)
    simp [EuclideanSpace.single] at h1
  exact no_balanced_shadowingSystem_of_le_seven (by omega) (by omega) sys ⟨r, hr0, hbal, hsat⟩

end UnsolvabilityLeSeven

/-! ### 3. Minimal vertex and facet numbers (`V^U, V^S, V^*, F^U, F^S, F^*`) and equation `(e:1)` -/

section MinimalCounts

section MinimalCountsUnstable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimal number of vertices (`V^U_h` in `ℕ∞`) among full-dimensional convex polytopes in `E`
that are mono-unstable with respect to center-of-mass rule `cm`. -/
noncomputable def minVerticesMonoUnstable (cm : Set E → E) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
    IsMonoUnstable P (cm P) ∧ ((P.extremePoints ℝ).ncard : ℕ∞) = n}

theorem minVerticesMonoUnstable_def (cm : Set E → E) :
    minVerticesMonoUnstable cm =
      sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
        IsMonoUnstable P (cm P) ∧ ((P.extremePoints ℝ).ncard : ℕ∞) = n} := rfl

/-- Minimal number of facets (`F^U_h` in `ℕ∞`) among full-dimensional convex polytopes in `E`
that are mono-unstable with respect to center-of-mass rule `cm`. -/
noncomputable def minFacetsMonoUnstable (cm : Set E → E) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
    IsMonoUnstable P (cm P) ∧ ({F : Set E | IsFacet P F}.ncard : ℕ∞) = n}

theorem minFacetsMonoUnstable_def (cm : Set E → E) :
    minFacetsMonoUnstable cm =
      sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
        IsMonoUnstable P (cm P) ∧ ({F : Set E | IsFacet P F}.ncard : ℕ∞) = n} := rfl

end MinimalCountsUnstable

section MinimalCountsStable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A polytope `P` is **mono-stable** with respect to center of mass `o` if `S(P) = 1`
(`main.tex:121`). -/
def IsMonoStable (P : Set E) (o : E) : Prop :=
  stableEquilibriumCount P o = 1

theorem isMonoStable_def (P : Set E) (o : E) :
    IsMonoStable P o = (stableEquilibriumCount P o = 1) := rfl

@[simp]
theorem isMonoStable_iff {P : Set E} {o : E} :
    IsMonoStable P o ↔ stableEquilibriumCount P o = 1 := Iff.rfl

/-- A polytope `P` is **mono-monostatic** with respect to center of mass `o` if it has exactly one
stable and one unstable static equilibrium (`S(P) = 1` and `U(P) = 1`, `main.tex:155`). -/
def IsMonoMonostatic (P : Set E) (o : E) : Prop :=
  IsMonoStable P o ∧ IsMonoUnstable P o

theorem isMonoMonostatic_def (P : Set E) (o : E) :
    IsMonoMonostatic P o = (IsMonoStable P o ∧ IsMonoUnstable P o) := rfl

@[simp]
theorem isMonoMonostatic_iff {P : Set E} {o : E} :
    IsMonoMonostatic P o ↔ IsMonoStable P o ∧ IsMonoUnstable P o := Iff.rfl

/-- Minimal number of vertices (`V^S_h` in `ℕ∞`) among full-dimensional convex polytopes in `E`
that are mono-stable with respect to center-of-mass rule `cm`. -/
noncomputable def minVerticesMonoStable (cm : Set E → E) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
    IsMonoStable P (cm P) ∧ ((P.extremePoints ℝ).ncard : ℕ∞) = n}

theorem minVerticesMonoStable_def (cm : Set E → E) :
    minVerticesMonoStable cm =
      sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
        IsMonoStable P (cm P) ∧ ((P.extremePoints ℝ).ncard : ℕ∞) = n} := rfl

/-- Minimal number of vertices (`V^*_h` in `ℕ∞`) among full-dimensional convex polytopes in `E`
that are mono-monostatic with respect to center-of-mass rule `cm`. -/
noncomputable def minVerticesMonoMonostatic (cm : Set E → E) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
    IsMonoMonostatic P (cm P) ∧ ((P.extremePoints ℝ).ncard : ℕ∞) = n}

theorem minVerticesMonoMonostatic_def (cm : Set E → E) :
    minVerticesMonoMonostatic cm =
      sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
        IsMonoMonostatic P (cm P) ∧ ((P.extremePoints ℝ).ncard : ℕ∞) = n} := rfl

/-- Minimal number of facets (`F^S_h` in `ℕ∞`) among full-dimensional convex polytopes in `E`
that are mono-stable with respect to center-of-mass rule `cm`. -/
noncomputable def minFacetsMonoStable (cm : Set E → E) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
    IsMonoStable P (cm P) ∧ ({F : Set E | IsFacet P F}.ncard : ℕ∞) = n}

theorem minFacetsMonoStable_def (cm : Set E → E) :
    minFacetsMonoStable cm =
      sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
        IsMonoStable P (cm P) ∧ ({F : Set E | IsFacet P F}.ncard : ℕ∞) = n} := rfl

/-- Minimal number of facets (`F^*_h` in `ℕ∞`) among full-dimensional convex polytopes in `E`
that are mono-monostatic with respect to center-of-mass rule `cm`. -/
noncomputable def minFacetsMonoMonostatic (cm : Set E → E) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
    IsMonoMonostatic P (cm P) ∧ ({F : Set E | IsFacet P F}.ncard : ℕ∞) = n}

theorem minFacetsMonoMonostatic_def (cm : Set E → E) :
    minFacetsMonoMonostatic cm =
      sInf {n : ℕ∞ | ∃ P : Set E, IsPolytope P ∧ IsFullDimensional P ∧
        IsMonoMonostatic P (cm P) ∧ ({F : Set E | IsFacet P F}.ncard : ℕ∞) = n} := rfl

/-- Equation `(e:1)` (`main.tex:159-161`): `V^U_h ≤ V^*_h`. -/
theorem minVerticesMonoUnstable_le_minVerticesMonoMonostatic (cm : Set E → E) :
    minVerticesMonoUnstable cm ≤ minVerticesMonoMonostatic cm :=
  sInf_le_sInf fun _ ⟨P, hP, hfull, hmm, hcard⟩ ↦ ⟨P, hP, hfull, hmm.2, hcard⟩

/-- Equation `(e:1)` (`main.tex:159-161`): `V^S_h ≤ V^*_h`. -/
theorem minVerticesMonoStable_le_minVerticesMonoMonostatic (cm : Set E → E) :
    minVerticesMonoStable cm ≤ minVerticesMonoMonostatic cm :=
  sInf_le_sInf fun _ ⟨P, hP, hfull, hmm, hcard⟩ ↦ ⟨P, hP, hfull, hmm.1, hcard⟩

/-- Equation `(e:1)` (`main.tex:159-161`): `F^U_h ≤ F^*_h`. -/
theorem minFacetsMonoUnstable_le_minFacetsMonoMonostatic (cm : Set E → E) :
    minFacetsMonoUnstable cm ≤ minFacetsMonoMonostatic cm :=
  sInf_le_sInf fun _ ⟨P, hP, hfull, hmm, hcard⟩ ↦ ⟨P, hP, hfull, hmm.2, hcard⟩

/-- Equation `(e:1)` (`main.tex:159-161`): `F^S_h ≤ F^*_h`. -/
theorem minFacetsMonoStable_le_minFacetsMonoMonostatic (cm : Set E → E) :
    minFacetsMonoStable cm ≤ minFacetsMonoMonostatic cm :=
  sInf_le_sInf fun _ ⟨P, hP, hfull, hmm, hcard⟩ ↦ ⟨P, hP, hfull, hmm.1, hcard⟩

end MinimalCountsStable

end MinimalCounts

/-! ### 4. Main results: Theorem `thm:7` ($V^U_0 \ge 8$) and Lemma `lem:main` ($V^*_0 \ge 8$) -/

section MainLowerBounds

/-- Every full-dimensional convex polytope in a real normed space has at least
`Module.finrank ℝ E + 1` vertices. -/
theorem finrank_add_one_le_card_extremePoints_of_isFullDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsPolytope P) (hfull : IsFullDimensional P) :
    Module.finrank ℝ E + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  have hspan : affineSpan ℝ (P.extremePoints ℝ) = ⊤ := by
    rw [← affineSpan_convexHull, ← hP.convexHull_extremePoints]
    exact isFullDimensional_iff.mp hfull
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hspan
    simp at hspan
  obtain ⟨v₀, hv₀⟩ := hne
  have htop : vectorSpan ℝ (P.extremePoints ℝ) = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  let S : Finset E := hfin.toFinset.erase v₀
  have hgen : Submodule.span ℝ ((fun v ↦ v - v₀) '' (S : Set E)) = ⊤ := by
    rw [← htop, vectorSpan_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, hv, rfl⟩
      have hvP : v ∈ P.extremePoints ℝ := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hv)
      exact Submodule.subset_span ⟨v, hvP, v₀, hv₀, rfl⟩
    · rintro _ ⟨v, hv, w, hw, rfl⟩
      dsimp only
      have hmem : ∀ u ∈ P.extremePoints ℝ,
          u - v₀ ∈ Submodule.span ℝ ((fun x ↦ x - v₀) '' (S : Set E)) := fun u hu ↦ by
        by_cases huv : u = v₀
        · subst huv; simp
        · exact Submodule.subset_span
            ⟨u, Finset.mem_erase.mpr ⟨huv, hfin.mem_toFinset.mpr hu⟩, rfl⟩
      have hdiff : v -ᵥ w = (v - v₀) - (w - v₀) := by simp [vsub_eq_sub]
      rw [hdiff]
      exact Submodule.sub_mem _ (hmem v hv) (hmem w hw)
  have hle : Module.finrank ℝ E ≤ (S.image fun v ↦ v - v₀).card := by
    have hcard_le :
        Module.finrank ℝ (Submodule.span ℝ ((S.image fun v ↦ v - v₀) : Set E)) ≤
          (((S.image fun v ↦ v - v₀) : Set E)).toFinset.card :=
      finrank_span_le_card _
    have hto : (((S.image fun v ↦ v - v₀) : Set E)).toFinset = S.image fun v ↦ v - v₀ := by
      ext; simp
    rw [hto, Finset.coe_image, hgen, finrank_top] at hcard_le
    exact hcard_le
  have hScard : (S.image fun v ↦ v - v₀).card ≤ S.card := Finset.card_image_le
  have htot : S.card + 1 = (P.extremePoints ℝ).ncard := by
    rw [Finset.card_erase_add_one (hfin.mem_toFinset.mpr hv₀), ← Set.ncard_coe_finset,
      hfin.coe_toFinset]
  omega

/-- No convex polytope with `2 ≤ V ≤ 7` vertices in any real inner product space `E` is
mono-unstable with respect to its 0-skeleton centroid. -/
theorem no_monoUnstable_zeroSkeleton_of_card_le_seven
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (hP : IsPolytope P)
    (h2 : 2 ≤ (P.extremePoints ℝ).ncard) (h7 : (P.extremePoints ℝ).ncard ≤ 7) :
    ¬ IsMonoUnstable P (zeroSkeletonCentroid P) :=
  not_isMonoUnstable_zeroSkeleton_of_forall_unsolvable h2
    (no_balanced_shadowingSystem_of_le_seven h2 h7) hP rfl

/-- Every convex polytope with `2 ≤ V ≤ 7` vertices in any real inner product space `E` has at
least two nondegenerate unstable equilibria with respect to its 0-skeleton centroid. -/
theorem two_le_unstableEquilibriumCount_zeroSkeleton_of_card_le_seven
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (hP : IsPolytope P)
    (h2 : 2 ≤ (P.extremePoints ℝ).ncard) (h7 : (P.extremePoints ℝ).ncard ≤ 7) :
    2 ≤ unstableEquilibriumCount P (zeroSkeletonCentroid P) := by
  have hne : P.Nonempty := by
    obtain ⟨v, hv⟩ := (Set.ncard_pos hP.extremePoints_finite).mp (by omega : 0 < _)
    exact ⟨v, extremePoints_subset hv⟩
  have h1 := one_le_unstableEquilibriumCount hP hne (zeroSkeletonCentroid P)
  have hne1 : unstableEquilibriumCount P (zeroSkeletonCentroid P) ≠ 1 :=
    no_monoUnstable_zeroSkeleton_of_card_le_seven hP h2 h7
  omega

/-- **Theorem `thm:7` (universal dimension-free form)**: every full-dimensional convex polytope in a
real inner product space `E` with `1 ≤ Module.finrank ℝ E` that is mono-unstable for its 0-skeleton
centroid has at least 8 vertices. -/
theorem eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {P : Set E} (hP : IsPolytope P) (hfull : IsFullDimensional P)
    (hmono : IsMonoUnstable P (zeroSkeletonCentroid P)) :
    8 ≤ (P.extremePoints ℝ).ncard := by
  have h2 : 2 ≤ (P.extremePoints ℝ).ncard :=
    le_trans (by omega : 2 ≤ Module.finrank ℝ E + 1)
      (finrank_add_one_le_card_extremePoints_of_isFullDimensional hP hfull)
  by_contra hlt
  exact no_monoUnstable_zeroSkeleton_of_card_le_seven hP h2 (by omega) hmono

/-- **Theorem `thm:7` (3D vertex-count form, `main.tex:171-173`)**: every 3-dimensional convex
mono-unstable 0-skeleton polyhedron has at least 8 vertices. -/
theorem eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton_3D
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolytope P) (hfull : IsFullDimensional P)
    (hmono : IsMonoUnstable P (zeroSkeletonCentroid P)) :
    8 ≤ (P.extremePoints ℝ).ncard :=
  eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton
    (by rw [finrank_euclideanSpace_fin]; omega) hP hfull hmono

/-- **Theorem `thm:7` (`V^U_0 ≥ 8`, `main.tex:171-173`)**: the minimal vertex number `V^U_0` of a
3-dimensional convex mono-unstable 0-skeleton polyhedron is at least 8. -/
theorem eight_le_minVerticesMonoUnstable_zeroSkeleton :
    (8 : ℕ∞) ≤ minVerticesMonoUnstable (E := EuclideanSpace ℝ (Fin 3)) zeroSkeletonCentroid := by
  refine le_sInf ?_
  rintro n ⟨P, hP, hfull, hmono, rfl⟩
  exact Nat.cast_le.mpr (eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton_3D hP hfull hmono)

/-- **Lemma `lem:main` (universal 3D vertex-count form, `main.tex:175-177`)**: every 3-dimensional
convex mono-monostatic polyhedron with uniform point masses at its vertices has at least 8
vertices. -/
theorem eight_le_card_vertices_of_isMonoMonostatic_zeroSkeleton_3D
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolytope P) (hfull : IsFullDimensional P)
    (hmono : IsMonoMonostatic P (zeroSkeletonCentroid P)) :
    8 ≤ (P.extremePoints ℝ).ncard :=
  eight_le_card_vertices_of_isMonoUnstable_zeroSkeleton_3D hP hfull hmono.2

/-- **Lemma `lem:main` (`V^*_0 ≥ 8`, `main.tex:175-177`, paper title theorem)**: the minimal vertex
number `V^*_0` of a 3-dimensional convex mono-monostatic 0-skeleton polyhedron is at least 8,
deduced from Theorem `thm:7` via equation `(e:1)`. -/
theorem eight_le_minVerticesMonoMonostatic_zeroSkeleton :
    (8 : ℕ∞) ≤ minVerticesMonoMonostatic (E := EuclideanSpace ℝ (Fin 3)) zeroSkeletonCentroid :=
  le_trans eight_le_minVerticesMonoUnstable_zeroSkeleton
    (minVerticesMonoUnstable_le_minVerticesMonoMonostatic
      (E := EuclideanSpace ℝ (Fin 3)) zeroSkeletonCentroid)

end MainLowerBounds

/-! ### 5. Dual stable-equilibrium witness and boundary-case counterexample for
`README.md#formalization-notes` -/

section DualDegenerateWitness

/-- Vertices of a non-degenerate 3-simplex in `ℝ³` with centroid `0`, pairwise distinct vertex
distances (`√2, √10, √66, √106`), and pairwise distinct face distances (`1/√6, 1/√5, 1/√2, 1`),
whose facet `0` lies in `x = 1` and meets facet `1` (`x + y = 1`) with `⟪q_1 - q_0, q_1⟫ = 0`. -/
noncomputable def degenerateStableTetrahedronVerts : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![-3, 4, -9]
  | 1 => WithLp.toLp 2 ![1, -4, 7]
  | 2 => WithLp.toLp 2 ![1, 0, -1]
  | 3 => WithLp.toLp 2 ![1, 0, 3]

/-- Affine independence of `degenerateStableTetrahedronVerts`. -/
theorem degenerateStableTetrahedron_affineIndependent :
    AffineIndependent ℝ degenerateStableTetrahedronVerts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4), Fintype.linearIndependent_iff]
  intro g hg
  have hcoord (k : Fin 3) :
      (∑ i : {x : Fin 4 // x ≠ 0}, g i •
        (degenerateStableTetrahedronVerts i -ᵥ degenerateStableTetrahedronVerts 0)) k = 0 := by
    rw [hg]; rfl
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  simp only [huniv, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply,
    degenerateStableTetrahedronVerts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  rintro ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · change g ⟨1, by decide⟩ = 0; linarith
  · change g ⟨2, by decide⟩ = 0; linarith
  · change g ⟨3, by decide⟩ = 0; linarith

/-- The 3-simplex spanned by `degenerateStableTetrahedronVerts`. -/
noncomputable def degenerateStableTetrahedronSimplex :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨degenerateStableTetrahedronVerts, degenerateStableTetrahedron_affineIndependent⟩

private noncomputable def degenerateStableFaceVecExpected : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  | 2 => WithLp.toLp 2 ![-1 / 3, 1 / 6, 1 / 6]
  | 3 => WithLp.toLp 2 ![0, -2 / 5, -1 / 5]

private lemma degenerateStable_faceVec_eq (i : Fin 4) :
    faceVec (0 : EuclideanSpace ℝ (Fin 3))
      (degenerateStableTetrahedronSimplex.faceOpposite i).closedSimplex =
      degenerateStableFaceVecExpected i := by
  set s := degenerateStableTetrahedronSimplex
  set q := degenerateStableFaceVecExpected i
  have hq_norm_sq : ∀ j : Fin 4, j ≠ i → ⟪s.points j - q, q⟫ = 0 := by
    intro j hji
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hji |
        simp [s, q, degenerateStableTetrahedronSimplex, degenerateStableTetrahedronVerts,
          degenerateStableFaceVecExpected]
    all_goals norm_num
  have hq_mem : q ∈ affineSpan ℝ (s.faceOpposite i).closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, affineSpan_convexHull,
      Affine.Simplex.range_faceOpposite_points]
    have hcomb : ∃ w : Fin 4 → ℝ, w i = 0 ∧ (∑ j : Fin 4, w j = 1) ∧
        ∑ j : Fin 4, w j • s.points j = q := by
      fin_cases i
      · refine ⟨![0, 0, 3 / 4, 1 / 4], rfl, by simp [Fin.sum_univ_four]; norm_num, ?_⟩
        ext k; fin_cases k <;>
          simp [Fin.sum_univ_four, s, q, degenerateStableTetrahedronSimplex,
            degenerateStableTetrahedronVerts, degenerateStableFaceVecExpected] <;>
          norm_num
      · refine ⟨![1 / 8, 0, 3 / 8, 4 / 8], rfl, by simp [Fin.sum_univ_four]; norm_num, ?_⟩
        ext k; fin_cases k <;>
          simp [Fin.sum_univ_four, s, q, degenerateStableTetrahedronSimplex,
            degenerateStableTetrahedronVerts, degenerateStableFaceVecExpected] <;>
          norm_num
      · refine ⟨![1 / 3, 7 / 24, 0, 9 / 24], rfl, by simp [Fin.sum_univ_four]; norm_num, ?_⟩
        ext k; fin_cases k <;>
          simp [Fin.sum_univ_four, s, q, degenerateStableTetrahedronSimplex,
            degenerateStableTetrahedronVerts, degenerateStableFaceVecExpected] <;>
          norm_num
      · refine ⟨![1 / 4, 7 / 20, 8 / 20, 0], rfl, by simp [Fin.sum_univ_four]; norm_num, ?_⟩
        ext k; fin_cases k <;>
          simp [Fin.sum_univ_four, s, q, degenerateStableTetrahedronSimplex,
            degenerateStableTetrahedronVerts, degenerateStableFaceVecExpected] <;>
          norm_num
    obtain ⟨w, hwi, hw1, hwq⟩ := hcomb
    let S : Finset (Fin 4) := Finset.univ.erase i
    have hSw1 : ∑ j ∈ S, w j = 1 := by
      have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      rw [hwi, zero_add] at h; exact h.trans hw1
    have hSwq : ∑ j ∈ S, w j • s.points j = q := by
      have h := Finset.add_sum_erase Finset.univ (fun j ↦ w j • s.points j) (Finset.mem_univ i)
      rw [hwi, zero_smul, zero_add] at h; exact h.trans hwq
    have hSw1' : ∑ x ∈ S.attach, w x.1 = 1 :=
      (Finset.sum_attach S w).trans hSw1
    have haff :
        S.attach.affineCombination ℝ (fun x : S ↦ s.points x.1) (fun x : S ↦ w x.1) = q := by
      rw [S.attach.affineCombination_eq_linear_combination _ _ hSw1']
      exact (Finset.sum_attach S (fun j ↦ w j • s.points j)).trans hSwq
    rw [← haff]
    refine (affineSpan_le.mpr ?_) (affineCombination_mem_affineSpan hSw1' _)
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact subset_affineSpan ℝ _ ⟨j, Finset.ne_of_mem_erase hj, rfl⟩
  have horth : (0 : EuclideanSpace ℝ (Fin 3)) - q ∈
      (vectorSpan ℝ (s.faceOpposite i).closedSimplex)ᗮ := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan, Affine.Simplex.range_faceOpposite_points, vectorSpan_def,
      Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (p := fun v _ ↦ ⟪v, 0 - q⟫ = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hv
    rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    dsimp only
    have hsub : s.points j -ᵥ s.points k = (s.points j - q) - (s.points k - q) := by
      simp [vsub_eq_sub]
    rw [zero_sub, hsub, inner_neg_right, inner_sub_left, hq_norm_sq j hj, hq_norm_sq k hk,
      sub_self, neg_zero]
  rw [faceVec_def, faceProj_eq_of_mem_affineSpan_of_sub_mem_orthogonal hq_mem horth, sub_zero]

/-- **Dual boundary-case counterexample & stable-equilibrium non-vacuity witness**:
`degenerateStableTetrahedronSimplex` is a full-dimensional 3-simplex in `ℝ³` whose vertex centroid
(and homogeneous volume centroid) is `0 ∈ interior P`, with pairwise distinct vertex distances AND
pairwise distinct face distances, such that:
- facet `0` is strictly shadowed by no other facet and carries a weak stable equilibrium, yet fails
  to carry a nondegenerate stable equilibrium (`⟪q_1 - q_0, q_1⟫ = 0`), witnessing the dual
  right-angle boundary erratum for `lem:1_dual` / `lem:2_dual`, and
- facet `2` (closest facet to `0`) carries a genuine nondegenerate stable equilibrium. -/
theorem degenerateStableTetrahedron_witness :
    let s := degenerateStableTetrahedronSimplex
    let P := s.closedSimplex
    IsPolytope P ∧
    IsFullDimensional P ∧
    s.centroid = 0 ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P ∧
    (∀ i j : Fin 4, i ≠ j → ‖s.points i‖ ≠ ‖s.points j‖) ∧
    (∀ i j : Fin 4, i ≠ j →
      ‖faceVec 0 (s.faceOpposite i).closedSimplex‖ ≠
        ‖faceVec 0 (s.faceOpposite j).closedSimplex‖) ∧
    (∀ j : Fin 4, j ≠ 0 →
      ¬ FaceShadows (faceVec 0 (s.faceOpposite 0).closedSimplex)
          (faceVec 0 (s.faceOpposite j).closedSimplex)) ∧
    IsWeakStableEquilibrium P 0 (s.faceOpposite 0).closedSimplex ∧
    ¬ IsStableEquilibrium P 0 (s.faceOpposite 0).closedSimplex ∧
    IsStableEquilibrium P 0 (s.faceOpposite 2).closedSimplex := by
  dsimp only
  set s := degenerateStableTetrahedronSimplex
  set P := s.closedSimplex
  have hP : IsPolytope P := isPolytope_closedSimplex s
  have hfull : IsFullDimensional P := by
    rw [isFullDimensional_iff, show P = s.closedSimplex from rfl,
      Affine.Simplex.closedSimplex_def, affineSpan_convexHull,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨s.points 0, subset_affineSpan ℝ (Set.range s.points) (Set.mem_range_self 0)⟩]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin 4),
      finrank_euclideanSpace_fin]
  have hcent : s.centroid = 0 := by
    rw [s.centroid_eq_smul_sum]
    have hsum : ∑ i : Fin 4, s.points i = 0 := by
      ext k; fin_cases k <;>
        simp [Fin.sum_univ_four, s, degenerateStableTetrahedronSimplex,
          degenerateStableTetrahedronVerts] <;>
        norm_num
    rw [hsum, smul_zero]
  have h0int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P := by
    rw [← hcent]
    exact simplex_centroid_mem_interior s (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hvnorm : ∀ i : Fin 4, ‖s.points i‖ ^ 2 = ![(106 : ℝ), 66, 2, 10] i := fun i ↦ by
    fin_cases i <;>
      (simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, s, degenerateStableTetrahedronSimplex,
        degenerateStableTetrahedronVerts]; norm_num)
  have hvdist : ∀ i j : Fin 4, i ≠ j → ‖s.points i‖ ≠ ‖s.points j‖ := fun i j hij heq ↦ by
    have hsq : ‖s.points i‖ ^ 2 = ‖s.points j‖ ^ 2 := by rw [heq]
    rw [hvnorm i, hvnorm j] at hsq
    fin_cases i <;> fin_cases j <;> simp_all
  have hqnorm : ∀ i : Fin 4,
      ‖faceVec 0 (s.faceOpposite i).closedSimplex‖ ^ 2 = ![(1 : ℝ), 1 / 2, 1 / 6, 1 / 5] i := by
    intro i; rw [degenerateStable_faceVec_eq i]
    fin_cases i <;>
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, degenerateStableFaceVecExpected] <;>
      norm_num
  have hqdist : ∀ i j : Fin 4, i ≠ j →
      ‖faceVec 0 (s.faceOpposite i).closedSimplex‖ ≠
        ‖faceVec 0 (s.faceOpposite j).closedSimplex‖ := fun i j hij heq ↦ by
    have hsq : ‖faceVec 0 (s.faceOpposite i).closedSimplex‖ ^ 2 =
        ‖faceVec 0 (s.faceOpposite j).closedSimplex‖ ^ 2 := by rw [heq]
    rw [hqnorm i, hqnorm j] at hsq
    fin_cases i <;> fin_cases j <;> norm_num at hsq <;> exact hij rfl
  have hnot_sh0 : ∀ j : Fin 4, j ≠ 0 →
      ¬ FaceShadows (faceVec 0 (s.faceOpposite 0).closedSimplex)
          (faceVec 0 (s.faceOpposite j).closedSimplex) := by
    intro j hj
    rw [faceShadows_iff, degenerateStable_faceVec_eq 0, degenerateStable_faceVec_eq j,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases j
    · exact absurd rfl hj
    · simp [degenerateStableFaceVecExpected]; norm_num
    · simp [degenerateStableFaceVecExpected]; norm_num
    · simp [degenerateStableFaceVecExpected]; norm_num
  have hweak0 : IsWeakStableEquilibrium P 0 (s.faceOpposite 0).closedSimplex := by
    rw [isWeakStableEquilibrium_iff_forall_not_faceShadows hP h0int (simplex_facet_isFacet s 0)]
    intro G hG hG0
    obtain ⟨j, rfl⟩ := (isFacet_closedSimplex_iff s).mp hG
    exact hnot_sh0 j (fun h ↦ hG0 (by rw [h]))
  have hnot_stab0 : ¬ IsStableEquilibrium P 0 (s.faceOpposite 0).closedSimplex := by
    rw [isStableEquilibrium_iff_forall_not_weakFaceShadows hP h0int (simplex_facet_isFacet s 0)]
    intro hall
    refine hall (s.faceOpposite 1).closedSimplex (simplex_facet_isFacet s 1)
      (fun h ↦ absurd (faceOpposite_closedSimplex_injective s h) (by decide)) ?_
    rw [weakFaceShadows_iff, degenerateStable_faceVec_eq 0, degenerateStable_faceVec_eq 1,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [degenerateStableFaceVecExpected]; norm_num
  have hstab2 : IsStableEquilibrium P 0 (s.faceOpposite 2).closedSimplex := by
    rw [isStableEquilibrium_iff_forall_not_weakFaceShadows hP h0int (simplex_facet_isFacet s 2)]
    intro G hG hG2 hsh
    obtain ⟨j, rfl⟩ := (isFacet_closedSimplex_iff s).mp hG
    have hj2 : j ≠ 2 := fun h ↦ hG2 (by rw [h])
    have hqne : faceVec 0 (s.faceOpposite 2).closedSimplex ≠
        faceVec 0 (s.faceOpposite j).closedSimplex := fun h ↦
      hqdist 2 j hj2.symm (congrArg norm h)
    have hlt := norm_lt_of_weakFaceShadows hqne hsh
    have hsq : ‖faceVec 0 (s.faceOpposite j).closedSimplex‖ ^ 2 <
        ‖faceVec 0 (s.faceOpposite 2).closedSimplex‖ ^ 2 := by
      nlinarith [norm_nonneg (faceVec 0 (s.faceOpposite j).closedSimplex),
        norm_nonneg (faceVec 0 (s.faceOpposite 2).closedSimplex)]
    rw [hqnorm j, hqnorm 2] at hsq
    fin_cases j <;> norm_num at hsq
  exact ⟨hP, hfull, hcent, h0int, hvdist, hqdist, hnot_sh0, hweak0, hnot_stab0, hstab2⟩

end DualDegenerateWitness

end Papers.arxiv_2103_12769
