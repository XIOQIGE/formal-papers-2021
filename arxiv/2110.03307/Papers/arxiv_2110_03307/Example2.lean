module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long
   Li, Hua Wang, Xiao-Dong Zhang, "Subtrees and BC-subtrees of maximum degree no more than k in
   trees", arXiv:2110.03307 (v1), https://arxiv.org/abs/2110.03307. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03307.Example2Defs

import Mathlib.Tactic.Ring

/-!
# Worked Example 2 for Degree-Bounded BC-Subtree Enumeration

Formalizes Section 6, Example 2 (`\label{sec:algoforimplementanddiscuss}`, Figs. 2–4,
L1045–1101) of `ESandBCsdegk.tex` (`arXiv:2110.03307v1`) on
the 15-vertex tree `ex2Tree` (`k = 3`).

## Main declarations

- **Odd/even rooted generating functions and counts at `I`** (L1095, L1099):
  `ex2_oddRootGenFun_0`..`ex2_oddRootGenFun_3`, `ex2_evenRootGenFun_0`..`ex2_evenRootGenFun_3`,
  `ex2_oddRootCount_1`..`ex2_oddRootCount_3`, `ex2_evenRootCount_0`..`ex2_evenRootCount_3`.
- **BC-subtree generating functions and counts** (L1097, L1099, L1101):
  `ex2_bcGenFun`, `ex2_bcEdgeGenFun`, `ex2_bcCount` (`= 146`),
  `ex2_bcGenFunVert`, `ex2_bcCountVert` (`= 120`).
- **Two-vertex BC-subtree generating function, count, and refutation** (L1097, L1099):
  `ex2_bcGenFunTwoVerts`, `ex2_bcCountTwoVerts` (`= 66`),
  `ex2_bcGenFunTwoVerts_paper_formula_ne`, `ex2_bcCountTwoVerts_ne_paper`.

## Formalization notes

See `Papers/arxiv-2110.03307/README.md` (`## Formalization Notes`) regarding the discrepancy
in `F_{BC_{≤ 3}}(T; (1, 0, 0, 0; y, 0, 0, 0), z; A, K)` (`66` vs `42`, L1097, L1099).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

section Ex2Eval

variable {R : Type*} [CommSemiring R]

/-! ### 1. Intermediate Vectors and Contraction Transitions -/

private def w0 : Fin 4 → R := ex2Vec 1 0 0 0
private def e0 (y : R) : Fin 4 → R := ex2Vec y 0 0 0
private def w1 (y z : R) : Fin 4 → R := ex2Vec 1 (y * z) 0 0
private def w2 (y z : R) : Fin 4 → R := ex2Vec 1 (2 * y * z) (y ^ 2 * z ^ 2) 0
private def e2 (y z : R) : Fin 4 → R := ex2Vec y (y ^ 2 * z ^ 2) 0 0
private def w3 (y z : R) : Fin 4 → R :=
  ex2Vec 1 (3 * y * z) (3 * y ^ 2 * z ^ 2) (y ^ 3 * z ^ 3)
private def eE4 (y z : R) : Fin 4 → R :=
  ex2Vec y (4 * y ^ 2 * z ^ 2 + 3 * y ^ 3 * z ^ 3) (3 * y ^ 3 * z ^ 4 + 3 * y ^ 4 * z ^ 5) 0
private def wI1 (y z : R) : Fin 4 → R :=
  ex2Vec 1 (2 * y * z + y ^ 2 * z ^ 3) (y ^ 2 * z ^ 2 + y ^ 3 * z ^ 4) 0
private def eI1 (y z : R) : Fin 4 → R := ex2Vec y (3 * y ^ 2 * z ^ 2 + 3 * y ^ 3 * z ^ 3) 0 0
private def wIAEI (y z : R) : Fin 4 → R :=
  ex2Vec 1
    (y * z + 4 * y ^ 2 * z ^ 3 + 3 * y ^ 3 * z ^ 4 + 3 * y ^ 3 * z ^ 5 + 3 * y ^ 4 * z ^ 6)
    0 0
private def wInoJ (y z : R) : Fin 4 → R :=
  ex2Vec 1 (2 * y * z + 5 * y ^ 2 * z ^ 3 + 3 * y ^ 3 * z ^ 4 + 3 * y ^ 3 * z ^ 5 +
      3 * y ^ 4 * z ^ 6)
    (y ^ 2 * z ^ 2 + 5 * y ^ 3 * z ^ 4 + 3 * y ^ 4 * z ^ 5 + 7 * y ^ 4 * z ^ 6 +
      6 * y ^ 5 * z ^ 7 + 3 * y ^ 5 * z ^ 8 + 3 * y ^ 6 * z ^ 9)
    0
private def eIFinal (y z : R) : Fin 4 → R :=
  ex2Vec y (6 * y ^ 2 * z ^ 2 + 6 * y ^ 3 * z ^ 3)
    (9 * y ^ 3 * z ^ 4 + 18 * y ^ 4 * z ^ 5 + 9 * y ^ 5 * z ^ 6) 0
private def wIFinal (y z : R) : Fin 4 → R :=
  ex2Vec 1 (3 * y * z + 5 * y ^ 2 * z ^ 3 + 3 * y ^ 3 * z ^ 4 + 3 * y ^ 3 * z ^ 5 +
      3 * y ^ 4 * z ^ 6)
    (3 * y ^ 2 * z ^ 2 + 10 * y ^ 3 * z ^ 4 + 6 * y ^ 4 * z ^ 5 + 10 * y ^ 4 * z ^ 6 +
      9 * y ^ 5 * z ^ 7 + 3 * y ^ 5 * z ^ 8 + 3 * y ^ 6 * z ^ 9)
    (y ^ 3 * z ^ 3 + 5 * y ^ 4 * z ^ 5 + 3 * y ^ 5 * z ^ 6 + 7 * y ^ 5 * z ^ 7 +
      6 * y ^ 6 * z ^ 8 + 3 * y ^ 6 * z ^ 9 + 3 * y ^ 7 * z ^ 10)

private lemma c_w0_e0 (y z : R) :
    contractStep (w0 : Fin 4 → R) (z * sumLe (e0 y) 1) = w1 y z := by
  simp only [w0, e0, w1, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_w1_e0 (y z : R) :
    contractStep (w1 y z) (z * sumLe (e0 y) 1) = w2 y z := by
  simp only [w1, e0, w2, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_w2_e0 (y z : R) :
    contractStep (w2 y z) (z * sumLe (e0 y) 1) = w3 y z := by
  simp only [w2, e0, w3, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_e0_w0 (y z : R) :
    contractStep (e0 y) (z * sumPosLe (w0 : Fin 4 → R) 1) = e0 y := by
  simp only [e0, w0, sumPosLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_e0_w1 (y z : R) :
    contractStep (e0 y) (z * sumPosLe (w1 y z) 1) = e2 y z := by
  simp only [e0, w1, e2, sumPosLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_e2_w3 (y z : R) :
    contractStep (e2 y z) (z * sumPosLe (w3 y z) 1) = eE4 y z := by
  simp only [e2, w3, eE4, sumPosLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_w1_e2 (y z : R) :
    contractStep (w1 y z) (z * sumLe (e2 y z) 1) = wI1 y z := by
  simp only [w1, e2, wI1, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_e0_w3 (y z : R) :
    contractStep (e0 y) (z * sumPosLe (w3 y z) 1) = eI1 y z := by
  simp only [e0, w3, eI1, sumPosLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_w0_eE4 (y z : R) :
    contractStep (w0 : Fin 4 → R) (z * sumLe (eE4 y z) 1) = wIAEI y z := by
  simp only [w0, eE4, wIAEI, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_wIAEI_e2 (y z : R) :
    contractStep (wIAEI y z) (z * sumLe (e2 y z) 1) = wInoJ y z := by
  simp only [wIAEI, e2, wInoJ, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_eI1_w3 (y z : R) :
    contractStep (eI1 y z) (z * sumPosLe (w3 y z) 1) = eIFinal y z := by
  simp only [eI1, w3, eIFinal, sumPosLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_wI1_eE4 (y z : R) :
    contractStep (wI1 y z) (z * sumLe (eE4 y z) 1) = wIFinal y z := by
  simp only [wI1, eE4, wIFinal, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_wInoJ_e0 (y z : R) :
    contractStep (wInoJ y z) (z * sumLe (e0 y) 1) = wIFinal y z := by
  simp only [wInoJ, e0, wIFinal, sumLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

private lemma c_eIFinal_w0 (y z : R) :
    contractStep (eIFinal y z) (z * sumPosLe (w0 : Fin 4 → R) 1) = eIFinal y z := by
  simp only [eIFinal, w0, sumPosLe_ex2Vec_1, contractStep_ex2Vec]
  apply ex2Vec_ext <;> ring

/-! ### 2. Sector Finsets, Tree Proofs, and Branch-Peeling Helpers -/

private abbrev S_full : Finset Ex2Vert := Finset.univ
private abbrev S_A : Finset Ex2Vert := {.A, .B, .C, .D}
private abbrev S_ACD : Finset Ex2Vert := {.A, .C, .D}
private abbrev S_AD : Finset Ex2Vert := {.A, .D}
private abbrev S_EFGH : Finset Ex2Vert := {.E, .F, .G, .H}
private abbrev S_EGH : Finset Ex2Vert := {.E, .G, .H}
private abbrev S_GH : Finset Ex2Vert := {.G, .H}
private abbrev S_E : Finset Ex2Vert := {.A, .B, .C, .D, .E, .F, .G, .H}
private abbrev S_K : Finset Ex2Vert := {.K, .L, .M, .N, .P}
private abbrev S_KMNP : Finset Ex2Vert := {.K, .M, .N, .P}
private abbrev S_KNP : Finset Ex2Vert := {.K, .N, .P}
private abbrev S_NP : Finset Ex2Vert := {.N, .P}
private abbrev S_IJ : Finset Ex2Vert := {.I, .J}
private abbrev S_I : Finset Ex2Vert := {.I, .J, .K, .L, .M, .N, .P}
private abbrev S_noJ : Finset Ex2Vert := {.A, .B, .C, .D, .E, .F, .G, .H, .I, .K, .L, .M, .N, .P}
private abbrev S_AEI : Finset Ex2Vert := {.A, .B, .C, .D, .E, .F, .G, .H, .I}
private abbrev S_path : Finset Ex2Vert := {.A, .E, .I, .K}

private lemma hTree_full : (ex2Tree.induce (S_full : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_univ ex2Tree_isTree
private lemma hTree_E : (ex2Tree.induce (S_E : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_full (u := .I) (v := .E)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_I : (ex2Tree.induce (S_I : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_full (u := .E) (v := .I)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_A : (ex2Tree.induce (S_A : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_E (u := .E) (v := .A)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_EFGH : (ex2Tree.induce (S_EFGH : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_E (u := .A) (v := .E)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_K : (ex2Tree.induce (S_K : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_I (u := .I) (v := .K)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_IJ : (ex2Tree.induce (S_IJ : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_I (u := .K) (v := .I)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_noJ : (ex2Tree.induce (S_noJ : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_full (u := .J) (v := .I)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_AEI : (ex2Tree.induce (S_AEI : Set Ex2Vert)).IsTree :=
  ex2_isTree_induce_sector_finset (by decide) hTree_noJ (u := .K) (v := .I)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma hTree_ACD : (ex2Tree.induce (S_ACD : Set Ex2Vert)).IsTree :=
  ex2_isTree_erase_eq hTree_A (u := .B) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
private lemma hTree_AD : (ex2Tree.induce (S_AD : Set Ex2Vert)).IsTree :=
  ex2_isTree_erase_eq hTree_ACD (u := .C) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
private lemma hTree_EGH : (ex2Tree.induce (S_EGH : Set Ex2Vert)).IsTree :=
  ex2_isTree_erase_eq hTree_EFGH (u := .F) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
private lemma hTree_GH : (ex2Tree.induce (S_GH : Set Ex2Vert)).IsTree :=
  ex2_isTree_erase_eq hTree_EGH (u := .E) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
private lemma hTree_KMNP : (ex2Tree.induce (S_KMNP : Set Ex2Vert)).IsTree :=
  ex2_isTree_erase_eq hTree_K (u := .L) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
private lemma hTree_KNP : (ex2Tree.induce (S_KNP : Set Ex2Vert)).IsTree :=
  ex2_isTree_erase_eq hTree_KMNP (u := .M) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
private lemma hTree_NP : (ex2Tree.induce (S_NP : Set Ex2Vert)).IsTree :=
  ex2_isTree_erase_eq hTree_KNP (u := .K) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide)

private def AtRoot (S : Finset Ex2Vert) (z : R) (fo fe : Ex2Vert → Fin 4 → R)
    (r : Ex2Vert) (hr : r ∈ S) (wo we : Fin 4 → R) : Prop :=
  (∀ j : Fin 4, oddRootGenFun (ex2Tree.induce (S : Set Ex2Vert)) 3
      (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun _ ↦ z) ⟨r, hr⟩ j = wo j) ∧
  (∀ j : Fin 4, evenRootGenFun (ex2Tree.induce (S : Set Ex2Vert)) 3
      (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun _ ↦ z) ⟨r, hr⟩ j = we j)

private lemma atRoot_step {S : Finset Ex2Vert} (S' : Finset Ex2Vert)
    (hS : (ex2Tree.induce (S : Set Ex2Vert)).IsTree) {u v r : Ex2Vert} (hu : u ∈ S) (hv : v ∈ S)
    (hS' : S' = S.erase u) (hr0 : r ∈ S) (hr : r ∈ S')
    (hleaf : (ex2Tree.induce (S : Set Ex2Vert)).IsLeaf ⟨u, hu⟩)
    (hadj : (ex2Tree.induce (S : Set Ex2Vert)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (z : R) (fo fe fo' fe' : Ex2Vert → Fin 4 → R) (wo we : Fin 4 → R)
    (hfo : ex2UpdVert fo v (contractStep (fo v) (z * sumLe (fe u) 1)) = fo')
    (hfe : ex2UpdVert fe v (contractStep (fe v) (z * sumPosLe (fo u) 1)) = fe')
    (h : AtRoot S' z fo' fe' r hr wo we) :
    AtRoot S z fo fe r hr0 wo we := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [ex2_induce_oddRootGenFun_step hS hu hv hS' hr0 hr hleaf hadj 3 fo fe (fun _ ↦ z) j,
      hfo, hfe]
    exact h.1 j
  · rw [ex2_induce_evenRootGenFun_step hS hu hv hS' hr0 hr hleaf hadj 3 fo fe (fun _ ↦ z) j,
      hfo, hfe]
    exact h.2 j

private lemma atRoot_singleton_val {S : Finset Ex2Vert} {r : Ex2Vert} (hr : r ∈ S)
    (hsub : ∀ x : Ex2Vert, x ∈ S → x = r) (z : R) (fo fe : Ex2Vert → Fin 4 → R)
    {wo we : Fin 4 → R} (h1 : fo r = wo) (h2 : fe r = we) :
    AtRoot S z fo fe r hr wo we := by
  have _ : Subsingleton S := ⟨fun x y ↦ Subtype.ext ((hsub x.1 x.2).trans (hsub y.1 y.2).symm)⟩
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [oddRootGenFun_of_subsingleton, h1]
  · rw [evenRootGenFun_of_subsingleton, h2]

private abbrev fo0 : Ex2Vert → Fin 4 → R := ex2Assign w0 w0 w0 w0 w0 w0 (w0 : Fin 4 → R)
private abbrev fe0 (y : R) : Ex2Vert → Fin 4 → R :=
  ex2Assign (e0 y) (e0 y) (e0 y) (e0 y) (e0 y) (e0 y) (e0 y)

private lemma hinit1 : (fun _ : Ex2Vert ↦ initVec 3 (1 : R)) = fo0 := by
  rw [initVec_3_eq_ex2Vec]; ext x; cases x <;> rfl

private lemma hinit2 (y : R) : (fun _ : Ex2Vert ↦ initVec 3 y) = fe0 y := by
  rw [initVec_3_eq_ex2Vec]; ext x; cases x <;> rfl

private lemma atRoot_init_singleton (r : Ex2Vert) (y z : R) :
    AtRoot {r} z fo0 (fe0 y) r (Finset.mem_singleton_self r) w0 (e0 y) :=
  atRoot_singleton_val (Finset.mem_singleton_self r) (fun _ h ↦ Finset.mem_singleton.mp h)
    z fo0 (fe0 y) (by cases r <;> rfl) (by cases r <;> rfl)

private lemma peel_BCD_atRoot {S0 : Finset Ex2Vert} (S1 S2 S3 : Finset Ex2Vert)
    (hS0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsTree)
    (h1 : S1 = S0.erase .B) (h2 : S2 = S1.erase .C) (h3 : S3 = S2.erase .D)
    (hB : .B ∈ S0) (hC : .C ∈ S1) (hD : .D ∈ S2)
    (hA0 : .A ∈ S0) (hA1 : .A ∈ S1) (hA2 : .A ∈ S2)
    (hAB : ex2Tree.Adj .B .A) (hAC : ex2Tree.Adj .C .A) (hAD : ex2Tree.Adj .D .A)
    (hL0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsLeaf ⟨.B, hB⟩)
    (hL1 : (ex2Tree.induce (S1 : Set Ex2Vert)).IsLeaf ⟨.C, hC⟩)
    (hL2 : (ex2Tree.induce (S2 : Set Ex2Vert)).IsLeaf ⟨.D, hD⟩)
    {r : Ex2Vert} (hr0 : r ∈ S0) (hr1 : r ∈ S1) (hr2 : r ∈ S2) (hr3 : r ∈ S3)
    (y z : R) (vE vG vI vK vN eE eG eI eK eN : Fin 4 → R) (wo we : Fin 4 → R)
    (h : AtRoot S3 z (ex2Assign (w3 y z) vE vG vI vK vN (w0 : Fin 4 → R))
      (ex2Assign (e0 y) eE eG eI eK eN (e0 y)) r hr3 wo we) :
    AtRoot S0 z (ex2Assign w0 vE vG vI vK vN (w0 : Fin 4 → R))
      (ex2Assign (e0 y) eE eG eI eK eN (e0 y)) r hr0 wo we := by
  have hS1 := ex2_isTree_erase_eq hS0 hB hL0 h1
  have hS2 := ex2_isTree_erase_eq hS1 hC hL1 h2
  refine atRoot_step S1 hS0 hB hA0 h1 (r := r) hr0 hr1 hL0 hAB z _ _ _ _ _ _
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_B, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_B, c_e0_w0]; rfl) ?_
  refine atRoot_step S2 hS1 hC hA1 h2 (r := r) hr1 hr2 hL1 hAC z _ _ _ _ _ _
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_C, c_w1_e0]; rfl)
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_C, c_e0_w0]; rfl) ?_
  exact atRoot_step S3 hS2 hD hA2 h3 (r := r) hr2 hr3 hL2 hAD z _ _ _ _ _ _
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_D, c_w2_e0])
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_D, c_e0_w0]) h

private lemma peel_FHG_atRoot {S0 : Finset Ex2Vert} (S1 S2 S3 : Finset Ex2Vert)
    (hS0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsTree)
    (h1 : S1 = S0.erase .F) (h2 : S2 = S1.erase .H) (h3 : S3 = S2.erase .G)
    (hF : .F ∈ S0) (hH : .H ∈ S1) (hG2 : .G ∈ S2)
    (hE0 : .E ∈ S0) (hG1 : .G ∈ S1) (hE2 : .E ∈ S2)
    (hFE : ex2Tree.Adj .F .E) (hHG : ex2Tree.Adj .H .G) (hGE : ex2Tree.Adj .G .E)
    (hL0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsLeaf ⟨.F, hF⟩)
    (hL1 : (ex2Tree.induce (S1 : Set Ex2Vert)).IsLeaf ⟨.H, hH⟩)
    (hL2 : (ex2Tree.induce (S2 : Set Ex2Vert)).IsLeaf ⟨.G, hG2⟩)
    {r : Ex2Vert} (hr0 : r ∈ S0) (hr1 : r ∈ S1) (hr2 : r ∈ S2) (hr3 : r ∈ S3)
    (y z : R) (vA vI vK vN eA eI eK eN : Fin 4 → R) (wo we : Fin 4 → R)
    (h : AtRoot S3 z (ex2Assign vA (w2 y z) (w1 y z) vI vK vN (w0 : Fin 4 → R))
      (ex2Assign eA (e2 y z) (e0 y) eI eK eN (e0 y)) r hr3 wo we) :
    AtRoot S0 z (ex2Assign vA w0 w0 vI vK vN (w0 : Fin 4 → R))
      (ex2Assign eA (e0 y) (e0 y) eI eK eN (e0 y)) r hr0 wo we := by
  have hS1 := ex2_isTree_erase_eq hS0 hF hL0 h1
  have hS2 := ex2_isTree_erase_eq hS1 hH hL1 h2
  refine atRoot_step S1 hS0 hF hE0 h1 (r := r) hr0 hr1 hL0 hFE z _ _ _ _ _ _
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_F, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_F, c_e0_w0]; rfl) ?_
  refine atRoot_step S2 hS1 hH hG1 h2 (r := r) hr1 hr2 hL1 hHG z _ _ _ _ _ _
    (by simp only [ex2UpdVert_G, ex2Assign_G, ex2Assign_H, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_G, ex2Assign_G, ex2Assign_H, c_e0_w0]; rfl) ?_
  exact atRoot_step S3 hS2 hG2 hE2 h3 (r := r) hr2 hr3 hL2 hGE z _ _ _ _ _ _
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_G, c_w1_e0])
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_G, c_e0_w1]) h

private lemma peel_LMPN_atRoot {S0 : Finset Ex2Vert} (S1 S2 S3 S4 : Finset Ex2Vert)
    (hS0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsTree)
    (h1 : S1 = S0.erase .L) (h2 : S2 = S1.erase .M)
    (h3 : S3 = S2.erase .P) (h4 : S4 = S3.erase .N)
    (hL : .L ∈ S0) (hM : .M ∈ S1) (hP : .P ∈ S2) (hN3 : .N ∈ S3)
    (hK0 : .K ∈ S0) (hK1 : .K ∈ S1) (hN2 : .N ∈ S2) (hK3 : .K ∈ S3)
    (hLK : ex2Tree.Adj .L .K) (hMK : ex2Tree.Adj .M .K)
    (hPN : ex2Tree.Adj .P .N) (hNK : ex2Tree.Adj .N .K)
    (hL0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsLeaf ⟨.L, hL⟩)
    (hL1 : (ex2Tree.induce (S1 : Set Ex2Vert)).IsLeaf ⟨.M, hM⟩)
    (hL2 : (ex2Tree.induce (S2 : Set Ex2Vert)).IsLeaf ⟨.P, hP⟩)
    (hL3 : (ex2Tree.induce (S3 : Set Ex2Vert)).IsLeaf ⟨.N, hN3⟩)
    {r : Ex2Vert} (hr0 : r ∈ S0) (hr1 : r ∈ S1) (hr2 : r ∈ S2) (hr3 : r ∈ S3) (hr4 : r ∈ S4)
    (y z : R) (vA vE vG vI eA eE eG eI : Fin 4 → R) (wo we : Fin 4 → R)
    (h : AtRoot S4 z (ex2Assign vA vE vG vI (w3 y z) (w1 y z) (w0 : Fin 4 → R))
      (ex2Assign eA eE eG eI (e2 y z) (e0 y) (e0 y)) r hr4 wo we) :
    AtRoot S0 z (ex2Assign vA vE vG vI w0 w0 (w0 : Fin 4 → R))
      (ex2Assign eA eE eG eI (e0 y) (e0 y) (e0 y)) r hr0 wo we := by
  have hS1 := ex2_isTree_erase_eq hS0 hL hL0 h1
  have hS2 := ex2_isTree_erase_eq hS1 hM hL1 h2
  have hS3 := ex2_isTree_erase_eq hS2 hP hL2 h3
  refine atRoot_step S1 hS0 hL hK0 h1 (r := r) hr0 hr1 hL0 hLK z _ _ _ _ _ _
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_L, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_L, c_e0_w0]; rfl) ?_
  refine atRoot_step S2 hS1 hM hK1 h2 (r := r) hr1 hr2 hL1 hMK z _ _ _ _ _ _
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_M, c_w1_e0]; rfl)
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_M, c_e0_w0]; rfl) ?_
  refine atRoot_step S3 hS2 hP hN2 h3 (r := r) hr2 hr3 hL2 hPN z _ _ _ _ _ _
    (by simp only [ex2UpdVert_N, ex2Assign_N, ex2Assign_P, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_N, ex2Assign_N, ex2Assign_P, c_e0_w0]; rfl) ?_
  exact atRoot_step S4 hS3 hN3 hK3 h4 (r := r) hr3 hr4 hL3 hNK z _ _ _ _ _ _
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_N, c_w2_e0])
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_N, c_e0_w1]) h

/-! ### 3. Two-Vertex Generating Function (`A, K`) and Full Root Evaluation at `I` -/

private lemma twoVerts_step {S : Finset Ex2Vert} (S' : Finset Ex2Vert)
    (hS : (ex2Tree.induce (S : Set Ex2Vert)).IsTree) {u v v_i v_j : Ex2Vert}
    (hu : u ∈ S) (hv : v ∈ S) (hS' : S' = S.erase u)
    (hvi0 : v_i ∈ S) (hvj0 : v_j ∈ S) (hvi : v_i ∈ S') (hvj : v_j ∈ S') (hvij : v_i ≠ v_j)
    (hleaf : (ex2Tree.induce (S : Set Ex2Vert)).IsLeaf ⟨u, hu⟩)
    (hadj : (ex2Tree.induce (S : Set Ex2Vert)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (z : R) (fo fe fo' fe' : Ex2Vert → Fin 4 → R) (ans : R)
    (hfo : ex2UpdVert fo v (contractStep (fo v) (z * sumLe (fe u) 1)) = fo')
    (hfe : ex2UpdVert fe v (contractStep (fe v) (z * sumPosLe (fo u) 1)) = fe')
    (h : bcGenFunTwoVerts (ex2Tree.induce (S' : Set Ex2Vert)) 3
      (fun x ↦ fo' x.1) (fun x ↦ fe' x.1) (fun _ ↦ z) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩ = ans) :
    bcGenFunTwoVerts (ex2Tree.induce (S : Set Ex2Vert)) 3
      (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun _ ↦ z) ⟨v_i, hvi0⟩ ⟨v_j, hvj0⟩ = ans := by
  rw [ex2_induce_bcGenFunTwoVerts_step hS hu hv hS' hvi0 hvj0 hvi hvj hvij hleaf hadj
    3 fo fe (fun _ ↦ z), hfo, hfe]
  exact h

private abbrev S3_full : Finset Ex2Vert := {.A, .E, .F, .G, .H, .I, .J, .K, .L, .M, .N, .P}
private abbrev S6_full : Finset Ex2Vert := {.A, .E, .I, .J, .K, .L, .M, .N, .P}
private abbrev S10_full : Finset Ex2Vert := {.A, .E, .I, .J, .K}
private abbrev S12_full : Finset Ex2Vert := {.E, .I, .K}
private abbrev S13_full : Finset Ex2Vert := {.E, .I}

private lemma ex2_path_AEIK_eval (y z : R) :
    bcGenFunTwoVerts (ex2Tree.induce (S_path : Set Ex2Vert)) 3
        (fun x ↦ ex2Assign (w3 y z) (w2 y z) (w1 y z) (w1 y z) (w3 y z) (w1 y z)
          (w0 : Fin 4 → R) x.1)
        (fun x ↦ ex2Assign (e0 y) (e2 y z) (e0 y) (e0 y) (e2 y z) (e0 y) (e0 y) x.1)
        (fun _ ↦ z) ⟨.A, by decide⟩ ⟨.K, by decide⟩ =
      6 * y ^ 3 * z ^ 4 + 15 * y ^ 4 * z ^ 5 + 6 * y ^ 4 * z ^ 6 + 9 * y ^ 5 * z ^ 6 +
        12 * y ^ 5 * z ^ 7 + 3 * y ^ 5 * z ^ 8 + 6 * y ^ 6 * z ^ 8 + 6 * y ^ 6 * z ^ 9 +
        3 * y ^ 7 * z ^ 10 := by
  have hS1 := ex2_isTree_erase_eq hTree_full (u := .B) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS2 := ex2_isTree_erase_eq hS1 (u := .C) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS3 := ex2_isTree_erase_eq hS2 (u := .D) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S3_full = _)
  have hS4 := ex2_isTree_erase_eq hS3 (u := .F) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS5 := ex2_isTree_erase_eq hS4 (u := .H) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS6 := ex2_isTree_erase_eq hS5 (u := .G) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S6_full = _)
  have hS7 := ex2_isTree_erase_eq hS6 (u := .L) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS8 := ex2_isTree_erase_eq hS7 (u := .M) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS9 := ex2_isTree_erase_eq hS8 (u := .P) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS10 := ex2_isTree_erase_eq hS9 (u := .N) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S10_full = _)
  have hTp := ex2_isTree_erase_eq hS10 (u := .J) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S_path = _)
  let Tp := ex2Tree.induce (S_path : Set Ex2Vert)
  let aP : S_path := ⟨.A, by decide⟩
  let eP : S_path := ⟨.E, by decide⟩
  let iP : S_path := ⟨.I, by decide⟩
  let kP : S_path := ⟨.K, by decide⟩
  let p0 : Tp.Walk aP kP :=
    Walk.cons (v := eP) (by decide)
      (Walk.cons (v := iP) (by decide) (Walk.cons (v := kP) (by decide) Walk.nil))
  have hp0 : p0.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [iP, kP]))
      (by simp [eP, iP, kP])) (by simp [aP, eP, iP, kP])
  have _ := isAcyclic_iff_subsingleton_path.mp hTp.isAcyclic aP kP
  have hpeq : hTp.uniquePath aP kP = p0 :=
    congrArg Subtype.val (Subsingleton.elim ⟨hTp.uniquePath aP kP, hTp.uniquePath_isPath aP kP⟩
      (⟨p0, hp0⟩ : Tp.Path aP kP))
  have hpath : ∀ w : S_path, w ∈ (hTp.uniquePath aP kP).support := by
    rw [hpeq]
    intro w
    rcases w with ⟨w, hw⟩
    fin_cases w <;> first | exact absurd hw (by decide) | simp [p0, aP, eP, iP, kP]
  have hodd : Odd (hTp.uniquePath aP kP).length := by rw [hpeq]; decide
  rw [bcGenFunTwoVerts_of_eq_path_odd hTp (by decide) hpath hodd 3 _ _, hpeq]
  have hico : Finset.Ico 1 p0.length = {1, 2} := by decide
  have hrng : Finset.range p0.length = {0, 1, 2} := by decide
  rw [hico, hrng, Finset.prod_pair (by decide)]
  simp only [Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  have h1 : ¬ Even 1 := by decide
  have h2 : Even 2 := by decide
  simp only [h1, h2, ↓reduceIte]
  change (z * (z * z)) * (sumPosLe (w3 y z) 1 * sumLe (e2 y z) 1 *
      (sumLe (e2 y z) 2 * sumLe (w1 y z) 2) +
    sumLe (e0 y) 1 * sumPosLe (w3 y z) 1 * (sumLe (w2 y z) 2 * sumLe (e0 y) 2)) = _
  simp only [w3, e2, w1, e0, w2, sumPosLe_ex2Vec_1, sumLe_ex2Vec_1, sumLe_ex2Vec_2]
  ring

private lemma ex2_univ_init_fo :
    (fun (_ : ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert)) ↦ initVec 3 (1 : R)) =
      fun x ↦ fo0 x.1 := by
  ext x j; exact congrFun (congrFun hinit1 x.1) j

private lemma ex2_univ_init_fe (y : R) :
    (fun (_ : ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert)) ↦ initVec 3 y) =
      fun x ↦ fe0 y x.1 := by
  ext x j; exact congrFun (congrFun (hinit2 y) x.1) j

/-- Repaired Example 2 (L1097): `F_{BC_{≤ 3}}(T; (1, 0, 0, 0; y, 0, 0, 0), z; A, K)`. -/
theorem ex2_bcGenFunTwoVerts (y z : R) :
    bcGenFunTwoVerts ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .A .K =
      6 * y ^ 3 * z ^ 4 + 15 * y ^ 4 * z ^ 5 + 6 * y ^ 4 * z ^ 6 + 9 * y ^ 5 * z ^ 6 +
        12 * y ^ 5 * z ^ 7 + 3 * y ^ 5 * z ^ 8 + 6 * y ^ 6 * z ^ 8 + 6 * y ^ 6 * z ^ 9 +
        3 * y ^ 7 * z ^ 10 := by
  rw [ex2_univ_bcTwoVerts, ex2_univ_init_fo, ex2_univ_init_fe]
  have hS1 := ex2_isTree_erase_eq hTree_full (u := .B) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS2 := ex2_isTree_erase_eq hS1 (u := .C) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS3 := ex2_isTree_erase_eq hS2 (u := .D) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S3_full = _)
  have hS4 := ex2_isTree_erase_eq hS3 (u := .F) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS5 := ex2_isTree_erase_eq hS4 (u := .H) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS6 := ex2_isTree_erase_eq hS5 (u := .G) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S6_full = _)
  have hS7 := ex2_isTree_erase_eq hS6 (u := .L) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS8 := ex2_isTree_erase_eq hS7 (u := .M) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS9 := ex2_isTree_erase_eq hS8 (u := .P) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)
  have hS10 := ex2_isTree_erase_eq hS9 (u := .N) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S10_full = _)
  refine twoVerts_step (S_full.erase .B) hTree_full (u := .B) (v := .A) (v_i := .A) (v_j := .K)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w0_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step ((S_full.erase .B).erase .C) hS1 (u := .C) (v := .A) (v_i := .A)
    (v_j := .K) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w1_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step S3_full hS2 (u := .D) (v := .A) (v_i := .A) (v_j := .K) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w2_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step (S3_full.erase .F) hS3 (u := .F) (v := .E) (v_i := .A) (v_j := .K)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w0_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step ((S3_full.erase .F).erase .H) hS4 (u := .H) (v := .G) (v_i := .A)
    (v_j := .K) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w0_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step S6_full hS5 (u := .G) (v := .E) (v_i := .A) (v_j := .K) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w1_e0]; rfl) (by simp [c_e0_w1]; rfl) ?_
  refine twoVerts_step (S6_full.erase .L) hS6 (u := .L) (v := .K) (v_i := .A) (v_j := .K)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w0_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step ((S6_full.erase .L).erase .M) hS7 (u := .M) (v := .K) (v_i := .A)
    (v_j := .K) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w1_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step (((S6_full.erase .L).erase .M).erase .P) hS8 (u := .P) (v := .N)
    (v_i := .A) (v_j := .K) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w0_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  refine twoVerts_step S10_full hS9 (u := .N) (v := .K) (v_i := .A) (v_j := .K) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w2_e0]; rfl) (by simp [c_e0_w1]; rfl) ?_
  refine twoVerts_step S_path hS10 (u := .J) (v := .I) (v_i := .A) (v_j := .K) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _
    (by simp [c_w0_e0]; rfl) (by simp [c_e0_w0]; rfl) ?_
  exact ex2_path_AEIK_eval y z

/-- Repaired Example 2 (L1099): `η_{BC_{≤ 3}}(T; A, K) = 66`. -/
theorem ex2_bcCountTwoVerts :
    bcCountContaining ex2Tree 3 {.A, .K} = 66 := by
  have h := ex2_bcGenFunTwoVerts (R := ℕ) 1 1
  rw [bcGenFunTwoVerts_def, bcGenFunContaining_init_eq_count ex2Tree_isTree] at h
  norm_num at h
  exact h

/-- Formal refutation of the source paper's printed value `42` at `(y, z) = (1, 1)` for
`F_{BC_{≤ 3}}(T; (1, 0, 0, 0; y, 0, 0, 0), z; A, K)` (L1097, L1099). -/
theorem ex2_bcGenFunTwoVerts_paper_formula_ne :
    bcGenFunTwoVerts ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 (1 : ℕ))
      (fun _ ↦ 1) .A .K ≠ 42 := by
  rw [ex2_bcGenFunTwoVerts]
  norm_num

/-- Formal refutation of the source paper's printed polynomial identity for
`F_{BC_{≤ 3}}(T; (1, 0, 0, 0; y, 0, 0, 0), z; A, K)` (L1097). -/
theorem ex2_bcGenFunTwoVerts_paper_poly_ne :
    ∃ (y z : ℕ),
      bcGenFunTwoVerts ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .A .K ≠
        3 * y ^ 6 * z ^ 8 + 6 * y ^ 5 * z ^ 7 + 9 * y ^ 5 * z ^ 6 + 3 * y ^ 4 * z ^ 6 +
          15 * y ^ 4 * z ^ 5 + 6 * y ^ 3 * z ^ 4 := by
  refine ⟨1, 1, ?_⟩
  rw [ex2_bcGenFunTwoVerts]
  norm_num

/-- Formal refutation of `η_{BC_{≤ 3}}(T; A, K) = 42` (L1099). -/
theorem ex2_bcCountTwoVerts_ne_paper :
    bcCountContaining ex2Tree 3 {.A, .K} ≠ 42 := by
  rw [ex2_bcCountTwoVerts]
  decide

private lemma ex2_atRoot_full (y z : R) :
    AtRoot S_full z fo0 (fe0 y) .I (by decide) (wIFinal y z) (eIFinal y z) := by
  have hS3 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hTree_full (u := .B)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .C) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .D) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S3_full = _)
  have hS6 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hS3 (u := .F)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .H) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .G) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S6_full = _)
  have hS10 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq
    (ex2_isTree_erase_eq hS6 (u := .L) (by decide) (ex2_induce_isLeaf (by decide) (by decide))
      (by rfl)) (u := .M) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl))
    (u := .P) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl))
    (u := .N) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S10_full = _)
  have hS11 := ex2_isTree_erase_eq hS10 (u := .J) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S_path = _)
  have hS12 := ex2_isTree_erase_eq hS11 (u := .A) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S12_full = _)
  have hS13 := ex2_isTree_erase_eq hS12 (u := .K) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S13_full = _)
  refine peel_BCD_atRoot _ _ S3_full hTree_full rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) y z _ _ _ _ _ _ _ _ _ _ _ _ ?_
  refine peel_FHG_atRoot _ _ S6_full hS3 rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) y z _ _ _ _ _ _ _ _ _ _ ?_
  refine peel_LMPN_atRoot _ _ _ S10_full hS6 rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) y z _ _ _ _ _ _ _ _ _ _ ?_
  refine atRoot_step S_path hS10 (u := .J) (v := .I) (r := .I) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _ _
    (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_J, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_J, c_e0_w0]; rfl) ?_
  refine atRoot_step S12_full hS11 (u := .A) (v := .E) (r := .I) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_w2_e0]; rfl)
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_e2_w3]; rfl) ?_
  refine atRoot_step S13_full hS12 (u := .K) (v := .I) (r := .I) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _
    (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_K, c_w1_e2]; rfl)
    (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_K, c_e0_w3]; rfl) ?_
  refine atRoot_step {.I} hS13 (u := .E) (v := .I) (r := .I) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide) z _ _ _ _ _ _
    (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_E, c_wI1_eE4]; rfl)
    (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_E, c_eI1_w3]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

/-- Example 2 (L1095): `F_{≤ 3, o_0}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I) = 1`. -/
theorem ex2_oddRootGenFun_0 (y z : R) :
    oddRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 0 = 1 := by
  rw [ex2_univ_odd, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).1 0]; rfl

/-- Example 2 (L1095): `F_{≤ 3, o_1}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I)`. -/
theorem ex2_oddRootGenFun_1 (y z : R) :
    oddRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 1 =
      3 * y * z + 5 * y ^ 2 * z ^ 3 + 3 * y ^ 3 * z ^ 4 + 3 * y ^ 3 * z ^ 5 +
        3 * y ^ 4 * z ^ 6 := by
  rw [ex2_univ_odd, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).1 1]; rfl

/-- Example 2 (L1095): `F_{≤ 3, o_2}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I)`. -/
theorem ex2_oddRootGenFun_2 (y z : R) :
    oddRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 2 =
      3 * y ^ 2 * z ^ 2 + 10 * y ^ 3 * z ^ 4 + 6 * y ^ 4 * z ^ 5 + 10 * y ^ 4 * z ^ 6 +
        9 * y ^ 5 * z ^ 7 + 3 * y ^ 5 * z ^ 8 + 3 * y ^ 6 * z ^ 9 := by
  rw [ex2_univ_odd, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).1 2]; rfl

/-- Example 2 (L1095): `F_{≤ 3, o_3}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I)`. -/
theorem ex2_oddRootGenFun_3 (y z : R) :
    oddRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 3 =
      y ^ 3 * z ^ 3 + 5 * y ^ 4 * z ^ 5 + 3 * y ^ 5 * z ^ 6 + 7 * y ^ 5 * z ^ 7 +
        6 * y ^ 6 * z ^ 8 + 3 * y ^ 6 * z ^ 9 + 3 * y ^ 7 * z ^ 10 := by
  rw [ex2_univ_odd, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).1 3]; rfl

/-- Example 2 (L1095): `F_{≤ 3, e_0}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I) = y`. -/
theorem ex2_evenRootGenFun_0 (y z : R) :
    evenRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 0 = y := by
  rw [ex2_univ_even, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).2 0]; rfl

/-- Example 2 (L1095): `F_{≤ 3, e_1}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I)`. -/
theorem ex2_evenRootGenFun_1 (y z : R) :
    evenRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 1 =
      6 * y ^ 2 * z ^ 2 + 6 * y ^ 3 * z ^ 3 := by
  rw [ex2_univ_even, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).2 1]; rfl

/-- Example 2 (L1095): `F_{≤ 3, e_2}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I)`. -/
theorem ex2_evenRootGenFun_2 (y z : R) :
    evenRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 2 =
      9 * y ^ 3 * z ^ 4 + 18 * y ^ 4 * z ^ 5 + 9 * y ^ 5 * z ^ 6 := by
  rw [ex2_univ_even, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).2 2]; rfl

/-- Example 2 (L1095): `F_{≤ 3, e_3}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I) = 0`. -/
theorem ex2_evenRootGenFun_3 (y z : R) :
    evenRootGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I 3 = 0 := by
  rw [ex2_univ_even, ex2_univ_init_fo, ex2_univ_init_fe, (ex2_atRoot_full y z).2 3]; rfl

/-- Example 2 (L1099): `η_{≤ 3, o_1}(T; I) = 17`. -/
theorem ex2_oddRootCount_1 :
    (subgraphFinset {H : ex2Tree.Subgraph | IsOddRootedSubtree ex2Tree 3 .I 1 H}).card = 17 := by
  have h := ex2_oddRootGenFun_1 (R := ℕ) 1 1
  rw [oddRootGenFun_init_eq_card] at h
  norm_num at h
  exact h

/-- Example 2 (L1099): `η_{≤ 3, o_2}(T; I) = 44`. -/
theorem ex2_oddRootCount_2 :
    (subgraphFinset {H : ex2Tree.Subgraph | IsOddRootedSubtree ex2Tree 3 .I 2 H}).card = 44 := by
  have h := ex2_oddRootGenFun_2 (R := ℕ) 1 1
  rw [oddRootGenFun_init_eq_card] at h
  norm_num at h
  exact h

/-- Example 2 (L1099): `η_{≤ 3, o_3}(T; I) = 28`. -/
theorem ex2_oddRootCount_3 :
    (subgraphFinset {H : ex2Tree.Subgraph | IsOddRootedSubtree ex2Tree 3 .I 3 H}).card = 28 := by
  have h := ex2_oddRootGenFun_3 (R := ℕ) 1 1
  rw [oddRootGenFun_init_eq_card] at h
  norm_num at h
  exact h

/-- Example 2 (L1099): `η_{≤ 3, e_0}(T; I) = 1`. -/
theorem ex2_evenRootCount_0 :
    (subgraphFinset {H : ex2Tree.Subgraph | IsEvenRootedSubtree ex2Tree 3 .I 0 H}).card = 1 := by
  have h := ex2_evenRootGenFun_0 (R := ℕ) 1 1
  rw [evenRootGenFun_init_eq_card] at h
  norm_num at h
  exact h

/-- Example 2 (L1099): `η_{≤ 3, e_1}(T; I) = 12`. -/
theorem ex2_evenRootCount_1 :
    (subgraphFinset {H : ex2Tree.Subgraph | IsEvenRootedSubtree ex2Tree 3 .I 1 H}).card = 12 := by
  have h := ex2_evenRootGenFun_1 (R := ℕ) 1 1
  rw [evenRootGenFun_init_eq_card] at h
  norm_num at h
  exact h

/-- Example 2 (L1099): `η_{≤ 3, e_2}(T; I) = 36`. -/
theorem ex2_evenRootCount_2 :
    (subgraphFinset {H : ex2Tree.Subgraph | IsEvenRootedSubtree ex2Tree 3 .I 2 H}).card = 36 := by
  have h := ex2_evenRootGenFun_2 (R := ℕ) 1 1
  rw [evenRootGenFun_init_eq_card] at h
  norm_num at h
  exact h

/-- Example 2 (L1099): `η_{≤ 3, e_3}(T; I) = 0`. -/
theorem ex2_evenRootCount_3 :
    (subgraphFinset {H : ex2Tree.Subgraph | IsEvenRootedSubtree ex2Tree 3 .I 3 H}).card = 0 := by
  have h := ex2_evenRootGenFun_3 (R := ℕ) 1 1
  rw [evenRootGenFun_init_eq_card] at h
  simpa using h

/-! ### 4. Sector Root Evaluations and BC-Subtree Generating Functions -/

private lemma bc_split_eval {S0 S1 S2 : Finset Ex2Vert}
    (hT0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsTree) {u v : Ex2Vert}
    (hu1 : u ∈ S1) (hv2 : v ∈ S2) (hdisj : Disjoint S1 S2) (hunion : S1 ∪ S2 = S0)
    (huv : ex2Tree.Adj u v) (hcut : ∀ x ∈ S1, ∀ y ∈ S2, ex2Tree.Adj x y → x = u ∧ y = v)
    (y z : R) {wo1 we1 wo2 we2 : Fin 4 → R}
    (h1 : AtRoot S1 z fo0 (fe0 y) u hu1 wo1 we1)
    (h2 : AtRoot S2 z fo0 (fe0 y) v hv2 wo2 we2) :
    bcGenFun (ex2Tree.induce (S0 : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) =
      bcGenFun (ex2Tree.induce (S1 : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) +
      bcGenFun (ex2Tree.induce (S2 : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) +
      ((wo2 1 + wo2 2) * (we1 0 + we1 1 + we1 2) +
        (we2 0 + we2 1 + we2 2) * (wo1 1 + wo1 2)) * z := by
  have h := ex2_induce_bcGenFun_split hT0 hu1 hv2 hdisj hunion huv hcut 3 fo0 (fe0 y) (fun _ ↦ z)
  change _ = _ + _ + _ at h
  rw [h, sum_oddCross_k3, sum_evenCross_k3, sum_oddCross_k3, sum_evenCross_k3]
  have ho11 := h1.1 1; have ho12 := h1.1 2
  have he10 := h1.2 0; have he11 := h1.2 1; have he12 := h1.2 2
  have ho21 := h2.1 1; have ho22 := h2.1 2
  have he20 := h2.2 0; have he21 := h2.2 1; have he22 := h2.2 2
  rw [ho11, ho12, he10, he11, he12, ho21, ho22, he20, he21, he22]

private lemma bcVert_split_eval {S0 S1 S2 : Finset Ex2Vert}
    (hT0 : (ex2Tree.induce (S0 : Set Ex2Vert)).IsTree) {u v : Ex2Vert}
    (hu1 : u ∈ S1) (hv2 : v ∈ S2) (hdisj : Disjoint S1 S2) (hunion : S1 ∪ S2 = S0)
    (huv : ex2Tree.Adj u v) (hcut : ∀ x ∈ S1, ∀ y ∈ S2, ex2Tree.Adj x y → x = u ∧ y = v)
    (y z : R) {wo1 we1 wo2 we2 : Fin 4 → R}
    (h1 : AtRoot S1 z fo0 (fe0 y) u hu1 wo1 we1)
    (h2 : AtRoot S2 z fo0 (fe0 y) v hv2 wo2 we2) :
    let hv0 : v ∈ S0 := hunion ▸ Finset.mem_union_right S1 hv2
    bcGenFunVert (ex2Tree.induce (S0 : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) ⟨v, hv0⟩ =
      bcGenFunVert (ex2Tree.induce (S2 : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) ⟨v, hv2⟩ +
      ((wo2 1 + wo2 2) * (we1 0 + we1 1 + we1 2) +
        (we2 0 + we2 1 + we2 2) * (wo1 1 + wo1 2)) * z := by
  dsimp only
  have h := ex2_induce_bcGenFunVert_split hT0 hu1 hv2 hdisj hunion huv hcut 3 fo0 (fe0 y)
    (fun _ ↦ z)
  change _ = _ + _ at h
  rw [h, sum_oddCross_k3, sum_evenCross_k3, sum_oddCross_k3, sum_evenCross_k3]
  have ho11 := h1.1 1; have ho12 := h1.1 2
  have he10 := h1.2 0; have he11 := h1.2 1; have he12 := h1.2 2
  have ho21 := h2.1 1; have ho22 := h2.1 2
  have he20 := h2.2 0; have he21 := h2.2 1; have he22 := h2.2 2
  rw [ho11, ho12, he10, he11, he12, ho21, ho22, he20, he21, he22]

private lemma atRoot_pair {S : Finset Ex2Vert} {u v : Ex2Vert}
    (hS : (ex2Tree.induce (S : Set Ex2Vert)).IsTree)
    (hu : u ∈ S) (hv : v ∈ S) (huv : ex2Tree.Adj u v)
    (hsub : ∀ x : Ex2Vert, x ∈ S.erase u → x = v)
    (hleaf : (ex2Tree.induce (S : Set Ex2Vert)).IsLeaf ⟨u, hu⟩) (y z : R) :
    AtRoot S z fo0 (fe0 y) v hv (w1 y z) (e0 y) := by
  have h1 : ex2UpdVert (fo0 : Ex2Vert → Fin 4 → R) v
      (contractStep (fo0 v) (z * sumLe (fe0 y u) 1)) =
      ex2UpdVert (fo0 : Ex2Vert → Fin 4 → R) v (w1 y z) := by
    have hu0 : (fe0 y u : Fin 4 → R) = e0 y := by cases u <;> rfl
    have hv0 : (fo0 v : Fin 4 → R) = w0 := by cases v <;> rfl
    rw [hu0, hv0, c_w0_e0]
  have h2 : ex2UpdVert (fe0 y) v (contractStep (fe0 y v) (z * sumPosLe (fo0 u) 1)) =
      ex2UpdVert (fe0 y) v (e0 y) := by
    have hu0 : (fo0 u : Fin 4 → R) = w0 := by cases u <;> rfl
    have hv0 : (fe0 y v : Fin 4 → R) = e0 y := by cases v <;> rfl
    rw [hu0, hv0, c_e0_w0]
  refine atRoot_step (S.erase u) hS hu hv rfl (r := v) hv
    (by simp [Finset.mem_erase, huv.ne.symm, hv]) hleaf huv z fo0 (fe0 y) _ _
    (w1 y z) (e0 y) h1 h2 (atRoot_singleton_val _ hsub z _ _ ?_ ?_)
  · exact ex2UpdVert_self _ _ _
  · exact ex2UpdVert_self _ _ _

private lemma bc_pair_zero {S : Finset Ex2Vert} {u v : Ex2Vert}
    (hS : (ex2Tree.induce (S : Set Ex2Vert)).IsTree)
    (huv : ex2Tree.Adj u v) (hunion : ({u} : Finset Ex2Vert) ∪ {v} = S) (y z : R) :
    bcGenFun (ex2Tree.induce (S : Set Ex2Vert)) 3
      (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) = 0 := by
  have hdisj : Disjoint ({u} : Finset Ex2Vert) {v} := Finset.disjoint_singleton.mpr huv.ne
  have hcut : ∀ x ∈ ({u} : Finset Ex2Vert), ∀ w ∈ ({v} : Finset Ex2Vert),
      ex2Tree.Adj x w → x = u ∧ w = v := by
    intro x hx w hw _; exact ⟨Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hw⟩
  rw [bc_split_eval hS (Finset.mem_singleton_self u) (Finset.mem_singleton_self v) hdisj
    hunion huv hcut y z (atRoot_init_singleton u y z) (atRoot_init_singleton v y z)]
  have _ : Subsingleton ({u} : Finset Ex2Vert) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  have _ : Subsingleton ({v} : Finset Ex2Vert) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  rw [bcGenFun_of_subsingleton, bcGenFun_of_subsingleton]
  simp only [w0, e0, ex2Vec_0, ex2Vec_1, ex2Vec_2]
  ring

private lemma atRoot_ACD (y z : R) : AtRoot S_ACD z fo0 (fe0 y) .A (by decide) (w2 y z) (e0 y) := by
  refine atRoot_step S_AD hTree_ACD (u := .C) (v := .A) (r := .A) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_C, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_C, c_e0_w0]; rfl) ?_
  refine atRoot_step {.A} hTree_AD (u := .D) (v := .A) (r := .A) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_D, c_w1_e0]; rfl)
    (by simp only [ex2UpdVert_A, ex2Assign_A, ex2Assign_D, c_e0_w0]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma atRoot_A (y z : R) : AtRoot S_A z fo0 (fe0 y) .A (by decide) (w3 y z) (e0 y) :=
  peel_BCD_atRoot S_ACD S_AD {.A} hTree_A (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    y z _ _ _ _ _ _ _ _ _ _ _ _ (atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl)

private lemma atRoot_EGH (y z : R) :
    AtRoot S_EGH z fo0 (fe0 y) .E (by decide) (w1 y z) (e2 y z) := by
  refine atRoot_step {.E, .G} hTree_EGH (u := .H) (v := .G) (r := .E) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_G, ex2Assign_G, ex2Assign_H, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_G, ex2Assign_G, ex2Assign_H, c_e0_w0]; rfl) ?_
  refine atRoot_step {.E} (ex2_isTree_erase_eq hTree_EGH (u := .H) (by decide)
      (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.E, .G} : Finset Ex2Vert) = _))
    (u := .G) (v := .E) (r := .E) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_G, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_G, c_e0_w1]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma atRoot_EFGH (y z : R) :
    AtRoot S_EFGH z fo0 (fe0 y) .E (by decide) (w2 y z) (e2 y z) :=
  peel_FHG_atRoot S_EGH {.E, .G} {.E} hTree_EFGH (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    y z _ _ _ _ _ _ _ _ _ _ (atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl)

private lemma atRoot_E (y z : R) : AtRoot S_E z fo0 (fe0 y) .E (by decide) (w3 y z) (eE4 y z) := by
  have hS3 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hTree_E (u := .B)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .C) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .D) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.A, .E, .F, .G,
      .H} : Finset Ex2Vert) = _)
  have hS6 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hS3 (u := .F)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .H) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .G) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.A, .E} : Finset Ex2Vert) = _)
  refine peel_BCD_atRoot _ _ {.A, .E, .F, .G, .H} hTree_E rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    y z _ _ _ _ _ _ _ _ _ _ _ _ ?_
  refine peel_FHG_atRoot _ _ {.A, .E} hS3 rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    y z _ _ _ _ _ _ _ _ _ _ ?_
  refine atRoot_step {.E} hS6 (u := .A) (v := .E) (r := .E) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_w2_e0]; rfl)
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_e2_w3]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma atRoot_KNP (y z : R) :
    AtRoot S_KNP z fo0 (fe0 y) .K (by decide) (w1 y z) (e2 y z) := by
  refine atRoot_step {.K, .N} hTree_KNP (u := .P) (v := .N) (r := .K) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_N, ex2Assign_N, ex2Assign_P, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_N, ex2Assign_N, ex2Assign_P, c_e0_w0]; rfl) ?_
  refine atRoot_step {.K} (ex2_isTree_erase_eq hTree_KNP (u := .P) (by decide)
      (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.K, .N} : Finset Ex2Vert) = _))
    (u := .N) (v := .K) (r := .K) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_N, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_N, c_e0_w1]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma atRoot_KMNP (y z : R) :
    AtRoot S_KMNP z fo0 (fe0 y) .K (by decide) (w2 y z) (e2 y z) := by
  refine atRoot_step S_KNP hTree_KMNP (u := .M) (v := .K) (r := .K) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_M, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_M, c_e0_w0]; rfl) ?_
  refine atRoot_step {.K, .N} hTree_KNP (u := .P) (v := .N) (r := .K) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_N, ex2Assign_N, ex2Assign_P, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_N, ex2Assign_N, ex2Assign_P, c_e0_w0]; rfl) ?_
  refine atRoot_step {.K} (ex2_isTree_erase_eq hTree_KNP (u := .P) (by decide)
      (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.K, .N} : Finset Ex2Vert) = _))
    (u := .N) (v := .K) (r := .K) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_N, c_w1_e0]; rfl)
    (by simp only [ex2UpdVert_K, ex2Assign_K, ex2Assign_N, c_e0_w1]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma atRoot_K (y z : R) : AtRoot S_K z fo0 (fe0 y) .K (by decide) (w3 y z) (e2 y z) :=
  peel_LMPN_atRoot S_KMNP S_KNP {.K, .N} {.K} hTree_K (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) y z _ _ _ _ _ _ _ _ _ _ (atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl)

private lemma atRoot_I (y z : R) : AtRoot S_I z fo0 (fe0 y) .I (by decide) (wI1 y z) (eI1 y z) := by
  have hS4 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq
    hTree_I (u := .L) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .M)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .P) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .N) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.I, .J, .K} : Finset Ex2Vert) = _)
  have hS5 := ex2_isTree_erase_eq hS4 (u := .J) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.I, .K} : Finset Ex2Vert) = _)
  refine peel_LMPN_atRoot _ _ _ {.I, .J, .K} hTree_I rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) y z _ _ _ _ _ _ _ _ _ _ ?_
  refine atRoot_step {.I, .K} hS4 (u := .J) (v := .I) (r := .I) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_J, c_w0_e0]; rfl)
    (by simp only [ex2UpdVert_I, ex2Assign_I, ex2Assign_J, c_e0_w0]; rfl) ?_
  refine atRoot_step {.I} hS5 (u := .K) (v := .I) (r := .I) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp [c_w1_e2]; rfl) (by simp [c_e0_w3]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma atRoot_AEI (y z : R) :
    AtRoot S_AEI z fo0 (fe0 y) .I (by decide) (wIAEI y z) (eI1 y z) := by
  have hS3 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hTree_AEI (u := .B)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .C) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .D) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide))
    (by decide : ({.A, .E, .F, .G, .H, .I} : Finset Ex2Vert) = _)
  have hS6 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hS3 (u := .F)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .H) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .G) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.A, .E, .I} : Finset Ex2Vert) = _)
  have hS7 := ex2_isTree_erase_eq hS6 (u := .A) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.E, .I} : Finset Ex2Vert) = _)
  refine peel_BCD_atRoot _ _ {.A, .E, .F, .G, .H, .I} hTree_AEI rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    y z _ _ _ _ _ _ _ _ _ _ _ _ ?_
  refine peel_FHG_atRoot _ _ {.A, .E, .I} hS3 rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) y z _ _ _ _ _ _ _ _ _ _ ?_
  refine atRoot_step {.E, .I} hS6 (u := .A) (v := .E) (r := .I) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_w2_e0]; rfl)
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_e2_w3]; rfl) ?_
  refine atRoot_step {.I} hS7 (u := .E) (v := .I) (r := .I) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp [c_w0_eE4]; rfl) (by simp [c_e0_w3]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma atRoot_noJ (y z : R) :
    AtRoot S_noJ z fo0 (fe0 y) .I (by decide) (wInoJ y z) (eIFinal y z) := by
  have hS3 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hTree_noJ (u := .B)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .C) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .D) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide))
    (by decide : ({.A, .E, .F, .G, .H, .I, .K, .L, .M, .N, .P} : Finset Ex2Vert) = _)
  have hS6 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq hS3 (u := .F)
    (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .H) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by rfl)) (u := .G) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide))
    (by decide : ({.A, .E, .I, .K, .L, .M, .N, .P} : Finset Ex2Vert) = _)
  have hS10 := ex2_isTree_erase_eq (ex2_isTree_erase_eq (ex2_isTree_erase_eq
    (ex2_isTree_erase_eq hS6 (u := .L) (by decide) (ex2_induce_isLeaf (by decide) (by decide))
      (by rfl)) (u := .M) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl))
    (u := .P) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by rfl))
    (u := .N) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S_path = _)
  have hS11 := ex2_isTree_erase_eq hS10 (u := .A) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : S12_full = _)
  have hS12 := ex2_isTree_erase_eq hS11 (u := .E) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide : ({.I, .K} : Finset Ex2Vert) = _)
  refine peel_BCD_atRoot _ _ {.A, .E, .F, .G, .H, .I, .K, .L, .M, .N, .P} hTree_noJ rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    y z _ _ _ _ _ _ _ _ _ _ _ _ ?_
  refine peel_FHG_atRoot _ _ {.A, .E, .I, .K, .L, .M, .N, .P} hS3 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    y z _ _ _ _ _ _ _ _ _ _ ?_
  refine peel_LMPN_atRoot _ _ _ S_path hS6 rfl rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (ex2_induce_isLeaf (by decide) (by decide)) (ex2_induce_isLeaf (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) y z _ _ _ _ _ _ _ _ _ _ ?_
  refine atRoot_step S12_full hS10 (u := .A) (v := .E) (r := .I) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_w2_e0]; rfl)
    (by simp only [ex2UpdVert_E, ex2Assign_E, ex2Assign_A, c_e2_w3]; rfl) ?_
  refine atRoot_step {.I, .K} hS11 (u := .E) (v := .I) (r := .I) (by decide) (by decide)
    (by decide) (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp [c_w0_eE4]; rfl) (by simp [c_e0_w3]; rfl) ?_
  refine atRoot_step {.I} hS12 (u := .K) (v := .I) (r := .I) (by decide) (by decide) (by decide)
    (by decide) (by decide) (ex2_induce_isLeaf (by decide) (by decide)) (by decide)
    z _ _ _ _ _ _ (by simp [c_wIAEI_e2]; rfl) (by simp [c_eI1_w3]; rfl) ?_
  exact atRoot_singleton_val (by decide) (by decide) z _ _ rfl rfl

private lemma ex2_bc_SA (y z : R) :
    bcGenFun (ex2Tree.induce (S_A : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) =
      3 * y ^ 2 * z ^ 2 + y ^ 3 * z ^ 3 := by
  have hAD := bc_pair_zero hTree_AD (u := .D) (v := .A) (by decide) (by decide) y z
  have hACD : bcGenFun (ex2Tree.induce (S_ACD : Set Ex2Vert)) 3
      (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) = y ^ 2 * z ^ 2 := by
    rw [bc_split_eval hTree_ACD (S1 := {.C}) (S2 := S_AD) (u := .C) (v := .A)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_init_singleton .C y z)
      (atRoot_pair hTree_AD (u := .D) (v := .A) (by decide) (by decide) (by decide) (by decide)
        (ex2_induce_isLeaf (by decide) (by decide)) y z)]
    have _ : Subsingleton ({.C} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
    rw [bcGenFun_of_subsingleton, hAD]
    simp only [w0, e0, w1, ex2Vec_0, ex2Vec_1, ex2Vec_2]
    ring
  rw [bc_split_eval hTree_A (S1 := {.B}) (S2 := S_ACD) (u := .B) (v := .A)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
    (atRoot_init_singleton .B y z) (atRoot_ACD y z)]
  have _ : Subsingleton ({.B} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
  rw [bcGenFun_of_subsingleton, hACD]
  simp only [w0, e0, w2, ex2Vec_0, ex2Vec_1, ex2Vec_2]
  ring

private lemma ex2_bc_SEFGH (y z : R) :
    bcGenFun (ex2Tree.induce (S_EFGH : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) =
      2 * y ^ 2 * z ^ 2 := by
  have hGH := bc_pair_zero hTree_GH (u := .H) (v := .G) (by decide) (by decide) y z
  have hEGH : bcGenFun (ex2Tree.induce (S_EGH : Set Ex2Vert)) 3
      (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) = y ^ 2 * z ^ 2 := by
    rw [bc_split_eval hTree_EGH (S1 := {.E}) (S2 := S_GH) (u := .E) (v := .G)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_init_singleton .E y z)
      (atRoot_pair hTree_GH (u := .H) (v := .G) (by decide) (by decide) (by decide) (by decide)
        (ex2_induce_isLeaf (by decide) (by decide)) y z)]
    have _ : Subsingleton ({.E} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
    rw [bcGenFun_of_subsingleton, hGH]
    simp only [w0, e0, w1, ex2Vec_0, ex2Vec_1, ex2Vec_2]
    ring
  rw [bc_split_eval hTree_EFGH (S1 := {.F}) (S2 := S_EGH) (u := .F) (v := .E)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
    (atRoot_init_singleton .F y z) (atRoot_EGH y z)]
  have _ : Subsingleton ({.F} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
  rw [bcGenFun_of_subsingleton, hEGH]
  simp only [w0, e0, w1, e2, ex2Vec_0, ex2Vec_1, ex2Vec_2]
  ring

private lemma ex2_bc_SK (y z : R) :
    bcGenFun (ex2Tree.induce (S_K : Set Ex2Vert)) 3
        (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) =
      4 * y ^ 2 * z ^ 2 + y ^ 3 * z ^ 3 := by
  have hNP := bc_pair_zero hTree_NP (u := .P) (v := .N) (by decide) (by decide) y z
  have hKNP : bcGenFun (ex2Tree.induce (S_KNP : Set Ex2Vert)) 3
      (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) = y ^ 2 * z ^ 2 := by
    rw [bc_split_eval hTree_KNP (S1 := {.K}) (S2 := S_NP) (u := .K) (v := .N)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_init_singleton .K y z)
      (atRoot_pair hTree_NP (u := .P) (v := .N) (by decide) (by decide) (by decide) (by decide)
        (ex2_induce_isLeaf (by decide) (by decide)) y z)]
    have _ : Subsingleton ({.K} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
    rw [bcGenFun_of_subsingleton, hNP]
    simp only [w0, e0, w1, ex2Vec_0, ex2Vec_1, ex2Vec_2]
    ring
  have hKMNP : bcGenFun (ex2Tree.induce (S_KMNP : Set Ex2Vert)) 3
      (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) = 2 * y ^ 2 * z ^ 2 := by
    rw [bc_split_eval hTree_KMNP (S1 := {.M}) (S2 := S_KNP) (u := .M) (v := .K)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_init_singleton .M y z) (atRoot_KNP y z)]
    have _ : Subsingleton ({.M} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
    rw [bcGenFun_of_subsingleton, hKNP]
    simp only [w0, e0, w1, e2, ex2Vec_0, ex2Vec_1, ex2Vec_2]
    ring
  rw [bc_split_eval hTree_K (S1 := {.L}) (S2 := S_KMNP) (u := .L) (v := .K)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
    (atRoot_init_singleton .L y z) (atRoot_KMNP y z)]
  have _ : Subsingleton ({.L} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
  rw [bcGenFun_of_subsingleton, hKMNP]
  simp only [w0, e0, w2, e2, ex2Vec_0, ex2Vec_1, ex2Vec_2]
  ring

/-- Example 2 (L1097): `F_{BC_{≤ 3}}(T; (1, 0, 0, 0; y, 0, 0, 0), z)`. -/
theorem ex2_bcGenFun (y z : R) :
    bcGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) =
      23 * y ^ 2 * z ^ 2 + 13 * y ^ 3 * z ^ 3 + 22 * y ^ 3 * z ^ 4 + 32 * y ^ 4 * z ^ 5 +
        10 * y ^ 4 * z ^ 6 + 12 * y ^ 5 * z ^ 6 + 16 * y ^ 5 * z ^ 7 + 3 * y ^ 5 * z ^ 8 +
        6 * y ^ 6 * z ^ 8 + 6 * y ^ 6 * z ^ 9 + 3 * y ^ 7 * z ^ 10 := by
  have hE : bcGenFun (ex2Tree.induce (S_E : Set Ex2Vert)) 3
      (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) =
      10 * y ^ 2 * z ^ 2 + 5 * y ^ 3 * z ^ 3 + 3 * y ^ 3 * z ^ 4 + 3 * y ^ 4 * z ^ 5 := by
    rw [bc_split_eval hTree_E (S1 := S_A) (S2 := S_EFGH) (u := .A) (v := .E)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_A y z) (atRoot_EFGH y z), ex2_bc_SA, ex2_bc_SEFGH]
    simp only [w3, e0, w2, e2, ex2Vec_0, ex2Vec_1, ex2Vec_2]
    ring
  have hIJ := bc_pair_zero hTree_IJ (u := .J) (v := .I) (by decide) (by decide) y z
  have hI : bcGenFun (ex2Tree.induce (S_I : Set Ex2Vert)) 3
      (fun x ↦ fo0 x.1) (fun x ↦ fe0 y x.1) (fun _ ↦ z) =
      8 * y ^ 2 * z ^ 2 + 4 * y ^ 3 * z ^ 3 + y ^ 3 * z ^ 4 := by
    rw [bc_split_eval hTree_I (S1 := S_K) (S2 := S_IJ) (u := .K) (v := .I)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_K y z) (atRoot_pair hTree_IJ (u := .J) (v := .I) (by decide) (by decide) (by decide)
        (by decide) (ex2_induce_isLeaf (by decide) (by decide)) y z), ex2_bc_SK, hIJ]
    simp only [w3, e2, w1, e0, ex2Vec_0, ex2Vec_1, ex2Vec_2]
    ring
  rw [ex2_univ_bc, ex2_univ_init_fo, ex2_univ_init_fe]
  rw [bc_split_eval hTree_full (S1 := S_E) (S2 := S_I) (u := .E) (v := .I)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
    (atRoot_E y z) (atRoot_I y z), hE, hI]
  simp only [w3, eE4, wI1, eI1, ex2Vec_0, ex2Vec_1, ex2Vec_2]
  ring

/-- Example 2 (L1101): edge generating function `F_{BC_{≤ 3}}(T; (1, 0, 0, 0; 1, 0, 0, 0), z)`. -/
theorem ex2_bcEdgeGenFun (z : R) :
    bcGenFun ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 1) (fun _ ↦ z) =
      23 * z ^ 2 + 13 * z ^ 3 + 22 * z ^ 4 + 32 * z ^ 5 + 22 * z ^ 6 + 16 * z ^ 7 +
        9 * z ^ 8 + 6 * z ^ 9 + 3 * z ^ 10 := by
  rw [ex2_bcGenFun]
  ring

/-- Example 2 (L1099): `η_{BC_{≤ 3}}(T) = 146`. -/
theorem ex2_bcCount :
    bcCount ex2Tree 3 = 146 := by
  have h := ex2_bcGenFun (R := ℕ) 1 1
  rw [bcGenFun_init_eq_count ex2Tree_isTree] at h
  norm_num at h
  exact h

/-- Example 2 (L1097): `F_{BC_{≤ 3}}(T; (1, 0, 0, 0; y, 0, 0, 0), z; I)`. -/
theorem ex2_bcGenFunVert (y z : R) :
    bcGenFunVert ex2Tree 3 (fun _ ↦ initVec 3 1) (fun _ ↦ initVec 3 y) (fun _ ↦ z) .I =
      9 * y ^ 2 * z ^ 2 + 7 * y ^ 3 * z ^ 3 + 19 * y ^ 3 * z ^ 4 + 29 * y ^ 4 * z ^ 5 +
        10 * y ^ 4 * z ^ 6 + 12 * y ^ 5 * z ^ 6 + 16 * y ^ 5 * z ^ 7 + 6 * y ^ 6 * z ^ 8 +
        3 * y ^ 5 * z ^ 8 + 6 * y ^ 6 * z ^ 9 + 3 * y ^ 7 * z ^ 10 := by
  rw [ex2_univ_bcVert, ex2_univ_init_fo, ex2_univ_init_fe]
  rw [bcVert_split_eval hTree_full (S1 := {.J}) (S2 := S_noJ) (u := .J) (v := .I)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_init_singleton .J y z) (atRoot_noJ y z),
    bcVert_split_eval hTree_noJ (S1 := S_K) (S2 := S_AEI) (u := .K) (v := .I)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_K y z) (atRoot_AEI y z),
    bcVert_split_eval hTree_AEI (S1 := S_E) (S2 := {.I}) (u := .E) (v := .I)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) y z
      (atRoot_E y z) (atRoot_init_singleton .I y z)]
  have _ : Subsingleton ({.I} : Finset Ex2Vert) := ⟨fun a b ↦ Subtype.ext (by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd ha (by decide) | exact absurd hb (by decide) | rfl)⟩
  rw [bcGenFunVert_of_subsingleton]
  simp only [w0, e0, w3, eE4, wIAEI, eI1, e2, wInoJ, eIFinal, ex2Vec_0, ex2Vec_1, ex2Vec_2]
  ring

/-- Example 2 (L1099): `η_{BC_{≤ 3}}(T; I) = 120`. -/
theorem ex2_bcCountVert :
    bcCountContaining ex2Tree 3 {.I} = 120 := by
  have h := ex2_bcGenFunVert (R := ℕ) 1 1
  rw [bcGenFunVert_def, bcGenFunContaining_init_eq_count ex2Tree_isTree] at h
  norm_num at h
  exact h

end Ex2Eval

end Papers.arxiv_2110_03307
