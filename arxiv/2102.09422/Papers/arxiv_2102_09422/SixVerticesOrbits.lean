module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422v1, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2102_09422.SixVerticesTrees
public import Papers.arxiv_2102_09422.TreeFaceInvolution
import Mathlib.Tactic.FinCases

/-!
# Orbit Classification of Homogeneous Cycle-Free 3-Partitions of K₆ and Sign Map ε^{S²}_3

Classification of the 66,240 homogeneous cycle-free 3-partitions of `K_6` into 19 orbits under
`S_6 × S_3` with exact stabilizers, orbit exhaustion and pairwise disjointness, count of all
756,756 homogeneous 3-partitions of `K_6`, and construction and triangle-involution sign reversal
of `ε^{S^2}_3`, proved under standard Lean axioms.

## Main declarations
- `pRep`, `homCycleFreeK6EquivValidMasks_pRep`, `masksOfEdgePartition_pRep`, `pRep_comp`,
  `pRep_18_eq_distinguished`, `mem_stabilizer_pRep_iff`, `card_stabilizer_pRep`,
  `stabilizer_pRep_snd_mem_alternatingGroup`, `stabilizer_pRep_snd_sign`, `natCard_orbit_pRep`.
- `exists_pRep_smul_eq`, `orbit_pRep_pairwise_disjoint`,
  `card_homCycleFreePartition_six`, `card_homogeneous_partition_six`.
- `epsilonS2Three`, `epsilonS2Three_smul_pRep`, `epsilonS2Three_smul_pRep_alternatingGroup`,
  `epsilonS2Three_smul`, `epsilonS2Three_eq_one_or_neg_one`,
  `epsilonS2Three_distinguishedPartition`, `exists_odd_smul_faceInvolution_pRep`,
  `epsilonS2Three_faceInvolution`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2102.09422v1`):
- Section 5.2, Theorem 5.2 (`th1A`, `main.tex` lines 2029–2040): `card_homCycleFreePartition_six`,
  `card_homogeneous_partition_six`, `epsilonS2Three`, `epsilonS2Three_eq_one_or_neg_one`,
  `epsilonS2Three_faceInvolution`.
- Appendix A (`main.tex` lines 2214–3189): `pRep`, `mem_stabilizer_pRep_iff`,
  `card_stabilizer_pRep`, `natCard_orbit_pRep`, `exists_pRep_smul_eq`,
  `orbit_pRep_pairwise_disjoint`, Remark A.1 (`formulaeps`: `epsilonS2Three_smul_pRep`,
  `epsilonS2Three_smul_pRep_alternatingGroup`), and Remark A.3
  (`exists_odd_smul_faceInvolution_pRep`).
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset

private abbrev G63 := Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)
private abbrev HCF6 := HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3

section OrbitRepresentativesAndStabilizers

/-- The 19 canonical orbit representatives `P_1..P_{19}` (0-indexed as `0..18`) of
`HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3` under the `S_6 × S_3` action. -/
noncomputable def pRep (i : Fin 19) : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3 :=
  homCycleFreeK6EquivValidMasks.symm
    ⟨(K6Tables.pRepMasks i 0, K6Tables.pRepMasks i 1, K6Tables.pRepMasks i 2),
      K6Tables.pRepMasks_valid i⟩

theorem homCycleFreeK6EquivValidMasks_pRep (i : Fin 19) :
    (homCycleFreeK6EquivValidMasks (pRep i)).1 = K6Tables.pRepTriple i :=
  congrArg Subtype.val (homCycleFreeK6EquivValidMasks.apply_symm_apply _)

@[simp] theorem masksOfEdgePartition_pRep (i : Fin 19) :
    masksOfEdgePartition (pRep i).1 = K6Tables.pRepTriple i := by
  rw [← homCycleFreeK6EquivValidMasks_apply]; exact homCycleFreeK6EquivValidMasks_pRep i

@[simp] theorem pRep_comp (i : Fin 19) (c : Fin 3) :
    (pRep i).1.comp c = graphOfMask (K6Tables.pRepMasks i c) := by
  rw [pRep, homCycleFreeK6EquivValidMasks_symm_comp]; fin_cases c <;> rfl

/-- Orbit representative `18` (`P_{19}`) equals `distinguishedPartition 3`. -/
theorem pRep_18_eq_distinguished : pRep 18 = distinguishedPartition 3 := by
  refine Subtype.ext <| EdgePartition.ext_adj fun c u v ↦ ?_
  rw [pRep_comp, graphOfMask_adj, distinguishedPartition_adj, distinguishedColor_def]
  have hc : ∀ c : Fin 3, K6Tables.pRepMasks 18 c =
      if c.1 == 0 then 181 else if c.1 == 1 then 6722 else 25864 := by decide
  rw [hc c]; revert v u c; decide

private lemma codeOfPerm6_eq (σ : Equiv.Perm (Fin 6)) :
    codeOfPerm6 σ = (σ 0, σ 1, σ 2, σ 3, σ 4, σ 5) := by
  have h : (K6Tables.applyPerm6 (codeOfPerm6 σ) 0, K6Tables.applyPerm6 (codeOfPerm6 σ) 1,
      K6Tables.applyPerm6 (codeOfPerm6 σ) 2, K6Tables.applyPerm6 (codeOfPerm6 σ) 3,
      K6Tables.applyPerm6 (codeOfPerm6 σ) 4, K6Tables.applyPerm6 (codeOfPerm6 σ) 5) =
      codeOfPerm6 σ := rfl
  simpa only [applyPerm6_codeOfPerm6] using h.symm

private lemma codeOfPerm3_eq (τ : Equiv.Perm (Fin 3)) : codeOfPerm3 τ = (τ 0, τ 1, τ 2) := by
  have h : (K6Tables.applyPerm3 (codeOfPerm3 τ) 0, K6Tables.applyPerm3 (codeOfPerm3 τ) 1,
      K6Tables.applyPerm3 (codeOfPerm3 τ) 2) = codeOfPerm3 τ := rfl
  simpa only [applyPerm3_codeOfPerm3] using h.symm

private lemma codeOfPerm3_injective : Function.Injective codeOfPerm3 := fun τ₁ τ₂ h ↦ by
  ext x; rw [← applyPerm3_codeOfPerm3 τ₁, ← applyPerm3_codeOfPerm3 τ₂, h]

private lemma prod_smul_eq_iff (g : G63) (P Q : HCF6) :
    g • P = Q ↔ K6Tables.applyActionMasks (codeOfPerm6 g.1) (codeOfPerm3 g.2)
      (homCycleFreeK6EquivValidMasks P).1 = (homCycleFreeK6EquivValidMasks Q).1 := by
  rw [← homCycleFreeK6EquivValidMasks.injective.eq_iff, Subtype.ext_iff,
    ← homCycleFreeK6EquivValidMasks_smul g.1 g.2 P]

private def allPerm3 : List K6Tables.Perm3Code :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private def maskTripleAt (p : Nat × Nat × Nat) (c : Fin 3) : Nat :=
  if c.1 == 0 then p.1 else if c.1 == 1 then p.2.1 else p.2.2

@[simp] private lemma maskTripleAt_zero (p : Nat × Nat × Nat) : maskTripleAt p 0 = p.1 := rfl
@[simp] private lemma maskTripleAt_one (p : Nat × Nat × Nat) : maskTripleAt p 1 = p.2.1 := rfl
@[simp] private lemma maskTripleAt_two (p : Nat × Nat × Nat) : maskTripleAt p 2 = p.2.2 := rfl

private def edgeBit (m : Nat) (u v : Fin 6) : Nat :=
  if K6Tables.pairEdgeIdx u v < 15 then (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 else 0

private def okDeg3 (m0 m1 m2 n0 n1 n2 : Nat) (u v : Fin 6) : Bool :=
  (K6Tables.degMask n0 v == K6Tables.degMask m0 u) &&
    (K6Tables.degMask n1 v == K6Tables.degMask m1 u) &&
    (K6Tables.degMask n2 v == K6Tables.degMask m2 u)

private def okEdge3 (m0 m1 m2 n0 n1 n2 : Nat) (u v a b : Fin 6) : Bool :=
  (edgeBit n0 a b == edgeBit m0 u v) &&
    (edgeBit n1 a b == edgeBit m1 u v) &&
    (edgeBit n2 a b == edgeBit m2 u v)

private def candOrbitConj (p q : Nat × Nat × Nat) :
    List (K6Tables.Perm6Code × K6Tables.Perm3Code) :=
  allPerm3.flatMap fun τc ↦
    let m0 := p.1; let m1 := p.2.1; let m2 := p.2.2
    let n0 := maskTripleAt q τc.1; let n1 := maskTripleAt q τc.2.1; let n2 := maskTripleAt q τc.2.2
    let vs := List.finRange 6
    (vs.filter (okDeg3 m0 m1 m2 n0 n1 n2 0)).flatMap fun a0 ↦
      ((vs.filter (okDeg3 m0 m1 m2 n0 n1 n2 1)).filter fun a1 ↦
        a1 != a0 && okEdge3 m0 m1 m2 n0 n1 n2 0 1 a0 a1).flatMap fun a1 ↦
        ((vs.filter (okDeg3 m0 m1 m2 n0 n1 n2 2)).filter fun a2 ↦ a2 != a0 && a2 != a1 &&
          okEdge3 m0 m1 m2 n0 n1 n2 0 2 a0 a2 &&
          okEdge3 m0 m1 m2 n0 n1 n2 1 2 a1 a2).flatMap fun a2 ↦
          ((vs.filter (okDeg3 m0 m1 m2 n0 n1 n2 3)).filter fun a3 ↦ a3 != a0 && a3 != a1 &&
            a3 != a2 && okEdge3 m0 m1 m2 n0 n1 n2 0 3 a0 a3 &&
            okEdge3 m0 m1 m2 n0 n1 n2 1 3 a1 a3 &&
            okEdge3 m0 m1 m2 n0 n1 n2 2 3 a2 a3).flatMap fun a3 ↦
            ((vs.filter (okDeg3 m0 m1 m2 n0 n1 n2 4)).filter fun a4 ↦
              a4 != a0 && a4 != a1 && a4 != a2 && a4 != a3).flatMap fun a4 ↦
              ((vs.filter (okDeg3 m0 m1 m2 n0 n1 n2 5)).filter fun a5 ↦ a5 != a0 && a5 != a1 &&
                a5 != a2 && a5 != a3 && a5 != a4 &&
                (K6Tables.applyActionMasks (a0, a1, a2, a3, a4, a5) τc p == q)).map
                fun a5 ↦ ((a0, a1, a2, a3, a4, a5), τc)

private lemma permMask_triple_of_applyActionMasks {p q : Nat × Nat × Nat}
    {σ : Equiv.Perm (Fin 6)} {τ : Equiv.Perm (Fin 3)}
    (h : K6Tables.applyActionMasks (codeOfPerm6 σ) (codeOfPerm3 τ) p = q) (c : Fin 3) :
    K6Tables.permMask (codeOfPerm6 σ) (maskTripleAt p c) = maskTripleAt q (τ c) := by
  let pick (k : Nat) : Nat :=
    if (τ 0).1 == k then p.1 else if (τ 1).1 == k then p.2.1 else p.2.2
  have hact : (K6Tables.permMask (codeOfPerm6 σ) (pick 0),
      K6Tables.permMask (codeOfPerm6 σ) (pick 1),
      K6Tables.permMask (codeOfPerm6 σ) (pick 2)) = q := by
    rw [← h, codeOfPerm3_eq τ]
    have h6 : ∀ τc : K6Tables.Perm3Code, K6Tables.isPerm3 τc = true → ∀ a b c : Nat,
        (K6Tables.permMask (codeOfPerm6 σ)
          (if τc.1.1 == 0 then a else if τc.2.1.1 == 0 then b else c),
         K6Tables.permMask (codeOfPerm6 σ)
          (if τc.1.1 == 1 then a else if τc.2.1.1 == 1 then b else c),
         K6Tables.permMask (codeOfPerm6 σ)
          (if τc.1.1 == 2 then a else if τc.2.1.1 == 2 then b else c)) =
        K6Tables.applyActionMasks (codeOfPerm6 σ) τc (a, b, c) := by
      intro ⟨x, y, z⟩ hxyz a b c
      fin_cases x <;> fin_cases y <;> fin_cases z <;> first | exact absurd hxyz (by decide) | rfl
    exact h6 (τ 0, τ 1, τ 2) (by rw [← codeOfPerm3_eq τ]; exact isPerm3_codeOfPerm3 τ)
      p.1 p.2.1 p.2.2
  have hpick : pick (τ c).1 = maskTripleAt p c := by
    have h01 : (τ 0).1 ≠ (τ 1).1 := Fin.val_ne_of_ne (τ.injective.ne (by decide))
    have h02 : (τ 0).1 ≠ (τ 2).1 := Fin.val_ne_of_ne (τ.injective.ne (by decide))
    have h12 : (τ 1).1 ≠ (τ 2).1 := Fin.val_ne_of_ne (τ.injective.ne (by decide))
    fin_cases c <;> simp [pick, h01, h02, h12]
  have hk : τ c = 0 ∨ τ c = 1 ∨ τ c = 2 := by generalize τ c = k; fin_cases k <;> simp
  rcases hk with hk | hk | hk <;> rw [hk] at hpick ⊢ <;> rw [← hpick]
  exacts [congrArg Prod.fst hact, congrArg (Prod.fst ∘ Prod.snd) hact,
    congrArg (Prod.snd ∘ Prod.snd) hact]

private lemma degMask_permMask {σ : Equiv.Perm (Fin 6)} {m n : Nat}
    (h : K6Tables.permMask (codeOfPerm6 σ) m = n) (u : Fin 6) :
    K6Tables.degMask n (σ u) = K6Tables.degMask m u := by
  classical
  have hg : (graphOfMask m).map σ.toEmbedding = graphOfMask n := by
    rw [← h, graphOfMask_permMask]
  rw [degMask_eq_degree, degMask_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ σ.symm w) (fun w hw ↦ ?_)
    (fun _ _ _ _ heq ↦ σ.symm.injective heq) (fun w hw ↦ ⟨σ w, ?_, by simp⟩)
  · rw [mem_neighborFinset, ← hg, map_adj] at hw; rcases hw with ⟨a, b, hab, ha, hb⟩
    obtain rfl : a = u := σ.injective ha; subst hb; simpa [mem_neighborFinset] using hab
  · rw [mem_neighborFinset] at hw ⊢; rw [← hg, map_adj]; exact ⟨u, w, hw, rfl, rfl⟩

private lemma edgeBit_permMask {σ : Equiv.Perm (Fin 6)} {m n : Nat}
    (h : K6Tables.permMask (codeOfPerm6 σ) m = n) {u v : Fin 6} (huv : u ≠ v) :
    edgeBit n (σ u) (σ v) = edgeBit m u v := by
  have hlt : ∀ a b : Fin 6, K6Tables.pairEdgeIdx a b < 15 ↔ a ≠ b := by decide
  have hadj : (graphOfMask n).Adj (σ u) (σ v) ↔ (graphOfMask m).Adj u v := by
    rw [← show (graphOfMask m).map σ.toEmbedding = graphOfMask n by rw [← h, graphOfMask_permMask],
      map_adj]
    simp only [Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ σ.injective ha ▸ σ.injective hb ▸ hab,
      fun hab ↦ ⟨u, v, hab, rfl, rfl⟩⟩
  rw [graphOfMask_adj, graphOfMask_adj] at hadj
  have hmod : (n / 2 ^ K6Tables.pairEdgeIdx (σ u) (σ v)) % 2 = 1 ↔
      (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1 := by simpa [huv, σ.injective.ne huv] using hadj
  simp only [edgeBit, (hlt u v).mpr huv, (hlt (σ u) (σ v)).mpr (σ.injective.ne huv), ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ K6Tables.pairEdgeIdx (σ u) (σ v)) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ K6Tables.pairEdgeIdx u v) with b | b <;>
    simp_all

private lemma mem_candOrbitConj_of_applyActionMasks
    {p q : Nat × Nat × Nat} {σ : Equiv.Perm (Fin 6)} {τ : Equiv.Perm (Fin 3)}
    (h : K6Tables.applyActionMasks (codeOfPerm6 σ) (codeOfPerm3 τ) p = q) :
    (codeOfPerm6 σ, codeOfPerm3 τ) ∈ candOrbitConj p q := by
  have hallP3 : ∀ a b c : Fin 3, K6Tables.isPerm3 (a, b, c) = true → (a, b, c) ∈ allPerm3 := by
    decide
  have hτ_mem : codeOfPerm3 τ ∈ allPerm3 := by
    have hp := isPerm3_codeOfPerm3 τ; rw [codeOfPerm3_eq τ] at hp ⊢; exact hallP3 _ _ _ hp
  refine List.mem_flatMap.mpr ⟨codeOfPerm3 τ, hτ_mem, ?_⟩
  have hm0 := permMask_triple_of_applyActionMasks h 0
  have hm1 := permMask_triple_of_applyActionMasks h 1
  have hm2 := permMask_triple_of_applyActionMasks h 2
  rw [codeOfPerm3_eq τ]
  have hdeg (u : Fin 6) : okDeg3 p.1 p.2.1 p.2.2 (maskTripleAt q (τ 0))
      (maskTripleAt q (τ 1)) (maskTripleAt q (τ 2)) u (σ u) = true := by
    simp only [okDeg3, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨degMask_permMask hm0 u, degMask_permMask hm1 u⟩, degMask_permMask hm2 u⟩
  have hed (u v : Fin 6) (huv : u ≠ v := by decide) : okEdge3 p.1 p.2.1 p.2.2
      (maskTripleAt q (τ 0)) (maskTripleAt q (τ 1)) (maskTripleAt q (τ 2)) u v (σ u) (σ v) =
      true := by
    simp only [okEdge3, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨edgeBit_permMask hm0 huv, edgeBit_permMask hm1 huv⟩, edgeBit_permMask hm2 huv⟩
  have hne (u v : Fin 6) (huv : u ≠ v := by decide) : (σ u != σ v) = true :=
    bne_iff_ne.mpr (σ.injective.ne huv)
  have hmem (u : Fin 6) : σ u ∈ (List.finRange 6).filter (okDeg3 p.1 p.2.1 p.2.2
      (maskTripleAt q (τ 0)) (maskTripleAt q (τ 1)) (maskTripleAt q (τ 2)) u) :=
    List.mem_filter.mpr ⟨List.mem_finRange _, hdeg u⟩
  have hact : (K6Tables.applyActionMasks (σ 0, σ 1, σ 2, σ 3, σ 4, σ 5)
      (τ 0, τ 1, τ 2) p == q) = true := by
    rw [beq_iff_eq, ← codeOfPerm6_eq σ, ← codeOfPerm3_eq τ]; exact h
  rw [codeOfPerm6_eq σ]; dsimp only
  refine List.mem_flatMap.mpr ⟨σ 0, hmem 0, ?_⟩
  refine List.mem_flatMap.mpr ⟨σ 1, List.mem_filter.mpr ⟨hmem 1, by simp [hne 1 0, hed 0 1]⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨σ 2, List.mem_filter.mpr
    ⟨hmem 2, by simp [hne 2 0, hne 2 1, hed 0 2, hed 1 2]⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨σ 3, List.mem_filter.mpr
    ⟨hmem 3, by simp [hne 3 0, hne 3 1, hne 3 2, hed 0 3, hed 1 3, hed 2 3]⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨σ 4, List.mem_filter.mpr
    ⟨hmem 4, by simp [hne 4 0, hne 4 1, hne 4 2, hne 4 3]⟩, ?_⟩
  exact List.mem_map.mpr ⟨σ 5, List.mem_filter.mpr
    ⟨hmem 5, by simp [hne 5 0, hne 5 1, hne 5 2, hne 5 3, hne 5 4, hact]⟩, rfl⟩

private lemma candOrbitConj_diag_subset :
    ∀ i : Fin 19, (candOrbitConj (K6Tables.pRepTriple i) (K6Tables.pRepTriple i)).all
      (· ∈ K6Tables.pRepStab i) = true := by decide

private lemma candOrbitConj_offdiag_empty :
    (List.finRange 19).all (fun i ↦ (List.finRange 19).all fun j ↦
      !(i < j) || (candOrbitConj (K6Tables.pRepTriple i) (K6Tables.pRepTriple j)).isEmpty) =
      true := by decide

/-- Membership in `MulAction.stabilizer (S_6 × S_3) (pRep i)` is equivalent to table membership
in `K6Tables.pRepStab i`. -/
theorem mem_stabilizer_pRep_iff (i : Fin 19) (g : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) :
    g ∈ MulAction.stabilizer (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) (pRep i) ↔
      (codeOfPerm6 g.1, codeOfPerm3 g.2) ∈ K6Tables.pRepStab i := by
  rw [MulAction.mem_stabilizer_iff, prod_smul_eq_iff, homCycleFreeK6EquivValidMasks_pRep]
  refine ⟨fun h ↦ of_decide_eq_true (List.all_eq_true.mp (candOrbitConj_diag_subset i) _
      (mem_candOrbitConj_of_applyActionMasks h)), fun hmem ↦ ?_⟩
  have hall := List.all_eq_true.mp (K6Tables.pRepStab_valid i) _ hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hall; exact hall.2

/-- Exact cardinality of the stabilizer of `pRep i` in `S_6 × S_3`. -/
theorem card_stabilizer_pRep (i : Fin 19) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) (pRep i)) =
      (K6Tables.pRepStab i).length := by
  classical
  let S : Finset G63 := univ.filter fun g : G63 ↦ g ∈ MulAction.stabilizer G63 (pRep i)
  let enc (g : G63) : K6Tables.Perm6Code × K6Tables.Perm3Code := (codeOfPerm6 g.1, codeOfPerm3 g.2)
  have henc_inj : Function.Injective enc := fun g₁ g₂ h ↦ Prod.ext
    (codeOfPerm6_injective (congrArg Prod.fst h)) (codeOfPerm3_injective (congrArg Prod.snd h))
  have himg : S.image enc = (K6Tables.pRepStab i).toFinset := by
    ext x; simp only [S, mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset,
      mem_stabilizer_pRep_iff]
    refine ⟨fun ⟨g, hg, hgx⟩ ↦ hgx ▸ hg, fun hx ↦ ?_⟩
    have hall := List.all_eq_true.mp (K6Tables.pRepStab_valid i) x hx
    simp only [Bool.and_eq_true] at hall
    refine ⟨(perm6OfCode hall.1.1, perm3OfCode hall.1.2), ?_, ?_⟩ <;>
      simp [enc, codeOfPerm6_perm6OfCode, codeOfPerm3_perm3OfCode, hx]
  rw [Fintype.card_subtype, show (univ.filter fun g : G63 ↦
      g ∈ MulAction.stabilizer G63 (pRep i)) = S from rfl,
    ← Finset.card_image_of_injective S henc_inj, himg,
    List.toFinset_card_of_nodup (K6Tables.pRepStab_nodup i)]

/-- Every stabilizer element of `pRep i` has an even `S_3` component (`g.2 ∈ A_3`). -/
theorem stabilizer_pRep_snd_mem_alternatingGroup {i : Fin 19}
    {g : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)}
    (hg : g ∈ MulAction.stabilizer (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) (pRep i)) :
    g.2 ∈ alternatingGroup (Fin 3) := by
  have hall := List.all_eq_true.mp (K6Tables.pRepStab_even_perm3 i) _
    ((mem_stabilizer_pRep_iff i g).mp hg)
  rw [Bool.not_eq_true'] at hall; exact (isOddPerm3_codeOfPerm3_eq_false_iff g.2).mp hall

/-- Every stabilizer element of `pRep i` has `Equiv.Perm.sign g.2 = 1`. -/
theorem stabilizer_pRep_snd_sign {i : Fin 19}
    {g : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)}
    (hg : g ∈ MulAction.stabilizer (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) (pRep i)) :
    Equiv.Perm.sign g.2 = 1 :=
  Equiv.Perm.mem_alternatingGroup.mp (stabilizer_pRep_snd_mem_alternatingGroup hg)

/-- Cardinality of the `S_6 × S_3`-orbit of `pRep i` is `4320 / (K6Tables.pRepStab i).length`. -/
theorem natCard_orbit_pRep (i : Fin 19) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) (pRep i)) =
      4320 / (K6Tables.pRepStab i).length := by
  classical
  rw [Nat.card_eq_fintype_card]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G63 (pRep i)
  rw [card_stabilizer_pRep i, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, show Nat.factorial 6 * Nat.factorial 3 = 4320 by decide]
    at horb
  exact Nat.eq_div_of_mul_eq_left (K6Tables.pRepStab_lengths.2.2 i).1.ne' horb

end OrbitRepresentativesAndStabilizers

section OrbitExhaustionAndCounting

private lemma sum_pow2_mem_chooseSumMasks (m0 : Nat) :
    ∀ (L : List (Fin 15)) (_ : L.Nodup) (S : Finset (Fin 15)),
      (∀ j ∈ S, j ∈ L) → (∀ j ∈ S, (m0 / 2 ^ j.1) % 2 = 0) →
      (∑ j ∈ S, 2 ^ j.1) ∈ K6Tables.chooseSumMasks (#S) (L.filterMap fun idx ↦
        if (m0 / 2 ^ idx.1) % 2 == 0 then some (2 ^ idx.1) else none)
  | [], _, S, hsub, _ => by
    obtain rfl : S = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj ↦ by simpa using hsub j hj
    simp
  | a :: L, hnd, S, hsub, hzero => by
    have hnd' := (List.nodup_cons.mp hnd).2
    have hsub_of (ha : a ∉ S) : ∀ j ∈ S, j ∈ L := fun j hj ↦
      (List.mem_cons.mp (hsub j hj)).resolve_left fun hja ↦ ha (hja ▸ hj)
    by_cases hbit : (m0 / 2 ^ a.1) % 2 = 0
    · simp only [List.filterMap_cons, hbit, beq_self_eq_true, ↓reduceIte]
      by_cases haS : a ∈ S
      · rw [← Finset.card_erase_add_one haS,
          ← Finset.add_sum_erase S (fun j : Fin 15 ↦ 2 ^ j.1) haS]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, sum_pow2_mem_chooseSumMasks m0 L hnd'
          (S.erase a) (fun j hj ↦ (List.mem_cons.mp (hsub j (mem_of_mem_erase hj))).resolve_left
            fun hja ↦ ne_of_mem_erase hj hja) (fun j hj ↦ hzero j (mem_of_mem_erase hj)), rfl⟩)
      · have ih := sum_pow2_mem_chooseSumMasks m0 L hnd' S (hsub_of haS) hzero
        rcases eq_or_ne (#S) 0 with hc0 | hne
        · rw [Finset.card_eq_zero.mp hc0]; simp
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [hk] at ih ⊢; exact List.mem_append_right _ ih
    · rw [show (a :: L).filterMap (fun idx : Fin 15 ↦
          if (m0 / 2 ^ idx.1) % 2 == 0 then some (2 ^ idx.1) else none) = L.filterMap _ by
        rw [List.filterMap_cons_none]; simp [hbit]]
      exact sum_pow2_mem_chooseSumMasks m0 L hnd' S (hsub_of fun ha ↦ hbit (hzero a ha)) hzero

private lemma finRange15_filterMap_compl (m : Nat) :
    (List.finRange 15).filterMap (fun idx : Fin 15 ↦
      if (m / 2 ^ idx.1) % 2 == 0 then some (2 ^ idx.1) else none) =
      K6Tables.complEdgeWeights m := by
  have hr : List.range 15 = (List.finRange 15).map Fin.val := by decide
  change _ = (List.range 15).filterMap (fun idx ↦
    if (m / 2 ^ idx) % 2 == 0 then some (2 ^ idx) else none)
  rw [hr, List.filterMap_map]; rfl

private lemma fin_bit_sum_of_lt_pow15 (m : Nat) (hm : m < 32768) :
    ∑ k : Fin 15, (if (m / 2 ^ k.1) % 2 = 1 then 2 ^ k.1 else 0) = m := by
  have heq : ∀ n m : Nat, (∑ k : Fin n, if (m / 2 ^ k.1) % 2 = 1 then 2 ^ k.1 else 0) =
      m % 2 ^ n := by
    intro n; induction n with
    | zero => intro _; simp [Nat.mod_one]
    | succ n ih =>
      intro m; rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
      rw [ih m, Nat.mod_pow_succ]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with hb | hb <;> simp [hb]
  rw [heq 15 m, Nat.mod_eq_of_lt (by omega : m < 2 ^ 15)]

private lemma edgeCountMask_eq_sum_fin15 (m : Nat) :
    K6Tables.edgeCountMask m = ∑ k : Fin 15, (m / 2 ^ k.1) % 2 := by
  change (m % 2) + (m / 2 % 2) + (m / 2 / 2 % 2) + (m / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 % 2) + (m / 2 / 2 / 2 / 2 / 2 % 2) + (m / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) + (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) + (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
    Nat.div_div_eq_div_mul]; norm_num; omega

/-- Every homogeneous cycle-free 3-partition of `K_6` lies in the `S_6 × S_3`-orbit of some
representative `pRep i`. -/
theorem exists_pRep_smul_eq (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    ∃ (i : Fin 19) (g : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)), g • pRep i = P := by
  obtain ⟨t, σ₀, hcomp0⟩ := HomCycleFreePartition.exists_canonMask_perm P 0
  let Q : HCF6 := (σ₀⁻¹, (1 : Equiv.Perm (Fin 3))) • P
  have hQ0 : Q.1.comp 0 = graphOfMask (K6Tables.canonMask t) := by
    rw [homCycleFree_prod_smul_val, prod_smul_def, EdgePartition.comp_permColor,
      EdgePartition.comp_permVertexTop, inv_one, Equiv.Perm.coe_one, id_eq, hcomp0,
      SimpleGraph.map_map]; ext u v; simp
  let x := homCycleFreeK6EquivValidMasks Q
  rcases hx1 : x.1 with ⟨m0, m1, m2⟩
  have hx2 : K6Tables.isValidPartMasks (m0, m1, m2) = true := hx1 ▸ x.2
  have hx_symm : homCycleFreeK6EquivValidMasks.symm ⟨(m0, m1, m2), hx2⟩ = Q := by
    rw [show (⟨(m0, m1, m2), hx2⟩ : {t // K6Tables.isValidPartMasks t = true}) = x from
      Subtype.ext hx1.symm]; exact homCycleFreeK6EquivValidMasks.symm_apply_apply Q
  have hQc0 : Q.1.comp 0 = graphOfMask m0 := by
    simpa [hx_symm] using homCycleFreeK6EquivValidMasks_symm_comp hx2 0
  have hQc1 : Q.1.comp 1 = graphOfMask m1 := by
    simpa [hx_symm] using homCycleFreeK6EquivValidMasks_symm_comp hx2 1
  have hv : ((m0 + m1 + m2 == 32767) && (K6Tables.edgeCountMask m0 == 5) &&
      (K6Tables.edgeCountMask m1 == 5) && (K6Tables.edgeCountMask m2 == 5) &&
      K6Tables.isConnMask m0 && K6Tables.isConnMask m1 && K6Tables.isConnMask m2) = true := hx2
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  have ht_lt : K6Tables.canonMask t < 32768 := by fin_cases t <;> decide
  have hm0_eq : m0 = K6Tables.canonMask t := by
    have h := congrArg (fun G ↦ @maskOfGraph G (Classical.decRel _)) (hQc0.symm.trans hQ0)
    rwa [maskOfGraph_congr _ _ _, maskOfGraph_graphOfMask (by omega : m0 < 32768),
      maskOfGraph_congr _ _ _, maskOfGraph_graphOfMask ht_lt] at h
  have hm2_eq : m2 = K6Tables.fullMask15 - (m0 + m1) := by change m2 = 32767 - (m0 + m1); omega
  let S : Finset (Fin 15) := univ.filter fun j : Fin 15 ↦ (m1 / 2 ^ j.1) % 2 = 1
  have hS_sum : ∑ j ∈ S, 2 ^ j.1 = m1 := by
    rw [← fin_bit_sum_of_lt_pow15 m1 (by omega), Finset.sum_filter]
  have hS_card : #S = 5 := by
    rw [← hv.1.1.1.1.2, edgeCountMask_eq_sum_fin15, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rcases Nat.mod_two_eq_zero_or_one (m1 / 2 ^ j.1) with hb | hb <;> simp [hb]
  have hS_zero : ∀ j ∈ S, (K6Tables.canonMask t / 2 ^ j.1) % 2 = 0 := fun j hj ↦ by
    have hne : ∀ k : Fin 15, (K6Tables.edgePair k).1 ≠ (K6Tables.edgePair k).2 := by decide
    have h1 : (Q.1.comp 1).Adj (K6Tables.edgePair j).1 (K6Tables.edgePair j).2 := by
      rw [hQc1, graphOfMask_adj]
      exact ⟨hne j, by rw [K6Tables.pairEdgeIdx_edgePair]; exact (mem_filter.mp hj).2⟩
    have h0 : ¬ (Q.1.comp 0).Adj (K6Tables.edgePair j).1 (K6Tables.edgePair j).2 :=
      fun h0 ↦ SimpleGraph.disjoint_left.mp
        (Q.1.pairwise_disjoint (by decide : (1 : Fin 3) ≠ 0)) _ _ h1 h0
    rw [hQ0, graphOfMask_adj, K6Tables.pairEdgeIdx_edgePair] at h0
    have hneq1 : (K6Tables.canonMask t / 2 ^ j.1) % 2 ≠ 1 := fun ha ↦ h0 ⟨hne j, ha⟩
    have := Nat.mod_lt (K6Tables.canonMask t / 2 ^ j.1) (by decide : 0 < 2); omega
  have hm1_mem_comp : m1 ∈ (K6Tables.compWitnesses t).map Prod.fst := by
    have hch : m1 ∈ K6Tables.chooseSumMasks 5
        (K6Tables.complEdgeWeights (K6Tables.canonMask t)) := by
      rw [← hS_sum, ← hS_card, ← finRange15_filterMap_compl]
      exact sum_pow2_mem_chooseSumMasks (K6Tables.canonMask t) (List.finRange 15)
        (List.nodup_finRange 15) S (fun j _ ↦ List.mem_finRange j) hS_zero
    have hcomp := List.all_eq_true.mp (K6Tables.compWitnesses_complete t) m1 hch
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcomp
    rcases hcomp with hbad | hgood
    · exfalso; rw [← hm0_eq, ← hm2_eq, hx2] at hbad; cases hbad
    · simpa using hgood
  obtain ⟨⟨m1', j, σ₁c, τ₁c⟩, hw_mem, hm1_eq⟩ := List.mem_map.mp hm1_mem_comp
  dsimp only at hm1_eq; subst hm1_eq
  have hval := List.all_eq_true.mp (K6Tables.compWitnesses_valid t) _ hw_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hval
  obtain ⟨⟨⟨hσ₁, hτ₁⟩, -⟩, hact⟩ := hval
  refine ⟨j, (σ₀ * perm6OfCode hσ₁, perm3OfCode hτ₁), ?_⟩
  rw [show ((σ₀ * perm6OfCode hσ₁, perm3OfCode hτ₁) : G63) • pRep j =
      (σ₀, (1 : Equiv.Perm (Fin 3))) • ((perm6OfCode hσ₁, perm3OfCode hτ₁) • pRep j) by
      rw [← mul_smul]; rfl,
    show (perm6OfCode hσ₁, perm3OfCode hτ₁) • pRep j = Q by
      rw [prod_smul_eq_iff, homCycleFreeK6EquivValidMasks_pRep, codeOfPerm6_perm6OfCode,
        codeOfPerm3_perm3OfCode, hact, ← hm0_eq, ← hm2_eq]; exact hx1.symm]
  dsimp only [Q]
  rw [← mul_smul, show (σ₀, (1 : Equiv.Perm (Fin 3))) * (σ₀⁻¹, (1 : Equiv.Perm (Fin 3))) = 1 from
    by ext <;> simp, one_smul]

/-- The `S_6 × S_3`-orbits of the 19 representatives `pRep 0..18` are pairwise disjoint. -/
theorem orbit_pRep_pairwise_disjoint :
    Pairwise fun i j : Fin 19 ↦
      Disjoint (MulAction.orbit (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) (pRep i))
        (MulAction.orbit (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) (pRep j)) := by
  have horb_ne {a b : Fin 19} (hab : a < b) :
      Disjoint (MulAction.orbit G63 (pRep a)) (MulAction.orbit G63 (pRep b)) := by
    rw [Set.disjoint_left]; rintro x ⟨g₁, rfl⟩ ⟨g₂, hg₂⟩; dsimp only at hg₂
    have hact : (g₂⁻¹ * g₁) • pRep a = pRep b := by rw [mul_smul, ← hg₂, inv_smul_smul]
    rw [prod_smul_eq_iff, homCycleFreeK6EquivValidMasks_pRep,
      homCycleFreeK6EquivValidMasks_pRep] at hact
    have hcand := mem_candOrbitConj_of_applyActionMasks hact
    have hempty := List.all_eq_true.mp (List.all_eq_true.mp candOrbitConj_offdiag_empty
      a (List.mem_finRange a)) b (List.mem_finRange b)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.isEmpty_iff] at hempty
    rcases hempty with hle | he
    · exact absurd hab (not_lt.mpr hle)
    · rw [he] at hcand; simp at hcand
  intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
  exacts [horb_ne hlt, (horb_ne hgt).symm]

/-- Total number of homogeneous cycle-free 3-partitions of `K_6` is `66240`. -/
theorem card_homCycleFreePartition_six :
    Fintype.card (HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) = 66240 := by
  classical
  let O (i : Fin 19) : Finset HCF6 := (MulAction.orbit G63 (pRep i)).toFinset
  have huniv : univ.biUnion O = univ := by
    ext P; simp only [mem_biUnion, mem_univ, true_and, O, Set.mem_toFinset]
    exact ⟨fun _ ↦ trivial, fun _ ↦ let ⟨i, g, hg⟩ := exists_pRep_smul_eq P; ⟨i, g, hg⟩⟩
  have hdisj : (↑(univ : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint O := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun x hi hj ↦ Set.disjoint_left.mp
      (orbit_pRep_pairwise_disjoint hij) (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  have hOi (i : Fin 19) : #(O i) = 4320 / (K6Tables.pRepStab i).length := by
    dsimp only [O]; rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, natCard_orbit_pRep]
  rw [← card_univ, ← huniv, card_biUnion hdisj]; simp_rw [hOi]
  rw [show (univ : Finset (Fin 19)) = (List.finRange 19).toFinset from by ext i; simp,
    List.sum_toFinset _ (List.nodup_finRange 19)]
  exact K6Tables.pRepStab_lengths.2.1

/-- Noncomputable `Fintype` structure on homogeneous `k`-edge partitions of `G`. -/
@[instance_reducible]
noncomputable def instFintypeHomogeneousEdgePartition {V : Type*} {G : SimpleGraph V} {k : ℕ}
    [Fintype G.edgeSet] : Fintype {P : EdgePartition G k // P.IsHomogeneous} := by
  classical exact Subtype.fintype _

attribute [local instance] instFintypeHomogeneousEdgePartition

/-- Total number of homogeneous 3-partitions of `K_6` is `756756`. -/
theorem card_homogeneous_partition_six :
    Fintype.card {P : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3 // P.IsHomogeneous} = 756756 := by
  classical
  let E := (⊤ : SimpleGraph (Fin 6)).edgeSet
  have hcardE : Fintype.card E = 15 := by
    rw [card_edgeSet, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hcard_eq (P : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3) (c : Fin 3) :
      #{e : E | P.toEdgeLabeling e = c} = #(P.comp c).edgeFinset :=
    Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ by rw [mem_edgeFinset, ← P.toEdgeLabeling_eq_iff]; exact (mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, edgeSet_mono (P.comp_le c)
        (mem_edgeFinset.mp he)⟩, mem_filter.mpr ⟨mem_univ _,
        (P.toEdgeLabeling_eq_iff _ c).mpr (mem_edgeFinset.mp he)⟩, rfl⟩)
  have hhom_iff (P : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3) : P.IsHomogeneous ↔
      #{e : E | P.toEdgeLabeling e = 0} = 5 ∧ #{e : E | P.toEdgeLabeling e = 1} = 5 := by
    refine ⟨fun hP ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have hc (c : Fin 3) : #(P.comp c).edgeFinset = 5 := by
        have hsum : ∑ i : Fin 3, (P.comp i).edgeSet.ncard = 15 := by
          rw [P.sum_ncard_edgeSet_comp, ← coe_edgeFinset, Set.ncard_coe_finset,
            card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
        simp_rw [(EdgePartition.isHomogeneous_def P).mp hP _ c, Finset.sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul] at hsum
        rw [← coe_edgeFinset, Set.ncard_coe_finset] at hsum; omega
      exact ⟨(hcard_eq P 0).trans (hc 0), (hcard_eq P 1).trans (hc 1)⟩
    · have hsum : ∑ c : Fin 3, #{e : E | P.toEdgeLabeling e = c} = Fintype.card E := by
        rw [← card_univ, ← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr
          fun e ha hb ↦ hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))]
        congr 1; ext e; simp only [mem_biUnion, mem_univ, mem_filter, true_and, iff_true]
        exact ⟨P.toEdgeLabeling e, rfl⟩
      rw [Fin.sum_univ_three, h0, h1, hcardE] at hsum
      have h2 : #{e : E | P.toEdgeLabeling e = 2} = 5 := by omega
      exact EdgePartition.isHomogeneous_iff_edgeFinset_card.mpr fun i j ↦ by
        rw [← hcard_eq P i, ← hcard_eq P j]
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          h0, h1, h2]
  let L := {f : (⊤ : SimpleGraph (Fin 6)).EdgeLabeling (Fin 3) //
    #{e : E | f e = 0} = 5 ∧ #{e : E | f e = 1} = 5}
  let T := {p : Finset E × Finset E // #p.1 = 5 ∧ #p.2 = 5 ∧ Disjoint p.1 p.2}
  let e1 : {P : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3 // P.IsHomogeneous} ≃ L :=
    { toFun := fun P ↦ ⟨P.1.toEdgeLabeling, (hhom_iff P.1).mp P.2⟩
      invFun := fun f ↦ ⟨EdgePartition.ofEdgeLabeling f.1, (hhom_iff _).mpr (by
        rw [EdgePartition.toEdgeLabeling_ofEdgeLabeling]; exact f.2)⟩
      left_inv := fun P ↦ Subtype.ext (EdgePartition.ofEdgeLabeling_toEdgeLabeling P.1)
      right_inv := fun f ↦ Subtype.ext (EdgePartition.toEdgeLabeling_ofEdgeLabeling f.1) }
  let e2 : L ≃ T :=
    { toFun := fun f ↦ ⟨(univ.filter fun e ↦ f.1 e = 0, univ.filter fun e ↦ f.1 e = 1),
        f.2.1, f.2.2, Finset.disjoint_left.mpr fun e h0 h1 ↦ by
          simp only [mem_filter] at h0 h1; exact absurd (h0.2.symm.trans h1.2) (by decide)⟩
      invFun := fun p ↦ ⟨fun e ↦ if e ∈ p.1.1 then 0 else if e ∈ p.1.2 then 1 else 2,
        Eq.trans (congrArg Finset.card (by
          ext e; simp only [mem_filter, mem_univ, true_and]; split_ifs <;> simp_all)) p.2.1,
        Eq.trans (congrArg Finset.card (by
          ext e; simp only [mem_filter, mem_univ, true_and]; split_ifs with ha hb
          · exact ⟨(by cases ·), fun he ↦ absurd ha (Finset.disjoint_right.mp p.2.2.2 he)⟩
          · exact ⟨fun _ ↦ hb, fun _ ↦ rfl⟩
          · exact ⟨(by cases ·), fun he ↦ absurd he hb⟩)) p.2.2.1⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun e ↦ by
        dsimp only; simp only [mem_filter, mem_univ, true_and]
        generalize f.1 e = c; fin_cases c <;> simp
      right_inv := fun ⟨⟨S₀, S₁⟩, _, _, hdisj⟩ ↦ Subtype.ext <| Prod.ext (by
        ext e; simp only [mem_filter, mem_univ, true_and]; split_ifs <;> simp_all) (by
        ext e; simp only [mem_filter, mem_univ, true_and]; split_ifs with ha hb
        · exact ⟨(by cases ·), fun he ↦ absurd ha (Finset.disjoint_right.mp hdisj he)⟩
        · exact ⟨fun _ ↦ hb, fun _ ↦ rfl⟩
        · exact ⟨(by cases ·), fun he ↦ absurd he hb⟩) }
  let e3 : T ≃ (S₀ : ↥(univ.powersetCard 5)) × ↥((S₀.1ᶜ).powersetCard 5) :=
    { toFun := fun p ↦ ⟨⟨p.1.1, mem_powersetCard.mpr ⟨subset_univ _, p.2.1⟩⟩,
        ⟨p.1.2, mem_powersetCard.mpr
          ⟨Finset.subset_compl_iff_disjoint_right.mpr p.2.2.2.symm, p.2.2.1⟩⟩⟩
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), (mem_powersetCard.mp q.1.2).2,
        (mem_powersetCard.mp q.2.2).2,
        (Finset.subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp q.2.2).1).symm⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun q ↦ by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  rw [Fintype.card_congr (e1.trans (e2.trans e3)), Fintype.card_sigma]
  have hterm (S₀ : ↥((univ : Finset E).powersetCard 5)) :
      Fintype.card ↥((S₀.1ᶜ).powersetCard 5) = Nat.choose 10 5 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl, hcardE,
      (mem_powersetCard.mp S₀.2).2]
  simp_rw [hterm, Finset.sum_const, card_univ, Fintype.card_coe, Finset.card_powersetCard,
    card_univ, hcardE, smul_eq_mul]; decide

end OrbitExhaustionAndCounting

section EpsilonAndTheorem52

/-- Sign map $\varepsilon^{S^2}_3 : \mathcal{P}^{h,cf}_3(K_6) \to \mathbb{Z}$ taking values in
`{1, -1}` via `(σ, τ) • P_i ↦ sign(τ)`. -/
noncomputable def epsilonS2Three (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) : ℤ :=
  (Equiv.Perm.sign (exists_pRep_smul_eq P).choose_spec.choose.2 : ℤ)

/-- Remark A.1 (`formulaeps`): `ε^{S^2}_3((σ, τ) • P_i) = sign(τ)` for every `i : Fin 19`. -/
theorem epsilonS2Three_smul_pRep (i : Fin 19)
    (g : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3)) :
    epsilonS2Three (g • pRep i) = (Equiv.Perm.sign g.2 : ℤ) := by
  dsimp only [epsilonS2Three]
  set i₀ := (exists_pRep_smul_eq (g • pRep i)).choose
  set g₀ := (exists_pRep_smul_eq (g • pRep i)).choose_spec.choose
  have hg₀ : g₀ • pRep i₀ = g • pRep i :=
    (exists_pRep_smul_eq (g • pRep i)).choose_spec.choose_spec
  have hi₀ : i₀ = i := by
    by_contra hne
    exact Set.disjoint_left.mp (orbit_pRep_pairwise_disjoint hne) ⟨g₀, rfl⟩ ⟨g, hg₀.symm⟩
  have hmem : g⁻¹ * g₀ ∈ MulAction.stabilizer G63 (pRep i) := by
    rw [MulAction.mem_stabilizer_iff]; change (g⁻¹ * g₀) • pRep i = pRep i
    rw [mul_smul, show g₀ • pRep i = g • pRep i from hi₀ ▸ hg₀, inv_smul_smul]
  have hs := stabilizer_pRep_snd_sign hmem
  change Equiv.Perm.sign (g.2⁻¹ * g₀.2) = 1 at hs
  rw [map_mul, map_inv] at hs; rw [(eq_of_inv_mul_eq_one hs).symm]

/-- Remark A.1 (`formulaeps`): `+1` when `τ ∈ A_3` and `-1` when `τ ∉ A_3`. -/
theorem epsilonS2Three_smul_pRep_alternatingGroup (i : Fin 19)
    (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 3)) :
    (τ ∈ alternatingGroup (Fin 3) → epsilonS2Three ((σ, τ) • pRep i) = 1) ∧
      (τ ∉ alternatingGroup (Fin 3) → epsilonS2Three ((σ, τ) • pRep i) = -1) := by
  rw [epsilonS2Three_smul_pRep i (σ, τ), Equiv.Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

/-- Equivariance of `epsilonS2Three` under the `S_6 × S_3` action. -/
theorem epsilonS2Three_smul (g : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 3))
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    epsilonS2Three (g • P) = (Equiv.Perm.sign g.2 : ℤ) * epsilonS2Three P := by
  obtain ⟨i, h, rfl⟩ := exists_pRep_smul_eq P
  rw [← mul_smul, epsilonS2Three_smul_pRep, epsilonS2Three_smul_pRep]; simp [Prod.snd_mul, map_mul]

/-- `epsilonS2Three` takes values strictly in `{1, -1}`. -/
theorem epsilonS2Three_eq_one_or_neg_one
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    epsilonS2Three P = 1 ∨ epsilonS2Three P = -1 := by
  obtain ⟨i, g, rfl⟩ := exists_pRep_smul_eq P
  rw [epsilonS2Three_smul_pRep]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g.2) with h | h <;> simp [h]

@[simp] theorem epsilonS2Three_distinguishedPartition :
    epsilonS2Three (distinguishedPartition 3) = 1 := by
  rw [← pRep_18_eq_distinguished, ← one_smul G63 (pRep 18), epsilonS2Three_smul_pRep]; simp

private lemma exists_tripleAt_eq_faceSym2Set {x y z : Fin 6}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ k : Fin 20, faceSym2Set x y z = faceSym2Set (K6Tables.tripleAt k).1
      (K6Tables.tripleAt k).2.1 (K6Tables.tripleAt k).2.2 := by
  have hlt : ∀ a b c : Fin 6, a < b → b < c → ∃ k : Fin 20, K6Tables.tripleAt k = (a, b, c) := by
    decide
  have hperm {a b c : Fin 6} :
      faceSym2Set a c b = faceSym2Set a b c ∧ faceSym2Set b a c = faceSym2Set a b c ∧
      faceSym2Set b c a = faceSym2Set a b c ∧ faceSym2Set c a b = faceSym2Set a b c ∧
      faceSym2Set c b a = faceSym2Set a b c := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext e; simp [mem_faceSym2Set, Sym2.eq_swap]; tauto)
  have mk (a b c : Fin 6) (hab : a < b) (hbc : b < c) (hs : faceSym2Set x y z = faceSym2Set a b c) :
      ∃ k : Fin 20, faceSym2Set x y z = faceSym2Set (K6Tables.tripleAt k).1
        (K6Tables.tripleAt k).2.1 (K6Tables.tripleAt k).2.2 :=
    let ⟨k, hk⟩ := hlt a b c hab hbc; ⟨k, hk ▸ hs⟩
  rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;> rcases lt_or_gt_of_ne hyz with hyz' | hzy'
  · exact mk x y z hxy' hyz' rfl
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      [exact mk x z y hxz' hzy' hperm.1.symm; exact mk z x y hzx' hxy' hperm.2.2.2.1.symm]
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      [exact mk y x z hyx' hxz' hperm.2.1.symm; exact mk y z x hyz' hzx' hperm.2.2.1.symm]
  · exact mk z y x hzy' hyx' hperm.2.2.2.2.symm

private lemma div_pow2_sub_pow2_mod2 (m e k : Nat) (hk : k ≠ e) (hb : (m / 2 ^ e) % 2 = 1) :
    ((m - 2 ^ e) / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by
  have h1 : 1 ≤ m / 2 ^ e := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb
  have hmul_le : 2 ^ e ≤ m := by
    simpa [one_mul] using (Nat.mul_le_mul_right (2 ^ e) h1).trans (Nat.div_mul_le_self m (2 ^ e))
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hpow : 2 ^ e = 2 ^ k * (2 * 2 ^ (e - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hdiv : m / 2 ^ k = (m - 2 ^ e) / 2 ^ k + 2 * 2 ^ (e - k - 1) := by
      conv_lhs => rw [← show m - 2 ^ e + 2 ^ k * (2 * 2 ^ (e - k - 1)) = m by
          rw [← hpow]; exact Nat.sub_add_cancel hmul_le, Nat.add_mul_div_left _ _ (by positivity)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · let K := 2 ^ k; let E := 2 ^ e; let q := m / K; let r := m % K
    have hm_eq : q * K + r = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m K
    have hr_lt : r < K := Nat.mod_lt m (by positivity)
    have hpow : K = E * (2 * 2 ^ (k - e - 1)) := by
      dsimp only [K, E]; rw [← pow_succ', ← pow_add]; congr 1; omega
    have hsplit : m / E = 2 * (q * 2 ^ (k - e - 1)) + r / E := by
      rw [← hm_eq, hpow, show q * (E * (2 * 2 ^ (k - e - 1))) =
        E * (2 * (q * 2 ^ (k - e - 1))) by ring, Nat.mul_add_div (by positivity)]
    rw [hsplit, Nat.mul_add_mod] at hb
    have hE_le_r : E ≤ r := by
      have hr1 : 1 ≤ r / E := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb
      simpa [one_mul] using (Nat.mul_le_mul_right E hr1).trans (Nat.div_mul_le_self r E)
    have hE_pos : 0 < E := by positivity
    have hdiv_eq : (m - E) / K = q := by
      rw [← show q * K + (r - E) = m - E by have : E ≤ q * K + r := hm_eq ▸ hmul_le; omega,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (by omega : r - E < K), zero_add]
    change ((m - E) / K) % 2 = q % 2; rw [hdiv_eq]

private lemma div_pow2_sub_ite_mod2 (m e k : Nat) (hke : k ≠ e) :
    ((m - if (m / 2 ^ e) % 2 == 1 then 2 ^ e else 0) / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by
  by_cases hb : (m / 2 ^ e) % 2 = 1
  · simp only [hb, beq_self_eq_true, ↓reduceIte]; exact div_pow2_sub_pow2_mod2 m e k hke hb
  · simp only [hb, beq_iff_eq, ↓reduceIte, Nat.sub_zero]

private lemma div_pow2_strip_mod2 {m e1 e2 e3 k : Nat}
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (hk1 : k ≠ e1) (hk2 : k ≠ e2) (hk3 : k ≠ e3) :
    ((m - (if (m / 2 ^ e1) % 2 == 1 then 2 ^ e1 else 0)
        - (if (m / 2 ^ e2) % 2 == 1 then 2 ^ e2 else 0)
        - (if (m / 2 ^ e3) % 2 == 1 then 2 ^ e3 else 0)) / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by
  let m1 := m - if (m / 2 ^ e1) % 2 == 1 then 2 ^ e1 else 0
  let m2 := m1 - if (m1 / 2 ^ e2) % 2 == 1 then 2 ^ e2 else 0
  have h12 : (m1 / 2 ^ e2) % 2 = (m / 2 ^ e2) % 2 := div_pow2_sub_ite_mod2 m e1 e2 he12.symm
  have h23 : (m2 / 2 ^ e3) % 2 = (m / 2 ^ e3) % 2 :=
    (div_pow2_sub_ite_mod2 m1 e2 e3 he23.symm).trans (div_pow2_sub_ite_mod2 m e1 e3 he13.symm)
  change ((m1 - (if (m / 2 ^ e2) % 2 == 1 then 2 ^ e2 else 0) -
    (if (m / 2 ^ e3) % 2 == 1 then 2 ^ e3 else 0)) / 2 ^ k) % 2 = _
  rw [← h12]; change ((m2 - if (m / 2 ^ e3) % 2 == 1 then 2 ^ e3 else 0) / 2 ^ k) % 2 = _
  rw [← h23]
  exact (div_pow2_sub_ite_mod2 m2 e3 k hk3).trans
    ((div_pow2_sub_ite_mod2 m1 e2 k hk2).trans (div_pow2_sub_ite_mod2 m e1 k hk1))

/-- Remark A.3: For every orbit representative `pRep i` and distinct vertices `x, y, z : Fin 6`,
its triangle face involution equals `(σ, τ) • pRep j` for some `j : Fin 19`, `σ ∈ S_6`, and
odd `τ ∈ S_3`. -/
theorem exists_odd_smul_faceInvolution_pRep (i : Fin 19) {x y z : Fin 6}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ (j : Fin 19) (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 3)),
      Equiv.Perm.sign τ = -1 ∧
        faceInvolution (d := 3) (pRep i) hxy hyz hxz = (σ, τ) • pRep j := by
  obtain ⟨k, hset⟩ := exists_tripleAt_eq_faceSym2Set hxy hyz hxz
  rcases hk_ord : K6Tables.tripleAt k with ⟨x₀, y₀, z₀⟩
  have hord := K6Tables.triples_valid.2 k; rw [hk_ord] at hord
  have hx₀y₀ := Fin.ne_of_lt hord.1; have hy₀z₀ := Fin.ne_of_lt hord.2.1
  have hx₀z₀ := Fin.ne_of_lt (hord.1.trans hord.2.1)
  rw [faceInvolution_congr_set (d := 3) (pRep i) hxy hyz hxz hx₀y₀ hy₀z₀ hx₀z₀
    (by rw [hset, hk_ord])]
  rcases hw : K6Tables.involWitnessAt i k with ⟨j, σc, τc⟩
  have hval := K6Tables.involWitnessAt_valid i k; rw [hk_ord, hw] at hval
  obtain ⟨hσc, hτc, hodd, hface⟩ := hval
  let σ := perm6OfCode hσc; let τ := perm3OfCode hτc
  have hτ_sign : Equiv.Perm.sign τ = -1 := by
    rw [← isOddPerm3_codeOfPerm3_eq_true_iff, codeOfPerm3_perm3OfCode]; exact hodd
  refine ⟨j, σ, τ, hτ_sign, ?_⟩
  rw [faceInvolution_eq_iff (d := 3)]
  let Q : HCF6 := (σ, τ) • pRep j; let p := K6Tables.pRepTriple i
  let q := K6Tables.applyActionMasks σc τc (K6Tables.pRepTriple j)
  have hq_eq : (homCycleFreeK6EquivValidMasks Q).1 = q := by
    rw [homCycleFreeK6EquivValidMasks_smul, homCycleFreeK6EquivValidMasks_pRep,
      codeOfPerm6_perm6OfCode, codeOfPerm3_perm3OfCode]
  have hQc (c : Fin 3) : Q.1.comp c = graphOfMask (maskTripleAt q c) := by
    have hsymm : homCycleFreeK6EquivValidMasks.symm
        ⟨q, hq_eq ▸ (homCycleFreeK6EquivValidMasks Q).2⟩ = Q := by
      rw [show (⟨q, hq_eq ▸ (homCycleFreeK6EquivValidMasks Q).2⟩ :
        {t // K6Tables.isValidPartMasks t = true}) = homCycleFreeK6EquivValidMasks Q from
        Subtype.ext hq_eq.symm]; exact homCycleFreeK6EquivValidMasks.symm_apply_apply Q
    rw [← hsymm, homCycleFreeK6EquivValidMasks_symm_comp]; fin_cases c <;> rfl
  have hPc (c : Fin 3) : (pRep i).1.comp c = graphOfMask (maskTripleAt p c) := by
    rw [pRep_comp]; fin_cases c <;> rfl
  let e1 := K6Tables.pairEdgeIdx x₀ y₀; let e2 := K6Tables.pairEdgeIdx x₀ z₀
  let e3 := K6Tables.pairEdgeIdx y₀ z₀
  let w1 := 2 ^ e1; let w2 := 2 ^ e2; let w3 := 2 ^ e3
  let bit (m w : Nat) : Bool := (m / w) % 2 == 1
  let strip (m : Nat) : Nat :=
    m - (if bit m w1 then w1 else 0) - (if bit m w2 then w2 else 0) - (if bit m w3 then w3 else 0)
  let diffW (w : Nat) : Nat :=
    if bit p.1 w != bit q.1 w || bit p.2.1 w != bit q.2.1 w ||
        bit p.2.2 w != bit q.2.2 w then 1 else 0
  have hface' : ((e1 < 15) && (e2 < 15) && (e3 < 15) && (e1 != e2) && (e1 != e3) && (e2 != e3) &&
      K6Tables.isValidPartMasks q && (strip p.1 == strip q.1) && (strip p.2.1 == strip q.2.1) &&
      (strip p.2.2 == strip q.2.2) && (diffW w1 + diffW w2 + diffW w3 ≥ 2)) = true := hface
  simp only [Bool.and_eq_true, bne_iff_ne] at hface'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, he12⟩, he13⟩, he23⟩, -⟩, hs1⟩, hs2⟩, hs3⟩, hdiff⟩ := hface'
  rw [beq_iff_eq] at hs1 hs2 hs3
  have hagree : ∀ e : (⊤ : SimpleGraph (Fin 6)).edgeSet,
      e.1 ∉ faceSym2Set x₀ y₀ z₀ → Q.1.toEdgeLabeling e = (pRep i).1.toEdgeLabeling e := by
    intro ⟨e, he⟩ hnot
    induction e using Sym2.inductionOn with
    | hf u v =>
      rw [EdgePartition.toEdgeLabeling_eq_iff, mem_edgeSet]
      have hmem := (pRep i).1.comp_toEdgeLabeling_mem ⟨s(u, v), he⟩
      rw [mem_edgeSet] at hmem
      set c := (pRep i).1.toEdgeLabeling ⟨s(u, v), he⟩
      rw [hQc c, graphOfMask_adj]; refine ⟨he, ?_⟩
      rw [hPc c, graphOfMask_adj] at hmem
      have hne_idx : K6Tables.pairEdgeIdx u v ≠ e1 ∧ K6Tables.pairEdgeIdx u v ≠ e2 ∧
          K6Tables.pairEdgeIdx u v ≠ e3 := by
        have hinj : ∀ a b c d : Fin 6, a ≠ b → c ≠ d →
            K6Tables.pairEdgeIdx a b = K6Tables.pairEdgeIdx c d → s(a, b) = s(c, d) := by decide
        rw [mem_faceSym2Set, not_or, not_or] at hnot
        exact ⟨fun heq ↦ hnot.1 (hinj u v x₀ y₀ he hx₀y₀ heq),
          fun heq ↦ hnot.2.1 (hinj u v x₀ z₀ he hx₀z₀ heq),
          fun heq ↦ hnot.2.2 (hinj u v y₀ z₀ he hy₀z₀ heq)⟩
      have hstrip_mod (m₁ m₂ : Nat) (hs : strip m₁ = strip m₂) :
          (m₂ / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = (m₁ / 2 ^ K6Tables.pairEdgeIdx u v) % 2 := by
        have h1 := div_pow2_strip_mod2 (m := m₁) he12 he13 he23
          hne_idx.1 hne_idx.2.1 hne_idx.2.2
        have h2 := div_pow2_strip_mod2 (m := m₂) he12 he13 he23
          hne_idx.1 hne_idx.2.1 hne_idx.2.2
        exact h2.symm.trans ((congrArg (fun t ↦ (t / 2 ^ K6Tables.pairEdgeIdx u v) % 2)
          hs.symm).trans h1)
      have hs_all (d : Fin 3) : (maskTripleAt q d / 2 ^ K6Tables.pairEdgeIdx u v) % 2 =
          (maskTripleAt p d / 2 ^ K6Tables.pairEdgeIdx u v) % 2 := by
        fin_cases d
        exacts [hstrip_mod p.1 q.1 hs1, hstrip_mod p.2.1 q.2.1 hs2, hstrip_mod p.2.2 q.2.2 hs3]
      exact (hs_all c).trans hmem.2
  refine (ne_iff_isFacePartner_of_agree_outside (d := 3) hx₀y₀ hy₀z₀ hx₀z₀ hagree).mp ?_
  intro hEq
  have hpq : p = q := by
    rw [← hq_eq]; change K6Tables.pRepTriple i = _
    rw [← homCycleFreeK6EquivValidMasks_pRep i, hEq]
  rw [decide_eq_true_eq] at hdiff; dsimp only [diffW] at hdiff; rw [← hpq] at hdiff
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, add_zero] at hdiff
  omega

/-- Theorem 5.2 (`th1A`): `epsilonS2Three` reverses sign under every triangle face involution
`(x, y, z)` on `HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3`. -/
@[simp] theorem epsilonS2Three_faceInvolution
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3)
    {x y z : Fin 6} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    epsilonS2Three (faceInvolution (d := 3) P hxy hyz hxz) = -epsilonS2Three P := by
  obtain ⟨i, g, rfl⟩ := exists_pRep_smul_eq P
  have hxy' := g.1⁻¹.injective.ne hxy; have hyz' := g.1⁻¹.injective.ne hyz
  have hxz' := g.1⁻¹.injective.ne hxz
  have hcongr : faceInvolution (d := 3) (g • pRep i)
      (g.1.injective.ne hxy') (g.1.injective.ne hyz') (g.1.injective.ne hxz') =
      faceInvolution (d := 3) (g • pRep i) hxy hyz hxz := by
    apply faceInvolution_congr_set (d := 3); ext e; simp [mem_faceSym2Set]
  rw [← hcongr, ← smul_faceInvolution (d := 3) g (pRep i) hxy' hyz' hxz']
  obtain ⟨j, σ, τ, hτ, hEq⟩ := exists_odd_smul_faceInvolution_pRep i hxy' hyz' hxz'
  rw [hEq, epsilonS2Three_smul, epsilonS2Three_smul_pRep, epsilonS2Three_smul_pRep, hτ]; simp

end EpsilonAndTheorem52

end Papers.arxiv_2102_09422
