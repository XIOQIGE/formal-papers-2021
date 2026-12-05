module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Papers.arxiv_2112_00276.PGL2SevenSporadicSubOrbits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sporadic `(14, 8)`-Regular `PGL(2, 7)` Graph, `Aut(Γ) ≃* PGL(2, 7)`, and `Sym(4)` Cayley Graph

This module completes the formalization of the sporadic `(14, 8)`-regular graph of order `24` in
Conder, Schillewaert, and Verret, *Parameters for certain locally-regular graphs*
(`arXiv:2112.00276v1`), proved under standard Lean axioms on top of
`Papers.arxiv_2112_00276.PGL2SevenSporadicSubOrbits`:

1. **The `(14, 8)`-regular graph `pgl2_7UnionGraph` and `pgl2_7SporadicGraph`, Cayley realization,
   and `PGL(2, ZMod 7) ≃* Aut(Γ)`**:
   Taking the union of any two distinct length-`7` sub-orbits `i ≠ j` (canonically `0` and `1` for
   `pgl2_7SporadicGraph`) produces a connected vertex-transitive `(14, 8)`-regular graph of order
   `24`, yielding `existsKTRegular_fourteen_eight : ExistsKTRegular 14 8`, an explicit Cayley graph
   isomorphism `pgl2_7UnionGraphIsoCayley` on `Equiv.Perm (Fin 4)` via `pgl2_7CayleySet i j`, and
   full automorphism group isomorphisms `pgl2_7ModelAutMulEquiv` and
   `nonempty_mulEquiv_aut_pgl2_7UnionGraph`.

2. **General transfer to any subgroup of order `14` in `PGL(2, ZMod 7)`**:
   Transfers the conjugacy, dihedral isomorphism, `[1, 1, 1, 7, 7, 7]` sub-orbit decomposition,
   `(14, 8)`-regularity, `PGL(2, ZMod 7)` automorphism group, and `Equiv.Perm (Fin 4)` Cayley
   graph realization to any subgroup `K ≤ PGL(2, ZMod 7)` of order `14` and any two distinct
   length-`7` sub-orbits in `exists_pgl2_7Subgroup14_sporadicGraph`.

## Main declarations

- `Papers.arxiv_2112_00276.pgl2_7ModelGraph`,
  `Papers.arxiv_2112_00276.pgl2_7ModelAutHom`,
  `Papers.arxiv_2112_00276.pgl2_7ModelAutMulEquiv`.
- `Papers.arxiv_2112_00276.pgl2_7UnionGraph`,
  `Papers.arxiv_2112_00276.pgl2_7SporadicGraph`,
  `Papers.arxiv_2112_00276.pgl2_7UnionGraphIsoModel`,
  `Papers.arxiv_2112_00276.connected_pgl2_7UnionGraph`,
  `Papers.arxiv_2112_00276.isVertexTransitive_pgl2_7UnionGraph`,
  `Papers.arxiv_2112_00276.isKTRegular_pgl2_7UnionGraph`,
  `Papers.arxiv_2112_00276.existsKTRegular_fourteen_eight`,
  `Papers.arxiv_2112_00276.nonempty_mulEquiv_aut_pgl2_7UnionGraph`,
  `Papers.arxiv_2112_00276.card_aut_pgl2_7UnionGraph`.
- `Papers.arxiv_2112_00276.pgl2_7CayleySet`,
  `Papers.arxiv_2112_00276.pgl2_7CayleySet_props`,
  `Papers.arxiv_2112_00276.pgl2_7UnionGraphIsoCayley`,
  `Papers.arxiv_2112_00276.exists_pgl2_7Subgroup14_sporadicGraph`.

## Source correspondence

`main.tex` (Section 5, ):
-  (lines 395--401): `pgl2_7ModelGraph`, `pgl2_7ModelAutMulEquiv`,
  `pgl2_7UnionGraph`, `pgl2_7SporadicGraph`, `connected_pgl2_7UnionGraph`,
  `isVertexTransitive_pgl2_7UnionGraph`, `isKTRegular_pgl2_7UnionGraph`,
  `existsKTRegular_fourteen_eight`, `nonempty_mulEquiv_aut_pgl2_7UnionGraph`,
  `card_aut_pgl2_7UnionGraph`, `pgl2_7CayleySet`, `pgl2_7UnionGraphIsoCayley`,
  `exists_pgl2_7Subgroup14_sporadicGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00276

open SimpleGraph
open scoped Matrix MatrixGroups

local instance instFactPrimeSevenGraph : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. The `(14, 8)`-Regular Graph, Cayley Realization, and `Aut(Γ) ≃* PGL(2, 7)` -/

section PGL2_7SporadicGraphAndAutomorphisms

/-- Combinatorial model of the `(14, 8)`-regular graph on `CosetModel24`, joining `z₁` and `z₂`
when `invRatio24 z₁ z₂ ∈ {1, 2}`. -/
def pgl2_7ModelGraph : SimpleGraph CosetModel24 where
  Adj z₁ z₂ := invRatio24 z₁ z₂ = 1 ∨ invRatio24 z₁ z₂ = 2
  symm := by refine ⟨fun z₁ z₂ h ↦ by rwa [invRatio24_symm]⟩
  loopless := by
    refine ⟨fun z h ↦ ?_⟩
    rw [invRatio24_self] at h
    rcases h with h | h <;> exact absurd h (by decide)

/-- Adjacency characterization in `pgl2_7ModelGraph` via `invRatio24`. -/
@[simp, grind =]
theorem pgl2_7ModelGraph_adj {z₁ z₂ : CosetModel24} :
    pgl2_7ModelGraph.Adj z₁ z₂ ↔ invRatio24 z₁ z₂ = 1 ∨ invRatio24 z₁ z₂ = 2 := by
  rfl

/-- Decidable adjacency relation on `pgl2_7ModelGraph`. -/
instance instDecidableRelPGL2_7ModelGraphAdj : DecidableRel pgl2_7ModelGraph.Adj := fun z₁ z₂ ↦
  inferInstanceAs (Decidable (invRatio24 z₁ z₂ = 1 ∨ invRatio24 z₁ z₂ = 2))

private lemma pgl2_7ModelGraph_adj_smul (g : PGL(2, ZMod 7)) (z₁ z₂ : CosetModel24) :
    pgl2_7ModelGraph.Adj (g • z₁) (g • z₂) ↔ pgl2_7ModelGraph.Adj z₁ z₂ := by
  simp only [pgl2_7ModelGraph_adj, invRatio24_smul]

/-- Action of `PGL(2, ZMod 7)` by automorphisms on `pgl2_7ModelGraph`. -/
noncomputable def pgl2_7ModelAutHom : PGL(2, ZMod 7) →* (pgl2_7ModelGraph ≃g pgl2_7ModelGraph) where
  toFun g :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' := by intro z₁ z₂; exact pgl2_7ModelGraph_adj_smul g z₁ z₂ }
  map_one' := by ext z : 1; exact one_smul PGL(2, ZMod 7) z
  map_mul' g₁ g₂ := by ext z : 1; exact mul_smul g₁ g₂ z

@[simp]
private lemma pgl2_7ModelAutHom_apply (g : PGL(2, ZMod 7)) (z : CosetModel24) :
    pgl2_7ModelAutHom g z = g • z := rfl

private lemma pgl2_7ModelGraph_fiber_iff (u v : CosetModel24) :
    (u ≠ v ∧ (pgl2_7ModelGraph.commonNeighbors u v).ncard = 7) ↔ u ≠ v ∧ u.1 = v.1 := by
  have hbase : ∀ w : CosetModel24,
      (baseModel24 ≠ w ∧ Fintype.card (pgl2_7ModelGraph.commonNeighbors baseModel24 w) = 7) ↔
        baseModel24 ≠ w ∧ baseModel24.1 = w.1 := by
    decide
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PGL(2, ZMod 7) baseModel24 u
  have hcn := Iso.ncard_commonNeighbors_eq (pgl2_7ModelAutHom g⁻¹) (g • baseModel24) v
  change (pgl2_7ModelGraph.commonNeighbors (g⁻¹ • (g • baseModel24)) (g⁻¹ • v)).ncard = _ at hcn
  rw [inv_smul_smul] at hcn
  rw [← hcn, ← Set.fintypeCard_eq_ncard]
  have hne_iff : g • baseModel24 ≠ v ↔ baseModel24 ≠ g⁻¹ • v :=
    ⟨fun h h1 ↦ h (by rw [h1, smul_inv_smul]), fun h h1 ↦ h (by rw [← h1, inv_smul_smul])⟩
  have hfst_iff : (g • baseModel24).1 = v.1 ↔ baseModel24.1 = (g⁻¹ • v).1 := by
    rw [pgl2_smul_fst, pgl2_smul_fst]
    exact ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩
  rw [hne_iff, hfst_iff]
  exact hbase (g⁻¹ • v)

private lemma injective_pgl2_7ModelAutHom : Function.Injective pgl2_7ModelAutHom := by
  rw [injective_iff_map_eq_one]
  intro g hg
  exact pgl2_faithful_cosetModel24 fun z ↦
    congrArg (fun φ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph ↦ φ z) hg

private lemma adj_baseModel24_val_one {z : CosetModel24}
    (hz : pgl2_7ModelGraph.Adj baseModel24 z) : z.1.1 1 = 1 := by
  refine (ne_ptInf7_iff z.1).mp fun hp ↦ ?_
  have hir : invRatio24 baseModel24 z = 0 := by
    rw [invRatio24_baseModel24_left, hp, ptInf7_val_one]
    simp
  rw [pgl2_7ModelGraph_adj] at hz
  rcases hz with h1 | h1 <;> rw [hir] at h1 <;> exact absurd h1 (by decide)

private lemma aut_fiber_pres (ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph) (u v : CosetModel24) :
    (ψ u).1 = (ψ v).1 ↔ u.1 = v.1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have h1 := pgl2_7ModelGraph_fiber_iff u v
    have h2 := pgl2_7ModelGraph_fiber_iff (ψ u) (ψ v)
    rw [ψ.injective.ne_iff, Iso.ncard_commonNeighbors_eq ψ] at h2
    have h' := h2.symm.trans h1
    exact ⟨fun hm ↦ (h'.mp ⟨huv, hm⟩).2, fun hm ↦ (h'.mpr ⟨huv, hm⟩).2⟩

private def modelOrbitO₂ : Set CosetModel24 :=
  {w | w ≠ baseModel24 ∧ ¬ pgl2_7ModelGraph.Adj baseModel24 w ∧ w.1 ≠ baseModel24.1}

private lemma mem_modelOrbitO₂_iff (w : CosetModel24) :
    w ∈ modelOrbitO₂ ↔ w.1 ≠ ptInf7 ∧ w.2 = ⟨2, by decide⟩ := by
  change (w ≠ baseModel24 ∧ ¬ pgl2_7ModelGraph.Adj baseModel24 w ∧ w.1 ≠ baseModel24.1) ↔
    w.1 ≠ ptInf7 ∧ w.2 = ⟨2, by decide⟩
  revert w; decide

private lemma aut_mem_modelOrbitO₂ {ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph}
    (hψ : ψ baseModel24 = baseModel24) (w : CosetModel24) :
    ψ w ∈ modelOrbitO₂ ↔ w ∈ modelOrbitO₂ := by
  change (ψ w ≠ baseModel24 ∧ ¬ pgl2_7ModelGraph.Adj baseModel24 (ψ w) ∧ (ψ w).1 ≠ baseModel24.1) ↔
    (w ≠ baseModel24 ∧ ¬ pgl2_7ModelGraph.Adj baseModel24 w ∧ w.1 ≠ baseModel24.1)
  have h1 : ψ w ≠ baseModel24 ↔ w ≠ baseModel24 := by
    conv_lhs => rw [← hψ]
    exact ψ.injective.ne_iff
  have h2 : pgl2_7ModelGraph.Adj baseModel24 (ψ w) ↔ pgl2_7ModelGraph.Adj baseModel24 w := by
    conv_lhs => rw [← hψ]
    exact ψ.map_adj_iff
  have h3 : (ψ w).1 ≠ baseModel24.1 ↔ w.1 ≠ baseModel24.1 := by
    conv_lhs => rw [← hψ]
    exact not_congr (aut_fiber_pres ψ w baseModel24)
  rw [h1, h2, h3]

private def isCliqueNonNbrO₂ (v : CosetModel24) : Prop :=
  ∀ a ∈ modelOrbitO₂, ∀ b ∈ modelOrbitO₂,
    a ≠ b → ¬ pgl2_7ModelGraph.Adj v a → ¬ pgl2_7ModelGraph.Adj v b →
      pgl2_7ModelGraph.Adj a b

private lemma aut_isCliqueNonNbrO₂_imp {ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph}
    (hψ : ψ baseModel24 = baseModel24) {v : CosetModel24} (h : isCliqueNonNbrO₂ (ψ v)) :
    isCliqueNonNbrO₂ v := fun a ha b hb hab hna hnb ↦
  ψ.map_adj_iff.mp (h (ψ a) ((aut_mem_modelOrbitO₂ hψ a).mpr ha)
    (ψ b) ((aut_mem_modelOrbitO₂ hψ b).mpr hb) (ψ.injective.ne hab)
    (fun hc ↦ hna (ψ.map_adj_iff.mp hc)) (fun hc ↦ hnb (ψ.map_adj_iff.mp hc)))

private lemma aut_isCliqueNonNbrO₂ {ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph}
    (hψ : ψ baseModel24 = baseModel24) (v : CosetModel24) :
    isCliqueNonNbrO₂ (ψ v) ↔ isCliqueNonNbrO₂ v := by
  have hψs : ψ.symm baseModel24 = baseModel24 := ψ.symm_apply_eq.mpr hψ.symm
  refine ⟨aut_isCliqueNonNbrO₂_imp hψ, fun hv ↦ ?_⟩
  have h1 := aut_isCliqueNonNbrO₂_imp hψs (v := ψ v)
  rw [ψ.symm_apply_apply] at h1
  exact h1 hv

private lemma not_isCliqueNonNbrO₂_zero_one :
    ¬ isCliqueNonNbrO₂ (ptZero7, ⟨1, by decide⟩) := by
  intro h
  let a : CosetModel24 := (⟨![1, 1], Or.inl rfl⟩, ⟨2, by decide⟩)
  let b : CosetModel24 := (⟨![6, 1], Or.inl rfl⟩, ⟨2, by decide⟩)
  have ha : a ∈ modelOrbitO₂ := (mem_modelOrbitO₂_iff a).mpr ⟨(ne_ptInf7_iff _).mpr rfl, rfl⟩
  have hb : b ∈ modelOrbitO₂ := (mem_modelOrbitO₂_iff b).mpr ⟨(ne_ptInf7_iff _).mpr rfl, rfl⟩
  have hab : a ≠ b := by decide
  have hna : ¬ pgl2_7ModelGraph.Adj (ptZero7, ⟨1, by decide⟩) a := by decide
  have hnb : ¬ pgl2_7ModelGraph.Adj (ptZero7, ⟨1, by decide⟩) b := by decide
  have hadj := h a ha b hb hab hna hnb
  exact absurd hadj (by decide)

private lemma isCliqueNonNbrO₂_zero_four :
    isCliqueNonNbrO₂ (ptZero7, ⟨4, by decide⟩) := by
  have hxy : ∀ x y : ZMod 7,
      let pa : CosetModel24 := (⟨![x, 1], Or.inl rfl⟩, ⟨2, by decide⟩)
      let pb : CosetModel24 := (⟨![y, 1], Or.inl rfl⟩, ⟨2, by decide⟩)
      pa ≠ pb →
        ¬ pgl2_7ModelGraph.Adj (ptZero7, ⟨4, by decide⟩) pa →
        ¬ pgl2_7ModelGraph.Adj (ptZero7, ⟨4, by decide⟩) pb →
        pgl2_7ModelGraph.Adj pa pb := by
    decide
  intro a ha b hb hab hna hnb
  obtain ⟨ha1, ha2⟩ := (mem_modelOrbitO₂_iff a).mp ha
  obtain ⟨hb1, hb2⟩ := (mem_modelOrbitO₂_iff b).mp hb
  have ha_p1 : a.1.1 1 = 1 := (ne_ptInf7_iff a.1).mp ha1
  have hb_p1 : b.1.1 1 = 1 := (ne_ptInf7_iff b.1).mp hb1
  have ha_eq : a = (⟨![a.1.1 0, 1], Or.inl rfl⟩, ⟨2, by decide⟩) :=
    Prod.ext (Subtype.ext (by ext k; fin_cases k <;> simp [ha_p1])) ha2
  have hb_eq : b = (⟨![b.1.1 0, 1], Or.inl rfl⟩, ⟨2, by decide⟩) :=
    Prod.ext (Subtype.ext (by ext k; fin_cases k <;> simp [hb_p1])) hb2
  rw [ha_eq] at hab hna ⊢
  rw [hb_eq] at hab hnb ⊢
  exact hxy (a.1.1 0) (b.1.1 0) hab hna hnb

private lemma isCliqueNonNbrO₂_iff_snd_four {v : CosetModel24}
    (hv : pgl2_7ModelGraph.Adj baseModel24 v) :
    isCliqueNonNbrO₂ v ↔ v.2 = ⟨4, by decide⟩ := by
  have hp1 : v.1.1 1 = 1 := adj_baseModel24_val_one hv
  have hcases : ∀ z : CosetModel24, pgl2_7ModelGraph.Adj baseModel24 z →
      z.2 = ⟨1, by decide⟩ ∨ z.2 = ⟨4, by decide⟩ := by
    decide
  have hg_base : pgl2_7ModelAutHom (upperPGL 1 (v.1.1 0)) baseModel24 = baseModel24 := by
    rw [pgl2_7ModelAutHom_apply]
    have h := upperPGL_smul_ptInf7_pair 1 (v.1.1 0) cubeRoot7One (Or.inl rfl)
    have hbm : (ptInf7, cubeRoot7One) = baseModel24 :=
      Prod.ext baseModel24_fst.symm baseModel24_snd.symm
    rwa [hbm] at h
  have hv_eq : pgl2_7ModelAutHom (upperPGL 1 (v.1.1 0)) (ptZero7, v.2) = v := by
    rw [pgl2_7ModelAutHom_apply]
    have hact := upperPGL_smul_finPoint 1 (v.1.1 0) 0 v.2 (Or.inl rfl)
    have hpz : ((⟨![0, 1], Or.inl rfl⟩ : ProjLine7), v.2) = (ptZero7, v.2) := rfl
    rw [hpz] at hact
    rw [hact]
    refine Prod.ext (Subtype.ext ?_) rfl
    ext k; fin_cases k <;> simp [hp1]
  conv_lhs => rw [← hv_eq, aut_isCliqueNonNbrO₂ hg_base]
  rcases hcases v hv with h1 | h4
  · rw [h1]
    exact ⟨fun hc ↦ absurd hc not_isCliqueNonNbrO₂_zero_one, fun h ↦ absurd h (by decide)⟩
  · rw [h4]
    exact ⟨fun _ ↦ rfl, fun _ ↦ isCliqueNonNbrO₂_zero_four⟩

private lemma aut_snd_eq_of_adj_baseModel24 {ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph}
    (hψ : ψ baseModel24 = baseModel24) {v : CosetModel24}
    (hv : pgl2_7ModelGraph.Adj baseModel24 v) :
    (ψ v).2 = v.2 := by
  have hv' : pgl2_7ModelGraph.Adj baseModel24 (ψ v) := by
    rw [← hψ]; exact ψ.map_adj_iff.mpr hv
  have hcases : ∀ z : CosetModel24, pgl2_7ModelGraph.Adj baseModel24 z →
      z.2 = ⟨1, by decide⟩ ∨ z.2 = ⟨4, by decide⟩ := by
    decide
  have hiff : (ψ v).2 = ⟨4, by decide⟩ ↔ v.2 = ⟨4, by decide⟩ := by
    rw [← isCliqueNonNbrO₂_iff_snd_four hv', ← isCliqueNonNbrO₂_iff_snd_four hv,
      aut_isCliqueNonNbrO₂ hψ]
  rcases hcases v hv with h1 | h4 <;> rcases hcases (ψ v) hv' with h1' | h4'
  · exact h1'.trans h1.symm
  · exact absurd (hiff.mp h4') (by rw [h1]; decide)
  · exact absurd (hiff.mpr h4) (by rw [h1']; decide)
  · exact h4'.trans h4.symm

private lemma upperPGL_pm_smul_baseModel24 (a : (ZMod 7)ˣ) (b : ZMod 7) (ha : a = 1 ∨ a = -1) :
    upperPGL a b • baseModel24 = baseModel24 := by
  have h := upperPGL_smul_ptInf7_pair a b cubeRoot7One ha
  have hbm : (ptInf7, cubeRoot7One) = baseModel24 :=
    Prod.ext baseModel24_fst.symm baseModel24_snd.symm
  rwa [hbm] at h

private def finPt4 (x : ZMod 7) : CosetModel24 :=
  (⟨![x, 1], Or.inl rfl⟩, ⟨4, by decide⟩)

private lemma aut_fix_finPt4_step {ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph}
    (hψ_base : ψ baseModel24 = baseModel24) (x prev next : ZMod 7)
    (hprev : prev = x - 1) (hnext : next = x + 1)
    (hx : ψ (finPt4 x) = finPt4 x) (hp : ψ (finPt4 prev) = finPt4 prev) :
    ψ (finPt4 next) = finPt4 next := by
  subst hprev hnext
  have huniq : ∀ x : ZMod 7, ∀ z : CosetModel24,
      (pgl2_7ModelGraph.Adj baseModel24 z ∧ z.2 = ⟨4, by decide⟩ ∧ z ≠ finPt4 x ∧
        ¬ pgl2_7ModelGraph.Adj (finPt4 x) z ∧ z ≠ finPt4 (x - 1)) ↔ z = finPt4 (x + 1) := by
    decide
  have hadj : ∀ x : ZMod 7, pgl2_7ModelGraph.Adj baseModel24 (finPt4 (x + 1)) := by decide
  have hne1 : ∀ x : ZMod 7, finPt4 (x + 1) ≠ finPt4 x := by decide
  have hna : ∀ x : ZMod 7, ¬ pgl2_7ModelGraph.Adj (finPt4 x) (finPt4 (x + 1)) := by decide
  have hne2 : ∀ x : ZMod 7, finPt4 (x + 1) ≠ finPt4 (x - 1) := by decide
  rw [← huniq x (ψ (finPt4 (x + 1)))]
  refine ⟨by rw [← hψ_base]; exact ψ.map_adj_iff.mpr (hadj x),
    aut_snd_eq_of_adj_baseModel24 hψ_base (hadj x),
    by rw [← hx]; exact ψ.injective.ne (hne1 x),
    by rw [← hx, ψ.map_adj_iff]; exact hna x,
    by rw [← hp]; exact ψ.injective.ne (hne2 x)⟩

private lemma aut_fix_all_finPt4 {ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph}
    (hψ_base : ψ baseModel24 = baseModel24)
    (h0 : ψ (finPt4 0) = finPt4 0) (h1 : ψ (finPt4 1) = finPt4 1) :
    ∀ x : ZMod 7, ψ (finPt4 x) = finPt4 x := by
  have h2 := aut_fix_finPt4_step hψ_base 1 0 2 (by decide) (by decide) h1 h0
  have h3 := aut_fix_finPt4_step hψ_base 2 1 3 (by decide) (by decide) h2 h1
  have h4 := aut_fix_finPt4_step hψ_base 3 2 4 (by decide) (by decide) h3 h2
  have h5 := aut_fix_finPt4_step hψ_base 4 3 5 (by decide) (by decide) h4 h3
  have h6 := aut_fix_finPt4_step hψ_base 5 4 6 (by decide) (by decide) h5 h4
  intro x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private lemma aut_eq_one_of_fix_anchor {ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph}
    (hψ_base : ψ baseModel24 = baseModel24)
    (hψ_v₀ : ψ (ptZero7, ⟨1, by decide⟩) = (ptZero7, ⟨1, by decide⟩))
    (hψ_v₀4 : ψ (finPt4 0) = finPt4 0) (hψ_w₁ : ψ (finPt4 1) = finPt4 1) :
    ψ = 1 := by
  have hfix_pt4 : ∀ x : ZMod 7, ψ (finPt4 x) = finPt4 x :=
    aut_fix_all_finPt4 hψ_base hψ_v₀4 hψ_w₁
  have hψ_inf2 : ψ (ptInf7, ⟨2, by decide⟩) = (ptInf7, ⟨2, by decide⟩) := by
    have hchar : ∀ z : CosetModel24,
        (z ≠ baseModel24 ∧ z.1 = baseModel24.1 ∧ pgl2_7ModelGraph.Adj z (finPt4 0) ∧
          ¬ pgl2_7ModelGraph.Adj z (ptZero7, ⟨1, by decide⟩)) ↔
          z = (ptInf7, ⟨2, by decide⟩) := by
      decide
    rw [← hchar]
    refine ⟨by rw [← hψ_base]; exact ψ.injective.ne (by decide),
      by rw [← hψ_base, aut_fiber_pres ψ, baseModel24_fst],
      by rw [← hψ_v₀4]; exact ψ.map_adj_iff.mpr (by decide),
      by rw [← hψ_v₀, ψ.map_adj_iff]; decide⟩
  have hψ_inf4 : ψ (ptInf7, ⟨4, by decide⟩) = (ptInf7, ⟨4, by decide⟩) := by
    have hchar : ∀ z : CosetModel24,
        (z ≠ baseModel24 ∧ z.1 = baseModel24.1 ∧ ¬ pgl2_7ModelGraph.Adj z (finPt4 0) ∧
          pgl2_7ModelGraph.Adj z (ptZero7, ⟨1, by decide⟩)) ↔
          z = (ptInf7, ⟨4, by decide⟩) := by
      decide
    rw [← hchar]
    refine ⟨by rw [← hψ_base]; exact ψ.injective.ne (by decide),
      by rw [← hψ_base, aut_fiber_pres ψ, baseModel24_fst],
      by rw [← hψ_v₀4, ψ.map_adj_iff]; decide,
      by rw [← hψ_v₀]; exact ψ.map_adj_iff.mpr (by decide)⟩
  ext z : 1
  rcases z with ⟨⟨v, hv⟩, ⟨q, hq⟩⟩
  rcases hv with hv1 | ⟨hv1, hv0⟩
  · have hveq : (⟨v, Or.inl hv1⟩ : ProjLine7) = (finPt4 (v 0)).1 := Subtype.ext <| by
      ext k; fin_cases k <;> simp [finPt4, hv1]
    have hfp : (ψ (⟨v, Or.inl hv1⟩, ⟨q, hq⟩)).1 = (⟨v, Or.inl hv1⟩ : ProjLine7) := by
      have h1 := (aut_fiber_pres ψ (⟨v, Or.inl hv1⟩, ⟨q, hq⟩) (finPt4 (v 0))).mpr hveq
      rwa [hfix_pt4 (v 0), ← hveq] at h1
    have hq3 : q = 1 ∨ q = 2 ∨ q = 4 := by
      have : ∀ y : ZMod 7, y ^ 3 = 1 → y = 1 ∨ y = 2 ∨ y = 4 := by decide
      exact this q hq
    rcases hq3 with rfl | rfl | rfl
    · have hsnd := aut_snd_eq_of_adj_baseModel24 hψ_base (v := (⟨v, Or.inl hv1⟩, ⟨1, hq⟩))
        (by rw [pgl2_7ModelGraph_adj, invRatio24_baseModel24_left]; left; simp [hv1])
      exact Prod.ext hfp hsnd
    · have hw_mem : (⟨v, Or.inl hv1⟩, ⟨2, hq⟩) ∈ modelOrbitO₂ :=
        (mem_modelOrbitO₂_iff _).mpr ⟨(ne_ptInf7_iff _).mpr hv1, rfl⟩
      have hmem2 := (mem_modelOrbitO₂_iff (ψ (⟨v, Or.inl hv1⟩, ⟨2, hq⟩))).mp
        ((aut_mem_modelOrbitO₂ hψ_base _).mpr hw_mem)
      exact Prod.ext hfp hmem2.2
    · have hsnd := aut_snd_eq_of_adj_baseModel24 hψ_base (v := (⟨v, Or.inl hv1⟩, ⟨4, hq⟩))
        (by rw [pgl2_7ModelGraph_adj, invRatio24_baseModel24_left]; right
            change v 1 ^ 4 * 4 ^ 2 = 2; rw [hv1]; decide)
      exact Prod.ext hfp hsnd
  · have hpeq : (⟨v, Or.inr ⟨hv1, hv0⟩⟩ : ProjLine7) = ptInf7 :=
      (eq_ptInf7_iff _).mpr hv1
    have hq3 : q = 1 ∨ q = 2 ∨ q = 4 := by
      have : ∀ y : ZMod 7, y ^ 3 = 1 → y = 1 ∨ y = 2 ∨ y = 4 := by decide
      exact this q hq
    rcases hq3 with rfl | rfl | rfl
    · have hb' : ((⟨v, Or.inr ⟨hv1, hv0⟩⟩ : ProjLine7), (⟨1, hq⟩ : CubeRoot7)) = baseModel24 :=
        Prod.ext (hpeq.trans baseModel24_fst.symm) (Subtype.ext (by simp [baseModel24_snd]))
      rw [hb', hψ_base]
      rfl
    · have hb' : ((⟨v, Or.inr ⟨hv1, hv0⟩⟩ : ProjLine7), (⟨2, hq⟩ : CubeRoot7)) =
          (ptInf7, ⟨2, by decide⟩) := Prod.ext hpeq rfl
      rw [hb', hψ_inf2]
      rfl
    · have hb' : ((⟨v, Or.inr ⟨hv1, hv0⟩⟩ : ProjLine7), (⟨4, hq⟩ : CubeRoot7)) =
          (ptInf7, ⟨4, by decide⟩) := Prod.ext hpeq rfl
      rw [hb', hψ_inf4]
      rfl

private lemma surjective_pgl2_7ModelAutHom : Function.Surjective pgl2_7ModelAutHom := by
  intro φ
  obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq PGL(2, ZMod 7) (φ baseModel24) baseModel24
  let ψ₁ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph := pgl2_7ModelAutHom g₁ * φ
  have hψ₁_base : ψ₁ baseModel24 = baseModel24 := hg₁
  let v₀ : CosetModel24 := (ptZero7, ⟨1, by decide⟩)
  have hv₀_adj : pgl2_7ModelGraph.Adj baseModel24 v₀ := by decide
  have hψ₁_v₀_snd : (ψ₁ v₀).2 = ⟨1, by decide⟩ :=
    aut_snd_eq_of_adj_baseModel24 hψ₁_base hv₀_adj
  have hψ₁_v₀_p1 : (ψ₁ v₀).1.1 1 = 1 :=
    adj_baseModel24_val_one (by rw [← hψ₁_base]; exact ψ₁.map_adj_iff.mpr hv₀_adj)
  let b₀ : ZMod 7 := (ψ₁ v₀).1.1 0
  let g₂ : PGL(2, ZMod 7) := upperPGL 1 (-b₀)
  let ψ₂ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph := pgl2_7ModelAutHom g₂ * ψ₁
  have hg₂_base : g₂ • baseModel24 = baseModel24 :=
    upperPGL_pm_smul_baseModel24 1 (-b₀) (Or.inl rfl)
  have hψ₂_base : ψ₂ baseModel24 = baseModel24 := by
    change g₂ • ψ₁ baseModel24 = baseModel24
    rw [hψ₁_base, hg₂_base]
  have hψ₂_v₀ : ψ₂ v₀ = v₀ := by
    change upperPGL 1 (-b₀) • ψ₁ v₀ = v₀
    have hfst : (ψ₁ v₀).1 = ⟨![b₀, 1], Or.inl rfl⟩ := Subtype.ext <| by
      ext k; fin_cases k <;> simp [b₀, hψ₁_v₀_p1]
    have hveq : ψ₁ v₀ = (⟨![b₀, 1], Or.inl rfl⟩, ⟨1, by decide⟩) :=
      Prod.ext hfst hψ₁_v₀_snd
    rw [hveq, upperPGL_smul_finPoint 1 (-b₀) b₀ ⟨1, by decide⟩ (Or.inl rfl)]
    refine Prod.ext (Subtype.ext ?_) rfl
    ext k; fin_cases k <;> simp [v₀]
  have hv₀4_adj : pgl2_7ModelGraph.Adj baseModel24 (finPt4 0) := by decide
  have hψ₂_v₀4 : ψ₂ (finPt4 0) = finPt4 0 := by
    apply Prod.ext
    · have h1 := (aut_fiber_pres ψ₂ (finPt4 0) v₀).mpr rfl
      rwa [hψ₂_v₀] at h1
    · exact aut_snd_eq_of_adj_baseModel24 hψ₂_base hv₀4_adj
  have hw₁_adj : pgl2_7ModelGraph.Adj baseModel24 (finPt4 1) := by decide
  have hnon_v₀4 : ∀ x : CosetModel24,
      (pgl2_7ModelGraph.Adj baseModel24 x ∧ x.2 = ⟨4, by decide⟩ ∧ x ≠ finPt4 0 ∧
        ¬ pgl2_7ModelGraph.Adj (finPt4 0) x) ↔ x = finPt4 1 ∨ x = finPt4 6 := by
    decide
  have hψ₂_w₁_mem : ψ₂ (finPt4 1) = finPt4 1 ∨ ψ₂ (finPt4 1) = finPt4 6 := by
    rw [← hnon_v₀4]
    refine ⟨by rw [← hψ₂_base]; exact ψ₂.map_adj_iff.mpr hw₁_adj,
      aut_snd_eq_of_adj_baseModel24 hψ₂_base hw₁_adj,
      by rw [← hψ₂_v₀4]; exact ψ₂.injective.ne (by decide),
      by rw [← hψ₂_v₀4, ψ₂.map_adj_iff]; decide⟩
  let g₃ : PGL(2, ZMod 7) := if ψ₂ (finPt4 1) = finPt4 1 then 1 else upperPGL (-1) 0
  let ψ : pgl2_7ModelGraph ≃g pgl2_7ModelGraph := pgl2_7ModelAutHom g₃ * ψ₂
  have hg₃_base : g₃ • baseModel24 = baseModel24 := by
    dsimp only [g₃]
    split_ifs
    · exact one_smul _ _
    · exact upperPGL_pm_smul_baseModel24 (-1) 0 (Or.inr rfl)
  have hψ_base : ψ baseModel24 = baseModel24 := by
    change g₃ • ψ₂ baseModel24 = baseModel24
    rw [hψ₂_base, hg₃_base]
  have hψ_v₀ : ψ v₀ = v₀ := by
    change g₃ • ψ₂ v₀ = v₀
    rw [hψ₂_v₀]
    dsimp only [g₃]
    split_ifs
    · exact one_smul _ _
    · have hv₀_def : v₀ = (⟨![0, 1], Or.inl rfl⟩, ⟨1, by decide⟩) := rfl
      rw [hv₀_def, upperPGL_smul_finPoint (-1) 0 0 ⟨1, by decide⟩ (Or.inr rfl)]
      refine Prod.ext (Subtype.ext ?_) rfl
      ext k; fin_cases k <;> simp
  have hψ_v₀4 : ψ (finPt4 0) = finPt4 0 := by
    change g₃ • ψ₂ (finPt4 0) = finPt4 0
    rw [hψ₂_v₀4]
    dsimp only [g₃]
    split_ifs
    · exact one_smul _ _
    · have hv₀4_def : finPt4 0 = (⟨![0, 1], Or.inl rfl⟩, ⟨4, by decide⟩) := rfl
      rw [hv₀4_def, upperPGL_smul_finPoint (-1) 0 0 ⟨4, by decide⟩ (Or.inr rfl)]
      refine Prod.ext (Subtype.ext ?_) rfl
      ext k; fin_cases k <;> simp
  have hψ_w₁ : ψ (finPt4 1) = finPt4 1 := by
    change g₃ • ψ₂ (finPt4 1) = finPt4 1
    dsimp only [g₃]
    rcases hψ₂_w₁_mem with h1 | h6
    · simp only [h1, ↓reduceIte, one_smul]
    · have hne : finPt4 6 ≠ finPt4 1 := by decide
      simp only [h6, hne, ↓reduceIte]
      have hw₆_def : finPt4 6 = (⟨![6, 1], Or.inl rfl⟩, ⟨4, by decide⟩) := rfl
      rw [hw₆_def, upperPGL_smul_finPoint (-1) 0 6 ⟨4, by decide⟩ (Or.inr rfl)]
      refine Prod.ext (Subtype.ext ?_) rfl
      ext k; fin_cases k <;> decide
  have hψ_id : ψ = 1 := aut_eq_one_of_fix_anchor hψ_base hψ_v₀ hψ_v₀4 hψ_w₁
  refine ⟨g₁⁻¹ * g₂⁻¹ * g₃⁻¹, ?_⟩
  have hmul_eq : pgl2_7ModelAutHom (g₃ * g₂ * g₁) * φ = 1 := by
    rw [map_mul, map_mul, mul_assoc, mul_assoc]
    exact hψ_id
  have hinv := eq_inv_of_mul_eq_one_right hmul_eq
  rw [← map_inv] at hinv
  have hinv_eq : (g₃ * g₂ * g₁)⁻¹ = g₁⁻¹ * g₂⁻¹ * g₃⁻¹ := by group
  rw [hinv_eq] at hinv
  exact hinv.symm

/-- Explicit group isomorphism `PGL(2, ZMod 7) ≃* (pgl2_7ModelGraph ≃g pgl2_7ModelGraph)`. -/
noncomputable def pgl2_7ModelAutMulEquiv :
    PGL(2, ZMod 7) ≃* (pgl2_7ModelGraph ≃g pgl2_7ModelGraph) :=
  MulEquiv.ofBijective pgl2_7ModelAutHom ⟨injective_pgl2_7ModelAutHom, surjective_pgl2_7ModelAutHom⟩

private lemma isKTRegular_pgl2_7ModelGraph : IsKTRegular pgl2_7ModelGraph 14 8 := by
  have hdeg : Fintype.card (pgl2_7ModelGraph.neighborSet baseModel24) = 14 := by decide
  have hcn : ∀ w : CosetModel24, pgl2_7ModelGraph.Adj baseModel24 w →
      Fintype.card (pgl2_7ModelGraph.commonNeighbors baseModel24 w) = 8 := by decide
  have hvt : pgl2_7ModelGraph.IsVertexTransitive := fun u v ↦ by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PGL(2, ZMod 7) u v
    exact ⟨pgl2_7ModelAutHom g, rfl⟩
  refine IsKTRegular.of_isVertexTransitive hvt baseModel24
    ⟨Set.toFinite _, (Set.fintypeCard_eq_ncard _).symm.trans hdeg⟩ fun ⟨w, hw⟩ ↦
      ⟨(finite_neighborSet_localGraph_iff _).mpr (Set.toFinite _), ?_⟩
  rw [ncard_neighborSet_localGraph, ← Set.fintypeCard_eq_ncard]
  exact hcn w hw

private lemma connected_pgl2_7ModelGraph : pgl2_7ModelGraph.Connected := by
  have hstep : ∀ z : CosetModel24,
      z = baseModel24 ∨ pgl2_7ModelGraph.Adj baseModel24 z ∨
        ∃ w : CosetModel24, pgl2_7ModelGraph.Adj baseModel24 w ∧ pgl2_7ModelGraph.Adj w z := by
    decide
  have _ : Nonempty CosetModel24 := ⟨baseModel24⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : CosetModel24, pgl2_7ModelGraph.Reachable baseModel24 x := fun x ↦ by
    rcases hstep x with rfl | hadj | ⟨w, hw1, hw2⟩
    · exact Reachable.refl _
    · exact hadj.reachable
    · exact hw1.reachable.trans hw2.reachable
  exact (hreach u).symm.trans (hreach v)

/-- For indices `i, j : Fin 3`, the graph on `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14` whose neighborhood
of `1` is `pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j`. -/
def pgl2_7UnionGraph (i j : Fin 3) :
    SimpleGraph (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) where
  Adj u v := ∃ g : PGL(2, ZMod 7),
    g • u = ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
      g • v ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j
  symm := by
    refine ⟨fun u v ⟨g, hu, hv⟩ ↦ ?_⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective v
    have hsm : ∀ k : Fin 3,
        ((∃ g₀ : PGL(2, ZMod 7), g₀ • u = ((1 : PGL(2, ZMod 7)) :
          PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
          g₀ • (h : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈ pgl2_7LenSevenSubOrbit k) ↔
        invRatio24 (pgl2_7CosetEquivModel24 u) (pgl2_7CosetEquivModel24
          (h : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)) = (pgl2_7CubeRoot k).1 ^ 2) := fun k ↦ by
      refine ⟨fun ⟨g₀, hgu, hgv⟩ ↦ ?_, fun hir ↦ ?_⟩
      · rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_smul] at hgv
        have hu' : baseModel24 = g₀ • pgl2_7CosetEquivModel24 u := by
          have := congrArg pgl2_7CosetEquivModel24 hgu
          rwa [pgl2_7CosetEquivModel24_smul, pgl2_7CosetEquivModel24_one, eq_comm] at this
        rwa [hu', invRatio24_smul] at hgv
      · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective u
        refine ⟨g₁⁻¹, by simp, ?_⟩
        rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_smul]
        have hg₁ : baseModel24 = g₁⁻¹ • pgl2_7CosetEquivModel24
            (g₁ : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := by
          rw [pgl2_7CosetEquivModel24_mk, inv_smul_smul]
        rwa [hg₁, invRatio24_smul]
    have hsym_k : ∀ k : Fin 3,
        (∃ g₀ : PGL(2, ZMod 7), g₀ • u = ((1 : PGL(2, ZMod 7)) :
          PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
          g₀ • (h : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈ pgl2_7LenSevenSubOrbit k) →
        ∃ g₀ : PGL(2, ZMod 7), g₀ • (h : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) =
          ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
          g₀ • u ∈ pgl2_7LenSevenSubOrbit k := fun k hmem ↦ by
      have hir := (hsm k).mp hmem
      refine ⟨h⁻¹, by simp, ?_⟩
      rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_smul]
      have hh : baseModel24 = h⁻¹ • pgl2_7CosetEquivModel24
          (h : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := by
        rw [pgl2_7CosetEquivModel24_mk, inv_smul_smul]
      rwa [hh, invRatio24_smul, invRatio24_symm]
    rcases hv with hvi | hvj
    · obtain ⟨g', hg'1, hg'2⟩ := hsym_k i ⟨g, hu, hvi⟩
      exact ⟨g', hg'1, Or.inl hg'2⟩
    · obtain ⟨g', hg'1, hg'2⟩ := hsym_k j ⟨g, hu, hvj⟩
      exact ⟨g', hg'1, Or.inr hg'2⟩
  loopless := by
    refine ⟨fun u ⟨g, hu, hv⟩ ↦ ?_⟩
    rw [hu] at hv
    rcases hv with hvi | hvj
    · have hmem : ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈
          pgl2_7LenSevenSubOrbit i := hvi
      rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24_one] at hmem
      exact hmem.1 baseModel24_fst
    · have hmem : ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈
          pgl2_7LenSevenSubOrbit j := hvj
      rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24_one] at hmem
      exact hmem.1 baseModel24_fst

/-- Definitional unfolding of adjacency in `pgl2_7UnionGraph`. -/
theorem pgl2_7UnionGraph_adj_def (i j : Fin 3)
    (u v : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :
    (pgl2_7UnionGraph i j).Adj u v =
      (∃ g : PGL(2, ZMod 7),
        g • u = ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
          g • v ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j) := by
  rfl

/-- Adjacency characterization in `pgl2_7UnionGraph`. -/
@[simp, grind =]
theorem pgl2_7UnionGraph_adj {i j : Fin 3}
    {u v : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14} :
    (pgl2_7UnionGraph i j).Adj u v ↔
      ∃ g : PGL(2, ZMod 7),
        g • u = ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
          g • v ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j := by
  rfl

/-- Open neighborhood of the identity coset in `pgl2_7UnionGraph i j` is
`pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j`. -/
@[simp]
theorem neighborSet_pgl2_7UnionGraph_one (i j : Fin 3) :
    (pgl2_7UnionGraph i j).neighborSet
        ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) =
      pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j := by
  ext v
  simp only [mem_neighborSet, pgl2_7UnionGraph_adj]
  refine ⟨fun ⟨g, hg1, hgv⟩ ↦ ?_, fun hv ↦ ⟨1, one_smul _ _, by simpa using hv⟩⟩
  have hg_mem : g ∈ pgl2_7Subgroup14 := by
    rwa [← MulAction.stabilizer_quotient pgl2_7Subgroup14, MulAction.mem_stabilizer_iff]
  rcases hgv with hvi | hvj
  · refine Or.inl ?_
    rw [pgl2_7LenSevenSubOrbit_def] at hvi ⊢
    simpa [← mul_smul] using
      MulAction.mem_orbit_of_mem_orbit ⟨g⁻¹, pgl2_7Subgroup14.inv_mem hg_mem⟩ hvi
  · refine Or.inr ?_
    rw [pgl2_7LenSevenSubOrbit_def] at hvj ⊢
    simpa [← mul_smul] using
      MulAction.mem_orbit_of_mem_orbit ⟨g⁻¹, pgl2_7Subgroup14.inv_mem hg_mem⟩ hvj

/-- Canonical sporadic `(14, 8)`-regular graph of order `24` on `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14`
from the union of `pgl2_7LenSevenSubOrbit 0` and `pgl2_7LenSevenSubOrbit 1`. -/
abbrev pgl2_7SporadicGraph : SimpleGraph (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :=
  pgl2_7UnionGraph 0 1

private lemma pgl2_7UnionGraph_adj_iff_invRatio (i j : Fin 3)
    (u v : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :
    (pgl2_7UnionGraph i j).Adj u v ↔
      invRatio24 (pgl2_7CosetEquivModel24 u) (pgl2_7CosetEquivModel24 v) =
          (pgl2_7CubeRoot i).1 ^ 2 ∨
        invRatio24 (pgl2_7CosetEquivModel24 u) (pgl2_7CosetEquivModel24 v) =
          (pgl2_7CubeRoot j).1 ^ 2 := by
  rw [pgl2_7UnionGraph_adj]
  have h1 : ∀ k : Fin 3,
      (∃ g : PGL(2, ZMod 7),
        g • u = ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
          g • v ∈ pgl2_7LenSevenSubOrbit k) ↔
      invRatio24 (pgl2_7CosetEquivModel24 u) (pgl2_7CosetEquivModel24 v) =
        (pgl2_7CubeRoot k).1 ^ 2 := fun k ↦ by
    refine ⟨fun ⟨g, hgu, hgv⟩ ↦ ?_, fun hir ↦ ?_⟩
    · rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_smul] at hgv
      have hu' : baseModel24 = g • pgl2_7CosetEquivModel24 u := by
        have := congrArg pgl2_7CosetEquivModel24 hgu
        rwa [pgl2_7CosetEquivModel24_smul, pgl2_7CosetEquivModel24_one, eq_comm] at this
      rwa [hu', invRatio24_smul] at hgv
    · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective u
      refine ⟨g₁⁻¹, by simp, ?_⟩
      rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_smul]
      have hg₁ : baseModel24 = g₁⁻¹ • pgl2_7CosetEquivModel24
          (g₁ : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := by
        rw [pgl2_7CosetEquivModel24_mk, inv_smul_smul]
      rwa [hg₁, invRatio24_smul]
  rw [← h1 i, ← h1 j]
  exact ⟨fun ⟨g, hgu, hg⟩ ↦ hg.elim (fun hi ↦ Or.inl ⟨g, hgu, hi⟩)
      (fun hj ↦ Or.inr ⟨g, hgu, hj⟩),
    fun h ↦ h.elim (fun ⟨g, hgu, hi⟩ ↦ ⟨g, hgu, Or.inl hi⟩)
      (fun ⟨g, hgu, hj⟩ ↦ ⟨g, hgu, Or.inr hj⟩)⟩

private def scaleCubeRootEquiv (k : CubeRoot7) : CosetModel24 ≃ CosetModel24 where
  toFun z := (z.1, cubeRoot7Mul k z.2)
  invFun z := (z.1, cubeRoot7Mul (cubeRoot7Mul k k) z.2)
  left_inv z := by
    dsimp only
    refine Prod.ext rfl (Subtype.ext ?_)
    have hk : k.1 * k.1 * k.1 = 1 := by rw [mul_assoc, ← pow_three]; exact k.2
    change (cubeRoot7Mul (cubeRoot7Mul k k) (cubeRoot7Mul k z.2)).1 = z.2.1
    rw [cubeRoot7Mul_val, cubeRoot7Mul_val, cubeRoot7Mul_val, ← mul_assoc, hk, one_mul]
  right_inv z := by
    dsimp only
    refine Prod.ext rfl (Subtype.ext ?_)
    have hk : k.1 * k.1 * k.1 = 1 := by rw [mul_assoc, ← pow_three]; exact k.2
    change (cubeRoot7Mul k (cubeRoot7Mul (cubeRoot7Mul k k) z.2)).1 = z.2.1
    rw [cubeRoot7Mul_val, cubeRoot7Mul_val, cubeRoot7Mul_val, ← mul_assoc, ← mul_assoc, hk,
      one_mul]

private lemma invRatio24_scaleCubeRootEquiv (k : CubeRoot7) (z₁ z₂ : CosetModel24) :
    invRatio24 (scaleCubeRootEquiv k z₁) (scaleCubeRootEquiv k z₂) =
      k.1 ^ 4 * invRatio24 z₁ z₂ := by
  dsimp [scaleCubeRootEquiv]
  rw [invRatio24_def, invRatio24_def, cubeRoot7Mul_val, cubeRoot7Mul_val]
  ring

private def pairScaleMultiplier (i j : Fin 3) : CubeRoot7 :=
  match i, j with
  | 0, 1 => ⟨1, by decide⟩
  | 1, 0 => ⟨1, by decide⟩
  | 1, 2 => ⟨4, by decide⟩
  | 2, 1 => ⟨4, by decide⟩
  | _, _ => ⟨2, by decide⟩

/-- Explicit graph isomorphism `pgl2_7UnionGraph i j ≃g pgl2_7ModelGraph` for distinct `i ≠ j`. -/
noncomputable def pgl2_7UnionGraphIsoModel (i j : Fin 3) (hij : i ≠ j) :
    pgl2_7UnionGraph i j ≃g pgl2_7ModelGraph where
  toEquiv := pgl2_7CosetEquivModel24.trans (scaleCubeRootEquiv (pairScaleMultiplier i j))
  map_rel_iff' := by
    intro u v
    rw [pgl2_7ModelGraph_adj, pgl2_7UnionGraph_adj_iff_invRatio, Equiv.trans_apply,
      Equiv.trans_apply, invRatio24_scaleCubeRootEquiv]
    have hset : ∀ (i j : Fin 3), i ≠ j → ∀ r : ZMod 7,
        (pairScaleMultiplier i j).1 ^ 4 * r = 1 ∨ (pairScaleMultiplier i j).1 ^ 4 * r = 2 ↔
          r = (pgl2_7CubeRoot i).1 ^ 2 ∨ r = (pgl2_7CubeRoot j).1 ^ 2 := by
      decide
    exact hset i j hij _

/-- `pgl2_7UnionGraph i j` is connected for all `i ≠ j`. -/
theorem connected_pgl2_7UnionGraph (i j : Fin 3) (hij : i ≠ j) :
    (pgl2_7UnionGraph i j).Connected := by
  let e := pgl2_7UnionGraphIsoModel i j hij
  have _ : Nonempty (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :=
    ⟨((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)⟩
  exact ⟨fun u v ↦ by
    have hr := connected_pgl2_7ModelGraph.preconnected (e u) (e v)
    simpa using hr.map e.symm.toHom⟩

/-- `pgl2_7UnionGraph i j` is vertex-transitive for all `i ≠ j`. -/
theorem isVertexTransitive_pgl2_7UnionGraph (i j : Fin 3) (hij : i ≠ j) :
    (pgl2_7UnionGraph i j).IsVertexTransitive := fun u v ↦ by
  let e := pgl2_7UnionGraphIsoModel i j hij
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PGL(2, ZMod 7) (e u) (e v)
  refine ⟨e.trans ((pgl2_7ModelAutHom g).trans e.symm), ?_⟩
  change e.symm (pgl2_7ModelAutHom g (e u)) = v
  rw [pgl2_7ModelAutHom_apply, hg, e.symm_apply_apply]

/-- `pgl2_7UnionGraph i j` is `(14, 8)`-regular for all `i ≠ j`. -/
theorem isKTRegular_pgl2_7UnionGraph (i j : Fin 3) (hij : i ≠ j) :
    IsKTRegular (pgl2_7UnionGraph i j) 14 8 :=
  (Iso.isKTRegular_iff (pgl2_7UnionGraphIsoModel i j hij)).mpr isKTRegular_pgl2_7ModelGraph

/-- Existence of a `(14, 8)`-regular simple graph. -/
theorem existsKTRegular_fourteen_eight : ExistsKTRegular 14 8 :=
  ExistsKTRegular.of_isKTRegular (isKTRegular_pgl2_7UnionGraph 0 1 (by decide))

/-- The full automorphism group of `pgl2_7UnionGraph i j` is isomorphic to
`PGL(2, ZMod 7)` for all `i ≠ j`. -/
theorem nonempty_mulEquiv_aut_pgl2_7UnionGraph (i j : Fin 3) (hij : i ≠ j) :
    Nonempty (PGL(2, ZMod 7) ≃* (pgl2_7UnionGraph i j ≃g pgl2_7UnionGraph i j)) :=
  ⟨pgl2_7ModelAutMulEquiv.trans (pgl2_7UnionGraphIsoModel i j hij).symm.autCongr⟩

/-- Cardinality `336` of the automorphism group of `pgl2_7UnionGraph i j` for `i ≠ j`. -/
theorem card_aut_pgl2_7UnionGraph (i j : Fin 3) (hij : i ≠ j) :
    Nat.card (pgl2_7UnionGraph i j ≃g pgl2_7UnionGraph i j) = 336 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_aut_pgl2_7UnionGraph i j hij
  rw [← Nat.card_congr e.toEquiv, card_pgl2_7]

/-- Generating subset of `Equiv.Perm (Fin 4)` realizing `pgl2_7UnionGraph i j` as a Cayley
graph on `Equiv.Perm (Fin 4)`. -/
def pgl2_7CayleySet (i j : Fin 3) : Set (Equiv.Perm (Fin 4)) :=
  {σ | sym4EquivPGLCoset σ ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j}

/-- Definitional characterization of `pgl2_7CayleySet i j`. -/
theorem pgl2_7CayleySet_def (i j : Fin 3) :
    pgl2_7CayleySet i j =
      {σ | sym4EquivPGLCoset σ ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j} := by
  rfl

/-- `pgl2_7CayleySet i j` is a symmetric generating set of cardinality `14` not containing `1`. -/
theorem pgl2_7CayleySet_props (i j : Fin 3) (hij : i ≠ j) :
    (1 : Equiv.Perm (Fin 4)) ∉ pgl2_7CayleySet i j ∧
      (∀ σ ∈ pgl2_7CayleySet i j, σ⁻¹ ∈ pgl2_7CayleySet i j) ∧
      (pgl2_7CayleySet i j).ncard = 14 := by
  have h1 : (1 : Equiv.Perm (Fin 4)) ∉ pgl2_7CayleySet i j := by
    intro hmem
    change sym4EquivPGLCoset 1 ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j at hmem
    rw [sym4EquivPGLCoset_apply, map_one] at hmem
    rcases hmem with h | h
    · rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24_one] at h
      exact h.1 baseModel24_fst
    · rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24_one] at h
      exact h.1 baseModel24_fst
  have hsym : ∀ σ ∈ pgl2_7CayleySet i j, σ⁻¹ ∈ pgl2_7CayleySet i j := fun σ hσ ↦ by
    change sym4EquivPGLCoset σ ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j at hσ
    change sym4EquivPGLCoset σ⁻¹ ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j
    rw [sym4EquivPGLCoset_apply] at hσ
    rw [sym4EquivPGLCoset_apply, map_inv]
    have hsp : ∀ k : Fin 3,
        ((sym4ToPGL σ : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈ pgl2_7LenSevenSubOrbit k →
          (((sym4ToPGL σ)⁻¹ : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈
            pgl2_7LenSevenSubOrbit k) :=
      fun k hk ↦ by
        rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_mk] at hk ⊢
        rw [← invRatio24_smul (sym4ToPGL σ), smul_inv_smul, invRatio24_symm]
        exact hk
    exact hσ.elim (fun hi ↦ Or.inl (hsp i hi)) (fun hj ↦ Or.inr (hsp j hj))
  have hdisj : Disjoint (pgl2_7LenSevenSubOrbit i) (pgl2_7LenSevenSubOrbit j) := by
    rw [Set.disjoint_left]
    intro q hqi hqj
    rw [mem_pgl2_7LenSevenSubOrbit_iff] at hqi hqj
    exact hij (injective_pgl2_7CubeRoot (hqi.2.symm.trans hqj.2))
  have _ : Finite (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := Finite.of_equiv _ sym4EquivPGLCoset
  have hcard : (pgl2_7CayleySet i j).ncard = 14 := by
    have heq : pgl2_7CayleySet i j =
        sym4EquivPGLCoset.symm '' (pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j) := by
      ext σ
      rw [pgl2_7CayleySet_def, Set.mem_ofPred]
      exact ⟨fun h ↦ ⟨sym4EquivPGLCoset σ, h, sym4EquivPGLCoset.symm_apply_apply σ⟩,
        fun ⟨q, hq, hσ⟩ ↦ by rwa [← hσ, sym4EquivPGLCoset.apply_symm_apply]⟩
    rw [heq, Set.ncard_image_of_injective _ sym4EquivPGLCoset.symm.injective,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_pgl2_7LenSevenSubOrbit, ncard_pgl2_7LenSevenSubOrbit]
  exact ⟨h1, hsym, hcard⟩

/-- Explicit graph isomorphism realizing `pgl2_7UnionGraph i j` as the Cayley graph
`SimpleGraph.mulCayley (pgl2_7CayleySet i j)` on `Equiv.Perm (Fin 4)` for `i ≠ j`. -/
noncomputable def pgl2_7UnionGraphIsoCayley (i j : Fin 3) (hij : i ≠ j) :
    SimpleGraph.mulCayley (pgl2_7CayleySet i j) ≃g pgl2_7UnionGraph i j where
  toEquiv := sym4EquivPGLCoset
  map_rel_iff' := by
    intro σ τ
    rw [mulCayley_adj', pgl2_7UnionGraph_adj]
    have hmul : (sym4ToPGL σ)⁻¹ • sym4EquivPGLCoset τ = sym4EquivPGLCoset (σ⁻¹ * τ) := by
      rw [← map_inv, ← sym4EquivPGLCoset_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hgu, hgv⟩
      have hne : σ ≠ τ := by
        rintro rfl
        rw [hgu] at hgv
        rcases hgv with h | h
        · rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24_one] at h
          exact h.1 baseModel24_fst
        · rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24_one] at h
          exact h.1 baseModel24_fst
      refine ⟨hne, σ⁻¹ * τ, ?_, Or.inl (by simp)⟩
      change sym4EquivPGLCoset (σ⁻¹ * τ) ∈ pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j
      rw [sym4EquivPGLCoset_mul, map_inv]
      have hsame : ∀ k : Fin 3,
          (∃ g₀ : PGL(2, ZMod 7), g₀ • sym4EquivPGLCoset σ =
            ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∧
            g₀ • sym4EquivPGLCoset τ ∈ pgl2_7LenSevenSubOrbit k) →
          (sym4ToPGL σ)⁻¹ • sym4EquivPGLCoset τ ∈ pgl2_7LenSevenSubOrbit k :=
        fun k ⟨g₀, h0, h1⟩ ↦ by
          rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_smul,
            sym4EquivPGLCoset_apply, pgl2_7CosetEquivModel24_mk] at h1 ⊢
          have hu0 : g₀ • (sym4ToPGL σ • baseModel24) = baseModel24 := by
            have := congrArg pgl2_7CosetEquivModel24 h0
            rwa [pgl2_7CosetEquivModel24_smul, sym4EquivPGLCoset_apply,
              pgl2_7CosetEquivModel24_mk, pgl2_7CosetEquivModel24_one] at this
          have hσ0 : (sym4ToPGL σ)⁻¹ • (sym4ToPGL σ • baseModel24) = baseModel24 :=
            inv_smul_smul _ _
          nth_rw 1 [← hσ0]
          rw [invRatio24_smul]
          nth_rw 1 [← hu0] at h1
          rwa [invRatio24_smul] at h1
      rcases hgv with hi | hj
      · exact Or.inl (hsame i ⟨g, hgu, hi⟩)
      · exact Or.inr (hsame j ⟨g, hgu, hj⟩)
    · rintro ⟨_, s, hs, hst | hts⟩
      · refine ⟨(sym4ToPGL σ)⁻¹, ?_, ?_⟩
        · rw [← map_inv, ← sym4EquivPGLCoset_mul, inv_mul_cancel, sym4EquivPGLCoset_apply,
            map_one]
        · rw [hmul, ← hst, inv_mul_cancel_left]
          exact hs
      · have hs_inv : s⁻¹ ∈ pgl2_7CayleySet i j :=
          (pgl2_7CayleySet_props i j hij).2.1 s hs
        refine ⟨(sym4ToPGL σ)⁻¹, ?_, ?_⟩
        · rw [← map_inv, ← sym4EquivPGLCoset_mul, inv_mul_cancel, sym4EquivPGLCoset_apply,
            map_one]
        · rw [hmul, hts, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          exact hs_inv

end PGL2_7SporadicGraphAndAutomorphisms

/-! ### 2. General Transfer to Any Subgroup of Order `14` and Any Two Length-`7` Sub-Orbits -/

section GeneralSubgroup14Transfer

private def mapQuotientEquivPGL7 {G : Type*} [Group G] (φ : G ≃* G) {H₁ H₂ : Subgroup G}
    (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) : (G ⧸ H₁) ≃ (G ⧸ H₂) where
  toFun q := Quotient.liftOn' q (fun g ↦ (φ g : G ⧸ H₂)) fun g₁ g₂ h ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact hH ▸ Subgroup.mem_map_of_mem _ (QuotientGroup.leftRel_apply.mp h)
  invFun q := Quotient.liftOn' q (fun g ↦ (φ.symm g : G ⧸ H₁)) fun g₁ g₂ h ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    obtain ⟨k, hk, heq⟩ := hH ▸ QuotientGroup.leftRel_apply.mp h
    exact (φ.symm_apply_eq.mpr heq.symm) ▸ hk
  left_inv q := Quotient.inductionOn' q fun g ↦ congrArg QuotientGroup.mk (φ.symm_apply_apply g)
  right_inv q := Quotient.inductionOn' q fun g ↦ congrArg QuotientGroup.mk (φ.apply_symm_apply g)

private lemma mapQuotientEquivPGL7_smul {G : Type*} [Group G] (φ : G ≃* G) {H₁ H₂ : Subgroup G}
    (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) (g : G) (q : G ⧸ H₁) :
    mapQuotientEquivPGL7 φ hH (g • q) = φ g • mapQuotientEquivPGL7 φ hH q := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  change (φ (g * k) : G ⧸ H₂) = φ g • (φ k : G ⧸ H₂)
  rw [map_mul]; rfl

private lemma image_mapQuotientEquivPGL7_orbit {G : Type*} [Group G] (φ : G ≃* G)
    {H₁ H₂ : Subgroup G} (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) (q : G ⧸ H₁) :
    mapQuotientEquivPGL7 φ hH '' MulAction.orbit H₁ q =
      MulAction.orbit H₂ (mapQuotientEquivPGL7 φ hH q) := by
  ext y
  simp only [Set.mem_image, MulAction.mem_orbit_iff, Subtype.exists]
  exact ⟨fun ⟨_, ⟨h, hh, hq⟩, hy⟩ ↦ ⟨φ h, hH ▸ Subgroup.mem_map_of_mem _ hh,
      hy ▸ hq ▸ (mapQuotientEquivPGL7_smul φ hH h q).symm⟩,
    fun ⟨h', hh', hy⟩ ↦ by
      obtain ⟨h, hh, rfl⟩ := hH ▸ hh'
      exact ⟨h • q, ⟨h, hh, rfl⟩, hy ▸ mapQuotientEquivPGL7_smul φ hH h q⟩⟩

private lemma image_mapQuotientEquivPGL7_mem_subOrbitSet_iff {G : Type*} [Group G] (φ : G ≃* G)
    {H₁ H₂ : Subgroup G} (hH : Subgroup.map φ.toMonoidHom H₁ = H₂) (O : Set (G ⧸ H₁)) :
    mapQuotientEquivPGL7 φ hH '' O ∈ SubOrbitSet H₂ ↔ O ∈ SubOrbitSet H₁ := by
  let e := mapQuotientEquivPGL7 φ hH
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, (Set.image_injective.mpr e.injective) ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨e q, hq ▸ image_mapQuotientEquivPGL7_orbit φ hH q⟩⟩
  rw [hy, image_mapQuotientEquivPGL7_orbit φ hH (e.symm y), e.apply_symm_apply]

private lemma isSelfPairedSubOrbit_image_mapQuotientEquivPGL7_iff {G : Type*} [Group G]
    (φ : G ≃* G) {H₁ H₂ : Subgroup G} (hH : Subgroup.map φ.toMonoidHom H₁ = H₂)
    (O : Set (G ⧸ H₁)) :
    IsSelfPairedSubOrbit H₂ (mapQuotientEquivPGL7 φ hH '' O) ↔ IsSelfPairedSubOrbit H₁ O := by
  let e := mapQuotientEquivPGL7 φ hH
  by_cases hO : O ∈ SubOrbitSet H₁
  · obtain ⟨q, rfl⟩ := hO
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    have horb : e '' MulAction.orbit H₁ (g₀ : G ⧸ H₁) =
        MulAction.orbit H₂ (φ g₀ : G ⧸ H₂) := image_mapQuotientEquivPGL7_orbit φ hH _
    have hinv : (((φ g₀)⁻¹ : G) : G ⧸ H₂) = e ((g₀⁻¹ : G) : G ⧸ H₁) := by rw [← map_inv]; rfl
    rw [horb, isSelfPairedSubOrbit_orbit_iff, isSelfPairedSubOrbit_orbit_iff, hinv, ← horb]
    exact ⟨fun ⟨z, hz, he⟩ ↦ e.injective he ▸ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩
  · have hO' := mt (image_mapQuotientEquivPGL7_mem_subOrbitSet_iff φ hH O).mp hO
    exact ⟨fun h ↦ absurd h.1 hO', fun h ↦ absurd h.1 hO⟩

/-- General theorem for any subgroup `K ≤ PGL(2, ZMod 7)` of order `14`: `K` is conjugate to
`pgl2_7Subgroup14` and isomorphic to `DihedralGroup 7`, its coset space has order `24` and `6`
sub-orbits (`3` of length `1` and `3` self-paired of length `7`), and taking the union of any
two distinct sub-orbits `O₁ ≠ O₂` of length `7` defines a connected vertex-transitive
`(14, 8)`-regular graph on `PGL(2, ZMod 7) ⧸ K` whose full automorphism group is isomorphic to
`PGL(2, ZMod 7)` and which is isomorphic to a Cayley graph for `Equiv.Perm (Fin 4)`. -/
theorem exists_pgl2_7Subgroup14_sporadicGraph {K : Subgroup PGL(2, ZMod 7)}
    (hK : Nat.card K = 14) :
    (∃ g : PGL(2, ZMod 7), Subgroup.map (MulAut.conj g).toMonoidHom pgl2_7Subgroup14 = K) ∧
      Nonempty (K ≃* DihedralGroup 7) ∧ Nat.card (PGL(2, ZMod 7) ⧸ K) = 24 ∧
      (∃ (l1 l7 : Fin 3 → Set (PGL(2, ZMod 7) ⧸ K)),
        Function.Injective l1 ∧ Function.Injective l7 ∧
          Disjoint (Set.range l1) (Set.range l7) ∧
          SubOrbitSet K = Set.range l1 ∪ Set.range l7 ∧ (SubOrbitSet K).ncard = 6 ∧
          (∀ i : Fin 3, (l1 i).ncard = 1) ∧
          (∀ i : Fin 3, (l7 i).ncard = 7 ∧ IsSelfPairedSubOrbit K (l7 i))) ∧
      ∀ O₁ ∈ SubOrbitSet K, ∀ O₂ ∈ SubOrbitSet K,
        O₁.ncard = 7 → O₂.ncard = 7 → O₁ ≠ O₂ →
        ∃ Γ : SimpleGraph (PGL(2, ZMod 7) ⧸ K),
          (∀ u v : PGL(2, ZMod 7) ⧸ K, Γ.Adj u v ↔ ∃ g : PGL(2, ZMod 7),
            g • u = ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ K) ∧ g • v ∈ O₁ ∪ O₂) ∧
          Γ.neighborSet ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ K) = O₁ ∪ O₂ ∧
          Γ.Connected ∧ Γ.IsVertexTransitive ∧ IsKTRegular Γ 14 8 ∧
          Nonempty (PGL(2, ZMod 7) ≃* (Γ ≃g Γ)) ∧
          ∃ S : Set (Equiv.Perm (Fin 4)),
            (1 : Equiv.Perm (Fin 4)) ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ S.ncard = 14 ∧
              Nonempty (SimpleGraph.mulCayley S ≃g Γ) := by
  obtain ⟨g₀, hg₀⟩ := exists_conj_pgl2_7Subgroup14_of_card_eq hK
  let φ : PGL(2, ZMod 7) ≃* PGL(2, ZMod 7) := MulAut.conj g₀
  let eCoset : (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ≃ (PGL(2, ZMod 7) ⧸ K) :=
    mapQuotientEquivPGL7 φ hg₀
  let l1 : Fin 3 → Set (PGL(2, ZMod 7) ⧸ K) := fun i ↦ eCoset '' pgl2_7LenOneSubOrbit i
  let l7 : Fin 3 → Set (PGL(2, ZMod 7) ⧸ K) := fun i ↦ eCoset '' pgl2_7LenSevenSubOrbit i
  have hl1_inj : Function.Injective l1 :=
    (Set.image_injective.mpr eCoset.injective).comp injective_pgl2_7LenOneSubOrbit
  have hl7_inj : Function.Injective l7 :=
    (Set.image_injective.mpr eCoset.injective).comp injective_pgl2_7LenSevenSubOrbit
  have hdisj : Disjoint (Set.range l1) (Set.range l7) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hc := congrArg Set.ncard hj
    rw [Set.ncard_image_of_injective _ eCoset.injective,
      Set.ncard_image_of_injective _ eCoset.injective,
      ncard_pgl2_7LenOneSubOrbit, ncard_pgl2_7LenSevenSubOrbit] at hc
    omega
  have hsub_range : SubOrbitSet K = Set.range l1 ∪ Set.range l7 := by
    ext O'
    have hpre : eCoset '' (eCoset ⁻¹' O') = O' := Set.image_preimage_eq O' eCoset.surjective
    rw [← hpre, image_mapQuotientEquivPGL7_mem_subOrbitSet_iff φ hg₀,
      subOrbitSet_pgl2_7Subgroup14_eq_range_union]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact Or.inl ⟨i, congrArg (eCoset '' ·) hi⟩
      · exact Or.inr ⟨i, congrArg (eCoset '' ·) hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact Or.inl ⟨i, Set.image_injective.mpr eCoset.injective hi⟩
      · exact Or.inr ⟨i, Set.image_injective.mpr eCoset.injective hi⟩
  have hl1_card : ∀ i : Fin 3, (l1 i).ncard = 1 := fun i ↦ by
    rw [Set.ncard_image_of_injective _ eCoset.injective, ncard_pgl2_7LenOneSubOrbit]
  have hl7_prop : ∀ i : Fin 3, (l7 i).ncard = 7 ∧ IsSelfPairedSubOrbit K (l7 i) := fun i ↦
    ⟨by rw [Set.ncard_image_of_injective _ eCoset.injective, ncard_pgl2_7LenSevenSubOrbit],
     (isSelfPairedSubOrbit_image_mapQuotientEquivPGL7_iff φ hg₀ _).mpr
       (isSelfPairedSubOrbit_pgl2_7LenSevenSubOrbit i)⟩
  have he1 : eCoset ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) =
      ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ K) := congrArg QuotientGroup.mk (map_one φ)
  refine ⟨⟨g₀, hg₀⟩, nonempty_mulEquiv_dihedral_of_card_eq hK,
    (Nat.card_congr eCoset).symm.trans card_quotient_pgl2_7Subgroup14,
    ⟨l1, l7, hl1_inj, hl7_inj, hdisj, hsub_range,
      by rw [hsub_range, Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
        Set.ncard_range_of_injective hl1_inj, Set.ncard_range_of_injective hl7_inj, Nat.card_fin],
      hl1_card, hl7_prop⟩,
    fun O₁ hO₁ O₂ hO₂ hO₁7 hO₂7 hO₁₂ ↦ ?_⟩
  rw [hsub_range] at hO₁ hO₂
  rcases hO₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [hl1_card] at hO₁7; omega
  rcases hO₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [hl1_card] at hO₂7; omega
  have hij : i ≠ j := fun h ↦ hO₁₂ (congrArg l7 h)
  let Γ₀ := pgl2_7UnionGraph i j
  let Γ : SimpleGraph (PGL(2, ZMod 7) ⧸ K) := Γ₀.comap eCoset.symm
  let isoΓ : Γ₀ ≃g Γ := (Iso.comap eCoset.symm Γ₀).symm
  have hconn : Γ.Connected := by
    have _ : Nonempty (PGL(2, ZMod 7) ⧸ K) :=
      Nonempty.map eCoset (connected_pgl2_7UnionGraph i j hij).nonempty
    exact ⟨fun u v ↦ by
      have hr := (connected_pgl2_7UnionGraph i j hij).preconnected (isoΓ.symm u) (isoΓ.symm v)
      simpa using hr.map isoΓ.toHom⟩
  have hvt : Γ.IsVertexTransitive := fun u v ↦ by
    obtain ⟨ψ, hψ⟩ := isVertexTransitive_pgl2_7UnionGraph i j hij (isoΓ.symm u) (isoΓ.symm v)
    exact ⟨isoΓ.symm.trans (ψ.trans isoΓ), by simp [hψ]⟩
  obtain ⟨eAut⟩ := nonempty_mulEquiv_aut_pgl2_7UnionGraph i j hij
  obtain ⟨hS1, hSsym, hScard⟩ := pgl2_7CayleySet_props i j hij
  refine ⟨Γ, ?_, ?_, hconn, hvt,
    (Iso.isKTRegular_iff isoΓ).mp (isKTRegular_pgl2_7UnionGraph i j hij),
    ⟨eAut.trans isoΓ.autCongr⟩,
    ⟨pgl2_7CayleySet i j, hS1, hSsym, hScard, ⟨(pgl2_7UnionGraphIsoCayley i j hij).trans isoΓ⟩⟩⟩
  · intro u v
    change Γ₀.Adj (eCoset.symm u) (eCoset.symm v) ↔ _
    rw [pgl2_7UnionGraph_adj]
    have hunion : eCoset '' (pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j) =
        l7 i ∪ l7 j := Set.image_union _ _ _
    rw [← hunion]
    refine ⟨fun ⟨k, hku, hkv⟩ ↦ ⟨φ k, ?_, ?_⟩, fun ⟨g, hgu, hgv⟩ ↦ ⟨φ.symm g, ?_, ?_⟩⟩
    · have := congrArg eCoset hku
      rwa [mapQuotientEquivPGL7_smul φ hg₀, eCoset.apply_symm_apply, he1] at this
    · exact ⟨k • eCoset.symm v, hkv,
        by rw [mapQuotientEquivPGL7_smul φ hg₀, eCoset.apply_symm_apply]⟩
    · apply eCoset.injective
      rw [mapQuotientEquivPGL7_smul φ hg₀, φ.apply_symm_apply, eCoset.apply_symm_apply, he1, hgu]
    · obtain ⟨z, hz, hez⟩ := hgv
      have hz' : eCoset (φ.symm g • eCoset.symm v) = eCoset z := by
        rw [mapQuotientEquivPGL7_smul φ hg₀, φ.apply_symm_apply, eCoset.apply_symm_apply, hez]
      exact eCoset.injective hz' ▸ hz
  · ext v
    change Γ₀.Adj (eCoset.symm ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ K)) (eCoset.symm v) ↔
      v ∈ l7 i ∪ l7 j
    rw [eCoset.symm_apply_eq.mpr he1.symm, ← mem_neighborSet, neighborSet_pgl2_7UnionGraph_one]
    have hunion : eCoset '' (pgl2_7LenSevenSubOrbit i ∪ pgl2_7LenSevenSubOrbit j) =
        l7 i ∪ l7 j := Set.image_union _ _ _
    rw [← hunion]
    exact ⟨fun hv ↦ ⟨eCoset.symm v, hv, eCoset.apply_symm_apply v⟩,
      fun ⟨z, hz, hez⟩ ↦ (eCoset.symm_apply_eq.mpr hez.symm).symm ▸ hz⟩

end GeneralSubgroup14Transfer

end Papers.arxiv_2112_00276

end
