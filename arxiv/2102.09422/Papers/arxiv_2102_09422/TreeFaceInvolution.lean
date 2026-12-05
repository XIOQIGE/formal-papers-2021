module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2102_09422.EdgePartitions
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

/-!
# Triangle Face Involutions on Homogeneous Cycle-Free Edge Partitions

Triangle recoloring on complete graphs, unique face-partner existence and involutivity on
homogeneous cycle-free `d`-partitions of $K_{2d}$, equivariance under $S_{2d} \times S_d$, the
face-involution group $G^{h,cf}_d$, and the $d = 2$ twelve-element orbit, stabilizer,
transitivity, and sign map $\varepsilon^{S^2}_2$ on $K_4$, proved under standard Lean axioms.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.09422v1`):
- Section 3.2, Lemma 3.7 (`keylemma`, `main.tex` lines 1290–1474): `IsFacePartner`,
  `existsUnique_facePartner`, `faceInvolution`, `faceInvolution_involutive`.
- Section 5.1 (`main.tex` lines 2011–2017): `card_homCycleFreePartition_four`,
  `mem_stabilizer_distinguishedPartition_two_iff`, `epsilonS2Two`, `epsilonS2Two_faceInvolution`.
- Section 5.3 & Appendix A.2, Remark A.3 (`main.tex` lines 2171–2176, 3184–3185):
  `faceInvolutionPerm`, `faceInvolutionGroup`, `smul_faceInvolution`.
-/

public section
namespace Papers.arxiv_2102_09422
open SimpleGraph Finset

private abbrev TopEdge (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeSet
private abbrev EdgePart (n d : ℕ) := EdgePartition (⊤ : SimpleGraph (Fin n)) d
private abbrev HCFPart (d : ℕ) := HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d
private abbrev G42 := Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)
private noncomputable abbrev p0Four : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2 :=
  distinguishedPartition 2

section FaceRecoloring
/-- The set of three `Sym2` edges `{s(x, y), s(x, z), s(y, z)}` of a triangle `(x, y, z)`. -/
def faceSym2Set {V : Type*} (x y z : V) : Set (Sym2 V) := {s(x, y), s(x, z), s(y, z)}
theorem faceSym2Set_def {V : Type*} (x y z : V) :
    faceSym2Set x y z = {s(x, y), s(x, z), s(y, z)} := by rfl
@[simp] theorem mem_faceSym2Set {V : Type*} {x y z : V} {e : Sym2 V} :
    e ∈ faceSym2Set x y z ↔ e = s(x, y) ∨ e = s(x, z) ∨ e = s(y, z) := by simp [faceSym2Set]

private lemma faceSym2Set_perm {V : Type*} (x y z : V) :
    faceSym2Set x z y = faceSym2Set x y z ∧ faceSym2Set y x z = faceSym2Set x y z ∧
    faceSym2Set y z x = faceSym2Set x y z ∧ faceSym2Set z x y = faceSym2Set x y z ∧
    faceSym2Set z y x = faceSym2Set x y z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext e; simp [faceSym2Set, Sym2.eq_swap]; tauto)

private lemma face_sym2_ne {V : Type*} {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    s(x, y) ≠ s(x, z) ∧ s(x, y) ≠ s(y, z) ∧ s(x, z) ≠ s(y, z) :=
  ⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun e ↦ hyz e.2) (fun e ↦ hxz e.1),
   fun h ↦ (Sym2.eq_iff.mp h).elim (fun e ↦ hxy e.1) (fun e ↦ hxz e.1),
   fun h ↦ (Sym2.eq_iff.mp h).elim (fun e ↦ hxy e.1) (fun e ↦ hyz e.2.symm)⟩

/-- The 3-element `Finset` of complete-graph edges on a triangle `(x, y, z)` in `Fin n`. -/
def faceEdgeFinset {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
  {⟨s(x, y), hxy⟩, ⟨s(x, z), hxz⟩, ⟨s(y, z), hyz⟩}
theorem faceEdgeFinset_def {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    faceEdgeFinset hxy hyz hxz = {⟨s(x, y), hxy⟩, ⟨s(x, z), hxz⟩, ⟨s(y, z), hyz⟩} := by rfl
@[simp] theorem mem_faceEdgeFinset {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    e ∈ faceEdgeFinset hxy hyz hxz ↔ e.1 ∈ faceSym2Set x y z := by
  simp [faceEdgeFinset, Subtype.ext_iff]
private lemma faceEdgeFinset_val {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    (faceEdgeFinset hxy hyz hxz).val = {⟨s(x, y), hxy⟩, ⟨s(x, z), hxz⟩, ⟨s(y, z), hyz⟩} := by
  obtain ⟨n12, n13, n23⟩ := face_sym2_ne hxy hyz hxz
  simp [faceEdgeFinset, Subtype.ext_iff, n12, n13, n23]
@[simp] theorem card_faceEdgeFinset {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : #(faceEdgeFinset hxy hyz hxz) = 3 := by
  rw [Finset.card_def, faceEdgeFinset_val]; rfl

namespace EdgePartition
private lemma ext_toEdgeLabeling {V : Type*} {G : SimpleGraph V} {k : ℕ} {P Q : EdgePartition G k}
    (h : ∀ e : G.edgeSet, P.toEdgeLabeling e = Q.toEdgeLabeling e) : P = Q := by
  rw [← P.ofEdgeLabeling_toEdgeLabeling, ← Q.ofEdgeLabeling_toEdgeLabeling,
    EdgeLabeling.ext_get fun u v huv ↦ h ⟨s(u, v), huv⟩]

/-- Recolor the three edges `s(x, y)`, `s(x, z)`, `s(y, z)` of `P` with `(cxy, cxz, cyz)`. -/
noncomputable def recolorFace {n d : ℕ} (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d)
    {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (cxy cxz cyz : Fin d) :
    EdgePartition (⊤ : SimpleGraph (Fin n)) d :=
  ofEdgeLabeling fun e ↦ if e = ⟨s(x, y), hxy⟩ then cxy else if e = ⟨s(x, z), hxz⟩ then cxz
    else if e = ⟨s(y, z), hyz⟩ then cyz else P.toEdgeLabeling e
theorem recolorFace_def {n d : ℕ} (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (cxy cxz cyz : Fin d) :
    P.recolorFace hxy hyz hxz cxy cxz cyz = ofEdgeLabeling fun e ↦
      if e = ⟨s(x, y), hxy⟩ then cxy else if e = ⟨s(x, z), hxz⟩ then cxz
      else if e = ⟨s(y, z), hyz⟩ then cyz else P.toEdgeLabeling e := by rfl
private lemma recolorFace_apply {n d : ℕ} (P : EdgePart n d) {x y z : Fin n} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) (cxy cxz cyz : Fin d) (e : TopEdge n) :
    (P.recolorFace hxy hyz hxz cxy cxz cyz).toEdgeLabeling e =
      if e = ⟨s(x, y), hxy⟩ then cxy else if e = ⟨s(x, z), hxz⟩ then cxz
      else if e = ⟨s(y, z), hyz⟩ then cyz else P.toEdgeLabeling e :=
  congrFun (toEdgeLabeling_ofEdgeLabeling (G := (⊤ : SimpleGraph (Fin n))) (k := d) _) e
@[simp] theorem recolorFace_toEdgeLabeling_xy {n d : ℕ}
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (cxy cxz cyz : Fin d) :
    (P.recolorFace hxy hyz hxz cxy cxz cyz).toEdgeLabeling ⟨s(x, y), hxy⟩ = cxy := by
  rw [recolorFace_apply]; simp
@[simp] theorem recolorFace_toEdgeLabeling_xz {n d : ℕ}
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (cxy cxz cyz : Fin d) :
    (P.recolorFace hxy hyz hxz cxy cxz cyz).toEdgeLabeling ⟨s(x, z), hxz⟩ = cxz := by
  rw [recolorFace_apply]; simp [Subtype.ext_iff, (face_sym2_ne hxy hyz hxz).1.symm]
@[simp] theorem recolorFace_toEdgeLabeling_yz {n d : ℕ}
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (cxy cxz cyz : Fin d) :
    (P.recolorFace hxy hyz hxz cxy cxz cyz).toEdgeLabeling ⟨s(y, z), hyz⟩ = cyz := by
  obtain ⟨_, n13, n23⟩ := face_sym2_ne hxy hyz hxz
  rw [recolorFace_apply]; simp [Subtype.ext_iff, n13.symm, n23.symm]
@[simp] theorem recolorFace_toEdgeLabeling_of_notMem {n d : ℕ}
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (cxy cxz cyz : Fin d) {e : (⊤ : SimpleGraph (Fin n)).edgeSet}
    (he : e.1 ∉ faceSym2Set x y z) :
    (P.recolorFace hxy hyz hxz cxy cxz cyz).toEdgeLabeling e = P.toEdgeLabeling e := by
  rw [mem_faceSym2Set, not_or, not_or] at he
  rw [recolorFace_apply]; simp [Subtype.ext_iff, he.1, he.2.1, he.2.2]
@[simp] theorem recolorFace_self {n d : ℕ} (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d)
    {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    P.recolorFace hxy hyz hxz (P.toEdgeLabeling ⟨s(x, y), hxy⟩)
      (P.toEdgeLabeling ⟨s(x, z), hxz⟩) (P.toEdgeLabeling ⟨s(y, z), hyz⟩) = P := by
  refine ext_toEdgeLabeling fun e ↦ ?_
  by_cases he : e.1 ∈ faceSym2Set x y z
  · rcases mem_faceSym2Set.mp he with h | h | h
    · obtain rfl : e = ⟨s(x, y), hxy⟩ := Subtype.ext h; simp
    · obtain rfl : e = ⟨s(x, z), hxz⟩ := Subtype.ext h; simp
    · obtain rfl : e = ⟨s(y, z), hyz⟩ := Subtype.ext h; simp
  · exact recolorFace_toEdgeLabeling_of_notMem P hxy hyz hxz _ _ _ he
theorem comp_recolorFace {n d : ℕ} (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (cxy cxz cyz c : Fin d) :
    (P.recolorFace hxy hyz hxz cxy cxz cyz).comp c =
      (P.comp c).deleteEdges (faceSym2Set x y z) ⊔
        (if cxy = c then SimpleGraph.edge x y else ⊥) ⊔
        (if cxz = c then SimpleGraph.edge x z else ⊥) ⊔
        (if cyz = c then SimpleGraph.edge y z else ⊥) := by
  ext u v; by_cases huv : u = v; · subst huv; simp
  rw [← mem_edgeSet, ← toEdgeLabeling_eq_iff _ ⟨s(u, v), huv⟩ c, recolorFace_apply]
  have hadj (c' : Fin d) (a b : Fin n) :
      (if c' = c then SimpleGraph.edge a b else ⊥).Adj u v ↔ c' = c ∧ s(a, b) = s(u, v) := by
    split_ifs with h <;> simp [h, adj_edge, huv]
  simp only [SimpleGraph.sup_adj, deleteEdges_adj, hadj, Subtype.ext_iff, or_assoc]
  obtain ⟨n12, n13, n23⟩ := face_sym2_ne hxy hyz hxz
  split_ifs with e1 e2 e3
  · rw [e1, mem_faceSym2Set]; simp [n12.symm, n13.symm]
  · rw [e2, mem_faceSym2Set]; simp [n12, n23.symm]
  · rw [e3, mem_faceSym2Set]; simp [n13, n23]
  · rw [toEdgeLabeling_eq_iff, mem_edgeSet, mem_faceSym2Set]
    simp [e1, e2, e3, Ne.symm e1, Ne.symm e2, Ne.symm e3]
end EdgePartition

private def fin3Vec {α : Type*} (x y z : α) : Fin 3 → α | 0 => x | 1 => y | 2 => z
private lemma fin3_multiset_perm (u0 u1 u2 v0 v1 v2 : Fin 3) :
    ({v0, v1, v2} : Multiset (Fin 3)) = {u0, u1, u2} → ∃ π : Equiv.Perm (Fin 3),
      ∀ k : Fin 3, fin3Vec v0 v1 v2 k = fin3Vec u0 u1 u2 (π.symm k) := by
  revert v2 v1 v0 u2 u1 u0; decide
private lemma multiset_three_eq_iff_perm {α : Type*} (p q : Fin 3 → α) :
    ({q 0, q 1, q 2} : Multiset α) = {p 0, p 1, p 2} ↔
      ∃ π : Equiv.Perm (Fin 3), ∀ k : Fin 3, q k = p (π.symm k) := by
  classical
  refine ⟨fun hm ↦ ?_, fun ⟨π, hq⟩ ↦ ?_⟩
  · let idx (x : α) : Fin 3 := if x = p 0 then 0 else if x = p 1 then 1 else 2
    have hidx {x : α} (hx : x = p 0 ∨ x = p 1 ∨ x = p 2) : p (idx x) = x := by
      dsimp only [idx]; split_ifs with h0 h1
      · exact h0.symm
      · exact h1.symm
      · exact ((hx.resolve_left h0).resolve_left h1).symm
    obtain ⟨π, hπ⟩ := fin3_multiset_perm (idx (p 0)) (idx (p 1)) (idx (p 2)) (idx (q 0))
      (idx (q 1)) (idx (q 2)) (by simpa using congrArg (Multiset.map idx) hm)
    refine ⟨π, fun k ↦ ?_⟩
    have hqk : q k ∈ ({p 0, p 1, p 2} : Multiset α) := by rw [← hm]; fin_cases k <;> simp
    have h1 : fin3Vec (idx (q 0)) (idx (q 1)) (idx (q 2)) k = idx (q k) := by fin_cases k <;> rfl
    have h2 : fin3Vec (idx (p 0)) (idx (p 1)) (idx (p 2)) (π.symm k) = idx (p (π.symm k)) := by
      generalize π.symm k = m; fin_cases m <;> rfl
    exact (hidx (by simpa using hqk)).symm.trans ((congrArg p (h1.symm.trans
      ((hπ k).trans h2))).trans (hidx (by generalize π.symm k = m; fin_cases m <;> simp)))
  · have hbij : (univ.map π.symm.toEmbedding).val.map p = univ.val.map p := by
      rw [Finset.map_univ_equiv]
    rw [Finset.map_val, Multiset.map_map,
      show (univ : Finset (Fin 3)).val = {0, 1, 2} by decide] at hbij
    simpa [Function.comp_def, ← hq] using hbij

private def colorPat {d : ℕ} (p : Fin 3 → Fin d) : Fin 3 → Fin 3 :=
  fin3Vec 0 (if p 1 = p 0 then 0 else 1) (if p 2 = p 0 then 0 else if p 2 = p 1 then 1 else 2)
private lemma colorPat_eq_iff {d : ℕ} (p : Fin 3 → Fin d) (i j : Fin 3) :
    colorPat p i = colorPat p j ↔ p i = p j := by
  fin_cases i <;> fin_cases j <;> simp only [colorPat, fin3Vec] <;> split_ifs <;>
    simp_all <;> tauto
private lemma fin3_two_of_not_uniq (a b i : Fin 3) :
    let p₀ := fin3Vec 0 a b
    ¬ (p₀ 0 = p₀ 1 ∧ p₀ 1 = p₀ 2) → ¬ (∀ k : Fin 3, k ≠ i → p₀ k ≠ p₀ i) →
      ∃ i₀ : Fin 3, ∀ k : Fin 3, p₀ k = p₀ i ↔ k ≠ i₀ := by dsimp only; revert i b a; decide
private lemma exists_partner_perm (a b b0 b1 b2 : Fin 3) :
    let p₀ := fin3Vec 0 a b; let bad := fin3Vec b0 b1 b2
    ¬ (p₀ 0 = p₀ 1 ∧ p₀ 1 = p₀ 2) →
    (∀ i : Fin 3, (∀ k : Fin 3, k ≠ i → p₀ k ≠ p₀ i) → bad i ≠ i) →
    ∃ π₀ : Equiv.Perm (Fin 3), (∃ k : Fin 3, p₀ (π₀.symm k) ≠ p₀ k) ∧
      (∀ i : Fin 3, (∀ k : Fin 3, k ≠ i → p₀ k ≠ p₀ i) → π₀ i ≠ bad i) ∧
      ∀ π : Equiv.Perm (Fin 3), (∃ k : Fin 3, p₀ (π.symm k) ≠ p₀ k) →
        (∀ i : Fin 3, (∀ k : Fin 3, k ≠ i → p₀ k ≠ p₀ i) → π i ≠ bad i) →
        ∀ k : Fin 3, p₀ (π.symm k) = p₀ (π₀.symm k) := by
  dsimp only; revert b2 b1 b0 b a; decide
end FaceRecoloring

section FacePartnerAndInvolution
private lemma card_filter_toEdgeLabeling {n d : ℕ} (R : EdgePart n d) (c : Fin d)
    [Fintype (R.comp c).edgeSet] :
    (Finset.univ.filter fun e : TopEdge n ↦ (R.toEdgeLabeling e).val = c.val).card =
      #(R.comp c).edgeFinset := by
  classical
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]; congr 1; ext e
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_edgeFinset]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (R.toEdgeLabeling_eq_iff a c).mp (Fin.ext ha),
    fun he ↦ ⟨⟨e, edgeSet_mono (R.comp_le c) he⟩,
      congrArg Fin.val ((R.toEdgeLabeling_eq_iff _ c).mpr he), rfl⟩⟩

private lemma comp_card_add_count_of_agree {n d : ℕ} {R S : EdgePart n d} {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (ha : ∀ e : TopEdge n, e.1 ∉ faceSym2Set x y z → R.toEdgeLabeling e = S.toEdgeLabeling e)
    (c : Fin d) [Fintype (R.comp c).edgeSet] [Fintype (S.comp c).edgeSet] :
    #(R.comp c).edgeFinset +
        Multiset.count c (Multiset.map S.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val) =
      #(S.comp c).edgeFinset +
        Multiset.count c (Multiset.map R.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val) := by
  classical
  have hsplit (T : EdgePart n d) [Fintype (T.comp c).edgeSet] : #(T.comp c).edgeFinset =
      Multiset.count c (Multiset.map T.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val) +
        ((faceEdgeFinset hxy hyz hxz)ᶜ.filter fun e ↦ (T.toEdgeLabeling e).val = c.val).card := by
    have hcnt :
        Multiset.count c (Multiset.map T.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val) =
          ((faceEdgeFinset hxy hyz hxz).filter fun e ↦ (T.toEdgeLabeling e).val = c.val).card := by
      change Multiset.count c (Multiset.map (fun e ↦ T.toEdgeLabeling e) _) = _
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.ext.mpr fun a ↦ by
        simp [Multiset.count_filter, Fin.ext_iff, eq_comm])
    rw [← card_filter_toEdgeLabeling T c, hcnt, ← Finset.card_union_of_disjoint
      (disjoint_filter_filter (@disjoint_compl_right _ _ (faceEdgeFinset hxy hyz hxz)))]
    congr 1; ext e; by_cases he : e ∈ faceEdgeFinset hxy hyz hxz <;> simp [he]
  have hFc :
      ((faceEdgeFinset hxy hyz hxz)ᶜ.filter fun e ↦ (R.toEdgeLabeling e).val = c.val).card =
      ((faceEdgeFinset hxy hyz hxz)ᶜ.filter fun e ↦ (S.toEdgeLabeling e).val = c.val).card := by
    congr 1; ext e; simp only [mem_filter, mem_compl, mem_faceEdgeFinset]
    exact and_congr_right fun he ↦ by rw [ha e he]
  rw [hsplit R, hsplit S, hFc]; omega

/-- Two homogeneous cycle-free `d`-partitions of $K_{2d}$ are face partners on `(x, y, z)` if
they agree outside the triangle `{x, y, z}` and differ on at least two of its three edges. -/
def IsFacePartner {d : ℕ} (P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : Prop :=
  (∀ e : (⊤ : SimpleGraph (Fin (2 * d))).edgeSet,
    e.1 ∉ faceSym2Set x y z → Q.1.toEdgeLabeling e = P.1.toEdgeLabeling e) ∧
  2 ≤ ((faceEdgeFinset hxy hyz hxz).filter fun e ↦
    (Q.1.toEdgeLabeling e).val ≠ (P.1.toEdgeLabeling e).val).card
theorem isFacePartner_def {d : ℕ} (P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsFacePartner P Q hxy hyz hxz ↔
      (∀ e : (⊤ : SimpleGraph (Fin (2 * d))).edgeSet,
        e.1 ∉ faceSym2Set x y z → Q.1.toEdgeLabeling e = P.1.toEdgeLabeling e) ∧
      2 ≤ ((faceEdgeFinset hxy hyz hxz).filter fun e ↦
        (Q.1.toEdgeLabeling e).val ≠ (P.1.toEdgeLabeling e).val).card := by rfl
theorem IsFacePartner.symm {d : ℕ} {P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d}
    {x y z : Fin (2 * d)} {hxy : x ≠ y} {hyz : y ≠ z} {hxz : x ≠ z}
    (h : IsFacePartner P Q hxy hyz hxz) : IsFacePartner Q P hxy hyz hxz :=
  ⟨fun e he ↦ (h.1 e he).symm, by convert h.2 using 2; ext e; simp [ne_comm]⟩
theorem IsFacePartner.ne {d : ℕ} {P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d}
    {x y z : Fin (2 * d)} {hxy : x ≠ y} {hyz : y ≠ z} {hxz : x ≠ z}
    (h : IsFacePartner P Q hxy hyz hxz) : Q ≠ P := by rintro rfl; have h2 := h.2; simp at h2
theorem isFacePartner_iff_comp_adj {d : ℕ}
    (P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsFacePartner P Q hxy hyz hxz ↔
      (∀ (c : Fin d) (u v : Fin (2 * d)),
        s(u, v) ∉ faceSym2Set x y z → ((Q.1.comp c).Adj u v ↔ (P.1.comp c).Adj u v)) ∧
      2 ≤ ((faceEdgeFinset hxy hyz hxz).filter fun e ↦
        (Q.1.toEdgeLabeling e).val ≠ (P.1.toEdgeLabeling e).val).card := by
  refine and_congr_left fun _ ↦ ⟨fun h c u v hnot ↦ ?_, fun h ⟨e, hetop⟩ he ↦ ?_⟩
  · by_cases huv : u = v; · subst huv; simp
    rw [← mem_edgeSet, ← Q.1.toEdgeLabeling_eq_iff ⟨s(u, v), huv⟩ c, h ⟨s(u, v), huv⟩ hnot,
      P.1.toEdgeLabeling_eq_iff, mem_edgeSet]
  · induction e using Sym2.inductionOn with
    | hf u v => exact (Q.1.toEdgeLabeling_eq_iff ⟨s(u, v), hetop⟩ _).mpr ((mem_edgeSet _).mpr
        ((h _ u v he).mpr ((mem_edgeSet _).mp (P.1.comp_toEdgeLabeling_mem ⟨s(u, v), hetop⟩))))

theorem color_multiset_eq_of_agree_outside {d : ℕ}
    {P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d} {x y z : Fin (2 * d)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hagree : ∀ e : (⊤ : SimpleGraph (Fin (2 * d))).edgeSet,
      e.1 ∉ faceSym2Set x y z → Q.1.toEdgeLabeling e = P.1.toEdgeLabeling e) :
    Multiset.map Q.1.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val =
      Multiset.map P.1.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val := by
  classical
  ext c; have h := comp_card_add_count_of_agree hxy hyz hxz hagree c
  rw [Q.comp_card_edgeFinset c, P.comp_card_edgeFinset c] at h; omega

theorem ne_iff_isFacePartner_of_agree_outside {d : ℕ}
    {P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d} {x y z : Fin (2 * d)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hagree : ∀ e : (⊤ : SimpleGraph (Fin (2 * d))).edgeSet,
      e.1 ∉ faceSym2Set x y z → Q.1.toEdgeLabeling e = P.1.toEdgeLabeling e) :
    Q ≠ P ↔ IsFacePartner P Q hxy hyz hxz := by
  refine ⟨fun hne ↦ ⟨hagree, ?_⟩, IsFacePartner.ne⟩
  have hm := color_multiset_eq_of_agree_outside hxy hyz hxz hagree; rw [faceEdgeFinset_val] at hm
  change Multiset.map (fun e ↦ Q.1.toEdgeLabeling e) _ =
    Multiset.map (fun e ↦ P.1.toEdgeLabeling e) _ at hm
  have hsum := congrArg (fun m : Multiset (Fin d) ↦ (m.map Fin.val).sum) hm
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] at hsum
  rw [Finset.card_def, Finset.filter_val, faceEdgeFinset_val]
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
  by_contra hlt
  have hsame : Q.1.toEdgeLabeling ⟨s(x, y), hxy⟩ = P.1.toEdgeLabeling ⟨s(x, y), hxy⟩ ∧
      Q.1.toEdgeLabeling ⟨s(x, z), hxz⟩ = P.1.toEdgeLabeling ⟨s(x, z), hxz⟩ ∧
      Q.1.toEdgeLabeling ⟨s(y, z), hyz⟩ = P.1.toEdgeLabeling ⟨s(y, z), hyz⟩ := by
    split_ifs at hlt <;> simp_all [Fin.ext_iff]
  refine hne (Subtype.ext (EdgePartition.ext_toEdgeLabeling fun e ↦ ?_))
  by_cases he : e.1 ∈ faceSym2Set x y z
  · rcases mem_faceSym2Set.mp he with h | h | h
    · obtain rfl : e = ⟨s(x, y), hxy⟩ := Subtype.ext h; exact hsame.1
    · obtain rfl : e = ⟨s(x, z), hxz⟩ := Subtype.ext h; exact hsame.2.1
    · obtain rfl : e = ⟨s(y, z), hyz⟩ := Subtype.ext h; exact hsame.2.2
  · exact hagree e he

private lemma isHomogeneous_recolorFace_of_multiset_eq {d : ℕ} (P : HCFPart d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) {cxy cxz cyz : Fin d}
    (hm : ({cxy, cxz, cyz} : Multiset (Fin d)) =
      {P.1.toEdgeLabeling ⟨s(x, y), hxy⟩, P.1.toEdgeLabeling ⟨s(x, z), hxz⟩,
        P.1.toEdgeLabeling ⟨s(y, z), hyz⟩}) :
    (P.1.recolorFace hxy hyz hxz cxy cxz cyz).IsHomogeneous := by
  classical
  let R := P.1.recolorFace hxy hyz hxz cxy cxz cyz
  have hcard (c : Fin d) : #(R.comp c).edgeFinset = #(P.1.comp c).edgeFinset := by
    have h := comp_card_add_count_of_agree hxy hyz hxz
      (fun e ↦ EdgePartition.recolorFace_toEdgeLabeling_of_notMem P.1 hxy hyz hxz cxy cxz cyz) c
    have hF : Multiset.count c (Multiset.map R.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val) =
        Multiset.count c (Multiset.map P.1.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val) := by
      rw [faceEdgeFinset_val]
      change Multiset.count c (Multiset.map (fun e ↦ R.toEdgeLabeling e) _) =
        Multiset.count c (Multiset.map (fun e ↦ P.1.toEdgeLabeling e) _)
      simpa [R] using congrArg (Multiset.count c) hm
    dsimp only [R] at hF ⊢; omega
  rw [EdgePartition.isHomogeneous_iff_edgeFinset_card]; intro i j; rw [hcard i, hcard j]
  exact EdgePartition.isHomogeneous_iff_edgeFinset_card.mp P.2.1 i j

private lemma not_all_adj_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  let p : G.Walk x x := Walk.cons hxy (Walk.cons hyz (Walk.cons hxz.symm Walk.nil))
  exact hG p ⟨⟨⟨by simp [p, Walk.edges, hxy.ne, hxy.ne.symm, hyz.ne, hxz.symm.ne, hxz.ne]⟩,
    by simp [p]⟩, by simp [p, Walk.support, hxy.ne.symm, hyz.ne, hxz.symm.ne]⟩

private lemma reachable_delete_singleton_or {V : Type*} {T : SimpleGraph V} (hT : T.Connected)
    (u v w : V) :
    (T.deleteEdges {s(u, v)}).Reachable w u ∨ (T.deleteEdges {s(u, v)}).Reachable w v := by
  let H := T.deleteEdges {s(u, v)}
  suffices ∀ (a b : V), T.Walk a b → b = u → H.Reachable a u ∨ H.Reachable a v by
    obtain ⟨p⟩ := hT w u; exact this w u p rfl
  intro a b p; induction p with
  | nil => intro hbu; exact Or.inl (hbu ▸ Reachable.refl _)
  | @cons a' b' _ hab _ ih =>
    intro hcu; by_cases he : s(a', b') = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        [exact Or.inl (ha ▸ Reachable.refl _); exact Or.inr (ha ▸ Reachable.refl _)]
    · exact (ih hcu).imp
        (deleteEdges_adj.mpr ⟨hab, Set.notMem_singleton_iff.mpr he⟩).reachable.trans
        (deleteEdges_adj.mpr ⟨hab, Set.notMem_singleton_iff.mpr he⟩).reachable.trans

private lemma tree_delete_one_edge_reachable {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hadj : T.Adj u v) (hnuw : ¬ T.Adj u w) (hnvw : ¬ T.Adj v w) :
    ¬ (T.deleteEdges (faceSym2Set u v w)).Reachable u v ∧
      (((T.deleteEdges (faceSym2Set u v w)).Reachable u w ∧
          ¬ (T.deleteEdges (faceSym2Set u v w)).Reachable v w) ∨
        ((T.deleteEdges (faceSym2Set u v w)).Reachable v w ∧
          ¬ (T.deleteEdges (faceSym2Set u v w)).Reachable u w)) := by
  have hHeq : T.deleteEdges (faceSym2Set u v w) = T.deleteEdges {s(u, v)} := by
    ext a b; simp only [faceSym2Set, deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]
    refine ⟨fun ⟨h, h1, _, _⟩ ↦ ⟨h, h1⟩, fun ⟨h, h1⟩ ↦ ⟨h, h1, ?_, ?_⟩⟩ <;> intro h'
    · rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hnuw h; exact hnuw h.symm]
    · rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hnvw h; exact hnvw h.symm]
  rw [hHeq]; have hnr := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj)
  refine ⟨hnr, ?_⟩; rcases reachable_delete_singleton_or hT.connected u v w with hr | hr
  · exact Or.inl ⟨hr.symm, fun hvw ↦ hnr (hr.symm.trans hvw.symm)⟩
  · exact Or.inr ⟨hr.symm, fun huw ↦ hnr (huw.trans hr)⟩

private lemma tree_delete_two_edges_not_reachable {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {u v w : V} (hvw : v ≠ w) (hadj_uv : T.Adj u v) (hadj_uw : T.Adj u w) :
    ¬ (T.deleteEdges (faceSym2Set u v w)).Reachable u v ∧
      ¬ (T.deleteEdges (faceSym2Set u v w)).Reachable u w ∧
      ¬ (T.deleteEdges (faceSym2Set u v w)).Reachable v w := by
  have hbr_uv := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT hadj_uv)
  have hbr_uw := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT hadj_uw)
  have hle_uv : T.deleteEdges (faceSym2Set u v w) ≤ T.deleteEdges {s(u, v)} :=
    deleteEdges_anti (by simp [faceSym2Set])
  have hle_uw : T.deleteEdges (faceSym2Set u v w) ≤ T.deleteEdges {s(u, w)} :=
    deleteEdges_anti (by simp [faceSym2Set])
  refine ⟨fun h ↦ hbr_uv (h.mono hle_uv), fun h ↦ hbr_uw (h.mono hle_uw), fun hvw_r ↦ ?_⟩
  have hadj' : (T.deleteEdges {s(u, v)}).Adj u w := deleteEdges_adj.mpr
    ⟨hadj_uw, Set.notMem_singleton_iff.mpr (face_sym2_ne hadj_uv.ne hvw hadj_uw.ne).1.symm⟩
  exact hbr_uv (hadj'.reachable.trans (hvw_r.mono hle_uv).symm)

private lemma isAcyclic_sup_two_edges_of_not_reachable {V : Type*} {H : SimpleGraph V}
    (hH : H.IsAcyclic) {u v w : V}
    (huv : ¬ H.Reachable u v) (huw : ¬ H.Reachable u w) (hvw : ¬ H.Reachable v w) :
    (H ⊔ SimpleGraph.edge u v ⊔ SimpleGraph.edge u w).IsAcyclic := by
  refine (hH.sup_edge_of_not_reachable huv).sup_edge_of_not_reachable fun hr ↦ huw ?_
  suffices ∀ (a b : V), (H ⊔ SimpleGraph.edge u v).Walk a b → b = w → H.Reachable a w by
    obtain ⟨p⟩ := hr; exact this u w p rfl
  intro a b p; induction p with
  | nil => intro hbw; exact hbw ▸ Reachable.refl _
  | @cons a' b' _ hab _ ih =>
    intro hcw; rcases (SimpleGraph.sup_adj _ _ _ _).mp hab with habH | habE
    · exact habH.reachable.trans (ih hcw)
    · rw [SimpleGraph.edge_adj] at habE
      rcases habE.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [exact absurd (ih hcw) hvw; exact absurd (ih hcw) huw]

private def faceEdgeGraph {V : Type*} (x y z : V) : Fin 3 → SimpleGraph V :=
  fin3Vec (SimpleGraph.edge x y) (SimpleGraph.edge x z) (SimpleGraph.edge y z)
private def faceAdj {V : Type*} (G : SimpleGraph V) (x y z : V) : Fin 3 → Prop :=
  fin3Vec (G.Adj x y) (G.Adj x z) (G.Adj y z)
private def faceReachable {V : Type*} (H : SimpleGraph V) (x y z : V) : Fin 3 → Prop :=
  fin3Vec (H.Reachable x y) (H.Reachable x z) (H.Reachable y z)
private lemma fin3_not_iff_of_unique {R : Fin 3 → Prop} {b : Fin 3} (hb : R b)
    (hn : ∀ k : Fin 3, k ≠ b → ¬ R k) (j : Fin 3) : ¬ R j ↔ j ≠ b := ⟨fun h e ↦ h (e ▸ hb), hn j⟩

private lemma isAcyclic_delete_face_sup_one {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (i : Fin 3)
    (hi : faceAdj T x y z i) (hother : ∀ k : Fin 3, k ≠ i → ¬ faceAdj T x y z k) :
    ∃ b : Fin 3, b ≠ i ∧ ∀ j : Fin 3,
      (T.deleteEdges (faceSym2Set x y z) ⊔ faceEdgeGraph x y z j).IsAcyclic ↔ j ≠ b := by
  classical
  let H := T.deleteEdges (faceSym2Set x y z)
  have hH : H.IsAcyclic := hT.isAcyclic.anti (deleteEdges_le _)
  have hiff (j : Fin 3) : (H ⊔ faceEdgeGraph x y z j).IsAcyclic ↔ ¬ faceReachable H x y z j := by
    fin_cases j <;> simp [faceEdgeGraph, faceReachable, fin3Vec,
      SimpleGraph.isAcyclic_sup_fromEdgeSet_iff, hH, hxy, hyz, hxz, H, deleteEdges_adj]
  have mk (b : Fin 3) (hbi : b ≠ i) (hb : faceReachable H x y z b)
      (h0 : 0 ≠ b → ¬ H.Reachable x y) (h1 : 1 ≠ b → ¬ H.Reachable x z)
      (h2 : 2 ≠ b → ¬ H.Reachable y z) :
      ∃ b : Fin 3, b ≠ i ∧ ∀ j, (H ⊔ faceEdgeGraph x y z j).IsAcyclic ↔ j ≠ b :=
    ⟨b, hbi, fun j ↦ (hiff j).trans (fin3_not_iff_of_unique hb
      (fun k hk ↦ by fin_cases k <;> [exact h0 hk; exact h1 hk; exact h2 hk]) j)⟩
  have hp := faceSym2Set_perm x y z
  fin_cases i
  · obtain ⟨r0, ⟨r1, r2⟩ | ⟨r2, r1⟩⟩ := tree_delete_one_edge_reachable hT hi
      (hother 1 (by decide)) (hother 2 (by decide))
    · exact mk 1 (by decide) r1 (fun _ ↦ r0) (fun h ↦ absurd rfl h) (fun _ ↦ r2)
    · exact mk 2 (by decide) r2 (fun _ ↦ r0) (fun _ ↦ r1) (fun h ↦ absurd rfl h)
  · obtain ⟨r1, ⟨r0, r2⟩ | ⟨r2, r0⟩⟩ := tree_delete_one_edge_reachable hT hi
      (hother 0 (by decide)) (fun h ↦ hother 2 (by decide) h.symm)
    · rw [hp.1] at r1 r0 r2
      exact mk 0 (by decide) r0 (fun h ↦ absurd rfl h) (fun _ ↦ r1) (fun _ h ↦ r2 h.symm)
    · rw [hp.1] at r1 r0 r2
      exact mk 2 (by decide) r2.symm (fun _ ↦ r0) (fun _ ↦ r1) (fun h ↦ absurd rfl h)
  · obtain ⟨r2, ⟨r0, r1⟩ | ⟨r1, r0⟩⟩ := tree_delete_one_edge_reachable hT hi
      (fun h ↦ hother 0 (by decide) h.symm) (fun h ↦ hother 1 (by decide) h.symm)
    · rw [hp.2.2.1] at r2 r0 r1
      exact mk 0 (by decide) r0.symm (fun h ↦ absurd rfl h) (fun _ h ↦ r1 h.symm) (fun _ ↦ r2)
    · rw [hp.2.2.1] at r2 r0 r1
      exact mk 1 (by decide) r1.symm (fun _ h ↦ r0 h.symm) (fun h ↦ absurd rfl h) (fun _ ↦ r2)

private lemma isAcyclic_delete_face_sup_two {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (i : Fin 3)
    (hother : ∀ k : Fin 3, k ≠ i → faceAdj T x y z k) (j : Fin 3) :
    (T.deleteEdges (faceSym2Set x y z) ⊔ (if j ≠ 0 then SimpleGraph.edge x y else ⊥) ⊔
      (if j ≠ 1 then SimpleGraph.edge x z else ⊥) ⊔
      (if j ≠ 2 then SimpleGraph.edge y z else ⊥)).IsAcyclic := by
  let H := T.deleteEdges (faceSym2Set x y z)
  have hH : H.IsAcyclic := hT.isAcyclic.anti (deleteEdges_le _)
  have hp := faceSym2Set_perm x y z
  have hnr : ¬ H.Reachable x y ∧ ¬ H.Reachable x z ∧ ¬ H.Reachable y z := by
    fin_cases i
    · have h := tree_delete_two_edges_not_reachable hT.isAcyclic hxy
        (hother 1 (by decide)).symm (hother 2 (by decide)).symm
      rw [hp.2.2.2.1] at h; exact ⟨h.2.2, fun r ↦ h.1 r.symm, fun r ↦ h.2.1 r.symm⟩
    · have h := tree_delete_two_edges_not_reachable hT.isAcyclic hxz
        (hother 0 (by decide)).symm (hother 2 (by decide))
      rw [hp.2.1] at h; exact ⟨fun r ↦ h.1 r.symm, h.2.2, h.2.1⟩
    · exact tree_delete_two_edges_not_reachable hT.isAcyclic hyz
        (hother 0 (by decide)) (hother 1 (by decide))
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ne_eq,
      not_true_eq_false, ↓reduceIte, sup_bot_eq, Fin.reduceEq, not_false_eq_true]
  · rw [SimpleGraph.edge_comm x z, SimpleGraph.edge_comm y z]
    exact isAcyclic_sup_two_edges_of_not_reachable hH
      (fun r ↦ hnr.2.1 r.symm) (fun r ↦ hnr.2.2 r.symm) hnr.1
  · rw [SimpleGraph.edge_comm x y]
    exact isAcyclic_sup_two_edges_of_not_reachable hH (fun r ↦ hnr.1 r.symm) hnr.2.2 hnr.2.1
  · exact isAcyclic_sup_two_edges_of_not_reachable hH hnr.1 hnr.2.1 hnr.2.2

theorem existsUnique_facePartner {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃! Q, IsFacePartner P Q hxy hyz hxz := by
  classical
  let p := fin3Vec (P.1.toEdgeLabeling ⟨s(x, y), hxy⟩) (P.1.toEdgeLabeling ⟨s(x, z), hxz⟩)
    (P.1.toEdgeLabeling ⟨s(y, z), hyz⟩)
  have hadj_iff (i : Fin 3) (c : Fin d) : faceAdj (P.1.comp c) x y z i ↔ p i = c := by
    fin_cases i <;> simp [faceAdj, p, fin3Vec, EdgePartition.toEdgeLabeling_eq_iff, mem_edgeSet]
  have hnotall : ¬ (p 0 = p 1 ∧ p 1 = p 2) := fun ⟨h01, h12⟩ ↦
    not_all_adj_of_isAcyclic ((P.1.isCycleFree_iff).mp P.2.2 (p 0)) ((hadj_iff 0 _).mpr rfl)
      ((hadj_iff 2 _).mpr (h01.trans h12).symm) ((hadj_iff 1 _).mpr h01.symm)
  let mkR (π : Equiv.Perm (Fin 3)) : EdgePart (2 * d) d :=
    P.1.recolorFace hxy hyz hxz (p (π.symm 0)) (p (π.symm 1)) (p (π.symm 2))
  have hmkR_hom (π) : (mkR π).IsHomogeneous := isHomogeneous_recolorFace_of_multiset_eq P hxy hyz
    hxz ((multiset_three_eq_iff_perm p _).mpr ⟨π, fun _ ↦ rfl⟩)
  have hmkR_agree (π) (e : TopEdge (2 * d)) (he : e.1 ∉ faceSym2Set x y z) :
      (mkR π).toEdgeLabeling e = P.1.toEdgeLabeling e :=
    EdgePartition.recolorFace_toEdgeLabeling_of_notMem P.1 hxy hyz hxz _ _ _ he
  have hmkR_eq_P {π : Equiv.Perm (Fin 3)} : mkR π = P.1 ↔ ∀ k, p (π.symm k) = p k :=
    ⟨fun h k ↦ by
      have he (e) := congrArg (fun R : EdgePart (2 * d) d ↦ R.toEdgeLabeling e) h
      fin_cases k <;> [simpa [mkR, p, fin3Vec] using he ⟨s(x, y), hxy⟩;
        simpa [mkR, p, fin3Vec] using he ⟨s(x, z), hxz⟩;
        simpa [mkR, p, fin3Vec] using he ⟨s(y, z), hyz⟩],
     fun h ↦ by dsimp only [mkR]; simp only [h]; exact P.1.recolorFace_self hxy hyz hxz⟩
  have hQ_perm (Q : HCFPart d) (hagree : ∀ e : TopEdge (2 * d),
      e.1 ∉ faceSym2Set x y z → Q.1.toEdgeLabeling e = P.1.toEdgeLabeling e) :
      ∃ π : Equiv.Perm (Fin 3), Q.1 = mkR π := by
    let q := fin3Vec (Q.1.toEdgeLabeling ⟨s(x, y), hxy⟩) (Q.1.toEdgeLabeling ⟨s(x, z), hxz⟩)
      (Q.1.toEdgeLabeling ⟨s(y, z), hyz⟩)
    have hm := color_multiset_eq_of_agree_outside hxy hyz hxz hagree
    rw [faceEdgeFinset_val] at hm
    change Multiset.map (fun e ↦ Q.1.toEdgeLabeling e) _ =
      Multiset.map (fun e ↦ P.1.toEdgeLabeling e) _ at hm
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hm
    obtain ⟨π, hqπ⟩ := (multiset_three_eq_iff_perm p q).mp hm
    refine ⟨π, EdgePartition.ext_toEdgeLabeling fun e ↦ ?_⟩
    by_cases he : e.1 ∈ faceSym2Set x y z
    · rcases mem_faceSym2Set.mp he with h | h | h
      · obtain rfl : e = ⟨s(x, y), hxy⟩ := Subtype.ext h; simpa [mkR, q, fin3Vec] using hqπ 0
      · obtain rfl : e = ⟨s(x, z), hxz⟩ := Subtype.ext h; simpa [mkR, q, fin3Vec] using hqπ 1
      · obtain rfl : e = ⟨s(y, z), hyz⟩ := Subtype.ext h; simpa [mkR, q, fin3Vec] using hqπ 2
    · exact (hagree e he).trans (hmkR_agree π e he).symm
  let p₀ := colorPat p
  have hp₀ (i j : Fin 3) : p₀ i = p₀ j ↔ p i = p j := colorPat_eq_iff p i j
  have hp₀_pat : ¬ (fin3Vec 0 (p₀ 1) (p₀ 2) 0 = fin3Vec 0 (p₀ 1) (p₀ 2) 1 ∧
      fin3Vec 0 (p₀ 1) (p₀ 2) 1 = fin3Vec 0 (p₀ 1) (p₀ 2) 2) := fun ⟨h01, h12⟩ ↦
    hnotall ⟨(hp₀ 0 1).mp h01, (hp₀ 1 2).mp h12⟩
  have hp₀_id (k : Fin 3) : fin3Vec 0 (p₀ 1) (p₀ 2) k = p₀ k := by fin_cases k <;> rfl
  let uniq (i : Fin 3) : Prop := ∀ k : Fin 3, k ≠ i → p₀ k ≠ p₀ i
  have hex_bad (i : Fin 3) : ∃ bi : Fin 3, (uniq i → bi ≠ i) ∧ (uniq i → ∀ j : Fin 3,
      ((P.1.comp (p i)).deleteEdges (faceSym2Set x y z) ⊔ faceEdgeGraph x y z j).IsAcyclic ↔
        j ≠ bi) := by
    by_cases hu : uniq i
    · obtain ⟨bi, hbi, hiff⟩ := isAcyclic_delete_face_sup_one (P.comp_isTree (p i)) hxy hyz hxz i
        ((hadj_iff i _).mpr rfl) fun k hk ↦ mt (hadj_iff k _).mp (mt (hp₀ k i).mpr (hu k hk))
      exact ⟨bi, fun _ ↦ hbi, fun _ ↦ hiff⟩
    · exact ⟨i, fun h ↦ absurd h hu, fun h ↦ absurd h hu⟩
  choose bad hbad_ne hbad_iff using hex_bad
  have hcomp1 {π : Equiv.Perm (Fin 3)} {i : Fin 3} (hu : uniq i) : (mkR π).comp (p i) =
      (P.1.comp (p i)).deleteEdges (faceSym2Set x y z) ⊔ faceEdgeGraph x y z (π i) := by
    have hm (k : Fin 3) : p (π.symm k) = p i ↔ k = π i :=
      ⟨fun h ↦ (Equiv.symm_apply_eq π).mp (not_ne_iff.mp fun hne ↦ hu _ hne ((hp₀ _ _).mpr h)),
       fun h ↦ by rw [h, Equiv.symm_apply_apply]⟩
    rw [EdgePartition.comp_recolorFace]; simp only [hm]
    generalize π i = m; fin_cases m <;> simp [faceEdgeGraph, fin3Vec]
  have hmkR_cf (π : Equiv.Perm (Fin 3)) : (mkR π).IsCycleFree ↔ ∀ i, uniq i → π i ≠ bad i := by
    rw [(mkR π).isCycleFree_iff]; refine ⟨fun hcf i hu ↦ ?_, fun hav c ↦ ?_⟩
    · exact (hbad_iff i hu (π i)).mp (hcomp1 hu ▸ hcf (p i))
    · by_cases hc : ∃ i : Fin 3, p i = c
      · obtain ⟨i, rfl⟩ := hc; by_cases hu : uniq i
        · rw [hcomp1 hu]; exact (hbad_iff i hu (π i)).mpr (hav i hu)
        · obtain ⟨i₀, hi₀⟩ := fin3_two_of_not_uniq (p₀ 1) (p₀ 2) i hp₀_pat
            (fun h ↦ hu fun k hk ↦ by simpa [hp₀_id] using h k hk)
          have hpi (k : Fin 3) : p (π.symm k) = p i ↔ k ≠ π i₀ := by
            rw [← hp₀, ← hp₀_id (π.symm k), ← hp₀_id i, hi₀ (π.symm k), ne_eq,
              Equiv.symm_apply_eq]
          rw [EdgePartition.comp_recolorFace]; simp only [hpi]
          have hacyc := isAcyclic_delete_face_sup_two (P.comp_isTree (p i)) hxy hyz hxz i₀
            (fun k hk ↦ (hadj_iff k _).mpr ((hp₀ k i).mp (by
              rw [← hp₀_id k, ← hp₀_id i]; exact (hi₀ k).mpr hk))) (π i₀)
          generalize π i₀ = m at hacyc ⊢; fin_cases m <;> simpa [ne_comm] using hacyc
      · push Not at hc; rw [EdgePartition.comp_recolorFace]
        simp only [hc, ↓reduceIte, sup_bot_eq]
        exact ((P.1.isCycleFree_iff).mp P.2.2 c).anti (deleteEdges_le _)
  have hbad_vec (i : Fin 3) (hu : ∀ k : Fin 3, k ≠ i → fin3Vec 0 (p₀ 1) (p₀ 2) k ≠
      fin3Vec 0 (p₀ 1) (p₀ 2) i) : fin3Vec (bad 0) (bad 1) (bad 2) i ≠ i := by
    have hu' : uniq i := fun k hk ↦ by simpa [hp₀_id] using hu k hk
    fin_cases i <;> exact hbad_ne _ hu'
  obtain ⟨π₀, hπ₀_ne, hπ₀_av, hπ₀_uniq⟩ := exists_partner_perm (p₀ 1) (p₀ 2) (bad 0) (bad 1)
    (bad 2) hp₀_pat hbad_vec
  have hπ₀_cf : ∀ i, uniq i → π₀ i ≠ bad i := fun i hu ↦ by
    have h := hπ₀_av i fun k hk ↦ by simpa [hp₀_id] using hu k hk
    fin_cases i <;> exact h
  let Q₀ : HCFPart d := ⟨mkR π₀, hmkR_hom π₀, (hmkR_cf π₀).mpr hπ₀_cf⟩
  have hQ₀_ne : Q₀ ≠ P := fun hEq ↦ by
    obtain ⟨k, hk⟩ := hπ₀_ne; exact hk (by
      simp only [hp₀_id]; exact (hp₀ _ _).mpr (hmkR_eq_P.mp (congrArg Subtype.val hEq) k))
  refine ⟨Q₀, (ne_iff_isFacePartner_of_agree_outside hxy hyz hxz (hmkR_agree π₀)).mp hQ₀_ne,
    fun Q hQ ↦ ?_⟩
  obtain ⟨π, hQmk⟩ := hQ_perm Q hQ.1
  have hπ_ne : ∃ k, fin3Vec 0 (p₀ 1) (p₀ 2) (π.symm k) ≠ fin3Vec 0 (p₀ 1) (p₀ 2) k := by
    by_contra hall; push Not at hall
    exact hQ.ne (Subtype.ext (hQmk.trans (hmkR_eq_P.mpr fun k ↦ (hp₀ _ _).mp (by
      simpa [hp₀_id] using hall k))))
  have hπ_av (i : Fin 3) (hu : ∀ k : Fin 3, k ≠ i → fin3Vec 0 (p₀ 1) (p₀ 2) k ≠
      fin3Vec 0 (p₀ 1) (p₀ 2) i) : π i ≠ fin3Vec (bad 0) (bad 1) (bad 2) i := by
    have h := (hmkR_cf π).mp (hQmk ▸ Q.2.2) i fun k hk ↦ by simpa [hp₀_id] using hu k hk
    fin_cases i <;> exact h
  have hpeq (k : Fin 3) : p (π.symm k) = p (π₀.symm k) :=
    (hp₀ _ _).mp (by simpa [hp₀_id] using hπ₀_uniq π hπ_ne hπ_av k)
  apply Subtype.ext; rw [hQmk]; dsimp only [Q₀, mkR]; simp only [hpeq]

/-- The unique face-partner partition $P^{(x, y, z)}$ of `P` on the triangle `(x, y, z)`. -/
noncomputable def faceInvolution {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d :=
  (existsUnique_facePartner P hxy hyz hxz).choose
theorem faceInvolution_spec {d : ℕ} (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsFacePartner P (faceInvolution P hxy hyz hxz) hxy hyz hxz :=
  (existsUnique_facePartner P hxy hyz hxz).choose_spec.1
theorem faceInvolution_eq_iff {d : ℕ}
    (P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    faceInvolution P hxy hyz hxz = Q ↔ IsFacePartner P Q hxy hyz hxz :=
  ⟨fun h ↦ h ▸ faceInvolution_spec P hxy hyz hxz,
   fun h ↦ ((existsUnique_facePartner P hxy hyz hxz).choose_spec.2 Q h).symm⟩
theorem faceInvolution_ne_self {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    faceInvolution P hxy hyz hxz ≠ P :=
  (faceInvolution_spec P hxy hyz hxz).ne
theorem faceInvolution_color_multiset_eq {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Multiset.map (faceInvolution P hxy hyz hxz).1.toEdgeLabeling
        (faceEdgeFinset hxy hyz hxz).val =
      Multiset.map P.1.toEdgeLabeling (faceEdgeFinset hxy hyz hxz).val :=
  color_multiset_eq_of_agree_outside hxy hyz hxz (faceInvolution_spec P hxy hyz hxz).1
@[simp] theorem faceInvolution_involutive {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    faceInvolution (faceInvolution P hxy hyz hxz) hxy hyz hxz = P :=
  (faceInvolution_eq_iff _ P hxy hyz hxz).mpr (faceInvolution_spec P hxy hyz hxz).symm

theorem eq_or_eq_faceInvolution_of_agree_outside {d : ℕ}
    {P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d} {x y z : Fin (2 * d)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hagree : ∀ e : (⊤ : SimpleGraph (Fin (2 * d))).edgeSet,
      e.1 ∉ faceSym2Set x y z → Q.1.toEdgeLabeling e = P.1.toEdgeLabeling e) :
    Q = P ∨ Q = faceInvolution P hxy hyz hxz :=
  (eq_or_ne Q P).imp_right fun hQP ↦ ((faceInvolution_eq_iff P Q hxy hyz hxz).mpr
    ((ne_iff_isFacePartner_of_agree_outside hxy hyz hxz hagree).mp hQP)).symm

theorem faceInvolution_congr_set {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x₁ y₁ z₁ x₂ y₂ z₂ : Fin (2 * d)} (hxy₁ : x₁ ≠ y₁) (hyz₁ : y₁ ≠ z₁) (hxz₁ : x₁ ≠ z₁)
    (hxy₂ : x₂ ≠ y₂) (hyz₂ : y₂ ≠ z₂) (hxz₂ : x₂ ≠ z₂)
    (hset : faceSym2Set x₁ y₁ z₁ = faceSym2Set x₂ y₂ z₂) :
    faceInvolution P hxy₁ hyz₁ hxz₁ = faceInvolution P hxy₂ hyz₂ hxz₂ :=
  (faceInvolution_eq_iff _ _ hxy₁ hyz₁ hxz₁).mpr <|
    (ne_iff_isFacePartner_of_agree_outside hxy₁ hyz₁ hxz₁
      fun e he ↦ (faceInvolution_spec P hxy₂ hyz₂ hxz₂).1 e (hset ▸ he)).mp
      (faceInvolution_ne_self P hxy₂ hyz₂ hxz₂)

private lemma prod_smul_toEdgeLabeling {d : ℕ}
    (g : Equiv.Perm (Fin (2 * d)) × Equiv.Perm (Fin d)) (P : HCFPart d)
    {u v : Fin (2 * d)} (huv : u ≠ v) :
    (g • P).1.toEdgeLabeling ⟨s(u, v), huv⟩ =
      g.2 (P.1.toEdgeLabeling ⟨s(g.1.symm u, g.1.symm v), g.1.symm.injective.ne huv⟩) := by
  rw [homCycleFree_prod_smul_val, prod_smul_def, EdgePartition.permColor_toEdgeLabeling,
    EdgePartition.permVertexTop_toEdgeLabeling]; congr 2

theorem smul_faceInvolution {d : ℕ} (g : Equiv.Perm (Fin (2 * d)) × Equiv.Perm (Fin d))
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    g • faceInvolution P hxy hyz hxz =
      faceInvolution (g • P) (g.1.injective.ne hxy) (g.1.injective.ne hyz)
        (g.1.injective.ne hxz) := by
  symm; rw [faceInvolution_eq_iff]
  refine (ne_iff_isFacePartner_of_agree_outside (g.1.injective.ne hxy) (g.1.injective.ne hyz)
    (g.1.injective.ne hxz) fun ⟨e, hetop⟩ he ↦ ?_).mp
    (fun h ↦ faceInvolution_ne_self P hxy hyz hxz (MulAction.injective g h))
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [prod_smul_toEdgeLabeling _ _ hetop, prod_smul_toEdgeLabeling _ _ hetop]
    refine congrArg g.2 ((faceInvolution_spec P hxy hyz hxz).1 _ fun hmem ↦ he ?_)
    have hmap (a b : Fin (2 * d)) : s(g.1.symm u, g.1.symm v) = s(a, b) ↔
        s(u, v) = s(g.1 a, g.1 b) := by simp only [Sym2.eq_iff, Equiv.symm_apply_eq]
    simpa [mem_faceSym2Set, hmap] using hmem

/-- Permutation of homogeneous cycle-free `d`-partitions of $K_{2d}$ induced by `(x, y, z)`. -/
noncomputable def faceInvolutionPerm {d : ℕ} {x y z : Fin (2 * d)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Equiv.Perm (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) where
  toFun P := faceInvolution P hxy hyz hxz
  invFun P := faceInvolution P hxy hyz hxz
  left_inv P := faceInvolution_involutive P hxy hyz hxz
  right_inv P := faceInvolution_involutive P hxy hyz hxz
@[simp] theorem faceInvolutionPerm_apply {d : ℕ} {x y z : Fin (2 * d)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) :
    faceInvolutionPerm hxy hyz hxz P = faceInvolution P hxy hyz hxz := by rfl
@[simp] theorem faceInvolutionPerm_mul_self {d : ℕ} {x y z : Fin (2 * d)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    faceInvolutionPerm hxy hyz hxz * faceInvolutionPerm hxy hyz hxz = 1 :=
  Equiv.ext fun P ↦ faceInvolution_involutive P hxy hyz hxz

private lemma exists_lt_lt_eq_faceSym2Set {V : Type*} [LinearOrder V] {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ a b c : V, a < b ∧ b < c ∧ faceSym2Set x y z = faceSym2Set a b c := by
  have hp := faceSym2Set_perm x y z
  rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;> rcases lt_or_gt_of_ne hyz with hyz' | hzy'
  · exact ⟨x, y, z, hxy', hyz', rfl⟩
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      [exact ⟨x, z, y, hxz', hzy', hp.1.symm⟩; exact ⟨z, x, y, hzx', hxy', hp.2.2.2.1.symm⟩]
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      [exact ⟨y, x, z, hyx', hxz', hp.2.1.symm⟩; exact ⟨y, z, x, hyz', hzx', hp.2.2.1.symm⟩]
  · exact ⟨z, y, x, hzy', hyx', hp.2.2.2.2.symm⟩

/-- Subgroup $G^{h,cf}_d$ generated by all ordered triangle face involutions `x < y < z`. -/
noncomputable def faceInvolutionGroup (d : ℕ) :
    Subgroup (Equiv.Perm (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)) :=
  Subgroup.closure {π | ∃ (x y z : Fin (2 * d)) (hxy : x < y) (hyz : y < z),
    π = faceInvolutionPerm hxy.ne hyz.ne (hxy.trans hyz).ne}
theorem faceInvolutionGroup_def (d : ℕ) :
    faceInvolutionGroup d = Subgroup.closure
      {π | ∃ (x y z : Fin (2 * d)) (hxy : x < y) (hyz : y < z),
        π = faceInvolutionPerm hxy.ne hyz.ne (hxy.trans hyz).ne} := by rfl
theorem faceInvolutionPerm_mem_faceInvolutionGroup {d : ℕ} {x y z : Fin (2 * d)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    faceInvolutionPerm hxy hyz hxz ∈ faceInvolutionGroup d := by
  obtain ⟨a, b, c, hab, hbc, hset⟩ := exists_lt_lt_eq_faceSym2Set hxy hyz hxz
  have hcongr : faceInvolutionPerm hxy hyz hxz =
      faceInvolutionPerm hab.ne hbc.ne (hab.trans hbc).ne :=
    Equiv.ext fun P ↦ faceInvolution_congr_set P hxy hyz hxz hab.ne hbc.ne (hab.trans hbc).ne hset
  exact hcongr ▸ Subgroup.subset_closure ⟨a, b, c, hab, hbc, rfl⟩
end FacePartnerAndInvolution

section FourVertices

/-- The explicit 4-element stabilizer of `distinguishedPartition 2` in $S_4 \times S_2$. -/
def distinguishedStabilizerFourFinset : Finset (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)) :=
  {(1, 1), (Equiv.swap 0 1 * Equiv.swap 2 3, 1),
   (Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2, Equiv.swap 0 1),
   (Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3, Equiv.swap 0 1)}

theorem mem_stabilizer_distinguishedPartition_two_iff
    (g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)) :
    g ∈ MulAction.stabilizer (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2))
      (distinguishedPartition 2) ↔ g ∈ distinguishedStabilizerFourFinset := by
  have hsmul : g • distinguishedPartition 2 = distinguishedPartition 2 ↔
      ∀ u v : Fin 4, u ≠ v → g.2 (distinguishedColor (d := 2) (g.1.symm u) (g.1.symm v)) =
        distinguishedColor (d := 2) u v :=
    ⟨fun h u v huv ↦ by
      have he := congrArg
        (fun R : HomCycleFreePartition _ _ ↦ R.1.toEdgeLabeling ⟨s(u, v), huv⟩) h
      rwa [prod_smul_toEdgeLabeling (d := 2) g _ huv,
        distinguishedPartition_toEdgeLabeling (d := 2) (g.1.symm.injective.ne huv),
        distinguishedPartition_toEdgeLabeling (d := 2) huv] at he,
     fun h ↦ Subtype.ext (EdgePartition.ext_toEdgeLabeling fun ⟨e, he⟩ ↦ by
      induction e using Sym2.inductionOn with
      | hf u v =>
        change (g • distinguishedPartition 2).1.toEdgeLabeling ⟨s(u, v), he⟩ = _
        rw [prod_smul_toEdgeLabeling (d := 2) g _ he,
          distinguishedPartition_toEdgeLabeling (d := 2) (g.1.symm.injective.ne he),
          distinguishedPartition_toEdgeLabeling (d := 2) he]; exact h u v he)⟩
  rw [MulAction.mem_stabilizer_iff, hsmul]; clear hsmul
  simp only [distinguishedColor_def]; revert g; decide

theorem card_stabilizer_distinguishedPartition_two :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2))
      (distinguishedPartition 2)) = 4 := by
  classical
  rw [Fintype.card_subtype]
  have hfilt : univ.filter (fun g : G42 ↦
      g ∈ MulAction.stabilizer G42 (distinguishedPartition 2)) =
      distinguishedStabilizerFourFinset := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_stabilizer_distinguishedPartition_two_iff]
  rw [hfilt]; decide

theorem sign_mul_sign_eq_one_of_mem_stabilizer_distinguishedPartition_two
    {g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)}
    (hg : g ∈ MulAction.stabilizer (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2))
      (distinguishedPartition 2)) :
    Equiv.Perm.sign g.1 * Equiv.Perm.sign g.2 = 1 := by
  rw [mem_stabilizer_distinguishedPartition_two_iff] at hg; revert hg g; decide

private def k4EdgeAt : Fin 6 → TopEdge 4
  | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 2), by decide⟩ | 2 => ⟨s(0, 3), by decide⟩
  | 3 => ⟨s(1, 2), by decide⟩ | 4 => ⟨s(1, 3), by decide⟩ | 5 => ⟨s(2, 3), by decide⟩
private lemma k4EdgeAt_bijective : Function.Bijective k4EdgeAt := by
  refine (Fintype.bijective_iff_injective_and_card k4EdgeAt).mpr ⟨by decide, ?_⟩
  rw [Fintype.card_fin, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]; decide
private def isValidK4Code (f : Fin 6 → Fin 2) : Bool :=
  ((f 0).val + (f 1).val + (f 2).val + (f 3).val + (f 4).val + (f 5).val == 3) &&
    !(f 0 == f 1 && f 1 == f 3) && !(f 0 == f 2 && f 2 == f 4) &&
    !(f 1 == f 2 && f 2 == f 5) && !(f 3 == f 4 && f 4 == f 5)
private lemma sum_fin6_fin2_eq_card (f : Fin 6 → Fin 2) :
    (f 0).val + (f 1).val + (f 2).val + (f 3).val + (f 4).val + (f 5).val =
      #{i : Fin 6 | f i = 1} := by revert f; decide

private lemma isValidK4Code_of_partition (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) :
    isValidK4Code (fun i ↦ P.1.toEdgeLabeling (k4EdgeAt i)) = true := by
  have hnot {i₁ i₂ i₃ : Fin 6} {x y z : Fin 4} (e1 : (k4EdgeAt i₁).1 = s(x, y))
      (e2 : (k4EdgeAt i₂).1 = s(x, z)) (e3 : (k4EdgeAt i₃).1 = s(y, z)) :
      (P.1.toEdgeLabeling (k4EdgeAt i₁) == P.1.toEdgeLabeling (k4EdgeAt i₂) &&
        P.1.toEdgeLabeling (k4EdgeAt i₂) == P.1.toEdgeLabeling (k4EdgeAt i₃)) = false := by
    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    by_contra h; push Not at h; let c := P.1.toEdgeLabeling (k4EdgeAt i₁)
    exact not_all_adj_of_isAcyclic ((P.1.isCycleFree_iff).mp P.2.2 c)
      ((mem_edgeSet _).mp (e1 ▸ (P.1.toEdgeLabeling_eq_iff _ c).mp rfl))
      ((mem_edgeSet _).mp (e3 ▸ (P.1.toEdgeLabeling_eq_iff _ c).mp (h.1.trans h.2).symm))
      ((mem_edgeSet _).mp (e2 ▸ (P.1.toEdgeLabeling_eq_iff _ c).mp h.1.symm))
  have hcard : #{i : Fin 6 | P.1.toEdgeLabeling (k4EdgeAt i) = 1} = 3 := by
    classical
    have hc1 : #(P.1.comp 1).edgeFinset = 3 := P.comp_card_edgeFinset (d := 2) 1
    rw [← hc1, ← card_filter_toEdgeLabeling P.1 1]
    refine Finset.card_bij (fun i _ ↦ k4EdgeAt i) (fun _ h ↦ mem_filter.mpr
      ⟨mem_univ _, congrArg Fin.val (mem_filter.mp h).2⟩) (fun _ _ _ _ h ↦ k4EdgeAt_bijective.1 h)
      fun e he ↦ ?_
    obtain ⟨i, rfl⟩ := k4EdgeAt_bijective.2 e
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, Fin.ext (mem_filter.mp he).2⟩, rfl⟩
  have hsum := (sum_fin6_fin2_eq_card fun i ↦ P.1.toEdgeLabeling (k4EdgeAt i)).trans hcard
  simp [isValidK4Code, hsum, hnot (i₁ := 0) (i₂ := 1) (i₃ := 3) rfl rfl rfl,
    hnot (i₁ := 0) (i₂ := 2) (i₃ := 4) rfl rfl rfl,
    hnot (i₁ := 1) (i₂ := 2) (i₃ := 5) rfl rfl rfl,
    hnot (i₁ := 3) (i₂ := 4) (i₃ := 5) rfl rfl rfl]

private lemma natCard_orbit_p0Four : Nat.card (MulAction.orbit G42 p0Four) = 12 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G42 p0Four
  rw [card_stabilizer_distinguishedPartition_two, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    show Nat.factorial 4 * Nat.factorial 2 = 48 by decide] at horb; omega

theorem card_homCycleFreePartition_four :
    Fintype.card (HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) = 12 := by
  let emb : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2 →
      {f : Fin 6 → Fin 2 // isValidK4Code f = true} :=
    fun P ↦ ⟨fun i ↦ P.1.toEdgeLabeling (k4EdgeAt i), isValidK4Code_of_partition P⟩
  have hinj : Function.Injective emb := fun P Q hPQ ↦
    Subtype.ext <| EdgePartition.ext_toEdgeLabeling fun e ↦ by
      obtain ⟨i, rfl⟩ := k4EdgeAt_bijective.2 e; exact congrFun (congrArg Subtype.val hPQ) i
  have hcard12 : #{f : Fin 6 → Fin 2 | isValidK4Code f = true} = 12 := by decide
  have hle : Fintype.card (HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) ≤ 12 :=
    (Fintype.card_le_of_injective emb hinj).trans ((Fintype.card_subtype _).trans hcard12).le
  have hge : 12 ≤ Fintype.card (HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) := by
    classical
    rw [← natCard_orbit_p0Four, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact le_antisymm hle hge

/-- Pretransitivity of $S_4 \times S_2$ on homogeneous cycle-free `2`-partitions of $K_4$. -/
instance isPretransitive_prod_homCycleFreePartition_four :
    MulAction.IsPretransitive (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2))
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) := by
  classical
  rw [MulAction.isPretransitive_iff_orbit_eq_univ p0Four]
  have hc : #(MulAction.orbit G42 p0Four).toFinset = 12 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, natCard_orbit_p0Four]
  have hfin := Finset.eq_univ_of_card _ (hc.trans card_homCycleFreePartition_four.symm)
  ext P; simpa using congrArg (P ∈ ·) hfin

private def k4Tri : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 2) | 1 => (0, 1, 3) | 2 => (0, 2, 3) | 3 => (1, 2, 3)
private def k4Swap : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 1 2 | 1 => Equiv.swap 0 3 | 2 => Equiv.swap 0 2 | 3 => Equiv.swap 1 3
private lemma k4Tri_lt (t : Fin 4) :
    (k4Tri t).1 < (k4Tri t).2.1 ∧ (k4Tri t).2.1 < (k4Tri t).2.2 := by revert t; decide

private lemma p0Four_face_eq (t : Fin 4) :
    faceInvolution (d := 2) p0Four (k4Tri_lt t).1.ne (k4Tri_lt t).2.ne
      ((k4Tri_lt t).1.trans (k4Tri_lt t).2).ne =
        ((k4Swap t, (1 : Equiv.Perm (Fin 2))) : G42) • p0Four := by
  have hn : ((k4Swap t, 1) : G42) ∉ distinguishedStabilizerFourFinset := by revert t; decide
  have ha : ∀ u v : Fin 4, u ≠ v →
      s(u, v) ∉ faceSym2Set (k4Tri t).1 (k4Tri t).2.1 (k4Tri t).2.2 →
      distinguishedColor (d := 2) ((k4Swap t).symm u) ((k4Swap t).symm v) =
        distinguishedColor (d := 2) u v := by
    simp only [mem_faceSym2Set, distinguishedColor_def]; revert t; decide
  rw [faceInvolution_eq_iff (d := 2)]
  refine (ne_iff_isFacePartner_of_agree_outside (d := 2) _ _ _ fun ⟨e, he⟩ hnot ↦ ?_).mp
    fun hEq ↦ hn ((mem_stabilizer_distinguishedPartition_two_iff (k4Swap t, 1)).mp hEq)
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [prod_smul_toEdgeLabeling (d := 2) (k4Swap t, 1) p0Four he,
      distinguishedPartition_toEdgeLabeling (d := 2) ((k4Swap t).symm.injective.ne he),
      distinguishedPartition_toEdgeLabeling (d := 2) he]; exact ha u v he hnot

private lemma exists_odd_smul_faceInvolution_distinguished
    {x y z : Fin 4} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = -1 ∧
      faceInvolution (d := 2) p0Four hxy hyz hxz = (σ, (1 : Equiv.Perm (Fin 2))) • p0Four := by
  obtain ⟨a, b, c, hab, hbc, hset⟩ := exists_lt_lt_eq_faceSym2Set hxy hyz hxz
  have ht : ∀ a b c : Fin 4, a < b → b < c → ∃ t : Fin 4, k4Tri t = (a, b, c) := by decide
  obtain ⟨t, ht⟩ := ht a b c hab hbc
  have hset' : faceSym2Set x y z = faceSym2Set (k4Tri t).1 (k4Tri t).2.1 (k4Tri t).2.2 := by
    rw [hset, ht]
  rw [faceInvolution_congr_set (d := 2) p0Four hxy hyz hxz (k4Tri_lt t).1.ne (k4Tri_lt t).2.ne
    ((k4Tri_lt t).1.trans (k4Tri_lt t).2).ne hset']
  exact ⟨k4Swap t, (by decide : ∀ s : Fin 4, Equiv.Perm.sign (k4Swap s) = -1) t, p0Four_face_eq t⟩

/-- Pretransitivity of $G^{h,cf}_2$ on homogeneous cycle-free `2`-partitions of $K_4$. -/
instance isPretransitive_faceInvolutionGroup_two :
    MulAction.IsPretransitive (faceInvolutionGroup 2)
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) := by
  rw [MulAction.isPretransitive_iff_orbit_eq_univ p0Four]
  ext P; simp only [Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G42 p0Four P
  let O := MulAction.orbit (faceInvolutionGroup 2) p0Four
  let gen : Option (Fin 4) → Equiv.Perm (Fin 4) | none => 1 | some t => k4Swap t
  have hgen (k : Option (Fin 4)) {h : G42} (hh : h • p0Four ∈ O) :
      (h * (gen k, 1)) • p0Four ∈ O := by
    cases k with
    | none => rw [show ((gen none, 1) : G42) = 1 from rfl, mul_one]; exact hh
    | some t =>
      rw [mul_smul, show ((gen (some t), 1) : G42) • p0Four = _ from (p0Four_face_eq t).symm,
        smul_faceInvolution (d := 2)]
      obtain ⟨γ, hγ⟩ := hh; rw [← hγ]
      exact ⟨⟨faceInvolutionPerm (d := 2) _ _ _, faceInvolutionPerm_mem_faceInvolutionGroup _ _ _⟩
        * γ, mul_smul _ _ _⟩
  have hcoset : ∀ g : G42, ∃ i₁ i₂ i₃ : Option (Fin 4),
      g⁻¹ * (gen i₁ * gen i₂ * gen i₃, 1) ∈ distinguishedStabilizerFourFinset := by decide
  obtain ⟨i₁, i₂, i₃, hmem⟩ := hcoset g
  have hm : (1 : G42) * (gen i₁, 1) * (gen i₂, 1) * (gen i₃, 1) =
      g * (g⁻¹ * (gen i₁ * gen i₂ * gen i₃, 1)) := by ext <;> simp [mul_assoc]
  rw [show g • p0Four = ((1 : G42) * (gen i₁, 1) * (gen i₂, 1) * (gen i₃, 1)) • p0Four by
    rw [hm, mul_smul, (mem_stabilizer_distinguishedPartition_two_iff _).mpr hmem]]
  exact hgen i₃ (hgen i₂ (hgen i₁ (by rw [one_smul]; exact MulAction.mem_orbit_self p0Four)))

private def prodSign (g : G42) : ℤ := (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ)
private lemma prodSign_mul (g h : G42) : prodSign (g * h) = prodSign g * prodSign h := by
  simp only [prodSign, Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- Sign map $\varepsilon^{S^2}_2 : \mathcal{P}^{h,cf}_2(K_4) \to \mathbb{Z}$ taking values in
`{1, -1}` via `(g • P₀) ↦ sign(g.1) * sign(g.2)`. -/
noncomputable def epsilonS2Two (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) : ℤ :=
  prodSign (MulAction.exists_smul_eq G42 p0Four P).choose

theorem epsilonS2Two_smul_distinguishedPartition
    (g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)) :
    epsilonS2Two (g • distinguishedPartition 2) =
      (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ) := by
  dsimp only [epsilonS2Two]; change prodSign _ = prodSign g
  set g₀ := (MulAction.exists_smul_eq G42 p0Four (g • distinguishedPartition 2)).choose
  have hg₀ : g₀ • p0Four = g • p0Four :=
    (MulAction.exists_smul_eq G42 p0Four (g • distinguishedPartition 2)).choose_spec
  have hmem : g⁻¹ * g₀ ∈ MulAction.stabilizer G42 (distinguishedPartition 2) := by
    rw [MulAction.mem_stabilizer_iff]; change (g⁻¹ * g₀) • p0Four = p0Four
    rw [mul_smul, hg₀, inv_smul_smul]
  have hs : prodSign (g⁻¹ * g₀) = 1 := by
    rw [prodSign, ← Units.val_mul,
      sign_mul_sign_eq_one_of_mem_stabilizer_distinguishedPartition_two hmem, Units.val_one]
  have h1 := prodSign_mul g (g⁻¹ * g₀); rw [mul_inv_cancel_left, hs, mul_one] at h1; exact h1

theorem epsilonS2Two_smul (g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2))
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) :
    epsilonS2Two (g • P) =
      (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ) * epsilonS2Two P := by
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G42 p0Four P
  rw [← mul_smul]; change epsilonS2Two ((g * h) • distinguishedPartition 2) =
    prodSign g * epsilonS2Two (h • distinguishedPartition 2)
  rw [epsilonS2Two_smul_distinguishedPartition, epsilonS2Two_smul_distinguishedPartition]
  exact prodSign_mul g h

@[simp] theorem epsilonS2Two_distinguishedPartition :
    epsilonS2Two (distinguishedPartition 2) = 1 := by
  simpa using epsilonS2Two_smul_distinguishedPartition 1

theorem epsilonS2Two_eq_one_or_neg_one (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) :
    epsilonS2Two P = 1 ∨ epsilonS2Two P = -1 := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G42 p0Four P
  change epsilonS2Two (g • distinguishedPartition 2) = 1 ∨
    epsilonS2Two (g • distinguishedPartition 2) = -1
  rw [epsilonS2Two_smul_distinguishedPartition, ← Units.val_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g.1 * Equiv.Perm.sign g.2) with h | h <;> simp [h]

@[simp] theorem epsilonS2Two_faceInvolution
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2)
    {x y z : Fin 4} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    epsilonS2Two (faceInvolution (d := 2) P hxy hyz hxz) = -epsilonS2Two P := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G42 p0Four P
  have hxy' := g.1⁻¹.injective.ne hxy; have hyz' := g.1⁻¹.injective.ne hyz
  have hxz' := g.1⁻¹.injective.ne hxz
  have hcongr : faceInvolution (d := 2) (g • p0Four)
      (g.1.injective.ne hxy') (g.1.injective.ne hyz') (g.1.injective.ne hxz') =
      faceInvolution (d := 2) (g • p0Four) hxy hyz hxz := by
    apply faceInvolution_congr_set (d := 2); simp [faceSym2Set]
  rw [← hcongr, ← smul_faceInvolution (d := 2) g p0Four hxy' hyz' hxz', epsilonS2Two_smul]
  obtain ⟨σ, hσ_sign, hσ_eq⟩ := exists_odd_smul_faceInvolution_distinguished hxy' hyz' hxz'
  rw [hσ_eq]; change _ * epsilonS2Two ((σ, 1) • distinguishedPartition 2) =
    -epsilonS2Two (g • distinguishedPartition 2)
  rw [epsilonS2Two_smul_distinguishedPartition, hσ_sign, epsilonS2Two_smul_distinguishedPartition]
  simp
end FourVertices
end Papers.arxiv_2102_09422
