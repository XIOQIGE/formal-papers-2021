module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2102_07667.HalinGraph
import Mathlib.Tactic.FinCases

/-!
# Concrete Cubic Halin Graph Witnesses

This module constructs concrete finite cubic Halin graph witnesses (`windmillCubicHalinGraph` on
`4` vertices with `1` internal vertex, and `doubleStarCubicHalinGraph` on `6` vertices with `2`
internal vertices) for Jean Paul Zerafa, *"Ban–Linial's Conjecture and treelike snarks"*,
`arXiv:2102.07667`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

/-! ### Section 5: Concrete Base (`K_4` Windmill) and Inductive (`6`-Vertex) Witnesses -/

private lemma isCubic_of_card_darts_eq_three {W : Type u} {E : Type v}
    [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] (M : CombMap W E)
    (hnl : ∀ d, M.src d ≠ M.tgt d)
    (hnp : ∀ d₁ d₂, M.src d₁ = M.src d₂ → M.tgt d₁ = M.tgt d₂ → d₁ = d₂)
    (h3 : ∀ u : W, Fintype.card {d : E // M.src d = u} = 3) :
    M.toSimpleGraph.IsRegularOfDegree 3 := fun u ↦ by
  let hadj (d : {d : E // M.src d = u}) : M.toSimpleGraph.Adj u (M.tgt d.1) :=
    ⟨fun h ↦ hnl d.1 (d.2.trans h), d.1, d.2, rfl⟩
  let f : {d : E // M.src d = u} ≃ {w : W // M.toSimpleGraph.Adj u w} :=
    ⟨fun d ↦ ⟨M.tgt d.1, hadj d⟩, fun w ↦ ⟨w.2.2.choose, w.2.2.choose_spec.1⟩,
     fun d ↦ Subtype.ext (hnp _ _ ((hadj d).2.choose_spec.1.trans d.2.symm)
       (hadj d).2.choose_spec.2),
     fun w ↦ Subtype.ext w.2.2.choose_spec.2⟩
  exact (card_neighborSet_eq_degree (G := M.toSimpleGraph) (v := u)).symm.trans
    ((Fintype.card_congr f.symm).trans (h3 u))

private def finGraphOfBool {n : ℕ} (r : Fin n → Fin n → Bool)
    (hsym : ∀ a b, r a b = true → r b a = true) (hirr : ∀ a, r a a = false) :
    SimpleGraph (Fin n) where
  Adj a b := r a b = true
  symm := ⟨fun a b h ↦ hsym a b h⟩
  loopless := ⟨fun a h ↦ by simp [hirr a] at h⟩

private instance instDecFinGraph {n : ℕ} {r : Fin n → Fin n → Bool}
    {hsym : ∀ a b, r a b = true → r b a = true} {hirr : ∀ a, r a a = false} :
    DecidableRel (finGraphOfBool r hsym hirr).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (r a b = true))

private def finPermAddOne {L : ℕ} [NeZero L] : Equiv.Perm (Fin L) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := by simp
  right_inv i := by simp

private lemma finPermAddOne_sameCycle {L : ℕ} [NeZero L] (i j : Fin L) :
    (finPermAddOne (L := L)).SameCycle i j := by
  have hpow : ∀ k : ℕ, (finPermAddOne (L := L) ^ k) 0 = ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩ := by
    intro k; induction k with
    | zero => exact Fin.ext (Nat.zero_mod L).symm
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      apply Fin.ext; simp [finPermAddOne, Fin.val_add, Nat.add_mod]
  have h0 : ∀ a : Fin L, (finPermAddOne (L := L)).SameCycle 0 a := fun a ↦
    ⟨(a.1 : ℤ), by simpa using (hpow a.1).trans (Fin.ext (Nat.mod_eq_of_lt a.2))⟩
  exact (h0 i).symm.trans (h0 j)

private lemma finGraphOfBool_degree {n : ℕ} (r : Fin n → Fin n → Bool)
    (hsym : ∀ a b, r a b = true → r b a = true) (hirr : ∀ a, r a a = false) (v : Fin n) :
    (finGraphOfBool r hsym hirr).degree v = (Finset.univ.filter fun w ↦ r v w = true).card := by
  rw [← card_neighborSet_eq_degree, Fintype.card_subtype]
  congr 1

private lemma finCombMap_numFaces {n m F ord : ℕ}
    (M : CombMap (Fin n) (Fin m)) (reps : Fin F → Fin m) (faceIdx : Fin m → Fin F)
    (hiso : M.numIsolated = 0)
    (hinv : ∀ d : Fin m, faceIdx (M.φ d) = faceIdx d)
    (hreps : ∀ i : Fin F, faceIdx (reps i) = i)
    (hcov : ∀ d : Fin m, ∃ k : Fin ord, (M.φ^[k.1]) (reps (faceIdx d)) = d) :
    M.numFaces = F := by
  have _ : Finite M.Face := Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype M.Face := Fintype.ofFinite _
  rw [CombMap.numFaces_eq_card_face M hiso]
  have hinv_z : ∀ k : ℤ, ∀ d : Fin m, faceIdx ((M.φ ^ k) d) = faceIdx d := fun k d ↦ by
    have hinv_sym : ∀ a, faceIdx (M.φ⁻¹ a) = faceIdx a := fun a ↦
      (hinv _).symm.trans (congrArg faceIdx (M.φ.apply_symm_apply a))
    induction k with
    | zero => rfl
    | succ k ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hinv, ih]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv_sym, ih]
  let e : Fin F ≃ M.Face := Equiv.ofBijective (fun i ↦ M.faceOf (reps i))
    ⟨fun i j h ↦ by
        obtain ⟨k, hk⟩ := Quotient.exact h
        exact (hreps i).symm.trans
          ((hinv_z k _).symm.trans ((congrArg faceIdx hk).trans (hreps j))),
     fun c ↦ by
        obtain ⟨d, rfl⟩ := Quotient.exists_rep c
        obtain ⟨k, hk⟩ := hcov d
        refine ⟨faceIdx d, Quotient.sound ⟨(k.1 : ℤ), ?_⟩⟩
        simpa [Equiv.Perm.iterate_eq_pow] using hk⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin F)

private def mkFinCombMap {n m : ℕ} (αf σf : Fin m → Fin m) (srcf : Fin m → Fin n)
    (hαl : ∀ d, αf (αf d) = d) (hαn : ∀ d, αf d ≠ d)
    (hσinv : ∀ d, σf (σf (σf d)) = d) (hsσ : ∀ d, srcf (σf d) = srcf d)
    (hσt : ∀ d₁ d₂, srcf d₁ = srcf d₂ → d₂ = d₁ ∨ d₂ = σf d₁ ∨ d₂ = σf (σf d₁)) :
    CombMap (Fin n) (Fin m) where
  α := ⟨αf, αf, hαl, hαl⟩
  α_invol := hαl
  α_ne := hαn
  σ := ⟨σf, fun d ↦ σf (σf d), hσinv, hσinv⟩
  src := srcf
  src_σ := hsσ
  σ_trans d₁ d₂ hs := by
    rcases hσt d₁ d₂ hs with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private def mkFinCubicHalin {n m F L ord : ℕ} [NeZero n] [NeZero L]
    (M : CombMap (Fin n) (Fin m))
    (treeR circR : Fin n → Fin n → Bool)
    (htSym : ∀ a b, treeR a b = true → treeR b a = true)
    (htIrr : ∀ a, treeR a a = false)
    (hcSym : ∀ a b, circR a b = true → circR b a = true)
    (hcIrr : ∀ a, circR a a = false)
    (outerFn : Fin n → Fin m) (outerCycle : Fin L → Fin n)
    (reps : Fin F → Fin m) (faceIdx : Fin m → Fin F)
    (hConn : ∀ v : Fin n, (finGraphOfBool treeR htSym htIrr).Reachable 0 v)
    (hTreeEdges : Fintype.card (finGraphOfBool treeR htSym htIrr).edgeSet + 1 = n)
    (hNoDeg2 : ∀ v : Fin n, (finGraphOfBool treeR htSym htIrr).degree v ≠ 2)
    (hNoLoop : ∀ d, M.src d ≠ M.tgt d)
    (hNoPar : ∀ d₁ d₂, M.src d₁ = M.src d₂ → M.tgt d₁ = M.tgt d₂ → d₁ = d₂)
    (h3 : ∀ v : Fin n, Fintype.card {d : Fin m // M.src d = v} = 3)
    (hDisj : ∀ a b, ¬ (treeR a b = true ∧ circR a b = true))
    (hSup : ∀ a b, (treeR a b = true ∨ circR a b = true) ↔
      (a ≠ b ∧ ∃ d, M.src d = a ∧ M.tgt d = b))
    (hSrcOut : ∀ v, (finGraphOfBool treeR htSym htIrr).degree v = 1 → M.src (outerFn v) = v)
    (hTgtOut : ∀ v, (finGraphOfBool treeR htSym htIrr).degree v = 1 →
      (finGraphOfBool treeR htSym htIrr).degree (M.tgt (outerFn v)) = 1)
    (hStep : ∀ i : Fin L, M.φ (outerFn (outerCycle i)) = outerFn (outerCycle (i + 1)))
    (hLeafBij : ∀ v, (finGraphOfBool treeR htSym htIrr).degree v = 1 ↔ ∃ i, outerCycle i = v)
    (hCirc : ∀ a b, circR a b = true ↔
      ((finGraphOfBool treeR htSym htIrr).degree a = 1 ∧ M.tgt (outerFn a) = b) ∨
      ((finGraphOfBool treeR htSym htIrr).degree b = 1 ∧ M.tgt (outerFn b) = a))
    (hIso : M.numIsolated = 0) (hInv : ∀ d, faceIdx (M.φ d) = faceIdx d)
    (hReps : ∀ i, faceIdx (reps i) = i)
    (hCov : ∀ d, ∃ k : Fin ord, (M.φ^[k.1]) (reps (faceIdx d)) = d)
    (hPlanar : (n : ℤ) - ((M.numEdges : ℕ) : ℤ) + (F : ℤ) = 2) :
    CubicHalinGraph (Fin n) (Fin m) :=
  let T := finGraphOfBool treeR htSym htIrr
  let K := finGraphOfBool circR hcSym hcIrr
  have hT : T.IsTree := (SimpleGraph.isTree_iff_connected_and_card (G := T)).mpr
    ⟨Connected.mk fun u w ↦ (hConn u).symm.trans (hConn w), by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hTreeEdges⟩
  { planeMap := M
    isPlanar := by
      have hC : M.numComps = 1 := M.numComps_eq_one_of_connected <|
        hT.connected.mono fun a b hab ↦ (hSup a b).mp (Or.inl hab)
      have hF := finCombMap_numFaces M reps faceIdx hIso hInv hReps hCov
      rw [CombMap.isPlanar_iff, CombMap.eulerChar_def, hC, hF, Fintype.card_fin]
      exact hPlanar
    noLoop := hNoLoop
    noParallel := hNoPar
    tree := T
    decTreeAdj := instDecFinGraph
    isTree := hT
    no_deg_two := hNoDeg2
    circuit := K
    decCircuitAdj := instDecFinGraph
    disjoint_edges := Set.disjoint_left.mpr fun e ht hc ↦ by
      induction e using Sym2.ind with | _ a b => exact hDisj a b ⟨ht, hc⟩
    sup_eq := by ext a b; exact (hSup a b).trans M.toSimpleGraph_adj.symm
    outerDart := fun x ↦ outerFn x.1
    src_outerDart := fun x ↦ hSrcOut x.1 x.2
    tgt_outerDart_isLeaf := fun x ↦ hTgtOut x.1 x.2
    outer_is_face_orbit := fun x d ↦ by
      obtain ⟨i, hi⟩ := (hLeafBij x.1).mp x.2
      have h1 := sameCycle_iff_exists_of_intertwine M (fun j ↦ outerFn (outerCycle j))
        finPermAddOne finPermAddOne_sameCycle hStep i d
      have h2 : (∃ j : Fin L, outerFn (outerCycle j) = d) ↔
          ∃ y : {v : Fin n // T.degree v = 1}, outerFn y.1 = d :=
        ⟨fun ⟨j, hj⟩ ↦ ⟨⟨outerCycle j, (hLeafBij _).mpr ⟨j, rfl⟩⟩, hj⟩,
         fun ⟨y, hy⟩ ↦ let ⟨j, hj⟩ := (hLeafBij y.1).mp y.2; ⟨j, hj.symm ▸ hy⟩⟩
      simpa [hi] using h1.trans h2
    circuit_adj_iff := fun a b ↦ (hCirc a b).trans <| or_congr
      ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨a, ha⟩, rfl, hb⟩, fun ⟨x, hx, hb⟩ ↦ hx ▸ ⟨x.2, hb⟩⟩
      ⟨fun ⟨hb, ha⟩ ↦ ⟨⟨b, hb⟩, rfl, ha⟩, fun ⟨y, hy, ha⟩ ↦ hy ▸ ⟨y.2, ha⟩⟩
    isCubic := isCubic_of_card_darts_eq_three M hNoLoop hNoPar h3 }

private def wmAlpha : Fin 12 → Fin 12
  | 0 => 3 | 1 => 6 | 2 => 9 | 3 => 0 | 4 => 8 | 5 => 10
  | 6 => 1 | 7 => 11 | 8 => 4 | 9 => 2 | 10 => 5 | _ => 7

private def wmSigma : Fin 12 → Fin 12
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 3 | 5 => 4
  | 6 => 8 | 7 => 6 | 8 => 7 | 9 => 11 | 10 => 9 | _ => 10

private def wmSrc : Fin 12 → Fin 4
  | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1 | 6 | 7 | 8 => 2 | _ => 3

private def wmMap : CombMap (Fin 4) (Fin 12) :=
  mkFinCombMap wmAlpha wmSigma wmSrc (by decide) (by decide) (by decide) (by decide) (by decide)

private def wmTreeR (a b : Fin 4) : Bool := (a == 0 && b != 0) || (b == 0 && a != 0)
private def wmCircR (a b : Fin 4) : Bool := a != 0 && b != 0 && a != b
private def wmOuter (v : Fin 4) : Fin 12 := if v = 1 then 4 else if v = 2 then 7 else 10
private def wmCycle : Fin 3 → Fin 4 | 0 => 1 | 1 => 2 | _ => 3
private def wmReps : Fin 4 → Fin 12 | 0 => 4 | 1 => 3 | 2 => 6 | _ => 9
private def wmFaceIdx : Fin 12 → Fin 4
  | 4 | 7 | 10 => 0 | 3 | 1 | 8 => 1 | 6 | 2 | 11 => 2 | _ => 3

/-- Concrete four-vertex cubic Halin graph witness (`K_4` plane windmill with `1` internal
vertex and `3` leaves). -/
def windmillCubicHalinGraph : CubicHalinGraph (Fin 4) (Fin 12) :=
  mkFinCubicHalin (ord := 3) wmMap wmTreeR wmCircR (by decide) (by decide) (by decide) (by decide)
    wmOuter wmCycle wmReps wmFaceIdx
    (fun v ↦ by
      fin_cases v
      · exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      have := wmMap.two_mul_numEdges; simp only [Fintype.card_fin] at this; omega)

theorem card_internalVert_windmillCubicHalinGraph :
    Fintype.card windmillCubicHalinGraph.InternalVert = 1 := by
  have h1 : Fintype.card {v : Fin 4 // (Finset.univ.filter fun w ↦ wmTreeR v w = true).card = 3} =
      1 := by decide
  rw [← h1]
  refine Fintype.card_congr ⟨fun v ↦ ⟨v.1, ?_⟩, fun v ↦ ⟨v.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have h := v.2
    change (finGraphOfBool wmTreeR (by decide) (by decide)).degree v.1 = 3 at h
    rwa [finGraphOfBool_degree] at h
  · change (finGraphOfBool wmTreeR (by decide) (by decide)).degree v.1 = 3
    rw [finGraphOfBool_degree]; exact v.2

private def dsAlpha : Fin 18 → Fin 18
  | 0 => 3 | 1 => 6 | 2 => 9 | 3 => 0 | 4 => 15 | 5 => 12
  | 6 => 1 | 7 => 11 | 8 => 13 | 9 => 2 | 10 => 17 | 11 => 7
  | 12 => 5 | 13 => 8 | 14 => 16 | 15 => 4 | 16 => 14 | _ => 10

private def dsSigma : Fin 18 → Fin 18
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3
  | 6 => 8 | 7 => 6 | 8 => 7 | 9 => 11 | 10 => 9 | 11 => 10
  | 12 => 14 | 13 => 12 | 14 => 13 | 15 => 17 | 16 => 15 | _ => 16

private def dsSrc : Fin 18 → Fin 6
  | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1 | 6 | 7 | 8 => 2
  | 9 | 10 | 11 => 3 | 12 | 13 | 14 => 4 | _ => 5

private def dsMap : CombMap (Fin 6) (Fin 18) :=
  mkFinCombMap dsAlpha dsSigma dsSrc (by decide) (by decide) (by decide) (by decide) (by decide)

private def dsTreeR (a b : Fin 6) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3)) || (b == 0 && (a == 1 || a == 2 || a == 3)) ||
  (a == 1 && (b == 4 || b == 5)) || (b == 1 && (a == 4 || a == 5))

private def dsCircR (a b : Fin 6) : Bool :=
  (a == 2 && (b == 3 || b == 4)) || (b == 2 && (a == 3 || a == 4)) ||
  (a == 3 && b == 5) || (b == 3 && a == 5) || (a == 4 && b == 5) || (b == 4 && a == 5)

private def dsOuter (v : Fin 6) : Fin 18 :=
  if v = 2 then 7 else if v = 3 then 10 else if v = 5 then 16 else 13

private def dsCycle : Fin 4 → Fin 6 | 0 => 2 | 1 => 3 | 2 => 5 | _ => 4
private def dsReps : Fin 5 → Fin 18 | 0 => 7 | 1 => 6 | 2 => 15 | 3 => 9 | _ => 3
private def dsFaceIdx : Fin 18 → Fin 5
  | 7 | 10 | 16 | 13 => 0 | 6 | 2 | 11 => 1 | 15 | 5 | 14 => 2
  | 9 | 0 | 4 | 17 => 3 | _ => 4

/-- Concrete six-vertex cubic Halin graph witness (double-star with `2` internal vertices and
`4` leaves). -/
def doubleStarCubicHalinGraph : CubicHalinGraph (Fin 6) (Fin 18) :=
  mkFinCubicHalin (ord := 4) dsMap dsTreeR dsCircR (by decide) (by decide) (by decide) (by decide)
    dsOuter dsCycle dsReps dsFaceIdx
    (fun v ↦ by
      fin_cases v
      · exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide) :
          (finGraphOfBool dsTreeR _ _).Reachable 0 1).trans (SimpleGraph.Adj.reachable (by decide))
      · exact (SimpleGraph.Adj.reachable (by decide) :
          (finGraphOfBool dsTreeR _ _).Reachable 0 1).trans (SimpleGraph.Adj.reachable (by decide)))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by
      have := dsMap.two_mul_numEdges; simp only [Fintype.card_fin] at this; omega)

theorem card_internalVert_doubleStarCubicHalinGraph :
    Fintype.card doubleStarCubicHalinGraph.InternalVert = 2 := by
  have h2 : Fintype.card {v : Fin 6 // (Finset.univ.filter fun w ↦ dsTreeR v w = true).card = 3} =
      2 := by decide
  rw [← h2]
  refine Fintype.card_congr ⟨fun v ↦ ⟨v.1, ?_⟩, fun v ↦ ⟨v.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have h := v.2
    change (finGraphOfBool dsTreeR (by decide) (by decide)).degree v.1 = 3 at h
    rwa [finGraphOfBool_degree] at h
  · change (finGraphOfBool dsTreeR (by decide) (by decide)).degree v.1 = 3
    rw [finGraphOfBool_degree]; exact v.2

end Papers.arxiv_2102_07667
