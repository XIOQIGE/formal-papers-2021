module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.ModLattice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificates for Modulo-`D` Lattice Reduction

Unconditional multi-tape polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`)
for the modulo-`D` lower-triangular lattice reduction primitives defined in `ModLattice.lean`:
`initDiagTable`, `reduceListMod`, `reduceStepMod`, `insertColMod`, `closeModTable`, and
`reduceVecMod`.
-/

public section

namespace Papers.arxiv_2109_03025

open Turing.MultiTapeTM ComputableInPolyTime

private theorem length_encIntBin_of_natAbs_le_nat {z : ℤ} {M : ℕ} (h : z.natAbs ≤ M) :
    (encIntBin z).length ≤ M.size + 1 := by
  rw [length_encIntBin]
  exact Nat.add_le_add_right (Nat.size_le_size h) 1

private theorem length_encIntBin_of_intModNat (z : ℤ) (D : ℕ) :
    (encIntBin (intModNat z D : ℤ)).length ≤ D.size + 1 :=
  length_encIntBin_of_natAbs_le_nat (by simpa only [Int.natAbs_natCast] using intModNat_le z D)

private theorem length_encIntTable_of_entry_len {r b : ℕ} {T : List (List ℤ)}
    (hshape : Cslib.IsTableShape r r T)
    (hb : ∀ i < r, ∀ j < r, (encIntBin (Cslib.rowEntry T i j)).length ≤ b) :
    (Cslib.encIntTable T).length ≤ r * (2 * (r * (2 * b + 1)) + 1) := by
  refine (length_encList_le (encList encIntBin) T (b := r * (2 * b + 1)) ?_).trans ?_
  · intro row hrow
    have hrow_len : row.length = r := hshape.2 row hrow
    refine (length_encList_le encIntBin row (b := b) fun z hz => ?_).trans ?_
    · obtain ⟨i, j, hi, hj, heq⟩ := Cslib.exists_rowEntry_eq_of_mem hrow hz
      rw [hshape.1] at hi
      rw [hrow_len] at hj
      rw [← heq]
      exact hb i hi j hj
    · rw [hrow_len]
  · rw [hshape.1]

private theorem length_encList_int_of_entry_len {r b : ℕ} {v : List ℤ}
    (hlen : v.length = r) (hb : ∀ k < r, (encIntBin (v.getD k 0)).length ≤ b) :
    (encList encIntBin v).length ≤ r * (2 * b + 1) := by
  refine (length_encList_le encIntBin v (b := b) fun z hz => ?_).trans ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have hkr : k < r := hlen ▸ hk
    have h1 := hb k hkr
    rwa [List.getD_eq_getElem _ _ hk] at h1
  · rw [hlen]

/-- Entry-size preservation for `reduceStepMod`: if `T` either equals `T₀` or has shape `(r, r)`
with entries of encoded length `≤ b`, and `v` has entries bounded by `D` (`D.size + 1 ≤ b`), then
the updated `(T', v')` preserves these exact bounds. -/
private theorem reduceStepMod_entry_bound {r D b : ℕ} {T₀ : List (List ℤ)}
    (hb0 : 1 ≤ b) (hbD : D.size + 1 ≤ b)
    (hT0 : ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry T₀ k j)).length ≤ b)
    {st : List (List ℤ) × List ℤ} {i : ℕ}
    (hT : st.1 = T₀ ∨ (Cslib.IsTableShape r r st.1 ∧
      ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry st.1 k j)).length ≤ b))
    (hv_len : st.2.length = r)
    (hv_bnd : ∀ k < r, (st.2.getD k 0).toNat ≤ D ∧ (encIntBin (st.2.getD k 0)).length ≤ b) :
    let st' := reduceStepMod r D st i
    (st'.1 = T₀ ∨ (Cslib.IsTableShape r r st'.1 ∧
      ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry st'.1 k j)).length ≤ b)) ∧
    st'.2.length = r ∧
    (∀ k < r, (st'.2.getD k 0).toNat ≤ D ∧ (encIntBin (st'.2.getD k 0)).length ≤ b) := by
  intro st'
  have hst_ent : ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry st.1 k j)).length ≤ b := by
    rcases hT with rfl | ⟨_, h⟩
    · exact hT0
    · exact h
  rw [show st' = reduceStepMod r D st i from rfl, reduceStepMod_eq]; dsimp only
  split_ifs with hb_eq
  · exact ⟨hT, hv_len, hv_bnd⟩
  · have hbi_pos : 0 < (st.2.getD i 0).toNat := Nat.pos_of_ne_zero hb_eq
    have hbi_le_D : (st.2.getD i 0).toNat ≤ D := by
      by_cases hi : i < r
      · exact (hv_bnd i hi).1
      · rw [List.getD_eq_default _ _ (by omega)]; simp
    have hg_le_D : Nat.gcd (Cslib.rowEntry st.1 i i).toNat (st.2.getD i 0).toNat ≤ D :=
      (Nat.gcd_le_right _ hbi_pos).trans hbi_le_D
    refine ⟨Or.inr ⟨Cslib.isTableShape_tabulateTable r r _, fun k hk j hj => ?_⟩,
      by simp, fun k hk => ?_⟩
    · rw [Cslib.rowEntry_tabulateTable_of_lt _ hk hj]
      split_ifs
      · rw [length_encIntBin]; simp only [Int.natAbs_zero, Nat.size_zero, zero_add]; exact hb0
      · exact (length_encIntBin_of_natAbs_le_nat
          (by simpa only [Int.natAbs_natCast] using hg_le_D)).trans hbD
      · exact (length_encIntBin_of_intModNat _ D).trans hbD
      · exact hst_ent k hk j hj
    · simp only [List.getD_eq_getElem, List.length_map, List.length_range, hk,
        List.getElem_map, List.getElem_range]
      split_ifs
      · refine ⟨Nat.zero_le D, ?_⟩
        rw [length_encIntBin]; simp only [Int.natAbs_zero, Nat.size_zero, zero_add]; exact hb0
      · refine ⟨by simpa only [Int.toNat_natCast] using intModNat_le _ D,
          (length_encIntBin_of_intModNat _ D).trans hbD⟩

/-- `insertColMod` preserves the `T = T₀ ∨ (IsTableShape r r T ∧ entries ≤ b)` bound. -/
theorem insertColMod_entry_bound {r D b : ℕ} {T₀ T : List (List ℤ)} (v : List ℤ)
    (hb0 : 1 ≤ b) (hbD : D.size + 1 ≤ b)
    (hT0 : ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry T₀ k j)).length ≤ b)
    (hT : T = T₀ ∨ (Cslib.IsTableShape r r T ∧
      ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry T k j)).length ≤ b)) :
    insertColMod r D T v = T₀ ∨ (Cslib.IsTableShape r r (insertColMod r D T v) ∧
      ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry (insertColMod r D T v) k j)).length ≤ b) := by
  have hfold : ∀ m ≤ r,
      let st := (List.range m).foldl (reduceStepMod r D) (T, reduceListMod r D v)
      (st.1 = T₀ ∨ (Cslib.IsTableShape r r st.1 ∧
        ∀ k < r, ∀ j < r, (encIntBin (Cslib.rowEntry st.1 k j)).length ≤ b)) ∧
      st.2.length = r ∧
      (∀ k < r, (st.2.getD k 0).toNat ≤ D ∧ (encIntBin (st.2.getD k 0)).length ≤ b) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨hT, by simp [reduceListMod_eq], fun k hk => ?_⟩
      simp only [List.range_zero, List.foldl_nil, reduceListMod_eq, List.getD_eq_getElem,
        List.length_map, List.length_range, hk, List.getElem_map, List.getElem_range]
      exact ⟨by simpa only [Int.toNat_natCast] using intModNat_le _ D,
        (length_encIntBin_of_intModNat _ D).trans hbD⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hm)
      exact reduceStepMod_entry_bound hb0 hbD hT0 h1 h2 h3
  exact (hfold r (le_refl r)).1

private theorem take_range_eq {i n : ℕ} (hi : i ≤ n) :
    (List.range n).take i = List.range i := by
  refine List.ext_getElem (by simp [hi]) fun k hk1 hk2 => ?_
  simp

@[fun_prop]
theorem initDiagTable_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => initDiagTable p.1 p.2)
      (encPair encUnary encNat) Cslib.encIntTable := by
  simp_rw [initDiagTable_eq]
  refine Cslib.computableInPolyTime_tabulateTable
    (fst encUnary encNat) (fst encUnary encNat) ?_
  let encI := encPair (encPair (encPair encUnary encNat) encUnary) encUnary
  have hrow : ComputableInPolyTime
      (fun p : Cslib.TableIndex (ℕ × ℕ) => p.row) encI encUnary := by fun_prop
  have hcol : ComputableInPolyTime
      (fun p : Cslib.TableIndex (ℕ × ℕ) => p.col) encI encUnary := by fun_prop
  have hcond : ComputableInPolyTime (fun p : Cslib.TableIndex (ℕ × ℕ) => decide (p.row = p.col))
      encI encBool := hrow.decide_eq' hcol
  have hD : ComputableInPolyTime (fun p : Cslib.TableIndex (ℕ × ℕ) => p.ctx.2) encI encNat := by
    fun_prop
  exact hcond.ite_decide (intBin_natCast.comp hD) (const (0 : ℤ))

@[fun_prop]
theorem reduceListMod_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℤ => reduceListMod p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) (encList encIntBin)) (encList encIntBin) := by
  simp_rw [reduceListMod_eq]
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  have hval : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℤ) × ℕ => q.1.2.getD q.2 0)
      (encPair (encPair (encPair encUnary encNat) (encList encIntBin)) encUnary) encIntBin :=
    (listGetD (encA := encIntBin) 0).comp
      ((by fun_prop : ComputableInPolyTime _ _ _).prod (by fun_prop))
  exact intBin_natCast.comp (computableInPolyTime_intModNat hval (by fun_prop))

@[fun_prop]
theorem reduceStepMod_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        reduceStepMod p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat)
        (encPair Cslib.encIntTable (encList encIntBin))) encUnary)
      (encPair Cslib.encIntTable (encList encIntBin)) := by
  let encS := encPair (encPair (encPair encUnary encNat)
    (encPair Cslib.encIntTable (encList encIntBin))) encUnary
  have ha : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        (Cslib.rowEntry p.1.2.1 p.2 p.2).toNat) encS encNat :=
    intBin_toNat.comp
      (Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop))
  have hb : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        (p.1.2.2.getD p.2 0).toNat) encS encNat :=
    intBin_toNat.comp ((listGetD (encA := encIntBin) 0).comp
      ((by fun_prop : ComputableInPolyTime _ encS _).prod (by fun_prop)))
  have hcond : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        decide ((p.1.2.2.getD p.2 0).toNat = 0)) encS encBool :=
    hb.decide_eq' (const (0 : ℕ))
  have hg : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        Nat.gcd (Cslib.rowEntry p.1.2.1 p.2 p.2).toNat (p.1.2.2.getD p.2 0).toNat) encS encNat :=
    binary_gcd' ha hb
  have hbez : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        bezoutNat (Cslib.rowEntry p.1.2.1 p.2 p.2).toNat (p.1.2.2.getD p.2 0).toNat)
      encS (encPair encIntBin encIntBin) :=
    computableInPolyTime_bezoutNat ha hb
  have hT' : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        let T := p.1.2.1
        let v := p.1.2.2
        let a := (Cslib.rowEntry T p.2 p.2).toNat
        let b := (v.getD p.2 0).toNat
        let g := Nat.gcd a b
        let st := bezoutNat a b
        Cslib.tabulateTable p.1.1.1 p.1.1.1 fun k j =>
          if j = p.2 then
            if k < p.2 then 0
            else if k = p.2 then (g : ℤ)
            else (intModNat (st.1 * Cslib.rowEntry T k p.2 + st.2 * v.getD k 0) p.1.1.2 : ℤ)
          else Cslib.rowEntry T k j) encS Cslib.encIntTable := by
    refine Cslib.computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) ?_
    let encI := encPair (encPair encS encUnary) encUnary
    have hrow : ComputableInPolyTime (fun q : Cslib.TableIndex _ => q.row) encI encUnary := by
      fun_prop
    have hcol : ComputableInPolyTime (fun q : Cslib.TableIndex _ => q.col) encI encUnary := by
      fun_prop
    have hidx : ComputableInPolyTime (fun q : Cslib.TableIndex _ => q.ctx.2) encI encUnary := by
      fun_prop
    have hjeq : ComputableInPolyTime
        (fun q : Cslib.TableIndex _ => decide (q.col = q.ctx.2)) encI encBool :=
      hcol.decide_eq' hidx
    have hklt : ComputableInPolyTime
        (fun q : Cslib.TableIndex _ => decide (q.row < q.ctx.2)) encI encBool :=
      ComputableInPolyTime.unary_lt.comp (hrow.prod hidx)
    have hkeq : ComputableInPolyTime
        (fun q : Cslib.TableIndex _ => decide (q.row = q.ctx.2)) encI encBool :=
      hrow.decide_eq' hidx
    have hctx : ComputableInPolyTime (fun q : Cslib.TableIndex _ => q.ctx) encI encS := by fun_prop
    have hTki : ComputableInPolyTime
        (fun q : Cslib.TableIndex _ => Cslib.rowEntry q.ctx.1.2.1 q.row q.ctx.2) encI encIntBin :=
      Cslib.computableInPolyTime_rowEntry (by fun_prop) hrow hidx
    have hvk : ComputableInPolyTime
        (fun q : Cslib.TableIndex _ => q.ctx.1.2.2.getD q.row 0) encI encIntBin :=
      (listGetD (encA := encIntBin) 0).comp
        ((by fun_prop : ComputableInPolyTime _ encI _).prod hrow)
    have hTkj : ComputableInPolyTime
        (fun q : Cslib.TableIndex _ => Cslib.rowEntry q.ctx.1.2.1 q.row q.col) encI encIntBin :=
      Cslib.computableInPolyTime_rowEntry (by fun_prop) hrow hcol
    have hs' := (fst encIntBin encIntBin).comp (hbez.comp hctx)
    have ht' := (snd encIntBin encIntBin).comp (hbez.comp hctx)
    have hexpr := intBin_add' (intBin_mul' hs' hTki) (intBin_mul' ht' hvk)
    have hD : ComputableInPolyTime (fun q : Cslib.TableIndex _ => q.ctx.1.1.2) encI encNat := by
      fun_prop
    have hmod := intBin_natCast.comp (computableInPolyTime_intModNat hexpr hD)
    exact hjeq.ite_decide
      (hklt.ite_decide (const (0 : ℤ))
        (hkeq.ite_decide (intBin_natCast.comp (hg.comp hctx)) hmod)) hTkj
  have hv' : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ =>
        let T := p.1.2.1
        let v := p.1.2.2
        let a := (Cslib.rowEntry T p.2 p.2).toNat
        let b := (v.getD p.2 0).toNat
        let g := Nat.gcd a b
        let qa : ℤ := ((a / g : ℕ) : ℤ)
        let qb : ℤ := ((b / g : ℕ) : ℤ)
        (List.range p.1.1.1).map fun k =>
          if k ≤ p.2 then 0
          else (intModNat (qa * v.getD k 0 - qb * Cslib.rowEntry T k p.2) p.1.1.2 : ℤ))
      encS (encList encIntBin) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    let encI := encPair encS encUnary
    have hk : ComputableInPolyTime (fun q : _ × ℕ => q.2) encI encUnary := snd encS encUnary
    have hidx : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encI encUnary := by fun_prop
    have hkle : ComputableInPolyTime
        (fun q : _ × ℕ => decide (q.2 ≤ q.1.2)) encI encBool :=
      ComputableInPolyTime.unary_le.comp (hk.prod hidx)
    have hctx : ComputableInPolyTime (fun q : _ × ℕ => q.1) encI encS := fst encS encUnary
    have hqa : ComputableInPolyTime
        (fun q : _ × ℕ => (((Cslib.rowEntry q.1.1.2.1 q.1.2 q.1.2).toNat /
          Nat.gcd (Cslib.rowEntry q.1.1.2.1 q.1.2 q.1.2).toNat
            (q.1.1.2.2.getD q.1.2 0).toNat : ℕ) : ℤ))
        encI encIntBin := intBin_natCast.comp (binary_div' (ha.comp hctx) (hg.comp hctx))
    have hqb : ComputableInPolyTime
        (fun q : _ × ℕ => (((q.1.1.2.2.getD q.1.2 0).toNat /
          Nat.gcd (Cslib.rowEntry q.1.1.2.1 q.1.2 q.1.2).toNat
            (q.1.1.2.2.getD q.1.2 0).toNat : ℕ) : ℤ))
        encI encIntBin := intBin_natCast.comp (binary_div' (hb.comp hctx) (hg.comp hctx))
    have hTki : ComputableInPolyTime
        (fun q : _ × ℕ => Cslib.rowEntry q.1.1.2.1 q.2 q.1.2) encI encIntBin :=
      Cslib.computableInPolyTime_rowEntry (by fun_prop) hk hidx
    have hvk : ComputableInPolyTime
        (fun q : _ × ℕ => q.1.1.2.2.getD q.2 0) encI encIntBin :=
      (listGetD (encA := encIntBin) 0).comp
        ((by fun_prop : ComputableInPolyTime _ encI _).prod hk)
    have hexpr := intBin_sub' (intBin_mul' hqa hvk) (intBin_mul' hqb hTki)
    have hD : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.2) encI encNat := by fun_prop
    have hmod := intBin_natCast.comp (computableInPolyTime_intModNat hexpr hD)
    exact hkle.ite_decide (const (0 : ℤ)) hmod
  simp_rw [reduceStepMod_eq]
  have hkeep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ => p.1.2)
      encS (encPair Cslib.encIntTable (encList encIntBin)) := by fun_prop
  exact hcond.ite_decide hkeep (hT'.prod hv')

@[fun_prop]
theorem insertColMod_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ => insertColMod p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) Cslib.encIntTable) (encList encIntBin))
      Cslib.encIntTable := by
  simp_rw [insertColMod_eq]
  let encX := encPair (encPair (encPair encUnary encNat) Cslib.encIntTable) (encList encIntBin)
  refine (ComputableInPolyTime.fst Cslib.encIntTable (encList encIntBin)).comp ?_
  refine ComputableInPolyTime.foldlWith (encIn := encX) (encA := encUnary)
    (encB := encPair Cslib.encIntTable (encList encIntBin))
    (encP := encPair encUnary encNat)
    (par := fun p => p.1.1)
    (list := fun p => List.range p.1.1.1)
    (init := fun p => (p.1.2, reduceListMod p.1.1.1 p.1.1.2 p.2))
    (step := fun par st i => reduceStepMod par.1 par.2 st i)
    (by fun_prop) (unary_range' (by fun_prop))
    ((by fun_prop : ComputableInPolyTime _ encX Cslib.encIntTable).prod
      (reduceListMod_poly.comp ((by fun_prop : ComputableInPolyTime _ encX _).prod (by fun_prop))))
    reduceStepMod_poly
    (B := fun p =>
      let L := (encX p).length
      2 * (L * (2 * (L * (2 * (L + 2) + 1)) + 1) + L) + 1 + L * (2 * (L + 2) + 1))
    ⟨fun n => 2 * (n * (2 * (n * (2 * (n + 2) + 1)) + 1) + n) + 1 + n * (2 * (n + 2) + 1),
      by fun_prop, fun _ => le_refl _⟩
    ?_
  intro p i hi
  rw [List.length_range] at hi
  rw [take_range_eq hi]
  set L := (encX p).length
  have hp1 : (encPair (encPair encUnary encNat) Cslib.encIntTable p.1).length ≤ L :=
    length_le_encPair_left _ _ p
  have hp11 : (encPair encUnary encNat p.1.1).length ≤ L :=
    (length_le_encPair_left _ _ p.1).trans hp1
  have hrL : p.1.1.1 ≤ L := by
    have h := (length_le_encPair_left encUnary encNat p.1.1).trans hp11
    simpa only [encUnary_apply, List.length_replicate] using h
  have hDL : p.1.1.2.size ≤ L := by
    have h := (length_le_encPair_right encUnary encNat p.1.1).trans hp11
    rw [encNat_apply, Nat.size_eq_bits_len] at h; exact h
  have hTL : (Cslib.encIntTable p.1.2).length ≤ L :=
    (length_le_encPair_right _ _ p.1).trans hp1
  have hT0 : ∀ k < p.1.1.1, ∀ j < p.1.1.1,
      (encIntBin (Cslib.rowEntry p.1.2 k j)).length ≤ L + 2 := fun k _ j _ => by
    have h0 : (encIntBin 0).length ≤ L + 2 := by rw [length_encIntBin]; simp
    exact Cslib.rowEntry_rel_of_mem h0 (fun row hrow z hz =>
      (((length_le_encList_of_mem _ hz).trans (length_le_encList_of_mem _ hrow)).trans hTL).trans
        (by omega)) k j
  have hfold : ∀ m ≤ p.1.1.1,
      let st := (List.range m).foldl (fun st i => reduceStepMod p.1.1.1 p.1.1.2 st i)
        (p.1.2, reduceListMod p.1.1.1 p.1.1.2 p.2)
      (st.1 = p.1.2 ∨ (Cslib.IsTableShape p.1.1.1 p.1.1.1 st.1 ∧
        ∀ k < p.1.1.1, ∀ j < p.1.1.1, (encIntBin (Cslib.rowEntry st.1 k j)).length ≤ L + 2)) ∧
      st.2.length = p.1.1.1 ∧
      (∀ k < p.1.1.1, (st.2.getD k 0).toNat ≤ p.1.1.2 ∧
        (encIntBin (st.2.getD k 0)).length ≤ L + 2) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨Or.inl rfl, by simp [reduceListMod_eq], fun k hk => ?_⟩
      simp only [List.range_zero, List.foldl_nil, reduceListMod_eq, List.getD_eq_getElem,
        List.length_map, List.length_range, hk, List.getElem_map, List.getElem_range]
      exact ⟨by simpa only [Int.toNat_natCast] using intModNat_le _ p.1.1.2,
        (length_encIntBin_of_intModNat _ p.1.1.2).trans (by omega)⟩
    | succ m ihm =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2, h3⟩ := ihm (Nat.le_of_succ_le hm)
      exact reduceStepMod_entry_bound (by omega) (by omega) hT0 h1 h2 h3
  obtain ⟨hTst, hvlen, hvb⟩ := hfold i hi
  rw [length_encPair]
  have hlen_T : (Cslib.encIntTable ((List.range i).foldl
      (fun st i => reduceStepMod p.1.1.1 p.1.1.2 st i)
      (p.1.2, reduceListMod p.1.1.1 p.1.1.2 p.2)).1).length ≤
      L * (2 * (L * (2 * (L + 2) + 1)) + 1) + L := by
    rcases hTst with heq | ⟨hsh, hent⟩
    · rw [heq]; omega
    · have h1 := length_encIntTable_of_entry_len hsh hent
      have h2 : p.1.1.1 * (2 * (p.1.1.1 * (2 * (L + 2) + 1)) + 1) ≤
          L * (2 * (L * (2 * (L + 2) + 1)) + 1) := by gcongr
      omega
  have hlen_v : (encList encIntBin ((List.range i).foldl
      (fun st i => reduceStepMod p.1.1.1 p.1.1.2 st i)
      (p.1.2, reduceListMod p.1.1.1 p.1.1.2 p.2)).2).length ≤ L * (2 * (L + 2) + 1) := by
    have h1 := length_encList_int_of_entry_len hvlen (fun k hk => (hvb k hk).2)
    have h2 : p.1.1.1 * (2 * (L + 2) + 1) ≤ L * (2 * (L + 2) + 1) := by gcongr
    exact h1.trans h2
  dsimp only
  omega

@[fun_prop]
theorem closeModTable_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℤ) => closeModTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) Cslib.encIntTable) Cslib.encIntTable := by
  simp_rw [closeModTable_eq]
  let encX := encPair (encPair encUnary encNat) Cslib.encIntTable
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ =>
        let di := (Cslib.rowEntry q.1.2 q.2 q.2).toNat
        let quot := q.1.1.2 / di
        let vi := (List.range q.1.1.1).map fun k =>
          if k ≤ q.2 then 0
          else (intModNat ((quot : ℤ) * Cslib.rowEntry q.1.2 k q.2) q.1.1.2 : ℤ)
        insertColMod q.1.1.1 q.1.1.2 q.1.2 vi)
      (encPair (encPair (encPair encUnary encNat) Cslib.encIntTable) encUnary)
      Cslib.encIntTable := by
    dsimp only
    let encS := encPair (encPair (encPair encUnary encNat) Cslib.encIntTable) encUnary
    have hvi : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ =>
          (List.range q.1.1.1).map fun k =>
            if k ≤ q.2 then 0
            else (intModNat (((q.1.1.2 / (Cslib.rowEntry q.1.2 q.2 q.2).toNat : ℕ) : ℤ) *
              Cslib.rowEntry q.1.2 k q.2) q.1.1.2 : ℤ))
        encS (encList encIntBin) := by
      refine mapWithInput (unary_range' (by fun_prop)) ?_
      let encI := encPair encS encUnary
      have hk : ComputableInPolyTime (fun p : _ × ℕ => p.2) encI encUnary := snd encS encUnary
      have hidx : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encI encUnary :=
        (snd _ _).comp (fst encS encUnary)
      have hkle : ComputableInPolyTime (fun p : _ × ℕ => decide (p.2 ≤ p.1.2)) encI encBool :=
        ComputableInPolyTime.unary_le.comp (hk.prod hidx)
      have hdi : ComputableInPolyTime
          (fun p : _ × ℕ => (Cslib.rowEntry p.1.1.2 p.1.2 p.1.2).toNat) encI encNat :=
        intBin_toNat.comp
          (Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop))
      have hq : ComputableInPolyTime
          (fun p : _ × ℕ => ((p.1.1.1.2 / (Cslib.rowEntry p.1.1.2 p.1.2 p.1.2).toNat : ℕ) : ℤ))
          encI encIntBin :=
        intBin_natCast.comp (binary_div' (by fun_prop) hdi)
      have hTki : ComputableInPolyTime
          (fun p : _ × ℕ => Cslib.rowEntry p.1.1.2 p.2 p.1.2) encI encIntBin :=
        Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop)
      have hD : ComputableInPolyTime (fun p : _ × ℕ => p.1.1.1.2) encI encNat := by fun_prop
      have hmod := intBin_natCast.comp
        (computableInPolyTime_intModNat (intBin_mul' hq hTki) hD)
      exact hkle.ite_decide (const (0 : ℤ)) hmod
    have hfst : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℤ)) × ℕ => q.1)
        encS (encPair (encPair encUnary encNat) Cslib.encIntTable) :=
      fst (encPair (encPair encUnary encNat) Cslib.encIntTable) encUnary
    have hcomp := insertColMod_poly.comp (hfst.prod hvi)
    exact hcomp
  refine ComputableInPolyTime.foldlWith (encIn := encX) (encA := encUnary)
    (encB := Cslib.encIntTable) (encP := encPair encUnary encNat)
    (par := fun p => p.1) (list := fun p => List.range p.1.1) (init := fun p => p.2)
    (step := fun par acc i =>
      let di := (Cslib.rowEntry acc i i).toNat
      let quot := par.2 / di
      let vi := (List.range par.1).map fun k =>
        if k ≤ i then 0
        else (intModNat ((quot : ℤ) * Cslib.rowEntry acc k i) par.2 : ℤ)
      insertColMod par.1 par.2 acc vi)
    (fst _ _) (unary_range' (by fun_prop)) (snd _ _) hstep
    (B := fun p =>
      let L := (encX p).length
      L * (2 * (L * (2 * (L + 2) + 1)) + 1) + L)
    ⟨fun n => n * (2 * (n * (2 * (n + 2) + 1)) + 1) + n, by fun_prop, fun _ => le_refl _⟩
    ?_
  intro p i hi
  rw [List.length_range] at hi
  rw [take_range_eq hi]
  set L := (encX p).length
  have hp1 : (encPair encUnary encNat p.1).length ≤ L := length_le_encPair_left _ _ p
  have hrL : p.1.1 ≤ L := by
    have h := (length_le_encPair_left encUnary encNat p.1).trans hp1
    simpa only [encUnary_apply, List.length_replicate] using h
  have hDL : p.1.2.size ≤ L := by
    have h := (length_le_encPair_right encUnary encNat p.1).trans hp1
    rw [encNat_apply, Nat.size_eq_bits_len] at h; exact h
  have hTL : (Cslib.encIntTable p.2).length ≤ L := length_le_encPair_right _ _ p
  have hT0 : ∀ k < p.1.1, ∀ j < p.1.1,
      (encIntBin (Cslib.rowEntry p.2 k j)).length ≤ L + 2 := fun k _ j _ => by
    have h0 : (encIntBin 0).length ≤ L + 2 := by rw [length_encIntBin]; simp
    exact Cslib.rowEntry_rel_of_mem h0 (fun row hrow z hz =>
      (((length_le_encList_of_mem _ hz).trans (length_le_encList_of_mem _ hrow)).trans hTL).trans
        (by omega)) k j
  have hfold : ∀ m ≤ p.1.1,
      let acc := (List.range m).foldl (fun acc i =>
        let di := (Cslib.rowEntry acc i i).toNat
        let quot := p.1.2 / di
        let vi := (List.range p.1.1).map fun k =>
          if k ≤ i then 0
          else (intModNat ((quot : ℤ) * Cslib.rowEntry acc k i) p.1.2 : ℤ)
        insertColMod p.1.1 p.1.2 acc vi) p.2
      acc = p.2 ∨ (Cslib.IsTableShape p.1.1 p.1.1 acc ∧
        ∀ k < p.1.1, ∀ j < p.1.1, (encIntBin (Cslib.rowEntry acc k j)).length ≤ L + 2) := by
    intro m hm
    induction m with
    | zero => exact Or.inl rfl
    | succ m ihm =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact insertColMod_entry_bound _ (by omega) (by omega) hT0 (ihm (Nat.le_of_succ_le hm))
  dsimp only
  rcases hfold i hi with heq | ⟨hsh, hent⟩
  · rw [heq]; omega
  · have h1 := length_encIntTable_of_entry_len hsh hent
    have h2 : p.1.1 * (2 * (p.1.1 * (2 * (L + 2) + 1)) + 1) ≤
        L * (2 * (L * (2 * (L + 2) + 1)) + 1) := by gcongr
    exact (h1.trans h2).trans (Nat.le_add_right _ _)

@[fun_prop]
theorem reduceVecStep_poly :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ =>
        reduceVecStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encNat) Cslib.encIntTable)
        (encPair encBool (encList encIntBin))) encUnary)
      (encPair encBool (encList encIntBin)) := by
  simp_rw [reduceVecStep_eq]
  let encS := encPair (encPair (encPair (encPair encUnary encNat) Cslib.encIntTable)
    (encPair encBool (encList encIntBin))) encUnary
  have hkeep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ => p.1.2)
      encS (encPair encBool (encList encIntBin)) := by fun_prop
  have hw : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ => p.1.2.2)
      encS (encList encIntBin) := by fun_prop
  have hnotok : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ => !p.1.2.1) encS encBool :=
    ComputableInPolyTime.bool_not.comp (by fun_prop)
  have hdi : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ =>
        (Cslib.rowEntry p.1.1.2 p.2 p.2).toNat) encS encNat :=
    intBin_toNat.comp
      (Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop))
  have hwi : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ =>
        (p.1.2.2.getD p.2 0).toNat) encS encNat :=
    intBin_toNat.comp ((listGetD (encA := encIntBin) 0).comp (hw.prod (snd _ _)))
  have hmodnz : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ =>
        decide ((p.1.2.2.getD p.2 0).toNat % (Cslib.rowEntry p.1.1.2 p.2 p.2).toNat ≠ 0))
      encS encBool :=
    (binary_mod' hwi hdi).decide_ne (const (0 : ℕ))
  have hw' : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℤ)) × (Bool × List ℤ)) × ℕ =>
        let di := (Cslib.rowEntry p.1.1.2 p.2 p.2).toNat
        let wi := (p.1.2.2.getD p.2 0).toNat
        let q : ℤ := ((wi / di : ℕ) : ℤ)
        (List.range p.1.1.1.1).map fun k =>
          if k ≤ p.2 then 0
          else (intModNat (p.1.2.2.getD k 0 - q * Cslib.rowEntry p.1.1.2 k p.2) p.1.1.1.2 : ℤ))
      encS (encList encIntBin) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    let encI := encPair encS encUnary
    have hctx : ComputableInPolyTime (fun q : _ × ℕ => q.1) encI encS := fst encS encUnary
    have hk : ComputableInPolyTime (fun q : _ × ℕ => q.2) encI encUnary := snd encS encUnary
    have hidx : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encI encUnary :=
      (snd _ _).comp hctx
    have hkle : ComputableInPolyTime (fun q : _ × ℕ => decide (q.2 ≤ q.1.2)) encI encBool :=
      ComputableInPolyTime.unary_le.comp (hk.prod hidx)
    have hq : ComputableInPolyTime
        (fun q : _ × ℕ => (((q.1.1.2.2.getD q.1.2 0).toNat /
          (Cslib.rowEntry q.1.1.1.2 q.1.2 q.1.2).toNat : ℕ) : ℤ)) encI encIntBin :=
      intBin_natCast.comp (binary_div' (hwi.comp hctx) (hdi.comp hctx))
    have hwk : ComputableInPolyTime
        (fun q : _ × ℕ => q.1.1.2.2.getD q.2 0) encI encIntBin :=
      (listGetD (encA := encIntBin) 0).comp ((hw.comp hctx).prod hk)
    have hTki : ComputableInPolyTime
        (fun q : _ × ℕ => Cslib.rowEntry q.1.1.1.2 q.2 q.1.2) encI encIntBin :=
      Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop)
    have hexpr := intBin_sub' hwk (intBin_mul' hq hTki)
    have hD : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.1.2) encI encNat := by fun_prop
    exact hkle.ite_decide (const (0 : ℤ))
      (intBin_natCast.comp (computableInPolyTime_intModNat hexpr hD))
  exact hnotok.ite hkeep (hmodnz.ite_decide ((const false).prod hw) ((const true).prod hw'))

@[fun_prop]
theorem reduceVecMod_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℤ)) × List ℤ => reduceVecMod p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) Cslib.encIntTable) (encList encIntBin))
      encBool := by
  simp_rw [reduceVecMod_eq]
  let encX := encPair (encPair (encPair encUnary encNat) Cslib.encIntTable) (encList encIntBin)
  refine (ComputableInPolyTime.fst encBool (encList encIntBin)).comp ?_
  refine ComputableInPolyTime.foldlWith (encIn := encX) (encA := encUnary)
    (encB := encPair encBool (encList encIntBin))
    (encP := encPair (encPair encUnary encNat) Cslib.encIntTable)
    (par := fun p => p.1)
    (list := fun p => List.range p.1.1.1)
    (init := fun p => (true, reduceListMod p.1.1.1 p.1.1.2 p.2))
    (step := fun par st i => reduceVecStep par.1.1 par.1.2 par.2 st i)
    (fst _ _) (unary_range' (by fun_prop))
    ((const true).prod
      (reduceListMod_poly.comp ((by fun_prop : ComputableInPolyTime _ encX _).prod (by fun_prop))))
    reduceVecStep_poly
    (B := fun p =>
      let L := (encX p).length
      3 + L * (2 * (L + 2) + 1))
    ⟨fun n => 3 + n * (2 * (n + 2) + 1), by fun_prop, fun _ => le_refl _⟩
    ?_
  intro p i hi
  rw [List.length_range] at hi
  rw [take_range_eq hi]
  set L := (encX p).length
  have hp1 : (encPair (encPair encUnary encNat) Cslib.encIntTable p.1).length ≤ L :=
    length_le_encPair_left _ _ p
  have hp11 : (encPair encUnary encNat p.1.1).length ≤ L :=
    (length_le_encPair_left _ _ p.1).trans hp1
  have hrL : p.1.1.1 ≤ L := by
    have h := (length_le_encPair_left encUnary encNat p.1.1).trans hp11
    simpa only [encUnary_apply, List.length_replicate] using h
  have hDL : p.1.1.2.size ≤ L := by
    have h := (length_le_encPair_right encUnary encNat p.1.1).trans hp11
    rw [encNat_apply, Nat.size_eq_bits_len] at h; exact h
  have hfold : ∀ m ≤ p.1.1.1,
      let st := (List.range m).foldl (fun st i => reduceVecStep p.1.1.1 p.1.1.2 p.1.2 st i)
        (true, reduceListMod p.1.1.1 p.1.1.2 p.2)
      st.2.length = p.1.1.1 ∧
      ∀ k < p.1.1.1, (encIntBin (st.2.getD k 0)).length ≤ L + 2 := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [reduceListMod_eq], fun k hk => ?_⟩
      simp only [List.range_zero, List.foldl_nil, reduceListMod_eq, List.getD_eq_getElem,
        List.length_map, List.length_range, hk, List.getElem_map, List.getElem_range]
      exact (length_encIntBin_of_intModNat _ p.1.1.2).trans (by omega)
    | succ m ihm =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hlen, hbnd⟩ := ihm (Nat.le_of_succ_le hm)
      simp_rw [reduceVecStep_eq]
      split_ifs
      · exact ⟨hlen, hbnd⟩
      · exact ⟨hlen, hbnd⟩
      · refine ⟨by simp, fun k hk => ?_⟩
        simp only [List.getD_eq_getElem, List.length_map, List.length_range, hk,
          List.getElem_map, List.getElem_range]
        split_ifs
        · rw [length_encIntBin]; simp
        · exact (length_encIntBin_of_intModNat _ p.1.1.2).trans (by omega)
  obtain ⟨hlen, hbnd⟩ := hfold i hi
  rw [length_encPair]
  have hbool : (encBool ((List.range i).foldl
      (fun st i => reduceVecStep p.1.1.1 p.1.1.2 p.1.2 st i)
      (true, reduceListMod p.1.1.1 p.1.1.2 p.2)).1).length = 1 := by
    cases ((List.range i).foldl (fun st i => reduceVecStep p.1.1.1 p.1.1.2 p.1.2 st i)
      (true, reduceListMod p.1.1.1 p.1.1.2 p.2)).1 <;> rfl
  have hvec := length_encList_int_of_entry_len hlen hbnd
  have h2 : p.1.1.1 * (2 * (L + 2) + 1) ≤ L * (2 * (L + 2) + 1) := by gcongr
  dsimp only
  omega

end Papers.arxiv_2109_03025

end
