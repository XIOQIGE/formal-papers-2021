module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "Defensive
   Alliances in Graphs", arXiv:2111.05545, https://arxiv.org/abs/2111.05545, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05545.W1Gadget

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Section 2 (Part 2): Polynomial-Time FPT Reduction and Theorems 1 & 2

Realizes the Section 2 bipartite gadget graph `sec2SimpleGraph` from `W1Gadget` as a
polynomial-time computable `Graph` reduction `unaryMRSSToBipartiteDA` from unary `MRSS`
parameterized by `k + k'`, establishing **Theorem 1** (``, `L277–280`) and
**Theorem 2** (`L834–846`) of Gaikwad and Maity (`arXiv:2111.05545`) on both bipartite and
general graphs under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 3. Explicit computable `Graph` realization and polynomial-time FPT reduction -/

/-- Computable vector equality and duplicate-freeness checks on unary vector lists. -/
private def vecEqBool (u v : List ℕ) : Bool :=
  (u.length == v.length) && (List.range u.length).all fun i ↦ u.getD i 0 == v.getD i 0

private lemma vecEqBool_eq_true_iff (u v : List ℕ) : vecEqBool u v = true ↔ u = v := by
  simp only [vecEqBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨fun ⟨hl, hg⟩ ↦ List.ext_getElem hl fun i hi _ ↦ by
    simpa [List.getD_eq_getElem?_getD, hi, hl ▸ hi] using hg i hi,
    fun h ↦ by subst h; simp⟩

private def nodupVecsBool (L : List (List ℕ)) : Bool :=
  L.zipIdx.all fun p ↦ L.zipIdx.all fun q ↦ (p.2 == q.2) || !vecEqBool p.1 q.1

private lemma nodupVecsBool_eq_true_iff (L : List (List ℕ)) :
    nodupVecsBool L = true ↔ L.Nodup := by
  simp only [nodupVecsBool, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, vecEqBool_eq_true_iff, List.mem_zipIdx_iff_getElem?, Prod.forall,
    List.nodup_iff_injective_getElem]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    have := h L[i] i (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩)
      L[j] j (List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩)
    exact Fin.ext (this.resolve_right (not_not.mpr heq))
  · intro hinj a i hi b j hj
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact if h : L[i] = L[j] then
      .inl (congrArg (Fin.val (n := L.length)) (@hinj ⟨i, hi'⟩ ⟨j, hj'⟩ h))
    else .inr h

/-- Computable helper parameters on `(k, kp, S, t)`. -/
private def sec2ListM (S : List (List ℕ)) : ℕ :=
  (S.map fun s ↦ listMaxNat s + 1).sum

private def sec2ListCoordSum (S : List (List ℕ)) (i : ℕ) : ℕ :=
  (S.map fun s ↦ s.getD i 0).sum

private def sec2ListVu (S : List (List ℕ)) (t : List ℕ) (i : ℕ) : ℕ :=
  let N := 2 * sec2ListM S
  2 * N + 2 * t.getD i 0 - sec2ListCoordSum S i

private def sec2ListR (k kp : ℕ) (S : List (List ℕ)) : ℕ :=
  let M := sec2ListM S
  let N := 2 * M
  (k + 3) * N + 2 * k + 6 + M + kp

private def sec2ListStride (S : List (List ℕ)) (t : List ℕ) : ℕ :=
  4 * sec2ListM S + 2 * listMaxNat t + 1

/-- Explicit `Graph` constructed from `(k, kp, S, t)` using disjoint residue-mod-`16` vertex codes
matching `Sec2Vert` 1-to-1. -/
private def sec2BuildGraph (k kp : ℕ) (S : List (List ℕ)) (t : List ℕ) : Graph :=
  let N := 2 * sec2ListM S
  let B := sec2ListStride S t
  let Gsz := 2 * sec2ListR k kp S + 2
  let ringV := (List.range (k + 3)).map fun p ↦ 16 * p
  let h0V := (List.range (k + 3)).map fun p ↦ 1 + 16 * p
  let hpV := (List.range (k + 3)).flatMap fun p ↦
    (List.range N).map fun j ↦ 2 + 16 * (p * B + j)
  let xsV := (List.range S.length).map fun s ↦ 3 + 16 * s
  let ysV := (List.range S.length).map fun s ↦ 4 + 16 * s
  let asV := (List.range S.length).flatMap fun s ↦
    (List.range (listMaxNat (S.getD s []) + 1)).map fun j ↦ 5 + 16 * (s * B + j)
  let bsV := (List.range S.length).flatMap fun s ↦
    (List.range (listMaxNat (S.getD s []) + 1)).map fun j ↦ 6 + 16 * (s * B + j)
  let hSqV := (List.range 3).map fun j ↦ 7 + 16 * j
  let vaSqV := (List.range (k + 5)).map fun l ↦ 8 + 16 * l
  let vpSqV := (List.range (k + 3)).flatMap fun p ↦
    (List.range N).map fun j ↦ 9 + 16 * (p * B + j)
  let vuSqV := (List.range k).flatMap fun i ↦
    (List.range (sec2ListVu S t i)).map fun j ↦ 10 + 16 * (i * B + j)
  let vfSqV := (List.range 3).flatMap fun f ↦
    (List.range (2 * N)).map fun j ↦ 11 + 16 * (f * B + j)
  let sq1V := hSqV ++ vaSqV
  let sq2V := vpSqV ++ vuSqV ++ vfSqV
  let g1V := sq1V.flatMap fun c ↦ (List.range Gsz).map fun g ↦ 14 + 16 * (c * Gsz + g)
  let g2V := sq2V.flatMap fun c ↦ (List.range Gsz).map fun g ↦ 15 + 16 * (c * Gsz + g)
  let ringHpE := (List.range (k + 3)).flatMap fun q ↦
    let qn := if q + 1 == k + 3 then 0 else q + 1
    (List.range N).flatMap fun j ↦
      let h := 2 + 16 * (q * B + j)
      [(16 * q, h), (16 * qn, h), (1 + 16 * q, h),
       (7, h), (7 + 16, h), (7 + 32, h)]
  let vpE := (List.range (k + 3)).flatMap fun p ↦
    (List.range N).map fun j ↦ (1 + 16 * p, 9 + 16 * (p * B + j))
  let vuE := (List.range k).flatMap fun i ↦
    (List.range (sec2ListVu S t i)).map fun j ↦ (16 * i, 10 + 16 * (i * B + j))
  let vfE := (List.range 3).flatMap fun f ↦
    (List.range (2 * N)).map fun j ↦ (16 * (k + f), 11 + 16 * (f * B + j))
  let starE := (List.range S.length).flatMap fun s ↦
    let sv := S.getD s []
    let ms := listMaxNat sv + 1
    (List.range ms).flatMap fun j ↦
      let a := 5 + 16 * (s * B + j)
      let b := 6 + 16 * (s * B + j)
      let cU := ((List.range k).filter fun i ↦ decide (j < sv.getD i 0))
      [(3 + 16 * s, a), (4 + 16 * s, b),
       (16 * k, a), (16 * (k + 1), a), (16 * (k + 2), a),
       (16 * k, b), (16 * (k + 1), b), (16 * (k + 2), b)] ++
      (cU.map fun i ↦ (16 * i, a)) ++
      ((List.range (cU.length + 5)).map fun l ↦ (8 + 16 * l, a))
  let g1E := sq1V.flatMap fun c ↦ (List.range Gsz).flatMap fun g ↦
    let z := 14 + 16 * (c * Gsz + g)
    [(c, z), (13, z)]
  let g2E := sq2V.flatMap fun c ↦ (List.range Gsz).flatMap fun g ↦
    let z := 15 + 16 * (c * Gsz + g)
    [(z, c), (z, 12)]
  { vertices := ringV ++ h0V ++ hpV ++ xsV ++ ysV ++ asV ++ bsV ++ sq1V ++ sq2V ++ [12, 13] ++
      g1V ++ g2V
    edges := ringHpE ++ vpE ++ vuE ++ vfE ++ starE ++ g1E ++ g2E }

/-- Graph isomorphism `sec2SimpleGraph kp vec tgt ≃g (sec2BuildGraph k kp S t).induced`. -/
private noncomputable def sec2BuildGraph_iso (k kp : ℕ) (S : List (List ℕ)) (t : List ℕ)
    (htlen : t.length = k) (hSlen : ∀ s ∈ S, s.length = k) :
    let vec : Fin S.length → Fin k → ℕ := fun s i ↦ (S[s.1]).getD i.1 0
    let tgt : Fin k → ℕ := fun i ↦ t.getD i.1 0
    sec2SimpleGraph kp vec tgt ≃g (sec2BuildGraph k kp S t).induced := by
  intro vec tgt
  have hmax_eq (s : Fin S.length) : sec2VecMax vec s = listMaxNat S[s.1] := by
    have hmap : ((List.range k).map fun i ↦ if h : i < k then vec s ⟨i, h⟩ else 0) =
        S[s.1] := by
      have hsl : S[s.1].length = k := hSlen _ (List.getElem_mem s.2)
      refine List.ext_getElem (by simp [hsl]) fun i hi1 hi2 ↦ ?_
      have hik : i < k := by simpa using hi1
      simp [vec, hik, List.getD_eq_getElem?_getD, hi2]
    exact congrArg listMaxNat hmap
  have hstar_eq (s : Fin S.length) : sec2StarSize vec s = listMaxNat S[s.1] + 1 :=
    congrArg (· + 1) (hmax_eq s)
  have hM_eq : sec2TotalM vec = sec2ListM S := by
    change (∑ s : Fin S.length, sec2StarSize vec s) = (S.map fun s ↦ listMaxNat s + 1).sum
    simp_rw [hstar_eq]
    rw [← List.sum_ofFn (f := fun s : Fin S.length ↦ listMaxNat S[s.1] + 1)]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hN_eq : sec2BigN vec = 2 * sec2ListM S := congrArg (2 * ·) hM_eq
  have hcs_eq (i : Fin k) : sec2CoordSum vec i = sec2ListCoordSum S i.1 := by
    change (∑ s : Fin S.length, (S[s.1]).getD i.1 0) = (S.map fun s ↦ s.getD i.1 0).sum
    rw [← List.sum_ofFn (f := fun s : Fin S.length ↦ (S[s.1]).getD i.1 0)]
    congr 1; exact List.ext_getElem (by simp) fun r _ _ ↦ by simp
  have hvu_eq (i : Fin k) : sec2VuSize vec tgt i = sec2ListVu S t i.1 := by
    change 2 * sec2BigN vec + 2 * t.getD i.1 0 - sec2CoordSum vec i =
      2 * (2 * sec2ListM S) + 2 * t.getD i.1 0 - sec2ListCoordSum S i.1
    rw [hN_eq, hcs_eq]
  have hr_eq : sec2BudgetR k kp vec = sec2ListR k kp S := by
    change (k + 3) * sec2BigN vec + 2 * k + 6 + sec2TotalM vec + kp =
      (k + 3) * (2 * sec2ListM S) + 2 * k + 6 + sec2ListM S + kp
    rw [hN_eq, hM_eq]
  have hG_eq : sec2GuardSize k kp vec = 2 * sec2ListR k kp S + 2 := by
    change 2 * sec2BudgetR k kp vec + 2 = 2 * sec2ListR k kp S + 2; rw [hr_eq]
  have hdegU_eq (s : Fin S.length) (j : ℕ) :
      sec2ADegU vec s j =
        ((List.range k).filter fun i ↦ decide (j < (S[s.1]).getD i 0)).length := by
    classical
    let p : ℕ → Bool := fun i ↦ decide (j < (S[s.1]).getD i 0)
    let L := (List.range k).filter p
    have hndL : L.toFinset.card = L.length :=
      List.toFinset_card_of_nodup (List.nodup_range.filter p)
    rw [← hndL]
    change (Finset.univ.filter fun i : Fin k ↦ j < (S[s.1]).getD i.1 0).card = L.toFinset.card
    refine Finset.card_bij (fun (i : Fin k) _ ↦ i.1) (fun i hi ↦ ?_)
      (fun a _ b _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr i.2, decide_eq_true hi⟩)
    · simp only [L, p, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hi
      exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
  let B := sec2ListStride S t
  let Gsz := 2 * sec2ListR k kp S + 2
  have hB_N : 2 * sec2BigN vec < B := by dsimp [B, sec2ListStride]; rw [hN_eq]; omega
  have hB_N1 : sec2BigN vec < B := by omega
  have hB_star (s : Fin S.length) : sec2StarSize vec s < B := by
    have hle : sec2StarSize vec s ≤ sec2TotalM vec :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    have hBN : sec2BigN vec = 2 * sec2TotalM vec := rfl
    omega
  have hB_vu (i : Fin k) : sec2VuSize vec tgt i < B := by
    have hti : tgt i ≤ listMaxNat t := by
      have hit : i.1 < t.length := htlen ▸ i.2
      have hget : tgt i = t[i.1] := by dsimp [tgt]; simp [List.getD_eq_getElem?_getD, hit]
      rw [hget]; exact le_listMaxNat_of_mem (List.getElem_mem hit)
    have hvu : sec2VuSize vec tgt i = 2 * sec2BigN vec + 2 * tgt i - sec2CoordSum vec i := rfl
    dsimp [B, sec2ListStride]; omega
  have hG_pos : 0 < Gsz := by dsimp [Gsz]; omega
  let sq1Code : Sec2Sq1 k → ℕ
    | .hSq j => 7 + 16 * j.1
    | .vaSq l => 8 + 16 * l.1
  let sq2Code : Sec2Sq2 vec tgt → ℕ
    | .vpSq p j => 9 + 16 * (p.1 * B + j.1)
    | .vuSq i j => 10 + 16 * (i.1 * B + j.1)
    | .vfSq f j => 11 + 16 * (f.1 * B + j.1)
  let code : Sec2Vert kp vec tgt → ℕ
    | .ring p => 16 * p.1
    | .h0 p => 1 + 16 * p.1
    | .hp p j => 2 + 16 * (p.1 * B + j.1)
    | .xs s => 3 + 16 * s.1
    | .ys s => 4 + 16 * s.1
    | .as s j => 5 + 16 * (s.1 * B + j.1)
    | .bs s j => 6 + 16 * (s.1 * B + j.1)
    | .sq1 x => sq1Code x
    | .sq2 x => sq2Code x
    | .vt => 12
    | .vt' => 13
    | .guard1 x g => 14 + 16 * (sq1Code x * Gsz + g.1)
    | .guard2 x g => 15 + 16 * (sq2Code x * Gsz + g.1)
  have hpair_inj {b a1 a2 r1 r2 : ℕ} (hr1 : r1 < b) (hr2 : r2 < b)
      (h : a1 * b + r1 = a2 * b + r2) : a1 = a2 ∧ r1 = r2 := by
    have hne : a1 = a2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (a1 + 1) * b ≤ a2 * b := Nat.mul_le_mul_right b hlt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : (a2 + 1) * b ≤ a1 * b := Nat.mul_le_mul_right b hgt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    subst hne; exact ⟨rfl, by omega⟩
  have hsq1_inj : Function.Injective sq1Code := by
    intro a b h; cases a <;> cases b <;> dsimp [sq1Code] at h <;>
      first | omega | (congr 1; exact Fin.ext (by omega))
  have hsq2_inj : Function.Injective sq2Code := by
    intro a b h
    cases a <;> cases b <;> dsimp [sq2Code] at h <;> try omega
    · rename_i p1 j1 p2 j2
      have ⟨hp, hj⟩ := hpair_inj (a1 := p1.1) (a2 := p2.1)
        (j1.2.trans hB_N1) (j2.2.trans hB_N1) (by dsimp only [B] at h ⊢; omega)
      cases Fin.ext hp; cases Fin.ext hj; rfl
    · rename_i i1 j1 i2 j2
      have ⟨hi, hj⟩ := hpair_inj (a1 := i1.1) (a2 := i2.1)
        (j1.2.trans (hB_vu i1)) (j2.2.trans (hB_vu i2)) (by dsimp only [B] at h ⊢; omega)
      cases Fin.ext hi; cases Fin.ext hj; rfl
    · rename_i f1 j1 f2 j2
      have ⟨hf, hj⟩ := hpair_inj (a1 := f1.1) (a2 := f2.1)
        (j1.2.trans hB_N) (j2.2.trans hB_N) (by dsimp only [B] at h ⊢; omega)
      cases Fin.ext hf; cases Fin.ext hj; rfl
  have hrem (v : Sec2Vert kp vec tgt) : code v % 16 =
      match v with
      | .ring _ => 0 | .h0 _ => 1 | .hp _ _ => 2 | .xs _ => 3 | .ys _ => 4
      | .as _ _ => 5 | .bs _ _ => 6 | .sq1 (.hSq _) => 7 | .sq1 (.vaSq _) => 8
      | .sq2 (.vpSq _ _) => 9 | .sq2 (.vuSq _ _) => 10 | .sq2 (.vfSq _ _) => 11
      | .vt => 12 | .vt' => 13 | .guard1 _ _ => 14 | .guard2 _ _ => 15 := by
    cases v with
    | sq1 x => cases x <;> dsimp [code, sq1Code] <;> omega
    | sq2 x => cases x <;> dsimp [code, sq2Code] <;> omega
    | vt | vt' => rfl
    | _ => dsimp only [code]; omega
  have hinj : Function.Injective code := by
    let vtag : Sec2Vert kp vec tgt → ℕ
      | .ring _ => 0 | .h0 _ => 1 | .hp _ _ => 2 | .xs _ => 3 | .ys _ => 4
      | .as _ _ => 5 | .bs _ _ => 6 | .sq1 _ => 7 | .sq2 _ => 8
      | .guard1 _ _ => 9 | .guard2 _ _ => 10 | .vt => 11 | .vt' => 12
    have hvt_of_rem (u : Sec2Vert kp vec tgt) :
        let r := code u % 16
        vtag u = if r ≤ 6 then r else if r ≤ 8 then 7 else if r ≤ 11 then 8
          else if r = 14 then 9 else if r = 15 then 10 else if r = 12 then 11 else 12 := by
      dsimp only; rw [hrem u]
      rcases u with _ | _ | _ | _ | _ | _ | _ | (_ | _) | (_ | _ | _) | _ | _ | _ | _ <;> rfl
    intro u v h
    have hvt : vtag u = vtag v := by rw [hvt_of_rem u, hvt_of_rem v, h]
    cases u <;> cases v <;> try (dsimp only [vtag] at hvt; omega)
    · congr 1; exact Fin.ext (by dsimp [code] at h; omega)
    · congr 1; exact Fin.ext (by dsimp [code] at h; omega)
    · rename_i p1 j1 p2 j2; dsimp [code] at h
      have ⟨hp, hj⟩ := hpair_inj (a1 := p1.1) (a2 := p2.1)
        (j1.2.trans hB_N1) (j2.2.trans hB_N1) (by dsimp only [B] at h ⊢; omega)
      cases Fin.ext hp; cases Fin.ext hj; rfl
    · congr 1; exact Fin.ext (by dsimp [code] at h; omega)
    · congr 1; exact Fin.ext (by dsimp [code] at h; omega)
    · rename_i s1 j1 s2 j2; dsimp [code] at h
      have ⟨hs, hj⟩ := hpair_inj (a1 := s1.1) (a2 := s2.1)
        (j1.2.trans (hB_star s1)) (j2.2.trans (hB_star s2)) (by dsimp only [B] at h ⊢; omega)
      cases Fin.ext hs; cases Fin.ext hj; rfl
    · rename_i s1 j1 s2 j2; dsimp [code] at h
      have ⟨hs, hj⟩ := hpair_inj (a1 := s1.1) (a2 := s2.1)
        (j1.2.trans (hB_star s1)) (j2.2.trans (hB_star s2)) (by dsimp only [B] at h ⊢; omega)
      cases Fin.ext hs; cases Fin.ext hj; rfl
    · exact congrArg Sec2Vert.sq1 (hsq1_inj h)
    · exact congrArg Sec2Vert.sq2 (hsq2_inj h)
    · rename_i x1 g1 x2 g2; dsimp [code] at h
      have ⟨hx, hg⟩ := hpair_inj (a1 := sq1Code x1) (a2 := sq1Code x2)
        (g1.2.trans_eq hG_eq) (g2.2.trans_eq hG_eq) (by dsimp only [Gsz] at h ⊢; omega)
      cases hsq1_inj hx; cases Fin.ext hg; rfl
    · rename_i x1 g1 x2 g2; dsimp [code] at h
      have ⟨hx, hg⟩ := hpair_inj (a1 := sq2Code x1) (a2 := sq2Code x2)
        (g1.2.trans_eq hG_eq) (g2.2.trans_eq hG_eq) (by dsimp only [Gsz] at h ⊢; omega)
      cases hsq2_inj hx; cases Fin.ext hg; rfl
    · rfl
    · rfl
  have hgetS {s : ℕ} (hs : s < S.length) : S.getD s [] = S[s] := by
    simp [List.getD_eq_getElem?_getD, hs]
  have hmem_sq1 (c : ℕ) :
      c ∈ ((List.range 3).map fun j ↦ 7 + 16 * j) ++
          ((List.range (k + 5)).map fun l ↦ 8 + 16 * l) ↔
        ∃ x : Sec2Sq1 k, sq1Code x = c := by
    simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩)
      · exact ⟨.hSq ⟨j, hj⟩, rfl⟩
      · exact ⟨.vaSq ⟨l, hl⟩, rfl⟩
    · rintro ⟨j | l, rfl⟩
      · exact .inl ⟨j.1, j.2, rfl⟩
      · exact .inr ⟨l.1, l.2, rfl⟩
  have hmem_sq2 (c : ℕ) :
      c ∈ ((List.range (k + 3)).flatMap fun p ↦
            (List.range (2 * sec2ListM S)).map fun j ↦ 9 + 16 * (p * B + j)) ++
          ((List.range k).flatMap fun i ↦
            (List.range (sec2ListVu S t i)).map fun j ↦ 10 + 16 * (i * B + j)) ++
          ((List.range 3).flatMap fun f ↦
            (List.range (2 * (2 * sec2ListM S))).map fun j ↦ 11 + 16 * (f * B + j)) ↔
        ∃ x : Sec2Sq2 vec tgt, sq2Code x = c := by
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ((⟨p, hp, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) | ⟨f, hf, j, hj, rfl⟩)
      · exact ⟨.vpSq ⟨p, hp⟩ ⟨j, hN_eq.symm ▸ hj⟩, rfl⟩
      · exact ⟨.vuSq ⟨i, hi⟩ ⟨j, (hvu_eq ⟨i, hi⟩).symm ▸ hj⟩, rfl⟩
      · exact ⟨.vfSq ⟨f, hf⟩ ⟨j, by rw [hN_eq]; exact hj⟩, rfl⟩
    · rintro ⟨⟨p, j⟩ | ⟨i, j⟩ | ⟨f, j⟩, rfl⟩
      · exact .inl (.inl ⟨p.1, p.2, j.1, hN_eq ▸ j.2, rfl⟩)
      · exact .inl (.inr ⟨i.1, i.2, j.1, hvu_eq i ▸ j.2, rfl⟩)
      · exact .inr ⟨f.1, f.2, j.1, by rw [← hN_eq]; exact j.2, rfl⟩
  have hmem_verts (z : ℕ) :
      z ∈ (sec2BuildGraph k kp S t).vertices ↔ ∃ v : Sec2Vert kp vec tgt, code v = z := by
    dsimp only [sec2BuildGraph]
    simp only [List.mem_append]
    constructor
    · rintro (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨p, hp, rfl⟩ := h; exact ⟨.ring ⟨p, hp⟩, rfl⟩
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨p, hp, rfl⟩ := h; exact ⟨.h0 ⟨p, hp⟩, rfl⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨p, hp, j, hj, rfl⟩ := h; exact ⟨.hp ⟨p, hp⟩ ⟨j, hN_eq.symm ▸ hj⟩, rfl⟩
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨s, hs, rfl⟩ := h; exact ⟨.xs ⟨s, hs⟩, rfl⟩
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨s, hs, rfl⟩ := h; exact ⟨.ys ⟨s, hs⟩, rfl⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨s, hs, j, hj, rfl⟩ := h
        rw [hgetS hs, ← hstar_eq ⟨s, hs⟩] at hj
        exact ⟨.as ⟨s, hs⟩ ⟨j, hj⟩, rfl⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨s, hs, j, hj, rfl⟩ := h
        rw [hgetS hs, ← hstar_eq ⟨s, hs⟩] at hj
        exact ⟨.bs ⟨s, hs⟩ ⟨j, hj⟩, rfl⟩
      · obtain ⟨x, rfl⟩ := (hmem_sq1 z).mp (List.mem_append.mpr h); exact ⟨.sq1 x, rfl⟩
      · obtain ⟨x, rfl⟩ := (hmem_sq2 z).mp
          (List.mem_append.mpr (h.imp_left List.mem_append.mpr))
        exact ⟨.sq2 x, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨.vt, rfl⟩
        · exact ⟨.vt', rfl⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨c, hc, g, hg, rfl⟩ := h
        obtain ⟨x, rfl⟩ := (hmem_sq1 c).mp hc
        exact ⟨.guard1 x ⟨g, hG_eq.symm ▸ hg⟩, rfl⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨c, hc, g, hg, rfl⟩ := h
        obtain ⟨x, rfl⟩ := (hmem_sq2 c).mp hc
        exact ⟨.guard2 x ⟨g, hG_eq.symm ▸ hg⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      cases v with
      | ring p =>
          exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
            (List.mem_map_of_mem (List.mem_range.mpr p.2))))))))))))
      | h0 p =>
          exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
            (List.mem_map_of_mem (List.mem_range.mpr p.2))))))))))))
      | hp p j =>
          exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
            (List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr p.2,
              List.mem_map_of_mem (List.mem_range.mpr (hN_eq ▸ j.2))⟩))))))))))
      | xs s =>
          exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
            (List.mem_map_of_mem (List.mem_range.mpr s.2))))))))))
      | ys s =>
          exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
            (List.mem_map_of_mem (List.mem_range.mpr s.2)))))))))
      | as s j =>
          refine .inl (.inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr
            ⟨s.1, List.mem_range.mpr s.2, List.mem_map_of_mem (List.mem_range.mpr ?_)⟩)))))))
          rw [hgetS s.2, ← hstar_eq s]; exact j.2
      | bs s j =>
          refine .inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr
            ⟨s.1, List.mem_range.mpr s.2, List.mem_map_of_mem (List.mem_range.mpr ?_)⟩))))))
          rw [hgetS s.2, ← hstar_eq s]; exact j.2
      | sq1 x =>
          exact .inl (.inl (.inl (.inl (.inr (List.mem_append.mp ((hmem_sq1 _).mpr ⟨x, rfl⟩))))))
      | sq2 x =>
          have h := List.mem_append.mp ((hmem_sq2 _).mpr ⟨x, rfl⟩)
          exact .inl (.inl (.inl (.inr (h.imp_left List.mem_append.mp))))
      | vt => exact .inl (.inl (.inr (by simp [code])))
      | vt' => exact .inl (.inl (.inr (by simp [code])))
      | guard1 x g =>
          exact .inl (.inr (List.mem_flatMap.mpr ⟨sq1Code x, (hmem_sq1 _).mpr ⟨x, rfl⟩,
            List.mem_map_of_mem (List.mem_range.mpr (hG_eq ▸ g.2))⟩))
      | guard2 x g =>
          exact .inr (List.mem_flatMap.mpr ⟨sq2Code x, (hmem_sq2 _).mpr ⟨x, rfl⟩,
            List.mem_map_of_mem (List.mem_range.mpr (hG_eq ▸ g.2))⟩)
  have hedges_iff (u v : Sec2Vert kp vec tgt) :
      (code u, code v) ∈ (sec2BuildGraph k kp S t).edges ↔ sec2DirAdj vec tgt u v = true := by
    have hqn (q : ℕ) (hq : q < k + 3) :
        (if q + 1 == k + 3 then 0 else q + 1) = (q + 1) % (k + 3) := by
      by_cases h : q + 1 = k + 3
      · simp [h]
      · have : (q + 1 == k + 3) = false := beq_false_of_ne h
        rw [this]; dsimp; symm; exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro hmem
      dsimp only [sec2BuildGraph] at hmem
      simp only [List.mem_append] at hmem
      have hpair_eq {a b : ℕ} (he : (code u, code v) = (a, b))
          {u' v' : Sec2Vert kp vec tgt} (hu : code u' = a) (hv : code v' = b) :
          u = u' ∧ v = v' :=
        ⟨hinj ((Prod.mk.inj he).1.trans hu.symm), hinj ((Prod.mk.inj he).2.trans hv.symm)⟩
      rcases hmem with (((((h | h) | h) | h) | h) | h) | h
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at h
        obtain ⟨q, hq, j, hj, he⟩ := h
        let qf : Fin (k + 3) := ⟨q, hq⟩
        let jf : Fin (sec2BigN vec) := ⟨j, hN_eq.symm ▸ hj⟩
        let qnf : Fin (k + 3) := ⟨(q + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩
        rcases he with he | he | he | he | he | he
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring qf) (v' := .hp qf jf) rfl rfl
          exact decide_eq_true (.inl rfl)
        · rw [hqn q hq] at he
          obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring qnf) (v' := .hp qf jf) rfl rfl
          exact decide_eq_true (.inr rfl)
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .h0 qf) (v' := .hp qf jf) rfl rfl
          exact decide_eq_true rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .sq1 (.hSq 0)) (v' := .hp qf jf) rfl rfl; rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .sq1 (.hSq 1)) (v' := .hp qf jf) rfl rfl; rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .sq1 (.hSq 2)) (v' := .hp qf jf) rfl rfl; rfl
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨p, hp, j, hj, he⟩ := h
        obtain ⟨rfl, rfl⟩ := hpair_eq he.symm (u' := .h0 ⟨p, hp⟩)
          (v' := .sq2 (.vpSq ⟨p, hp⟩ ⟨j, hN_eq.symm ▸ hj⟩)) rfl rfl
        exact decide_eq_true rfl
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨i, hi, j, hj, he⟩ := h
        obtain ⟨rfl, rfl⟩ := hpair_eq he.symm (u' := .ring ⟨i, by omega⟩)
          (v' := .sq2 (.vuSq ⟨i, hi⟩ ⟨j, (hvu_eq ⟨i, hi⟩).symm ▸ hj⟩)) rfl rfl
        exact decide_eq_true rfl
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨f, hf, j, hj, he⟩ := h
        obtain ⟨rfl, rfl⟩ := hpair_eq he.symm (u' := .ring ⟨k + f, by omega⟩)
          (v' := .sq2 (.vfSq ⟨f, hf⟩ ⟨j, by rw [hN_eq]; exact hj⟩)) rfl rfl
        exact decide_eq_true rfl
      · simp only [List.mem_flatMap, List.mem_range] at h
        obtain ⟨s, hs, j, hj, he⟩ := h
        rw [hgetS hs] at hj he
        let sf : Fin S.length := ⟨s, hs⟩
        let jf : Fin (sec2StarSize vec sf) := ⟨j, (hstar_eq sf).symm ▸ hj⟩
        have hring_f (d : ℕ) (hd : d < 3) :
            sec2DirAdj (kp := kp) vec tgt (.ring ⟨k + d, by omega⟩) (.as sf jf) = true := by
          change (if h : k + d < k then decide (j < vec sf ⟨k + d, h⟩) else true) = true
          have hnk : ¬ k + d < k := by omega
          simp [hnk]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_filter, List.mem_range, decide_eq_true_eq] at he
        rcases he with ((he | he | he | he | he | he | he | he) | ⟨i, ⟨hi, hij⟩, he⟩) | ⟨l, hl, he⟩
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .xs sf) (v' := .as sf jf) rfl rfl
          exact decide_eq_true rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ys sf) (v' := .bs sf jf) rfl rfl
          exact decide_eq_true rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring ⟨k, by omega⟩) (v' := .as sf jf) rfl rfl
          exact hring_f 0 (by omega)
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring ⟨k + 1, by omega⟩) (v' := .as sf jf)
            rfl rfl; exact hring_f 1 (by omega)
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring ⟨k + 2, by omega⟩) (v' := .as sf jf)
            rfl rfl; exact hring_f 2 (by omega)
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring ⟨k, by omega⟩) (v' := .bs sf jf) rfl rfl
          exact decide_eq_true le_rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring ⟨k + 1, by omega⟩) (v' := .bs sf jf)
            rfl rfl; exact decide_eq_true (by change k ≤ k + 1; omega)
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .ring ⟨k + 2, by omega⟩) (v' := .bs sf jf)
            rfl rfl; exact decide_eq_true (by change k ≤ k + 2; omega)
        · obtain ⟨rfl, rfl⟩ := hpair_eq he.symm (u' := .ring ⟨i, by omega⟩) (v' := .as sf jf)
            rfl rfl
          change (if h : i < k then decide (j < (S[s]).getD i 0) else true) = true
          simp only [hi, ↓reduceDIte, decide_eq_true_eq]; exact hij
        · rw [← hdegU_eq sf j] at hl
          have hlk : l < k + 5 := by
            have : sec2ADegU vec sf j ≤ k := (Finset.card_filter_le _ _).trans (by simp)
            omega
          obtain ⟨rfl, rfl⟩ := hpair_eq he.symm (u' := .sq1 (.vaSq ⟨l, hlk⟩)) (v' := .as sf jf)
            rfl rfl
          exact decide_eq_true hl
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
        obtain ⟨c, hc, g, hg, he | he⟩ := h
        all_goals obtain ⟨x, rfl⟩ := (hmem_sq1 c).mp (by simpa only [B] using hc)
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .sq1 x)
            (v' := .guard1 x ⟨g, hG_eq.symm ▸ hg⟩) rfl rfl
          cases x <;> exact @decide_eq_true _ _ rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .vt')
            (v' := .guard1 x ⟨g, hG_eq.symm ▸ hg⟩) rfl rfl; rfl
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
        obtain ⟨c, hc, g, hg, he | he⟩ := h
        all_goals obtain ⟨x, rfl⟩ := (hmem_sq2 c).mp hc
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .guard2 x ⟨g, hG_eq.symm ▸ hg⟩)
            (v' := .sq2 x) rfl rfl
          exact @decide_eq_true (x = x) _ rfl
        · obtain ⟨rfl, rfl⟩ := hpair_eq he (u' := .guard2 x ⟨g, hG_eq.symm ▸ hg⟩)
            (v' := .vt) rfl rfl; rfl
    · intro hd
      dsimp only [sec2BuildGraph]
      have hsub (s : Fin S.length) (j : Fin (sec2StarSize vec s)) :
          j.1 < listMaxNat (S.getD s.1 []) + 1 := by
        rw [hgetS s.2, ← hstar_eq s]; exact j.2
      rcases u with p | p | ⟨p, j⟩ | s | s | ⟨s, j⟩ | ⟨s, j⟩ | (h3 | l) |
        (⟨p, j⟩ | ⟨i, j⟩ | ⟨f, j⟩) | ⟨x, g⟩ | ⟨x, g⟩ | _ | _ <;>
      rcases v with q | q | ⟨q, j'⟩ | s' | s' | ⟨s', j'⟩ | ⟨s', j'⟩ | (h3' | l') |
        (⟨q, j'⟩ | ⟨i, j'⟩ | ⟨f, j'⟩) | ⟨x', g'⟩ | ⟨x', g'⟩ | _ | _ <;>
      try exact Bool.noConfusion hd
      · -- ring p -> hp q j'
        have hd' : p.1 = q.1 ∨ p.1 = (q.1 + 1) % (k + 3) := of_decide_eq_true hd
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨q.1, List.mem_range.mpr q.2,
              List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hN_eq ▸ j'.2), ?_⟩⟩))))))
        rw [hqn q.1 q.2]; rcases hd' with h | h <;> simp [code, B, h]
      · -- ring p -> as s' j'
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨s'.1, List.mem_range.mpr s'.2,
            List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hsub s' j'), ?_⟩⟩)))
        by_cases hlt : p.1 < k
        · change (if h : p.1 < k then decide (j'.1 < (S[s'.1]).getD p.1 0) else true) = true at hd
          simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hd
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          rw [hgetS s'.2]
          exact List.mem_map.mpr ⟨p.1, List.mem_filter.mpr ⟨List.mem_range.mpr hlt,
            decide_eq_true hd⟩, rfl⟩
        · have hp3 : p.1 = k ∨ p.1 = k + 1 ∨ p.1 = k + 2 := by have := p.2; omega
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          rcases hp3 with h | h | h <;> simp [code, B, h]
      · -- ring p -> bs s' j'
        have hd' : k ≤ p.1 := of_decide_eq_true hd
        have hp3 : p.1 = k ∨ p.1 = k + 1 ∨ p.1 = k + 2 := by have := p.2; omega
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨s'.1, List.mem_range.mpr s'.2,
            List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hsub s' j'),
              List.mem_append_left _ (List.mem_append_left _ ?_)⟩⟩)))
        rcases hp3 with h | h | h <;> simp [code, B, h]
      · -- ring p -> sq2 (.vuSq i j')
        have hd' : p.1 = i.1 := of_decide_eq_true hd
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
              List.mem_map.mpr ⟨j'.1, List.mem_range.mpr (hvu_eq i ▸ j'.2), ?_⟩⟩)))))
        exact Prod.ext (by change 16 * i.1 = 16 * p.1; rw [hd']) rfl
      · -- ring p -> sq2 (.vfSq f j')
        have hd' : p.1 = k + f.1 := of_decide_eq_true hd
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨f.1, List.mem_range.mpr f.2,
              List.mem_map.mpr ⟨j'.1, List.mem_range.mpr (by rw [← hN_eq]; exact j'.2), ?_⟩⟩))))
        exact Prod.ext (by change 16 * (k + f.1) = 16 * p.1; rw [hd']) rfl
      · -- h0 p -> hp q j'
        obtain rfl : p = q := of_decide_eq_true hd
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr p.2,
              List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hN_eq ▸ j'.2),
                by simp [code, B]⟩⟩))))))
      · -- h0 p -> sq2 (.vpSq q j')
        obtain rfl : p = q := of_decide_eq_true hd
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr p.2,
              List.mem_map.mpr ⟨j'.1, List.mem_range.mpr (hN_eq ▸ j'.2), rfl⟩⟩))))))
      · -- xs s -> as s' j'
        obtain rfl : s = s' := of_decide_eq_true hd
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨s.1, List.mem_range.mpr s.2,
            List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hsub s j'),
              List.mem_append_left _ (List.mem_append_left _ (by simp [code, B]))⟩⟩)))
      · -- ys s -> bs s' j'
        obtain rfl : s = s' := of_decide_eq_true hd
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨s.1, List.mem_range.mpr s.2,
            List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hsub s j'),
              List.mem_append_left _ (List.mem_append_left _ (by simp [code, B]))⟩⟩)))
      · -- sq1 (.hSq h3) -> hp q j'
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨q.1, List.mem_range.mpr q.2,
              List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hN_eq ▸ j'.2), ?_⟩⟩))))))
        fin_cases h3 <;> simp [code, sq1Code, B]
      · -- sq1 (.hSq h3) -> guard1 x' g'
        have hx : Sec2Sq1.hSq h3 = x' := @of_decide_eq_true (Sec2Sq1.hSq h3 = x') _ hd; subst hx
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨sq1Code (.hSq h3), (hmem_sq1 _).mpr ⟨.hSq h3, rfl⟩,
            List.mem_flatMap.mpr ⟨g'.1, List.mem_range.mpr (hG_eq ▸ g'.2),
              by simp [code, Gsz]⟩⟩))
      · -- sq1 (.vaSq l) -> as s' j'
        have hd' : l.1 < sec2ADegU vec s' j'.1 + 5 := of_decide_eq_true hd
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨s'.1, List.mem_range.mpr s'.2,
            List.mem_flatMap.mpr ⟨j'.1, List.mem_range.mpr (hsub s' j'),
              List.mem_append_right _ (List.mem_map.mpr ⟨l.1, List.mem_range.mpr ?_, rfl⟩)⟩⟩)))
        rw [hgetS s'.2, ← hdegU_eq s' j'.1]; exact hd'
      · -- sq1 (.vaSq l) -> guard1 x' g'
        have hx : Sec2Sq1.vaSq l = x' := @of_decide_eq_true (Sec2Sq1.vaSq l = x') _ hd; subst hx
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨sq1Code (.vaSq l), (hmem_sq1 _).mpr ⟨.vaSq l, rfl⟩,
            List.mem_flatMap.mpr ⟨g'.1, List.mem_range.mpr (hG_eq ▸ g'.2),
              by simp [code, Gsz]⟩⟩))
      · -- guard2 x g -> sq2 (.vpSq q j')
        have hx : x = .vpSq q j' := @of_decide_eq_true (x = .vpSq q j') _ hd
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨sq2Code x, (hmem_sq2 _).mpr ⟨x, rfl⟩,
            List.mem_flatMap.mpr ⟨g.1, List.mem_range.mpr (hG_eq ▸ g.2),
              by rw [← hx]; simp [code, Gsz]⟩⟩)
      · -- guard2 x g -> sq2 (.vuSq i j')
        have hx : x = .vuSq i j' := @of_decide_eq_true (x = .vuSq i j') _ hd
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨sq2Code x, (hmem_sq2 _).mpr ⟨x, rfl⟩,
            List.mem_flatMap.mpr ⟨g.1, List.mem_range.mpr (hG_eq ▸ g.2),
              by rw [← hx]; simp [code, Gsz]⟩⟩)
      · -- guard2 x g -> sq2 (.vfSq f j')
        have hx : x = .vfSq f j' := @of_decide_eq_true (x = .vfSq f j') _ hd
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨sq2Code x, (hmem_sq2 _).mpr ⟨x, rfl⟩,
            List.mem_flatMap.mpr ⟨g.1, List.mem_range.mpr (hG_eq ▸ g.2),
              by rw [← hx]; simp [code, Gsz]⟩⟩)
      · -- guard2 x g -> vt
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨sq2Code x, (hmem_sq2 _).mpr ⟨x, rfl⟩,
            List.mem_flatMap.mpr ⟨g.1, List.mem_range.mpr (hG_eq ▸ g.2),
              by simp [code, Gsz]⟩⟩)
      · -- vt' -> guard1 x' g'
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨sq1Code x', (hmem_sq1 _).mpr ⟨x', rfl⟩,
            List.mem_flatMap.mpr ⟨g'.1, List.mem_range.mpr (hG_eq ▸ g'.2),
              by simp [code, Gsz]⟩⟩))
  refine isoInducedOfCode code hinj hmem_verts fun u v ↦ ?_
  rw [Graph.toSimpleGraph_adj, hedges_iff, hedges_iff]
  change (code u ≠ code v ∧ (sec2DirAdj vec tgt u v = true ∨ sec2DirAdj vec tgt v u = true)) ↔
    (sec2DirAdj vec tgt u v = true ∨ sec2DirAdj vec tgt v u = true)
  exact and_iff_right_of_imp fun h heq ↦ (sec2SimpleGraph kp vec tgt).loopless.irrefl u
    ((hinj heq) ▸ h)

/-- Raw `DefensiveAllianceInstance` produced by the Section 2 reduction (`October2021DA.tex`,
L284–704). -/
def unaryMRSSToDABase (I : MRSSInstance) : DefensiveAllianceInstance :=
  let S := I.vectors.filter fun s ↦ s.any (· != 0)
  if !nodupVecsBool I.vectors then daNoInstance
  else if !(I.target.length == I.dim && I.vectors.all fun s ↦ s.length == I.dim) then daNoInstance
  else if I.target.all (· == 0) then daYesInstance
  else if I.budget == 0 then daNoInstance
  else if S.isEmpty then daNoInstance
  else if !((List.range I.dim).all fun i ↦ decide (I.target.getD i 0 ≤ sec2ListCoordSum S i)) then
    daNoInstance
  else ⟨sec2BuildGraph I.dim I.budget S I.target, sec2ListR I.dim I.budget S⟩

private lemma unaryMRSSToDABase_cases (I : MRSSInstance) :
    unaryMRSSToDABase I = daNoInstance ∨
    unaryMRSSToDABase I = daYesInstance ∨
    (let S := I.vectors.filter fun s ↦ s.any (· != 0)
     I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
     unaryMRSSToDABase I = ⟨sec2BuildGraph I.dim I.budget S I.target,
       sec2ListR I.dim I.budget S⟩) := by
  dsimp only [unaryMRSSToDABase]
  set S := I.vectors.filter fun s ↦ s.any (· != 0)
  by_cases h1 : (!nodupVecsBool I.vectors) = true
  · simp only [h1, ↓reduceIte, true_or]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!(I.target.length == I.dim && I.vectors.all fun s ↦ s.length == I.dim)) = true
    · simp only [h2, ↓reduceIte, true_or]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (I.target.all (· == 0)) = true
      · simp only [h3, ↓reduceIte, true_or, or_true]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (I.budget == 0) = true
        · simp only [h4, ↓reduceIte, true_or]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : S.isEmpty = true
          · simp only [h5, ↓reduceIte, true_or]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!((List.range I.dim).all fun i ↦
                decide (I.target.getD i 0 ≤ sec2ListCoordSum S i))) = true
            · simp only [h6, ↓reduceIte, true_or]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              have hw : I.target.length = I.dim ∧ ∀ s ∈ I.vectors, s.length = I.dim := by
                simpa [Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using h2
              exact .inr (.inr ⟨hw.1, hw.2, trivial⟩)

/-- `(unaryMRSSToDABase I).graph.induced` is always bipartite (`October2021DA.tex`, L702–703). -/
theorem unaryMRSSToDABase_isBipartite (I : MRSSInstance) :
    (unaryMRSSToDABase I).graph.induced.IsBipartite := by
  rcases unaryMRSSToDABase_cases I with h | h | ⟨hw1, hw2, h⟩
  · rw [h]; exact c4Graph_isBipartite
  · rw [h]; exact k1Graph_isBipartite
  · rw [h]
    let S := I.vectors.filter fun s ↦ s.any (· != 0)
    have hSlen : ∀ s ∈ S, s.length = I.dim := fun s hs ↦ hw2 s (List.mem_of_mem_filter hs)
    let iso := sec2BuildGraph_iso I.dim I.budget S I.target hw1 hSlen
    obtain ⟨c⟩ := sec2SimpleGraph_isBipartite
      (kp := I.budget) (fun s i ↦ (S[s.1]).getD i.1 0) (fun i ↦ I.target.getD i.1 0)
    exact ⟨SimpleGraph.Coloring.mk (fun v ↦ c (iso.symm v))
      fun hadj ↦ c.valid (iso.symm.map_rel_iff.mpr hadj)⟩

/-- Verbatim Section 2 FPT reduction from `MRSS` to bipartite `Defensive Alliance`
(`October2021DA.tex`, L284–704). -/
def unaryMRSSToBipartiteDA (I : MRSSInstance) : BipartiteDAInstance :=
  ⟨unaryMRSSToDABase I, unaryMRSSToDABase_isBipartite I⟩

/-- Parameter bound of Theorem 1 (`October2021DA.tex`, L702): deleting at most `3 (k + k') + 16`
vertices turns the output bipartite graph into a disjoint union of stars (height `≤ 1 ≤ 2`). -/
theorem unaryMRSSToBipartiteDA_param_le (I : MRSSInstance) :
    bipartiteTreeHeightTwoDeletionParam (unaryMRSSToBipartiteDA I) ≤ 3 * I.param + 16 := by
  change treeHeightTwoDeletionParam (unaryMRSSToDABase I) ≤ 3 * (I.dim + I.budget) + 16
  rcases unaryMRSSToDABase_cases I with h | h | ⟨hw1, hw2, h⟩
  · rw [h]; exact daNoInstance_treeHeightTwoDeletion_le.trans (by omega)
  · rw [h, daYesInstance_treeHeightTwoDeletion]; omega
  · rw [h]
    let S := I.vectors.filter fun s ↦ s.any (· != 0)
    have hSlen : ∀ s ∈ S, s.length = I.dim := fun s hs ↦ hw2 s (List.mem_of_mem_filter hs)
    let iso := sec2BuildGraph_iso I.dim I.budget S I.target hw1 hSlen
    change PaperLib.SimpleGraph.forestHeightDeletionNum
      (sec2BuildGraph I.dim I.budget S I.target).induced 2 ≤ _
    rw [← iso.forestHeightDeletionNum_eq 2]
    exact (sec2SimpleGraph_treeHeightTwoDeletion_le _ _).trans (by omega)

/-- Exact correctness of `unaryMRSSToBipartiteDA` (`October2021DA.tex`, L705–828). -/
theorem unaryMRSSToBipartiteDA_mem_iff (I : MRSSInstance) :
    unaryMRSSToBipartiteDA I ∈ BipartiteDefensiveAlliance ↔ I ∈ MRSS := by
  change unaryMRSSToDABase I ∈ DefensiveAlliance ↔ I ∈ MRSS
  dsimp only [unaryMRSSToDABase]
  set S := I.vectors.filter fun s ↦ s.any (· != 0)
  by_cases h1 : (!nodupVecsBool I.vectors) = true
  · simp only [h1, ↓reduceIte, iff_false_intro daNoInstance_not_mem, false_iff, mem_mrss_iff]
    have hnd : ¬ I.vectors.Nodup := fun h ↦ by
      have hok := (nodupVecsBool_eq_true_iff _).mpr h; rw [hok] at h1; cases h1
    exact fun h ↦ hnd h.1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hnd : I.vectors.Nodup := (nodupVecsBool_eq_true_iff _).mp
      (by simpa [Bool.not_eq_true'] using h1)
    by_cases h2 : (!(I.target.length == I.dim &&
        I.vectors.all fun s ↦ s.length == I.dim)) = true
    · simp only [h2, ↓reduceIte, iff_false_intro daNoInstance_not_mem, false_iff, mem_mrss_iff]
      rintro ⟨_, ht, hs, _⟩
      have hok : (I.target.length == I.dim && I.vectors.all fun s ↦ s.length == I.dim) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]; exact ⟨ht, hs⟩
      rw [hok] at h2; cases h2
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have ⟨htlen, hVlen⟩ : I.target.length = I.dim ∧ ∀ s ∈ I.vectors, s.length = I.dim := by
        simpa [Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using h2
      by_cases h3 : (I.target.all (· == 0)) = true
      · simp only [h3, ↓reduceIte, iff_true_intro daYesInstance_mem, true_iff, mem_mrss_iff]
        have hz : ∀ j < I.dim, I.target.getD j 0 = 0 := fun j hj ↦ by
          have hjt : j < I.target.length := htlen ▸ hj
          have hall := (List.all_eq_true.mp h3) I.target[j] (List.getElem_mem hjt)
          simp [List.getD_eq_getElem?_getD, hjt, beq_iff_eq.mp hall]
        exact ⟨hnd, htlen, hVlen, ∅, by simp, Nat.zero_le _,
          fun j hj ↦ by rw [hz j hj]; exact Nat.zero_le _⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨j0, hj0, htj0⟩ : ∃ j < I.dim, 1 ≤ I.target.getD j 0 := by
          have : ¬ ∀ x ∈ I.target, x = 0 := fun hall ↦ h3 (List.all_eq_true.mpr fun x hx ↦
            beq_iff_eq.mpr (hall x hx))
          push Not at this
          obtain ⟨x, hx, hne⟩ := this
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          refine ⟨j, htlen ▸ hj, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; omega
        have hk1 : 1 ≤ I.dim := by omega
        by_cases h4 : (I.budget == 0) = true
        · have hb0 : I.budget = 0 := beq_iff_eq.mp h4
          simp only [h4, ↓reduceIte, iff_false_intro daNoInstance_not_mem, false_iff, mem_mrss_iff]
          rintro ⟨_, _, _, S', _, hcard, hsum⟩
          have hemp : S' = ∅ := Finset.card_eq_zero.mp (by omega)
          have h0 := hsum j0 hj0; simp only [hemp, Finset.sum_empty] at h0; omega
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          -- Equivalence between `S' ⊆ I.vectors` and `S' ⊆ S` (dropping all-zero vectors)
          have hfilter_iff :
              (∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧ S'.card ≤ I.budget ∧
                  ∀ j < I.dim, I.target.getD j 0 ≤ ∑ s ∈ S', s.getD j 0) ↔
                (∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ S) ∧ S'.card ≤ I.budget ∧
                  ∀ j < I.dim, I.target.getD j 0 ≤ ∑ s ∈ S', s.getD j 0) := by
            classical
            refine ⟨fun ⟨S', hsub, hcard, hsum⟩ ↦ ?_, fun ⟨S', hsub, hcard, hsum⟩ ↦
              ⟨S', fun s hs ↦ List.mem_of_mem_filter (hsub s hs), hcard, hsum⟩⟩
            let S'' := S'.filter fun s ↦ s.any (· != 0) = true
            refine ⟨S'', fun s hs ↦ ?_, (Finset.card_filter_le _ _).trans hcard, fun j hj ↦ ?_⟩
            · obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
              exact List.mem_filter.mpr ⟨hsub s hs1, hs2⟩
            · have heq : ∑ s ∈ S'', s.getD j 0 = ∑ s ∈ S', s.getD j 0 := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hns ↦ ?_
                have hfalse : s.any (· != 0) = false :=
                  Bool.eq_false_iff.mpr (by simpa [S'', hs] using hns)
                by_cases hjs : j < s.length
                · have hall : ∀ x ∈ s, x = 0 := by simpa using hfalse
                  simp [List.getD_eq_getElem?_getD, hjs, hall s[j] (List.getElem_mem hjs)]
                · simp [List.getD_eq_getElem?_getD, hjs]
              rw [heq]; exact hsum j hj
          have hndS : S.Nodup := hnd.filter _
          by_cases h5 : S.isEmpty = true
          · have hSnil : S = [] := List.isEmpty_iff.mp h5
            simp only [h5, ↓reduceIte, iff_false_intro daNoInstance_not_mem, false_iff,
              mem_mrss_iff]
            rintro ⟨_, _, _, hex⟩
            obtain ⟨S', hsub, _, hsum⟩ := hfilter_iff.mp hex
            have hemp : S' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
              have hm := hsub s hs; rw [hSnil] at hm; exact List.not_mem_nil hm
            have h0 := hsum j0 hj0; simp only [hemp, Finset.sum_empty] at h0; omega
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            have hn1 : 1 ≤ S.length :=
              List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr h5))
            by_cases h6 : (!((List.range I.dim).all fun i ↦
                decide (I.target.getD i 0 ≤ sec2ListCoordSum S i))) = true
            · simp only [h6, ↓reduceIte, iff_false_intro daNoInstance_not_mem, false_iff,
                mem_mrss_iff]
              rintro ⟨_, _, _, hex⟩
              obtain ⟨S', hsub, _, hsum⟩ := hfilter_iff.mp hex
              classical
              have hall : ∀ i < I.dim, I.target.getD i 0 ≤ sec2ListCoordSum S i := fun i hi ↦ by
                have hsub' : S' ⊆ S.toFinset := fun s hs ↦ List.mem_toFinset.mpr (hsub s hs)
                have htot : ∑ s ∈ S.toFinset, s.getD i 0 = sec2ListCoordSum S i :=
                  List.sum_toFinset (fun s ↦ s.getD i 0) hndS
                exact (hsum i hi).trans (htot ▸ Finset.sum_le_sum_of_subset hsub')
              have hok : ((List.range I.dim).all fun i ↦
                  decide (I.target.getD i 0 ≤ sec2ListCoordSum S i)) = true := by
                simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
                exact hall
              rw [hok] at h6; cases h6
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              have hdom : ∀ i < I.dim, I.target.getD i 0 ≤ sec2ListCoordSum S i := by
                simpa [Bool.not_eq_true', List.all_eq_true, List.mem_range,
                  decide_eq_true_eq] using h6
              have hSlen : ∀ s ∈ S, s.length = I.dim := fun s hs ↦
                hVlen s (List.mem_of_mem_filter hs)
              let vec : Fin S.length → Fin I.dim → ℕ := fun s i ↦ (S[s.1]).getD i.1 0
              let tgt : Fin I.dim → ℕ := fun i ↦ I.target.getD i.1 0
              have hmax : ∀ s : Fin S.length, 1 ≤ sec2VecMax vec s := fun s ↦ by
                have hany : S[s.1].any (· != 0) = true :=
                  (List.mem_filter.mp (List.getElem_mem s.2)).2
                obtain ⟨x, hx, hne⟩ := List.any_eq_true.mp hany
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
                have hik : i < I.dim := hSlen _ (List.getElem_mem s.2) ▸ hi
                have hpos : 1 ≤ vec s ⟨i, hik⟩ := by
                  dsimp [vec]; simp only [bne_iff_ne] at hne
                  simp [List.getD_eq_getElem?_getD, hi]; omega
                exact hpos.trans (le_sec2VecMax vec s ⟨i, hik⟩)
              have hcs_eq (i : Fin I.dim) : sec2CoordSum vec i = sec2ListCoordSum S i.1 := by
                change (∑ s : Fin S.length, (S[s.1]).getD i.1 0) = (S.map fun s ↦ s.getD i.1 0).sum
                rw [← List.sum_ofFn (f := fun s : Fin S.length ↦ (S[s.1]).getD i.1 0)]
                congr 1; exact List.ext_getElem (by simp) fun r _ _ ↦ by simp
              have hM_eq : sec2TotalM vec = sec2ListM S := by
                have hm (s : Fin S.length) : sec2VecMax vec s = listMaxNat S[s.1] := by
                  have hsl := hSlen _ (List.getElem_mem s.2)
                  refine congrArg listMaxNat (List.ext_getElem (by simp [hsl]) fun i hi1 hi2 ↦ ?_)
                  have hik : i < I.dim := by simpa using hi1
                  simp [vec, hik, List.getD_eq_getElem?_getD, hi2]
                change (∑ s : Fin S.length, (sec2VecMax vec s + 1)) =
                  (S.map fun s ↦ listMaxNat s + 1).sum
                simp_rw [hm, ← List.sum_ofFn (f := fun s : Fin S.length ↦ listMaxNat S[s.1] + 1)]
                congr 1; exact List.ext_getElem (by simp) fun r _ _ ↦ by simp
              have hr_eq : sec2ListR I.dim I.budget S = sec2BudgetR I.dim I.budget vec := by
                change (I.dim + 3) * (2 * sec2ListM S) + 2 * I.dim + 6 + sec2ListM S + I.budget =
                  (I.dim + 3) * (2 * sec2TotalM vec) + 2 * I.dim + 6 + sec2TotalM vec + I.budget
                rw [hM_eq]
              let iso := sec2BuildGraph_iso I.dim I.budget S I.target htlen hSlen
              rw [mem_defensiveAlliance_iff_of_iso iso, hr_eq,
                sec2SimpleGraph_da_iff hk1 hn1 vec tgt hmax
                  (fun i ↦ (hdom i.1 i.2).trans_eq (hcs_eq i).symm),
                mem_mrss_iff, and_iff_right hnd, and_iff_right htlen, and_iff_right hVlen,
                hfilter_iff]
              have hinjS : Function.Injective (fun r : Fin S.length ↦ S[r.1]) :=
                fun a b h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hndS).mp h)
              constructor
              · rintro ⟨idx, hcard, hsum⟩
                classical
                refine ⟨idx.image (fun r : Fin S.length ↦ S[r.1]),
                  fun s hs ↦ ?_, Finset.card_image_le.trans hcard, fun j hj ↦ ?_⟩
                · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs; exact List.getElem_mem r.2
                · rw [Finset.sum_image (f := fun s : List ℕ ↦ s.getD j 0)
                    (g := fun r : Fin S.length ↦ S[r.1]) (fun a _ b _ h ↦ hinjS h)]
                  exact hsum ⟨j, hj⟩
              · rintro ⟨S', hsub, hcard, hsum⟩
                classical
                let idx : Finset (Fin S.length) := Finset.univ.filter fun r ↦ S[r.1] ∈ S'
                have himg : idx.image (fun r : Fin S.length ↦ S[r.1]) = S' := by
                  ext s; simp only [idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                    true_and]
                  refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun hs ↦ ?_⟩
                  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (hsub s hs)
                  exact ⟨⟨r, hr⟩, hs, rfl⟩
                refine ⟨idx, ?_, fun i ↦ ?_⟩
                · rw [← Finset.card_image_of_injective idx hinjS, himg]; exact hcard
                · have hs : ∑ s ∈ S', s.getD i.1 0 = ∑ r ∈ idx, vec r i := by
                    rw [← himg, Finset.sum_image fun a _ b _ h ↦ hinjS h]
                  rw [← hs]; exact hsum i.1 i.2

@[local fun_prop]
private lemma computableInPolyTime_unaryListSum :
    ComputableInPolyTime (List.sum : List ℕ → ℕ) (encList encUnary) encUnary := by
  have heq : (List.sum : List ℕ → ℕ) = fun l ↦ (l.flatMap List.range).length := by
    funext l; induction l with
    | nil => rfl
    | cons a tl ih =>
        simp only [List.sum_cons, List.flatMap_cons, List.length_append, List.length_range, ih]
  rw [heq]
  exact (length_list encUnary).comp (flatMapWithInput id' (range.comp (snd _ _)))

@[local fun_prop]
private lemma computableInPolyTime_listMaxNat :
    ComputableInPolyTime listMaxNat (encList encUnary) encUnary := by
  change ComputableInPolyTime
    (fun l : List ℕ ↦ (l.filter fun x ↦ l.all fun y ↦ decide (y ≤ x)).headD 0)
    (encList encUnary) encUnary
  refine (headD 0).comp <| filterWithInput id' <| allWithInput (fst _ _) ?_
  have hy := snd (encPair (encList encUnary) encUnary) encUnary
  have hx := (snd (encList encUnary) encUnary).comp
    (fst (encPair (encList encUnary) encUnary) encUnary)
  exact unary_le' hy hx

/-- `unaryMRSSToBipartiteDA` runs in polynomial time on unary-encoded `MRSS` instances. -/
@[fun_prop]
theorem computableInPolyTime_unaryMRSSToBipartiteDA :
    ComputableInPolyTime unaryMRSSToBipartiteDA encUnaryMRSS encBipartiteDA := by
  suffices hf : ComputableInPolyTime unaryMRSSToDABase encUnaryMRSS encDefensiveAlliance by
    rcases hf with ⟨tm, time, poly, hout⟩; exact ⟨tm, time, poly, hout⟩
  have hvecEq : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ vecEqBool p.1 p.2)
      (encPair encUnaryVec encUnaryVec) encBool := by
    unfold vecEqBool
    let encVV := encPair encUnaryVec encUnaryVec
    have hu := fst encUnaryVec encUnaryVec
    have hv := snd encUnaryVec encUnaryVec
    have hlu : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ p.1.length) encVV encUnary :=
      (length_list encUnary).comp hu
    have hlv : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ p.2.length) encVV encUnary :=
      (length_list encUnary).comp hv
    have h1 := unary_beq hlu hlv
    have h2 := allWithInput (range.comp hlu)
      (test := fun (p : List ℕ × List ℕ) (i : ℕ) ↦ p.1.getD i 0 == p.2.getD i 0)
      (by
        have hu1 := hu.comp (fst encVV encUnary)
        have hv1 := hv.comp (fst encVV encUnary)
        have hi := snd encVV encUnary
        exact unary_beq (listGetDWithInput hu1 hi 0) (listGetDWithInput hv1 hi 0))
    fun_prop
  have hkU : ComputableInPolyTime MRSSInstance.dim encUnaryMRSS encUnary := by fun_prop
  have hkpU : ComputableInPolyTime MRSSInstance.budget encUnaryMRSS encUnary := by fun_prop
  have htU : ComputableInPolyTime MRSSInstance.target encUnaryMRSS encUnaryVec := by fun_prop
  have hVU : ComputableInPolyTime MRSSInstance.vectors encUnaryMRSS encUnaryVecList := by fun_prop
  have hndB : ComputableInPolyTime (fun I : MRSSInstance ↦ !nodupVecsBool I.vectors)
      encUnaryMRSS encBool := by
    unfold nodupVecsBool
    let encVI := encPair encUnaryVec encUnary
    have hz : ComputableInPolyTime (fun I : MRSSInstance ↦ I.vectors.zipIdx)
        encUnaryMRSS (encList encVI) :=
      (ComputableInPolyTime.zipIdx encUnaryVec).comp hVU
    have hall := allWithInput hz
      (test := fun (I : MRSSInstance) (p : List ℕ × ℕ) ↦
        I.vectors.zipIdx.all fun q ↦ (p.2 == q.2) || !vecEqBool p.1 q.1) <|
      allWithInput (hz.comp (fst encUnaryMRSS encVI))
        (test := fun (p : MRSSInstance × (List ℕ × ℕ)) (q : List ℕ × ℕ) ↦
          (p.2.2 == q.2) || !vecEqBool p.2.1 q.1)
        (by
          have hp := (snd encUnaryMRSS encVI).comp (fst (encPair encUnaryMRSS encVI) encVI)
          have hq := snd (encPair encUnaryMRSS encVI) encVI
          have hidx := unary_beq ((snd encUnaryVec encUnary).comp hp)
            ((snd encUnaryVec encUnary).comp hq)
          have hve := hvecEq.comp (((fst encUnaryVec encUnary).comp hp).prod
            ((fst encUnaryVec encUnary).comp hq))
          exact bool_or' hidx (bool_not.comp hve))
    exact bool_not.comp hall
  have hwf : ComputableInPolyTime
      (fun I : MRSSInstance ↦
        !(I.target.length == I.dim && I.vectors.all fun s ↦ s.length == I.dim))
      encUnaryMRSS encBool := by
    have h1 := unary_beq ((length_list encUnary).comp htU) hkU
    have h2 := allWithInput hVU (test := fun (I : MRSSInstance) (s : List ℕ) ↦ s.length == I.dim)
      (unary_beq ((length_list encUnary).comp (snd encUnaryMRSS encUnaryVec))
        (hkU.comp (fst encUnaryMRSS encUnaryVec)))
    exact bool_not.comp (bool_and' h1 h2)
  have ht0 : ComputableInPolyTime (fun I : MRSSInstance ↦ I.target.all (· == 0))
      encUnaryMRSS encBool :=
    allWithInput htU (unary_beq (snd encUnaryMRSS encUnary) (const 0))
  have hb0 : ComputableInPolyTime (fun I : MRSSInstance ↦ I.budget == 0) encUnaryMRSS encBool :=
    unary_beq hkpU (const 0)
  let sFn (I : MRSSInstance) : List (List ℕ) := I.vectors.filter fun s ↦ s.any (· != 0)
  have hSU : ComputableInPolyTime sFn encUnaryMRSS encUnaryVecList :=
    filterWithInput hVU (test := fun (_ : MRSSInstance) (s : List ℕ) ↦ s.any (· != 0)) <|
      anyWithInput (snd encUnaryMRSS encUnaryVec)
        (test := fun (_ : MRSSInstance × List ℕ) (x : ℕ) ↦ x != 0)
        (by
          have heq := bool_not.comp
            (unary_beq (snd (encPair encUnaryMRSS encUnaryVec) encUnary) (const 0))
          exact heq.of_enc_eq fun _ ↦ rfl)
  have hcsU : ComputableInPolyTime (fun p : MRSSInstance × ℕ ↦ sec2ListCoordSum (sFn p.1) p.2)
      (encPair encUnaryMRSS encUnary) encUnary := by
    unfold sec2ListCoordSum
    refine computableInPolyTime_unaryListSum.comp <|
      mapWithInput (hSU.comp (fst encUnaryMRSS encUnary)) ?_
    have hs := snd (encPair encUnaryMRSS encUnary) encUnaryVec
    have hi := (snd encUnaryMRSS encUnary).comp
      (fst (encPair encUnaryMRSS encUnary) encUnaryVec)
    fun_prop
  have hdomB : ComputableInPolyTime
      (fun I : MRSSInstance ↦
        !((List.range I.dim).all fun i ↦ decide (I.target.getD i 0 ≤ sec2ListCoordSum (sFn I) i)))
      encUnaryMRSS encBool := by
    have hall := allWithInput (range.comp hkU)
      (test := fun (I : MRSSInstance) (i : ℕ) ↦
        decide (I.target.getD i 0 ≤ sec2ListCoordSum (sFn I) i)) <|
      unary_le' (listGetDWithInput (htU.comp (fst encUnaryMRSS encUnary))
        (snd encUnaryMRSS encUnary) 0) hcsU
    exact bool_not.comp hall
  have hMU : ComputableInPolyTime (fun I : MRSSInstance ↦ sec2ListM (sFn I))
      encUnaryMRSS encUnary := by
    unfold sec2ListM
    refine computableInPolyTime_unaryListSum.comp <|
      mapWithInput hSU (f := fun (_ : MRSSInstance) (s : List ℕ) ↦ listMaxNat s + 1) ?_
    have hm := computableInPolyTime_listMaxNat.comp (snd encUnaryMRSS encUnaryVec)
    fun_prop
  have hNU : ComputableInPolyTime (fun I : MRSSInstance ↦ 2 * sec2ListM (sFn I))
      encUnaryMRSS encUnary := unary_mul' (const 2) hMU
  have hrU : ComputableInPolyTime (fun I : MRSSInstance ↦ sec2ListR I.dim I.budget (sFn I))
      encUnaryMRSS encUnary :=
    unary_add' (unary_add' (unary_add' (unary_add'
      (unary_mul' (unary_add' hkU (const 3)) hNU)
      (unary_mul' (const 2) hkU)) (const 6)) hMU) hkpU
  have hBU : ComputableInPolyTime (fun I : MRSSInstance ↦ sec2ListStride (sFn I) I.target)
      encUnaryMRSS encUnary :=
    unary_add' (unary_add' (unary_mul' (const 4) hMU)
      (unary_mul' (const 2) (computableInPolyTime_listMaxNat.comp htU))) (const 1)
  have hGU : ComputableInPolyTime
      (fun I : MRSSInstance ↦ 2 * sec2ListR I.dim I.budget (sFn I) + 2)
      encUnaryMRSS encUnary := unary_add' (unary_mul' (const 2) hrU) (const 2)
  have hvuU : ComputableInPolyTime (fun p : MRSSInstance × ℕ ↦ sec2ListVu (sFn p.1) p.1.target p.2)
      (encPair encUnaryMRSS encUnary) encUnary :=
    unary_sub'
      (unary_add' (unary_mul' (const 2) (hNU.comp (fst encUnaryMRSS encUnary)))
        (unary_mul' (const 2)
          (listGetDWithInput (htU.comp (fst encUnaryMRSS encUnary))
            (snd encUnaryMRSS encUnary) 0)))
      hcsU
  have hBB : ComputableInPolyTime (fun I : MRSSInstance ↦ sec2ListStride (sFn I) I.target)
      encUnaryMRSS encNat := unary_to_binary.comp hBU
  have hGB : ComputableInPolyTime
      (fun I : MRSSInstance ↦ 2 * sec2ListR I.dim I.budget (sFn I) + 2)
      encUnaryMRSS encNat := unary_to_binary.comp hGU
  have hnU : ComputableInPolyTime (fun I : MRSSInstance ↦ (sFn I).length) encUnaryMRSS encUnary :=
    (length_list encUnaryVec).comp hSU
  have hk3R : ComputableInPolyTime (fun I : MRSSInstance ↦ List.range (I.dim + 3))
      encUnaryMRSS (encList encUnary) := range.comp (unary_add' hkU (const 3))
  have hrNP : ComputableInPolyTime
      (fun p : MRSSInstance × ℕ ↦ List.range (2 * sec2ListM (sFn p.1)))
      (encPair encUnaryMRSS encUnary) (encList encUnary) :=
    range.comp (hNU.comp (fst encUnaryMRSS encUnary))
  have hrGP : ComputableInPolyTime
      (fun p : MRSSInstance × ℕ ↦ List.range (2 * sec2ListR p.1.dim p.1.budget (sFn p.1) + 2))
      (encPair encUnaryMRSS encNat) (encList encUnary) :=
    range.comp (hGU.comp (fst encUnaryMRSS encNat))
  have hsq1V : ComputableInPolyTime
      (fun I : MRSSInstance ↦
        ((List.range 3).map fun j ↦ 7 + 16 * j) ++
        ((List.range (I.dim + 5)).map fun l ↦ 8 + 16 * l))
      encUnaryMRSS (encList encNat) :=
    listAppend' (const _) <|
      mapWithInput (range.comp (unary_add' hkU (const 5)))
        (f := fun (_ : MRSSInstance) (l : ℕ) ↦ 8 + 16 * l)
        (binary_add' (const 8) (binary_mul' (const 16)
          (unary_to_binary.comp (snd encUnaryMRSS encUnary))))
  have hsq2V : ComputableInPolyTime
      (fun I : MRSSInstance ↦
        let N := 2 * sec2ListM (sFn I)
        let B := sec2ListStride (sFn I) I.target
        ((List.range (I.dim + 3)).flatMap fun p ↦
          (List.range N).map fun j ↦ 9 + 16 * (p * B + j)) ++
        ((List.range I.dim).flatMap fun i ↦
          (List.range (sec2ListVu (sFn I) I.target i)).map fun j ↦ 10 + 16 * (i * B + j)) ++
        ((List.range 3).flatMap fun f ↦
          (List.range (2 * N)).map fun j ↦ 11 + 16 * (f * B + j)))
      encUnaryMRSS (encList encNat) := by
    let encPU := encPair encUnaryMRSS encUnary
    have hpB := (unary_to_binary.comp (snd encUnaryMRSS encUnary)).comp (fst encPU encUnary)
    have hjB := unary_to_binary.comp (snd encPU encUnary)
    have hbP := hBB.comp ((fst encUnaryMRSS encUnary).comp (fst encPU encUnary))
    have hstep (c : ℕ) := binary_add' (const c)
      (binary_mul' (const 16) (binary_add' (binary_mul' hpB hbP) hjB))
    have hvp := flatMapWithInput hk3R
      (f := fun (I : MRSSInstance) (p : ℕ) ↦
        (List.range (2 * sec2ListM (sFn I))).map fun j ↦
          9 + 16 * (p * sec2ListStride (sFn I) I.target + j)) <|
      mapWithInput hrNP
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          9 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)) (hstep 9)
    have hvu := flatMapWithInput (range.comp hkU)
      (f := fun (I : MRSSInstance) (i : ℕ) ↦
        (List.range (sec2ListVu (sFn I) I.target i)).map fun j ↦
          10 + 16 * (i * sec2ListStride (sFn I) I.target + j)) <|
      mapWithInput (range.comp hvuU)
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          10 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)) (hstep 10)
    have hr2NP : ComputableInPolyTime
        (fun p : MRSSInstance × ℕ ↦ List.range (2 * (2 * sec2ListM (sFn p.1))))
        encPU (encList encUnary) :=
      range.comp (unary_mul' (const 2) (hNU.comp (fst encUnaryMRSS encUnary)))
    have hvf := flatMapWithInput
      (range.comp (const (3 : ℕ) : ComputableInPolyTime _ encUnaryMRSS encUnary))
      (f := fun (I : MRSSInstance) (f : ℕ) ↦
        (List.range (2 * (2 * sec2ListM (sFn I)))).map fun j ↦
          11 + 16 * (f * sec2ListStride (sFn I) I.target + j)) <|
      mapWithInput hr2NP
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          11 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)) (hstep 11)
    exact listAppend' (listAppend' hvp hvu) hvf
  have hmsU : ComputableInPolyTime
      (fun p : MRSSInstance × ℕ ↦ listMaxNat ((sFn p.1).getD p.2 []) + 1)
      (encPair encUnaryMRSS encUnary) encUnary :=
    unary_add' (computableInPolyTime_listMaxNat.comp
      (listGetDWithInput (hSU.comp (fst encUnaryMRSS encUnary))
        (snd encUnaryMRSS encUnary) [])) (const 1)
  have hverts : ComputableInPolyTime
      (fun I : MRSSInstance ↦ (sec2BuildGraph I.dim I.budget (sFn I) I.target).vertices)
      encUnaryMRSS (encList encNat) := by
    dsimp only [sec2BuildGraph]
    let encPU := encPair encUnaryMRSS encUnary
    let encPN := encPair encUnaryMRSS encNat
    have hpB := (unary_to_binary.comp (snd encUnaryMRSS encUnary)).comp (fst encPU encUnary)
    have hjB := unary_to_binary.comp (snd encPU encUnary)
    have hbP := hBB.comp ((fst encUnaryMRSS encUnary).comp (fst encPU encUnary))
    have hstep (c : ℕ) := binary_add' (const c)
      (binary_mul' (const 16) (binary_add' (binary_mul' hpB hbP) hjB))
    have hu2 := unary_to_binary.comp (snd encUnaryMRSS encUnary)
    have hringV := mapWithInput hk3R (f := fun (_ : MRSSInstance) (p : ℕ) ↦ 16 * p)
      (binary_mul' (const 16) hu2)
    have hh0V := mapWithInput hk3R (f := fun (_ : MRSSInstance) (p : ℕ) ↦ 1 + 16 * p)
      (binary_add' (const 1) (binary_mul' (const 16) hu2))
    have hhpV := flatMapWithInput hk3R
      (f := fun (I : MRSSInstance) (p : ℕ) ↦
        (List.range (2 * sec2ListM (sFn I))).map fun j ↦
          2 + 16 * (p * sec2ListStride (sFn I) I.target + j)) <|
      mapWithInput hrNP
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          2 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)) (hstep 2)
    have hxsV := mapWithInput (range.comp hnU) (f := fun (_ : MRSSInstance) (s : ℕ) ↦ 3 + 16 * s)
      (binary_add' (const 3) (binary_mul' (const 16) hu2))
    have hysV := mapWithInput (range.comp hnU) (f := fun (_ : MRSSInstance) (s : ℕ) ↦ 4 + 16 * s)
      (binary_add' (const 4) (binary_mul' (const 16) hu2))
    have hasV := flatMapWithInput (range.comp hnU)
      (f := fun (I : MRSSInstance) (s : ℕ) ↦
        (List.range (listMaxNat ((sFn I).getD s []) + 1)).map fun j ↦
          5 + 16 * (s * sec2ListStride (sFn I) I.target + j)) <|
      mapWithInput (range.comp hmsU)
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          5 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)) (hstep 5)
    have hbsV := flatMapWithInput (range.comp hnU)
      (f := fun (I : MRSSInstance) (s : ℕ) ↦
        (List.range (listMaxNat ((sFn I).getD s []) + 1)).map fun j ↦
          6 + 16 * (s * sec2ListStride (sFn I) I.target + j)) <|
      mapWithInput (range.comp hmsU)
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          6 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)) (hstep 6)
    have hcN := (snd encUnaryMRSS encNat).comp (fst encPN encUnary)
    have hgN := unary_to_binary.comp (snd encPN encUnary)
    have hgszN := hGB.comp ((fst encUnaryMRSS encNat).comp (fst encPN encUnary))
    have hgStep (c : ℕ) := binary_add' (const c)
      (binary_mul' (const 16) (binary_add' (binary_mul' hcN hgszN) hgN))
    have hg1V := flatMapWithInput hsq1V
      (f := fun (I : MRSSInstance) (c : ℕ) ↦
        (List.range (2 * sec2ListR I.dim I.budget (sFn I) + 2)).map fun g ↦
          14 + 16 * (c * (2 * sec2ListR I.dim I.budget (sFn I) + 2) + g)) <|
      mapWithInput hrGP
        (f := fun (p : MRSSInstance × ℕ) (g : ℕ) ↦
          14 + 16 * (p.2 * (2 * sec2ListR p.1.dim p.1.budget (sFn p.1) + 2) + g)) (hgStep 14)
    have hg2V := flatMapWithInput hsq2V
      (f := fun (I : MRSSInstance) (c : ℕ) ↦
        (List.range (2 * sec2ListR I.dim I.budget (sFn I) + 2)).map fun g ↦
          15 + 16 * (c * (2 * sec2ListR I.dim I.budget (sFn I) + 2) + g)) <|
      mapWithInput hrGP
        (f := fun (p : MRSSInstance × ℕ) (g : ℕ) ↦
          15 + 16 * (p.2 * (2 * sec2ListR p.1.dim p.1.budget (sFn p.1) + 2) + g)) (hgStep 15)
    exact listAppend' (listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
      (listAppend' (listAppend' (listAppend' (listAppend'
        (listAppend' hringV hh0V) hhpV) hxsV) hysV) hasV) hbsV) hsq1V) hsq2V)
        (const ([12, 13] : List ℕ))) hg1V) hg2V
  have hedges : ComputableInPolyTime
      (fun I : MRSSInstance ↦ (sec2BuildGraph I.dim I.budget (sFn I) I.target).edges)
      encUnaryMRSS (encList (encPair encNat encNat)) := by
    dsimp only [sec2BuildGraph]
    let encPU := encPair encUnaryMRSS encUnary
    let encPN := encPair encUnaryMRSS encNat
    let encC := encPair encNat encNat
    have hpB := (unary_to_binary.comp (snd encUnaryMRSS encUnary)).comp (fst encPU encUnary)
    have hjB := unary_to_binary.comp (snd encPU encUnary)
    have hIP := (fst encUnaryMRSS encUnary).comp (fst encPU encUnary)
    have hbP := hBB.comp hIP
    have hstep (c : ℕ) := binary_add' (const c)
      (binary_mul' (const 16) (binary_add' (binary_mul' hpB hbP) hjB))
    have hringHpE : ComputableInPolyTime _ encUnaryMRSS (encList encC) :=
      flatMapWithInput hk3R
        (f := fun (I : MRSSInstance) (q : ℕ) ↦
          let qn := if q + 1 == I.dim + 3 then 0 else q + 1
          (List.range (2 * sec2ListM (sFn I))).flatMap fun j ↦
            let h := 2 + 16 * (q * sec2ListStride (sFn I) I.target + j)
            [(16 * q, h), (16 * qn, h), (1 + 16 * q, h),
             (7, h), (7 + 16, h), (7 + 32, h)]) <|
        flatMapWithInput hrNP
          (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
            let qn := if p.2 + 1 == p.1.dim + 3 then 0 else p.2 + 1
            let h := 2 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)
            [(16 * p.2, h), (16 * qn, h), (1 + 16 * p.2, h),
             (7, h), (7 + 16, h), (7 + 32, h)])
          (by
            have hqU := (snd encUnaryMRSS encUnary).comp (fst encPU encUnary)
            have hk1 := hkU.comp hIP
            have hqnB := ite'
              (unary_beq (unary_add' hqU (const 1)) (unary_add' hk1 (const 3)))
              (const 0) (unary_to_binary.comp (unary_add' hqU (const 1)))
            have hh := hstep 2
            exact cons' ((binary_mul' (const 16) hpB).prod hh) <|
              cons' ((binary_mul' (const 16) hqnB).prod hh) <|
              cons' ((binary_add' (const 1) (binary_mul' (const 16) hpB)).prod hh) <|
              cons' ((const 7).prod hh) <|
              cons' ((const (7 + 16)).prod hh) <|
              cons' ((const (7 + 32)).prod hh) (const []))
    have hvpE := flatMapWithInput hk3R
      (f := fun (I : MRSSInstance) (p : ℕ) ↦
        (List.range (2 * sec2ListM (sFn I))).map fun j ↦
          (1 + 16 * p, 9 + 16 * (p * sec2ListStride (sFn I) I.target + j))) <|
      mapWithInput hrNP
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          (1 + 16 * p.2, 9 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)))
        ((binary_add' (const 1) (binary_mul' (const 16) hpB)).prod (hstep 9))
    have hvuE := flatMapWithInput (range.comp hkU)
      (f := fun (I : MRSSInstance) (i : ℕ) ↦
        (List.range (sec2ListVu (sFn I) I.target i)).map fun j ↦
          (16 * i, 10 + 16 * (i * sec2ListStride (sFn I) I.target + j))) <|
      mapWithInput (range.comp hvuU)
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          (16 * p.2, 10 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)))
        ((binary_mul' (const 16) hpB).prod (hstep 10))
    have hr2NP : ComputableInPolyTime
        (fun p : MRSSInstance × ℕ ↦ List.range (2 * (2 * sec2ListM (sFn p.1))))
        encPU (encList encUnary) :=
      range.comp (unary_mul' (const 2) (hNU.comp (fst encUnaryMRSS encUnary)))
    have hvfE := flatMapWithInput
      (range.comp (const (3 : ℕ) : ComputableInPolyTime _ encUnaryMRSS encUnary))
      (f := fun (I : MRSSInstance) (f : ℕ) ↦
        (List.range (2 * (2 * sec2ListM (sFn I)))).map fun j ↦
          (16 * (I.dim + f), 11 + 16 * (f * sec2ListStride (sFn I) I.target + j))) <|
      mapWithInput hr2NP
        (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
          (16 * (p.1.dim + p.2), 11 + 16 * (p.2 * sec2ListStride (sFn p.1) p.1.target + j)))
        ((binary_mul' (const 16) (binary_add' (unary_to_binary.comp (hkU.comp hIP)) hpB)).prod
          (hstep 11))
    have hstarE : ComputableInPolyTime _ encUnaryMRSS (encList encC) :=
      flatMapWithInput (range.comp hnU)
        (f := fun (I : MRSSInstance) (s : ℕ) ↦
          let sv := (sFn I).getD s []
          let B := sec2ListStride (sFn I) I.target
          let k := I.dim
          (List.range (listMaxNat sv + 1)).flatMap fun j ↦
            let a := 5 + 16 * (s * B + j)
            let b := 6 + 16 * (s * B + j)
            let cU := (List.range k).filter fun i ↦ decide (j < sv.getD i 0)
            [(3 + 16 * s, a), (4 + 16 * s, b),
             (16 * k, a), (16 * (k + 1), a), (16 * (k + 2), a),
             (16 * k, b), (16 * (k + 1), b), (16 * (k + 2), b)] ++
            (cU.map fun i ↦ (16 * i, a)) ++
            ((List.range (cU.length + 5)).map fun l ↦ (8 + 16 * l, a))) <|
        flatMapWithInput (range.comp hmsU)
          (f := fun (p : MRSSInstance × ℕ) (j : ℕ) ↦
            let sv := (sFn p.1).getD p.2 []
            let B := sec2ListStride (sFn p.1) p.1.target
            let k := p.1.dim
            let a := 5 + 16 * (p.2 * B + j)
            let b := 6 + 16 * (p.2 * B + j)
            let cU := (List.range k).filter fun i ↦ decide (j < sv.getD i 0)
            [(3 + 16 * p.2, a), (4 + 16 * p.2, b),
             (16 * k, a), (16 * (k + 1), a), (16 * (k + 2), a),
             (16 * k, b), (16 * (k + 1), b), (16 * (k + 2), b)] ++
            (cU.map fun i ↦ (16 * i, a)) ++
            ((List.range (cU.length + 5)).map fun l ↦ (8 + 16 * l, a)))
          (by
            let encQ := encPair encPU encUnary
            have hsU := (snd encUnaryMRSS encUnary).comp (fst encPU encUnary)
            have hk1 := hkU.comp hIP
            have hkB := unary_to_binary.comp hk1
            have haB := hstep 5
            have hbB := hstep 6
            have hsv := listGetDWithInput (hSU.comp hIP) hsU []
            have hcU := filterWithInput (range.comp hk1)
              (test := fun (q : (MRSSInstance × ℕ) × ℕ) (i : ℕ) ↦
                decide (q.2 < ((sFn q.1.1).getD q.1.2 []).getD i 0)) <|
              unary_lt' ((snd encPU encUnary).comp (fst encQ encUnary))
                (listGetDWithInput (hsv.comp (fst encQ encUnary)) (snd encQ encUnary) 0)
            have hmap1 := mapWithInput hcU
              (f := fun (q : (MRSSInstance × ℕ) × ℕ) (i : ℕ) ↦
                (16 * i, 5 + 16 * (q.1.2 * sec2ListStride (sFn q.1.1) q.1.1.target + q.2)))
              ((binary_mul' (const 16) (unary_to_binary.comp (snd encQ encUnary))).prod
                (haB.comp (fst encQ encUnary)))
            have hlen5 := unary_add' ((length_list encUnary).comp hcU) (const 5)
            have hmap2 := mapWithInput (range.comp hlen5)
              (f := fun (q : (MRSSInstance × ℕ) × ℕ) (l : ℕ) ↦
                (8 + 16 * l, 5 + 16 * (q.1.2 * sec2ListStride (sFn q.1.1) q.1.1.target + q.2)))
              ((binary_add' (const 8) (binary_mul' (const 16)
                  (unary_to_binary.comp (snd encQ encUnary)))).prod
                (haB.comp (fst encQ encUnary)))
            have hk0B := binary_mul' (const 16) hkB
            have hk1B := binary_mul' (const 16) (binary_add' hkB (const 1))
            have hk2B := binary_mul' (const 16) (binary_add' hkB (const 2))
            have hhd :=
              cons' ((binary_add' (const 3) (binary_mul' (const 16) hpB)).prod haB) <|
              cons' ((binary_add' (const 4) (binary_mul' (const 16) hpB)).prod hbB) <|
              cons' (hk0B.prod haB) <| cons' (hk1B.prod haB) <| cons' (hk2B.prod haB) <|
              cons' (hk0B.prod hbB) <| cons' (hk1B.prod hbB) <| cons' (hk2B.prod hbB) (const [])
            exact listAppend' (listAppend' hhd hmap1) hmap2)
    have hcN := (snd encUnaryMRSS encNat).comp (fst encPN encUnary)
    have hgN := unary_to_binary.comp (snd encPN encUnary)
    have hgszN := hGB.comp ((fst encUnaryMRSS encNat).comp (fst encPN encUnary))
    have hgStep (c : ℕ) := binary_add' (const c)
      (binary_mul' (const 16) (binary_add' (binary_mul' hcN hgszN) hgN))
    have hg1E := flatMapWithInput hsq1V
      (f := fun (I : MRSSInstance) (c : ℕ) ↦
        (List.range (2 * sec2ListR I.dim I.budget (sFn I) + 2)).flatMap fun g ↦
          let z := 14 + 16 * (c * (2 * sec2ListR I.dim I.budget (sFn I) + 2) + g)
          [(c, z), (13, z)]) <|
      flatMapWithInput hrGP
        (f := fun (p : MRSSInstance × ℕ) (g : ℕ) ↦
          let z := 14 + 16 * (p.2 * (2 * sec2ListR p.1.dim p.1.budget (sFn p.1) + 2) + g)
          [(p.2, z), (13, z)])
        (cons' (hcN.prod (hgStep 14)) (cons' ((const 13).prod (hgStep 14)) (const [])))
    have hg2E := flatMapWithInput hsq2V
      (f := fun (I : MRSSInstance) (c : ℕ) ↦
        (List.range (2 * sec2ListR I.dim I.budget (sFn I) + 2)).flatMap fun g ↦
          let z := 15 + 16 * (c * (2 * sec2ListR I.dim I.budget (sFn I) + 2) + g)
          [(z, c), (z, 12)]) <|
      flatMapWithInput hrGP
        (f := fun (p : MRSSInstance × ℕ) (g : ℕ) ↦
          let z := 15 + 16 * (p.2 * (2 * sec2ListR p.1.dim p.1.budget (sFn p.1) + 2) + g)
          [(z, p.2), (z, 12)])
        (cons' ((hgStep 15).prod hcN) (cons' ((hgStep 15).prod (const 12)) (const [])))
    exact listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
      (listAppend' hringHpE hvpE) hvuE) hvfE) hstarE) hg1E) hg2E
  have hmain : ComputableInPolyTime
      (fun I : MRSSInstance ↦
        (⟨sec2BuildGraph I.dim I.budget (sFn I) I.target,
          sec2ListR I.dim I.budget (sFn I)⟩ : DefensiveAllianceInstance))
      encUnaryMRSS encDefensiveAlliance :=
    computableInPolyTime_defensiveAllianceMk (encGraph_mk_polyTime hverts hedges)
      (unary_to_binary.comp hrU)
  unfold unaryMRSSToDABase
  exact ite' hndB (const daNoInstance) <| ite' hwf (const daNoInstance) <|
    ite' ht0 (const daYesInstance) <| ite' hb0 (const daNoInstance) <|
    ite' ((listIsEmpty' encUnaryVec).comp hSU) (const daNoInstance) <|
    ite' hdomB (const daNoInstance) hmain

/-! ### 4. Theorem 1 (``, L277–280) and Theorem 2 (L834–846) -/

/-- Polynomial-time FPT reduction from unary `MRSS` parameterized by `k + k'` to bipartite
`Defensive Alliance` parameterized by vertex-deletion number into trees of height at most `2`. -/
theorem fptReducible_unaryMRSS_bipartiteDA :
    FPTReducible encUnaryMRSS encBipartiteDA mrssParam bipartiteTreeHeightTwoDeletionParam
      MRSS BipartiteDefensiveAlliance :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_unaryMRSSToBipartiteDA
    (h := fun p ↦ 3 * p + 16) unaryMRSSToBipartiteDA_param_le
    fun I ↦ (unaryMRSSToBipartiteDA_mem_iff I).symm

/-- **Theorem 1 (Bipartite Form)** (`October2021DA.tex`, ``, L277–280):
`Defensive Alliance` is `W[1]`-hard when parameterized by the size of a vertex deletion set into
trees of height at most `2`, even when restricted to bipartite graphs. -/
theorem theorem1_bipartite_w1Hard_treeHeightTwoDeletion :
    WHard 1 encBipartiteDA bipartiteTreeHeightTwoDeletionParam BipartiteDefensiveAlliance :=
  unaryMRSS_w1Hard.trans fptReducible_unaryMRSS_bipartiteDA

/-- **Theorem 1 (General Graphs)** (`October2021DA.tex`, ``, L277–280):
`Defensive Alliance` is `W[1]`-hard when parameterized by the size of a vertex deletion set into
trees of height at most `2`. -/
theorem theorem1_w1Hard_treeHeightTwoDeletion :
    WHard 1 encDefensiveAlliance treeHeightTwoDeletionParam DefensiveAlliance :=
  theorem1_bipartite_w1Hard_treeHeightTwoDeletion.trans
    (fptReducible_bipartite_to_general treeHeightTwoDeletionParam)

/-- **Theorem 2(a), Bipartite** (`October2021DA.tex`, L834–846): `Defensive Alliance` restricted to
bipartite graphs is `W[1]`-hard when parameterized by the feedback vertex set number. -/
theorem theorem2_bipartite_w1Hard_fvs :
    WHard 1 encBipartiteDA bipartiteFvsParam BipartiteDefensiveAlliance :=
  theorem1_bipartite_w1Hard_treeHeightTwoDeletion.trans <|
    fptReducible_of_param_le (g := id) fun I ↦
      feedbackVertexNumber_le_forestHeightDeletionNum I.base.graph.induced 2

/-- **Theorem 2(a), General** (`October2021DA.tex`, L834–846): `Defensive Alliance` is `W[1]`-hard
when parameterized by the feedback vertex set number. -/
theorem theorem2_w1Hard_fvs :
    WHard 1 encDefensiveAlliance fvsParam DefensiveAlliance :=
  theorem2_bipartite_w1Hard_fvs.trans (fptReducible_bipartite_to_general fvsParam)

/-- **Theorem 2(b), Bipartite — Treewidth** (`October2021DA.tex`, L834–846): `Defensive Alliance`
restricted to bipartite graphs is `W[1]`-hard when parameterized by the treewidth of the input
graph. -/
theorem theorem2_bipartite_w1Hard_treewidth :
    WHard 1 encBipartiteDA bipartiteTreewidthParam BipartiteDefensiveAlliance :=
  theorem1_bipartite_w1Hard_treeHeightTwoDeletion.trans <|
    fptReducible_of_param_le (g := fun d ↦ d + 3) fun I ↦
      PaperLib.SimpleGraph.treewidth_le_forestHeightDeletionNum_add I.base.graph.induced 2

/-- **Theorem 2(b), General — Treewidth** (`October2021DA.tex`, L834–846): `Defensive Alliance` is
`W[1]`-hard when parameterized by the treewidth of the input graph. -/
theorem theorem2_w1Hard_treewidth :
    WHard 1 encDefensiveAlliance treewidthParam DefensiveAlliance :=
  theorem2_bipartite_w1Hard_treewidth.trans (fptReducible_bipartite_to_general treewidthParam)

/-- **Theorem 2(b), Bipartite — Clique-width** (`October2021DA.tex`, L834–846):
`Defensive Alliance` restricted to bipartite graphs is `W[1]`-hard when parameterized by the
clique-width of the input graph. -/
theorem theorem2_bipartite_w1Hard_cliqueWidth :
    WHard 1 encBipartiteDA bipartiteCliqueWidthParam BipartiteDefensiveAlliance :=
  theorem1_bipartite_w1Hard_treeHeightTwoDeletion.trans <|
    fptReducible_of_param_le (g := fun d ↦ 3 * 2 ^ d) fun I ↦
      cliqueWidthNumber_le_of_treeHeightTwoDeletionNumber I.base.graph.induced

/-- **Theorem 2(b), General — Clique-width** (`October2021DA.tex`, L834–846): `Defensive Alliance`
is `W[1]`-hard when parameterized by the clique-width of the input graph. -/
theorem theorem2_w1Hard_cliqueWidth :
    WHard 1 encDefensiveAlliance cliqueWidthParam DefensiveAlliance :=
  theorem2_bipartite_w1Hard_cliqueWidth.trans (fptReducible_bipartite_to_general cliqueWidthParam)

/-- **Theorem 2(c), Bipartite — Pathwidth** (`October2021DA.tex`, L834–846): `Defensive Alliance`
restricted to bipartite graphs is `W[1]`-hard when parameterized by the pathwidth of the input
graph. -/
theorem theorem2_bipartite_w1Hard_pathwidth :
    WHard 1 encBipartiteDA bipartitePathwidthParam BipartiteDefensiveAlliance :=
  theorem1_bipartite_w1Hard_treeHeightTwoDeletion.trans <|
    fptReducible_of_param_le (g := fun d ↦ d + 3) fun I ↦
      PaperLib.SimpleGraph.pathwidth_le_forestHeightDeletionNum_add I.base.graph.induced 2

/-- **Theorem 2(c), General — Pathwidth** (`October2021DA.tex`, L834–846): `Defensive Alliance` is
`W[1]`-hard when parameterized by the pathwidth of the input graph. -/
theorem theorem2_w1Hard_pathwidth :
    WHard 1 encDefensiveAlliance pathwidthParam DefensiveAlliance :=
  theorem2_bipartite_w1Hard_pathwidth.trans (fptReducible_bipartite_to_general pathwidthParam)

/-- **Theorem 2(c), Bipartite — Treedepth** (`October2021DA.tex`, L834–846): `Defensive Alliance`
restricted to bipartite graphs is `W[1]`-hard when parameterized by the treedepth of the input
graph. -/
theorem theorem2_bipartite_w1Hard_treedepth :
    WHard 1 encBipartiteDA bipartiteTreedepthParam BipartiteDefensiveAlliance :=
  theorem1_bipartite_w1Hard_treeHeightTwoDeletion.trans <|
    fptReducible_of_param_le (g := fun d ↦ d + 3) fun I ↦
      PaperLib.SimpleGraph.eliminationDepth_le_forestHeightDeletionNum_add
        I.base.graph.induced 2

/-- **Theorem 2(c), General — Treedepth** (`October2021DA.tex`, L834–846): `Defensive Alliance` is
`W[1]`-hard when parameterized by the treedepth of the input graph. -/
theorem theorem2_w1Hard_treedepth :
    WHard 1 encDefensiveAlliance treedepthParam DefensiveAlliance :=
  theorem2_bipartite_w1Hard_treedepth.trans (fptReducible_bipartite_to_general treedepthParam)

end Papers.arxiv_2111_05545
