module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.PiecewiseLinear

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Ring.Basic

/-!
# Section 6.1 (continued): Polynomial-Time PLB Verification and Evaluation

This module proves **Observation 21 (`obs:plb-poly`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* `Papers.arxiv_2112_11607.isValidBijectionBool_iff_isPLBijection`: exact semantic equivalence
  between the executable validator `PLMap.isValidBijectionBool` and `IsPLBijection`.
* `Papers.arxiv_2112_11607.obs_plb_poly`: polynomial-time computability of
  `PLMap.isValidBijectionBool`, `PLMap.eval`, and `PLMap.evalInv`.
-/

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Part 1: Semantic correctness of `PLMap.isValidBijectionBool` -/

private theorem insertPiece_perm (p : PLPiece) (ps : List PLPiece) :
    (insertPiece p ps).Perm (p :: ps) := by
  induction ps with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
    simp only [insertPiece_cons]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)

private theorem sortPieces_perm (ps : List PLPiece) : (sortPieces ps).Perm ps := by
  induction ps with
  | nil => exact List.Perm.refl _
  | cons p ps ih => exact (insertPiece_perm p _).trans (List.Perm.cons p ih)

private theorem insertPiece_pairwise_lo (p : PLPiece) {ps : List PLPiece}
    (h : ps.Pairwise fun a b => a.lo ≤ b.lo) :
    (insertPiece p ps).Pairwise fun a b => a.lo ≤ b.lo := by
  induction ps with
  | nil => simp [insertPiece_nil]
  | cons q qs ih =>
    rw [List.pairwise_cons] at h
    simp only [insertPiece_cons]
    split_ifs with hpq
    · rw [List.pairwise_cons]
      refine ⟨fun r hr => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hpq
      · exact le_trans hpq (h.1 r hr')
    · rw [List.pairwise_cons]
      refine ⟨fun r hr => ?_, ih h.2⟩
      have hmem := (insertPiece_perm p qs).subset hr
      rcases List.mem_cons.mp hmem with rfl | hr'
      · omega
      · exact h.1 r hr'

private theorem sortPieces_pairwise_lo (ps : List PLPiece) :
    (sortPieces ps).Pairwise fun a b => a.lo ≤ b.lo := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih => exact insertPiece_pairwise_lo p ih

private theorem piecesCoverAux_props {cur domHi : ℤ} {ps : List PLPiece}
    (h : piecesCoverAux cur ps domHi = true) :
    cur ≤ domHi ∧
    (∀ p ∈ ps, cur ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ domHi) ∧
    (∀ x, cur ≤ x → x < domHi → ∃ p ∈ ps, p.lo ≤ x ∧ x < p.hi) ∧
    (ps.Pairwise fun p q => p.hi ≤ q.lo) := by
  induction ps generalizing cur with
  | nil =>
    simp only [piecesCoverAux_nil, decide_eq_true_eq] at h
    subst h
    exact ⟨le_rfl, fun _ hm => (by cases hm), fun _ h1 h2 => (by omega), List.Pairwise.nil⟩
  | cons p ps ih =>
    simp only [piecesCoverAux_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlo, hlt⟩, hrest⟩ := h
    obtain ⟨hle, hmem, hcov, hpw⟩ := ih hrest
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by omega, hlt, hle⟩
      · have := hmem q hq'; exact ⟨by omega, this.2.1, this.2.2⟩
    · intro x hx1 hx2
      by_cases hxp : x < p.hi
      · exact ⟨p, List.mem_cons_self, by omega, hxp⟩
      · obtain ⟨q, hq, hq1, hq2⟩ := hcov x (by omega) hx2
        exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
    · rw [List.pairwise_cons]
      exact ⟨fun q hq => (hmem q hq).1, hpw⟩

private theorem piecesCoverAux_of_sorted {cur domHi : ℤ} {ps : List PLPiece}
    (hle : cur ≤ domHi)
    (hsorted : ps.Pairwise fun p q => p.lo ≤ q.lo)
    (hin : ∀ p ∈ ps, cur ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ domHi)
    (hcov : ∀ x, cur ≤ x → x < domHi → ∃ p ∈ ps, p.lo ≤ x ∧ x < p.hi)
    (hdisj : ps.Pairwise fun p q => ∀ x, ¬ (p.lo ≤ x ∧ x < p.hi ∧ q.lo ≤ x ∧ x < q.hi)) :
    piecesCoverAux cur ps domHi = true := by
  induction ps generalizing cur with
  | nil =>
    simp only [piecesCoverAux_nil, decide_eq_true_eq]
    by_contra hne
    obtain ⟨p, hp, _⟩ := hcov cur le_rfl (by omega)
    cases hp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hsorted hdisj
    have hp := hin p List.mem_cons_self
    have hp_lo : p.lo = cur := by
      by_contra hne
      obtain ⟨q, hq, hq1, hq2⟩ := hcov cur le_rfl (by omega)
      rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · have := hsorted.1 q hq'; omega
    have hdisj_hi : ∀ q ∈ ps, p.hi ≤ q.lo := by
      intro q hq
      by_contra hlt
      have h1 := hsorted.1 q hq
      have h2 := hin q (List.mem_cons_of_mem _ hq)
      exact hdisj.1 q hq q.lo ⟨by omega, by omega, le_rfl, h2.2.1⟩
    simp only [piecesCoverAux_cons, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hp_lo, hp.2.1⟩, ih hp.2.2 hsorted.2 ?_ ?_ hdisj.2⟩
    · intro q hq
      have hq' := hin q (List.mem_cons_of_mem _ hq)
      exact ⟨hdisj_hi q hq, hq'.2.1, hq'.2.2⟩
    · intro x hx1 hx2
      obtain ⟨q, hq, hq1, hq2⟩ := hcov x (by omega) hx2
      rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · exact ⟨q, hq', hq1, hq2⟩

private theorem validIn_iff (domLo domHi : ℤ) (p : PLPiece) :
    p.validIn domLo domHi = true ↔
      p.lo < p.hi ∧ (p.a ≠ 0 ∨ p.hi = p.lo + 1) ∧
      ∀ x, p.lo ≤ x → x < p.hi → domLo ≤ p.apply x ∧ p.apply x < domHi := by
  rw [PLPiece.validIn_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  simp only [PLPiece.apply_def]
  constructor
  · rintro ⟨hlt, hinj, h1, h2, h3, h4⟩
    refine ⟨hlt, hinj, fun x hx1 hx2 => ?_⟩
    rcases le_or_gt 0 p.a with ha | ha <;> constructor <;> nlinarith
  · rintro ⟨hlt, hinj, hmap⟩
    have hlo := hmap p.lo le_rfl hlt
    have hhi := hmap (p.hi - 1) (by omega) (by omega)
    exact ⟨hlt, hinj, hlo.1, hlo.2, hhi.1, hhi.2⟩

private theorem pairwiseDisjointImages_iff (ps : List PLPiece)
    (hinj : ∀ p ∈ ps, p.a ≠ 0 ∨ p.hi = p.lo + 1) :
    pairwiseDisjointImages ps = true ↔ ps.Pairwise (fun p q => Disjoint p.imageSet q.imageSet) := by
  induction ps with
  | nil => simp [pairwiseDisjointImages_nil]
  | cons p ps ih =>
    simp only [pairwiseDisjointImages_cons, Bool.and_eq_true,
      List.all_eq_true, Bool.not_eq_true',
      List.pairwise_cons]
    have hp := hinj p List.mem_cons_self
    have hrest : ∀ q ∈ ps, q.a ≠ 0 ∨ q.hi = q.lo + 1 :=
      fun q hq => hinj q (List.mem_cons_of_mem _ hq)
    rw [ih hrest]
    refine and_congr_left fun _ => forall₂_congr fun q hq => ?_
    have hq' := hrest q hq
    rw [Set.disjoint_left]
    constructor
    · intro hf y hy1 hy2
      have ht := (PLPiece.imagesIntersect_eq_true_iff p q hp hq').mpr ⟨y, hy1, hy2⟩
      rw [hf] at ht; cases ht
    · intro hdisj
      by_contra hne
      have ht : p.imagesIntersect q = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨y, hy1, hy2⟩ := (PLPiece.imagesIntersect_eq_true_iff p q hp hq').mp ht
      exact hdisj hy1 hy2

private theorem pairwise_symm_perm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l₁ l₂ : List α} (hp : l₁.Perm l₂) (h : l₁.Pairwise R) :
    l₂.Pairwise R := by
  induction hp with
  | nil => exact List.Pairwise.nil
  | cons x hp' ih =>
    rw [List.pairwise_cons] at h ⊢
    exact ⟨fun y hy => h.1 y (hp'.symm.subset hy), ih h.2⟩
  | swap x y l =>
    rw [List.pairwise_cons, List.pairwise_cons] at h ⊢
    refine ⟨fun z hz => ?_, fun z hz => h.1 z (List.mem_cons_of_mem _ hz), h.2.2⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hsym _ _ (h.1 x List.mem_cons_self)
    · exact h.2.1 z hz'
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h)

/-- Exact semantic equivalence between `PLMap.isValidBijectionBool` and `IsPLBijection`. -/
public theorem isValidBijectionBool_iff_isPLBijection (T : PLMap) :
    T.isValidBijectionBool = true ↔ IsPLBijection T := by
  simp only [PLMap.isValidBijectionBool_def, IsPLBijection_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hle, hcov⟩, hval⟩, hdisjImg⟩
    obtain ⟨_, hmem_s, hcov_s, hpw_s⟩ := piecesCoverAux_props hcov
    have hperm := sortPieces_perm T.pieces
    have hdisjDom_s : (sortPieces T.pieces).Pairwise
        (fun p q => ∀ x, ¬ (p.lo ≤ x ∧ x < p.hi ∧ q.lo ≤ x ∧ x < q.hi)) :=
      hpw_s.imp fun hpq x hx => by omega
    have hdisjDom : T.pieces.Pairwise
        (fun p q => ∀ x, ¬ (p.lo ≤ x ∧ x < p.hi ∧ q.lo ≤ x ∧ x < q.hi)) :=
      pairwise_symm_perm (fun _ _ h x hx => h x ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩) hperm hdisjDom_s
    have hval' : ∀ p ∈ T.pieces, p.lo < p.hi ∧ (p.a ≠ 0 ∨ p.hi = p.lo + 1) ∧
        ∀ x, p.lo ≤ x → x < p.hi → T.domLo ≤ p.apply x ∧ p.apply x < T.domHi :=
      fun p hp => (validIn_iff T.domLo T.domHi p).mp (hval p hp)
    have hpwImg := (pairwiseDisjointImages_iff T.pieces fun p hp => (hval' p hp).2.1).mp hdisjImg
    refine ⟨hle, fun p hp => ?_, fun x hx1 hx2 => ?_, hdisjDom.and hpwImg⟩
    · have hs := hmem_s p (hperm.symm.subset hp)
      have hv := hval' p hp
      exact ⟨hs.1, hs.2.1, hs.2.2, hv.2.1, hv.2.2⟩
    · obtain ⟨p, hp, h1, h2⟩ := hcov_s x hx1 hx2
      exact ⟨p, hperm.subset hp, h1, h2⟩
  · rintro ⟨hle, hmem, hcov, hpw⟩
    have hperm := sortPieces_perm T.pieces
    have hpwDom : T.pieces.Pairwise
        (fun p q => ∀ x, ¬ (p.lo ≤ x ∧ x < p.hi ∧ q.lo ≤ x ∧ x < q.hi)) := hpw.imp fun h => h.1
    have hpwImg : T.pieces.Pairwise (fun p q => Disjoint p.imageSet q.imageSet) :=
      hpw.imp fun h => h.2
    have hpwDom_s := pairwise_symm_perm
      (fun _ _ h x hx => h x ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩) hperm.symm hpwDom
    refine ⟨⟨⟨hle, piecesCoverAux_of_sorted hle (sortPieces_pairwise_lo T.pieces)
      (fun p hp => by have h := hmem p (hperm.subset hp); exact ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun x hx1 hx2 => by
        obtain ⟨p, hp, h1, h2⟩ := hcov x hx1 hx2
        exact ⟨p, hperm.symm.subset hp, h1, h2⟩)
      hpwDom_s⟩,
      fun p hp => (validIn_iff T.domLo T.domHi p).mpr
        ⟨(hmem p hp).2.1, (hmem p hp).2.2.2.1, (hmem p hp).2.2.2.2⟩⟩,
      (pairwiseDisjointImages_iff T.pieces fun p hp => (hmem p hp).2.2.2.1).mpr hpwImg⟩

/-! ### Part 2: Polynomial-time certificates and Observation 21 (`obs:plb-poly`) -/

private theorem computableInPolyTime_pieceApply :
    ComputableInPolyTime (fun p : PLPiece × ℤ => p.1.apply p.2)
      (encPair encPLPiece encIntBin) encIntBin := by
  simp only [PLPiece.apply_def]
  fun_prop

private theorem computableInPolyTime_pieceContains :
    ComputableInPolyTime (fun p : PLPiece × ℤ => p.1.contains p.2)
      (encPair encPLPiece encIntBin) encBool := by
  have h1 : ComputableInPolyTime (fun p : PLPiece × ℤ => decide (p.1.lo ≤ p.2))
      (encPair encPLPiece encIntBin) encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun p : PLPiece × ℤ => decide (p.2 < p.1.hi))
      (encPair encPLPiece encIntBin) encBool := by fun_prop
  exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun _ => rfl

/-- Exact integer quotient `d / a` in polynomial time when `a ≠ 0` and `a ∣ d`. -/
private def exactIntDiv (d a : ℤ) : ℤ :=
  let q := d.natAbs / a.natAbs
  let neg := xor (decide (d < 0)) (decide (a < 0))
  if neg then -(q : ℤ) else (q : ℤ)

private theorem exactIntDiv_eq_ediv {d a : ℤ} (ha : a ≠ 0) (hdvd : d % a = 0) :
    exactIntDiv d a = d / a := by
  have hd : a ∣ d := Int.dvd_of_emod_eq_zero hdvd
  have hmul_abs : a.natAbs * (d.natAbs / a.natAbs) = d.natAbs :=
    Nat.mul_div_cancel' (Int.natAbs_dvd_natAbs.mpr hd)
  have hmul : a * exactIntDiv d a = d := by
    unfold exactIntDiv
    dsimp only
    rcases lt_trichotomy d 0 with hd0 | rfl | hd0 <;> rcases lt_trichotomy a 0 with ha0 | rfl | ha0
    · have ha' : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_lt ha0)
      have hd' : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt hd0)
      have hcast : (a.natAbs : ℤ) * ((d.natAbs / a.natAbs : ℕ) : ℤ) = (d.natAbs : ℤ) := by
        exact_mod_cast hmul_abs
      simp only [hd0, ha0, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · exact absurd rfl ha
    · have ha' : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha0)
      have hd' : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt hd0)
      have hcast : (a.natAbs : ℤ) * ((d.natAbs / a.natAbs : ℕ) : ℤ) = (d.natAbs : ℤ) := by
        exact_mod_cast hmul_abs
      simp only [hd0, not_lt_of_gt ha0, decide_true, decide_false, Bool.xor_false, ↓reduceIte]
      nlinarith
    · simp
    · exact absurd rfl ha
    · simp
    · have ha' : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_lt ha0)
      have hd' : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (le_of_lt hd0)
      have hcast : (a.natAbs : ℤ) * ((d.natAbs / a.natAbs : ℕ) : ℤ) = (d.natAbs : ℤ) := by
        exact_mod_cast hmul_abs
      simp only [not_lt_of_gt hd0, ha0, decide_false, decide_true, Bool.false_xor, ↓reduceIte]
      nlinarith
    · exact absurd rfl ha
    · have ha' : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha0)
      have hd' : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (le_of_lt hd0)
      have hcast : (a.natAbs : ℤ) * ((d.natAbs / a.natAbs : ℕ) : ℤ) = (d.natAbs : ℤ) := by
        exact_mod_cast hmul_abs
      simp only [not_lt_of_gt hd0, not_lt_of_gt ha0, decide_false, Bool.xor_self,
        Bool.false_eq_true, ↓reduceIte]
      nlinarith
  exact (Int.mul_ediv_cancel_left (exactIntDiv d a) ha).symm.trans (congrArg (· / a) hmul)

private theorem computableInPolyTime_exactIntDiv :
    ComputableInPolyTime (fun p : ℤ × ℤ => exactIntDiv p.1 p.2)
      (encPair encIntBin encIntBin) encIntBin := by
  have hq : ComputableInPolyTime (fun p : ℤ × ℤ => ((p.1.natAbs / p.2.natAbs : ℕ) : ℤ))
      (encPair encIntBin encIntBin) encIntBin := by fun_prop
  have hneg : ComputableInPolyTime (fun p : ℤ × ℤ => xor (decide (p.1 < 0)) (decide (p.2 < 0)))
      (encPair encIntBin encIntBin) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
      (fun b : Bool × Bool => xor b.1 b.2)).comp
      ((ComputableInPolyTime.intBin_isNeg.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.intBin_isNeg.comp (ComputableInPolyTime.snd _ _)))
  exact (ComputableInPolyTime.ite hneg (ComputableInPolyTime.intBin_neg.comp hq) hq).of_enc_eq
    fun _ => rfl

private theorem emod_eq_zero_iff_natAbs_mod_eq_zero (d a : ℤ) :
    d % a = 0 ↔ d.natAbs % a.natAbs = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.natAbs_dvd_natAbs, Nat.dvd_iff_mod_eq_zero]

private theorem computableInPolyTime_intBin_dvd :
    ComputableInPolyTime (fun p : ℤ × ℤ => decide (p.1 % p.2 = 0))
      (encPair encIntBin encIntBin) encBool := by
  have h : ComputableInPolyTime (fun p : ℤ × ℤ => decide (p.1.natAbs % p.2.natAbs = 0))
      (encPair encIntBin encIntBin) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.snd _ _))))
      (ComputableInPolyTime.const (encOut := encNat) 0)
  refine h.of_enc_eq fun p => congrArg encBool ?_
  simp only [decide_eq_decide]
  exact emod_eq_zero_iff_natAbs_mod_eq_zero p.1 p.2

private theorem computableInPolyTime_invApplyPair :
    ComputableInPolyTime
      (fun p : PLPiece × ℤ => ((p.1.invApply? p.2).isSome, (p.1.invApply? p.2).getD 0))
      (encPair encPLPiece encIntBin) (encPair encBool encIntBin) := by
  have hlo : ComputableInPolyTime (fun p : PLPiece × ℤ => p.1.lo)
      (encPair encPLPiece encIntBin) encIntBin := by fun_prop
  have hhi : ComputableInPolyTime (fun p : PLPiece × ℤ => p.1.hi)
      (encPair encPLPiece encIntBin) encIntBin := by fun_prop
  have ha : ComputableInPolyTime (fun p : PLPiece × ℤ => p.1.a)
      (encPair encPLPiece encIntBin) encIntBin := by fun_prop
  have hb : ComputableInPolyTime (fun p : PLPiece × ℤ => p.1.b)
      (encPair encPLPiece encIntBin) encIntBin := by fun_prop
  have hy : ComputableInPolyTime (fun p : PLPiece × ℤ => p.2)
      (encPair encPLPiece encIntBin) encIntBin := ComputableInPolyTime.snd _ _
  have hlt := ComputableInPolyTime.intBin_lt.comp (hlo.prod hhi)
  have ha0 := ComputableInPolyTime.decide_eq' ha
    (ComputableInPolyTime.const (encOut := encIntBin) 0)
  have hlo1 := ComputableInPolyTime.intBin_add.comp
    (hlo.prod (ComputableInPolyTime.const (encOut := encIntBin) 1))
  have hhi1 := ComputableInPolyTime.decide_eq' hhi hlo1
  have hyb := ComputableInPolyTime.decide_eq' hy hb
  have hc0 := ComputableInPolyTime.bool_and.comp (hhi1.prod hyb)
  have hdiff := ComputableInPolyTime.intBin_sub.comp (hy.prod hb)
  have hdvd := computableInPolyTime_intBin_dvd.comp (hdiff.prod ha)
  have hx := computableInPolyTime_exactIntDiv.comp (hdiff.prod ha)
  have hxlo := ComputableInPolyTime.intBin_le.comp (hlo.prod hx)
  have hxhi := ComputableInPolyTime.intBin_lt.comp (hx.prod hhi)
  have hxr := ComputableInPolyTime.bool_and.comp (hxlo.prod hxhi)
  have hnone : ComputableInPolyTime (fun _ : PLPiece × ℤ => (false, (0 : ℤ)))
      (encPair encPLPiece encIntBin) (encPair encBool encIntBin) :=
    ComputableInPolyTime.const (false, (0 : ℤ))
  have hbr0 := ComputableInPolyTime.ite hc0 ((ComputableInPolyTime.const true).prod hlo) hnone
  have hbr1 := ComputableInPolyTime.ite hdvd
    (ComputableInPolyTime.ite hxr ((ComputableInPolyTime.const true).prod hx) hnone) hnone
  have hall := ComputableInPolyTime.ite hlt (ComputableInPolyTime.ite ha0 hbr0 hbr1) hnone
  refine hall.of_enc_eq fun p => congrArg (encPair encBool encIntBin) ?_
  rw [PLPiece.invApply?_def]
  dsimp only [Function.comp_def]
  by_cases h1 : p.1.lo < p.1.hi
  · simp only [h1, decide_true, ↓reduceIte]
    by_cases h2 : p.1.a = 0
    · simp only [h2, decide_true, ↓reduceIte]
      by_cases h3 : p.1.hi = p.1.lo + 1 ∧ p.2 = p.1.b
      · simp [h3]
      · have hf : (decide (p.1.hi = p.1.lo + 1) && decide (p.2 = p.1.b)) = false := by
          rw [Bool.and_eq_false_iff]
          simp only [decide_eq_false_iff_not]
          tauto
        simp [h3, hf]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (p.2 - p.1.b) % p.1.a = 0
      · simp only [h3, decide_true, ↓reduceIte, exactIntDiv_eq_ediv h2 h3]
        by_cases h4 : p.1.lo ≤ (p.2 - p.1.b) / p.1.a ∧ (p.2 - p.1.b) / p.1.a < p.1.hi
        · simp [h4]
        · have hf : (decide (p.1.lo ≤ (p.2 - p.1.b) / p.1.a) &&
              decide ((p.2 - p.1.b) / p.1.a < p.1.hi)) = false := by
            rw [Bool.and_eq_false_iff]
            simp only [decide_eq_false_iff_not]
            tauto
          simp [h4, hf]
      · simp [h3]
  · simp [h1]

private theorem computableInPolyTime_imageAP :
    ComputableInPolyTime PLPiece.imageAP encPLPiece
      (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))) := by
  have hpos : ComputableInPolyTime (fun p : PLPiece => decide (0 < p.a)) encPLPiece encBool := by
    fun_prop
  have h1 : ComputableInPolyTime
      (fun p : PLPiece => (p.a, p.b, p.a * p.lo + p.b, p.a * (p.hi - 1) + p.b))
      encPLPiece (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))) := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun p : PLPiece => (-p.a, p.b, p.a * (p.hi - 1) + p.b, p.a * p.lo + p.b))
      encPLPiece (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))) := by
    fun_prop
  refine (ComputableInPolyTime.ite hpos h1 h2).of_enc_eq fun p => ?_
  congr 1; simp only [PLPiece.imageAP_def]; by_cases h : 0 < p.a <;> simp [h]

private theorem modInv_eq_gcdA_mod {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (k : ℤ) :
    let g : ℤ := (Int.gcd m n : ℤ)
    let P : ℤ := (m * n) / g
    let gNat := Nat.gcd m.toNat n.toNat
    let inv := BinaryGcd.modInv (m.toNat / gNat) (n.toNat / gNat)
    P ∣ m * (k * (inv : ℤ)) - m * (k * Int.gcdA m n) := by
  intro g P gNat inv
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm)
  have hn_nat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn)
  have hg_eq : Int.gcd m n = gNat := by
    dsimp only [gNat, Int.gcd]
    have h1 : m.natAbs = m.toNat := by omega
    have h2 : n.natAbs = n.toNat := by omega
    rw [h1, h2]
  have hg_pos : 0 < gNat := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgm_nat : gNat ∣ m.toNat := Nat.gcd_dvd_left _ _
  have hgn_nat : gNat ∣ n.toNat := Nat.gcd_dvd_right _ _
  set m' := m.toNat / gNat
  set n' := n.toNat / gNat
  have hm'_eq : gNat * m' = m.toNat := Nat.mul_div_cancel' hgm_nat
  have hn'_eq : gNat * n' = n.toNat := Nat.mul_div_cancel' hgn_nat
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.gcd_le_right _ (by omega)) hg_pos
  have hcop : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hP_eq : P = m * (n' : ℤ) := by
    dsimp only [P, g]
    rw [hg_eq]
    have hmul : m * n = (gNat : ℤ) * (m * (n' : ℤ)) := by
      have : (n : ℤ) = (gNat : ℤ) * (n' : ℤ) := by
        rw [← hn_nat]; exact_mod_cast hn'_eq.symm
      rw [this]; ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by omega)]
  have hmod1 : m' * inv ≡ 1 [MOD n'] :=
    BinaryGcd.mul_modInv_modEq_one (m := n') (a := m') hn'_pos hcop
  have hndvd_nat : (n' : ℤ) ∣ (m' : ℤ) * (inv : ℤ) - 1 := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
    have h1 : ((m' * inv : ℕ) : ℤ) % (n' : ℤ) = ((1 : ℕ) : ℤ) % (n' : ℤ) := by
      exact_mod_cast hmod1
    push_cast at h1
    rw [h1, sub_self, Int.zero_emod]
  have hbez : m * Int.gcdA m n + n * Int.gcdB m n = g := (Int.gcd_eq_gcd_ab m n).symm
  have hmZ : m = (gNat : ℤ) * (m' : ℤ) := by rw [← hm_nat]; exact_mod_cast hm'_eq.symm
  have hnZ : n = (gNat : ℤ) * (n' : ℤ) := by rw [← hn_nat]; exact_mod_cast hn'_eq.symm
  have hgZ : g = (gNat : ℤ) := by dsimp [g]; rw [hg_eq]
  have hbez_mul : (gNat : ℤ) * ((m' : ℤ) * Int.gcdA m n + (n' : ℤ) * Int.gcdB m n) =
      (gNat : ℤ) * 1 := by
    calc (gNat : ℤ) * ((m' : ℤ) * Int.gcdA m n + (n' : ℤ) * Int.gcdB m n)
        = ((gNat : ℤ) * (m' : ℤ)) * Int.gcdA m n + ((gNat : ℤ) * (n' : ℤ)) * Int.gcdB m n := by
          ring
      _ = m * Int.gcdA m n + n * Int.gcdB m n := by rw [← hmZ, ← hnZ]
      _ = g := hbez
      _ = (gNat : ℤ) * 1 := by rw [hgZ, mul_one]
  have hbez' : (m' : ℤ) * Int.gcdA m n + (n' : ℤ) * Int.gcdB m n = 1 :=
    mul_left_cancel₀ (by omega : (gNat : ℤ) ≠ 0) hbez_mul
  have hndvd_bez : (n' : ℤ) ∣ (m' : ℤ) * Int.gcdA m n - 1 :=
    ⟨-Int.gcdB m n, by linarith⟩
  have hndvd_diff : (n' : ℤ) ∣ (m' : ℤ) * ((inv : ℤ) - Int.gcdA m n) := by
    have h := dvd_sub hndvd_nat hndvd_bez
    simpa [sub_sub_sub_cancel_right, mul_sub] using h
  have hcopZ : IsCoprime (n' : ℤ) (m' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hndvd : (n' : ℤ) ∣ (inv : ℤ) - Int.gcdA m n := hcopZ.dvd_of_dvd_mul_left hndvd_diff
  obtain ⟨t, ht⟩ := hndvd
  rw [hP_eq]
  refine ⟨k * t, ?_⟩
  have : (inv : ℤ) = Int.gcdA m n + (n' : ℤ) * t := by linarith
  rw [this]; ring

private theorem computableInPolyTime_imagesIntersect :
    ComputableInPolyTime (fun p : PLPiece × PLPiece => p.1.imagesIntersect p.2)
      (encPair encPLPiece encPLPiece) encBool := by
  have hp1 : ComputableInPolyTime (fun p : PLPiece × PLPiece => p.1)
      (encPair encPLPiece encPLPiece) encPLPiece := ComputableInPolyTime.fst _ _
  have hp2 : ComputableInPolyTime (fun p : PLPiece × PLPiece => p.2)
      (encPair encPLPiece encPLPiece) encPLPiece := ComputableInPolyTime.snd _ _
  have hemp1 : ComputableInPolyTime (fun p : PLPiece × PLPiece => decide (p.1.hi ≤ p.1.lo))
      (encPair encPLPiece encPLPiece) encBool := by fun_prop
  have hemp2 : ComputableInPolyTime (fun p : PLPiece × PLPiece => decide (p.2.hi ≤ p.2.lo))
      (encPair encPLPiece encPLPiece) encBool := by fun_prop
  have hemp := ComputableInPolyTime.bool_or.comp (hemp1.prod hemp2)
  have ha1_val : ComputableInPolyTime (fun p : PLPiece × PLPiece => p.1.a)
      (encPair encPLPiece encPLPiece) encIntBin := by fun_prop
  have ha2_val : ComputableInPolyTime (fun p : PLPiece × PLPiece => p.2.a)
      (encPair encPLPiece encPLPiece) encIntBin := by fun_prop
  have hb1_val : ComputableInPolyTime (fun p : PLPiece × PLPiece => p.1.b)
      (encPair encPLPiece encPLPiece) encIntBin := by fun_prop
  have hb2_val : ComputableInPolyTime (fun p : PLPiece × PLPiece => p.2.b)
      (encPair encPLPiece encPLPiece) encIntBin := by fun_prop
  have ha1 := ComputableInPolyTime.decide_eq' ha1_val
    (ComputableInPolyTime.const (encOut := encIntBin) 0)
  have ha2 := ComputableInPolyTime.decide_eq' ha2_val
    (ComputableInPolyTime.const (encOut := encIntBin) 0)
  have hinv1 := (ComputableInPolyTime.fst _ _).comp
    (computableInPolyTime_invApplyPair.comp (hp2.prod hb1_val))
  have hinv2 := (ComputableInPolyTime.fst _ _).comp
    (computableInPolyTime_invApplyPair.comp (hp1.prod hb2_val))
  have hap1 := computableInPolyTime_imageAP.comp hp1
  have hap2 := computableInPolyTime_imageAP.comp hp2
  have hm := (ComputableInPolyTime.fst _ _).comp hap1
  have hr1 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hap1)
  have hl1 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hap1))
  have hu1 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hap1))
  have hn := (ComputableInPolyTime.fst _ _).comp hap2
  have hr2 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hap2)
  have hl2 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hap2))
  have hu2 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hap2))
  have hL : ComputableInPolyTime
      (fun p : PLPiece × PLPiece => max p.1.imageAP.2.2.1 p.2.imageAP.2.2.1)
      (encPair encPLPiece encPLPiece) encIntBin :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.intBin_le.comp (hl1.prod hl2)) hl2 hl1)
      |>.of_enc_eq fun p => congrArg encIntBin (by
        dsimp only [Function.comp_def]; by_cases h : p.1.imageAP.2.2.1 ≤ p.2.imageAP.2.2.1
        · simp [h]
        · simp [h, max_eq_left (le_of_not_ge h)])
  have hR : ComputableInPolyTime
      (fun p : PLPiece × PLPiece => min p.1.imageAP.2.2.2 p.2.imageAP.2.2.2)
      (encPair encPLPiece encPLPiece) encIntBin :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.intBin_le.comp (hu1.prod hu2)) hu1 hu2)
      |>.of_enc_eq fun p => congrArg encIntBin (by
        dsimp only [Function.comp_def]; by_cases h : p.1.imageAP.2.2.2 ≤ p.2.imageAP.2.2.2
        · simp [h]
        · simp [h, min_eq_right (le_of_not_ge h)])
  have hRL := ComputableInPolyTime.intBin_lt.comp (hR.prod hL)
  have hmNat := ComputableInPolyTime.intBin_toNat.comp hm
  have hnNat := ComputableInPolyTime.intBin_toNat.comp hn
  have hgNat := ComputableInPolyTime.binary_gcd.comp (hmNat.prod hnNat)
  have hgInt := ComputableInPolyTime.intBin_natCast.comp hgNat
  have hrDiff := ComputableInPolyTime.intBin_sub.comp (hr2.prod hr1)
  have hmodg := computableInPolyTime_intBin_dvd.comp (hrDiff.prod hgInt)
  have hk := computableInPolyTime_exactIntDiv.comp (hrDiff.prod hgInt)
  have hm' := ComputableInPolyTime.binary_div.comp (hmNat.prod hgNat)
  have hn' := ComputableInPolyTime.binary_div.comp (hnNat.prod hgNat)
  have hinv := ComputableInPolyTime.binary_modInv.comp (hm'.prod hn')
  have hinvInt := ComputableInPolyTime.intBin_natCast.comp hinv
  have hy0' := ComputableInPolyTime.intBin_add.comp
    (hr1.prod (ComputableInPolyTime.intBin_mul.comp
      (hm.prod (ComputableInPolyTime.intBin_mul.comp (hk.prod hinvInt)))))
  have hPNat := ComputableInPolyTime.binary_mul.comp (hmNat.prod hn')
  have hrem := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.intBin_emodNat.comp
      ((ComputableInPolyTime.intBin_sub.comp (hy0'.prod hL)).prod hPNat))
  have hmain := ComputableInPolyTime.intBin_le.comp
    ((ComputableInPolyTime.intBin_add.comp (hL.prod hrem)).prod hR)
  have hcore := ComputableInPolyTime.ite hRL (.const false)
    (ComputableInPolyTime.ite hmodg hmain (.const false))
  have hall := ComputableInPolyTime.ite hemp (.const false)
    (ComputableInPolyTime.ite ha1 hinv1 (ComputableInPolyTime.ite ha2 hinv2 hcore))
  refine hall.of_enc_eq fun p => congrArg encBool ?_
  simp only [PLPiece.imagesIntersect_def]
  dsimp only [Function.comp_def]
  by_cases h1 : p.1.hi ≤ p.1.lo ∨ p.2.hi ≤ p.2.lo
  · have hb : (decide (p.1.hi ≤ p.1.lo) || decide (p.2.hi ≤ p.2.lo)) = true := by
      rcases h1 with h | h <;> simp [h]
    simp [h1, hb]
  · have hb : (decide (p.1.hi ≤ p.1.lo) || decide (p.2.hi ≤ p.2.lo)) = false := by
      push Not at h1; simp [not_le.mpr h1.1, not_le.mpr h1.2]
    simp only [h1, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : p.1.a = 0
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : p.2.a = 0
      · simp [h3]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hm_pos' : 0 < p.1.imageAP.1 := by
          dsimp [PLPiece.imageAP_def]; split_ifs <;> omega
        have hn_pos' : 0 < p.2.imageAP.1 := by
          dsimp [PLPiece.imageAP_def]; split_ifs <;> omega
        have hcore_eq : ∀ (m r1 l1 u1 n r2 l2 u2 : ℤ), 0 < m → 0 < n →
            (if min u1 u2 < max l1 l2 then false
             else if (r2 - r1) % (Int.gcd m n : ℤ) ≠ 0 then false
             else decide (max l1 l2 + (r1 + m * ((r2 - r1) / (Int.gcd m n : ℤ) *
                 Int.gcdA m n) - max l1 l2) % (m * n / (Int.gcd m n : ℤ)) ≤ min u1 u2)) =
            (if decide (min u1 u2 < max l1 l2) = true then false
             else if decide ((r2 - r1) % (Nat.gcd m.toNat n.toNat : ℤ) = 0) = true then
               decide (max l1 l2 + ((r1 + m * (exactIntDiv (r2 - r1)
                 (Nat.gcd m.toNat n.toNat : ℤ) *
                 (BinaryGcd.modInv (m.toNat / Nat.gcd m.toNat n.toNat)
                   (n.toNat / Nat.gcd m.toNat n.toNat) : ℤ)) - max l1 l2) %
                 ((m.toNat * (n.toNat / Nat.gcd m.toNat n.toNat) : ℕ) : ℤ)).toNat ≤
                 min u1 u2)
             else false) := by
          intro m r1 l1 u1 n r2 l2 u2 hm_pos hn_pos
          have hg_eq : (Int.gcd m n : ℤ) = (Nat.gcd m.toNat n.toNat : ℤ) := by
            simp only [Int.gcd, Nat.cast_inj]
            congr 1 <;> omega
          by_cases hRL' : min u1 u2 < max l1 l2
          · simp only [hRL', decide_true, ↓reduceIte]
          · simp only [hRL', decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hmod : (r2 - r1) % (Int.gcd m n : ℤ) = 0
            · have hmod' : (r2 - r1) % (Nat.gcd m.toNat n.toNat : ℤ) = 0 := by rwa [← hg_eq]
              simp only [hmod, hmod', ne_eq, not_true_eq_false, decide_true, ↓reduceIte]
              have hg_pos : (Int.gcd m n : ℤ) ≠ 0 := by
                have : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n (by omega)
                omega
              have hk_eq : exactIntDiv (r2 - r1) (Nat.gcd m.toNat n.toNat : ℤ) =
                  (r2 - r1) / (Int.gcd m n : ℤ) := by
                rw [← hg_eq, exactIntDiv_eq_ediv hg_pos hmod]
              simp only [hk_eq]
              set k := (r2 - r1) / (Int.gcd m n : ℤ)
              set P := m * n / (Int.gcd m n : ℤ)
              have hP_eq : ((m.toNat * (n.toNat / Nat.gcd m.toNat n.toNat) : ℕ) : ℤ) = P := by
                dsimp only [P]
                rw [hg_eq]
                have hgn : Nat.gcd m.toNat n.toNat ∣ n.toNat := Nat.gcd_dvd_right _ _
                have hmZ : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
                have hnZ : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn_pos)
                have hmul : m * n = (Nat.gcd m.toNat n.toNat : ℤ) *
                    ((m.toNat * (n.toNat / Nat.gcd m.toNat n.toNat) : ℕ) : ℤ) := by
                  rw [← hmZ, ← hnZ]
                  have hnat : m.toNat * n.toNat =
                      Nat.gcd m.toNat n.toNat *
                        (m.toNat * (n.toNat / Nat.gcd m.toNat n.toNat)) := by
                    calc m.toNat * n.toNat
                        = m.toNat * (Nat.gcd m.toNat n.toNat *
                            (n.toNat / Nat.gcd m.toNat n.toNat)) := by
                          rw [Nat.mul_div_cancel' hgn]
                      _ = Nat.gcd m.toNat n.toNat *
                            (m.toNat * (n.toNat / Nat.gcd m.toNat n.toNat)) := by ring
                  exact_mod_cast hnat
                rw [hmul, Int.mul_ediv_cancel_left _ (by rw [← hg_eq]; exact hg_pos)]
              have hP_pos : 0 < P := by
                rw [← hP_eq]
                have h1 : 0 < m.toNat := by omega
                have h2 : 0 < n.toNat / Nat.gcd m.toNat n.toNat :=
                  Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_left _ h1)
                exact_mod_cast Nat.mul_pos h1 h2
              rw [hP_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
              have hdvd := modInv_eq_gcdA_mod hm_pos hn_pos k
              obtain ⟨t, ht⟩ := hdvd
              have hmod_eq :
                  (r1 + m * (k * (BinaryGcd.modInv (m.toNat / Nat.gcd m.toNat n.toNat)
                    (n.toNat / Nat.gcd m.toNat n.toNat) : ℤ)) - max l1 l2) % P =
                  (r1 + m * (k * Int.gcdA m n) - max l1 l2) % P := by
                have hsub :
                    r1 + m * (k * (BinaryGcd.modInv (m.toNat / Nat.gcd m.toNat n.toNat)
                      (n.toNat / Nat.gcd m.toNat n.toNat) : ℤ)) - max l1 l2 =
                    (r1 + m * (k * Int.gcdA m n) - max l1 l2) + P * t := by linarith
                rw [hsub, Int.add_mul_emod_self_left]
              rw [hmod_eq]
            · have hmod' : (r2 - r1) % (Nat.gcd m.toNat n.toNat : ℤ) ≠ 0 := by rwa [← hg_eq]
              simp only [hmod, hmod', ne_eq, not_false_eq_true, decide_false, Bool.false_eq_true,
                ↓reduceIte]
        exact hcore_eq p.1.imageAP.1 p.1.imageAP.2.1 p.1.imageAP.2.2.1 p.1.imageAP.2.2.2
          p.2.imageAP.1 p.2.imageAP.2.1 p.2.imageAP.2.2.1 p.2.imageAP.2.2.2 hm_pos' hn_pos'

private theorem computableInPolyTime_validIn :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × PLPiece => p.2.validIn p.1.1 p.1.2)
      (encPair (encPair encIntBin encIntBin) encPLPiece) encBool := by
  have hdLo : ComputableInPolyTime (fun p : (ℤ × ℤ) × PLPiece => p.1.1)
      (encPair (encPair encIntBin encIntBin) encPLPiece) encIntBin := by fun_prop
  have hdHi : ComputableInPolyTime (fun p : (ℤ × ℤ) × PLPiece => p.1.2)
      (encPair (encPair encIntBin encIntBin) encPLPiece) encIntBin := by fun_prop
  have hp : ComputableInPolyTime (fun p : (ℤ × ℤ) × PLPiece => p.2)
      (encPair (encPair encIntBin encIntBin) encPLPiece) encPLPiece := by fun_prop
  have hlo : ComputableInPolyTime (fun p : (ℤ × ℤ) × PLPiece => p.2.lo)
      (encPair (encPair encIntBin encIntBin) encPLPiece) encIntBin := by fun_prop
  have hhi : ComputableInPolyTime (fun p : (ℤ × ℤ) × PLPiece => p.2.hi)
      (encPair (encPair encIntBin encIntBin) encPLPiece) encIntBin := by fun_prop
  have ha : ComputableInPolyTime (fun p : (ℤ × ℤ) × PLPiece => p.2.a)
      (encPair (encPair encIntBin encIntBin) encPLPiece) encIntBin := by fun_prop
  have h1 := ComputableInPolyTime.intBin_lt.comp (hlo.prod hhi)
  have h2a := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_eq' ha (ComputableInPolyTime.const (encOut := encIntBin) 0))
  have h2b := ComputableInPolyTime.decide_eq' hhi
    (ComputableInPolyTime.intBin_add.comp
      (hlo.prod (ComputableInPolyTime.const (encOut := encIntBin) 1)))
  have h2 := ComputableInPolyTime.bool_or.comp (h2a.prod h2b)
  have hapLo := computableInPolyTime_pieceApply.comp (hp.prod hlo)
  have hapHi := computableInPolyTime_pieceApply.comp
    (hp.prod (ComputableInPolyTime.intBin_sub.comp
      (hhi.prod (ComputableInPolyTime.const (encOut := encIntBin) 1))))
  have h3 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.intBin_le.comp (hdLo.prod hapLo)).prod
      (ComputableInPolyTime.intBin_lt.comp (hapLo.prod hdHi)))
  have h4 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.intBin_le.comp (hdLo.prod hapHi)).prod
      (ComputableInPolyTime.intBin_lt.comp (hapHi.prod hdHi)))
  refine (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)).of_enc_eq fun _ => rfl

private theorem sortPieces_eq_insertionSort (ps : List PLPiece) :
    sortPieces ps = ps.insertionSort (fun a b => a.lo ≤ b.lo) := by
  induction ps with
  | nil => simp [sortPieces_def, List.insertionSort_nil]
  | cons p ps ih =>
    have hins : ∀ l : List PLPiece,
        insertPiece p l = List.orderedInsert (fun a b => a.lo ≤ b.lo) p l := fun l => by
      induction l with
      | nil => simp [insertPiece_nil, List.orderedInsert_nil]
      | cons q qs ihq =>
        simp only [insertPiece_cons, List.orderedInsert_cons, ihq]
    simp only [sortPieces_def, List.foldr_cons, List.insertionSort_cons]
    rw [← sortPieces_def, ih, hins]

private theorem piecesCoverAux_eq_flat (cur domHi : ℤ) (ps : List PLPiece) :
    piecesCoverAux cur ps domHi =
      if ps.isEmpty then decide (cur = domHi)
      else
        decide ((ps.headD default).lo = cur) &&
        decide ((ps.reverse.headD default).hi = domHi) &&
        ps.all (fun p => decide (p.lo < p.hi)) &&
        (ps.zip ps.tail).all (fun pq => decide (pq.1.hi = pq.2.lo)) := by
  induction ps generalizing cur with
  | nil => simp [piecesCoverAux_nil]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp [piecesCoverAux_nil, piecesCoverAux_cons, Bool.and_assoc, Bool.and_comm,
        Bool.and_left_comm]
    | cons q qs =>
      have ih' : piecesCoverAux p.hi (q :: qs) domHi = true ↔
          ((((q :: qs).headD default).lo = p.hi ∧
            ((q :: qs).reverse.headD default).hi = domHi) ∧
            (q :: qs).all (fun p => decide (p.lo < p.hi)) = true) ∧
            ((q :: qs).zip (q :: qs).tail).all (fun pq => decide (pq.1.hi = pq.2.lo)) = true := by
        rw [ih p.hi]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq]
      simp only [List.headD_cons, List.tail_cons, List.all_cons, List.reverse_cons,
        Bool.and_eq_true, decide_eq_true_eq] at ih'
      have hlast : ((qs.reverse ++ [q]) ++ [p]).headD default =
          (qs.reverse ++ [q]).headD default := by
        cases h : qs.reverse ++ [q] with
        | nil => simp at h
        | cons x xs => simp
      apply Bool.eq_iff_iff.mpr
      rw [piecesCoverAux_cons]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
      simp only [List.headD_cons, List.tail_cons, List.zip_cons_cons, List.all_cons,
        List.reverse_cons, Bool.and_eq_true, decide_eq_true_eq, hlast, eq_comm (a := p.hi)]
      rw [ih']
      tauto

private theorem pairwiseDisjointImages_eq_all (ps : List PLPiece) :
    pairwiseDisjointImages ps =
      (ps.zipIdx).all (fun pi =>
        (ps.zipIdx).all (fun qj => decide (qj.2 ≤ pi.2) || !(pi.1.imagesIntersect qj.1))) := by
  have hgen : ∀ (l : List PLPiece) (off : ℕ),
      pairwiseDisjointImages l =
        (l.zipIdx off).all (fun pi =>
          (l.zipIdx off).all (fun qj => decide (qj.2 ≤ pi.2) || !(pi.1.imagesIntersect qj.1))) := by
    intro l
    induction l with
    | nil => intro off; simp [pairwiseDisjointImages_nil]
    | cons p rest ih =>
      intro off
      have h1 : ∀ (x : PLPiece × ℕ), x ∈ rest.zipIdx (off + 1) → off < x.2 := fun x hx => by
        have h := List.mem_zipIdx hx
        omega
      have h2 : (rest.zipIdx (off + 1)).all (fun qj =>
          decide (qj.2 ≤ off) || !(p.imagesIntersect qj.1)) =
          rest.all (fun q => !(p.imagesIntersect q)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · intro hall q hq
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
          have hlen : i < (rest.zipIdx (off + 1)).length := by simp [hi]
          have hget : (rest.zipIdx (off + 1))[i] = (rest[i], off + 1 + i) := by
            simp [List.getElem_zipIdx, Nat.add_comm]
          have hmem : (rest[i], off + 1 + i) ∈ rest.zipIdx (off + 1) := by
            rw [← hget]; exact List.getElem_mem hlen
          rcases hall _ hmem with hle | hdisj
          · omega
          · exact hdisj
        · intro hall qj hqj
          obtain ⟨_, _, hget⟩ := List.mem_zipIdx hqj
          have hqmem : qj.1 ∈ rest := by
            rw [hget]
            exact List.getElem_mem _
          exact Or.inr (hall qj.1 hqmem)
      have h3 : ∀ pi ∈ rest.zipIdx (off + 1),
          (decide (off ≤ pi.2) || !(pi.1.imagesIntersect p)) = true := fun pi hpi => by
        have hlt := h1 pi hpi
        simp [Nat.le_of_lt hlt]
      simp only [pairwiseDisjointImages_cons, List.zipIdx_cons,
        List.all_cons, le_refl, decide_true,
        Bool.true_or, Bool.true_and, h2, ih (off + 1)]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, List.all_eq_true]
      refine ⟨fun h pi hpi => ?_, fun h pi hpi => ?_⟩
      · rw [h3 pi hpi, Bool.true_and]; exact h pi hpi
      · have := h pi hpi; rwa [h3 pi hpi, Bool.true_and] at this
  exact hgen ps 0

private theorem computableInPolyTime_isValidBijectionBool :
    ComputableInPolyTime PLMap.isValidBijectionBool encPLMap encBool := by
  have hdomLo : ComputableInPolyTime (fun T : PLMap => T.domLo) encPLMap encIntBin := by fun_prop
  have hdomHi : ComputableInPolyTime (fun T : PLMap => T.domHi) encPLMap encIntBin := by fun_prop
  have hps : ComputableInPolyTime (fun T : PLMap => T.pieces) encPLMap (encList encPLPiece) := by
    fun_prop
  have hle := ComputableInPolyTime.intBin_le.comp (hdomLo.prod hdomHi)
  have hsort : ComputableInPolyTime (fun T : PLMap => sortPieces T.pieces)
      encPLMap (encList encPLPiece) := by
    have hs := ComputableInPolyTime.insertionSortWithInput (r := fun (_ : PLMap) (a b : PLPiece) =>
      a.lo ≤ b.lo) hps (by fun_prop)
    exact hs.of_enc_eq fun T => congrArg (encList encPLPiece) (sortPieces_eq_insertionSort T.pieces)
  have hcov : ComputableInPolyTime
      (fun T : PLMap => piecesCoverAux T.domLo (sortPieces T.pieces) T.domHi) encPLMap encBool := by
    have hemp := (ComputableInPolyTime.listIsEmpty' encPLPiece).comp hsort
    have heq0 := ComputableInPolyTime.decide_eq' hdomLo hdomHi
    have hheadLo : ComputableInPolyTime (fun T : PLMap => ((sortPieces T.pieces).headD default).lo)
        encPLMap encIntBin :=
      (by fun_prop : ComputableInPolyTime PLPiece.lo encPLPiece encIntBin).comp
        ((ComputableInPolyTime.headD default).comp hsort)
    have hlastHi : ComputableInPolyTime
        (fun T : PLMap => ((sortPieces T.pieces).reverse.headD default).hi) encPLMap encIntBin :=
      (by fun_prop : ComputableInPolyTime PLPiece.hi encPLPiece encIntBin).comp
        ((ComputableInPolyTime.headD default).comp
          ((ComputableInPolyTime.listReverse encPLPiece).comp hsort))
    have hunit : ComputableInPolyTime (fun _ : PLMap => ()) encPLMap encUnit :=
      ComputableInPolyTime.const ()
    have hltTest : ComputableInPolyTime (fun q : Unit × PLPiece => decide (q.2.lo < q.2.hi))
        (encPair encUnit encPLPiece) encBool := by fun_prop
    have hallLt : ComputableInPolyTime
        (fun T : PLMap => (sortPieces T.pieces).all (fun p => decide (p.lo < p.hi)))
        encPLMap encBool :=
      ComputableInPolyTime.allWith hltTest hunit hsort
    have hzip : ComputableInPolyTime
        (fun T : PLMap => (sortPieces T.pieces).zip (sortPieces T.pieces).tail)
        encPLMap (encList (encPair encPLPiece encPLPiece)) :=
      (ComputableInPolyTime.zip encPLPiece encPLPiece).comp
        (hsort.prod ((ComputableInPolyTime.listTail encPLPiece).comp hsort))
    have hadjTest : ComputableInPolyTime
        (fun q : Unit × PLPiece × PLPiece => decide (q.2.1.hi = q.2.2.lo))
        (encPair encUnit (encPair encPLPiece encPLPiece)) encBool :=
      ComputableInPolyTime.decide_eq'
        (by fun_prop : ComputableInPolyTime (fun q : Unit × PLPiece × PLPiece => q.2.1.hi)
          (encPair encUnit (encPair encPLPiece encPLPiece)) encIntBin)
        (by fun_prop : ComputableInPolyTime (fun q : Unit × PLPiece × PLPiece => q.2.2.lo)
          (encPair encUnit (encPair encPLPiece encPLPiece)) encIntBin)
    have hallAdj : ComputableInPolyTime
        (fun T : PLMap => ((sortPieces T.pieces).zip (sortPieces T.pieces).tail).all
          (fun pq => decide (pq.1.hi = pq.2.lo))) encPLMap encBool :=
      ComputableInPolyTime.allWith hadjTest hunit hzip
    have hbranch := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.decide_eq' hheadLo hdomLo).prod
            (ComputableInPolyTime.decide_eq' hlastHi hdomHi))).prod hallLt)).prod hallAdj)
    refine (ComputableInPolyTime.ite hemp heq0 hbranch).of_enc_eq fun T => congrArg encBool ?_
    exact piecesCoverAux_eq_flat T.domLo T.domHi (sortPieces T.pieces)
  have hval : ComputableInPolyTime
      (fun T : PLMap => T.pieces.all (PLPiece.validIn T.domLo T.domHi)) encPLMap encBool :=
    ComputableInPolyTime.allWith computableInPolyTime_validIn (hdomLo.prod hdomHi) hps
  have hdisj : ComputableInPolyTime (fun T : PLMap => pairwiseDisjointImages T.pieces)
      encPLMap encBool := by
    have hzi : ComputableInPolyTime (fun T : PLMap => T.pieces.zipIdx)
        encPLMap (encList (encPair encPLPiece encUnary)) :=
      (ComputableInPolyTime.zipIdx encPLPiece).comp hps
    let encPI := encPair encPLPiece encUnary
    let encQ := encPair (encPair (encList encPI) encPI) encPI
    have hq22 : ComputableInPolyTime
        (fun q : (List (PLPiece × ℕ) × (PLPiece × ℕ)) × (PLPiece × ℕ) => q.2.2) encQ encUnary := by
      fun_prop
    have hq122 : ComputableInPolyTime
        (fun q : (List (PLPiece × ℕ) × (PLPiece × ℕ)) × (PLPiece × ℕ) => q.1.2.2)
        encQ encUnary := by fun_prop
    have hq121 : ComputableInPolyTime
        (fun q : (List (PLPiece × ℕ) × (PLPiece × ℕ)) × (PLPiece × ℕ) => q.1.2.1)
        encQ encPLPiece := by fun_prop
    have hq21 : ComputableInPolyTime
        (fun q : (List (PLPiece × ℕ) × (PLPiece × ℕ)) × (PLPiece × ℕ) => q.2.1)
        encQ encPLPiece := by fun_prop
    have hinner : ComputableInPolyTime
        (fun q : (List (PLPiece × ℕ) × (PLPiece × ℕ)) × (PLPiece × ℕ) =>
          decide (q.2.2 ≤ q.1.2.2) || !(q.1.2.1.imagesIntersect q.2.1))
        encQ encBool :=
      ComputableInPolyTime.bool_or.comp
        ((ComputableInPolyTime.unary_le.comp (hq22.prod hq122)).prod
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_imagesIntersect.comp (hq121.prod hq21))))
    have hmid : ComputableInPolyTime
        (fun p : List (PLPiece × ℕ) × (PLPiece × ℕ) =>
          p.1.all (fun qj => decide (qj.2 ≤ p.2.2) || !(p.2.1.imagesIntersect qj.1)))
        (encPair (encList (encPair encPLPiece encUnary)) (encPair encPLPiece encUnary)) encBool :=
      ComputableInPolyTime.allWith hinner .id' (ComputableInPolyTime.fst _ _)
    have hall := ComputableInPolyTime.allWith hmid hzi hzi
    refine hall.of_enc_eq fun T => congrArg encBool ?_
    exact pairwiseDisjointImages_eq_all T.pieces
  exact (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hle.prod hcov)).prod hval)).prod hdisj)).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_eval :
    ComputableInPolyTime (fun p : PLMap × ℤ => p.1.eval p.2)
      (encPair encPLMap encIntBin) encIntBin := by
  have hps : ComputableInPolyTime (fun p : PLMap × ℤ => p.1.pieces)
      (encPair encPLMap encIntBin) (encList encPLPiece) := by fun_prop
  have hx : ComputableInPolyTime (fun p : PLMap × ℤ => p.2)
      (encPair encPLMap encIntBin) encIntBin := by fun_prop
  have htest := computableInPolyTime_pieceContains.comp
    ((ComputableInPolyTime.snd encIntBin encPLPiece).prod
      (ComputableInPolyTime.fst encIntBin encPLPiece))
  have hfilt := ComputableInPolyTime.filterWith htest hx hps
  have hemp := (ComputableInPolyTime.listIsEmpty' encPLPiece).comp hfilt
  have hhead : ComputableInPolyTime
      (fun p : PLMap × ℤ => (p.1.pieces.filter (fun q => q.contains p.2)).headD default)
      (encPair encPLMap encIntBin) encPLPiece :=
    (ComputableInPolyTime.headD default).comp hfilt
  have happ := computableInPolyTime_pieceApply.comp (hhead.prod hx)
  refine (ComputableInPolyTime.ite hemp hx happ).of_enc_eq fun p => congrArg encIntBin ?_
  rcases p with ⟨⟨lo, hi, ps⟩, x⟩
  simp only [PLMap.eval_def]
  dsimp only [Function.comp_def]
  induction ps with
  | nil => simp
  | cons q qs ih =>
    by_cases hc : q.contains x = true
    · simp [hc]
    · have hcf : q.contains x = false := Bool.eq_false_iff.mpr hc
      simpa [hcf] using ih

private theorem computableInPolyTime_evalInv :
    ComputableInPolyTime (fun p : PLMap × ℤ => p.1.evalInv p.2)
      (encPair encPLMap encIntBin) encIntBin := by
  have hps : ComputableInPolyTime (fun p : PLMap × ℤ => p.1.pieces)
      (encPair encPLMap encIntBin) (encList encPLPiece) := by fun_prop
  have hy : ComputableInPolyTime (fun p : PLMap × ℤ => p.2)
      (encPair encPLMap encIntBin) encIntBin := by fun_prop
  have hinv := computableInPolyTime_invApplyPair.comp
    ((ComputableInPolyTime.snd encIntBin encPLPiece).prod
      (ComputableInPolyTime.fst encIntBin encPLPiece))
  have hfilt := ComputableInPolyTime.filterWith
    ((ComputableInPolyTime.fst encBool encIntBin).comp hinv) hy hps
  have hemp := (ComputableInPolyTime.listIsEmpty' encPLPiece).comp hfilt
  have hhead : ComputableInPolyTime
      (fun p : PLMap × ℤ =>
        (p.1.pieces.filter (fun q => (q.invApply? p.2).isSome)).headD default)
      (encPair encPLMap encIntBin) encPLPiece :=
    (ComputableInPolyTime.headD default).comp hfilt
  have hval := (ComputableInPolyTime.snd encBool encIntBin).comp
    (computableInPolyTime_invApplyPair.comp (hhead.prod hy))
  refine (ComputableInPolyTime.ite hemp hy hval).of_enc_eq fun p => congrArg encIntBin ?_
  rcases p with ⟨⟨lo, hi, ps⟩, y⟩
  simp only [PLMap.evalInv_def]
  dsimp only [Function.comp_def]
  induction ps with
  | nil => simp
  | cons q qs ih =>
    cases hq : q.invApply? y with
    | none => simpa [hq] using ih
    | some x => simp [hq]

/-- **Observation 21 (`obs:plb-poly`)**: Testing whether a `PLMap` describes a valid piecewise
linear bijection (`PLMap.isValidBijectionBool`), evaluating one forward step (`PLMap.eval`), and
evaluating one inverse step (`PLMap.evalInv`) are all computable in polynomial time, and
`PLMap.isValidBijectionBool` decides `IsPLBijection` exactly. -/
public theorem obs_plb_poly :
    (∀ T : PLMap, T.isValidBijectionBool = true ↔ IsPLBijection T) ∧
    ComputableInPolyTime PLMap.isValidBijectionBool encPLMap encBool ∧
    ComputableInPolyTime (fun p : PLMap × ℤ => p.1.eval p.2)
      (encPair encPLMap encIntBin) encIntBin ∧
    ComputableInPolyTime (fun p : PLMap × ℤ => p.1.evalInv p.2)
      (encPair encPLMap encIntBin) encIntBin :=
  ⟨isValidBijectionBool_iff_isPLBijection,
   computableInPolyTime_isValidBijectionBool,
   computableInPolyTime_eval,
   computableInPolyTime_evalInv⟩

end Papers.arxiv_2112_11607
