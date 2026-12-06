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

public import Papers.arxiv_2109_03025.ComplexityEnc
public import CslibFrontier.Computability.Complexity.Classes.Padding
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Complexity of `ℕ`-Solvability (Theorem 2.2) and Concrete Paper Examples

This module completes the complexity classification of arXiv:2109.03025 by proving:
- **Theorem 2.2 (`thm_problem1`)**: For every fixed arity `k ≥ 1`, the `ℕ`-solvability problem
  `nSolvability k` belongs to `Cslib.Complexity.NEXP encSolvabilityInstance` (`NETIME` /
  `NExp-Time` in the paper).
- **Concrete Paper Examples and Non-Vacuity Witnesses**:
  - **Example 1.1**: `k = 1, d = 1`, `v_{de}` generators, target weight `2` (`∈ ℤ-Sums`,
    `∉ ℕ-Sums`), and target weight `3` (`∉ ℤ-Sums`).
  - **Example 1.2 / 3.5**: `k = 2, d = 1`, unit triangle generators, target single edge of weight
    `6` (`∈ ℤ-Sums`, `∉ ℕ-Sums`), and target single edge of weight `3` (`∉ ℤ-Sums`).
  - Concrete non-vacuity witnesses for `zSolvability`, `nSolvability`, `hypergraphZSum`, and
    `nonrevProblem`.

## Proof strategy for Theorem 2.2 (`thm:problem1`)

Using `Cslib.Complexity.preimage_pad_mem_NEXP` and `Cslib.Complexity.mem_NP_of_check`, we pad
instances `(d, I, v)` of length `L` by `2 ^ padPoly L` bits where `padPoly n = 6 * n ^ 2 + 8 * n
+ 9`. A certificate `w : List (ℕ × List ℕ)` lists renamed nonreversible summands `(idx, newVerts)`
forming `u₂ ∈ ℕ-Sums(Perm(I₂))`. The polynomial-time verifier:
1. Unframes and decodes `inst = (d, I, v)`, verifying canonical encoding and witness length
   `(encNExpWitness w).length ≤ x.length`.
2. Checks each term `(idx, newVerts) ∈ w` has `idx < I.length`, `newVerts.length = (rawVerts
   I[idx]).length`, and `newVerts.Nodup`.
3. Builds `negU2` (the negated renamed raw data vectors) and filters `I` into its reversible subset
   `I₁` using `isNonrevDecide` (Corollary 11.11).
4. Runs `zSolvabilityDecide k (d, I₁, v ++ negU2)` (Theorem 2.1).

Soundness follows from `nSums_permClosure_reversible_eq_zSums`; completeness and the `2 ^ padPoly L`
witness size bound follow from `lem_bounded_data_solutions` (Lemma 11.12) and the vertex-relabelling
construction of Theorem 11.13 (`thm_prob2aux`).
-/

public section

namespace Papers.arxiv_2109_03025

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### 1. Witness encoding, decoders, and polynomial-time verifier -/

/-- A witness for `nSolvability k` lists terms `(idx, newVerts)`, each naming an element `I[idx]`
together with distinct target vertices matching `rawVerts I[idx]`. -/
abbrev NExpWitness : Type := List (ℕ × List ℕ)

/-- Standard encoding of `NExpWitness` (`idx` in unary, target vertices in binary). -/
abbrev encNExpWitness : NExpWitness ↪ List Bool :=
  encList (encPair encUnary (encList encNat))

/-- Total polynomial-time decoder for `encNExpWitness`. -/
def decNExpWitness : Decoder encNExpWitness :=
  .list (.pair .unary (.list .nat))

/-- Total polynomial-time decoder for `encRawDataVec`. -/
def decRawDataVec : Decoder encRawDataVec :=
  .list (.pair (.list .nat) (.list .intBin))

/-- Total polynomial-time decoder for `encSolvabilityInstance`. -/
def decSolvInst : Decoder encSolvabilityInstance :=
  .pair .unary (.pair (.list decRawDataVec) decRawDataVec)

/-- Quadratic padding exponent `6 n² + 8 n + 9` dominating the logarithm of the witness length. -/
@[expose] def padPoly (n : ℕ) : ℕ :=
  6 * n ^ 2 + 8 * n + 9

/-- Look up the image of `a : ℕ` in an association list `pairs`, defaulting to `a`. -/
@[expose] def lookupNat (pairs : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  ((pairs.filter fun p => decide (p.1 = a)).headD (a, a)).2

/-- Rename vertices of `r : RawDataVec` according to `(rawVerts r).zip newVerts` and negate all
weights. -/
@[expose] def renameNegRaw (r : RawDataVec) (newVerts : List ℕ) : RawDataVec :=
  let pairs := (rawVerts r).zip newVerts
  r.map fun e => (e.1.map (lookupNat pairs), e.2.map (- ·))

/-- Core polynomial-time verification predicate for `nSolvability k`: checks that `w` specifies
valid renamed summands from `I` and that `v - u₂ ∈ ℤ-Sums(Perm(I₁))`, where `I₁` is the subset of
elements reversible in `Perm(I)`. -/
@[expose] def checkTermsAndZSolve (k : ℕ) (inst : SolvabilityInstance) (w : NExpWitness) : Bool :=
  let d := inst.1
  let I := inst.2.1
  let v := inst.2.2
  let validTerms := w.all fun t =>
    decide (t.1 < I.length) &&
    (decide (t.2.length = (rawVerts (I.getD t.1 [])).length) && decide t.2.Nodup)
  let negU2 : RawDataVec := (w.map fun t => renameNegRaw (I.getD t.1 []) t.2).flatten
  let I1 := I.filter fun r => !isNonrevDecide (k, d, I, r)
  validTerms && zSolvabilityDecide k (d, I1, v ++ negU2)

/-- Full NP verifier on padded bitstring inputs `(x, w)`: unframes `x`, decodes `inst`, verifies
canonical encoding, verifies witness length `(encNExpWitness w).length ≤ x.length`, and runs
`checkTermsAndZSolve`. -/
@[expose] def nExpCheck (k : ℕ) (p : List Bool × NExpWitness) : Bool :=
  let u := unframe p.1
  let inst := decSolvInst.decode u
  decide (encSolvabilityInstance inst = u) &&
  (decide ((encNExpWitness p.2).length ≤ p.1.length) && checkTermsAndZSolve k inst p.2)

/-- The exponentially padded language in `NP encBits` associated with `nSolvability k`. -/
@[expose] def nSolvPadded (k : ℕ) : Set (List Bool) :=
  {x : List Bool | ∃ w : NExpWitness, nExpCheck k (x, w) = true}

/-! ### 2. Semantics of `renameNegRaw` and soundness of `checkTermsAndZSolve` -/

private theorem lookupNat_zip_getElem {xs ys : List ℕ} (hnd : xs.Nodup)
    (hlen : xs.length = ys.length) {i : ℕ} (hi : i < xs.length) :
    lookupNat (xs.zip ys) xs[i] = ys[i]'(hlen ▸ hi) := by
  unfold lookupNat
  have hfilt : (xs.zip ys).filter (fun p => decide (p.1 = xs[i])) =
      [(xs[i], ys[i]'(hlen ▸ hi))] := by
    induction xs generalizing ys i with
    | nil => cases hi
    | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.nodup_cons] at hnd
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases i with
        | zero =>
          simp only [List.zip_cons_cons, List.filter_cons, List.getElem_cons_zero, decide_true,
            ↓reduceIte]
          congr 1
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hp1 : p.1 ∈ as := (List.of_mem_zip hp).1
          simp only [decide_eq_true_eq]
          intro heq
          exact hnd.1 (heq ▸ hp1)
        | succ i' =>
          have hi' : i' < as.length := Nat.lt_of_succ_lt_succ hi
          have hne : a ≠ as[i'] := fun h => hnd.1 (h ▸ List.getElem_mem hi')
          simp only [List.zip_cons_cons, List.filter_cons, List.getElem_cons_succ,
            decide_eq_true_eq, hne, ↓reduceIte]
          exact ih hnd.2 hlen hi'
  rw [hfilt]
  rfl

private theorem exists_perm_of_rename {xs ys : List ℕ} (hx : xs.Nodup) (hy : ys.Nodup)
    (hlen : xs.length = ys.length) :
    ∃ σ : Equiv.Perm ℕ, ∀ a ∈ xs, σ a = lookupNat (xs.zip ys) a := by
  classical
  have hmem_idx : ∀ a : ℕ, a ∈ xs.toFinset → ∃ i : Fin xs.length, xs[i.val] = a := by
    intro a ha
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
    exact ⟨⟨i, hi⟩, heq⟩
  have hmem_idy : ∀ b : ℕ, b ∈ ys.toFinset → ∃ i : Fin ys.length, ys[i.val] = b := by
    intro b hb
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hb)
    exact ⟨⟨i, hi⟩, heq⟩
  let toF : ↥xs.toFinset → ↥ys.toFinset := fun a =>
    let i := Classical.choose (hmem_idx a.1 a.2)
    ⟨ys[i.val]'(hlen ▸ i.isLt), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let invF : ↥ys.toFinset → ↥xs.toFinset := fun b =>
    let i := Classical.choose (hmem_idy b.1 b.2)
    ⟨xs[i.val]'(hlen.symm ▸ i.isLt), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let hbij : ↥xs.toFinset ≃ ↥ys.toFinset :=
    { toFun := toF
      invFun := invF
      left_inv := fun a => by
        apply Subtype.ext
        dsimp only [toF, invF]
        set i := Classical.choose (hmem_idx a.1 a.2)
        have hi : xs[i.val] = a.1 := Classical.choose_spec (hmem_idx a.1 a.2)
        have hyi : ys[i.val]'(hlen ▸ i.isLt) ∈ ys.toFinset :=
          List.mem_toFinset.mpr (List.getElem_mem (hlen ▸ i.isLt))
        set j := Classical.choose (hmem_idy (ys[i.val]'(hlen ▸ i.isLt)) hyi)
        have hj : ys[j.val] = ys[i.val]'(hlen ▸ i.isLt) :=
          Classical.choose_spec (hmem_idy (ys[i.val]'(hlen ▸ i.isLt)) hyi)
        have hij : j.val = i.val := (List.Nodup.getElem_inj_iff hy).mp hj
        simpa [hij] using hi
      right_inv := fun b => by
        apply Subtype.ext
        dsimp only [toF, invF]
        set i := Classical.choose (hmem_idy b.1 b.2)
        have hi : ys[i.val] = b.1 := Classical.choose_spec (hmem_idy b.1 b.2)
        have hxi : xs[i.val]'(hlen.symm ▸ i.isLt) ∈ xs.toFinset :=
          List.mem_toFinset.mpr (List.getElem_mem (hlen.symm ▸ i.isLt))
        set j := Classical.choose (hmem_idx (xs[i.val]'(hlen.symm ▸ i.isLt)) hxi)
        have hj : xs[j.val] = xs[i.val]'(hlen.symm ▸ i.isLt) :=
          Classical.choose_spec (hmem_idx (xs[i.val]'(hlen.symm ▸ i.isLt)) hxi)
        have hij : j.val = i.val := (List.Nodup.getElem_inj_iff hx).mp hj
        simpa [hij] using hi }
  obtain ⟨σ, hσ⟩ := Hypergraph.exists_perm_extending_finset_equiv hbij
  refine ⟨σ, fun a ha => ?_⟩
  have ha' : a ∈ xs.toFinset := List.mem_toFinset.mpr ha
  have h1 : σ a = (toF ⟨a, ha'⟩).1 := hσ a ha'
  rw [h1]
  dsimp only [toF]
  set i := Classical.choose (hmem_idx a ha')
  have hi : xs[i.val] = a := Classical.choose_spec (hmem_idx a ha')
  rw [← hi, lookupNat_zip_getElem hx hlen i.isLt]

private theorem decodeEntry_renameNeg {k d : ℕ} (σ : Equiv.Perm ℕ) (p : List ℕ × List ℤ) :
    decodeEntry k d (p.1.map σ, p.2.map (- ·)) = -((decodeEntry k d p).permAct σ.symm) := by
  have htoF : (p.1.map σ).toFinset = p.1.toFinset.map σ.toEmbedding := by
    ext a
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
  have hcard : (p.1.map σ).toFinset.card = p.1.toFinset.card := by
    rw [htoF, Finset.card_map]
  by_cases hc : p.1.toFinset.card = k
  · have hc' : (p.1.map σ).toFinset.card = k := hcard.trans hc
    simp only [decodeEntry_eq, hc, hc', ↓reduceDIte]
    ext x j
    simp only [Finsupp.neg_apply, DataVec.permAct_apply, Finsupp.single_apply, Pi.neg_apply]
    have hiff : (⟨(p.1.map σ).toFinset, hc'⟩ : KSet ℕ k) = x ↔
        (⟨p.1.toFinset, hc⟩ : KSet ℕ k) = permKSet σ.symm x := by
      constructor
      · intro h
        apply Subtype.ext
        have h1 : p.1.toFinset.map σ.toEmbedding = x.1 := htoF ▸ congrArg Subtype.val h
        change p.1.toFinset = x.1.map σ.symm.toEmbedding
        rw [← h1]
        ext a
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · intro ha; exact ⟨σ a, ⟨a, ha, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨b, hb, rfl⟩, hba⟩
          simp only [Equiv.symm_apply_apply] at hba
          exact hba ▸ hb
      · intro h
        apply Subtype.ext
        have h1 : p.1.toFinset = x.1.map σ.symm.toEmbedding := congrArg Subtype.val h
        change (p.1.map σ).toFinset = x.1
        rw [htoF, h1]
        ext a
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, hba⟩
          simp only [Equiv.apply_symm_apply] at hba
          exact hba ▸ hb
        · intro ha; exact ⟨σ.symm a, ⟨a, ha, rfl⟩, by simp⟩
    by_cases heq : (⟨(p.1.map σ).toFinset, hc'⟩ : KSet ℕ k) = x
    · have heq' := hiff.mp heq
      simp only [heq, heq', ↓reduceIte]
      by_cases hj : j.val < p.2.length
      · simp [hj]
      · have hj' : p.2.length ≤ j.val := not_lt.mp hj
        simp [hj']
    · have heq' : ¬ (⟨p.1.toFinset, hc⟩ : KSet ℕ k) = permKSet σ.symm x :=
        fun h => heq (hiff.mpr h)
      simp [heq, heq']
  · have hc' : (p.1.map σ).toFinset.card ≠ k := fun h => hc (hcard.symm.trans h)
    simp only [decodeEntry_eq, hc, hc', ↓reduceDIte]
    ext x j; simp [DataVec.permAct_apply]

private theorem decodeDataVec_renameNegRaw {k d : ℕ} (r : RawDataVec) (newVerts : List ℕ)
    (hlen : newVerts.length = (rawVerts r).length) (hnd : newVerts.Nodup) :
    ∃ σ : Equiv.Perm ℕ,
      (∀ a ∈ rawVerts r, σ a = lookupNat ((rawVerts r).zip newVerts) a) ∧
      decodeDataVec k d (renameNegRaw r newVerts) = -((decodeDataVec k d r).permAct σ.symm) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_rename (natDedup_nodup _) hnd hlen.symm
  refine ⟨σ, hσ, ?_⟩
  have hsub : ∀ e ∈ r, ∀ a ∈ e.1, a ∈ rawVerts r := fun e he a ha => by
    rw [rawVerts_eq, mem_natDedup, List.mem_flatten]
    exact ⟨e.1, List.mem_map.mpr ⟨e, he, rfl⟩, ha⟩
  have hmap : renameNegRaw r newVerts = r.map (fun e => (e.1.map σ, e.2.map (- ·))) := by
    unfold renameNegRaw
    refine List.map_congr_left fun e he => ?_
    congr 1
    exact List.map_congr_left fun a ha => (hσ a (hsub e he a ha)).symm
  rw [hmap]
  have hgen : ∀ rs : RawDataVec,
      decodeDataVec k d (rs.map fun e => (e.1.map σ, e.2.map (- ·))) =
        -((decodeDataVec k d rs).permAct σ.symm) := by
    intro rs
    induction rs with
    | nil => ext x j; simp [decodeDataVec_nil, DataVec.permAct_apply]
    | cons p ps ih =>
      rw [List.map_cons, decodeDataVec_cons, decodeDataVec_cons, ih, decodeEntry_renameNeg,
        DataVec.permAct_add, neg_add]
  exact hgen r

private theorem mem_decodeDataVecFinset_filter_rev (k d : ℕ) (I : List RawDataVec)
    (y : DataVec ℕ k d) :
    y ∈ decodeDataVecFinset k d (I.filter fun r => !isNonrevDecide (k, d, I, r)) ↔
      y ∈ decodeDataVecFinset k d I ∧
        DataVec.IsReversible (decodeDataVecFinset k d I : Set (DataVec ℕ k d)) y := by
  simp only [mem_decodeDataVecFinset_iff, List.mem_filter, Bool.not_eq_true']
  set I_fin := decodeDataVecFinset k d I
  constructor
  · rintro ⟨r, ⟨hrI, hrev⟩, rfl⟩
    have hmem : decodeDataVec k d r ∈ I_fin := mem_decodeDataVecFinset_iff.mpr ⟨r, hrI, rfl⟩
    have hnot : (k, d, I, r) ∉ nonrevProblem := by
      rw [← isNonrevDecide_eq_true_iff]
      simp [hrev]
    simp only [mem_nonrevProblem_iff, not_not] at hnot
    have hins : insert (decodeDataVec k d r) I_fin = I_fin := Finset.insert_eq_of_mem hmem
    rw [hins] at hnot
    exact ⟨⟨r, hrI, rfl⟩, hnot⟩
  · rintro ⟨⟨r, hrI, rfl⟩, hrev⟩
    refine ⟨r, ⟨hrI, ?_⟩, rfl⟩
    have hmem : decodeDataVec k d r ∈ I_fin := mem_decodeDataVecFinset_iff.mpr ⟨r, hrI, rfl⟩
    have hins : insert (decodeDataVec k d r) I_fin = I_fin := Finset.insert_eq_of_mem hmem
    by_contra hne
    have htrue : isNonrevDecide (k, d, I, r) = true := Bool.eq_true_of_not_eq_false hne
    rw [isNonrevDecide_eq_true_iff, mem_nonrevProblem_iff] at htrue
    rw [hins] at htrue
    exact htrue hrev

/-- Soundness of `checkTermsAndZSolve`: if the checker accepts `(inst, w)`, then
`inst ∈ nSolvability k`. -/
theorem checkTermsAndZSolve_sound {k : ℕ} (hk : 1 ≤ k) (inst : SolvabilityInstance)
    (w : NExpWitness) (hacc : checkTermsAndZSolve k inst w = true) :
    inst ∈ nSolvability k := by
  classical
  simp only [checkTermsAndZSolve, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hacc
  rcases hacc with ⟨hvalid, hz⟩
  rw [zSolvabilityDecide_eq_true_iff hk] at hz
  simp only [mem_zSolvability_iff, decodeDataVec_append] at hz
  set d := inst.1
  set I_raw := inst.2.1
  set v_raw := inst.2.2
  set I_fin := decodeDataVecFinset k d I_raw
  set I₁ := I_fin.filter (fun y => DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y)
  set I₂ := I_fin.filter (fun y => ¬ DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y)
  have hpart : I_fin = I₁ ∪ I₂ := by
    ext y; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hI₁ : ∀ y ∈ I₁, DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y :=
    fun y hy => (Finset.mem_filter.mp hy).2
  have hI₂ : ∀ y ∈ I₂, ¬ DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y :=
    fun y hy => (Finset.mem_filter.mp hy).2
  have hfilt : decodeDataVecFinset k d (I_raw.filter fun r => !isNonrevDecide (k, d, I_raw, r)) =
      I₁ := by
    ext y; simp [I₁, I_fin, mem_decodeDataVecFinset_filter_rev]
  rw [hfilt] at hz
  rw [← nSums_permClosure_reversible_eq_zSums I_fin I₁ I₂ hpart hI₁ hI₂] at hz
  have hu₁ : decodeDataVec k d v_raw +
      decodeDataVec k d (w.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten ∈
      nSums (DataVec.permClosure (I_fin : Set (DataVec ℕ k d))) :=
    nSums_mono (fun z hz' => by
      rcases hz' with ⟨y, hy, σ, rfl⟩
      exact ⟨y, (Finset.mem_filter.mp hy).1, σ, rfl⟩) hz
  have hu₂ : -decodeDataVec k d (w.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten ∈
      nSums (DataVec.permClosure (I_fin : Set (DataVec ℕ k d))) := by
    have hgen : ∀ ws : NExpWitness,
        (∀ t ∈ ws, t.1 < I_raw.length ∧
          t.2.length = (rawVerts (I_raw.getD t.1 [])).length ∧ t.2.Nodup) →
        -decodeDataVec k d (ws.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten ∈
          nSums (DataVec.permClosure (I_fin : Set (DataVec ℕ k d))) := by
      intro ws hws
      induction ws with
      | nil => simp [decodeDataVec_nil, zero_mem_nSums]
      | cons t ts ih =>
        rw [List.map_cons, List.flatten_cons, decodeDataVec_append, neg_add]
        obtain ⟨hlt, hlen, hnd⟩ := hws t (List.mem_cons_self ..)
        obtain ⟨σ, _, hren⟩ := decodeDataVec_renameNegRaw (k := k) (d := d)
          (I_raw.getD t.1 []) t.2 hlen hnd
        rw [hren, neg_neg]
        refine add_mem_nSums ?_ (ih fun s hs => hws s (List.mem_cons_of_mem _ hs))
        refine mem_nSums_of_mem ⟨decodeDataVec k d (I_raw.getD t.1 []), ?_, σ.symm, rfl⟩
        rw [Finset.mem_coe, mem_decodeDataVecFinset_iff]
        exact ⟨I_raw.getD t.1 [], by simp [hlt], rfl⟩
    exact hgen w hvalid
  have hv_eq : decodeDataVec k d v_raw =
      (decodeDataVec k d v_raw +
        decodeDataVec k d (w.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten) +
      (-decodeDataVec k d (w.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten) := by
    abel
  rw [mem_nSolvability_iff]
  rw [hv_eq]
  exact add_mem_nSums hu₁ hu₂

/-! ### 3. Encoding-length bounds and witness existence (completeness) -/

private theorem list_length_le_encList_length {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem elem_enc_length_le_encList_length {α : Type} (enc : α ↪ List Bool)
    {l : List α} {a : α} (ha : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  have h1 := sum_length_le_length_encList enc l
  have h2 : (enc a).length ≤ (l.map fun x => (enc x).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  exact h2.trans h1

private theorem length_encPair_eq {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 1 + (e₂ p.2).length := by
  simp [encPair_apply, Turing.MultiTapeTM.frame]; omega

private theorem nat_lt_two_pow_encNat_length (n : ℕ) : n < 2 ^ (encNat n).length := by
  rw [length_encNat_eq_size]
  exact Nat.lt_size_self n

private theorem int_natAbs_lt_two_pow_encIntBin_length (z : ℤ) :
    z.natAbs < 2 ^ (encIntBin z).length := by
  rw [length_encIntBin]
  exact (Nat.lt_size_self z.natAbs).trans
    (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))

private theorem rawVerts_length_le_enc (raw : RawDataVec) :
    (rawVerts raw).length ≤ (encRawDataVec raw).length := by
  have h1 : (rawVerts raw).length ≤ (raw.map Prod.fst).flatten.length := by
    rw [rawVerts_eq, natDedup_length_eq_toFinset_card]
    exact List.toFinset_card_le _
  have h2 : (raw.map Prod.fst).flatten.length ≤ (encRawDataVec raw).length := by
    rw [List.length_flatten, List.map_map]
    refine (List.sum_le_sum fun p hp => ?_).trans (sum_length_le_length_encList _ raw)
    change p.1.length ≤ (encPair (encList encNat) (encList encIntBin) p).length
    rw [length_encPair_eq]
    have := list_length_le_encList_length encNat p.1
    omega
  exact h1.trans h2

private theorem rawVerts_mem_lt_two_pow (raw : RawDataVec) {a : ℕ} (ha : a ∈ rawVerts raw) :
    a < 2 ^ (encRawDataVec raw).length := by
  rw [rawVerts_eq, mem_natDedup, List.mem_flatten] at ha
  rcases ha with ⟨e, he, hae⟩
  rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
  have h1 : (encNat a).length ≤ (encList encNat p.1).length :=
    elem_enc_length_le_encList_length encNat hae
  have h2 : (encList encNat p.1).length ≤
      (encPair (encList encNat) (encList encIntBin) p).length := by
    rw [length_encPair_eq]; omega
  have h3 : (encPair (encList encNat) (encList encIntBin) p).length ≤
      (encRawDataVec raw).length :=
    elem_enc_length_le_encList_length _ hp
  exact (nat_lt_two_pow_encNat_length a).trans_le
    (Nat.pow_le_pow_right (by omega) (h1.trans (h2.trans h3)))

private theorem dataProj_natAbs_le_of_enc (k d : ℕ) (raw : RawDataVec) (j : Fin d) :
    (DataVec.dataProj (decodeDataVec k d raw) j).natAbs ≤
      raw.length * 2 ^ (encRawDataVec raw).length := by
  rw [← rawDataProj_eq_dataProj]
  have hget : (rawDataProj k d raw).getD j.val 0 =
      (raw.map fun p => if (natDedup p.1).length = k then p.2.getD j.val 0 else 0).sum := by
    simp [rawDataProj_eq, rawSubWeight_eq, j.isLt]
  rw [hget]
  have hterm : ∀ p ∈ raw,
      (if (natDedup p.1).length = k then p.2.getD j.val 0 else 0).natAbs ≤
        2 ^ (encRawDataVec raw).length := by
    intro p hp
    split_ifs
    · by_cases hj : j.val < p.2.length
      · have hget_eq : p.2.getD j.val 0 = p.2[j.val] := by simp [hj]
        rw [hget_eq]
        have hmem : p.2[j.val] ∈ p.2 := List.getElem_mem hj
        have h1 := elem_enc_length_le_encList_length encIntBin hmem
        have h2 : (encList encIntBin p.2).length ≤
            (encPair (encList encNat) (encList encIntBin) p).length := by
          rw [length_encPair_eq]; omega
        have h3 := elem_enc_length_le_encList_length
          (encPair (encList encNat) (encList encIntBin)) hp
        exact (int_natAbs_lt_two_pow_encIntBin_length _).le.trans
          (Nat.pow_le_pow_right (by omega) (h1.trans (h2.trans h3)))
      · have hle : p.2.length ≤ j.val := not_lt.mp hj
        have hget_eq : p.2.getD j.val 0 = 0 := by simp [hle]
        rw [hget_eq]; simp
    · simp
  have hsum : ∀ (l : List ℤ) (B : ℕ), (∀ z ∈ l, z.natAbs ≤ B) → l.sum.natAbs ≤ l.length * B := by
    intro l B hl
    induction l with
    | nil => simp
    | cons z zs ih =>
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      calc (z + zs.sum).natAbs ≤ z.natAbs + zs.sum.natAbs := Int.natAbs_add_le z zs.sum
        _ ≤ B + zs.length * B :=
            Nat.add_le_add (hl z (List.mem_cons_self ..))
              (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
        _ = zs.length * B + B := Nat.add_comm _ _
  have hres := hsum (raw.map fun p => if (natDedup p.1).length = k then p.2.getD j.val 0 else 0)
    (2 ^ (encRawDataVec raw).length) (by
      intro z hz
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      exact hterm p hp)
  simpa using hres

private theorem nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n :=
  Nat.le_of_lt Nat.lt_two_pow_self

private theorem infNorm_dataProj_le_two_pow (k d : ℕ) (raw : RawDataVec)
    {L : ℕ} (hL : (encRawDataVec raw).length ≤ L) :
    infNorm (DataVec.dataProj (decodeDataVec k d raw)) ≤ 2 ^ (2 * L) := by
  rw [infNorm_eq]
  refine Finset.sup_le fun j _ => ?_
  have hlen : raw.length ≤ L := (list_length_le_encList_length _ raw).trans hL
  calc (DataVec.dataProj (decodeDataVec k d raw) j).natAbs
      ≤ raw.length * 2 ^ (encRawDataVec raw).length := dataProj_natAbs_le_of_enc k d raw j
    _ ≤ L * 2 ^ L := Nat.mul_le_mul hlen (Nat.pow_le_pow_right (by omega) hL)
    _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (nat_le_two_pow_self L)
    _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]

private theorem dataVec_permAct_eq_of_eq_on_supportVerts {k d : ℕ} (g : DataVec ℕ k d)
    (τ₁ τ₂ : Equiv.Perm ℕ) (h : ∀ a ∈ g.supportVerts, τ₁.symm a = τ₂.symm a) :
    g.permAct τ₁ = g.permAct τ₂ := by
  ext x i
  simp only [DataVec.permAct_apply]
  have hsymm : ∀ b : ℕ, τ₁ b ∈ g.supportVerts → τ₁ b = τ₂ b := by
    intro b hb
    have h1 := h (τ₁ b) hb
    rw [Equiv.symm_apply_apply] at h1
    have h2 := congrArg τ₂ h1
    simpa using h2.symm
  have hsymm' : ∀ b : ℕ, τ₂ b ∈ g.supportVerts → τ₁ b = τ₂ b := by
    intro b hb
    have h1 := h (τ₂ b) hb
    rw [Equiv.symm_apply_apply] at h1
    have h2 := congrArg τ₁ h1
    simpa using h2.symm
  by_cases h1 : g (permKSet τ₁ x) = 0
  · by_cases h2 : g (permKSet τ₂ x) = 0
    · rw [h1, h2]
    · exfalso
      have heq : permKSet τ₁ x = permKSet τ₂ x := Subtype.ext (by
        ext a
        simp only [permKSet_val, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hb2 : τ₂ b ∈ g.supportVerts :=
            DataVec.mem_supportVerts_iff.mpr ⟨permKSet τ₂ x, Finset.mem_map_of_mem _ hb, h2⟩
          exact ⟨b, hb, (hsymm' b hb2).symm⟩
        · rintro ⟨b, hb, rfl⟩
          have hb2 : τ₂ b ∈ g.supportVerts :=
            DataVec.mem_supportVerts_iff.mpr ⟨permKSet τ₂ x, Finset.mem_map_of_mem _ hb, h2⟩
          exact ⟨b, hb, hsymm' b hb2⟩)
      exact h2 (heq ▸ h1)
  · have heq : permKSet τ₁ x = permKSet τ₂ x := Subtype.ext (by
      ext a
      simp only [permKSet_val, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hb1 : τ₁ b ∈ g.supportVerts :=
          DataVec.mem_supportVerts_iff.mpr ⟨permKSet τ₁ x, Finset.mem_map_of_mem _ hb, h1⟩
        exact ⟨b, hb, (hsymm b hb1).symm⟩
      · rintro ⟨b, hb, rfl⟩
        have hb1 : τ₁ b ∈ g.supportVerts :=
          DataVec.mem_supportVerts_iff.mpr ⟨permKSet τ₁ x, Finset.mem_map_of_mem _ hb, h1⟩
        exact ⟨b, hb, hsymm b hb1⟩)
    rw [heq]

/-- Completeness and exponential witness-length bound: every `inst ∈ nSolvability k` admits a
witness `w` accepted by `checkTermsAndZSolve` with
`(encNExpWitness w).length ≤ 2 ^ padPoly (encSolvabilityInstance inst).length`. -/
theorem exists_nExpWitness_of_mem_nSolvability {k : ℕ} (hk : 1 ≤ k) (inst : SolvabilityInstance)
    (hmem : inst ∈ nSolvability k) :
    ∃ w : NExpWitness,
      checkTermsAndZSolve k inst w = true ∧
      (encNExpWitness w).length ≤ 2 ^ padPoly (encSolvabilityInstance inst).length := by
  classical
  set d := inst.1
  set I_raw := inst.2.1
  set v_raw := inst.2.2
  set L := (encSolvabilityInstance inst).length
  set I_fin := decodeDataVecFinset k d I_raw
  set v := decodeDataVec k d v_raw
  set I₁ := I_fin.filter (fun y => DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y)
  set I₂ := I_fin.filter (fun y => ¬ DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y)
  have hpart : I_fin = I₁ ∪ I₂ := by
    ext y; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hI₁ : ∀ y ∈ I₁, DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y :=
    fun y hy => (Finset.mem_filter.mp hy).2
  have hI₂ : ∀ y ∈ I₂, ¬ DataVec.IsReversible (I_fin : Set (DataVec ℕ k d)) y :=
    fun y hy => (Finset.mem_filter.mp hy).2
  -- Basic size bounds in terms of L
  have hL_eq : L = 2 * d + 1 + (2 * (encList encRawDataVec I_raw).length + 1 +
      (encRawDataVec v_raw).length) := by
    simp only [L, length_encPair_eq, encUnary_apply, List.length_replicate, d, I_raw, v_raw]
  have hd_le : d ≤ L := by omega
  have hIraw_enc_le : (encList encRawDataVec I_raw).length ≤ L := by omega
  have hvraw_enc_le : (encRawDataVec v_raw).length ≤ L := by omega
  have hIraw_len_le : I_raw.length ≤ L :=
    (list_length_le_encList_length encRawDataVec I_raw).trans hIraw_enc_le
  have hIfin_card_le : I_fin.card ≤ L := by
    calc I_fin.card ≤ (I_raw.map (decodeDataVec k d)).length := List.toFinset_card_le _
      _ = I_raw.length := List.length_map ..
      _ ≤ L := hIraw_len_le
  have hraw_enc_le : ∀ r ∈ I_raw, (encRawDataVec r).length ≤ L := fun r hr =>
    (elem_enc_length_le_encList_length encRawDataVec hr).trans hIraw_enc_le
  -- Decompose v = ∑ y ∈ S₁, a y • y + ∑ w ∈ S₂, b w • w
  rw [mem_nSolvability_iff] at hmem
  have hfin_split : ∀ u ∈ nSums (DataVec.permClosure (I_fin : Set (DataVec ℕ k d))),
      ∃ (S₁ S₂ : Finset (DataVec ℕ k d)) (a b : DataVec ℕ k d → ℕ),
        (∀ y ∈ S₁, y ∈ DataVec.permClosure (I₁ : Set (DataVec ℕ k d))) ∧
        (∀ w ∈ S₂, w ∈ DataVec.permClosure (I₂ : Set (DataVec ℕ k d))) ∧
        (∀ w ∈ S₂, 0 < b w) ∧
        u = (∑ y ∈ S₁, a y • y) + (∑ w ∈ S₂, b w • w) := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem z hz =>
      rcases hz with ⟨z₀, hz₀I, π, rfl⟩
      rw [hpart] at hz₀I
      rcases Finset.mem_union.mp hz₀I with h1 | h2
      · exact ⟨{z₀.permAct π}, ∅, fun _ => 1, fun _ => 0,
          by simp only [Finset.mem_singleton, forall_eq]; exact ⟨z₀, h1, π, rfl⟩,
          by simp, by simp, by simp⟩
      · exact ⟨∅, {z₀.permAct π}, fun _ => 0, fun _ => 1,
          by simp,
          by simp only [Finset.mem_singleton, forall_eq]; exact ⟨z₀, h2, π, rfl⟩,
          by simp, by simp⟩
    | zero => exact ⟨∅, ∅, 0, 0, by simp, by simp, by simp, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨S₁, S₂, a, b, hS₁, hS₂, hbpos, rfl⟩ := ih₁
      obtain ⟨T₁, T₂, a', b', hT₁, hT₂, hb'pos, rfl⟩ := ih₂
      refine ⟨S₁ ∪ T₁, S₂ ∪ T₂,
        fun y => (if y ∈ S₁ then a y else 0) + (if y ∈ T₁ then a' y else 0),
        fun w => (if w ∈ S₂ then b w else 0) + (if w ∈ T₂ then b' w else 0),
        fun y hy => (Finset.mem_union.mp hy).elim (hS₁ y) (hT₁ y),
        fun w hw => (Finset.mem_union.mp hw).elim (hS₂ w) (hT₂ w),
        fun w hw => by
          rcases Finset.mem_union.mp hw with h | h
          · have := hbpos w h; simp [h]; omega
          · have := hb'pos w h; simp [h]; omega, ?_⟩
      have hsum1 :
          ∑ y ∈ S₁ ∪ T₁, ((if y ∈ S₁ then a y else 0) + (if y ∈ T₁ then a' y else 0)) • y =
            (∑ y ∈ S₁, a y • y) + (∑ y ∈ T₁, a' y • y) := by
        simp only [add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left (fun y _ hy => by simp [hy])]
          exact Finset.sum_congr rfl fun y hy => by simp [hy]
        · rw [← Finset.sum_subset Finset.subset_union_right (fun y _ hy => by simp [hy])]
          exact Finset.sum_congr rfl fun y hy => by simp [hy]
      have hsum2 :
          ∑ w ∈ S₂ ∪ T₂, ((if w ∈ S₂ then b w else 0) + (if w ∈ T₂ then b' w else 0)) • w =
            (∑ w ∈ S₂, b w • w) + (∑ w ∈ T₂, b' w • w) := by
        simp only [add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left (fun w _ hw => by simp [hw])]
          exact Finset.sum_congr rfl fun w hw => by simp [hw]
        · rw [← Finset.sum_subset Finset.subset_union_right (fun w _ hw => by simp [hw])]
          exact Finset.sum_congr rfl fun w hw => by simp [hw]
      rw [hsum1, hsum2]; abel
  obtain ⟨S₁, S₂, a, b, hS₁, hS₂, hbpos, hv_eq⟩ := hfin_split v hmem
  -- Apply Lemma 11.12 (`lem_bounded_data_solutions`)
  set B : ℕ :=
    (I₂.image DataVec.dataProj).card *
      (familyL1InfNorm (I_fin.image DataVec.dataProj) + infNorm (DataVec.dataProj v) + 2) ^
        (d + I_fin.card)
  have hB_sum : ∑ w ∈ S₂, b w ≤ B :=
    lem_bounded_data_solutions I_fin I₁ I₂ hpart hI₁ hI₂ v S₁ S₂ hS₁ hS₂ a b hv_eq
  -- Bound B ≤ 2 ^ (6 * L^2 + 5 * L)
  have hB_le : B ≤ 2 ^ (6 * L ^ 2 + 5 * L) := by
    have hI2_card : (I₂.image DataVec.dataProj).card ≤ L :=
      (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans hIfin_card_le)
    have hnorm_v : infNorm (DataVec.dataProj v) ≤ 2 ^ (2 * L) :=
      infNorm_dataProj_le_two_pow k d v_raw hvraw_enc_le
    have hnorm_I : familyL1InfNorm (I_fin.image DataVec.dataProj) ≤ L * 2 ^ (2 * L) := by
      rw [familyL1InfNorm_eq]
      refine Finset.sup_le fun u hu => ?_
      rcases Finset.mem_image.mp hu with ⟨g, hg, rfl⟩
      rw [mem_decodeDataVecFinset_iff] at hg
      rcases hg with ⟨r, hr, rfl⟩
      have hinf := infNorm_dataProj_le_two_pow k d r (hraw_enc_le r hr)
      calc l1Norm (DataVec.dataProj (decodeDataVec k d r))
          = ∑ i : Fin d, (DataVec.dataProj (decodeDataVec k d r) i).natAbs := rfl
        _ ≤ ∑ _i : Fin d, 2 ^ (2 * L) :=
            Finset.sum_le_sum fun i _ => (le_infNorm _ i).trans hinf
        _ = d * 2 ^ (2 * L) := by simp
        _ ≤ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ hd_le
    have hbase : familyL1InfNorm (I_fin.image DataVec.dataProj) + infNorm (DataVec.dataProj v) + 2 ≤
        2 ^ (3 * L + 2) := by
      have h1 : (L + 1) * 2 ^ (2 * L) + 2 ≤ (L + 3) * 2 ^ (2 * L) := by
        have hpos : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have h2 : L + 3 ≤ 2 ^ (L + 2) := by
        have := nat_le_two_pow_self (L + 2)
        have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by ring
        have := nat_le_two_pow_self L
        omega
      calc familyL1InfNorm (I_fin.image DataVec.dataProj) + infNorm (DataVec.dataProj v) + 2
          ≤ L * 2 ^ (2 * L) + 2 ^ (2 * L) + 2 := by omega
        _ = (L + 1) * 2 ^ (2 * L) + 2 := by ring
        _ ≤ (L + 3) * 2 ^ (2 * L) := h1
        _ ≤ 2 ^ (L + 2) * 2 ^ (2 * L) := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (3 * L + 2) := by rw [← pow_add]; congr 1; omega
    have hexp : d + I_fin.card ≤ 2 * L := by omega
    calc B ≤ 2 ^ L * (2 ^ (3 * L + 2)) ^ (2 * L) := by
          refine Nat.mul_le_mul (hI2_card.trans (nat_le_two_pow_self L)) ?_
          exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by omega) hexp)
      _ = 2 ^ (L + (3 * L + 2) * (2 * L)) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (6 * L ^ 2 + 5 * L) := by congr 1; ring
  -- Bound support vertices of v and S₂
  have hv_lt : ∀ α ∈ v.supportVerts, α < 2 ^ L := fun α hα => by
    have h1 := supportVerts_decodeDataVec_subset_rawVerts k d v_raw hα
    exact (rawVerts_mem_lt_two_pow v_raw (List.mem_toFinset.mp h1)).trans_le
      (Nat.pow_le_pow_right (by omega) hvraw_enc_le)
  have hS₂_card_le : S₂.card ≤ B :=
    calc S₂.card = ∑ _w ∈ S₂, 1 := by simp
      _ ≤ ∑ w ∈ S₂, b w := Finset.sum_le_sum fun w hw => hbpos w hw
      _ ≤ B := hB_sum
  set Shat : Finset ℕ := S₂.biUnion DataVec.supportVerts
  have hShat_card : Shat.card ≤ L * B := by
    calc Shat.card ≤ ∑ w ∈ S₂, w.supportVerts.card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ S₂, L := by
          refine Finset.sum_le_sum fun w hw => ?_
          rcases hS₂ w hw with ⟨w₀, hw₀, σ, rfl⟩
          have hw₀I : w₀ ∈ I_fin := (Finset.mem_filter.mp hw₀).1
          rw [mem_decodeDataVecFinset_iff] at hw₀I
          rcases hw₀I with ⟨r, hr, rfl⟩
          have hcard_eq : ((decodeDataVec k d r).permAct σ).supportVerts.card =
              (decodeDataVec k d r).supportVerts.card := by
            have hset : ((decodeDataVec k d r).permAct σ).supportVerts =
                (decodeDataVec k d r).supportVerts.map σ.symm.toEmbedding := by
              ext α
              simp only [DataVec.mem_supportVerts_iff, Finset.mem_map, Equiv.toEmbedding_apply,
                DataVec.permAct_apply]
              constructor
              · rintro ⟨x, hαx, hxne⟩
                exact ⟨σ α, ⟨permKSet σ x, Finset.mem_map_of_mem _ hαx, hxne⟩, by simp⟩
              · rintro ⟨β, ⟨x, hβx, hxne⟩, rfl⟩
                refine ⟨permKSet σ.symm x, Finset.mem_map_of_mem _ hβx, ?_⟩
                have hcomp : permKSet σ (permKSet σ.symm x) = x := Subtype.ext (by
                  change (x.1.map σ.symm.toEmbedding).map σ.toEmbedding = x.1; ext t; simp)
                rwa [hcomp]
            rw [hset, Finset.card_map]
          rw [hcard_eq]
          calc (decodeDataVec k d r).supportVerts.card
              ≤ (rawVerts r).toFinset.card :=
                Finset.card_le_card (supportVerts_decodeDataVec_subset_rawVerts k d r)
            _ ≤ (rawVerts r).length := List.toFinset_card_le _
            _ ≤ (encRawDataVec r).length := rawVerts_length_le_enc r
            _ ≤ L := hraw_enc_le r hr
      _ = S₂.card * L := by simp
      _ ≤ B * L := Nat.mul_le_mul_right L hS₂_card_le
      _ = L * B := mul_comm _ _
  -- Construct Sbar ⊆ [0, 2^L + L * B) containing v.supportVerts with enough fresh vertices
  let fresh : Finset ℕ := (Finset.range (L * B)).image (· + 2 ^ L)
  let Sbar : Finset ℕ := v.supportVerts ∪ fresh
  have hdisj : Disjoint v.supportVerts fresh := by
    rw [Finset.disjoint_left]
    intro α hα hfr
    have hlt := hv_lt α hα
    rcases Finset.mem_image.mp hfr with ⟨m, _, rfl⟩
    omega
  have hdiff_le : (Shat \ v.supportVerts).card ≤ (Sbar \ v.supportVerts).card := by
    have hsdiff : Sbar \ v.supportVerts = fresh := by
      rw [Finset.union_sdiff_cancel_left hdisj]
    rw [hsdiff, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    exact (Finset.card_le_card Finset.sdiff_subset).trans hShat_card
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  let e_diff : ↥(Shat \ v.supportVerts) ≃ ↥T := Fintype.equivOfCardEq (by simp [hTcard])
  have hdisj2 : Disjoint v.supportVerts T :=
    Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff
  let f_bij : ↥(v.supportVerts ∪ Shat) ≃ ↥(v.supportVerts ∪ T) :=
    { toFun := fun x =>
        if hx : x.1 ∈ v.supportVerts then ⟨x.1, Finset.mem_union_left T hx⟩
        else
          have hx' : x.1 ∈ Shat \ v.supportVerts :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.2).resolve_left hx, hx⟩
          ⟨(e_diff ⟨x.1, hx'⟩).1, Finset.mem_union_right _ (e_diff ⟨x.1, hx'⟩).2⟩
      invFun := fun y =>
        if hy : y.1 ∈ v.supportVerts then ⟨y.1, Finset.mem_union_left Shat hy⟩
        else
          have hy' : y.1 ∈ T := (Finset.mem_union.mp y.2).resolve_left hy
          ⟨(e_diff.symm ⟨y.1, hy'⟩).1,
            Finset.mem_union_right _ (Finset.mem_sdiff.mp (e_diff.symm ⟨y.1, hy'⟩).2).1⟩
      left_inv := fun x => by
        by_cases hx : x.1 ∈ v.supportVerts
        · simp [hx]
        · have hx' : x.1 ∈ Shat \ v.supportVerts :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.2).resolve_left hx, hx⟩
          have hnot : (e_diff ⟨x.1, hx'⟩).1 ∉ v.supportVerts :=
            Finset.disjoint_right.mp hdisj2 (e_diff ⟨x.1, hx'⟩).2
          simp [hx, hnot]
      right_inv := fun y => by
        by_cases hy : y.1 ∈ v.supportVerts
        · simp [hy]
        · have hy' : y.1 ∈ T := (Finset.mem_union.mp y.2).resolve_left hy
          have hnot : (e_diff.symm ⟨y.1, hy'⟩).1 ∉ v.supportVerts :=
            (Finset.mem_sdiff.mp (e_diff.symm ⟨y.1, hy'⟩).2).2
          simp [hy, hnot] }
  obtain ⟨π, hπ⟩ := Hypergraph.exists_perm_extending_finset_equiv f_bij
  have hπ_fix : ∀ α ∈ v.supportVerts, π α = α := fun α hα => by
    simpa [f_bij, hα] using hπ α (Finset.mem_union_left Shat hα)
  have hπ_Shat : ∀ α ∈ Shat, π α ∈ Sbar := fun α hα => by
    have h := hπ α (Finset.mem_union_right v.supportVerts hα)
    by_cases hvα : α ∈ v.supportVerts
    · rw [hπ_fix α hvα]; exact Finset.mem_union_left fresh hvα
    · have hmemT : π α ∈ T := by rw [h]; simp [f_bij, hvα]
      exact (Finset.mem_sdiff.mp (hTsub hmemT)).1
  have hSbar_lt : ∀ α ∈ Sbar, α < 2 ^ L + L * B := fun α hα => by
    rcases Finset.mem_union.mp hα with h1 | h2
    · exact (hv_lt α h1).trans_le (Nat.le_add_right _ _)
    · rcases Finset.mem_image.mp h2 with ⟨m, hm, rfl⟩
      have := Finset.mem_range.mp hm; omega
  have hv_fix : v.permAct π.symm = v := by
    have hid : v.permAct (1 : Equiv.Perm ℕ) = v := by
      ext x i
      have h1 : permKSet (1 : Equiv.Perm ℕ) x = x := Subtype.ext (by
        change x.1.map (Equiv.refl ℕ).toEmbedding = x.1
        ext t; simp)
      simp [DataVec.permAct_apply, h1]
    refine (dataVec_permAct_eq_of_eq_on_supportVerts v π.symm 1 fun α hα => ?_).trans hid
    change π α = α
    exact hπ_fix α hα
  let permHom : DataVec ℕ k d →+ DataVec ℕ k d :=
    { toFun := fun u => u.permAct π.symm
      map_zero' := by ext x i; simp [DataVec.permAct_apply]
      map_add' := DataVec.permAct_add π.symm }
  have hv_perm : v = (∑ y ∈ S₁, a y • y.permAct π.symm) +
      (∑ w ∈ S₂, b w • w.permAct π.symm) := by
    simpa [permHom, hv_fix, map_add, map_sum, map_nsmul] using congrArg permHom hv_eq
  -- For each w ∈ S₂, build a compact term (idx, newVerts) representing -(w.permAct π.symm)
  have hterm_exists : ∀ w ∈ S₂, ∃ t : ℕ × List ℕ,
      t.1 < I_raw.length ∧
      t.2.length = (rawVerts (I_raw.getD t.1 [])).length ∧
      t.2.Nodup ∧
      (∀ u ∈ t.2, u < 2 ^ L + L * B + L) ∧
      decodeDataVec k d (renameNegRaw (I_raw.getD t.1 []) t.2) = -(w.permAct π.symm) := by
    intro w hw
    rcases hS₂ w hw with ⟨w₀, hw₀, σ, rfl⟩
    have hw₀I : w₀ ∈ I_fin := (Finset.mem_filter.mp hw₀).1
    rw [mem_decodeDataVecFinset_iff] at hw₀I
    rcases hw₀I with ⟨r, hr, rfl⟩
    obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr
    set τ : Equiv.Perm ℕ := σ * π.symm
    have hw_eq : ((decodeDataVec k d r).permAct σ).permAct π.symm =
        (decodeDataVec k d r).permAct τ := (DataVec.permAct_mul σ π.symm _).symm
    have hsupp_sub : ((decodeDataVec k d r).permAct τ).supportVerts ⊆ Sbar := by
      intro α hα
      rw [← hw_eq, DataVec.mem_supportVerts_iff] at hα
      rcases hα with ⟨x, hαx, hxne⟩
      rw [DataVec.permAct_apply] at hxne
      have hmemShat : π.symm α ∈ Shat :=
        Finset.mem_biUnion.mpr ⟨(decodeDataVec k d r).permAct σ, hw,
          DataVec.mem_supportVerts_iff.mpr
            ⟨permKSet π.symm x, Finset.mem_map_of_mem _ hαx, hxne⟩⟩
      simpa using hπ_Shat (π.symm α) hmemShat
    set oldVerts := rawVerts r
    have hnd_old : oldVerts.Nodup := natDedup_nodup _
    have hold_len_le : oldVerts.length ≤ L :=
      (rawVerts_length_le_enc r).trans (hraw_enc_le r hr)
    let newVerts : List ℕ := (List.range oldVerts.length).map fun j =>
      if oldVerts.getD j 0 ∈ (decodeDataVec k d r).supportVerts then
        τ.symm (oldVerts.getD j 0)
      else 2 ^ L + L * B + j
    have hnv_len : newVerts.length = oldVerts.length := by simp [newVerts]
    have htau_lt : ∀ a ∈ (decodeDataVec k d r).supportVerts, τ.symm a < 2 ^ L + L * B := by
      intro a ha
      apply hSbar_lt
      apply hsupp_sub
      rw [DataVec.mem_supportVerts_iff] at ha ⊢
      rcases ha with ⟨x, hax, hxne⟩
      refine ⟨permKSet τ.symm x, Finset.mem_map_of_mem _ hax, ?_⟩
      rw [DataVec.permAct_apply]
      have hcomp : permKSet τ (permKSet τ.symm x) = x := Subtype.ext (by
        change (x.1.map τ.symm.toEmbedding).map τ.toEmbedding = x.1; ext t; simp)
      rwa [hcomp]
    have hnv_nd : newVerts.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i₁ i₂ heq
      have hi₁ : i₁.val < oldVerts.length := by simpa [hnv_len] using i₁.isLt
      have hi₂ : i₂.val < oldVerts.length := by simpa [hnv_len] using i₂.isLt
      simp only [newVerts, List.getElem_map, List.getElem_range] at heq
      split_ifs at heq with h1 h2 h2
      · have hval : oldVerts.getD i₁.val 0 = oldVerts.getD i₂.val 0 := τ.symm.injective heq
        have hg1 : oldVerts.getD i₁.val 0 = oldVerts[i₁.val] := by simp [hi₁]
        have hg2 : oldVerts.getD i₂.val 0 = oldVerts[i₂.val] := by simp [hi₂]
        rw [hg1, hg2] at hval
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_old).mp hval)
      · have := htau_lt _ h1; omega
      · have := htau_lt _ h2; omega
      · exact Fin.ext (by omega)
    have hnv_lt : ∀ u ∈ newVerts, u < 2 ^ L + L * B + L := by
      intro u hu
      simp only [newVerts, List.mem_map, List.mem_range] at hu
      rcases hu with ⟨j, hj, rfl⟩
      split_ifs with h1
      · exact (htau_lt _ h1).trans_le (Nat.le_add_right _ _)
      · omega
    have hr_get : I_raw.getD idx [] = r := by simp [hidx, hr_eq]
    refine ⟨(idx, newVerts), hidx, by rw [hr_get]; exact hnv_len, hnv_nd, hnv_lt, ?_⟩
    rw [hr_get]
    obtain ⟨ρ, hρ, hren⟩ := decodeDataVec_renameNegRaw (k := k) (d := d) r newVerts hnv_len hnv_nd
    rw [hren, hw_eq]
    congr 1
    apply dataVec_permAct_eq_of_eq_on_supportVerts
    intro a ha
    have ha_old : a ∈ oldVerts :=
      List.mem_toFinset.mp (supportVerts_decodeDataVec_subset_rawVerts k d r ha)
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ha_old
    have h1 : ρ a = lookupNat (oldVerts.zip newVerts) a := hρ a ha_old
    rw [← hj_eq, lookupNat_zip_getElem hnd_old hnv_len.symm hj] at h1
    have h2 : newVerts[j]'(hnv_len.symm ▸ hj) = τ.symm a := by
      simp only [newVerts, List.getElem_map, List.getElem_range]
      have hgj : oldVerts.getD j 0 = oldVerts[j] := by simp [hj]
      rw [hgj, hj_eq]
      simp [ha]
    rw [hj_eq, h2] at h1
    simpa [Equiv.symm_symm] using h1
  -- Assemble witness list by replicating each term (b w) times
  choose termOf hterm_spec using hterm_exists
  let witness : NExpWitness :=
    (S₂.attach.toList.map fun w => List.replicate (b w.1) (termOf w.1 w.2)).flatten
  have hvalid : ∀ t ∈ witness,
      t.1 < I_raw.length ∧
      t.2.length = (rawVerts (I_raw.getD t.1 [])).length ∧
      t.2.Nodup ∧
      (∀ u ∈ t.2, u < 2 ^ L + L * B + L) := by
    intro t ht
    simp only [witness, List.mem_flatten, List.mem_map] at ht
    rcases ht with ⟨l', ⟨w, _, rfl⟩, ht'⟩
    have hteq := List.eq_of_mem_replicate ht'
    subst hteq
    exact ⟨(hterm_spec w.1 w.2).1, (hterm_spec w.1 w.2).2.1,
      (hterm_spec w.1 w.2).2.2.1, (hterm_spec w.1 w.2).2.2.2.1⟩
  have hnegU2 :
      decodeDataVec k d
          (witness.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten =
        -(∑ w ∈ S₂, b w • w.permAct π.symm) := by
    have hrep : ∀ (n : ℕ) (t : ℕ × List ℕ),
        decodeDataVec k d ((List.replicate n t).map
          fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten =
          n • decodeDataVec k d (renameNegRaw (I_raw.getD t.1 []) t.2) := by
      intro n t
      induction n with
      | zero => simp [decodeDataVec_nil]
      | succ n ih =>
        rw [List.replicate_succ, List.map_cons, List.flatten_cons, decodeDataVec_append, ih,
          succ_nsmul, add_comm]
    have hflat : ∀ (ls : List NExpWitness),
        decodeDataVec k d
            (ls.flatten.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten =
          (ls.map fun l =>
            decodeDataVec k d
              (l.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten).sum := by
      intro ls
      induction ls with
      | nil => simp [decodeDataVec_nil]
      | cons l ls ih =>
        rw [List.flatten_cons, List.map_append, List.flatten_append, decodeDataVec_append, ih,
          List.map_cons, List.sum_cons]
    rw [hflat, List.map_map]
    have hcongr : ∀ w ∈ S₂.attach.toList,
        ((fun l => decodeDataVec k d
            (l.map fun t => renameNegRaw (I_raw.getD t.1 []) t.2).flatten) ∘
          fun w : ↥S₂ => List.replicate (b w.1) (termOf w.1 w.2)) w =
        -(b w.1 • w.1.permAct π.symm) := by
      intro w _
      simp only [Function.comp_apply, hrep, (hterm_spec w.1 w.2).2.2.2.2, smul_neg]
    rw [List.map_congr_left hcongr, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    change ∑ w ∈ S₂.attach, -(b w.1 • w.1.permAct π.symm) = _
    rw [Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_attach S₂ fun w => b w • w.permAct π.symm
  -- Check acceptance by `checkTermsAndZSolve`
  have hacc : checkTermsAndZSolve k inst witness = true := by
    simp only [checkTermsAndZSolve, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun t ht => ⟨(hvalid t ht).1, (hvalid t ht).2.1, (hvalid t ht).2.2.1⟩, ?_⟩
    rw [zSolvabilityDecide_eq_true_iff hk]
    simp only [mem_zSolvability_iff, decodeDataVec_append]
    have hfilt : decodeDataVecFinset k d (I_raw.filter fun r => !isNonrevDecide (k, d, I_raw, r)) =
        I₁ := by
      ext y; simp [I₁, I_fin, mem_decodeDataVecFinset_filter_rev]
    rw [hfilt, hnegU2]
    have hvsub : v + -(∑ w ∈ S₂, b w • w.permAct π.symm) =
        ∑ y ∈ S₁, a y • y.permAct π.symm := by
      rw [hv_perm]; abel
    change v + -(∑ w ∈ S₂, b w • w.permAct π.symm) ∈
      zSums (DataVec.permClosure (I₁ : Set (DataVec ℕ k d)))
    rw [hvsub]
    refine sum_mem_zSums fun y hy => ?_
    rcases hS₁ y hy with ⟨y₀, hy₀, σ, hy_eq⟩
    have hmem_perm : y.permAct π.symm ∈
        DataVec.permClosure (I₁ : Set (DataVec ℕ k d)) := by
      rw [hy_eq]
      exact ⟨y₀, hy₀, σ * π.symm, (DataVec.permAct_mul σ π.symm y₀).symm⟩
    rw [← natCast_zsmul]
    exact zsmul_mem_zSums (mem_zSums_of_mem hmem_perm) (a y : ℤ)
  -- Bound encoded witness length ≤ 2 ^ padPoly L
  have hwit_len : witness.length ≤ B := by
    have h1 : witness.length = ∑ w ∈ S₂, b w := by
      simp only [witness, List.length_flatten, List.map_map]
      have hcongr : ∀ w ∈ S₂.attach.toList,
          (List.length ∘ fun w : ↥S₂ => List.replicate (b w.1) (termOf w.1 w.2)) w = b w.1 := by
        intro w _; simp
      rw [List.map_congr_left hcongr, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      exact Finset.sum_attach S₂ b
    exact h1 ▸ hB_sum
  have helem_len : ∀ t ∈ witness,
      (encPair encUnary (encList encNat) t).length ≤ 16 * (L + 1) ^ 3 := by
    intro t ht
    obtain ⟨hlt, hlen, _, hult⟩ := hvalid t ht
    rw [length_encPair_eq, encUnary_apply, List.length_replicate]
    have ht1 : t.1 ≤ L := hlt.le.trans hIraw_len_le
    have ht2_len : t.2.length ≤ L := by
      rw [hlen]
      have hmemI : I_raw.getD t.1 [] ∈ I_raw := by
        have hgt : I_raw.getD t.1 [] = I_raw[t.1] := by simp [hlt]
        rw [hgt]; exact List.getElem_mem hlt
      exact (rawVerts_length_le_enc _).trans (hraw_enc_le _ hmemI)
    have hu_enc : ∀ u ∈ t.2, (encNat u).length ≤ 6 * L ^ 2 + 6 * L + 3 := by
      intro u hu
      have hlt_pow : u < 2 ^ (6 * L ^ 2 + 6 * L + 3) := by
        have h1 : 2 ^ L ≤ 2 ^ (6 * L ^ 2 + 6 * L) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
        have h2 : L * B ≤ 2 ^ (6 * L ^ 2 + 6 * L) := by
          calc L * B ≤ 2 ^ L * 2 ^ (6 * L ^ 2 + 5 * L) :=
                Nat.mul_le_mul (nat_le_two_pow_self L) hB_le
            _ = 2 ^ (6 * L ^ 2 + 6 * L) := by rw [← pow_add]; congr 1; ring
        have h3 : L ≤ 2 ^ (6 * L ^ 2 + 6 * L) :=
          (nat_le_two_pow_self L).trans h1
        have hpow3 : 2 ^ (6 * L ^ 2 + 6 * L + 3) = 8 * 2 ^ (6 * L ^ 2 + 6 * L) := by ring
        have h4 := hult u hu
        omega
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr hlt_pow
    have hlist_enc : (encList encNat t.2).length ≤ L * (2 * (6 * L ^ 2 + 6 * L + 3) + 1) := by
      rw [length_encList]
      calc (t.2.map fun u => 2 * (encNat u).length + 1).sum
          ≤ (t.2.map fun _ => 2 * (6 * L ^ 2 + 6 * L + 3) + 1).sum :=
            List.sum_le_sum fun u hu => by have := hu_enc u hu; omega
        _ = t.2.length * (2 * (6 * L ^ 2 + 6 * L + 3) + 1) := by simp
        _ ≤ L * (2 * (6 * L ^ 2 + 6 * L + 3) + 1) := Nat.mul_le_mul_right _ ht2_len
    nlinarith
  have htotal_enc : (encNExpWitness witness).length ≤ 2 ^ padPoly L := by
    have h1 : (encNExpWitness witness).length ≤ witness.length * (2 * (16 * (L + 1) ^ 3) + 1) := by
      rw [length_encList]
      calc (witness.map fun t => 2 * (encPair encUnary (encList encNat) t).length + 1).sum
          ≤ (witness.map fun _ => 2 * (16 * (L + 1) ^ 3) + 1).sum :=
            List.sum_le_sum fun t ht => by have := helem_len t ht; omega
        _ = witness.length * (2 * (16 * (L + 1) ^ 3) + 1) := by simp
    have h2 : 2 * (16 * (L + 1) ^ 3) + 1 ≤ 2 ^ (3 * L + 9) := by
      have hL1 : L + 1 ≤ 2 ^ (L + 1) := nat_le_two_pow_self (L + 1)
      have hcube : (L + 1) ^ 3 ≤ 2 ^ (3 * L + 3) := by
        calc (L + 1) ^ 3 ≤ (2 ^ (L + 1)) ^ 3 := Nat.pow_le_pow_left hL1 3
          _ = 2 ^ (3 * L + 3) := by rw [← pow_mul]; congr 1; ring
      have h64 : 2 ^ (3 * L + 9) = 64 * 2 ^ (3 * L + 3) := by ring
      have hpos : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    calc (encNExpWitness witness).length
        ≤ B * (2 * (16 * (L + 1) ^ 3) + 1) := h1.trans (Nat.mul_le_mul_right _ hwit_len)
      _ ≤ 2 ^ (6 * L ^ 2 + 5 * L) * 2 ^ (3 * L + 9) := Nat.mul_le_mul hB_le h2
      _ = 2 ^ padPoly L := by rw [← pow_add]; unfold padPoly; congr 1; ring
  exact ⟨witness, hacc, htotal_enc⟩

/-! ### 4. Polynomial-time certificate for `nExpCheck` and Theorem 2.2 (`thm:problem1`) -/

section PolyCert

private theorem listLen_rawDataVec_poly :
    ComputableInPolyTime (fun l : List RawDataVec => l.length)
      (encList encRawDataVec) encUnary := by
  fun_prop

private theorem listLen_nat_poly' :
    ComputableInPolyTime (fun l : List ℕ => l.length) (encList encNat) encUnary := by
  fun_prop

private theorem listLen_bits_poly :
    ComputableInPolyTime (fun l : List Bool => l.length) encBits encUnary :=
  length encBool

private theorem rawVerts_poly' :
    ComputableInPolyTime rawVerts encRawDataVec (encList encNat) := by
  have hfun : rawVerts = fun r =>
      (r.map Prod.fst).flatten.eraseDupsBy (fun a b => decide (a = b)) :=
    funext fun r => by rw [rawVerts_eq, natDedup_eq]
  rw [hfun]
  have hrel : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => decide (p.1.2 = p.2))
      (encPair (encPair (encList encNat) encNat) encNat) encBool :=
    ((snd (encList encNat) encNat).comp (fst _ encNat)).decide_eq' (snd _ encNat)
  have hdedup : ComputableInPolyTime
      (fun l : List ℕ => l.eraseDupsBy fun a b => decide (a = b))
      (encList encNat) (encList encNat) :=
    eraseDupsByWithInput (r := fun _ a b => decide (a = b)) id' hrel
  refine hdedup.comp ((flatten encNat).comp (mapWithInput id' ?_))
  exact (fst (encList encNat) (encList encIntBin)).comp (snd encRawDataVec _)

attribute [local irreducible] encIntBin encNat encUnary encBool encList encPair encOption
  rawVerts

private theorem lookupNat_poly :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupNat p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookupNat
  let encP := encPair (encList (encPair encNat encNat)) encNat
  have hp1 := fst (encList (encPair encNat encNat)) encNat
  have hp2 := snd (encList (encPair encNat encNat)) encNat
  have hfilt : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.filter fun q => decide (q.1 = p.2))
      encP (encList (encPair encNat encNat)) := by
    refine filterWithInput hp1 ?_
    have hq1 := (fst encNat encNat).comp (snd encP (encPair encNat encNat))
    exact hq1.decide_eq' (hp2.comp (fst encP (encPair encNat encNat)))
  have hfb : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => (p.2, p.2))
      encP (encPair encNat encNat) := hp2.prod hp2
  exact (snd encNat encNat).comp (listHeadDWithInput hfilt hfb)

attribute [local irreducible] lookupNat

private theorem renameNegRaw_poly :
    ComputableInPolyTime (fun p : RawDataVec × List ℕ => renameNegRaw p.1 p.2)
      (encPair encRawDataVec (encList encNat)) encRawDataVec := by
  unfold renameNegRaw
  let encP := encPair encRawDataVec (encList encNat)
  have hr := fst encRawDataVec (encList encNat)
  have hnv := snd encRawDataVec (encList encNat)
  have hpairs : ComputableInPolyTime
      (fun p : RawDataVec × List ℕ => (rawVerts p.1).zip p.2)
      encP (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp ((rawVerts_poly'.comp hr).prod hnv)
  refine mapWithInput hr ?_
  let encQ := encPair encP (encPair (encList encNat) (encList encIntBin))
  have hPf := fst encP (encPair (encList encNat) (encList encIntBin))
  have he := snd encP (encPair (encList encNat) (encList encIntBin))
  have he1 := (fst (encList encNat) (encList encIntBin)).comp he
  have he2 := (snd (encList encNat) (encList encIntBin)).comp he
  have hmap1 : ComputableInPolyTime
      (fun q : (RawDataVec × List ℕ) × (List ℕ × List ℤ) =>
        q.2.1.map (lookupNat ((rawVerts q.1.1).zip q.1.2)))
      encQ (encList encNat) := by
    refine mapWithInput he1 ?_
    exact lookupNat_poly.comp ((hpairs.comp (hPf.comp (fst encQ encNat))).prod (snd encQ encNat))
  have hmap2 : ComputableInPolyTime
      (fun q : (RawDataVec × List ℕ) × (List ℕ × List ℤ) => q.2.2.map (- ·))
      encQ (encList encIntBin) := by
    refine mapWithInput he2 ?_
    exact intBin_neg.comp (snd encQ encIntBin)
  exact hmap1.prod hmap2

attribute [local irreducible] renameNegRaw isNonrevDecide zSolvabilityDecide

private theorem checkTermsAndZSolve_poly (k : ℕ) :
    ComputableInPolyTime
      (fun p : SolvabilityInstance × NExpWitness => checkTermsAndZSolve k p.1 p.2)
      (encPair encSolvabilityInstance encNExpWitness) encBool := by
  unfold checkTermsAndZSolve
  let encIn := encPair encSolvabilityInstance encNExpWitness
  have hinst := fst encSolvabilityInstance encNExpWitness
  have hw := snd encSolvabilityInstance encNExpWitness
  have hd : ComputableInPolyTime (fun p : SolvabilityInstance × NExpWitness => p.1.1)
      encIn encUnary :=
    (fst encUnary (encPair (encList encRawDataVec) encRawDataVec)).comp hinst
  have hI : ComputableInPolyTime (fun p : SolvabilityInstance × NExpWitness => p.1.2.1)
      encIn (encList encRawDataVec) :=
    ((fst (encList encRawDataVec) encRawDataVec).comp
      (snd encUnary (encPair (encList encRawDataVec) encRawDataVec))).comp hinst
  have hv : ComputableInPolyTime (fun p : SolvabilityInstance × NExpWitness => p.1.2.2)
      encIn encRawDataVec :=
    ((snd (encList encRawDataVec) encRawDataVec).comp
      (snd encUnary (encPair (encList encRawDataVec) encRawDataVec))).comp hinst
  have hvalid : ComputableInPolyTime
      (fun p : SolvabilityInstance × NExpWitness =>
        p.2.all fun t =>
          decide (t.1 < p.1.2.1.length) &&
          (decide (t.2.length = (rawVerts (p.1.2.1.getD t.1 [])).length) && decide t.2.Nodup))
      encIn encBool := by
    refine allWithInput hw ?_
    have hIf := fst encIn (encPair encUnary (encList encNat))
    have ht := snd encIn (encPair encUnary (encList encNat))
    have ht1 := (fst encUnary (encList encNat)).comp ht
    have ht2 := (snd encUnary (encList encNat)).comp ht
    have hlt := unary_lt.comp (ht1.prod (listLen_rawDataVec_poly.comp (hI.comp hIf)))
    have hget := (listGetD (encA := encRawDataVec) []).comp ((hI.comp hIf).prod ht1)
    have hlen := (listLen_nat_poly'.comp ht2).decide_eq'
      (listLen_nat_poly'.comp (rawVerts_poly'.comp hget))
    have hnd := decide_nodup ht2
    exact bool_and' hlt (bool_and' hlen hnd)
  have hnegU2 : ComputableInPolyTime
      (fun p : SolvabilityInstance × NExpWitness =>
        (p.2.map fun t => renameNegRaw (p.1.2.1.getD t.1 []) t.2).flatten)
      encIn encRawDataVec := by
    refine (flatten (encPair (encList encNat) (encList encIntBin))).comp (mapWithInput hw ?_)
    have hIf := fst encIn (encPair encUnary (encList encNat))
    have ht := snd encIn (encPair encUnary (encList encNat))
    have ht1 := (fst encUnary (encList encNat)).comp ht
    have ht2 := (snd encUnary (encList encNat)).comp ht
    have hget := (listGetD (encA := encRawDataVec) []).comp ((hI.comp hIf).prod ht1)
    exact renameNegRaw_poly.comp (hget.prod ht2)
  have hI1 : ComputableInPolyTime
      (fun p : SolvabilityInstance × NExpWitness =>
        p.1.2.1.filter fun r => !isNonrevDecide (k, p.1.1, p.1.2.1, r))
      encIn (encList encRawDataVec) := by
    refine filterWithInput hI ?_
    have hIf := fst encIn encRawDataVec
    have hr := snd encIn encRawDataVec
    exact bool_not.comp (isNonrevDecide_poly.comp
      ((const k).prod ((hd.comp hIf).prod ((hI.comp hIf).prod hr))))
  have hv' := (listAppend (encPair (encList encNat) (encList encIntBin))).comp (hv.prod hnegU2)
  have hz := (zSolvabilityDecide_poly k).comp (hd.prod (hI1.prod hv'))
  exact bool_and' hvalid hz

attribute [local irreducible] checkTermsAndZSolve

private theorem nExpCheck_poly (k : ℕ) :
    ComputableInPolyTime (nExpCheck k) (encPair encBits encNExpWitness) encBool := by
  unfold nExpCheck
  let encIn := encPair encBits encNExpWitness
  have hx := fst encBits encNExpWitness
  have hw := snd encBits encNExpWitness
  have hu : ComputableInPolyTime (fun p : List Bool × NExpWitness => unframe p.1)
      encIn encBits :=
    ComputableInPolyTime.unframe.comp hx
  have hinst : ComputableInPolyTime
      (fun p : List Bool × NExpWitness => decSolvInst.decode (unframe p.1))
      encIn encSolvabilityInstance :=
    decSolvInst.computableInPolyTime.comp hu
  have henc_inst : ComputableInPolyTime
      (fun p : List Bool × NExpWitness => encSolvabilityInstance (decSolvInst.decode (unframe p.1)))
      encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encSolvabilityInstance) (encIn := encSolvabilityInstance)
      (encOut := encBits) fun _ => rfl).comp hinst
  have hcanon := henc_inst.decide_eq' hu
  have henc_w : ComputableInPolyTime
      (fun p : List Bool × NExpWitness => encNExpWitness p.2) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encNExpWitness) (encIn := encNExpWitness)
      (encOut := encBits) fun _ => rfl).comp hw
  have hlen := unary_le.comp ((listLen_bits_poly.comp henc_w).prod (listLen_bits_poly.comp hx))
  have hcore := (checkTermsAndZSolve_poly k).comp (hinst.prod hw)
  exact bool_and' hcanon (bool_and' hlen hcore)

private theorem padPoly_poly : ComputableInPolyTime padPoly encUnary encUnary := by
  unfold padPoly
  exact unary_add' (unary_add' (unary_mul' (const 6) (unary_pow 2)) (unary_mul' (const 8) id'))
    (const 9)

private theorem nSolvPadded_mem_NP (k : ℕ) : nSolvPadded k ∈ Cslib.Complexity.NP encBits := by
  refine mem_NP_of_check (p := Polynomial.X) decNExpWitness (nExpCheck_poly k)
    (fun x w hw => ⟨w, hw⟩) (fun x hx => ?_)
  rcases hx with ⟨w, hw⟩
  refine ⟨w, hw, ?_⟩
  simp only [nExpCheck, Bool.and_eq_true, decide_eq_true_eq] at hw
  simpa using hw.2.1

end PolyCert

/-- **Theorem 2.2 (`thm:problem1`)**: For every fixed arity `k ≥ 1`, the `ℕ`-solvability problem
belongs to `NEXP` (`NETIME` / `NExp-Time` in the paper). -/
theorem thm_problem1 {k : ℕ} (hk : 1 ≤ k) :
    nSolvability k ∈ Cslib.Complexity.NEXP encSolvabilityInstance := by
  have hpad := preimage_pad_mem_NEXP (enc := encSolvabilityInstance) (nSolvPadded_mem_NP k)
    padPoly_poly (fun n => by unfold padPoly; nlinarith)
  have hpre : (fun inst : SolvabilityInstance =>
      frame (encSolvabilityInstance inst) ++
        List.replicate (2 ^ padPoly (encSolvabilityInstance inst).length) true) ⁻¹'
      nSolvPadded k = nSolvability k := by
    ext inst
    simp only [Set.mem_preimage, nSolvPadded, Set.mem_ofPred_eq, nExpCheck,
      unframe_frame_append, decSolvInst.decode_enc, Bool.and_eq_true, decide_eq_true_eq,
      true_and]
    constructor
    · rintro ⟨w, _, hacc⟩
      exact checkTermsAndZSolve_sound hk inst w hacc
    · intro hmem
      obtain ⟨w, hacc, hlen⟩ := exists_nExpWitness_of_mem_nSolvability hk inst hmem
      refine ⟨w, ?_, hacc⟩
      rw [List.length_append, List.length_replicate]
      omega
  rwa [hpre] at hpad

/-! ### 5. Concrete paper examples and joint non-vacuity witnesses -/

/-- **Example 1.1 (generator)**: `k = 1, d = 1`, `v_{0,1}` assigns weight `1` to `{0}` and `{1}`. -/
@[expose] def ex11Gen : RawDataVec := [([0], [1]), ([1], [1])]

/-- **Example 1.1 (target 1)**: single data point `{0}` with weight `2`. -/
@[expose] def ex11Target2 : RawDataVec := [([0], [2])]

/-- **Example 1.1 (target 2)**: single data point `{0}` with weight `3`. -/
@[expose] def ex11Target3 : RawDataVec := [([0], [3])]

/-- Example 1.1: `v_0(0) = 2` admits a `ℤ`-solution `v_{0,1} + v_{0,2} - v_{1,2}`. -/
theorem ex11_mem_zSolvability : (1, [ex11Gen], ex11Target2) ∈ zSolvability 1 := by
  rw [← zSolvabilityDecide_eq_true_iff (by omega)]
  decide

/-- Example 1.1: `v_0(0) = 3` admits no `ℤ`-solution (all `ℤ`-sums have even total weight). -/
theorem ex11_not_mem_zSolvability : (1, [ex11Gen], ex11Target3) ∉ zSolvability 1 := by
  rw [← zSolvabilityDecide_eq_true_iff (by omega)]
  decide

/-- Example 1.1: `v_0(0) = 2` admits no `ℕ`-solution (every nonzero `ℕ`-sum has ≥ 2 positive
coordinates). -/
theorem ex11_not_mem_nSolvability : (1, [ex11Gen], ex11Target2) ∉ nSolvability 1 := by
  intro hmem
  rw [mem_nSolvability_iff] at hmem
  have hprop : ∀ u ∈ nSums (DataVec.permClosure
      (decodeDataVecFinset 1 1 [ex11Gen] : Set (DataVec ℕ 1 1))),
      (∀ x, 0 ≤ u x 0) ∧ (u ≠ 0 → ∃ x₁ x₂ : KSet ℕ 1, x₁ ≠ x₂ ∧ 0 < u x₁ 0 ∧ 0 < u x₂ 0) := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem g hg =>
      rcases hg with ⟨g₀, hg₀, π, rfl⟩
      rw [Finset.mem_coe, mem_decodeDataVecFinset_iff] at hg₀
      rcases hg₀ with ⟨r, hr, rfl⟩
      rw [List.mem_singleton] at hr
      subst hr
      have hval : ∀ x : KSet ℕ 1, (decodeDataVec 1 1 ex11Gen).permAct π x 0 =
          (if x.1 = {π.symm 0} then (1 : ℤ) else 0) + (if x.1 = {π.symm 1} then 1 else 0) := by
        intro x
        simp only [DataVec.permAct_apply, ex11Gen, decodeDataVec_eq, decodeEntry_eq, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply, Pi.add_apply,
          Finsupp.single_apply, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.card_singleton, ↓reduceDIte]
        have hiff : ∀ c : ℕ, (⟨{c}, Finset.card_singleton c⟩ : KSet ℕ 1) = permKSet π x ↔
            x.1 = {π.symm c} := fun c => by
          constructor
          · intro h
            have h1 : ({c} : Finset ℕ) = x.1.map π.toEmbedding := congrArg Subtype.val h
            ext a
            simp only [Finset.mem_singleton]
            have : π a ∈ ({c} : Finset ℕ) ↔ a ∈ x.1 := by rw [h1]; simp
            simpa [Equiv.eq_symm_apply] using this.symm
          · intro h
            apply Subtype.ext
            change ({c} : Finset ℕ) = x.1.map π.toEmbedding
            rw [h]; simp
        simp only [hiff 0, hiff 1]
        split_ifs <;> rfl
      refine ⟨fun x => by rw [hval x]; split_ifs <;> omega, fun _ => ?_⟩
      refine ⟨⟨{π.symm 0}, Finset.card_singleton _⟩, ⟨{π.symm 1}, Finset.card_singleton _⟩, ?_,
        ?_, ?_⟩
      · intro h
        have h1 : ({π.symm 0} : Finset ℕ) = {π.symm 1} := congrArg Subtype.val h
        have h01 : π.symm 0 = π.symm 1 := Finset.singleton_injective h1
        exact absurd (π.symm.injective h01) (by decide)
      · rw [hval]; simp only [↓reduceIte]; split_ifs <;> omega
      · rw [hval]; simp only [↓reduceIte]; split_ifs <;> omega
    | zero => exact ⟨fun _ => le_refl 0, fun h => absurd rfl h⟩
    | add a b _ _ iha ihb =>
      refine ⟨fun x => add_nonneg (iha.1 x) (ihb.1 x), fun hab => ?_⟩
      by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨x₁, x₂, hne, h1, h2⟩ := ihb.2 (by simpa using hab)
        exact ⟨x₁, x₂, hne, by simpa using h1, by simpa using h2⟩
      · obtain ⟨x₁, x₂, hne, h1, h2⟩ := iha.2 ha0
        exact ⟨x₁, x₂, hne, by have := ihb.1 x₁; simp only [Finsupp.add_apply, Pi.add_apply]; omega,
          by have := ihb.1 x₂; simp only [Finsupp.add_apply, Pi.add_apply]; omega⟩
  obtain ⟨_, htwo⟩ := hprop _ hmem
  have hv_ne : decodeDataVec 1 1 ex11Target2 ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : DataVec ℕ 1 1 => f ⟨{0}, Finset.card_singleton 0⟩ 0) h
    simp [ex11Target2, decodeDataVec_eq, decodeEntry_eq] at h0
  obtain ⟨x₁, x₂, hne, h1, h2⟩ := htwo hv_ne
  have hx_eq : ∀ x : KSet ℕ 1, 0 < decodeDataVec 1 1 ex11Target2 x 0 →
      x = ⟨{0}, Finset.card_singleton 0⟩ := by
    intro x hx
    simp only [ex11Target2, decodeDataVec_eq, decodeEntry_eq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.card_singleton, ↓reduceDIte, Finsupp.single_apply] at hx
    split_ifs at hx with h
    · exact h.symm
    · simp at hx
  exact hne ((hx_eq x₁ h1).trans (hx_eq x₂ h2).symm)

/-- **Example 1.2 / 3.5 (generator)**: `k = 2, d = 1`, unit triangle on `{0, 1, 2}`. -/
@[expose] def ex12Tri : RawDataVec := [([0, 1], [1]), ([1, 2], [1]), ([0, 2], [1])]

/-- **Example 1.2 / 3.5 (target 1)**: single edge `{0, 1}` with weight `6`. -/
@[expose] def ex12Edge6 : RawDataVec := [([0, 1], [6])]

/-- **Example 1.2 / 3.5 (target 2)**: single edge `{0, 1}` with weight `3`. -/
@[expose] def ex12Edge3 : RawDataVec := [([0, 1], [3])]

/-- Example 1.2: a single edge of weight `6` is in `ℤ-Sums(Perm({triangle}))`. -/
theorem ex12_mem_zSolvability : (1, [ex12Tri], ex12Edge6) ∈ zSolvability 2 := by
  rw [← zSolvabilityDecide_eq_true_iff (by omega)]
  decide

/-- Example 1.2 / 3.5: a single edge of weight `3` is NOT in `ℤ-Sums(Perm({triangle}))` (the
degree condition at a single vertex forces weights divisible by `2` and total sum divisible by
`3`). -/
theorem ex12_not_mem_zSolvability : (1, [ex12Tri], ex12Edge3) ∉ zSolvability 2 := by
  rw [← zSolvabilityDecide_eq_true_iff (by omega)]
  decide

/-- Concrete non-vacuity witness for `nSolvability 2`: the generator triangle itself belongs to
`ℕ-Sums(Perm({triangle}))`. -/
theorem ex12_tri_mem_nSolvability : (1, [ex12Tri], ex12Tri) ∈ nSolvability 2 := by
  rw [mem_nSolvability_iff]
  refine mem_nSums_of_mem ⟨decodeDataVec 2 1 ex12Tri, ?_, 1, ?_⟩
  · rw [Finset.mem_coe, mem_decodeDataVecFinset_iff]
    exact ⟨ex12Tri, List.mem_singleton_self _, rfl⟩
  · ext x i
    have h1 : permKSet (1 : Equiv.Perm ℕ) x = x := Subtype.ext (by
      change x.1.map (Equiv.refl ℕ).toEmbedding = x.1
      ext t; simp)
    simp [DataVec.permAct_apply, h1]

/-- Concrete non-vacuity witness for `hypergraphZSum 2`: the reduction of Example 1.2 belongs to
`hypergraphZSum 2`. -/
theorem ex12_mem_hypergraphZSum :
    solvabilityToHypergraph (1, [ex12Tri], ex12Edge6) ∈ hypergraphZSum 2 := by
  have hmem := ex12_mem_zSolvability
  simp only [mem_zSolvability_iff, mem_hypergraphZSum_iff, solvabilityToHypergraph_eq,
    decodeHypergraph_nil_eq_ofDataVec] at hmem ⊢
  have himg : {H : Hypergraph ℕ 2 1 |
      ∃ r ∈ ([ex12Tri].map fun r => (([], r) : RawHypergraph)),
        decodeHypergraph 2 1 r = H} =
      Hypergraph.ofDataVec '' (decodeDataVecFinset 2 1 [ex12Tri] : Set (DataVec ℕ 2 1)) := by
    ext H
    simp [mem_decodeDataVecFinset_iff, decodeHypergraph_nil_eq_ofDataVec, eq_comm]
  rw [himg]
  exact Hypergraph.dataVec_mem_zSums_perm_iff_inZSums.mp hmem

/-- Concrete non-vacuity witness for `nonrevProblem` (Corollary 11.11): the unit triangle has
strictly positive projection `𝔓(triangle) = 3` and is therefore nonreversible in
`Perm({triangle})`. -/
theorem ex12_tri_mem_nonrevProblem : (2, 1, [ex12Tri], ex12Tri) ∈ nonrevProblem := by
  simp only [mem_nonrevProblem_iff, DataVec.isReversible_iff]
  rintro ⟨_, hneg⟩
  have htri_mem : decodeDataVec 2 1 ex12Tri ∈ decodeDataVecFinset 2 1 [ex12Tri] :=
    mem_decodeDataVecFinset_iff.mpr ⟨ex12Tri, List.mem_singleton_self _, rfl⟩
  rw [Finset.insert_eq_of_mem htri_mem] at hneg
  have hproj_tri : DataVec.dataProj (decodeDataVec 2 1 ex12Tri) 0 = 3 := by
    rw [← rawDataProj_eq_dataProj]; decide
  have hnonneg : ∀ u ∈ nSums (DataVec.permClosure
      (decodeDataVecFinset 2 1 [ex12Tri] : Set (DataVec ℕ 2 1))),
      0 ≤ DataVec.dataProj u 0 := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem g hg =>
      rcases hg with ⟨g₀, hg₀, π, rfl⟩
      rw [Finset.mem_coe, mem_decodeDataVecFinset_iff] at hg₀
      rcases hg₀ with ⟨r, hr, rfl⟩
      rw [List.mem_singleton] at hr
      subst hr
      rw [DataVec.dataProj_permAct, hproj_tri]; omega
    | zero => simp
    | add a b _ _ iha ihb => simp only [map_add, Pi.add_apply]; omega
  have hle := hnonneg _ hneg
  simp only [map_neg, Pi.neg_apply, hproj_tri] at hle
  omega

end Papers.arxiv_2109_03025

end
