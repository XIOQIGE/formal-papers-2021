module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg, "Hilbert series of generic
   ideals in products of projective spaces", arXiv:2102.11516, https://arxiv.org/abs/2102.11516,
   DOI: https://doi.org/10.1080/10586458.2021.1925999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11516.Defs

/-!
# Sparse Unimodular Matrix Certificates for Multigraded Quotients

This module builds sparse decidable relation builders and unimodular left-inverse certificates on
`P^1 × P^1` and `(P^1)^3` over any field `k` (via `ℤ`-valued and `ℤ[t]`-valued sparse rows).

## Main declarations

* `Papers.arxiv_2102_11516.p1p1FormOfList`, `Papers.arxiv_2102_11516.p1p1TupleOfList`:
  sparse integer-coefficient bihomogeneous forms on `P^1 × P^1`.
* `Papers.arxiv_2102_11516.finrank_p1p1_quotientPiece_le_of_sparseCert`: sound upper bound
  for `dim_k (S / I)_{a, b}` via a single sparse `decide` certificate.

## Source correspondence

* `main.tex` (`arXiv:2102.11516`): Section 2 (`lines 133–164`).
-/

public section

namespace Papers.arxiv_2102_11516

open GradedAlgebra MvPolynomial MvPowerSeries TauCeti.GradedAlgebra

/-! ### 1. Sparse inner products and `ℤ` left-inverse certificates -/

section SparseCertificates

/-- Sparse integer dot product of a sparse row `List (ℕ × ℤ)` against a dense list `List ℤ`. -/
@[expose] def dotSparseInt (sp : List (ℕ × ℤ)) (v : List ℤ) : ℤ :=
  sp.foldl (fun acc p ↦ acc + p.2 * v.getD p.1 0) 0

private theorem foldl_dotSparseInt (sp : List (ℕ × ℤ)) (v : List ℤ) (acc : ℤ) :
    sp.foldl (fun s p ↦ s + p.2 * v.getD p.1 0) acc =
      acc + sp.foldl (fun s p ↦ s + p.2 * v.getD p.1 0) 0 := by
  induction sp generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih, ih (p.2 * v.getD p.1 0), add_assoc]

/-- Evaluates a sparse `ℤ`-linear combination `sp` against `x : ℕ → M`. -/
noncomputable def evalSparseInt {M : Type*} [AddCommMonoid M] [SMul ℤ M]
    (sp : List (ℕ × ℤ)) (x : ℕ → M) : M :=
  (sp.map fun p ↦ p.2 • x p.1).sum

theorem evalSparseInt_def {M : Type*} [AddCommMonoid M] [SMul ℤ M]
    (sp : List (ℕ × ℤ)) (x : ℕ → M) :
    evalSparseInt sp x = (sp.map fun p ↦ p.2 • x p.1).sum := (rfl)

@[simp]
theorem evalSparseInt_nil {M : Type*} [AddCommMonoid M] [SMul ℤ M] (x : ℕ → M) :
    evalSparseInt [] x = 0 := by
  simp [evalSparseInt_def]

@[simp]
theorem evalSparseInt_cons {M : Type*} [AddCommMonoid M] [SMul ℤ M]
    (p : ℕ × ℤ) (ps : List (ℕ × ℤ)) (x : ℕ → M) :
    evalSparseInt (p :: ps) x = p.2 • x p.1 + evalSparseInt ps x := by
  simp [evalSparseInt_def]

/-- Sparse integer certificate checking `B * M_piv = d • I`, plus index bounds. -/
@[expose] def checkSparseIntCert (nCols : ℕ) (freeIdxs pivIdxs : List ℕ)
    (rels : List (List (ℕ × ℤ))) (B : List (List (ℕ × ℤ))) (d : ℤ) : Bool :=
  freeIdxs.all (· < nCols) &&
  pivIdxs.all (· < nCols) &&
  (List.range nCols).all (fun i ↦ freeIdxs.contains i || pivIdxs.contains i) &&
  rels.all (fun row ↦ row.all fun p ↦ p.1 < nCols) &&
  (B.length == pivIdxs.length) &&
  B.all (fun row ↦ row.all fun p ↦ p.1 < rels.length) &&
  let Mcols := pivIdxs.map fun c ↦ rels.map fun row ↦
    row.foldl (fun acc p ↦ if p.1 == c then acc + p.2 else acc) 0
  (List.range B.length).all fun i ↦
    (List.range Mcols.length).all fun j ↦
      dotSparseInt (B.getD i []) (Mcols.getD j []) == (if i == j then d else 0)

private theorem foldl_filter_sum (row : List (ℕ × ℤ)) (c : ℕ) (acc : ℤ) :
    row.foldl (fun s p ↦ if p.1 == c then s + p.2 else s) acc =
      acc + ((row.filter fun p ↦ p.1 == c).map Prod.snd).sum := by
  induction row generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.filter_cons]
    split_ifs with hpc
    · simp only [List.map_cons, List.sum_cons]
      rw [ih (acc + p.2)]
      ring
    · exact ih acc

/-- Unpack a sparse list `List (ℕ × ℤ)` into a dense list of length `len`. -/
private def unpackSparseInt (len : ℕ) (sp : List (ℕ × ℤ)) : List ℤ :=
  (List.range len).map fun i ↦
    ((sp.filter fun p ↦ p.1 == i).map Prod.snd).sum

private theorem unpackSparseInt_length (len : ℕ) (sp : List (ℕ × ℤ)) :
    (unpackSparseInt len sp).length = len := by
  simp [unpackSparseInt]

private theorem unpackSparseInt_getD (len : ℕ) (sp : List (ℕ × ℤ)) (i : ℕ) (hi : i < len) :
    (unpackSparseInt len sp).getD i 0 =
      ((sp.filter fun p ↦ p.1 == i).map Prod.snd).sum := by
  simp [unpackSparseInt, List.getD_eq_getElem?_getD, hi]

private theorem sum_unpackSparseInt_smul {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (len : ℕ) (sp : List (ℕ × ℤ)) (hsp : ∀ p ∈ sp, p.1 < len) (x : ℕ → M) :
    (∑ j : Fin len, (unpackSparseInt len sp).getD j.1 0 • x j.1) = evalSparseInt sp x := by
  have h1 : ∀ (k : ℕ) (hk : k ≤ len),
      (∑ j : Fin len,
        (if j.1 < k then ((sp.filter fun p ↦ p.1 == j.1).map Prod.snd).sum else 0) • x j.1) =
      evalSparseInt (sp.filter fun p ↦ p.1 < k) x := by
    intro k hk
    induction k with
    | zero => simp [evalSparseInt]
    | succ k ih =>
      have hk' : k ≤ len := Nat.le_of_succ_le hk
      have hsing : ((sp.filter fun p ↦ p.1 == k).map Prod.snd).sum • x k =
          ∑ j : Fin len,
            (if j.1 == k then ((sp.filter fun p ↦ p.1 == j.1).map Prod.snd).sum else 0) •
              x j.1 := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hj
          have hne : (j.1 == k) = false := beq_false_of_ne (fun h ↦ hj (Fin.ext h))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsplit : (∑ j : Fin len,
          (if j.1 < k + 1 then ((sp.filter fun p ↦ p.1 == j.1).map Prod.snd).sum else 0) •
            x j.1) =
          (∑ j : Fin len,
            (if j.1 < k then ((sp.filter fun p ↦ p.1 == j.1).map Prod.snd).sum else 0) •
              x j.1) +
          ((sp.filter fun p ↦ p.1 == k).map Prod.snd).sum • x k := by
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : j.1 < k
        · have hlt1 : j.1 < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : (j.1 == k) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
          simp [hlt, hlt1, hne]
        · by_cases heq : j.1 = k
          · subst heq; simp
          · have hn1 : ¬ j.1 < k + 1 := by omega
            have hne : (j.1 == k) = false := beq_false_of_ne heq
            simp [hlt, hn1, hne]
      rw [hsplit, ih hk']
      clear ih hsing hsplit
      induction sp with
      | nil => simp [evalSparseInt]
      | cons p ps ihp =>
        have ihp' := ihp (fun q hq ↦ hsp q (List.mem_cons_of_mem p hq))
        simp only [List.filter_cons]
        by_cases hlt : p.1 < k <;> by_cases heq : p.1 = k <;> by_cases hlt1 : p.1 < k + 1
        · omega
        · omega
        · have hbeq : (p.1 == k) = false := beq_false_of_ne heq
          have hd1 : decide (p.1 < k) = true := decide_eq_true hlt
          have hd2 : decide (p.1 < k + 1) = true := decide_eq_true hlt1
          simp only [hd1, hd2, hbeq, Bool.false_eq_true, ite_true, ite_false,
            evalSparseInt, List.map_cons, List.sum_cons] at ihp' ⊢
          rw [← ihp', add_assoc]
        · omega
        · have hbeq : (p.1 == k) = true := beq_iff_eq.2 heq
          have hd1 : decide (p.1 < k) = false := decide_eq_false hlt
          have hd2 : decide (p.1 < k + 1) = true := decide_eq_true hlt1
          simp only [hd1, hd2, hbeq, Bool.false_eq_true, ite_true, ite_false,
            evalSparseInt, List.map_cons, List.sum_cons] at ihp' ⊢
          rw [← ihp', heq, add_smul]
          abel
        · omega
        · omega
        · have hbeq : (p.1 == k) = false := beq_false_of_ne heq
          have hd1 : decide (p.1 < k) = false := decide_eq_false hlt
          have hd2 : decide (p.1 < k + 1) = false := decide_eq_false hlt1
          simp only [hd1, hd2, hbeq, Bool.false_eq_true, ite_false] at ihp' ⊢
          exact ihp'
  have hsum_eq : (∑ j : Fin len, (unpackSparseInt len sp).getD j.1 0 • x j.1) =
      ∑ j : Fin len,
        (if j.1 < len then ((sp.filter fun p ↦ p.1 == j.1).map Prod.snd).sum else 0) •
          x j.1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [unpackSparseInt_getD len sp j.1 j.2]
    simp only [j.2, ↓reduceIte]
  rw [hsum_eq, h1 len (le_refl len)]
  congr 1
  exact List.filter_eq_self.2 (by simpa using hsp)

private theorem dotInt_unpackSparseInt_left (sp : List (ℕ × ℤ)) (v : List ℤ) {len : ℕ}
    (hsp : ∀ p ∈ sp, p.1 < len) (hv : v.length ≤ len) :
    dotInt (unpackSparseInt len sp) v = dotSparseInt sp v := by
  have hdot : dotInt (unpackSparseInt len sp) v =
      (∑ r : Fin len, (unpackSparseInt len sp).getD r.1 0 * v.getD r.1 0) := by
    have := sum_eq_dotInt (k := ℤ) (unpackSparseInt len sp) v
      (le_of_eq (unpackSparseInt_length len sp)) hv
    simpa only [Int.cast_id] using this.symm
  have hsp_sum : (∑ r : Fin len, (unpackSparseInt len sp).getD r.1 0 * v.getD r.1 0) =
      evalSparseInt sp (fun i ↦ v.getD i 0) := by
    simpa [smul_eq_mul] using
      sum_unpackSparseInt_smul len sp hsp (fun i ↦ v.getD i 0)
  rw [hdot, hsp_sum]
  clear hdot hsp_sum hsp
  induction sp with
  | nil => simp [evalSparseInt, dotSparseInt]
  | cons p ps ih =>
    have ih' : (evalSparseInt ps fun i ↦ v.getD i 0) = dotSparseInt ps v := ih
    simp only [evalSparseInt, List.map_cons, List.sum_cons, smul_eq_mul, dotSparseInt,
      List.foldl_cons, zero_add] at ih' ⊢
    rw [foldl_dotSparseInt, ih']

/-- General sparse-matrix upper bound theorem for any `MvPolynomial σ k` quotient piece. -/
theorem finrank_quotientPiece_le_of_sparseIntCert {ι σ k : Type*} [Field k] {w : σ → (ι →₀ ℕ)}
    {I : Ideal (MvPolynomial σ k)} {α : ι →₀ ℕ}
    (surv : List (σ →₀ ℕ)) (hsurv : ∀ e ∈ surv, Finsupp.weight w e = α)
    (freeIdxs pivIdxs : List ℕ)
    (hgen_cov : ∀ e : σ →₀ ℕ, Finsupp.weight w e = α →
      MvPolynomial.monomial e (1 : k) ∈ I ∨ e ∈ surv)
    (rels : List (List (ℕ × ℤ)))
    (hrels : ∀ r : Fin rels.length,
      (evalSparseInt rels[r] fun j ↦
        if hj : j < surv.length then
          Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]'hj) (1 : k))
        else 0) = 0)
    (B : List (List (ℕ × ℤ))) {d : ℤ} (hd : (d : k) ≠ 0)
    (hcert : checkSparseIntCert surv.length freeIdxs pivIdxs rels B d = true) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k w) I α) ≤
      freeIdxs.length := by
  classical
  have hc := hcert
  dsimp only [checkSparseIntCert] at hc
  repeat rw [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hfree_b, hpiv_b⟩, hcov_b⟩, hrels_b⟩, hlen_b⟩, hB_b⟩, hmat_b⟩
  have hfree_lt : ∀ i ∈ freeIdxs, i < surv.length := fun i hi ↦ by
    simpa using List.all_eq_true.1 hfree_b i hi
  have hpiv_lt : ∀ i ∈ pivIdxs, i < surv.length := fun i hi ↦ by
    simpa using List.all_eq_true.1 hpiv_b i hi
  have hcov : ∀ i < surv.length, i ∈ freeIdxs ∨ i ∈ pivIdxs := fun i hi ↦ by
    have h1 := List.all_eq_true.1 hcov_b i (List.mem_range.2 hi)
    rw [Bool.or_eq_true] at h1
    rcases h1 with hf | hp
    · exact Or.inl (List.contains_iff_mem.1 hf)
    · exact Or.inr (List.contains_iff_mem.1 hp)
  have hrels_bound : ∀ r ∈ rels, ∀ p ∈ r, p.1 < surv.length := fun r hr p hp ↦ by
    have hr1 := List.all_eq_true.1 hrels_b r hr
    simpa using List.all_eq_true.1 hr1 p hp
  have hB_bound : ∀ b ∈ B, ∀ p ∈ b, p.1 < rels.length := fun b hb p hp ↦ by
    have hb1 := List.all_eq_true.1 hB_b b hb
    simpa using List.all_eq_true.1 hb1 p hp
  let relsDense : List (List ℤ) := rels.map (unpackSparseInt surv.length)
  let Bdense : List (List ℤ) := B.map (unpackSparseInt rels.length)
  refine finrank_quotientPiece_le_of_intCert surv hsurv freeIdxs pivIdxs hfree_lt hpiv_lt hcov
    hgen_cov relsDense ?_ Bdense ?_ hd ?_
  · intro r
    have hr_lt : r.1 < rels.length := by simpa [relsDense] using r.2
    let x : ℕ → (MvPolynomial σ k ⧸ I) := fun j ↦
      if hj : j < surv.length then
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]'hj) (1 : k))
      else 0
    have hr_zero := hrels ⟨r.1, hr_lt⟩
    have hre_eq : relsDense[r] = unpackSparseInt surv.length (rels[r.1]'hr_lt) := by
      simp [relsDense]
    rw [hre_eq]
    have hcast : ∀ j : Fin surv.length,
        ((unpackSparseInt surv.length (rels[r.1]'hr_lt)).getD j.1 0 : k) •
          Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k)) =
        ((unpackSparseInt surv.length (rels[r.1]'hr_lt)).getD j.1 0) • x j.1 := by
      intro j
      have hx : x j.1 = Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k)) := by
        dsimp only [x]
        simp only [j.2, ↓reduceDIte, Fin.getElem_fin]
      rw [hx, ← Int.cast_smul_eq_zsmul k]
    simp_rw [hcast]
    rw [sum_unpackSparseInt_smul surv.length (rels[r.1]'hr_lt)
      (hrels_bound _ (List.getElem_mem hr_lt)) x]
    exact hr_zero
  · intro b hb
    simp only [Bdense, List.mem_map] at hb
    obtain ⟨sp, _, rfl⟩ := hb
    simp [relsDense, unpackSparseInt_length]
  · have hlen_eq : B.length = pivIdxs.length := beq_iff_eq.1 hlen_b
    rw [checkIntLeftInv_def, Bool.and_eq_true]
    refine ⟨by simp [Bdense, relsDense, hlen_eq], ?_⟩
    rw [List.all_eq_true]
    intro i hi
    have hi_B : i < B.length := by simpa [Bdense] using List.mem_range.1 hi
    rw [List.all_eq_true]
    intro j hj
    have hj_piv : j < pivIdxs.length := by simpa [relsDense] using List.mem_range.1 hj
    rw [beq_iff_eq]
    have hcell := List.all_eq_true.1
      (List.all_eq_true.1 hmat_b i (List.mem_range.2 hi_B))
      j (List.mem_range.2 (by simpa using hj_piv))
    have hcell_eq := beq_iff_eq.1 hcell
    have hB_get : Bdense.getD i [] = unpackSparseInt rels.length (B[i]'hi_B) := by
      simp [Bdense, List.getD_eq_getElem?_getD, hi_B]
    have hcol_get : (pivIdxs.map fun c ↦ relsDense.map fun row ↦ row.getD c 0).getD j [] =
        rels.map fun row ↦ ((row.filter fun p ↦ p.1 == pivIdxs[j]'hj_piv).map Prod.snd).sum := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hj_piv, List.getElem?_eq_getElem,
        Option.map_some, Option.getD_some, relsDense, List.map_map]
      refine List.map_congr_left fun row _ ↦ ?_
      exact unpackSparseInt_getD surv.length row (pivIdxs[j]'hj_piv)
        (hpiv_lt _ (List.getElem_mem hj_piv))
    rw [hB_get, hcol_get]
    rw [dotInt_unpackSparseInt_left (B[i]'hi_B) _
      (hB_bound _ (List.getElem_mem hi_B)) (by simp)]
    have hMcol :
        (pivIdxs.map fun c ↦ rels.map fun row ↦
          row.foldl (fun acc p ↦ if p.1 == c then acc + p.2 else acc) 0).getD j [] =
        rels.map fun row ↦ ((row.filter fun p ↦ p.1 == pivIdxs[j]'hj_piv).map Prod.snd).sum := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hj_piv, List.getElem?_eq_getElem,
        Option.map_some, Option.getD_some]
      refine List.map_congr_left fun row _ ↦ ?_
      simpa using foldl_filter_sum row (pivIdxs[j]'hj_piv) 0
    rw [← hMcol]
    simpa [List.getD_eq_getElem?_getD, hi_B] using hcell_eq

end SparseCertificates

/-! ### 2. `P^1 × P^1` sparse form constructors and `decide`-verified certificates -/

section P1P1Certs

/-- Sparse bihomogeneous form of bidegree `(d, e)` on `P^1 × P^1` with integer coefficients. -/
noncomputable def p1p1FormOfList (k : Type*) [Field k] (d e : ℕ)
    (terms : List ((ℕ × ℕ) × ℤ)) : MvPolynomial (Fin 2 ⊕ Fin 2) k :=
  (terms.map fun p ↦
    if p.1.1 ≤ d ∧ p.1.2 ≤ e then
      (p.2 : k) • MvPolynomial.monomial (p1p1Exp p.1.1 (d - p.1.1) p.1.2 (e - p.1.2)) 1
    else 0).sum

theorem isWeightedHomogeneous_p1p1FormOfList (k : Type*) [Field k] (d e : ℕ)
    (terms : List ((ℕ × ℕ) × ℤ)) :
    IsWeightedHomogeneous p1p1Weights (p1p1FormOfList k d e terms) (bideg d e) := by
  unfold p1p1FormOfList
  induction terms with
  | nil => simp [isWeightedHomogeneous_zero]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    refine IsWeightedHomogeneous.add ?_ ih
    split_ifs with hle
    · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [p1p1Exp_weight, Nat.add_sub_cancel' hle.1, Nat.add_sub_cancel' hle.2]
    · exact isWeightedHomogeneous_zero _ _ _

/-- Builds a `WeightedFormTuple` on `P^1 × P^1` from a list of `(d, e, terms)` entries. -/
noncomputable def p1p1TupleOfList (k : Type*) [Field k]
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) :
    WeightedFormTuple k p1p1Weights (fun l : Fin fs.length ↦ bideg fs[l].1 fs[l].2.1) :=
  fun l ↦ ⟨p1p1FormOfList k fs[l].1 fs[l].2.1 fs[l].2.2,
    isWeightedHomogeneous_p1p1FormOfList k _ _ _⟩

/-- Canonical list of all `p1p1Exp` exponents of bidegree `(a, b)` in `(i, j)` lexicographic
order `i * (b + 1) + j`. -/
noncomputable def p1p1SurvExps (a b : ℕ) : List ((Fin 2 ⊕ Fin 2) →₀ ℕ) :=
  (p1p1ExpsList a b).map fun t ↦ p1p1Exp t.1 t.2.1 t.2.2.1 t.2.2.2

theorem p1p1SurvExps_length (a b : ℕ) : (p1p1SurvExps a b).length = (a + 1) * (b + 1) := by
  simp [p1p1SurvExps, p1p1ExpsList_def]

/-- Sparse relation rows of multiplication by `(fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)))` into
bidegree `(a, b)`, indexed by column `i * (b + 1) + j`. -/
@[expose] def p1p1RelsCore (a b : ℕ)
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) : List (List (ℕ × ℤ)) :=
  fs.flatMap fun f ↦
    if f.1 ≤ a ∧ f.2.1 ≤ b then
      (List.range (a - f.1 + 1)).flatMap fun i₀ ↦
        (List.range (b - f.2.1 + 1)).map fun j₀ ↦
          f.2.2.filterMap fun t ↦
            if t.1.1 ≤ f.1 ∧ t.1.2 ≤ f.2.1 then
              some ((i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2), t.2)
            else none
    else []

private theorem p1p1ExpsList_getElem (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    (p1p1ExpsList a b)[i * (b + 1) + j]'(by
      have hlen : (p1p1ExpsList a b).length = (a + 1) * (b + 1) := by
        simp [p1p1ExpsList_def]
      rw [hlen]
      nlinarith) = (i, a - i, j, b - j) := by
  have hflat : ∀ (n m : ℕ) (g : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (i₀ j₀ : ℕ)
      (hi₀ : i₀ < n) (hj₀ : j₀ < m),
      ((List.range n).flatMap (fun i' ↦ (List.range m).map (g i')))[i₀ * m + j₀]'(by
        simp; nlinarith) = g i₀ j₀ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ hi₀; simp at hi₀
    | succ n ihn =>
      intro m g i₀ j₀ hi₀ hj₀
      have hr : List.range (n + 1) = 0 :: (List.range n).map Nat.succ := List.range_succ_eq_map
      simp only [hr, List.flatMap_cons, List.flatMap_map]
      cases i₀ with
      | zero =>
        simp only [Nat.zero_mul, zero_add]
        rw [List.getElem_append_left (by simp [hj₀])]
        simp
      | succ i₀ =>
        have hlen0 : ((List.range m).map (g 0)).length = m := by simp
        have hidx_gt : m ≤ (i₀ + 1) * m + j₀ := by nlinarith
        rw [List.getElem_append_right (by simpa [hlen0] using hidx_gt)]
        have heq : (i₀ + 1) * m + j₀ - ((List.range m).map (g 0)).length = i₀ * m + j₀ := by
          rw [hlen0, Nat.add_mul, one_mul, add_assoc, add_comm m j₀, ← add_assoc,
            Nat.add_sub_cancel]
        simp_rw [heq]
        exact ihn m (fun i' j' ↦ g (i' + 1) j') i₀ j₀ (Nat.lt_of_succ_lt_succ hi₀) hj₀
  simpa only [p1p1ExpsList_def] using
    hflat (a + 1) (b + 1) (fun i' j' ↦ (i', a - i', j', b - j')) i j
      (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj)

private theorem evalSparseInt_filterMap_p1p1 {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 2 ⊕ Fin 2) k)) (a b d e i₀ j₀ : ℕ)
    (hde : d ≤ a ∧ e ≤ b) (hi₀ : i₀ < a - d + 1) (hj₀ : j₀ < b - e + 1)
    (terms : List ((ℕ × ℕ) × ℤ)) :
    let surv := p1p1SurvExps a b
    let x : ℕ → (MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I) := fun j ↦
      if hj : j < surv.length then
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]'hj) (1 : k))
      else 0
    evalSparseInt (terms.filterMap fun t ↦
      if t.1.1 ≤ d ∧ t.1.2 ≤ e then
        some ((i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2), t.2)
      else none) x =
      Ideal.Quotient.mk I
        (MvPolynomial.monomial (p1p1Exp i₀ (a - d - i₀) j₀ (b - e - j₀)) 1 *
          p1p1FormOfList k d e terms) := by
  intro surv x
  induction terms with
  | nil => simp [evalSparseInt, p1p1FormOfList]
  | cons t ts ih =>
    simp only [List.filterMap_cons, p1p1FormOfList, List.map_cons, List.sum_cons,
      mul_add, map_add] at ih ⊢
    split_ifs with ht
    · simp only [evalSparseInt, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      congr 1
      have hi_sum : i₀ + t.1.1 ≤ a := by omega
      have hj_sum : j₀ + t.1.2 ≤ b := by omega
      have hidx_lt : (i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2) < surv.length := by
        rw [p1p1SurvExps_length]
        nlinarith
      have hsurv_at : surv[(i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2)]'hidx_lt =
          p1p1Exp (i₀ + t.1.1) (a - (i₀ + t.1.1)) (j₀ + t.1.2) (b - (j₀ + t.1.2)) := by
        simp only [surv, p1p1SurvExps, List.getElem_map]
        rw [p1p1ExpsList_getElem a b (i₀ + t.1.1) (j₀ + t.1.2) hi_sum hj_sum]
      have hx_at : x ((i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2)) =
          Ideal.Quotient.mk I (MvPolynomial.monomial
            (p1p1Exp (i₀ + t.1.1) (a - (i₀ + t.1.1)) (j₀ + t.1.2) (b - (j₀ + t.1.2))) 1) := by
        dsimp only [x]
        simp only [hidx_lt, ↓reduceDIte, hsurv_at]
      have hexp_eq : p1p1Exp i₀ (a - d - i₀) j₀ (b - e - j₀) +
            p1p1Exp t.1.1 (d - t.1.1) t.1.2 (e - t.1.2) =
          p1p1Exp (i₀ + t.1.1) (a - (i₀ + t.1.1)) (j₀ + t.1.2) (b - (j₀ + t.1.2)) := by
        rw [p1p1Exp_add]
        congr 2 <;> omega
      have hmul_eq : MvPolynomial.monomial (p1p1Exp i₀ (a - d - i₀) j₀ (b - e - j₀)) (1 : k) *
          ((t.2 : k) • MvPolynomial.monomial (p1p1Exp t.1.1 (d - t.1.1) t.1.2 (e - t.1.2)) 1) =
          t.2 • MvPolynomial.monomial
            (p1p1Exp (i₀ + t.1.1) (a - (i₀ + t.1.1)) (j₀ + t.1.2) (b - (j₀ + t.1.2))) 1 := by
        rw [mul_smul_comm, MvPolynomial.monomial_mul_monomial, mul_one, hexp_eq,
          Int.cast_smul_eq_zsmul]
      have hidx_eq : (i₀ + t.1.1) * b + (i₀ + t.1.1) * 1 + (j₀ + t.1.2) =
          (i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2) := by ring
      rw [hidx_eq, hx_at, hmul_eq, map_zsmul]
    · simpa [mul_zero, map_zero, zero_add] using ih

theorem finrank_p1p1_quotientPiece_le_of_sparseCert {k : Type*} [Field k] (a b : ℕ)
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)))
    (freeIdxs pivIdxs : List ℕ) (B : List (List (ℕ × ℤ))) {d : ℤ} (hd : (d : k) ≠ 0)
    (hcert : checkSparseIntCert ((a + 1) * (b + 1)) freeIdxs pivIdxs
      (p1p1RelsCore a b fs) B d = true) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (idealOfTuple (p1p1TupleOfList k fs)) (bideg a b)) ≤ freeIdxs.length := by
  let surv := p1p1SurvExps a b
  have hsurv_len : surv.length = (a + 1) * (b + 1) := p1p1SurvExps_length a b
  refine finrank_quotientPiece_le_of_sparseIntCert surv ?_ freeIdxs pivIdxs ?_
    (p1p1RelsCore a b fs) ?_ B hd (hsurv_len ▸ hcert)
  · intro e he
    simp only [surv, p1p1SurvExps, p1p1ExpsList_def, List.mem_map, List.mem_flatMap,
      List.mem_range] at he
    rcases he with ⟨t, ⟨i₀, hi₀, j₀, hj₀, rfl⟩, rfl⟩
    simp only [p1p1Exp_weight]
    rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ hi₀), Nat.add_sub_cancel' (Nat.le_of_lt_succ hj₀)]
  · intro e he
    right
    obtain ⟨i, hi, j, hj, rfl⟩ := eq_p1p1Exp_of_weight he
    simp only [surv, p1p1SurvExps, p1p1ExpsList_def, List.mem_map]
    refine ⟨(i, a - i, j, b - j), List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
      List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩⟩, rfl⟩
  · intro r
    let I := idealOfTuple (p1p1TupleOfList k fs)
    have hmem : (p1p1RelsCore a b fs)[r] ∈ p1p1RelsCore a b fs := List.getElem_mem r.2
    have hmem' : (p1p1RelsCore a b fs)[r] ∈ fs.flatMap fun f ↦
        if f.1 ≤ a ∧ f.2.1 ≤ b then
          (List.range (a - f.1 + 1)).flatMap fun i₀ ↦
            (List.range (b - f.2.1 + 1)).map fun j₀ ↦
              f.2.2.filterMap fun t ↦
                if t.1.1 ≤ f.1 ∧ t.1.2 ≤ f.2.1 then
                  some ((i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2), t.2)
                else none
        else [] := hmem
    rw [List.mem_flatMap] at hmem'
    rcases hmem' with ⟨f, hf, hrow⟩
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hf
    split_ifs at hrow with hdeg
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
      rcases hrow with ⟨i₀, hi₀, j₀, hj₀, hrow_eq⟩
      rw [← hrow_eq]
      change evalSparseInt _ _ = 0
      rw [evalSparseInt_filterMap_p1p1 I a b fs[l].1 fs[l].2.1 i₀ j₀ hdeg hi₀ hj₀ fs[l].2.2]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine I.mul_mem_left _ ?_
      dsimp only [I]
      rw [idealOfTuple_def]
      exact Ideal.subset_span (Set.mem_range.2 ⟨⟨l, hl⟩, rfl⟩)
    · simp at hrow

end P1P1Certs

end Papers.arxiv_2102_11516
