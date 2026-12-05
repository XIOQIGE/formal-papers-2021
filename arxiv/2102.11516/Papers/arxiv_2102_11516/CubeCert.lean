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

public import Papers.arxiv_2102_11516.MatrixCert

/-!
# Polynomial Left-Inverse Certificates and `(P^1)^3` Matrix Certificates

This module extends the sparse integer matrix certificates from `MatrixCert` to:

1. Decidable univariate-polynomial (`PolyZ`, i.e. `ℤ[t]`) left-inverse certificates
   (`finrank_quotientPiece_le_of_polyCert`), used for characteristic-independent parametric
   witnesses over arbitrary infinite fields.
2. Sparse integer (`finrank_p1Cube_quotientPiece_le_of_sparseCert`) and polynomial
   (`finrank_p1Cube_quotientPiece_le_of_polyCert`) upper-bound certificates for tridegree
   quotient pieces in `(P^1)^3`.

## Main declarations

* `Papers.arxiv_2102_11516.finrank_quotientPiece_le_of_polyCert`: sound quotient-dimension upper
  bound from a `PolyZ` left-inverse certificate evaluated at any `t : k`.
* `Papers.arxiv_2102_11516.p1CubeFormOfList`, `Papers.arxiv_2102_11516.p1CubeTupleOfList`,
  `Papers.arxiv_2102_11516.finrank_p1Cube_quotientPiece_le_of_sparseCert`: integer `(P^1)^3`
  certificates.
* `Papers.arxiv_2102_11516.p1CubePolyFormOfList`,
  `Papers.arxiv_2102_11516.p1CubePolyTupleOfList`,
  `Papers.arxiv_2102_11516.finrank_p1Cube_quotientPiece_le_of_polyCert`: parametric `(P^1)^3`
  certificates over `ℤ[t]`.

## Source correspondence

* `main.tex` (`arXiv:2102.11516`): Section 2 (`lines 163–164`).
-/

public section

namespace Papers.arxiv_2102_11516

open GradedAlgebra MvPolynomial MvPowerSeries TauCeti.GradedAlgebra

/-! ### 1. General `PolyZ` left-inverse certificates -/

section PolyZCertificates

/-- Quotient-dimension upper bound from a `PolyZ` left-inverse certificate evaluated at `t : k`,
valid over any field `k` whenever `evalPolyZ t d ≠ 0`. -/
theorem finrank_quotientPiece_le_of_polyCert {ι σ k : Type*} [Field k] {w : σ → (ι →₀ ℕ)}
    {I : Ideal (MvPolynomial σ k)} {α : ι →₀ ℕ} (t : k)
    (surv : List (σ →₀ ℕ)) (hsurv : ∀ e ∈ surv, Finsupp.weight w e = α)
    (freeIdxs pivIdxs : List ℕ)
    (hfree_lt : ∀ i ∈ freeIdxs, i < surv.length)
    (hpiv_lt : ∀ i ∈ pivIdxs, i < surv.length)
    (hcov : ∀ i < surv.length, i ∈ freeIdxs ∨ i ∈ pivIdxs)
    (hgen_cov : ∀ e : σ →₀ ℕ, Finsupp.weight w e = α →
      MvPolynomial.monomial e (1 : k) ∈ I ∨ e ∈ surv)
    (rels : List (List PolyZ))
    (hrels : ∀ r : Fin rels.length,
      (∑ j : Fin surv.length,
        evalPolyZ t (rels[r].getD j.1 []) •
          Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) = 0)
    (B : List (List PolyZ)) (hB_len : ∀ b ∈ B, b.length ≤ rels.length)
    {d : PolyZ} (hd : evalPolyZ t d ≠ 0)
    (hcert : checkPolyZLeftInv B
      (pivIdxs.map fun c ↦ rels.map fun row ↦ row.getD c []) d = true) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k w) I α) ≤
      freeIdxs.length := by
  classical
  let freeExps : List (σ →₀ ℕ) :=
    freeIdxs.attach.map fun i ↦ surv[i.1]' (hfree_lt i.1 i.2)
  have hfreeExps_len : freeExps.length = freeIdxs.length := by simp [freeExps]
  rw [← hfreeExps_len]
  refine finrank_quotientPiece_le_of_span (w := w) freeExps ?_ ?_
  · intro e he
    simp only [freeExps, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact hsurv _ (List.getElem_mem _)
  · let S := Submodule.span k (Set.range fun j : Fin freeExps.length ↦
        Ideal.Quotient.mk I (MvPolynomial.monomial (freeExps[j]) (1 : k)))
    have hidx_mem_free : ∀ i (hi : i < surv.length), i ∈ freeIdxs →
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[i]) (1 : k)) ∈ S := by
      intro i hi hmem
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
      have hidx : freeExps[j]'(by simp [freeExps, hj_lt]) = surv[i] := by
        simp [freeExps, hj_eq]
      rw [← hidx]
      exact Submodule.subset_span (Set.mem_range.2 ⟨⟨j, by simp [freeExps, hj_lt]⟩, rfl⟩)
    let Mcols := pivIdxs.map fun c ↦ rels.map fun row ↦ row.getD c []
    have hcert_and : (B.length == Mcols.length) = true ∧
        ((List.range B.length).all fun i ↦ (List.range Mcols.length).all fun j ↦
          eqPolyZ (dotPolyZ (B.getD i []) (Mcols.getD j [])) (if i == j then d else [])) =
          true := by
      have hc := hcert
      rw [checkPolyZLeftInv_def, Bool.and_eq_true] at hc
      exact hc
    have hlen_eq : B.length = pivIdxs.length := by
      have := beq_iff_eq.1 hcert_and.1
      simpa [Mcols] using this
    have hmat_eq : ∀ (i) (_ : i < B.length) (j) (hj : j < pivIdxs.length),
        evalPolyZ t (dotPolyZ (B.getD i []) (rels.map fun row ↦ row.getD (pivIdxs[j]'hj) [])) =
          if i = j then evalPolyZ t d else 0 := by
      intro i hi j hj
      have hall := List.all_eq_true.1 hcert_and.2 i (List.mem_range.2 hi)
      have hj' : j ∈ List.range Mcols.length := List.mem_range.2 (by simpa [Mcols] using hj)
      have hij := List.all_eq_true.1 hall j hj'
      have hcol : Mcols.getD j [] = rels.map fun row ↦ row.getD (pivIdxs[j]) [] := by
        simp [Mcols, List.getD_eq_getElem?_getD, hj]
      have hev := evalPolyZ_eq_of_eqPolyZ t hij
      rw [hcol] at hev
      rw [hev]
      by_cases hij_eq : i = j
      · simp [hij_eq]
      · simp [hij_eq, beq_false_of_ne hij_eq]
    have hpiv_mem : ∀ p (hp : p < pivIdxs.length),
        Ideal.Quotient.mk I
          (MvPolynomial.monomial (surv[pivIdxs[p]]'(hpiv_lt _ (List.getElem_mem hp))) 1) ∈ S := by
      intro p hp
      let coeffPiv : Fin rels.length → k := fun r ↦ evalPolyZ t ((B.getD p []).getD r.1 [])
      have hcomb0 :
          (∑ r : Fin rels.length, coeffPiv r •
            ∑ j : Fin surv.length,
              evalPolyZ t (rels[r].getD j.1 []) •
                Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hrels r, smul_zero]
      have hswap :
          (∑ j : Fin surv.length,
            (∑ r : Fin rels.length, coeffPiv r * evalPolyZ t (rels[r].getD j.1 [])) •
              Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) = 0 := by
        rw [← hcomb0]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul]
      let c_of : Fin surv.length → k := fun j ↦
        ∑ r : Fin rels.length, coeffPiv r * evalPolyZ t (rels[r].getD j.1 [])
      let x_of : Fin surv.length → (MvPolynomial σ k ⧸ I) := fun j ↦
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))
      have hpiv_inj : ∀ a b : Fin pivIdxs.length, pivIdxs[a.1] = pivIdxs[b.1] → a = b := by
        intro a b hab
        have hlt_a : a.1 < B.length := by rw [hlen_eq]; exact a.2
        have hdiag_a :
            evalPolyZ t (dotPolyZ (B.getD a.1 [])
              (rels.map fun row ↦ row.getD (pivIdxs[a.1]) [])) = evalPolyZ t d := by
          simpa using hmat_eq a.1 hlt_a a.1 a.2
        have hdiag_b :
            evalPolyZ t (dotPolyZ (B.getD a.1 [])
              (rels.map fun row ↦ row.getD (pivIdxs[b.1]) [])) =
              if a.1 = b.1 then evalPolyZ t d else 0 :=
          hmat_eq a.1 hlt_a b.1 b.2
        rw [← hab, hdiag_a] at hdiag_b
        by_contra hne
        have hne_nat : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
        rw [ite_eq_right hne_nat] at hdiag_b
        exact hd hdiag_b
      have hsplit :
          (∑ j : Fin surv.length, c_of j • x_of j) =
            (∑ q : Fin pivIdxs.length,
              c_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ •
                x_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩) +
            (∑ j ∈ Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∉ pivIdxs,
              c_of j • x_of j) := by
        have hpiv_map :
            (Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∈ pivIdxs) =
              Finset.univ.image (fun q : Fin pivIdxs.length ↦
                (⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ : Fin surv.length)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj
            obtain ⟨q, hq, hqj⟩ := List.getElem_of_mem hj
            exact ⟨⟨q, hq⟩, Fin.ext hqj⟩
          · rintro ⟨q, rfl⟩
            exact List.getElem_mem q.2
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin surv.length ↦ j.1 ∈ pivIdxs),
          hpiv_map, Finset.sum_image]
        intro a _ b _ hab
        exact hpiv_inj a b (congrArg Fin.val hab)
      have hterm_piv : ∀ q : Fin pivIdxs.length,
          c_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ =
            if p = q.1 then evalPolyZ t d else 0 := by
        intro q
        dsimp only [c_of, coeffPiv]
        have hcol_len :
            (rels.map fun row ↦ row.getD (pivIdxs[q.1]) []).length ≤ rels.length := by
          simp
        have hsum_rel :
            (∑ r : Fin rels.length,
              evalPolyZ t ((B.getD p []).getD r.1 []) *
                evalPolyZ t (rels[r].getD (pivIdxs[q.1]) [])) =
            (∑ r : Fin rels.length,
              evalPolyZ t ((B.getD p []).getD r.1 []) *
                evalPolyZ t ((rels.map fun row ↦ row.getD (pivIdxs[q.1]) []).getD r.1 [])) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [List.getD_eq_getElem?_getD, r.2]
        have hpB : p < B.length := by rw [hlen_eq]; exact hp
        have hBmem : B.getD p [] ∈ B := by
          simp [List.getD_eq_getElem?_getD, hpB]
        rw [hsum_rel, sum_eq_evalPolyZ_dotPolyZ t _ _ (hB_len _ hBmem) hcol_len,
          hmat_eq p hpB q.1 q.2]
      have hsum_piv :
          (∑ q : Fin pivIdxs.length,
            c_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ •
              x_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩) =
            evalPolyZ t d • x_of ⟨pivIdxs[p], hpiv_lt _ (List.getElem_mem hp)⟩ := by
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · rw [hterm_piv ⟨p, hp⟩, ite_eq_left rfl]
        · intro q _ hqp
          rw [hterm_piv q, ite_eq_right (fun heq ↦ hqp (Fin.ext heq.symm)), zero_smul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrem_mem :
          (∑ j ∈ Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∉ pivIdxs,
            c_of j • x_of j) ∈ S := by
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        have hnot : j.1 ∉ pivIdxs := (Finset.mem_filter.1 hj).2
        have hfree : j.1 ∈ freeIdxs := (hcov j.1 j.2).resolve_right hnot
        exact hidx_mem_free j.1 j.2 hfree
      rw [hsplit, hsum_piv] at hswap
      have hd_smul : evalPolyZ t d • x_of ⟨pivIdxs[p], hpiv_lt _ (List.getElem_mem hp)⟩ ∈ S := by
        have heq_neg :
            evalPolyZ t d • x_of ⟨pivIdxs[p], hpiv_lt _ (List.getElem_mem hp)⟩ =
              -(∑ j ∈ Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∉ pivIdxs,
                c_of j • x_of j) := eq_neg_of_add_eq_zero_left hswap
        rw [heq_neg]
        exact S.neg_mem hrem_mem
      have hinv := S.smul_mem ((evalPolyZ t d)⁻¹) hd_smul
      rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at hinv
    intro e hew
    rcases hgen_cov e hew with heI | heSurv
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 heI]
      exact S.zero_mem
    · obtain ⟨i, hi, hisurv⟩ := List.getElem_of_mem heSurv
      rw [← hisurv]
      rcases hcov i hi with hfi | hpi
      · exact hidx_mem_free i hi hfi
      · obtain ⟨p, hp, hpi_eq⟩ := List.getElem_of_mem hpi
        subst hpi_eq
        exact hpiv_mem p hp

end PolyZCertificates

/-! ### 2. `(P^1)^3` sparse integer and `PolyZ` certificates -/

section P1CubeCerts

/-- Sparse trigraded form of tridegree `(d, e, f)` on `(P^1)^3` with integer coefficients. -/
noncomputable def p1CubeFormOfList (k : Type*) [Field k] (d e f : ℕ)
    (terms : List ((ℕ × ℕ × ℕ) × ℤ)) : MvPolynomial (Fin 3 × Fin 2) k :=
  (terms.map fun p ↦
    if p.1.1 ≤ d ∧ p.1.2.1 ≤ e ∧ p.1.2.2 ≤ f then
      (p.2 : k) • MvPolynomial.monomial
        (p1CubeExp p.1.1 (d - p.1.1) p.1.2.1 (e - p.1.2.1) p.1.2.2 (f - p.1.2.2)) 1
    else 0).sum

theorem isWeightedHomogeneous_p1CubeFormOfList (k : Type*) [Field k] (d e f : ℕ)
    (terms : List ((ℕ × ℕ × ℕ) × ℤ)) :
    IsWeightedHomogeneous (p1PowWeights 3) (p1CubeFormOfList k d e f terms) (trideg d e f) := by
  unfold p1CubeFormOfList
  induction terms with
  | nil => simp [isWeightedHomogeneous_zero]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    refine IsWeightedHomogeneous.add ?_ ih
    split_ifs with hle
    · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [p1CubeExp_weight, Nat.add_sub_cancel' hle.1, Nat.add_sub_cancel' hle.2.1,
        Nat.add_sub_cancel' hle.2.2]
    · exact isWeightedHomogeneous_zero _ _ _

/-- Builds a `WeightedFormTuple` on `(P^1)^3` from integer sparse terms. -/
noncomputable def p1CubeTupleOfList (k : Type*) [Field k]
    (fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × ℤ))) :
    WeightedFormTuple k (p1PowWeights 3)
      (fun l : Fin fs.length ↦ trideg fs[l].1 fs[l].2.1 fs[l].2.2.1) :=
  fun l ↦ ⟨p1CubeFormOfList k fs[l].1 fs[l].2.1 fs[l].2.2.1 fs[l].2.2.2,
    isWeightedHomogeneous_p1CubeFormOfList k _ _ _ _⟩

/-- Canonical list of all `p1CubeExp` exponents of tridegree `(a, b, c)` in lexicographic
index order `i * ((b + 1) * (c + 1)) + j * (c + 1) + m`. -/
noncomputable def p1CubeSurvExps (a b c : ℕ) : List ((Fin 3 × Fin 2) →₀ ℕ) :=
  (p1CubeExpsList a b c).map fun t ↦
    p1CubeExp t.1 (a - t.1) t.2.1 (b - t.2.1) t.2.2 (c - t.2.2)

theorem p1CubeSurvExps_length (a b c : ℕ) :
    (p1CubeSurvExps a b c).length = (a + 1) * (b + 1) * (c + 1) := by
  simp only [p1CubeSurvExps, p1CubeExpsList_def, List.length_map, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  ring

/-- Sparse relation rows for `p1CubeTupleOfList` in tridegree `(a, b, c)`. -/
@[expose] def p1CubeRelsCore (a b c : ℕ)
    (fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × ℤ))) : List (List (ℕ × ℤ)) :=
  fs.flatMap fun f ↦
    if f.1 ≤ a ∧ f.2.1 ≤ b ∧ f.2.2.1 ≤ c then
      (List.range (a - f.1 + 1)).flatMap fun i₀ ↦
        (List.range (b - f.2.1 + 1)).flatMap fun j₀ ↦
          (List.range (c - f.2.2.1 + 1)).map fun m₀ ↦
            f.2.2.2.filterMap fun t ↦
              if t.1.1 ≤ f.1 ∧ t.1.2.1 ≤ f.2.1 ∧ t.1.2.2 ≤ f.2.2.1 then
                some ((i₀ + t.1.1) * ((b + 1) * (c + 1)) +
                  (j₀ + t.1.2.1) * (c + 1) + (m₀ + t.1.2.2), t.2)
              else none
    else []

private theorem p1CubeExpsList_getElem (a b c i j m : ℕ) (hi : i ≤ a) (hj : j ≤ b)
    (hm : m ≤ c) :
    (p1CubeExpsList a b c)[i * ((b + 1) * (c + 1)) + j * (c + 1) + m]'(by
      have hlen : (p1CubeExpsList a b c).length = (a + 1) * ((b + 1) * (c + 1)) := by
        simp only [p1CubeExpsList_def, List.length_flatMap, List.map_const', List.sum_replicate,
          smul_eq_mul, List.length_map, List.length_range]
      rw [hlen]
      have h1 : j * (c + 1) + m < (b + 1) * (c + 1) := by nlinarith
      nlinarith) = (i, j, m) := by
  have hflat1 : ∀ {α : Type} (n k : ℕ) (g : ℕ → List α)
      (hg : ∀ i', (g i').length = k) (i₀ r : ℕ) (hi₀ : i₀ < n) (hr : r < k),
      ((List.range n).flatMap g)[i₀ * k + r]'(by
        have hl : ((List.range n).flatMap g).length = n * k := by
          simp [List.length_flatMap, hg]
        rw [hl]; nlinarith) = (g i₀)[r]'(by rw [hg]; exact hr) := by
    intro α n
    induction n with
    | zero => intro _ _ _ _ _ hi₀; simp at hi₀
    | succ n ihn =>
      intro k g hg i₀ r hi₀ hr
      have hrange : List.range (n + 1) = 0 :: (List.range n).map Nat.succ := List.range_succ_eq_map
      simp only [hrange, List.flatMap_cons, List.flatMap_map]
      cases i₀ with
      | zero =>
        simp only [Nat.zero_mul, zero_add]
        exact List.getElem_append_left (by rw [hg 0]; exact hr)
      | succ i₀ =>
        have hlen0 : (g 0).length = k := hg 0
        have hidx_gt : (g 0).length ≤ (i₀ + 1) * k + r := by rw [hlen0]; nlinarith
        rw [List.getElem_append_right hidx_gt]
        have heq : (i₀ + 1) * k + r - (g 0).length = i₀ * k + r := by
          rw [hlen0, Nat.add_mul, one_mul, add_assoc, add_comm k r, ← add_assoc,
            Nat.add_sub_cancel]
        simp_rw [heq]
        exact ihn k (fun i' ↦ g (i' + 1)) (fun i' ↦ hg (i' + 1)) i₀ r
          (Nat.lt_of_succ_lt_succ hi₀) hr
  have hstep1 := hflat1 (a + 1) ((b + 1) * (c + 1))
    (fun i' ↦ (List.range (b + 1)).flatMap fun j' ↦
      (List.range (c + 1)).map fun m' ↦ (i', j', m'))
    (fun i' ↦ by simp [List.length_flatMap]) i (j * (c + 1) + m)
    (Nat.lt_succ_of_le hi) (by nlinarith)
  have hstep2 := hflat1 (b + 1) (c + 1)
    (fun j' ↦ (List.range (c + 1)).map fun m' ↦ (i, j', m'))
    (fun j' ↦ by simp) j m (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hm)
  have hcomb : (List.flatMap (fun i' ↦ (List.range (b + 1)).flatMap fun j' ↦
      (List.range (c + 1)).map fun m' ↦ (i', j', m')) (List.range (a + 1)))[
        i * ((b + 1) * (c + 1)) + j * (c + 1) + m]'(by
      have hl : (List.flatMap (fun i' ↦ (List.range (b + 1)).flatMap fun j' ↦
          (List.range (c + 1)).map fun m' ↦ (i', j', m')) (List.range (a + 1))).length =
          (a + 1) * ((b + 1) * (c + 1)) := by simp [List.length_flatMap]
      rw [hl]
      have h1 : j * (c + 1) + m < (b + 1) * (c + 1) := by nlinarith
      nlinarith) = (i, j, m) := by
    have hstep2' : (List.flatMap (fun j' ↦ (List.range (c + 1)).map fun m' ↦ (i, j', m'))
        (List.range (b + 1)))[j * (c + 1) + m]'(by
        have hl : (List.flatMap (fun j' ↦ (List.range (c + 1)).map fun m' ↦ (i, j', m'))
            (List.range (b + 1))).length = (b + 1) * (c + 1) := by simp [List.length_flatMap]
        rw [hl]; nlinarith) = (i, j, m) := by
      simpa using hstep2
    rw [← hstep2']
    convert hstep1 using 2
    ring
  simpa only [p1CubeExpsList_def] using hcomb

private theorem evalSparseInt_filterMap_p1Cube {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)) (a b c d e f i₀ j₀ m₀ : ℕ)
    (hdef : d ≤ a ∧ e ≤ b ∧ f ≤ c)
    (hi₀ : i₀ < a - d + 1) (hj₀ : j₀ < b - e + 1) (hm₀ : m₀ < c - f + 1)
    (terms : List ((ℕ × ℕ × ℕ) × ℤ)) :
    let surv := p1CubeSurvExps a b c
    let x : ℕ → (MvPolynomial (Fin 3 × Fin 2) k ⧸ I) := fun idx ↦
      if hidx : idx < surv.length then
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[idx]'hidx) (1 : k))
      else 0
    evalSparseInt (terms.filterMap fun t ↦
      if t.1.1 ≤ d ∧ t.1.2.1 ≤ e ∧ t.1.2.2 ≤ f then
        some ((i₀ + t.1.1) * ((b + 1) * (c + 1)) +
          (j₀ + t.1.2.1) * (c + 1) + (m₀ + t.1.2.2), t.2)
      else none) x =
      Ideal.Quotient.mk I
        (MvPolynomial.monomial
          (p1CubeExp i₀ (a - d - i₀) j₀ (b - e - j₀) m₀ (c - f - m₀)) 1 *
          p1CubeFormOfList k d e f terms) := by
  intro surv x
  induction terms with
  | nil => simp [evalSparseInt_nil, p1CubeFormOfList]
  | cons t ts ih =>
    simp only [List.filterMap_cons, p1CubeFormOfList, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with ht
    · simp only [evalSparseInt_cons]
      conv_rhs => rw [mul_add, map_add]
      rw [← ih]
      congr 1
      have hi_sum : i₀ + t.1.1 ≤ a := by omega
      have hj_sum : j₀ + t.1.2.1 ≤ b := by omega
      have hm_sum : m₀ + t.1.2.2 ≤ c := by omega
      let idx := (i₀ + t.1.1) * ((b + 1) * (c + 1)) +
        (j₀ + t.1.2.1) * (c + 1) + (m₀ + t.1.2.2)
      have hidx_lt : idx < surv.length := by
        rw [p1CubeSurvExps_length]
        have h1 : (j₀ + t.1.2.1) * (c + 1) + (m₀ + t.1.2.2) < (b + 1) * (c + 1) := by nlinarith
        have h2 : (i₀ + t.1.1) * ((b + 1) * (c + 1)) ≤ a * ((b + 1) * (c + 1)) :=
          Nat.mul_le_mul_right _ hi_sum
        dsimp only [idx]
        conv_rhs => rw [mul_assoc (a + 1), add_mul, one_mul]
        omega
      have hsurv_at : surv[idx]'hidx_lt =
          p1CubeExp (i₀ + t.1.1) (a - (i₀ + t.1.1)) (j₀ + t.1.2.1) (b - (j₀ + t.1.2.1))
            (m₀ + t.1.2.2) (c - (m₀ + t.1.2.2)) := by
        simp only [surv, p1CubeSurvExps, List.getElem_map]
        rw [p1CubeExpsList_getElem a b c (i₀ + t.1.1) (j₀ + t.1.2.1) (m₀ + t.1.2.2)
          hi_sum hj_sum hm_sum]
      have hx_at : x idx =
          Ideal.Quotient.mk I (MvPolynomial.monomial (p1CubeExp (i₀ + t.1.1) (a - (i₀ + t.1.1))
            (j₀ + t.1.2.1) (b - (j₀ + t.1.2.1)) (m₀ + t.1.2.2) (c - (m₀ + t.1.2.2))) 1) := by
        dsimp only [x]
        simp only [hidx_lt, ↓reduceDIte, hsurv_at]
      have hexp_eq :
          p1CubeExp i₀ (a - d - i₀) j₀ (b - e - j₀) m₀ (c - f - m₀) +
            p1CubeExp t.1.1 (d - t.1.1) t.1.2.1 (e - t.1.2.1) t.1.2.2 (f - t.1.2.2) =
          p1CubeExp (i₀ + t.1.1) (a - (i₀ + t.1.1)) (j₀ + t.1.2.1) (b - (j₀ + t.1.2.1))
            (m₀ + t.1.2.2) (c - (m₀ + t.1.2.2)) := by
        rw [p1CubeExp_add]
        congr 1 <;> omega
      have hmul_eq : MvPolynomial.monomial
            (p1CubeExp i₀ (a - d - i₀) j₀ (b - e - j₀) m₀ (c - f - m₀)) (1 : k) *
          ((t.2 : k) • MvPolynomial.monomial
            (p1CubeExp t.1.1 (d - t.1.1) t.1.2.1 (e - t.1.2.1) t.1.2.2 (f - t.1.2.2)) 1) =
          t.2 • MvPolynomial.monomial (p1CubeExp (i₀ + t.1.1) (a - (i₀ + t.1.1))
            (j₀ + t.1.2.1) (b - (j₀ + t.1.2.1)) (m₀ + t.1.2.2) (c - (m₀ + t.1.2.2))) 1 := by
        rw [mul_smul_comm, MvPolynomial.monomial_mul_monomial, mul_one, hexp_eq,
          Int.cast_smul_eq_zsmul]
      change t.2 • x idx = _
      rw [hx_at, hmul_eq, map_zsmul]
    · simp only [zero_add] at ih ⊢
      exact ih

theorem finrank_p1Cube_quotientPiece_le_of_sparseCert {k : Type*} [Field k] (a b c : ℕ)
    (fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × ℤ)))
    (freeIdxs pivIdxs : List ℕ) (B : List (List (ℕ × ℤ))) {d : ℤ} (hd : (d : k) ≠ 0)
    (hcert : checkSparseIntCert ((a + 1) * (b + 1) * (c + 1)) freeIdxs pivIdxs
      (p1CubeRelsCore a b c fs) B d = true) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3))
      (idealOfTuple (p1CubeTupleOfList k fs)) (trideg a b c)) ≤ freeIdxs.length := by
  let surv := p1CubeSurvExps a b c
  have hsurv_len : surv.length = (a + 1) * (b + 1) * (c + 1) := p1CubeSurvExps_length a b c
  refine finrank_quotientPiece_le_of_sparseIntCert surv ?_ freeIdxs pivIdxs ?_
    (p1CubeRelsCore a b c fs) ?_ B hd (hsurv_len ▸ hcert)
  · intro e he
    simp only [surv, p1CubeSurvExps, p1CubeExpsList_def, List.mem_map, List.mem_flatMap,
      List.mem_range] at he
    rcases he with ⟨t, ⟨i₀, hi₀, j₀, hj₀, m₀, hm₀, rfl⟩, rfl⟩
    simp only [p1CubeExp_weight]
    rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ hi₀), Nat.add_sub_cancel' (Nat.le_of_lt_succ hj₀),
      Nat.add_sub_cancel' (Nat.le_of_lt_succ hm₀)]
  · intro e he
    right
    obtain ⟨i, hi, j, hj, m, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    simp only [surv, p1CubeSurvExps, p1CubeExpsList_def, List.mem_map]
    refine ⟨(i, j, m), List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
      List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj),
        List.mem_map.2 ⟨m, List.mem_range.2 (Nat.lt_succ_of_le hm), rfl⟩⟩⟩, rfl⟩
  · intro r
    let I := idealOfTuple (p1CubeTupleOfList k fs)
    have hmem : (p1CubeRelsCore a b c fs)[r] ∈ p1CubeRelsCore a b c fs := List.getElem_mem r.2
    have hmem' : (p1CubeRelsCore a b c fs)[r] ∈ fs.flatMap fun f ↦
        if f.1 ≤ a ∧ f.2.1 ≤ b ∧ f.2.2.1 ≤ c then
          (List.range (a - f.1 + 1)).flatMap fun i₀ ↦
            (List.range (b - f.2.1 + 1)).flatMap fun j₀ ↦
              (List.range (c - f.2.2.1 + 1)).map fun m₀ ↦
                f.2.2.2.filterMap fun t ↦
                  if t.1.1 ≤ f.1 ∧ t.1.2.1 ≤ f.2.1 ∧ t.1.2.2 ≤ f.2.2.1 then
                    some ((i₀ + t.1.1) * ((b + 1) * (c + 1)) +
                      (j₀ + t.1.2.1) * (c + 1) + (m₀ + t.1.2.2), t.2)
                  else none
        else [] := hmem
    rw [List.mem_flatMap] at hmem'
    rcases hmem' with ⟨f, hf, hrow⟩
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hf
    split_ifs at hrow with hdeg
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
      rcases hrow with ⟨i₀, hi₀, j₀, hj₀, m₀, hm₀, hrow_eq⟩
      rw [← hrow_eq]
      change evalSparseInt _ _ = 0
      rw [evalSparseInt_filterMap_p1Cube I a b c fs[l].1 fs[l].2.1 fs[l].2.2.1 i₀ j₀ m₀
        hdeg hi₀ hj₀ hm₀ fs[l].2.2.2]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine I.mul_mem_left _ ?_
      dsimp only [I]
      rw [idealOfTuple_def]
      exact Ideal.subset_span (Set.mem_range.2 ⟨⟨l, hl⟩, rfl⟩)
    · simp at hrow

/-- Parametric trigraded form of tridegree `(d, e, f)` on `(P^1)^3` with `PolyZ` coefficients
evaluated at `t : k`. -/
noncomputable def p1CubePolyFormOfList (k : Type*) [Field k] (t : k) (d e f : ℕ)
    (terms : List ((ℕ × ℕ × ℕ) × PolyZ)) : MvPolynomial (Fin 3 × Fin 2) k :=
  (terms.map fun p ↦
    if p.1.1 ≤ d ∧ p.1.2.1 ≤ e ∧ p.1.2.2 ≤ f then
      evalPolyZ t p.2 • MvPolynomial.monomial
        (p1CubeExp p.1.1 (d - p.1.1) p.1.2.1 (e - p.1.2.1) p.1.2.2 (f - p.1.2.2)) 1
    else 0).sum

theorem isWeightedHomogeneous_p1CubePolyFormOfList (k : Type*) [Field k] (t : k) (d e f : ℕ)
    (terms : List ((ℕ × ℕ × ℕ) × PolyZ)) :
    IsWeightedHomogeneous (p1PowWeights 3) (p1CubePolyFormOfList k t d e f terms)
      (trideg d e f) := by
  unfold p1CubePolyFormOfList
  induction terms with
  | nil => simp [isWeightedHomogeneous_zero]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    refine IsWeightedHomogeneous.add ?_ ih
    split_ifs with hle
    · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [p1CubeExp_weight, Nat.add_sub_cancel' hle.1, Nat.add_sub_cancel' hle.2.1,
        Nat.add_sub_cancel' hle.2.2]
    · exact isWeightedHomogeneous_zero _ _ _

/-- Builds a parametric `WeightedFormTuple` on `(P^1)^3` over any field `k`. -/
noncomputable def p1CubePolyTupleOfList (k : Type*) [Field k] (t : k)
    (fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × PolyZ))) :
    WeightedFormTuple k (p1PowWeights 3)
      (fun l : Fin fs.length ↦ trideg fs[l].1 fs[l].2.1 fs[l].2.2.1) :=
  fun l ↦ ⟨p1CubePolyFormOfList k t fs[l].1 fs[l].2.1 fs[l].2.2.1 fs[l].2.2.2,
    isWeightedHomogeneous_p1CubePolyFormOfList k t _ _ _ _⟩

/-- Dense relation rows of `p1CubePolyTupleOfList` in tridegree `(a, b, c)` over `ℤ[t]`. -/
@[expose] def p1CubePolyRels (a b c : ℕ)
    (fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × PolyZ))) : List (List PolyZ) :=
  let nCols := (a + 1) * (b + 1) * (c + 1)
  fs.flatMap fun f ↦
    if f.1 ≤ a ∧ f.2.1 ≤ b ∧ f.2.2.1 ≤ c then
      (List.range (a - f.1 + 1)).flatMap fun i₀ ↦
        (List.range (b - f.2.1 + 1)).flatMap fun j₀ ↦
          (List.range (c - f.2.2.1 + 1)).map fun m₀ ↦
            (List.range nCols).map fun col ↦
              (f.2.2.2.filter fun p ↦
                p.1.1 ≤ f.1 ∧ p.1.2.1 ≤ f.2.1 ∧ p.1.2.2 ≤ f.2.2.1 ∧
                (i₀ + p.1.1) * ((b + 1) * (c + 1)) +
                  (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2) == col).foldl
                (fun acc p ↦ addPolyZ acc p.2) []
    else []

private theorem foldl_addPolyZ_eval {k : Type*} [CommRing k] (t : k) (acc : PolyZ)
    (ps : List ((ℕ × ℕ × ℕ) × PolyZ)) :
    evalPolyZ t (ps.foldl (fun s p ↦ addPolyZ s p.2) acc) =
      evalPolyZ t acc + (ps.map fun p ↦ evalPolyZ t p.2).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalPolyZ_addPolyZ]
    ring

private theorem evalPolyZ_foldl_filter_cons {k : Type*} [CommRing k] (t : k)
    (P : ((ℕ × ℕ × ℕ) × PolyZ) → Bool) (p : (ℕ × ℕ × ℕ) × PolyZ)
    (ps : List ((ℕ × ℕ × ℕ) × PolyZ)) :
    evalPolyZ t (((p :: ps).filter P).foldl (fun acc q ↦ addPolyZ acc q.2) []) =
      (if P p then evalPolyZ t p.2 else 0) +
        evalPolyZ t ((ps.filter P).foldl (fun acc q ↦ addPolyZ acc q.2) []) := by
  rw [List.filter_cons]
  split_ifs with hp
  · simp only [List.foldl_cons, foldl_addPolyZ_eval, evalPolyZ_addPolyZ, evalPolyZ_nil,
      zero_add]
  · simp only [zero_add]

private theorem p1CubePolyRels_row_sum {k : Type*} [Field k] (t : k)
    (I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)) (a b c d e f i₀ j₀ m₀ : ℕ)
    (hdef : d ≤ a ∧ e ≤ b ∧ f ≤ c)
    (hi₀ : i₀ < a - d + 1) (hj₀ : j₀ < b - e + 1) (hm₀ : m₀ < c - f + 1)
    (terms : List ((ℕ × ℕ × ℕ) × PolyZ)) :
    let surv := p1CubeSurvExps a b c
    let row := (List.range ((a + 1) * (b + 1) * (c + 1))).map fun col ↦
      (terms.filter fun p ↦ p.1.1 ≤ d ∧ p.1.2.1 ≤ e ∧ p.1.2.2 ≤ f ∧
        (i₀ + p.1.1) * ((b + 1) * (c + 1)) +
          (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2) == col).foldl
        (fun acc p ↦ addPolyZ acc p.2) []
    (∑ j : Fin surv.length,
      evalPolyZ t (row.getD j.1 []) •
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) =
      Ideal.Quotient.mk I
        (MvPolynomial.monomial
          (p1CubeExp i₀ (a - d - i₀) j₀ (b - e - j₀) m₀ (c - f - m₀)) 1 *
          p1CubePolyFormOfList k t d e f terms) := by
  intro surv row
  induction terms with
  | nil => simp [row, p1CubePolyFormOfList]
  | cons p ps ih =>
    simp only [p1CubePolyFormOfList, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with hp
    · rw [mul_add, map_add, ← ih]
      have hi_sum : i₀ + p.1.1 ≤ a := by omega
      have hj_sum : j₀ + p.1.2.1 ≤ b := by omega
      have hm_sum : m₀ + p.1.2.2 ≤ c := by omega
      let col₀ := (i₀ + p.1.1) * ((b + 1) * (c + 1)) +
        (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2)
      have hcol₀_lt : col₀ < surv.length := by
        rw [p1CubeSurvExps_length]
        have h1 : (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2) < (b + 1) * (c + 1) := by
          have hj1 : (j₀ + p.1.2.1 + 1) * (c + 1) ≤ (b + 1) * (c + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have h2 : (i₀ + p.1.1 + 1) * ((b + 1) * (c + 1)) ≤ (a + 1) * ((b + 1) * (c + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at h2
        dsimp only [col₀]
        rw [mul_assoc (a + 1)]
        omega
      have hterm_eq : ∀ j : Fin surv.length,
          evalPolyZ t (row.getD j.1 []) =
          (if j.1 = col₀ then evalPolyZ t p.2 else 0) +
          evalPolyZ t
            ((((List.range ((a + 1) * (b + 1) * (c + 1))).map fun col ↦
              (ps.filter fun q ↦ q.1.1 ≤ d ∧ q.1.2.1 ≤ e ∧ q.1.2.2 ≤ f ∧
                (i₀ + q.1.1) * ((b + 1) * (c + 1)) +
                  (j₀ + q.1.2.1) * (c + 1) + (m₀ + q.1.2.2) == col).foldl
                (fun acc q ↦ addPolyZ acc q.2) []).getD j.1 [])) := by
        intro j
        have hj_lt : j.1 < (a + 1) * (b + 1) * (c + 1) :=
          j.isLt.trans_eq (p1CubeSurvExps_length a b c)
        have hget1 : row.getD j.1 [] =
            ((p :: ps).filter fun q ↦ q.1.1 ≤ d ∧ q.1.2.1 ≤ e ∧ q.1.2.2 ≤ f ∧
              (i₀ + q.1.1) * ((b + 1) * (c + 1)) +
                (j₀ + q.1.2.1) * (c + 1) + (m₀ + q.1.2.2) == j.1).foldl
              (fun acc q ↦ addPolyZ acc q.2) [] := by
          simp [row, List.getD_eq_getElem?_getD, hj_lt]
        have hget2 :
            (((List.range ((a + 1) * (b + 1) * (c + 1))).map fun col ↦
              (ps.filter fun q ↦ q.1.1 ≤ d ∧ q.1.2.1 ≤ e ∧ q.1.2.2 ≤ f ∧
                (i₀ + q.1.1) * ((b + 1) * (c + 1)) +
                  (j₀ + q.1.2.1) * (c + 1) + (m₀ + q.1.2.2) == col).foldl
                (fun acc q ↦ addPolyZ acc q.2) []).getD j.1 []) =
            (ps.filter fun q ↦ q.1.1 ≤ d ∧ q.1.2.1 ≤ e ∧ q.1.2.2 ≤ f ∧
              (i₀ + q.1.1) * ((b + 1) * (c + 1)) +
                (j₀ + q.1.2.1) * (c + 1) + (m₀ + q.1.2.2) == j.1).foldl
              (fun acc q ↦ addPolyZ acc q.2) [] := by
          simp [List.getD_eq_getElem?_getD, hj_lt]
        rw [hget1, hget2, evalPolyZ_foldl_filter_cons]
        congr 1
        by_cases hjc : j.1 = col₀
        · simp [col₀, hp, hjc]
        · simp [col₀, Ne.symm hjc, hjc]
      have hsum_split :
          (∑ j : Fin surv.length,
            evalPolyZ t (row.getD j.1 []) •
              Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) =
          evalPolyZ t p.2 • Ideal.Quotient.mk I
              (MvPolynomial.monomial (surv[col₀]'hcol₀_lt) (1 : k)) +
            (∑ j : Fin surv.length,
              evalPolyZ t
                ((((List.range ((a + 1) * (b + 1) * (c + 1))).map fun col ↦
                  (ps.filter fun q ↦ q.1.1 ≤ d ∧ q.1.2.1 ≤ e ∧ q.1.2.2 ≤ f ∧
                    (i₀ + q.1.1) * ((b + 1) * (c + 1)) +
                      (j₀ + q.1.2.1) * (c + 1) + (m₀ + q.1.2.2) == col).foldl
                    (fun acc q ↦ addPolyZ acc q.2) []).getD j.1 [])) •
                Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) := by
        simp_rw [hterm_eq, add_smul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨col₀, hcol₀_lt⟩]
        · simp
        · intro j _ hj
          have hne : j.1 ≠ col₀ := fun h ↦ hj (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_split]
      congr 1
      have hsurv_at : surv[col₀]'hcol₀_lt =
          p1CubeExp (i₀ + p.1.1) (a - (i₀ + p.1.1)) (j₀ + p.1.2.1) (b - (j₀ + p.1.2.1))
            (m₀ + p.1.2.2) (c - (m₀ + p.1.2.2)) := by
        simp only [surv, p1CubeSurvExps, List.getElem_map]
        rw [p1CubeExpsList_getElem a b c (i₀ + p.1.1) (j₀ + p.1.2.1) (m₀ + p.1.2.2)
          hi_sum hj_sum hm_sum]
      have hexp_eq :
          p1CubeExp i₀ (a - d - i₀) j₀ (b - e - j₀) m₀ (c - f - m₀) +
            p1CubeExp p.1.1 (d - p.1.1) p.1.2.1 (e - p.1.2.1) p.1.2.2 (f - p.1.2.2) =
          p1CubeExp (i₀ + p.1.1) (a - (i₀ + p.1.1)) (j₀ + p.1.2.1) (b - (j₀ + p.1.2.1))
            (m₀ + p.1.2.2) (c - (m₀ + p.1.2.2)) := by
        rw [p1CubeExp_add]
        congr 1 <;> omega
      rw [hsurv_at]
      have hmul_eq : MvPolynomial.monomial
            (p1CubeExp i₀ (a - d - i₀) j₀ (b - e - j₀) m₀ (c - f - m₀)) (1 : k) *
          (evalPolyZ t p.2 • MvPolynomial.monomial
            (p1CubeExp p.1.1 (d - p.1.1) p.1.2.1 (e - p.1.2.1) p.1.2.2 (f - p.1.2.2)) 1) =
          MvPolynomial.C (evalPolyZ t p.2) *
            (MvPolynomial.monomial
              (p1CubeExp i₀ (a - d - i₀) j₀ (b - e - j₀) m₀ (c - f - m₀)) (1 : k) *
            MvPolynomial.monomial
              (p1CubeExp p.1.1 (d - p.1.1) p.1.2.1 (e - p.1.2.1) p.1.2.2 (f - p.1.2.2)) 1) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [hmul_eq, MvPolynomial.monomial_mul_monomial, mul_one, hexp_eq,
        ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
      exact (map_smul (Ideal.Quotient.mkₐ k I) _ _).symm
    · have hrow_eq :
          row =
          (List.range ((a + 1) * (b + 1) * (c + 1))).map (fun col ↦
            (ps.filter fun q ↦ q.1.1 ≤ d ∧ q.1.2.1 ≤ e ∧ q.1.2.2 ≤ f ∧
              (i₀ + q.1.1) * ((b + 1) * (c + 1)) +
                (j₀ + q.1.2.1) * (c + 1) + (m₀ + q.1.2.2) == col).foldl
              (fun acc q ↦ addPolyZ acc q.2) []) := by
        refine List.map_congr_left fun col _ ↦ ?_
        rw [List.filter_cons]
        have hfalse : decide (p.1.1 ≤ d ∧ p.1.2.1 ≤ e ∧ p.1.2.2 ≤ f ∧
            ((i₀ + p.1.1) * ((b + 1) * (c + 1)) +
              (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2) == col) = true) = false := by
          simp only [decide_eq_false_iff_not, not_and]
          intro h1 h2 h3 _
          exact hp ⟨h1, h2, h3⟩
        change List.foldl _ [] (if decide _ = true then p :: _ else _) = _
        simp only [beq_iff_eq] at hfalse ⊢
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [hrow_eq, ih, zero_add]

theorem finrank_p1Cube_quotientPiece_le_of_polyCert {k : Type*} [Field k] (t : k) (a b c : ℕ)
    (fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × PolyZ)))
    (freeIdxs pivIdxs : List ℕ) (B : List (List PolyZ)) {d : PolyZ} (hd : evalPolyZ t d ≠ 0)
    (hfree_lt : ∀ i ∈ freeIdxs, i < (a + 1) * (b + 1) * (c + 1))
    (hpiv_lt : ∀ i ∈ pivIdxs, i < (a + 1) * (b + 1) * (c + 1))
    (hcov : ∀ i < (a + 1) * (b + 1) * (c + 1), i ∈ freeIdxs ∨ i ∈ pivIdxs)
    (hB_len : ∀ row ∈ B, row.length ≤ (p1CubePolyRels a b c fs).length)
    (hcert : checkPolyZLeftInv B
      (pivIdxs.map fun col ↦ (p1CubePolyRels a b c fs).map fun row ↦ row.getD col []) d =
        true) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3))
      (idealOfTuple (p1CubePolyTupleOfList k t fs)) (trideg a b c)) ≤ freeIdxs.length := by
  let surv := p1CubeSurvExps a b c
  have hsurv_len : surv.length = (a + 1) * (b + 1) * (c + 1) := p1CubeSurvExps_length a b c
  refine finrank_quotientPiece_le_of_polyCert t surv ?_ freeIdxs pivIdxs
    (hsurv_len ▸ hfree_lt) (hsurv_len ▸ hpiv_lt) (hsurv_len ▸ hcov) ?_
    (p1CubePolyRels a b c fs) ?_ B hB_len hd hcert
  · intro e he
    simp only [surv, p1CubeSurvExps, p1CubeExpsList_def, List.mem_map, List.mem_flatMap,
      List.mem_range] at he
    rcases he with ⟨p, ⟨i₀, hi₀, j₀, hj₀, m₀, hm₀, rfl⟩, rfl⟩
    simp only [p1CubeExp_weight]
    rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ hi₀), Nat.add_sub_cancel' (Nat.le_of_lt_succ hj₀),
      Nat.add_sub_cancel' (Nat.le_of_lt_succ hm₀)]
  · intro e he
    right
    obtain ⟨i, hi, j, hj, m, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    simp only [surv, p1CubeSurvExps, p1CubeExpsList_def, List.mem_map]
    refine ⟨(i, j, m), List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
      List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj),
        List.mem_map.2 ⟨m, List.mem_range.2 (Nat.lt_succ_of_le hm), rfl⟩⟩⟩, rfl⟩
  · intro r
    let I := idealOfTuple (p1CubePolyTupleOfList k t fs)
    have hmem : (p1CubePolyRels a b c fs)[r] ∈ p1CubePolyRels a b c fs := List.getElem_mem r.2
    have hmem' : (p1CubePolyRels a b c fs)[r] ∈ fs.flatMap fun f ↦
        if f.1 ≤ a ∧ f.2.1 ≤ b ∧ f.2.2.1 ≤ c then
          (List.range (a - f.1 + 1)).flatMap fun i₀ ↦
            (List.range (b - f.2.1 + 1)).flatMap fun j₀ ↦
              (List.range (c - f.2.2.1 + 1)).map fun m₀ ↦
                (List.range ((a + 1) * (b + 1) * (c + 1))).map fun col ↦
                  (f.2.2.2.filter fun p ↦
                    p.1.1 ≤ f.1 ∧ p.1.2.1 ≤ f.2.1 ∧ p.1.2.2 ≤ f.2.2.1 ∧
                    (i₀ + p.1.1) * ((b + 1) * (c + 1)) +
                      (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2) == col).foldl
                    (fun acc p ↦ addPolyZ acc p.2) []
        else [] := hmem
    rw [List.mem_flatMap] at hmem'
    rcases hmem' with ⟨f, hf, hrow⟩
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hf
    split_ifs at hrow with hdeg
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
      rcases hrow with ⟨i₀, hi₀, j₀, hj₀, m₀, hm₀, hrow_eq⟩
      rw [← hrow_eq]
      rw [p1CubePolyRels_row_sum t I a b c fs[l].1 fs[l].2.1 fs[l].2.2.1 i₀ j₀ m₀
        hdeg hi₀ hj₀ hm₀ fs[l].2.2.2]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine I.mul_mem_left _ ?_
      dsimp only [I]
      rw [idealOfTuple_def]
      exact Ideal.subset_span (Set.mem_range.2 ⟨⟨l, hl⟩, rfl⟩)
    · simp at hrow

end P1CubeCerts

end Papers.arxiv_2102_11516
