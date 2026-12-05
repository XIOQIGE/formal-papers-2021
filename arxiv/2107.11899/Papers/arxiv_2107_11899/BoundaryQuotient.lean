module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron M. Adin, Yuval Roichman, "On characters
   of wreath products", arXiv:2107.11899, https://arxiv.org/abs/2107.11899, DOI:
   https://doi.org/10.5070/c62257894. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.MultiPartition
public import PaperLib.RepresentationTheory.WreathProduct.RibbonTableau
public import Papers.arxiv_2107_11899.BoundarySequence

/-!
# The $r$-Quotient Map $\varphi_r$ and Empty $r$-Core Characterization

This module formalizes the $r$-quotient embedding $\varphi_r$ via interlaced boundary
sequences, its rim-hook peeling bijection, and the empty $r$-core characterization from
Section 2.2 and Section 3 of Adin and Roichman, *On characters of wreath products*.

## Main declarations

- `Papers.arxiv_2107_11899.interleaveLists`, `Papers.arxiv_2107_11899.phiQuotient`,
  `Papers.arxiv_2107_11899.phiQuotient_eq_phiQuotientPadded`,
  `Papers.arxiv_2107_11899.phiQuotient_injective`, `Papers.arxiv_2107_11899.card_phiQuotient`,
  `Papers.arxiv_2107_11899.peelingPhiQuotientEquiv`, `Papers.arxiv_2107_11899.HasEmptyCore`,
  `Papers.arxiv_2107_11899.hasEmptyCore_iff_exists_phiQuotient`:
  interlaced $r$-quotient map $\varphi_r$, padding independence, injectivity, cardinality
  scaling $|\varphi_r(\boldsymbol{\lambda})| = r |\boldsymbol{\lambda}|$, rim-hook peeling
  bijection, and empty $r$-core image characterization.

## Source correspondence

- `main.tex` (Section 2.2 and Section 3):
  - `\label{def:quotient}`, `\label{ex:phi}`: `interleaveLists`,
    `phiQuotient`, `phiQuotient_eq_phiQuotientPadded`, `phiQuotient_injective`,
    `card_phiQuotient`, `example_phiQuotient_r3`.
  - `\label{obs:a}` & Remark 3.1: `peelingPhiQuotientEquiv`, `HasEmptyCore`,
    `hasEmptyCore_iff_exists_phiQuotient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_11899

/-! ### Section 4: The $r$-Quotient Map $\varphi_r$ and Empty $r$-Core Characterization -/

/-- Interlace `r` $0/1$ sequences up to step bound `t`. -/
def interleaveListsOfLen {r : ℕ} (t : ℕ) (seqs : Fin r → List Bool) : List Bool :=
  (List.range t).flatMap fun step ↦ (List.finRange r).map fun j ↦ (seqs j).getD step true

/-- Interlace `r` $0/1$ sequences up to their maximum length. -/
def interleaveLists {r : ℕ} (seqs : Fin r → List Bool) : List Bool :=
  interleaveListsOfLen (Finset.univ.sup fun j : Fin r ↦ (seqs j).length) seqs

/-- Definitional equation for `interleaveListsOfLen`. -/
theorem interleaveListsOfLen_def {r : ℕ} (t : ℕ) (seqs : Fin r → List Bool) :
    interleaveListsOfLen t seqs =
      (List.range t).flatMap fun step ↦ (List.finRange r).map fun j ↦ (seqs j).getD step true :=
  rfl

/-- Definitional equation for `interleaveLists`. -/
theorem interleaveLists_def {r : ℕ} (seqs : Fin r → List Bool) :
    interleaveLists seqs =
      interleaveListsOfLen (Finset.univ.sup fun j : Fin r ↦ (seqs j).length) seqs := rfl

@[simp, grind =]
theorem length_interleaveListsOfLen {r : ℕ} (t : ℕ) (seqs : Fin r → List Bool) :
    (interleaveListsOfLen t seqs).length = r * t := by
  induction t with
  | zero => simp [interleaveListsOfLen_def]
  | succ t ih =>
    rw [interleaveListsOfLen_def, List.range_succ, List.flatMap_append, List.length_append]
    have h1 : ((List.range t).flatMap fun step ↦
        (List.finRange r).map fun j ↦ (seqs j).getD step true).length = r * t := ih
    rw [h1, List.flatMap_singleton, List.length_map, List.length_finRange, Nat.mul_add, Nat.mul_one]

theorem getElem_interleaveListsOfLen {r t : ℕ} (_ : 0 < r) (seqs : Fin r → List Bool)
    {step : ℕ} (hstep : step < t) (j : Fin r) :
    have hlt : r * step + j.1 < (interleaveListsOfLen t seqs).length := by
      rw [length_interleaveListsOfLen]; nlinarith [j.2]
    (interleaveListsOfLen t seqs)[r * step + j.1] = (seqs j).getD step true := by
  induction t with
  | zero => omega
  | succ t ih =>
    have heq : interleaveListsOfLen (t + 1) seqs =
        interleaveListsOfLen t seqs ++ (List.finRange r).map fun j' ↦ (seqs j').getD t true := by
      simp [interleaveListsOfLen_def, List.range_succ, List.flatMap_append]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hstep) with hlt | rfl
    · have hjlt : j.1 < r := j.2
      have hmul : r * step + r ≤ r * t := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r hlt
      have hlen : r * step + j.1 < (interleaveListsOfLen t seqs).length := by
        rw [length_interleaveListsOfLen]; omega
      simp only [heq, List.getElem_append_left hlen, ih hlt]
    · have hge : (interleaveListsOfLen step seqs).length ≤ r * step + j.1 := by
        rw [length_interleaveListsOfLen]; omega
      simp only [heq, List.getElem_append_right hge]
      simp [length_interleaveListsOfLen]

private theorem count_false_map_finRange {r : ℕ} (f : Fin r → Bool) :
    ((List.finRange r).map f).count false = ∑ j : Fin r, if f j = false then 1 else 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.finRange_succ, List.map_cons, List.count_cons, Fin.sum_univ_succ, List.map_map]
    simp only [Function.comp_def, beq_iff_eq]
    rw [ih (fun j ↦ f j.succ)]; omega

private theorem count_false_interleaveListsOfLen_take {r : ℕ} (t : ℕ) (seqs : Fin r → List Bool) :
    (interleaveListsOfLen t seqs).count false = ∑ j : Fin r, ((seqs j).take t).count false := by
  induction t with
  | zero => simp [interleaveListsOfLen_def]
  | succ t ih =>
    have heq : interleaveListsOfLen (t + 1) seqs =
        interleaveListsOfLen t seqs ++ (List.finRange r).map fun j ↦ (seqs j).getD t true := by
      simp [interleaveListsOfLen_def, List.range_succ, List.flatMap_append]
    rw [heq, List.count_append, ih, count_false_map_finRange, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.take_add_one, List.count_append, List.getD_eq_getElem?_getD]
    cases (seqs j)[t]? with
    | none => simp
    | some b => cases b <;> simp

@[simp, grind =]
theorem count_false_interleaveListsOfLen {r t : ℕ} (seqs : Fin r → List Bool)
    (hlen : ∀ j : Fin r, (seqs j).length = t) :
    (interleaveListsOfLen t seqs).count false = ∑ j : Fin r, (seqs j).count false := by
  rw [count_false_interleaveListsOfLen_take]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hlen j, List.take_length]

theorem interleaveLists_eq_interleaveListsOfLen {r : ℕ} (hr : 0 < r) {t : ℕ}
    (seqs : Fin r → List Bool) (hlen : ∀ j : Fin r, (seqs j).length = t) :
    interleaveLists seqs = interleaveListsOfLen t seqs := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [interleaveLists_def, le_antisymm (Finset.sup_le fun j _ ↦ (hlen j).le)
    ((hlen ⟨0, hr⟩).symm.trans_le
      (Finset.le_sup (f := fun j : Fin r ↦ (seqs j).length) (Finset.mem_univ _)))]

private theorem interleaveListsOfLen_replicate_false_append {r t : ℕ} (a : ℕ)
    (seqs : Fin r → List Bool) (hlen : ∀ j : Fin r, (seqs j).length = t) :
    interleaveListsOfLen (a + t) (fun j ↦ List.replicate a false ++ seqs j) =
      List.replicate (r * a) false ++ interleaveListsOfLen t seqs := by
  refine List.ext_getElem (by simp [Nat.mul_add]) fun p hp₁ hp₂ ↦ ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp at hp₁
  · have hdiv : p = r * (p / r) + p % r := (Nat.div_add_mod p r).symm
    set step := p / r; let j : Fin r := ⟨p % r, Nat.mod_lt p hr⟩
    have hjlt : j.1 < r := j.2
    have hmod_lt : p % r < r := Nat.mod_lt p hr
    have hdiv' : p = r * step + j.1 := hdiv
    have hstep : step < a + t := by
      rw [length_interleaveListsOfLen] at hp₁
      exact (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    have hL : (interleaveListsOfLen (a + t) (fun j ↦ List.replicate a false ++ seqs j))[p] =
        (List.replicate a false ++ seqs j).getD step true := by
      simpa only [← hdiv'] using
        getElem_interleaveListsOfLen hr (fun j ↦ List.replicate a false ++ seqs j) hstep j
    rw [hL]
    by_cases hsa : step < a
    · have hmul : r * step + r ≤ r * a := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r hsa
      have hlt : p < (List.replicate (r * a) false).length := by
        rw [List.length_replicate]; omega
      rw [List.getElem_append_left hlt, List.getElem_replicate,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
    · have hmul_a : r * a ≤ r * step := Nat.mul_le_mul_left r (Nat.not_lt.mp hsa)
      have hge : (List.replicate (r * a) false).length ≤ p := by
        rw [List.length_replicate]; omega
      have hsub_p : p - (List.replicate (r * a) false).length = r * (step - a) + j.1 := by
        rw [List.length_replicate]
        have : r * step = r * a + r * (step - a) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
        omega
      have hmul_t : r * (step - a) + r ≤ r * t := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r (by omega)
      have hR : (interleaveListsOfLen t seqs)[p - (List.replicate (r * a) false).length]'(by
          rw [length_interleaveListsOfLen]; omega) = (seqs j).getD (step - a) true := by
        simpa only [← hsub_p] using getElem_interleaveListsOfLen hr seqs (by omega : step - a < t) j
      rw [List.getElem_append_right hge, hR,
        List.getD_eq_getElem _ _ (by simp [hlen j]; omega),
        List.getElem_append_right (by simp; omega),
        List.getD_eq_getElem _ _ (by rw [hlen j]; omega)]
      congr 1; simp [List.length_replicate]

private theorem interleaveListsOfLen_append_replicate_true {r t : ℕ} (b : ℕ)
    (seqs : Fin r → List Bool) (hlen : ∀ j : Fin r, (seqs j).length = t) :
    interleaveListsOfLen (t + b) (fun j ↦ seqs j ++ List.replicate b true) =
      interleaveListsOfLen t seqs ++ List.replicate (r * b) true := by
  refine List.ext_getElem (by simp [Nat.mul_add]) fun p hp₁ hp₂ ↦ ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp at hp₁
  · have hdiv : p = r * (p / r) + p % r := (Nat.div_add_mod p r).symm
    set step := p / r; let j : Fin r := ⟨p % r, Nat.mod_lt p hr⟩
    have hjlt : j.1 < r := j.2
    have hmod_lt : p % r < r := Nat.mod_lt p hr
    have hdiv' : p = r * step + j.1 := hdiv
    have hstep : step < t + b := by
      rw [length_interleaveListsOfLen] at hp₁
      exact (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    have hL : (interleaveListsOfLen (t + b) (fun j ↦ seqs j ++ List.replicate b true))[p] =
        (seqs j ++ List.replicate b true).getD step true := by
      simpa only [← hdiv'] using
        getElem_interleaveListsOfLen hr (fun j ↦ seqs j ++ List.replicate b true) hstep j
    rw [hL]
    by_cases hst : step < t
    · have hmul : r * step + r ≤ r * t := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r hst
      have hlt : p < (interleaveListsOfLen t seqs).length := by
        rw [length_interleaveListsOfLen]; omega
      have hR : (interleaveListsOfLen t seqs)[p] = (seqs j).getD step true := by
        simpa only [← hdiv'] using getElem_interleaveListsOfLen hr seqs hst j
      rw [List.getElem_append_left hlt, hR,
        List.getD_eq_getElem _ _ (by simp [hlen j]; omega),
        List.getElem_append_left (by rw [hlen j]; omega),
        List.getD_eq_getElem _ _ (by rw [hlen j]; omega)]
    · have hmul_t : r * t ≤ r * step := Nat.mul_le_mul_left r (Nat.not_lt.mp hst)
      have hge : (interleaveListsOfLen t seqs).length ≤ p := by
        rw [length_interleaveListsOfLen]; omega
      rw [List.getElem_append_right hge, List.getElem_replicate,
        List.getD_eq_getElem _ _ (by simp [hlen j]; omega),
        List.getElem_append_right (by rw [hlen j]; omega), List.getElem_replicate]

/-- Doubly-padded boundary sequence of `mu` with `K` vertical steps and `W` horizontal steps. -/
def doublyPaddedBoundarySeq (mu : YoungDiagram) (K W : ℕ) : List Bool :=
  paddedBoundarySeq mu K ++ List.replicate (W - mu.rowLen 0) true

/-- Common vertical padding height $\max_j (\lambda^{(j)})'_0$ for an $r$-partition. -/
def quotientCommonHeight {r : ℕ} (lam : MultiPartition r) : ℕ :=
  Finset.univ.sup fun j : Fin r ↦ (lam j).colLen 0

/-- Common horizontal padding width $\max_j \lambda^{(j)}_0$ for an $r$-partition. -/
def quotientCommonWidth {r : ℕ} (lam : MultiPartition r) : ℕ :=
  Finset.univ.sup fun j : Fin r ↦ (lam j).rowLen 0

/-- The $r$-quotient image $\varphi_r(\boldsymbol{\lambda})$ computed at common padding `(K, W)`. -/
def phiQuotientPadded {r : ℕ} (lam : MultiPartition r) (K W : ℕ) : YoungDiagram :=
  ofBoundarySeq (interleaveLists fun j : Fin r ↦ doublyPaddedBoundarySeq (lam j) K W)

/-- **The $r$-quotient map $\varphi_r : \mathrm{Par}^r \to \mathrm{Par}$**: interlaces the
uniformly padded boundary sequences of `lam : MultiPartition r` and reconstructs the diagram. -/
def phiQuotient {r : ℕ} (lam : MultiPartition r) : YoungDiagram :=
  phiQuotientPadded lam (quotientCommonHeight lam) (quotientCommonWidth lam)

/-- Definitional equation for `phiQuotient`. -/
theorem phiQuotient_def {r : ℕ} (lam : MultiPartition r) :
    phiQuotient lam =
      phiQuotientPadded lam (quotientCommonHeight lam) (quotientCommonWidth lam) := rfl

private theorem length_doublyPaddedBoundarySeq {mu : YoungDiagram} {K W : ℕ}
    (hK : mu.colLen 0 ≤ K) (hW : mu.rowLen 0 ≤ W) :
    (doublyPaddedBoundarySeq mu K W).length = K + W := by
  rw [doublyPaddedBoundarySeq, List.length_append, length_paddedBoundarySeq hK,
    List.length_replicate]; omega

/-- Padding independence of `phiQuotientPadded` above valid common height and width bounds. -/
theorem phiQuotientPadded_eq_of_ge {r : ℕ} (lam : MultiPartition r) {K W K' W' : ℕ}
    (hK : ∀ j : Fin r, (lam j).colLen 0 ≤ K) (hW : ∀ j : Fin r, (lam j).rowLen 0 ≤ W)
    (hKK : K ≤ K') (hWW : W ≤ W') :
    phiQuotientPadded lam K' W' = phiQuotientPadded lam K W := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [phiQuotientPadded, interleaveLists_def, interleaveListsOfLen_def]
  · have hlen1 : ∀ j : Fin r, (doublyPaddedBoundarySeq (lam j) K W).length = K + W :=
      fun j ↦ length_doublyPaddedBoundarySeq (hK j) (hW j)
    have hlen2 : ∀ j : Fin r, (doublyPaddedBoundarySeq (lam j) K' W').length = K' + W' :=
      fun j ↦ length_doublyPaddedBoundarySeq ((hK j).trans hKK) ((hW j).trans hWW)
    have hcomp : ∀ j : Fin r, doublyPaddedBoundarySeq (lam j) K' W' =
        List.replicate (K' - K) false ++
          (doublyPaddedBoundarySeq (lam j) K W ++ List.replicate (W' - W) true) := by
      intro j
      have hp := paddedBoundarySeq_add (hK j) (K' - K)
      rw [Nat.add_sub_of_le hKK] at hp
      simp only [doublyPaddedBoundarySeq, hp, List.append_assoc]
      congr 2
      rw [← List.replicate_add]
      congr 1; have := hW j; omega
    have hlen_mid : ∀ j : Fin r,
        (doublyPaddedBoundarySeq (lam j) K W ++ List.replicate (W' - W) true).length =
          (K + W) + (W' - W) := by
      intro j; rw [List.length_append, hlen1 j, List.length_replicate]
    have hsub : (K' - K) + ((K + W) + (W' - W)) = K' + W' := by omega
    simp only [phiQuotientPadded, interleaveLists_eq_interleaveListsOfLen hr _ hlen1,
      interleaveLists_eq_interleaveListsOfLen hr _ hlen2]
    have hfun : (fun j : Fin r ↦ doublyPaddedBoundarySeq (lam j) K' W') =
        fun j : Fin r ↦ List.replicate (K' - K) false ++
          (doublyPaddedBoundarySeq (lam j) K W ++ List.replicate (W' - W) true) :=
      funext hcomp
    rw [hfun, ← hsub, interleaveListsOfLen_replicate_false_append (K' - K) _ hlen_mid,
      ofBoundarySeq_replicate_false_append,
      interleaveListsOfLen_append_replicate_true (W' - W) _ hlen1,
      ofBoundarySeq_append_replicate_true]

/-- `phiQuotient lam` agrees with `phiQuotientPadded lam K W` for any valid common bounds
`K ≥ max_j (lam j).colLen 0` and `W ≥ max_j (lam j).rowLen 0`. -/
theorem phiQuotient_eq_phiQuotientPadded {r : ℕ} (lam : MultiPartition r) {K W : ℕ}
    (hK : ∀ j : Fin r, (lam j).colLen 0 ≤ K) (hW : ∀ j : Fin r, (lam j).rowLen 0 ≤ W) :
    phiQuotient lam = phiQuotientPadded lam K W := by
  have hK₀ : ∀ j : Fin r, (lam j).colLen 0 ≤ quotientCommonHeight lam :=
    fun j ↦ Finset.le_sup (f := fun j : Fin r ↦ (lam j).colLen 0) (Finset.mem_univ j)
  have hW₀ : ∀ j : Fin r, (lam j).rowLen 0 ≤ quotientCommonWidth lam :=
    fun j ↦ Finset.le_sup (f := fun j : Fin r ↦ (lam j).rowLen 0) (Finset.mem_univ j)
  have hK_le : quotientCommonHeight lam ≤ K := Finset.sup_le fun j _ ↦ hK j
  have hW_le : quotientCommonWidth lam ≤ W := Finset.sup_le fun j _ ↦ hW j
  rw [phiQuotient_def, ← phiQuotientPadded_eq_of_ge lam hK₀ hW₀ hK_le hW_le,
    phiQuotientPadded_eq_of_ge lam hK hW le_rfl le_rfl]

/-- `phiQuotient` maps the empty `r`-partition to `⊥`. -/
@[simp, grind =]
theorem phiQuotient_empty (r : ℕ) : phiQuotient (MultiPartition.empty r) = ⊥ := by
  rw [phiQuotient_eq_phiQuotientPadded (K := 0) (W := 0) _
    (fun _ ↦ by simp [MultiPartition.empty_apply])
    (fun _ ↦ by simp [MultiPartition.empty_apply])]
  simp only [phiQuotientPadded, doublyPaddedBoundarySeq, MultiPartition.empty_apply,
    interleaveLists_def, interleaveListsOfLen_def, List.length_append, List.length_replicate]
  have hsup : (Finset.univ.sup fun _ : Fin r ↦
      (paddedBoundarySeq ⊥ 0).length + (0 - (⊥ : YoungDiagram).rowLen 0)) = 0 :=
    Nat.le_zero.mp (Finset.sup_le fun _ _ ↦ by simp)
  rw [hsup, List.range_zero, List.flatMap_nil]
  exact ofBoundarySeq_paddedBoundarySeq (lam := ⊥) (k := 0) (by simp)

/-- Injectivity of the $r$-quotient map $\varphi_r$ for `0 < r`. -/
theorem phiQuotient_injective {r : ℕ} (hr : 0 < r) :
    Function.Injective (@phiQuotient r) := by
  intro lam₁ lam₂ hphi
  set K := max (quotientCommonHeight lam₁) (quotientCommonHeight lam₂)
  set W := max (quotientCommonWidth lam₁) (quotientCommonWidth lam₂)
  have hK₁ : ∀ j, (lam₁ j).colLen 0 ≤ K := fun j ↦
    (Finset.le_sup (f := fun j : Fin r ↦ (lam₁ j).colLen 0) (Finset.mem_univ j)).trans
      (le_max_left _ _)
  have hK₂ : ∀ j, (lam₂ j).colLen 0 ≤ K := fun j ↦
    (Finset.le_sup (f := fun j : Fin r ↦ (lam₂ j).colLen 0) (Finset.mem_univ j)).trans
      (le_max_right _ _)
  have hW₁ : ∀ j, (lam₁ j).rowLen 0 ≤ W := fun j ↦
    (Finset.le_sup (f := fun j : Fin r ↦ (lam₁ j).rowLen 0) (Finset.mem_univ j)).trans
      (le_max_left _ _)
  have hW₂ : ∀ j, (lam₂ j).rowLen 0 ≤ W := fun j ↦
    (Finset.le_sup (f := fun j : Fin r ↦ (lam₂ j).rowLen 0) (Finset.mem_univ j)).trans
      (le_max_right _ _)
  rw [phiQuotient_eq_phiQuotientPadded lam₁ hK₁ hW₁,
    phiQuotient_eq_phiQuotientPadded lam₂ hK₂ hW₂] at hphi
  let s₁ := interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam₁ j) K W
  let s₂ := interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam₂ j) K W
  have hlen1 : ∀ j, (doublyPaddedBoundarySeq (lam₁ j) K W).length = K + W :=
    fun j ↦ length_doublyPaddedBoundarySeq (hK₁ j) (hW₁ j)
  have hlen2 : ∀ j, (doublyPaddedBoundarySeq (lam₂ j) K W).length = K + W :=
    fun j ↦ length_doublyPaddedBoundarySeq (hK₂ j) (hW₂ j)
  have hof : ofBoundarySeq s₁ = ofBoundarySeq s₂ := by
    simpa only [s₁, s₂, phiQuotientPadded, interleaveLists_eq_interleaveListsOfLen hr _ hlen1,
      interleaveLists_eq_interleaveListsOfLen hr _ hlen2] using hphi
  have hcnt1 : s₁.count false = r * K := by
    rw [count_false_interleaveListsOfLen _ hlen1]
    simp [doublyPaddedBoundarySeq, List.count_append, List.count_replicate]
  have hcnt2 : s₂.count false = r * K := by
    rw [count_false_interleaveListsOfLen _ hlen2]
    simp [doublyPaddedBoundarySeq, List.count_append, List.count_replicate]
  have hs_eq : s₁ = s₂ := by
    rw [eq_paddedBoundarySeq_append_replicate_true s₁,
      eq_paddedBoundarySeq_append_replicate_true s₂, hof, hcnt1, hcnt2]
    simp [s₁, s₂]
  funext j
  have hseq_eq : doublyPaddedBoundarySeq (lam₁ j) K W = doublyPaddedBoundarySeq (lam₂ j) K W := by
    refine List.ext_getElem ((hlen1 j).trans (hlen2 j).symm) fun step hs1 hs2 ↦ ?_
    have hjlt : j.1 < r := j.2
    have hstep_KW : step < K + W := by have := hlen1 j; omega
    have hmul_s : r * step + r ≤ r * (K + W) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r hstep_KW
    have h1 := getElem_interleaveListsOfLen hr (fun j ↦ doublyPaddedBoundarySeq (lam₁ j) K W)
      hstep_KW j
    have h2 := getElem_interleaveListsOfLen hr (fun j ↦ doublyPaddedBoundarySeq (lam₂ j) K W)
      hstep_KW j
    rw [List.getD_eq_getElem _ _ hs1] at h1
    rw [List.getD_eq_getElem _ _ hs2] at h2
    have hcongr := congrArg (fun l : List Bool ↦ l.getD (r * step + j.1) true) hs_eq
    rw [List.getD_eq_getElem _ _ (by simp [s₁, length_interleaveListsOfLen]; omega),
      List.getD_eq_getElem _ _ (by simp [s₂, length_interleaveListsOfLen]; omega)] at hcongr
    exact h1.symm.trans (hcongr.trans h2)
  have hof_j := congrArg ofBoundarySeq hseq_eq
  simpa only [doublyPaddedBoundarySeq, ofBoundarySeq_append_replicate_true,
    ofBoundarySeq_paddedBoundarySeq (hK₁ j), ofBoundarySeq_paddedBoundarySeq (hK₂ j)] using hof_j

private theorem interleaveListsOfLen_doublyPadded_spec {r K W : ℕ} (hr : 0 < r)
    (lam : MultiPartition r) (hK : ∀ j : Fin r, (lam j).colLen 0 ≤ K)
    (hW : ∀ j : Fin r, (lam j).rowLen 0 ≤ W) :
    let S := interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam j) K W
    phiQuotient lam = ofBoundarySeq S ∧ S.count false = r * K ∧
      S = paddedBoundarySeq (phiQuotient lam) (r * K) ++
        List.replicate (S.length - (paddedBoundarySeq (phiQuotient lam) (r * K)).length) true := by
  intro S
  have hlen : ∀ j, (doublyPaddedBoundarySeq (lam j) K W).length = K + W :=
    fun j ↦ length_doublyPaddedBoundarySeq (hK j) (hW j)
  have hphi : phiQuotient lam = ofBoundarySeq S := by
    rw [phiQuotient_eq_phiQuotientPadded lam hK hW, phiQuotientPadded,
      interleaveLists_eq_interleaveListsOfLen hr _ hlen]
  have hScnt : S.count false = r * K := by
    rw [count_false_interleaveListsOfLen _ hlen]
    simp [doublyPaddedBoundarySeq, List.count_append, List.count_replicate]
  have hS_decomp : S = paddedBoundarySeq (phiQuotient lam) (r * K) ++
      List.replicate (S.length - (paddedBoundarySeq (phiQuotient lam) (r * K)).length) true := by
    have := eq_paddedBoundarySeq_append_replicate_true S; rwa [← hphi, hScnt] at this
  exact ⟨hphi, hScnt, hS_decomp⟩

/-- Image formula for the $\beta$-numbers of $\varphi_r(\boldsymbol{\lambda})$ at level `r * K`. -/
theorem betaNumber_phiQuotient_image {r K : ℕ} (hr : 0 < r) (lam : MultiPartition r)
    (hK : ∀ j : Fin r, (lam j).colLen 0 ≤ K) :
    (phiQuotient lam).colLen 0 ≤ r * K ∧
      (Finset.univ : Finset (Fin (r * K))).image
          (fun idx ↦ (phiQuotient lam).betaNumber (r * K) idx.1) =
        (Finset.univ : Finset (Fin r × Fin K)).image
          (fun p ↦ r * (lam p.1).betaNumber K p.2.1 + p.1.1) := by
  set W := quotientCommonWidth lam
  have hW : ∀ j, (lam j).rowLen 0 ≤ W := fun j ↦
    Finset.le_sup (f := fun j : Fin r ↦ (lam j).rowLen 0) (Finset.mem_univ j)
  have hlen : ∀ j, (doublyPaddedBoundarySeq (lam j) K W).length = K + W :=
    fun j ↦ length_doublyPaddedBoundarySeq (hK j) (hW j)
  let S := interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam j) K W
  obtain ⟨hphi, hScnt, _⟩ := interleaveListsOfLen_doublyPadded_spec hr lam hK hW
  have hcol : (phiQuotient lam).colLen 0 ≤ r * K := by
    rw [hphi, ← hScnt]; exact colLen_zero_ofBoundarySeq_le S
  refine ⟨hcol, ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Fin.exists_iff]
  have hmem_false : (∃ i, ∃ (_ : i < r * K), (phiQuotient lam).betaNumber (r * K) i = x) ↔
      x ∈ falseIndices (paddedBoundarySeq (phiQuotient lam) (r * K)) := by
    rw [falseIndices_paddedBoundarySeq hcol, List.mem_map]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ ⟨r * K - 1 - i, List.mem_range.mpr (by omega), ?_⟩,
      fun ⟨i, hi, heq⟩ ↦ ⟨r * K - 1 - i, by have := List.mem_range.mp hi; omega, heq⟩⟩
    have hsub : r * K - 1 - (r * K - 1 - i) = i := by omega
    rwa [hsub]
  rw [hmem_false, hphi, ← hScnt, falseIndices_paddedBoundarySeq_ofBoundarySeq, mem_falseIndices_iff]
  simp only [length_interleaveListsOfLen]
  constructor
  · rintro ⟨hx, hval⟩
    have hdiv : x = r * (x / r) + x % r := (Nat.div_add_mod x r).symm
    set step := x / r; let j : Fin r := ⟨x % r, Nat.mod_lt x hr⟩
    have hdiv' : x = r * step + j.1 := hdiv
    have hstep : step < K + W := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
    have hg := getElem_interleaveListsOfLen hr (fun j ↦ doublyPaddedBoundarySeq (lam j) K W)
      hstep j
    rw [List.getD_eq_getElem _ _ (hlen j ▸ hstep)] at hg
    have hidx_eq : r * step + j.1 = x := hdiv'.symm
    have h1_idx : (interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam j) K W)[
        r * step + j.1]'(by rw [length_interleaveListsOfLen]; omega) =
        (interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam j) K W)[x]'(by
          rw [length_interleaveListsOfLen]; omega) := by congr 1
    have hval' : (doublyPaddedBoundarySeq (lam j) K W)[step]'(hlen j ▸ hstep) = false :=
      hg.symm.trans (h1_idx.trans hval)
    have hlen_p := length_paddedBoundarySeq (hK j)
    have hd_eq : doublyPaddedBoundarySeq (lam j) K W =
        paddedBoundarySeq (lam j) K ++ List.replicate (W - (lam j).rowLen 0) true := rfl
    have hstep_p : step < (paddedBoundarySeq (lam j) K).length := by
      by_contra hge
      have h1 := hval'
      simp only [hd_eq, List.getElem_append, hge, ↓reduceDIte, List.getElem_replicate] at h1
      cases h1
    have hp_f : (paddedBoundarySeq (lam j) K)[step]'hstep_p = false := by
      have h1 := hval'
      simp only [hd_eq, List.getElem_append, hstep_p, ↓reduceDIte] at h1
      exact h1
    obtain ⟨i, hi, hstep_eq⟩ := (getElem_paddedBoundarySeq_eq_false_iff (hK j) hstep_p).mp hp_f
    have hjlt : j.1 < r := j.2
    have hj_eta : (⟨j.1, hjlt⟩ : Fin r) = j := Fin.eta j hjlt
    refine ⟨j.1, hjlt, i, hi, ?_⟩
    rw [hj_eta, ← hstep_eq]; exact hdiv'.symm
  · rintro ⟨j, hj, i, hi, hx_eq⟩
    have hstep : (lam ⟨j, hj⟩).betaNumber K i < K + W := by
      rw [YoungDiagram.betaNumber_def]
      have := (lam ⟨j, hj⟩).rowLen_anti 0 i (Nat.zero_le i)
      have := hW ⟨j, hj⟩; omega
    have hmul : r * (lam ⟨j, hj⟩).betaNumber K i + r ≤ r * (K + W) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r hstep
    refine ⟨by omega, ?_⟩
    have hg := getElem_interleaveListsOfLen hr (fun j ↦ doublyPaddedBoundarySeq (lam j) K W)
      hstep ⟨j, hj⟩
    rw [List.getD_eq_getElem _ _ (hlen ⟨j, hj⟩ ▸ hstep)] at hg
    have hg' : (interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam j) K W)[x]'(by
        rw [length_interleaveListsOfLen]; omega) =
        (doublyPaddedBoundarySeq (lam ⟨j, hj⟩) K W)[(lam ⟨j, hj⟩).betaNumber K i]'(
          hlen ⟨j, hj⟩ ▸ hstep) := by
      simpa only [hx_eq] using hg
    rw [hg']
    have hlen_p := length_paddedBoundarySeq (hK ⟨j, hj⟩)
    have hbeta_lt : (lam ⟨j, hj⟩).betaNumber K i < (lam ⟨j, hj⟩).rowLen 0 + K := by
      rw [YoungDiagram.betaNumber_def]
      have := (lam ⟨j, hj⟩).rowLen_anti 0 i (Nat.zero_le i)
      omega
    have hidx : (lam ⟨j, hj⟩).betaNumber K i < (paddedBoundarySeq (lam ⟨j, hj⟩) K).length := by
      omega
    have hd_eq : doublyPaddedBoundarySeq (lam ⟨j, hj⟩) K W =
        paddedBoundarySeq (lam ⟨j, hj⟩) K ++ List.replicate (W - (lam ⟨j, hj⟩).rowLen 0) true := rfl
    have h1 : (doublyPaddedBoundarySeq (lam ⟨j, hj⟩) K W)[(lam ⟨j, hj⟩).betaNumber K i]'(
        hlen ⟨j, hj⟩ ▸ hstep) =
        (paddedBoundarySeq (lam ⟨j, hj⟩) K)[(lam ⟨j, hj⟩).betaNumber K i]'hidx := by
      simp only [hd_eq, List.getElem_append, hidx, ↓reduceDIte]
    rw [h1]
    exact getElem_paddedBoundarySeq_betaNumber (hK ⟨j, hj⟩) hi

private theorem sum_betaNumber_phiQuotient {r K : ℕ} (hr : 0 < r) (lam : MultiPartition r)
    (hK : ∀ j : Fin r, (lam j).colLen 0 ≤ K) :
    (phiQuotient lam).card + ∑ idx : Fin (r * K), (r * K - 1 - idx.1) =
      r * MultiPartition.size lam +
        ∑ j : Fin r, ∑ i : Fin K, (r * (K - 1 - i.1) + j.1) := by
  obtain ⟨hcol, himg⟩ := betaNumber_phiQuotient_image hr lam hK
  have hinj1 : Set.InjOn (fun idx : Fin (r * K) ↦ (phiQuotient lam).betaNumber (r * K) idx.1)
      (Finset.univ : Finset (Fin (r * K))) := fun a _ b _ h ↦
    Fin.ext ((phiQuotient lam).injOn_betaNumber (r * K) a.2 b.2 h)
  have hinj2 : Set.InjOn (fun p : Fin r × Fin K ↦ r * (lam p.1).betaNumber K p.2.1 + p.1.1)
      (Finset.univ : Finset (Fin r × Fin K)) := by
    rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
    dsimp only at h
    have hmod := congrArg (· % r) h
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
    have hj : j₁ = j₂ := Fin.ext hmod; subst hj
    have hmul_eq : r * (lam j₁).betaNumber K ↑i₁ = r * (lam j₁).betaNumber K ↑i₂ := by omega
    have heq : (lam j₁).betaNumber K i₁.1 = (lam j₁).betaNumber K i₂.1 :=
      Nat.eq_of_mul_eq_mul_left hr hmul_eq
    have hi : i₁ = i₂ := Fin.ext ((lam j₁).injOn_betaNumber K i₁.2 i₂.2 heq)
    rw [hi]
  have hsum := (phiQuotient lam).sum_betaNumber hcol
  have hsum1 : ∑ x ∈ (Finset.univ : Finset (Fin (r * K))).image
      (fun idx ↦ (phiQuotient lam).betaNumber (r * K) idx.1), x =
      ∑ idx : Fin (r * K), (phiQuotient lam).betaNumber (r * K) idx.1 :=
    Finset.sum_image hinj1
  have hsum2 : ∑ x ∈ (Finset.univ : Finset (Fin r × Fin K)).image
      (fun p ↦ r * (lam p.1).betaNumber K p.2.1 + p.1.1), x =
      ∑ p : Fin r × Fin K, (r * (lam p.1).betaNumber K p.2.1 + p.1.1) :=
    Finset.sum_image hinj2
  rw [← hsum1, himg, hsum2, Fintype.sum_prod_type] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    fun j : Fin r ↦ (lam j).sum_betaNumber (hK j), Nat.mul_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum ⊢
  rw [MultiPartition.size_def]
  omega

/-- **Cardinality scaling**: $|\varphi_r(\boldsymbol{\lambda})| = r |\boldsymbol{\lambda}|$. -/
@[simp, grind =]
theorem card_phiQuotient {r : ℕ} (lam : MultiPartition r) :
    (phiQuotient lam).card = r * MultiPartition.size lam := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : lam = MultiPartition.empty 0 := funext fun j ↦ Fin.elim0 j
    simp [hemp]
  · set K := quotientCommonHeight lam
    have hK : ∀ j, (lam j).colLen 0 ≤ K := fun j ↦
      Finset.le_sup (f := fun j : Fin r ↦ (lam j).colLen 0) (Finset.mem_univ j)
    have h1 := sum_betaNumber_phiQuotient hr lam hK
    have h0 := sum_betaNumber_phiQuotient (K := K) hr (MultiPartition.empty r)
      (fun _ ↦ by simp [MultiPartition.empty_apply])
    have hbot : (⊥ : YoungDiagram).card = 0 := rfl
    simp only [phiQuotient_empty, hbot, MultiPartition.size_empty, Nat.mul_zero,
      Nat.zero_add] at h0
    omega

private theorem rowLen_le_of_le {lam mu : YoungDiagram} (hle : lam ≤ mu) (i : ℕ) :
    lam.rowLen i ≤ mu.rowLen i := by
  by_contra hgt
  exact Nat.not_lt.mpr (YoungDiagram.mem_iff_lt_rowLen.mp (hle (YoungDiagram.mem_iff_lt_rowLen.mpr
    (by omega : mu.rowLen i < lam.rowLen i)))) (by omega)

private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact False.elim (by simpa using (hmem y).mpr (by simp))
  | cons x xs ih =>
    cases l₂ with
    | nil => exact False.elim (by simpa using (hmem x).mp (by simp))
    | cons y ys =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hx_in : x = y ∨ x ∈ ys := by simpa using (hmem x).mp (by simp)
      have hy_in : y = x ∨ y ∈ xs := by simpa using (hmem y).mpr (by simp)
      have hxy : x = y := by
        rcases hx_in with rfl | hx_ys
        · rfl
        · rcases hy_in with rfl | hy_xs
          · rfl
          · have := hp₁.1 y hy_xs; have := hp₂.1 x hx_ys; omega
      subst hxy
      congr 1
      refine ih hp₁.2 hp₂.2 fun z ↦ ?_
      have hz := hmem z; simp only [List.mem_cons] at hz
      exact ⟨fun h ↦ (hz.mp (Or.inr h)).resolve_left (fun hzx ↦ by have := hp₁.1 z h; omega),
        fun h ↦ (hz.mpr (Or.inr h)).resolve_left (fun hzx ↦ by have := hp₂.1 z h; omega)⟩

private theorem doublyPaddedBoundarySeq_swap {mu nu : YoungDiagram} {K W m q₀ : ℕ}
    (hW : mu.rowLen 0 ≤ W) (hstep : IsPaddedBoundaryPeelingStep mu nu K m q₀) :
    ((doublyPaddedBoundarySeq mu K W).set q₀ false).set (q₀ + m) true =
      doublyPaddedBoundarySeq nu K W := by
  obtain ⟨hnu_col, hrim, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstep
  rcases hstep with ⟨hK, hm, hq₀, hqm₀, hsq₀, hsqm₀, rfl⟩
  have hnu_W :
      (ofBoundarySeq (((paddedBoundarySeq mu K).set q₀ false).set (q₀ + m) true)).rowLen 0 ≤
        W := (rowLen_le_of_le hrim.le 0).trans hW
  refine eq_of_falseIndices_eq_of_length_eq ?_ ?_
  · simp [length_doublyPaddedBoundarySeq hK hW, length_doublyPaddedBoundarySeq hnu_col hnu_W]
  · refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_falseIndices _) (pairwise_lt_falseIndices _)
      fun x ↦ ?_
    simp only [doublyPaddedBoundarySeq, List.set_append_left, hq₀, List.length_set, hqm₀,
      falseIndices_append, falseIndices_replicate_true, List.map_nil, List.append_nil]
    rw [mem_falseIndices_swap_iff (by omega) hq₀ hqm₀ hsq₀]
    have hcnt : (((paddedBoundarySeq mu K).set q₀ false).set (q₀ + m) true).count false = K := by
      rw [count_false_swap (by omega) hq₀ hqm₀ hsq₀ hsqm₀, count_false_paddedBoundarySeq]
    have hfi := falseIndices_paddedBoundarySeq_ofBoundarySeq
      (((paddedBoundarySeq mu K).set q₀ false).set (q₀ + m) true)
    simp only [hcnt] at hfi
    rw [hfi, mem_falseIndices_swap_iff (by omega) hq₀ hqm₀ hsq₀]

private theorem interleaveLists_doublyPadded_swap {r K W m q₀ : ℕ} (hr : 0 < r)
    (lam : MultiPartition r) (hK : ∀ j', (lam j').colLen 0 ≤ K) (hW : ∀ j', (lam j').rowLen 0 ≤ W)
    {j : Fin r} {nu : YoungDiagram} (hstep : IsPaddedBoundaryPeelingStep (lam j) nu K m q₀) :
    let S := interleaveListsOfLen (K + W) fun j' ↦ doublyPaddedBoundarySeq (lam j') K W
    (S.set (r * q₀ + j.1) false).set ((r * q₀ + j.1) + r * m) true =
      interleaveListsOfLen (K + W)
        (fun j' ↦ doublyPaddedBoundarySeq (Function.update lam j nu j') K W) := by
  intro S
  obtain ⟨hnu_col, hrim, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstep
  have hK' : ∀ j', (Function.update lam j nu j').colLen 0 ≤ K := by
    intro j'
    by_cases h : j' = j
    · subst h; rw [Function.update_self]; exact hnu_col
    · rw [Function.update_of_ne h]; exact hK j'
  have hW' : ∀ j', (Function.update lam j nu j').rowLen 0 ≤ W := by
    intro j'
    by_cases h : j' = j
    · subst h; rw [Function.update_self]; exact (rowLen_le_of_le hrim.le 0).trans (hW j')
    · rw [Function.update_of_ne h]; exact hW j'
  have hlen : ∀ j', (doublyPaddedBoundarySeq (lam j') K W).length = K + W :=
    fun j' ↦ length_doublyPaddedBoundarySeq (hK j') (hW j')
  have hlen' : ∀ j', (doublyPaddedBoundarySeq (Function.update lam j nu j') K W).length = K + W :=
    fun j' ↦ length_doublyPaddedBoundarySeq (hK' j') (hW' j')
  refine List.ext_getElem (by simp [S, length_interleaveListsOfLen]) fun p hp₁ hp₂ ↦ ?_
  have hdiv : p = r * (p / r) + p % r := (Nat.div_add_mod p r).symm
  set step := p / r; let j' : Fin r := ⟨p % r, Nat.mod_lt p hr⟩
  have hstep_lt : step < K + W := by
    rw [length_interleaveListsOfLen] at hp₂
    exact (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [Nat.mul_comm])
  have hdiv' : p = r * step + j'.1 := hdiv
  have hR : (interleaveListsOfLen (K + W)
      (fun j' ↦ doublyPaddedBoundarySeq (Function.update lam j nu j') K W)).getD p false =
      (doublyPaddedBoundarySeq (Function.update lam j nu j') K W).getD step false := by
    have hg := getElem_interleaveListsOfLen hr
      (fun j' ↦ doublyPaddedBoundarySeq (Function.update lam j nu j') K W) hstep_lt j'
    rw [List.getD_eq_getElem _ _ (hlen' j' ▸ hstep_lt)] at hg
    rw [List.getD_eq_getElem _ _ hp₂, List.getD_eq_getElem _ _ (hlen' j' ▸ hstep_lt)]
    simpa only [← hdiv'] using hg
  have hL_base : S.getD p false = (doublyPaddedBoundarySeq (lam j') K W).getD step false := by
    have hg := getElem_interleaveListsOfLen hr (fun j' ↦ doublyPaddedBoundarySeq (lam j') K W)
      hstep_lt j'
    rw [List.getD_eq_getElem _ _ (hlen j' ▸ hstep_lt)] at hg
    rw [List.getD_eq_getElem _ _ (by simpa [S, length_interleaveListsOfLen] using hp₂),
      List.getD_eq_getElem _ _ (hlen j' ▸ hstep_lt)]
    simpa only [S, ← hdiv'] using hg
  rw [← List.getD_eq_getElem _ false hp₁, ← List.getD_eq_getElem _ false hp₂, hR]
  have hj'_lt : j'.1 < r := j'.2
  have hp_eq0 : p = r * step + j'.1 := hdiv
  by_cases hjj : j' = j
  · subst hjj
    simp only [Function.update_self, ← doublyPaddedBoundarySeq_swap (hW j') hstep]
    have hlen_set :
        (((doublyPaddedBoundarySeq (lam j') K W).set q₀ false).set (q₀ + m) true).length =
          K + W := by simp [hlen j']
    have hqm_pad : q₀ + m < (paddedBoundarySeq (lam j') K).length := hstep.2.2.2.1
    have hqm_lt_step : q₀ + m < K + W := by
      have h1 := length_paddedBoundarySeq (hK j'); have h2 := hW j'; omega
    have hm_pos : 0 < m := hstep.2.1
    have hrm_pos : 0 < r * m := Nat.mul_pos hr hm_pos
    have hmul_s : r * step + r ≤ r * (K + W) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r hstep_lt
    by_cases h1 : step = q₀
    · have hp_eq : p = r * q₀ + j'.1 := by rw [hp_eq0, h1]
      have hne_idx : (r * q₀ + j'.1) + r * m ≠ r * q₀ + j'.1 := by omega
      have hne_q0 : q₀ + m ≠ q₀ := by omega
      rw [h1, hp_eq,
        List.getD_eq_getElem _ _ (by simp [S, length_interleaveListsOfLen]; omega),
        List.getD_eq_getElem _ _ (by rw [hlen_set]; omega),
        List.getElem_set_ne hne_idx, List.getElem_set_self,
        List.getElem_set_ne hne_q0, List.getElem_set_self]
    · by_cases h2 : step = q₀ + m
      · have hmul : r * (q₀ + m) = r * q₀ + r * m := Nat.mul_add r q₀ m
        have hmul_s2 : r * (q₀ + m) + r ≤ r * (K + W) := by rwa [← h2]
        have hp_eq : p = (r * q₀ + j'.1) + r * m := by rw [hp_eq0, h2, hmul]; ring
        rw [h2, hp_eq,
          List.getD_eq_getElem _ _ (by simp [S, length_interleaveListsOfLen]; omega),
          List.getD_eq_getElem _ _ (by rw [hlen_set]; omega),
          List.getElem_set_self, List.getElem_set_self]
      · have hne1 : r * step ≠ r * q₀ := fun h ↦ h1 (Nat.eq_of_mul_eq_mul_left hr h)
        have hne2 : r * step ≠ r * (q₀ + m) := fun h ↦ h2 (Nat.eq_of_mul_eq_mul_left hr h)
        have hmul : r * (q₀ + m) = r * q₀ + r * m := Nat.mul_add r q₀ m
        have hp1 : (r * q₀ + j'.1) + r * m ≠ p := by
          intro h
          have heq : r * step = r * (q₀ + m) := by linarith [hp_eq0, hmul]
          exact h2 (Nat.eq_of_mul_eq_mul_left hr heq)
        have hp2' : r * q₀ + j'.1 ≠ p := by
          intro h
          have heq : r * step = r * q₀ := by linarith [hp_eq0]
          exact h1 (Nat.eq_of_mul_eq_mul_left hr heq)
        rw [List.getD_eq_getElem _ _ hp₁, List.getD_eq_getElem _ _ (by omega),
          List.getElem_set_ne hp1, List.getElem_set_ne hp2',
          ← List.getD_eq_getElem _ _ (by simpa [S, length_interleaveListsOfLen] using hp₂),
          hL_base, List.getD_eq_getElem _ _ (hlen j' ▸ hstep_lt),
          List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h1)]
  · have hj_ne : j'.1 ≠ j.1 := fun h ↦ hjj (Fin.ext h)
    have hmod1 : ((r * q₀ + j.1) + r * m) % r = j.1 := by
      have : (r * q₀ + j.1) + r * m = r * (q₀ + m) + j.1 := by ring
      rw [this, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.2]
    have hmod2 : (r * q₀ + j.1) % r = j.1 := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.2]
    have hmodp : p % r = j'.1 := rfl
    have hp1 : (r * q₀ + j.1) + r * m ≠ p := by
      intro h; have hmod := congrArg (· % r) h; rw [hmod1, hmodp] at hmod; exact hj_ne hmod.symm
    have hp2' : r * q₀ + j.1 ≠ p := by
      intro h; have hmod := congrArg (· % r) h; rw [hmod2, hmodp] at hmod; exact hj_ne hmod.symm
    simp only [Function.update_of_ne hjj]
    have hS_get : S[p]'(by simpa [S, length_interleaveListsOfLen] using hp₂) = S.getD p false :=
      (List.getD_eq_getElem _ _ (by simpa [S, length_interleaveListsOfLen] using hp₂)).symm
    rw [List.getD_eq_getElem _ false hp₁, List.getElem_set_ne hp1, List.getElem_set_ne hp2',
      hS_get, hL_base]

/-- peeling an `m`-rim hook from component
`lam j` corresponds to peeling an `r * m`-rim hook from `phiQuotient lam`. -/
theorem isPaddedBoundaryPeelingStep_phiQuotient {r K m q₀ : ℕ} (hr : 0 < r)
    (lam : MultiPartition r) (hK : ∀ j : Fin r, (lam j).colLen 0 ≤ K)
    {j : Fin r} {nu : YoungDiagram} (hstep : IsPaddedBoundaryPeelingStep (lam j) nu K m q₀) :
    IsPaddedBoundaryPeelingStep (phiQuotient lam) (phiQuotient (Function.update lam j nu))
      (r * K) (r * m) (r * q₀ + j.1) := by
  obtain ⟨hnu_col, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_rows_of_isPaddedBoundaryPeelingStep hstep
  have hK' : ∀ j', (Function.update lam j nu j').colLen 0 ≤ K := by
    intro j'
    by_cases h : j' = j
    · subst h; rw [Function.update_self]; exact hnu_col
    · rw [Function.update_of_ne h]; exact hK j'
  obtain ⟨W, hW_eq⟩ : ∃ W, W = max (quotientCommonWidth lam)
      (quotientCommonWidth (Function.update lam j nu)) := ⟨_, rfl⟩
  have hW : ∀ j', (lam j').rowLen 0 ≤ W := fun j' ↦ by
    rw [hW_eq]
    exact (Finset.le_sup (f := fun j' : Fin r ↦ (lam j').rowLen 0) (Finset.mem_univ j')).trans
      (le_max_left _ _)
  have hW' : ∀ j', (Function.update lam j nu j').rowLen 0 ≤ W := fun j' ↦ by
    rw [hW_eq]
    exact (Finset.le_sup (f := fun j' : Fin r ↦ (Function.update lam j nu j').rowLen 0)
      (Finset.mem_univ j')).trans (le_max_right _ _)
  have hlen : ∀ j', (doublyPaddedBoundarySeq (lam j') K W).length = K + W :=
    fun j' ↦ length_doublyPaddedBoundarySeq (hK j') (hW j')
  have hlen' : ∀ j', (doublyPaddedBoundarySeq (Function.update lam j nu j') K W).length = K + W :=
    fun j' ↦ length_doublyPaddedBoundarySeq (hK' j') (hW' j')
  let S := interleaveListsOfLen (K + W) fun j' ↦ doublyPaddedBoundarySeq (lam j') K W
  obtain ⟨hphi, hScnt, hS_decomp⟩ := interleaveListsOfLen_doublyPadded_spec hr lam hK hW
  change phiQuotient lam = ofBoundarySeq S at hphi
  change S.count false = r * K at hScnt
  change S = paddedBoundarySeq (phiQuotient lam) (r * K) ++
    List.replicate
      (S.length - (paddedBoundarySeq (phiQuotient lam) (r * K)).length) true at hS_decomp
  rcases hstep with ⟨_, hm, hq₀, hqm₀, hsq₀, hsqm₀, hnu_eq⟩
  have hstep_lt : q₀ + m < K + W := by
    have h1 := length_paddedBoundarySeq (hK j); have h2 := hW j; omega
  have hjlt : j.1 < r := j.2
  have hmul_qm : r * (q₀ + m) = r * q₀ + r * m := Nat.mul_add r q₀ m
  have hmul_s : r * (q₀ + m) + r ≤ r * (K + W) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r hstep_lt
  have hS_len : S.length = r * (K + W) := length_interleaveListsOfLen _ _
  have hidx_qm_lt : (r * q₀ + j.1) + r * m < S.length := by omega
  have hidx_q_lt : r * q₀ + j.1 < S.length := by omega
  have hsqm_S : S[(r * q₀ + j.1) + r * m]'hidx_qm_lt = false := by
    have hg := getElem_interleaveListsOfLen hr
      (fun j' ↦ doublyPaddedBoundarySeq (lam j') K W) hstep_lt j
    rw [List.getD_eq_getElem _ _ (hlen j ▸ hstep_lt)] at hg
    have hg' :
        (paddedBoundarySeq (lam j) K ++ List.replicate (W - (lam j).rowLen 0) true)[q₀ + m]'(by
          rw [List.length_append, List.length_replicate]; omega) =
        (interleaveListsOfLen (K + W) fun j' ↦ doublyPaddedBoundarySeq (lam j') K W)[
          r * (q₀ + m) + j.1]'(by rw [length_interleaveListsOfLen]; omega) := hg.symm
    rw [List.getElem_append_left hqm₀, hsqm₀] at hg'
    have h1 : S[(r * q₀ + j.1) + r * m]'hidx_qm_lt =
        (interleaveListsOfLen (K + W) fun j' ↦ doublyPaddedBoundarySeq (lam j') K W)[
          r * (q₀ + m) + j.1]'(by rw [length_interleaveListsOfLen]; omega) := by
      congr 1; omega
    exact h1.trans hg'.symm
  have hqm_pad : (r * q₀ + j.1) + r * m < (paddedBoundarySeq (phiQuotient lam) (r * K)).length := by
    by_contra hge
    have hge' : (paddedBoundarySeq (phiQuotient lam) (r * K)).length ≤ (r * q₀ + j.1) + r * m :=
      Nat.not_lt.mp hge
    have hd := congrArg (fun l : List Bool ↦ l.getD ((r * q₀ + j.1) + r * m) true) hS_decomp
    have hlen_dec := congrArg List.length hS_decomp
    rw [List.length_append, List.length_replicate] at hlen_dec
    have hpad_len : (paddedBoundarySeq (phiQuotient lam) (r * K)).length ≤ S.length := by omega
    rw [List.getD_eq_getElem _ _ hidx_qm_lt,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right hge',
      List.getElem_replicate] at hd
    cases hsqm_S.symm.trans hd
  have hq_pad : r * q₀ + j.1 < (paddedBoundarySeq (phiQuotient lam) (r * K)).length := by omega
  have hsq_pad : (paddedBoundarySeq (phiQuotient lam) (r * K))[r * q₀ + j.1] = true := by
    have h : S[r * q₀ + j.1]'hidx_q_lt = true := by
      have hg := getElem_interleaveListsOfLen hr
        (fun j' ↦ doublyPaddedBoundarySeq (lam j') K W) (by omega : q₀ < K + W) j
      rw [List.getD_eq_getElem _ _ (hlen j ▸ (by omega : q₀ < K + W))] at hg
      have hg' : (paddedBoundarySeq (lam j) K ++ List.replicate (W - (lam j).rowLen 0) true)[q₀]'(by
          rw [List.length_append, List.length_replicate]; omega) =
          (interleaveListsOfLen (K + W) fun j' ↦ doublyPaddedBoundarySeq (lam j') K W)[
            r * q₀ + j.1]'(by rw [length_interleaveListsOfLen]; omega) := hg.symm
      rw [List.getElem_append_left hq₀, hsq₀] at hg'
      exact hg'.symm
    have hd := congrArg (fun l : List Bool ↦ l.getD (r * q₀ + j.1) false) hS_decomp
    rw [List.getD_eq_getElem _ _ hidx_q_lt,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hq_pad] at hd
    exact hd.symm.trans h
  have hsqm_pad :
      (paddedBoundarySeq (phiQuotient lam) (r * K))[(r * q₀ + j.1) + r * m] = false := by
    have hd := congrArg (fun l : List Bool ↦ l.getD ((r * q₀ + j.1) + r * m) true) hS_decomp
    rw [List.getD_eq_getElem _ _ hidx_qm_lt,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hqm_pad] at hd
    exact hd.symm.trans hsqm_S
  refine ⟨(betaNumber_phiQuotient_image hr lam hK).1, Nat.mul_pos hr hm, hq_pad, hqm_pad,
    hsq_pad, hsqm_pad, ?_⟩
  have hstep_nu : IsPaddedBoundaryPeelingStep (lam j) nu K m q₀ :=
    ⟨hK j, hm, hq₀, hqm₀, hsq₀, hsqm₀, hnu_eq⟩
  have hsw := interleaveLists_doublyPadded_swap hr lam hK hW hstep_nu
  have hsw2 : ((S.set (r * q₀ + j.1) false).set ((r * q₀ + j.1) + r * m) true) =
      (((paddedBoundarySeq (phiQuotient lam) (r * K)).set (r * q₀ + j.1) false).set
        ((r * q₀ + j.1) + r * m) true) ++
        List.replicate (S.length - (paddedBoundarySeq (phiQuotient lam) (r * K)).length) true := by
    rw [hS_decomp]
    simp only [List.set_append_left, hq_pad, List.length_set, hqm_pad, List.length_append,
      List.length_replicate]
    congr 2; omega
  rw [phiQuotient_eq_phiQuotientPadded _ hK' hW', phiQuotientPadded,
    interleaveLists_eq_interleaveListsOfLen hr _ hlen', ← hsw, hsw2,
    ofBoundarySeq_append_replicate_true]

/-- every `r * m`-rim hook of
`phiQuotient lam` arises from a unique component `j` and `m`-rim hook of `lam j`. -/
theorem exists_isPaddedBoundaryPeelingStep_of_phiQuotient {r K m q : ℕ} (hr : 0 < r)
    (lam : MultiPartition r) (hK : ∀ j : Fin r, (lam j).colLen 0 ≤ K) (hm : 0 < m)
    {mu' : YoungDiagram}
    (hstep : IsPaddedBoundaryPeelingStep (phiQuotient lam) mu' (r * K) (r * m) q) :
    ∃ (j : Fin r) (nu : YoungDiagram) (q₀ : ℕ),
      q = r * q₀ + j.1 ∧ IsPaddedBoundaryPeelingStep (lam j) nu K m q₀ ∧
        mu' = phiQuotient (Function.update lam j nu) := by
  set W := quotientCommonWidth lam
  have hW : ∀ j', (lam j').rowLen 0 ≤ W := fun j' ↦
    Finset.le_sup (f := fun j' : Fin r ↦ (lam j').rowLen 0) (Finset.mem_univ j')
  have hlen : ∀ j', (doublyPaddedBoundarySeq (lam j') K W).length = K + W :=
    fun j' ↦ length_doublyPaddedBoundarySeq (hK j') (hW j')
  let S := interleaveListsOfLen (K + W) fun j' ↦ doublyPaddedBoundarySeq (lam j') K W
  obtain ⟨hphi, hScnt, hS_decomp⟩ := interleaveListsOfLen_doublyPadded_spec hr lam hK hW
  change phiQuotient lam = ofBoundarySeq S at hphi
  change S.count false = r * K at hScnt
  change S = paddedBoundarySeq (phiQuotient lam) (r * K) ++
    List.replicate
      (S.length - (paddedBoundarySeq (phiQuotient lam) (r * K)).length) true at hS_decomp
  rcases hstep with ⟨_, _, hq, hqm, hsq, hsqm, rfl⟩
  have hdiv : q = r * (q / r) + q % r := (Nat.div_add_mod q r).symm
  set q₀ := q / r; let j : Fin r := ⟨q % r, Nat.mod_lt q hr⟩
  have hmod_lt : q % r < r := Nat.mod_lt q hr
  have hj_val : j.1 = q % r := rfl
  have hS_len : S.length = r * (K + W) := length_interleaveListsOfLen _ _
  have hlen_dec := congrArg List.length hS_decomp
  rw [List.length_append, List.length_replicate] at hlen_dec
  have hqm_S : q + r * m < S.length := by omega
  have hmul_qm : r * (q₀ + m) = r * q₀ + r * m := Nat.mul_add r q₀ m
  have hstep_qm : q₀ + m < K + W := by
    have h1 : r * (q₀ + m) < r * (K + W) := by omega
    exact (Nat.mul_lt_mul_left hr).mp h1
  have hsq_S : S[r * q₀ + j.1]'(by omega) = true := by
    have hd := congrArg (fun l : List Bool ↦ l.getD q false) hS_decomp
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left hq] at hd
    have h1 : S[r * q₀ + j.1]'(by omega) = S[q]'(by omega) := by congr 1; exact hdiv.symm
    exact h1.trans (hd.trans hsq)
  have hsqm_S : S[r * (q₀ + m) + j.1]'(by omega) = false := by
    have hd := congrArg (fun l : List Bool ↦ l.getD (q + r * m) true) hS_decomp
    rw [List.getD_eq_getElem _ _ hqm_S, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left hqm] at hd
    have h1 : S[r * (q₀ + m) + j.1]'(by omega) = S[q + r * m]'hqm_S := by congr 1; omega
    exact h1.trans (hd.trans hsqm)
  have hseq_q : (doublyPaddedBoundarySeq (lam j) K W)[q₀]'(hlen j ▸ (by omega)) = true := by
    have hg := getElem_interleaveListsOfLen hr (fun j' ↦ doublyPaddedBoundarySeq (lam j') K W)
      (by omega : q₀ < K + W) j
    rw [List.getD_eq_getElem _ _ (hlen j ▸ (by omega))] at hg
    exact hg.symm.trans hsq_S
  have hseq_qm : (doublyPaddedBoundarySeq (lam j) K W)[q₀ + m]'(hlen j ▸ hstep_qm) = false := by
    have hg := getElem_interleaveListsOfLen hr (fun j' ↦ doublyPaddedBoundarySeq (lam j') K W)
      hstep_qm j
    rw [List.getD_eq_getElem _ _ (hlen j ▸ hstep_qm)] at hg
    exact hg.symm.trans hsqm_S
  have hd_eq : doublyPaddedBoundarySeq (lam j) K W =
      paddedBoundarySeq (lam j) K ++ List.replicate (W - (lam j).rowLen 0) true := rfl
  have hqm₀ : q₀ + m < (paddedBoundarySeq (lam j) K).length := by
    by_contra hge
    have h := hseq_qm
    simp only [hd_eq, List.getElem_append, Nat.not_lt_of_ge (Nat.not_lt.mp hge), ↓reduceDIte,
      List.getElem_replicate] at h
    cases h
  have hq₀ : q₀ < (paddedBoundarySeq (lam j) K).length := by omega
  have hsq₀ : (paddedBoundarySeq (lam j) K)[q₀] = true := by
    have h := hseq_q
    simp only [hd_eq, List.getElem_append, hq₀, ↓reduceDIte] at h
    exact h
  have hsqm₀ : (paddedBoundarySeq (lam j) K)[q₀ + m] = false := by
    have h := hseq_qm
    simp only [hd_eq, List.getElem_append, hqm₀, ↓reduceDIte] at h
    exact h
  set nu := ofBoundarySeq (((paddedBoundarySeq (lam j) K).set q₀ false).set (q₀ + m) true)
  have hstep_nu : IsPaddedBoundaryPeelingStep (lam j) nu K m q₀ :=
    ⟨hK j, hm, hq₀, hqm₀, hsq₀, hsqm₀, rfl⟩
  have hfwd := isPaddedBoundaryPeelingStep_phiQuotient hr lam hK hstep_nu
  rcases hfwd with ⟨_, _, _, _, _, _, hmu_eq⟩
  have hdiv' : q = r * q₀ + j.1 := hdiv
  refine ⟨j, nu, q₀, hdiv', hstep_nu, ?_⟩
  rw [hdiv']; exact hmu_eq.symm

/-- canonical bijection between `m`-rim hooks across the components of
`lam : MultiPartition r` and `(r * m)`-rim hooks of `phiQuotient lam`. -/
noncomputable def peelingPhiQuotientEquiv {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (lam : MultiPartition r) :
    {p : Fin r × YoungDiagram // (lam p.1).IsRimHook p.2 ∧ (lam p.1).card - p.2.card = m} ≃
      {mu' : YoungDiagram //
        (phiQuotient lam).IsRimHook mu' ∧ (phiQuotient lam).card - mu'.card = r * m} :=
  let K := quotientCommonHeight lam
  have hK : ∀ j, (lam j).colLen 0 ≤ K := fun j ↦
    Finset.le_sup (f := fun j : Fin r ↦ (lam j).colLen 0) (Finset.mem_univ j)
  have hK_phi := (betaNumber_phiQuotient_image hr lam hK).1
  { toFun := fun p ↦ ⟨phiQuotient (Function.update lam p.1.1 p.1.2), by
      obtain ⟨q₀, hq₀⟩ := (isPaddedBoundaryPeelingStep_iff_isRimHook (hK p.1.1)).mpr p.2
      exact (isPaddedBoundaryPeelingStep_iff_isRimHook hK_phi).mp
        ⟨r * q₀ + p.1.1.1, isPaddedBoundaryPeelingStep_phiQuotient hr lam hK hq₀⟩⟩
    invFun := fun mu' ↦ by
      have hq := Classical.choose_spec
        ((isPaddedBoundaryPeelingStep_iff_isRimHook hK_phi).mpr mu'.2)
      have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr lam hK hm hq
      exact ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
        (isPaddedBoundaryPeelingStep_iff_isRimHook (hK _)).mp
          ⟨_, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2.1⟩⟩
    left_inv := by
      rintro ⟨⟨j, nu⟩, hrim⟩; ext1; dsimp only at hrim ⊢
      obtain ⟨q₀, hq₀⟩ := (isPaddedBoundaryPeelingStep_iff_isRimHook (hK j)).mpr hrim
      have hrim_phi := (isPaddedBoundaryPeelingStep_iff_isRimHook hK_phi).mp
        ⟨r * q₀ + j.1, isPaddedBoundaryPeelingStep_phiQuotient hr lam hK hq₀⟩
      have hq := Classical.choose_spec
        ((isPaddedBoundaryPeelingStep_iff_isRimHook hK_phi).mpr hrim_phi)
      have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr lam hK hm hq
      have hupd := phiQuotient_injective hr
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2.2.symm
      have hj_eq : Classical.choose hex = j := by
        by_contra hne
        have h1 := congrFun hupd (Classical.choose hex)
        rw [Function.update_self, Function.update_of_ne hne] at h1
        have hrim' := (isPaddedBoundaryPeelingStep_iff_isRimHook (hK _)).mp
          ⟨_, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2.1⟩
        exact hrim'.1.ne h1
      have h2 := congrFun hupd (Classical.choose hex)
      rw [Function.update_self] at h2
      have h3 : Function.update lam j nu (Classical.choose hex) = nu := by
        rw [hj_eq, Function.update_self]
      exact Prod.ext hj_eq (h2.trans h3)
    right_inv := by
      rintro ⟨mu', hrim'⟩; ext1; dsimp only
      have hq := Classical.choose_spec
        ((isPaddedBoundaryPeelingStep_iff_isRimHook hK_phi).mpr hrim')
      have hex := exists_isPaddedBoundaryPeelingStep_of_phiQuotient hr lam hK hm hq
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2.2.symm }

/-- A Young diagram has empty $r$-core if it admits a tiling by $r$-ribbons (a `RibbonTableau t`
in which every step has size `r`). -/
def IsRimHookTileable (r : ℕ) (mu : YoungDiagram) : Prop :=
  ∃ (t : ℕ) (T : mu.RibbonTableau t), ∀ i : Fin t, T.stepLen i = r

/-- Definitional equation for `IsRimHookTileable`. -/
theorem isRimHookTileable_def (r : ℕ) (mu : YoungDiagram) :
    IsRimHookTileable r mu ↔ ∃ (t : ℕ) (T : mu.RibbonTableau t), ∀ i : Fin t, T.stepLen i = r :=
  Iff.rfl

/-- Every diagram in the image of $\varphi_r$ has empty $r$-core. -/
theorem isRimHookTileable_phiQuotient {r : ℕ} (hr : 0 < r) (lam : MultiPartition r) :
    IsRimHookTileable r (phiQuotient lam) := by
  generalize hn : MultiPartition.size lam = n
  induction n using Nat.strong_induction_on generalizing lam with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [MultiPartition.size_eq_zero_iff.mp hn, phiQuotient_empty]
      exact ⟨0, (YoungDiagram.ribbonTableauZeroEquiv ⊥).symm ⟨rfl⟩, fun i ↦ Fin.elim0 i⟩
    · have hex_j : ∃ j : Fin r, 0 < (lam j).card := by
        by_contra hall; push Not at hall
        have h0 : MultiPartition.size lam = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨j, hj⟩ := hex_j
      have hne_bot : lam j ≠ ⊥ := fun h ↦ by simp [h] at hj
      have hcol_pos : 0 < (lam j).colLen 0 :=
        Nat.pos_of_ne_zero (mt YoungDiagram.colLen_zero_eq_zero_iff.mp hne_bot)
      set b := (lam j).colLen 0 - 1
      have hrow_pos : 0 < (lam j).rowLen b := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : b < (lam j).colLen 0))
      set c := (lam j).rowLen b - 1
      have hmem_bc : (b, c) ∈ lam j := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hcol_c : (lam j).colLen c = b + 1 := by
        have hle : (lam j).colLen c ≤ b + 1 := by
          have := (lam j).colLen_anti 0 c (Nat.zero_le c); omega
        have hgt : b < (lam j).colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem_bc
        omega
      have hhook : (lam j).hookLength (b, c) = 1 := by
        rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
          YoungDiagram.legLength_def, hcol_c]
        dsimp only; omega
      set nu := (lam j).removeRimHook (b, c)
      have hcard_nu := (lam j).card_removeRimHook_add_hookLength hmem_bc
      change nu.card + (lam j).hookLength (b, c) = (lam j).card at hcard_nu
      rw [hhook] at hcard_nu
      have hrim_step : (lam j).IsRimHook nu ∧ (lam j).card - nu.card = 1 :=
        ⟨(lam j).isRimHook_removeRimHook hmem_bc, by omega⟩
      have hrim' : (phiQuotient lam).IsRimHook (phiQuotient (Function.update lam j nu)) ∧
          (phiQuotient lam).card - (phiQuotient (Function.update lam j nu)).card = r * 1 :=
        (peelingPhiQuotientEquiv hr Nat.one_pos lam ⟨(j, nu), hrim_step⟩).2
      have h1 := card_phiQuotient lam
      rw [hn] at h1
      have h2 := card_phiQuotient (Function.update lam j nu)
      have h3 := hrim'.2
      rw [h1, h2] at h3
      have hpos_r : 0 < r := hr
      have h4 : r * MultiPartition.size (Function.update lam j nu) < r * n := by omega
      have hsz : MultiPartition.size (Function.update lam j nu) < n :=
        (Nat.mul_lt_mul_left hr).mp h4
      obtain ⟨t, T, hT⟩ := ih (MultiPartition.size (Function.update lam j nu)) hsz _ rfl
      let p : Σ ν : (phiQuotient lam).rimHookSubdiagrams, ν.1.RibbonTableau t :=
        ⟨⟨phiQuotient (Function.update lam j nu),
          YoungDiagram.mem_rimHookSubdiagrams.mpr hrim'.1⟩, T⟩
      refine ⟨t + 1, (YoungDiagram.ribbonTableauSuccEquiv _ t).symm p, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [p, YoungDiagram.stepLen_ribbonTableauSuccEquiv_symm_last]
        exact hrim'.2.trans (Nat.mul_one r)
      · simp [p, hT i']

private theorem exists_peelingStep_of_doublyPadded_swap {mu₀ : YoungDiagram} {K W q₀ : ℕ}
    (hK : mu₀.colLen 0 ≤ K) (hW : mu₀.rowLen 0 ≤ W) (hq0_lt : q₀ + 1 < K + W)
    (h0 : (doublyPaddedBoundarySeq mu₀ K W)[q₀]'(by
      rw [length_doublyPaddedBoundarySeq hK hW]; omega) = false)
    (h1 : (doublyPaddedBoundarySeq mu₀ K W)[q₀ + 1]'(by
      rw [length_doublyPaddedBoundarySeq hK hW]; omega) = true) :
    ∃ nu : YoungDiagram, nu.colLen 0 ≤ K ∧ nu.rowLen 0 ≤ W ∧
      IsPaddedBoundaryPeelingStep nu mu₀ K 1 q₀ := by
  let seq_j := doublyPaddedBoundarySeq mu₀ K W
  have hseq_len : seq_j.length = K + W := length_doublyPaddedBoundarySeq hK hW
  let seq_j' := (seq_j.set q₀ true).set (q₀ + 1) false
  have hseq'_len : seq_j'.length = K + W := by simp [seq_j', hseq_len]
  have hseq'_q0 : seq_j'[q₀]'(by omega) = true := by
    simp [seq_j', List.getElem_set_self]
  have hseq'_q01 : seq_j'[q₀ + 1]'(by omega) = false := by
    simp [seq_j', List.getElem_set_self]
  have hback_seq : (seq_j'.set q₀ false).set (q₀ + 1) true = seq_j := by
    refine List.ext_getElem (by simp [seq_j']) fun i hi₁ hi₂ ↦ ?_
    by_cases h1' : i = q₀
    · simp only [seq_j', h1', List.getElem_set_ne (by omega : q₀ + 1 ≠ q₀), List.getElem_set_self]
      exact h0.symm
    · by_cases h2' : i = q₀ + 1
      · simp only [seq_j', h2', List.getElem_set_self]
        exact h1.symm
      · simp [seq_j', List.getElem_set_ne (Ne.symm h1'), List.getElem_set_ne (Ne.symm h2')]
  have hseq'_cnt : seq_j'.count false = K := by
    have h := count_false_swap (s := seq_j') (q := q₀) (p := q₀ + 1) (by omega)
      (by omega) (by omega) hseq'_q0 hseq'_q01
    rw [hback_seq] at h
    have hsc : seq_j.count false = K := by
      simp [seq_j, doublyPaddedBoundarySeq, List.count_append, List.count_replicate]
    omega
  let nu := ofBoundarySeq seq_j'
  have hnu_K : nu.colLen 0 ≤ K := by
    have := colLen_zero_ofBoundarySeq_le seq_j'; rwa [hseq'_cnt] at this
  have hnu_W : nu.rowLen 0 ≤ W := by
    have hlen_le := congrArg List.length (eq_paddedBoundarySeq_append_replicate_true seq_j')
    rw [hseq'_cnt, List.length_append, List.length_replicate,
      length_paddedBoundarySeq hnu_K, hseq'_len] at hlen_le
    omega
  have hfi_nu : falseIndices (paddedBoundarySeq nu K) = falseIndices seq_j' := by
    have h := falseIndices_paddedBoundarySeq_ofBoundarySeq seq_j'
    rwa [hseq'_cnt] at h
  obtain ⟨hq01_pad, hsq01_nu⟩ := mem_falseIndices_iff.mp
    (hfi_nu ▸ mem_falseIndices_iff.mpr ⟨by omega, hseq'_q01⟩)
  have hq0_pad : q₀ < (paddedBoundarySeq nu K).length := by omega
  have hsq0_nu : (paddedBoundarySeq nu K)[q₀] = true := by
    cases hval : (paddedBoundarySeq nu K)[q₀]
    · have hm : q₀ ∈ falseIndices seq_j' :=
        hfi_nu ▸ mem_falseIndices_iff.mpr ⟨hq0_pad, hval⟩
      cases hseq'_q0.symm.trans (mem_falseIndices_iff.mp hm).2
    · rfl
  have hseq'_eq : seq_j' = doublyPaddedBoundarySeq nu K W := by
    refine eq_of_falseIndices_eq_of_length_eq ?_ ?_
    · rw [hseq'_len, length_doublyPaddedBoundarySeq hnu_K hnu_W]
    · rw [doublyPaddedBoundarySeq, falseIndices_append, falseIndices_replicate_true,
        List.map_nil, List.append_nil, hfi_nu]
  refine ⟨nu, hnu_K, hnu_W, hnu_K, Nat.one_pos, hq0_pad, hq01_pad, hsq0_nu, hsq01_nu, ?_⟩
  have hset_pad : ((paddedBoundarySeq nu K).set q₀ false).set (q₀ + 1) true ++
      List.replicate (W - nu.rowLen 0) true = seq_j := by
    have h1 := List.set_append_left (t := List.replicate (W - nu.rowLen 0) true) q₀ false hq0_pad
    have h2 := List.set_append_left (t := List.replicate (W - nu.rowLen 0) true) (q₀ + 1) true
      (by simp [hq01_pad] : q₀ + 1 < ((paddedBoundarySeq nu K).set q₀ false).length)
    rw [← h2, ← h1, ← doublyPaddedBoundarySeq, ← hseq'_eq, hback_seq]
  have hof := congrArg ofBoundarySeq hset_pad
  dsimp only [seq_j, doublyPaddedBoundarySeq] at hof
  rw [ofBoundarySeq_append_replicate_true, ofBoundarySeq_append_replicate_true,
    ofBoundarySeq_paddedBoundarySeq hK] at hof
  exact hof.symm

/-- Every diagram with empty $r$-core lies in the image of $\varphi_r$. -/
theorem exists_phiQuotient_of_isRimHookTileable {r : ℕ} (hr : 0 < r) {mu : YoungDiagram}
    (h : IsRimHookTileable r mu) :
    ∃ lam : MultiPartition r, phiQuotient lam = mu := by
  obtain ⟨t, T, hT⟩ := h
  induction t generalizing mu with
  | zero =>
    rw [(YoungDiagram.ribbonTableauZeroEquiv mu T).down]
    exact ⟨MultiPartition.empty r, phiQuotient_empty r⟩
  | succ t ih =>
    let p := YoungDiagram.ribbonTableauSuccEquiv mu t T
    obtain ⟨lam₀, hlam₀⟩ := ih p.2 fun i ↦ by simpa [p] using hT i.castSucc
    have hlast := hT (Fin.last t)
    have hrim_last : mu.IsRimHook (phiQuotient lam₀) :=
      hlam₀ ▸ YoungDiagram.mem_rimHookSubdiagrams.mp p.1.2
    have hcard_last : mu.card - (phiQuotient lam₀).card = r * 1 := by
      have hp1 : p.1.1 = T.chain (Fin.last t).castSucc :=
        YoungDiagram.ribbonTableauSuccEquiv_fst_coe mu t T
      have hstep_last : T.stepLen (Fin.last t) = mu.card - p.1.1.card := by
        rw [YoungDiagram.RibbonTableau.stepLen_def, Fin.succ_last, T.chain_last, hp1]
      rw [hlam₀, Nat.mul_one, ← hstep_last, hlast]
    set K := max (quotientCommonHeight lam₀) (mu.colLen 0)
    set W := max (quotientCommonWidth lam₀) (mu.rowLen 0)
    have hK₀ : ∀ j, (lam₀ j).colLen 0 ≤ K := fun j ↦
      (Finset.le_sup (f := fun j : Fin r ↦ (lam₀ j).colLen 0) (Finset.mem_univ j)).trans
        (le_max_left _ _)
    have hW₀ : ∀ j, (lam₀ j).rowLen 0 ≤ W := fun j ↦
      (Finset.le_sup (f := fun j : Fin r ↦ (lam₀ j).rowLen 0) (Finset.mem_univ j)).trans
        (le_max_left _ _)
    have hK_mu : mu.colLen 0 ≤ r * K := by have : mu.colLen 0 ≤ K := le_max_right _ _; nlinarith
    obtain ⟨q, hstep⟩ := (isPaddedBoundaryPeelingStep_iff_isRimHook hK_mu).mpr
      ⟨hrim_last, hcard_last⟩
    rcases hstep with ⟨_, _, hq, hqm, hsq, hsqm, hphi0⟩
    let P := paddedBoundarySeq mu (r * K)
    let P' := (P.set q false).set (q + r * 1) true
    have hP'_cnt : P'.count false = r * K := by
      rw [count_false_swap (by omega) hq hqm hsq hsqm, count_false_paddedBoundarySeq]
    have hlen₀ : ∀ j, (doublyPaddedBoundarySeq (lam₀ j) K W).length = K + W :=
      fun j ↦ length_doublyPaddedBoundarySeq (hK₀ j) (hW₀ j)
    let S := interleaveListsOfLen (K + W) fun j ↦ doublyPaddedBoundarySeq (lam₀ j) K W
    have hS_cnt : S.count false = r * K := by
      rw [count_false_interleaveListsOfLen _ hlen₀]
      simp [doublyPaddedBoundarySeq, List.count_append, List.count_replicate]
    have hfi_SP' : falseIndices S = falseIndices P' := by
      have h1 := falseIndices_paddedBoundarySeq_ofBoundarySeq S
      have h2 := falseIndices_paddedBoundarySeq_ofBoundarySeq P'
      have hS_phi : ofBoundarySeq S = ofBoundarySeq P' := by
        rw [← hphi0, phiQuotient_eq_phiQuotientPadded lam₀ hK₀ hW₀, phiQuotientPadded,
          interleaveLists_eq_interleaveListsOfLen hr _ hlen₀]
      rw [hS_phi, hS_cnt] at h1
      simp only [hP'_cnt] at h2
      exact h1.symm.trans h2
    obtain ⟨q₀, j, hdiv⟩ : ∃ (q₀ : ℕ) (j : Fin r), q = r * q₀ + j.1 :=
      ⟨q / r, ⟨q % r, Nat.mod_lt q hr⟩, (Nat.div_add_mod q r).symm⟩
    have hq_mem_P' : q ∈ falseIndices P' := by
      rw [mem_falseIndices_swap_iff (by omega) hq hqm hsq]; exact Or.inl rfl
    have hqm_not_P' : q + r * 1 ∉ falseIndices P' := by
      rw [mem_falseIndices_swap_iff (by omega) hq hqm hsq]; rintro (h | ⟨_, hne⟩) <;> omega
    obtain ⟨hq_S_lt, hq_S_f⟩ := mem_falseIndices_iff.mp (hfi_SP' ▸ hq_mem_P')
    have hq0_lt_KW : q₀ < K + W := by
      rw [length_interleaveListsOfLen, hdiv] at hq_S_lt
      have : r * q₀ < r * (K + W) := by omega
      exact (Nat.mul_lt_mul_left hr).mp this
    have hqm_S_lt : q + r * 1 < S.length := by
      rw [length_interleaveListsOfLen]
      have hP_len : (paddedBoundarySeq mu (r * K)).length = mu.rowLen 0 + r * K :=
        length_paddedBoundarySeq hK_mu
      have hW_mu : mu.rowLen 0 ≤ W := le_max_right _ _
      have hW_rW : W ≤ r * W := Nat.le_mul_of_pos_left W hr
      have hadd : r * (K + W) = r * K + r * W := Nat.mul_add r K W
      omega
    have hqm_S_t : S[q + r * 1] = true := by
      cases hval : S[q + r * 1]
      · exact False.elim (hqm_not_P' (hfi_SP' ▸ mem_falseIndices_iff.mpr ⟨hqm_S_lt, hval⟩))
      · rfl
    have hq0_lt : q₀ + 1 < K + W := by
      rw [length_interleaveListsOfLen, hdiv] at hqm_S_lt
      have : r * (q₀ + 1) < r * (K + W) := by linarith [j.2]
      exact (Nat.mul_lt_mul_left hr).mp this
    have hseq_q0 : (doublyPaddedBoundarySeq (lam₀ j) K W)[q₀]'(hlen₀ j ▸ hq0_lt_KW) = false := by
      have hg := getElem_interleaveListsOfLen hr (fun j' ↦ doublyPaddedBoundarySeq (lam₀ j') K W)
        hq0_lt_KW j
      rw [List.getD_eq_getElem _ _ (hlen₀ j ▸ hq0_lt_KW)] at hg
      have hSq : S[r * q₀ + j.1]'(by
          rw [length_interleaveListsOfLen]; nlinarith [j.2]) = false := by
        simpa only [hdiv] using hq_S_f
      exact hg.symm.trans hSq
    have hseq_q01 : (doublyPaddedBoundarySeq (lam₀ j) K W)[q₀ + 1]'(hlen₀ j ▸ hq0_lt) = true := by
      have hg := getElem_interleaveListsOfLen hr (fun j' ↦ doublyPaddedBoundarySeq (lam₀ j') K W)
        hq0_lt j
      rw [List.getD_eq_getElem _ _ (hlen₀ j ▸ hq0_lt)] at hg
      have heq : q + r * 1 = r * (q₀ + 1) + j.1 := by linarith [hdiv]
      have hSqm : S[r * (q₀ + 1) + j.1]'(by
          rw [length_interleaveListsOfLen]; nlinarith [j.2]) = true := by
        simpa only [heq] using hqm_S_t
      exact hg.symm.trans hSqm
    obtain ⟨nu, hnu_K, _, hstep_rev⟩ :=
      exists_peelingStep_of_doublyPadded_swap (hK₀ j) (hW₀ j) hq0_lt hseq_q0 hseq_q01
    have hK' : ∀ j', (Function.update lam₀ j nu j').colLen 0 ≤ K := by
      intro j'; rcases eq_or_ne j' j with rfl | h
      · simp [hnu_K]
      · rw [Function.update_of_ne h]; exact hK₀ j'
    let lam' := Function.update lam₀ j nu
    have hupd_back : Function.update lam' j (lam₀ j) = lam₀ := by
      funext j'; rcases eq_or_ne j' j with rfl | h
      · simp [lam']
      · simp [lam', Function.update_of_ne h]
    have hstep_rev' : IsPaddedBoundaryPeelingStep (lam' j) (lam₀ j) K 1 q₀ := by
      simpa [lam'] using hstep_rev
    have hfwd_rev := isPaddedBoundaryPeelingStep_phiQuotient hr lam' hK' hstep_rev'
    rw [hupd_back, ← hdiv] at hfwd_rev
    rcases hfwd_rev with ⟨hK_lam', _, hq_l, hqm_l, hsq_l, hsqm_l, hphi0_l⟩
    let Q := paddedBoundarySeq (phiQuotient lam') (r * K)
    let Q' := (Q.set q false).set (q + r * 1) true
    have hQ'_cnt : Q'.count false = r * K := by
      rw [count_false_swap (by omega) hq_l hqm_l hsq_l hsqm_l, count_false_paddedBoundarySeq]
    have hfi_Q'P' : falseIndices Q' = falseIndices P' := by
      have h1 := falseIndices_paddedBoundarySeq_ofBoundarySeq Q'
      have h2 := falseIndices_paddedBoundarySeq_ofBoundarySeq P'
      have hQP : ofBoundarySeq Q' = ofBoundarySeq P' := hphi0_l.symm.trans hphi0
      rw [hQP, hQ'_cnt] at h1
      simp only [hP'_cnt] at h2
      exact h1.symm.trans h2
    refine ⟨lam', ?_⟩
    rw [← ofBoundarySeq_paddedBoundarySeq hK_lam', ← ofBoundarySeq_paddedBoundarySeq hK_mu]
    refine ofBoundarySeq_eq_of_falseIndices_eq ?_
    refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_falseIndices _) (pairwise_lt_falseIndices _)
      fun x ↦ ?_
    have hQ_iff : x ∈ falseIndices Q' ↔ x = q ∨ (x ∈ falseIndices Q ∧ x ≠ q + r * 1) :=
      mem_falseIndices_swap_iff (by omega) hq_l hqm_l hsq_l
    have hP_iff : x ∈ falseIndices P' ↔ x = q ∨ (x ∈ falseIndices P ∧ x ≠ q + r * 1) :=
      mem_falseIndices_swap_iff (by omega) hq hqm hsq
    rw [hfi_Q'P'] at hQ_iff
    constructor
    · intro hxQ
      have hxq : x ≠ q := by
        rintro rfl; cases hsq_l.symm.trans (mem_falseIndices_iff.mp hxQ).2
      by_cases hxp : x = q + r * 1
      · subst hxp; exact mem_falseIndices_iff.mpr ⟨hqm, hsqm⟩
      · have h1 : x ∈ falseIndices P' := hQ_iff.mpr (Or.inr ⟨hxQ, hxp⟩)
        exact ((hP_iff.mp h1).resolve_left hxq).1
    · intro hxP
      have hxq : x ≠ q := by
        rintro rfl; cases hsq.symm.trans (mem_falseIndices_iff.mp hxP).2
      by_cases hxp : x = q + r * 1
      · subst hxp; exact mem_falseIndices_iff.mpr ⟨hqm_l, hsqm_l⟩
      · have h1 : x ∈ falseIndices P' := hP_iff.mpr (Or.inr ⟨hxP, hxp⟩)
        exact ((hQ_iff.mp h1).resolve_left hxq).1

/-- For `0 < r`, a Young diagram has empty $r$-core if and only if it lies in the
image of the $r$-quotient map $\varphi_r$. -/
theorem isRimHookTileable_iff_exists_phiQuotient {r : ℕ} (hr : 0 < r) {mu : YoungDiagram} :
    IsRimHookTileable r mu ↔ ∃ lam : MultiPartition r, phiQuotient lam = mu :=
  ⟨exists_phiQuotient_of_isRimHookTileable hr,
    fun ⟨lam, hlam⟩ ↦ hlam ▸ isRimHookTileable_phiQuotient hr lam⟩

/-- Concrete verification of the r = 3 quotient benchmark: for $r = 3$,
$\varphi_3((4, 3), (2), (1, 1)) = (10, 6, 6, 6, 4, 1)$ of size $33$. -/
theorem example_phiQuotient_r3 :
    let d43 := ofBoundarySeq [true, true, true, false, true, false]
    let d20 := ofBoundarySeq [true, true, false]
    let d11 := ofBoundarySeq [true, false, false]
    let target := ofBoundarySeq
      [true, false, true, true, true, false, true, true, false, false, false, true, true, true,
        true, false]
    phiQuotient ![d43, d20, d11] = target ∧ target.card = 33 := by
  intro d43 d20 d11 target
  have hcol43 : d43.colLen 0 = 2 := by
    have h1 : d43.colLen 0 ≤ 2 := colLen_zero_ofBoundarySeq_le _
    have h2 : 1 < d43.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide))
    omega
  have hcol20 : d20.colLen 0 = 1 := by
    have h1 : d20.colLen 0 ≤ 1 := colLen_zero_ofBoundarySeq_le _
    have h2 : 0 < d20.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide))
    omega
  have hcol11 : d11.colLen 0 = 2 := by
    have h1 : d11.colLen 0 ≤ 2 := colLen_zero_ofBoundarySeq_le _
    have h2 : 1 < d11.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [rowLen_ofBoundarySeq_eq (by decide)]; decide))
    omega
  have hK : ∀ j : Fin 3, (![d43, d20, d11] j).colLen 0 ≤ 2 := by
    intro j; fin_cases j <;> simp [hcol43, hcol20, hcol11]
  have hW : ∀ j : Fin 3, (![d43, d20, d11] j).rowLen 0 ≤ 4 := by
    intro j; fin_cases j
    · dsimp [d43]; rw [rowLen_ofBoundarySeq_eq (by decide)]; decide
    · dsimp [d20]; rw [rowLen_ofBoundarySeq_eq (by decide)]; decide
    · dsimp [d11]; rw [rowLen_ofBoundarySeq_eq (by decide)]; decide
  have hb43 : paddedBoundarySeq d43 2 = [true, true, true, false, true, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by omega), hcol43,
      boundarySeq_ofBoundarySeq]; decide
  have hb20 : paddedBoundarySeq d20 2 = [false, true, true, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by omega), hcol20,
      boundarySeq_ofBoundarySeq]; decide
  have hb11 : paddedBoundarySeq d11 2 = [true, false, false] := by
    rw [paddedBoundarySeq_eq_replicate_append_boundarySeq (by omega), hcol11,
      boundarySeq_ofBoundarySeq]; decide
  have hphi : phiQuotient ![d43, d20, d11] = target := by
    rw [phiQuotient_eq_phiQuotientPadded _ hK hW, phiQuotientPadded]
    refine ofBoundarySeq_eq_of_falseIndices_eq ?_
    have hseqs : (fun j : Fin 3 ↦ doublyPaddedBoundarySeq (![d43, d20, d11] j) 2 4) =
        ![[true, true, true, false, true, false],
          [false, true, true, false, true, true],
          [true, false, false, true, true, true]] := by
      funext j; fin_cases j
      · dsimp [doublyPaddedBoundarySeq, d43]
        rw [hb43, rowLen_ofBoundarySeq_eq (by decide)]; decide
      · dsimp [doublyPaddedBoundarySeq, d20]
        rw [hb20, rowLen_ofBoundarySeq_eq (by decide)]; decide
      · dsimp [doublyPaddedBoundarySeq, d11]
        rw [hb11, rowLen_ofBoundarySeq_eq (by decide)]; decide
    rw [hseqs]; decide
  have hc43 : d43.card = 7 := by
    have b0 : d43.betaNumber 2 0 = 5 :=
      (betaNumber_ofBoundarySeq (s := [true, true, true, false, true, false]) (i := 0)
        (by decide)).trans (by decide)
    have b1 : d43.betaNumber 2 1 = 3 :=
      (betaNumber_ofBoundarySeq (s := [true, true, true, false, true, false]) (i := 1)
        (by decide)).trans (by decide)
    have hs := d43.sum_betaNumber
      (colLen_zero_ofBoundarySeq_le [true, true, true, false, true, false])
    have hcnt : [true, true, true, false, true, false].count false = 2 := by decide
    rw [hcnt, Fin.sum_univ_two, Fin.sum_univ_two] at hs
    simp only [Fin.val_zero, Fin.val_one, b0, b1] at hs
    omega
  have hc20 : d20.card = 2 := by
    have b0 : d20.betaNumber 1 0 = 2 :=
      (betaNumber_ofBoundarySeq (s := [true, true, false]) (i := 0) (by decide)).trans (by decide)
    have hs := d20.sum_betaNumber (colLen_zero_ofBoundarySeq_le [true, true, false])
    have hcnt : [true, true, false].count false = 1 := by decide
    rw [hcnt, Fin.sum_univ_one, Fin.sum_univ_one] at hs
    simp only [Fin.val_zero, b0] at hs
    omega
  have hc11 : d11.card = 2 := by
    have b0 : d11.betaNumber 2 0 = 2 :=
      (betaNumber_ofBoundarySeq (s := [true, false, false]) (i := 0) (by decide)).trans (by decide)
    have b1 : d11.betaNumber 2 1 = 1 :=
      (betaNumber_ofBoundarySeq (s := [true, false, false]) (i := 1) (by decide)).trans (by decide)
    have hs := d11.sum_betaNumber (colLen_zero_ofBoundarySeq_le [true, false, false])
    have hcnt : [true, false, false].count false = 2 := by decide
    rw [hcnt, Fin.sum_univ_two, Fin.sum_univ_two] at hs
    simp only [Fin.val_zero, Fin.val_one, b0, b1] at hs
    omega
  refine ⟨hphi, ?_⟩
  rw [← hphi, card_phiQuotient]
  simp [MultiPartition.size_def, Fin.sum_univ_three, hc43, hc20, hc11]

end Papers.arxiv_2107_11899
