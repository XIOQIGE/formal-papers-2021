module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Raja, Sumukha Bharadwaj G V, "On the
   Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits", arXiv:2109.10094,
   https://arxiv.org/abs/2109.10094. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10094.Transformations
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Support

/-!
# Principal Submatrix Restriction with Constant Folding

This module formalizes principal submatrix variable restrictions on regular set-multilinear
arithmetic circuits (`arXiv:2109.10094`, Sections 3–4):

* **Principal submatrix projection (`submatrixSubst`)**: Given `A : Finset (Fin n)`, maps
  `x_{i, j}` (`i, j ∈ A`) to the `|A| × |A|` matrix variables via the order isomorphism
  `A.orderIsoOfFin rfl`, sets off-`A` diagonal entries `x_{j, j}` (`j ∉ A`) to `1`, and sets all
  remaining entries to `0`. This projects `DET_n` to `DET_{|A|}` (`projection_submatrixSubst_det`)
  and `PERM_n` to `PERM_{|A|}` (`projection_submatrixSubst_permanent`).
* **Induced ordering permutation (`inducedPerm`)**: Records the relative order in which elements
  of `A` appear in `(σ 0, ..., σ (n - 1))`; whenever `σ` is strictly increasing on
  `activePositions σ A`, `inducedPerm σ A = 1`.
* **Constant-folding restriction (`restrictRegularCircuit`)**: Restricts any regular
  set-multilinear circuit `C` to a nonempty subset `A` while never increasing `size` or
  `innerSize`, yielding `none` (exact zero) or `some C'` w.r.t. `inducedPerm C.perm A`.
* **Degree restriction for `DET` and `PERM` (`restrict_regular_det`, `restrict_regular_perm`)**:
  Restricts a regular circuit w.r.t. `1 ∈ S_d` computing `DET_d` (or `PERM_d`) to any smaller
  degree `d₀ ≤ d`.

## Main definitions

* `Papers.arxiv_2109_10094.submatrixSubst`: principal submatrix projection substitution.
* `Papers.arxiv_2109_10094.activePositions`: positions in `σ` mapping into `A`.
* `Papers.arxiv_2109_10094.inducedPerm`: permutation induced by `σ` on `A`.
* `Papers.arxiv_2109_10094.RegInterval.restrict`: interval restriction to active positions.

## Main results

* `Papers.arxiv_2109_10094.projection_submatrixSubst_det`,
  `Papers.arxiv_2109_10094.projection_submatrixSubst_permanent`: determinant and permanent
  behavior under principal submatrix restriction.
* `Papers.arxiv_2109_10094.inducedPerm_eq_one_of_strictMonoOn`: monotone restriction yields `1`.
* `Papers.arxiv_2109_10094.restrictRegularCircuit`: constant-folding circuit restriction.
* `Papers.arxiv_2109_10094.restrict_regular_det`,
  `Papers.arxiv_2109_10094.restrict_regular_perm`: degree restriction for `DET` and `PERM`.
-/

public section

namespace Papers.arxiv_2109_10094

open Cslib.Circuits Cslib.Circuits.Arithmetic

section Restriction

variable {K : Type*}

/-- The principal submatrix variable substitution for `A : Finset (Fin n)`:
variables `x_{i, j}` with `i, j ∈ A` are renamed to the `|A| × |A|` matrix variables via the
order-preserving bijection `Fin A.card ≃o A`; diagonal entries `x_{j, j}` with `j ∉ A` are set
to `1`; all other entries are set to `0`. -/
def submatrixSubst (K : Type*) [Zero K] [One K] {n : ℕ} (A : Finset (Fin n))
    (k : Fin (n * n)) : Fin (A.card * A.card) ⊕ K :=
  let rc := finProdFinEquiv.symm k
  if hi : rc.1 ∈ A then
    if hj : rc.2 ∈ A then
      let e := A.orderIsoOfFin rfl
      Sum.inl (finProdFinEquiv (e.symm ⟨rc.1, hi⟩, e.symm ⟨rc.2, hj⟩))
    else Sum.inr 0
  else if rc.1 = rc.2 then Sum.inr 1
  else Sum.inr 0

/-- Restricting the generic `n × n` determinant via `submatrixSubst K A` yields the generic
`|A| × |A|` determinant. -/
theorem projection_submatrixSubst_det [CommRing K] {n : ℕ} (A : Finset (Fin n)) :
    projection (submatrixSubst K A) (genericMatrix K n).det =
      (genericMatrix K A.card).det := by
  classical
  let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (A.card * A.card)) K) :=
    (projection (submatrixSubst K A)).mapMatrix (genericMatrix K n)
  have hM : ∀ i j : Fin n, M i j =
      if hi : i ∈ A then
        if hj : j ∈ A then
          MvPolynomial.X (finProdFinEquiv (e.symm ⟨i, hi⟩, e.symm ⟨j, hj⟩))
        else 0
      else if i = j then 1 else 0 := by
    intro i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
      projection_X, submatrixSubst, Equiv.symm_apply_apply]
    split_ifs <;> simp [e]
  rw [AlgHom.map_det, ← Matrix.det_transpose, Matrix.det_apply, det_genericMatrix_eq_sum]
  let liftPerm : Equiv.Perm (Fin A.card) → Equiv.Perm (Fin n) := fun π ↦
    Equiv.Perm.ofSubtype (e.toEquiv.permCongr π)
  have hlift_inj : Function.Injective liftPerm := fun _ _ h ↦
    e.toEquiv.permCongr.injective (Equiv.Perm.ofSubtype_injective h)
  have hlift_sign : ∀ π : Equiv.Perm (Fin A.card),
      Equiv.Perm.sign (liftPerm π) = Equiv.Perm.sign π := fun π ↦ by
    rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
  have hlift_mem : ∀ (π : Equiv.Perm (Fin A.card)) (i : Fin n) (hi : i ∈ A),
      liftPerm π i = (e (π (e.symm ⟨i, hi⟩)) : Fin n) := fun π i hi ↦ by
    simp [liftPerm, Equiv.Perm.ofSubtype_apply_of_mem _ hi]
  have hlift_notMem : ∀ (π : Equiv.Perm (Fin A.card)) (i : Fin n), i ∉ A →
      liftPerm π i = i := fun π i hi ↦
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftPerm))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hlift_sign]
    congr 1
    change ∏ i : Fin n, M i (liftPerm π i) = _
    have hsplit : ∏ i : Fin n, M i (liftPerm π i) =
        (∏ i ∈ A, M i (liftPerm π i)) * (∏ i ∈ Aᶜ, M i (liftPerm π i)) :=
      (Finset.prod_mul_prod_compl A (fun i ↦ M i (liftPerm π i))).symm
    have hcompl : ∏ i ∈ Aᶜ, M i (liftPerm π i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hnot : i ∉ A := Finset.mem_compl.mp hi
      rw [hM, dite_eq_right hnot, hlift_notMem π i hnot, ite_eq_left rfl]
    rw [hsplit, hcompl, mul_one, ← Finset.prod_coe_sort A]
    refine Fintype.prod_equiv e.toEquiv.symm _ _ fun i ↦ ?_
    rw [hM, dite_eq_left i.2, hlift_mem π i.1 i.2, dite_eq_left (e (π (e.symm i))).2]
    simp
  · intro σ _ hnot
    have hex : ∃ i : Fin n, (i ∉ A ∧ σ i ≠ i) ∨ (i ∈ A ∧ σ i ∉ A) := by
      by_contra hall
      push Not at hall
      have hfix : ∀ i : Fin n, i ∉ A → σ i = i := fun i hi ↦ (hall i).1 hi
      have hmap_in : ∀ i : Fin n, i ∈ A → σ i ∈ A := fun i hi ↦ (hall i).2 hi
      have hmap_iff : ∀ i : Fin n, σ i ∈ A ↔ i ∈ A := by
        intro i
        refine ⟨fun hsi ↦ ?_, hmap_in i⟩
        by_contra hni
        rw [hfix i hni] at hsi
        exact hni hsi
      let σA : Equiv.Perm A := Equiv.Perm.subtypePerm σ hmap_iff
      let π : Equiv.Perm (Fin A.card) := e.toEquiv.symm.permCongr σA
      apply hnot
      refine Finset.mem_image.mpr ⟨π, Finset.mem_univ π, Equiv.ext fun i ↦ ?_⟩
      by_cases hi : i ∈ A
      · rw [hlift_mem π i hi]
        simp [π, σA]
      · rw [hlift_notMem π i hi, hfix i hi]
    obtain ⟨i, ⟨hi, hne⟩ | ⟨hi, hsi⟩⟩ := hex
    · have hzero : M i (σ i) = 0 := by
        rw [hM, dite_eq_right hi, ite_eq_right (Ne.symm hne)]
      have hprod0 : (∏ k : Fin n, M.transpose (σ k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hprod0, smul_zero]
    · have hzero : M i (σ i) = 0 := by
        rw [hM, dite_eq_left hi, dite_eq_right hsi]
      have hprod0 : (∏ k : Fin n, M.transpose (σ k) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hprod0, smul_zero]

/-- Restricting the generic `n × n` permanent via `submatrixSubst K A` yields the generic
`|A| × |A|` permanent. -/
theorem projection_submatrixSubst_permanent [CommSemiring K] {n : ℕ} (A : Finset (Fin n)) :
    projection (submatrixSubst K A) (genericMatrix K n).permanent =
      (genericMatrix K A.card).permanent := by
  classical
  let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (A.card * A.card)) K) :=
    (genericMatrix K n).map (projection (submatrixSubst K A))
  have hM : ∀ i j : Fin n, M i j =
      if hi : i ∈ A then
        if hj : j ∈ A then
          MvPolynomial.X (finProdFinEquiv (e.symm ⟨i, hi⟩, e.symm ⟨j, hj⟩))
        else 0
      else if i = j then 1 else 0 := by
    intro i j
    simp only [M, Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X, submatrixSubst,
      Equiv.symm_apply_apply]
    split_ifs <;> simp [e]
  rw [permanent_genericMatrix_eq_sum, permanent_genericMatrix_eq_sum, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      projection (submatrixSubst K A)
        (∏ i : Fin n, MvPolynomial.X (finProdFinEquiv (i, σ i))) =
      ∏ i : Fin n, M i (σ i) := by
    intro σ
    rw [map_prod]
    rfl
  simp_rw [hterm]
  let liftPerm : Equiv.Perm (Fin A.card) → Equiv.Perm (Fin n) := fun π ↦
    Equiv.Perm.ofSubtype (e.toEquiv.permCongr π)
  have hlift_inj : Function.Injective liftPerm := fun _ _ h ↦
    e.toEquiv.permCongr.injective (Equiv.Perm.ofSubtype_injective h)
  have hlift_mem : ∀ (π : Equiv.Perm (Fin A.card)) (i : Fin n) (hi : i ∈ A),
      liftPerm π i = (e (π (e.symm ⟨i, hi⟩)) : Fin n) := fun π i hi ↦ by
    simp [liftPerm, Equiv.Perm.ofSubtype_apply_of_mem _ hi]
  have hlift_notMem : ∀ (π : Equiv.Perm (Fin A.card)) (i : Fin n), i ∉ A →
      liftPerm π i = i := fun π i hi ↦
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftPerm))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hsplit : ∏ i : Fin n, M i (liftPerm π i) =
        (∏ i ∈ A, M i (liftPerm π i)) * (∏ i ∈ Aᶜ, M i (liftPerm π i)) :=
      (Finset.prod_mul_prod_compl A (fun i ↦ M i (liftPerm π i))).symm
    have hcompl : ∏ i ∈ Aᶜ, M i (liftPerm π i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hnot : i ∉ A := Finset.mem_compl.mp hi
      rw [hM, dite_eq_right hnot, hlift_notMem π i hnot, ite_eq_left rfl]
    rw [hsplit, hcompl, mul_one, ← Finset.prod_coe_sort A]
    refine Fintype.prod_equiv e.toEquiv.symm _ _ fun i ↦ ?_
    rw [hM, dite_eq_left i.2, hlift_mem π i.1 i.2, dite_eq_left (e (π (e.symm i))).2]
    simp
  · intro σ _ hnot
    have hex : ∃ i : Fin n, (i ∉ A ∧ σ i ≠ i) ∨ (i ∈ A ∧ σ i ∉ A) := by
      by_contra hall
      push Not at hall
      have hfix : ∀ i : Fin n, i ∉ A → σ i = i := fun i hi ↦ (hall i).1 hi
      have hmap_in : ∀ i : Fin n, i ∈ A → σ i ∈ A := fun i hi ↦ (hall i).2 hi
      have hmap_iff : ∀ i : Fin n, σ i ∈ A ↔ i ∈ A := by
        intro i
        refine ⟨fun hsi ↦ ?_, hmap_in i⟩
        by_contra hni
        rw [hfix i hni] at hsi
        exact hni hsi
      let σA : Equiv.Perm A := Equiv.Perm.subtypePerm σ hmap_iff
      let π : Equiv.Perm (Fin A.card) := e.toEquiv.symm.permCongr σA
      apply hnot
      refine Finset.mem_image.mpr ⟨π, Finset.mem_univ π, Equiv.ext fun i ↦ ?_⟩
      by_cases hi : i ∈ A
      · rw [hlift_mem π i hi]
        simp [π, σA]
      · rw [hlift_notMem π i hi, hfix i hi]
    obtain ⟨i, ⟨hi, hne⟩ | ⟨hi, hsi⟩⟩ := hex
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hM, dite_eq_right hi, ite_eq_right (Ne.symm hne)]
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hM, dite_eq_left hi, dite_eq_right hsi]

/-- The set of positions in `σ` whose image belongs to `A`. -/
def activePositions {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n ↦ σ p ∈ A

/-- Membership characterization of `activePositions`. -/
@[simp] theorem mem_activePositions {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    {p : Fin n} : p ∈ activePositions σ A ↔ σ p ∈ A := by
  simp [activePositions]

/-- `activePositions σ A` has the same cardinality as `A`. -/
theorem card_activePositions {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (activePositions σ A).card = A.card := by
  refine Finset.card_bij (fun p _ ↦ σ p) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    (fun _ _ _ _ h ↦ σ.injective h) fun a ha ↦ ?_
  exact ⟨σ.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩,
    σ.apply_symm_apply a⟩

/-- The permutation in `S_{|A|}` recording the relative order in which the elements of `A` appear
in the `σ`-ordering `(σ 0, ..., σ (n - 1))`. -/
def inducedPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    Equiv.Perm (Fin A.card) :=
  let eP := (activePositions σ A).orderIsoOfFin (card_activePositions σ A)
  let eA := A.orderIsoOfFin rfl
  let mid : activePositions σ A ≃ A :=
    Equiv.subtypeEquiv σ fun p ↦ by simp [activePositions]
  (eP.toEquiv.trans mid).trans eA.toEquiv.symm

/-- Characterizing equation of `inducedPerm σ A`: the `q`-th active position in `σ` maps to the
`(inducedPerm σ A q)`-th element of `A`. -/
theorem orderIso_inducedPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (q : Fin A.card) :
    (A.orderIsoOfFin rfl (inducedPerm σ A q) : Fin n) =
      σ ((activePositions σ A).orderIsoOfFin (card_activePositions σ A) q : Fin n) := by
  simp [inducedPerm]

/-- If `σ` is strictly increasing on `activePositions σ A`, then `inducedPerm σ A = 1`. -/
theorem inducedPerm_eq_one_of_strictMonoOn {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (hmono : StrictMonoOn σ (activePositions σ A : Set (Fin n))) :
    inducedPerm σ A = 1 := by
  let eP := (activePositions σ A).orderIsoOfFin (card_activePositions σ A)
  let eA := A.orderIsoOfFin rfl
  let mid : activePositions σ A ≃ A := Equiv.subtypeEquiv σ fun p ↦ by simp [activePositions]
  let fEquiv : Fin A.card ≃ A := eP.toEquiv.trans mid
  have hfStrict : StrictMono fEquiv := fun q₁ q₂ hq ↦
    hmono (eP q₁).2 (eP q₂).2 (eP.strictMono hq)
  let f : Fin A.card ≃o A := ⟨fEquiv, fun {_ _} ↦ hfStrict.le_iff_le⟩
  have heq : f = eA := Subsingleton.elim f eA
  ext q
  have hval : (eA (inducedPerm σ A q) : Fin n) = (eA q : Fin n) := by
    rw [orderIso_inducedPerm, ← heq]
    rfl
  exact congrArg Fin.val (eA.injective (Subtype.ext hval))

/-- The induced permutation of the identity permutation on any subset `A` is the identity. -/
theorem inducedPerm_one {n : ℕ} (A : Finset (Fin n)) :
    inducedPerm (1 : Equiv.Perm (Fin n)) A = 1 :=
  inducedPerm_eq_one_of_strictMonoOn 1 A fun _ _ _ _ h ↦ h

/-- Restrict a contiguous interval in `{0, ..., n - 1}` to the active positions of `A` under `σ`. -/
def RegInterval.restrict {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    RegInterval n → RegInterval A.card
  | .empty => .empty
  | .range lo hi _ _ =>
      let P := activePositions σ A
      let lo' := (P.filter fun p : Fin n ↦ p.val < lo).card
      let hi' := (P.filter fun p : Fin n ↦ p.val < hi).card
      if h : lo' < hi' then
        .range lo' hi' h ((Finset.card_filter_le _ _).trans_eq (card_activePositions σ A))
      else .empty

@[simp] theorem RegInterval.restrict_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (RegInterval.empty : RegInterval n).restrict σ A = .empty := by
  rfl

private theorem card_filter_lt_orderIso {n m : ℕ} (P : Finset (Fin n)) (hP : P.card = m)
    (q : Fin m) :
    (P.filter fun p : Fin n ↦ p.val < (P.orderIsoOfFin hP q : Fin n).val).card = q.val := by
  let eP := P.orderIsoOfFin hP
  have hbij : (P.filter fun p : Fin n ↦ p.val < (eP q : Fin n).val).card =
      (Finset.univ.filter fun j : Fin m ↦ j < q).card := by
    refine Finset.card_bij (fun p hp ↦ eP.symm ⟨p, (Finset.mem_filter.mp hp).1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : (⟨p, (Finset.mem_filter.mp hp).1⟩ : P) < eP q := (Finset.mem_filter.mp hp).2
      exact (OrderIso.lt_iff_lt eP).mp (by simpa using hlt)
    · intro p₁ hp₁ p₂ hp₂ h
      exact congrArg Subtype.val (eP.symm.injective h)
    · intro j hj
      have hjq : j < q := (Finset.mem_filter.mp hj).2
      refine ⟨(eP j : Fin n), Finset.mem_filter.mpr ⟨(eP j).2, eP.strictMono hjq⟩, ?_⟩
      simp
  rw [hbij]
  have hset : (Finset.univ.filter fun j : Fin m ↦ j < q) = Finset.Iio q := by
    ext j; simp
  rw [hset, Fin.card_Iio]

private theorem card_filter_lt_succ_orderIso {n m : ℕ} (P : Finset (Fin n)) (hP : P.card = m)
    (q : Fin m) :
    (P.filter fun p : Fin n ↦ p.val < (P.orderIsoOfFin hP q : Fin n).val + 1).card = q.val + 1 := by
  let eP := P.orderIsoOfFin hP
  have hset : (P.filter fun p : Fin n ↦ p.val < (eP q : Fin n).val + 1) =
      insert (eP q : Fin n) (P.filter fun p : Fin n ↦ p.val < (eP q : Fin n).val) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hlt⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
      · exact Or.inr ⟨hp, hlt'⟩
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | ⟨hp, hlt⟩)
      · exact ⟨(eP q).2, Nat.lt_succ_self _⟩
      · exact ⟨hp, Nat.lt_succ_of_lt hlt⟩
  have hnot : (eP q : Fin n) ∉ P.filter fun p : Fin n ↦ p.val < (eP q : Fin n).val := by
    simp
  rw [hset, Finset.card_insert_of_notMem hnot, card_filter_lt_orderIso]

private theorem RegInterval.restrict_singleton_mem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∈ A) :
    (RegInterval.singleton (σ.symm i)).restrict σ A =
      RegInterval.singleton ((inducedPerm σ A).symm ((A.orderIsoOfFin rfl).symm ⟨i, hi⟩)) := by
  let P := activePositions σ A
  have hp_mem : σ.symm i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩
  let eP := P.orderIsoOfFin (card_activePositions σ A)
  let q : Fin A.card := eP.symm ⟨σ.symm i, hp_mem⟩
  have hq_eq : (eP q : Fin n) = σ.symm i := congrArg Subtype.val (eP.apply_symm_apply _)
  have hind : (inducedPerm σ A).symm ((A.orderIsoOfFin rfl).symm ⟨i, hi⟩) = q := by
    apply (inducedPerm σ A).injective
    rw [Equiv.apply_symm_apply]
    apply (A.orderIsoOfFin rfl).injective
    apply Subtype.ext
    rw [orderIso_inducedPerm, hq_eq, Equiv.apply_symm_apply]
    simp
  rw [hind, RegInterval.singleton_eq, RegInterval.restrict]
  have hlo : (P.filter fun p : Fin n ↦ p.val < (σ.symm i).val).card = q.val := by
    rw [← hq_eq]
    exact card_filter_lt_orderIso P (card_activePositions σ A) q
  have hhi : (P.filter fun p : Fin n ↦ p.val < (σ.symm i).val + 1).card = q.val + 1 := by
    rw [← hq_eq]
    exact card_filter_lt_succ_orderIso P (card_activePositions σ A) q
  rw [dite_eq_left (by change (P.filter _).card < (P.filter _).card; rw [hlo, hhi]; omega)]
  rw [RegInterval.singleton_eq]
  congr 1

private theorem RegInterval.restrict_singleton_notMem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) :
    (RegInterval.singleton (σ.symm i)).restrict σ A = .empty := by
  let P := activePositions σ A
  have hp_not : σ.symm i ∉ P := fun h ↦ hi (by simpa [P, activePositions] using h)
  rw [RegInterval.singleton_eq, RegInterval.restrict]
  have heq : (P.filter fun p : Fin n ↦ p.val < (σ.symm i).val) =
      (P.filter fun p : Fin n ↦ p.val < (σ.symm i).val + 1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hlt⟩
      exact ⟨hp, Nat.lt_succ_of_lt hlt⟩
    · rintro ⟨hp, hlt⟩
      refine ⟨hp, ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | hpeq
      · exact hlt'
      · exact absurd (Fin.ext hpeq ▸ hp) hp_not
  rw [dite_eq_right
    (by change ¬((P.filter _).card < (P.filter _).card); rw [heq]; exact lt_irrefl _)]

private theorem RegInterval.full_eq_empty_of_eq_zero {m : ℕ} (hm : m = 0) :
    RegInterval.full m = .empty := by
  subst hm
  exact RegInterval.full_zero

private theorem RegInterval.restrict_full {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (RegInterval.full n).restrict σ A = RegInterval.full A.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : A.card = 0 := by
      have hle : A.card ≤ 0 := (Finset.card_le_univ A).trans_eq (Fintype.card_fin 0)
      omega
    rw [RegInterval.full_zero, RegInterval.full_eq_empty_of_eq_zero hA0, RegInterval.restrict_empty]
  · rw [RegInterval.full_of_pos hn, RegInterval.restrict]
    have h0 : ((activePositions σ A).filter fun p : Fin n ↦ p.val < 0).card = 0 := by simp
    have hn' : ((activePositions σ A).filter fun p : Fin n ↦ p.val < n).card = A.card := by
      have hset : ((activePositions σ A).filter fun p : Fin n ↦ p.val < n) =
          activePositions σ A := by
        ext p; simp
      rw [hset, card_activePositions]
    rcases Nat.eq_zero_or_pos A.card with hA0 | hA
    · rw [dite_eq_right (by rw [h0, hn', hA0]; omega), RegInterval.full_eq_empty_of_eq_zero hA0]
    · rw [dite_eq_left (by rw [h0, hn']; exact hA), RegInterval.full_of_pos hA]
      congr 1

private theorem RegInterval.restrict_append? {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    {I₁ I₂ I : RegInterval n} (h : I₁.append? I₂ = some I) :
    (I₁.restrict σ A).append? (I₂.restrict σ A) = some (I.restrict σ A) := by
  cases I₁ with
  | empty =>
    simp only [RegInterval.append?_empty_left, Option.some.injEq] at h
    subst h
    simp
  | range a b hab hb =>
    cases I₂ with
    | empty =>
      simp only [RegInterval.append?_empty_right, Option.some.injEq] at h
      subst h
      simp
    | range c e hce he =>
      rw [RegInterval.append?_range] at h
      split_ifs at h with hbc
      · obtain rfl := Option.some.inj h
        subst hbc
        dsimp only [RegInterval.restrict]
        set a' := ((activePositions σ A).filter fun p : Fin n ↦ p.val < a).card
        set b' := ((activePositions σ A).filter fun p : Fin n ↦ p.val < b).card
        set e' := ((activePositions σ A).filter fun p : Fin n ↦ p.val < e).card
        have hab' : a' ≤ b' := Finset.card_le_card fun p hp ↦ by
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, lt_trans hp.2 hab⟩
        have hbe' : b' ≤ e' := Finset.card_le_card fun p hp ↦ by
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, lt_trans hp.2 hce⟩
        split_ifs with h1 h2 h3 <;> try omega
        · rw [RegInterval.append?_range, dite_eq_left rfl]
        · simp only [RegInterval.append?_empty_right, Option.some.injEq]
          congr 1; omega
        · simp only [RegInterval.append?_empty_left, Option.some.injEq]
          congr 1; omega
        · simp only [RegInterval.append?_empty_left]

/-- Constant-folded representation of a wire after restricting to `A : Finset (Fin n)`. -/
private inductive FoldedWire (K : Type*) (m g' : ℕ) : Type _
  | emptyConst (c : K) (w? : Option (Wire (m * m) g'))
  | nonemptyZero
  | nonemptyWire (w : Wire (m * m) g')

private def FoldedWire.castSucc {m g' : ℕ} : FoldedWire K m g' → FoldedWire K m (g' + 1)
  | .emptyConst c w? => .emptyConst c (Option.map Wire.castSucc w?)
  | .nonemptyZero => .nonemptyZero
  | .nonemptyWire w => .nonemptyWire w.castSucc

private def FoldedWire.Sound [CommSemiring K] {m g' : ℕ} (σ' : Equiv.Perm (Fin m))
    (p' : Program (arithSignature K) (m * m) g') (J : RegInterval m)
    (val : MvPolynomial (Fin (m * m)) K) : FoldedWire K m g' → Prop
  | .emptyConst c w? =>
      J = .empty ∧ val = MvPolynomial.C c ∧
      match w? with
      | none => c = 0 ∨ c = 1
      | some u =>
          wireInterval (rowBlock m) σ' p' u = some .empty ∧
          p'.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X u = MvPolynomial.C c
  | .nonemptyZero => J ≠ .empty ∧ val = 0
  | .nonemptyWire u =>
      J ≠ .empty ∧
      wireInterval (rowBlock m) σ' p' u = some J ∧
      p'.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X u = val

private theorem FoldedWire.Sound.castSucc [CommSemiring K] {m g' : ℕ} {σ' : Equiv.Perm (Fin m)}
    {p' : Program (arithSignature K) (m * m) g'} {line' : Line (arithSignature K) (m * m) g'}
    {J : RegInterval m} {val : MvPolynomial (Fin (m * m)) K} {fw : FoldedWire K m g'}
    (h : fw.Sound σ' p' J val) :
    fw.castSucc.Sound σ' (p'.gate line') J val := by
  cases fw with
  | emptyConst c w? =>
    rcases h with ⟨hJ, hval, hw⟩
    refine ⟨hJ, hval, ?_⟩
    cases w? with
    | none => exact hw
    | some u =>
      simpa only [Option.map_some, wireInterval_gate_castSucc, Program.trace_gate_castSucc] using hw
  | nonemptyZero => exact h
  | nonemptyWire u =>
    simpa only [FoldedWire.castSucc, FoldedWire.Sound, wireInterval_gate_castSucc,
      Program.trace_gate_castSucc] using h

/-- Constant-folding restriction of a regular program `p` to a subset `A : Finset (Fin n)`:
never increases `size` (`g' ≤ g`) or `innerSize` (`p'.innerGates.card ≤ p.innerGates.card`). -/
private theorem restrictRegularProgram [CommRing K] {n g : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (p : Program (arithSignature K) (n * n) g)
    (hp : IsRegularProgram (rowBlock n) σ p) :
    ∃ (g' : ℕ) (p' : Program (arithSignature K) (A.card * A.card) g')
      (fw : Wire (n * n) g → FoldedWire K A.card g'),
      g' ≤ g ∧
      p'.innerGates.card ≤ p.innerGates.card ∧
      IsRegularProgram (rowBlock A.card) (inducedPerm σ A) p' ∧
      ∀ (w : Wire (n * n) g) (I : RegInterval n),
        wireInterval (rowBlock n) σ p w = some I →
        (fw w).Sound (inducedPerm σ A) p' (I.restrict σ A)
          (projection (submatrixSubst K A)
            (p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w)) := by
  classical
  let σ' := inducedPerm σ A
  let m := A.card
  let eA := A.orderIsoOfFin rfl
  induction p with
  | empty =>
    let fw₀ : Wire (n * n) 0 → FoldedWire K m 0
      | .gate k => k.elim0
      | .input k =>
        let rc := finProdFinEquiv.symm k
        if hi : rc.1 ∈ A then
          if hj : rc.2 ∈ A then
            .nonemptyWire (.input (finProdFinEquiv (eA.symm ⟨rc.1, hi⟩, eA.symm ⟨rc.2, hj⟩)))
          else .nonemptyZero
        else if rc.1 = rc.2 then .emptyConst 1 none
        else .emptyConst 0 none
    refine ⟨0, .empty, fw₀, le_rfl, le_rfl, isRegularProgram_empty _ _, ?_⟩
    intro w I hI
    cases w with
    | gate k => exact k.elim0
    | input k =>
      simp only [wireInterval_input, Option.some.injEq] at hI
      subst hI
      have hrb : rowBlock n k = (finProdFinEquiv.symm k).1 := by
        conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
        exact rowBlock_finProdFinEquiv n _ _
      simp only [fw₀, Program.trace_input, projection_X, submatrixSubst, hrb]
      split_ifs with hi hj heq
      · refine ⟨?_, ?_, ?_⟩
        · rw [RegInterval.restrict_singleton_mem σ A hi, RegInterval.singleton_eq]
          simp
        · rw [RegInterval.restrict_singleton_mem σ A hi, wireInterval_input,
            rowBlock_finProdFinEquiv]
        · rfl
      · refine ⟨?_, by simp⟩
        rw [RegInterval.restrict_singleton_mem σ A hi, RegInterval.singleton_eq]
        simp
      · refine ⟨RegInterval.restrict_singleton_notMem σ A hi, by simp, Or.inr rfl⟩
      · refine ⟨RegInterval.restrict_singleton_notMem σ A hi, by simp, Or.inl rfl⟩
  | @gate g p line ih =>
    obtain ⟨hp_prev, hlast_some⟩ := isRegularProgram_gate_iff.mp hp
    obtain ⟨g', p', fw, hg', hin', hp'_reg, hfw⟩ := ih hp_prev
    let extSame (res : FoldedWire K m g')
        (hres : ∀ I, wireInterval (rowBlock n) σ (p.gate line) (.gate (Fin.last g)) = some I →
          res.Sound σ' p' (I.restrict σ A)
            (projection (submatrixSubst K A)
              ((p.gate line).trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
                (.gate (Fin.last g))))) :
        ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
          (fw'' : Wire (n * n) (g + 1) → FoldedWire K m g''),
          g'' ≤ g + 1 ∧ p''.innerGates.card ≤ (p.gate line).innerGates.card ∧
          IsRegularProgram (rowBlock m) σ' p'' ∧
          ∀ w I, wireInterval (rowBlock n) σ (p.gate line) w = some I →
            (fw'' w).Sound σ' p'' (I.restrict σ A)
              (projection (submatrixSubst K A)
                ((p.gate line).trace (arithInterpretationWith K MvPolynomial.C)
                  MvPolynomial.X w)) := by
      have hin_le : p'.innerGates.card ≤ (p.gate line).innerGates.card := by
        rcases line with ⟨op, wires⟩
        cases op with
        | const a =>
          have hw : wires = Fin.elim0 := funext fun i ↦ i.elim0
          subst hw
          rw [card_innerGates_gate_const]; exact hin'
        | add => rw [card_innerGates_gate_add]; omega
        | mul => rw [card_innerGates_gate_mul]; omega
      let fw'' : Wire (n * n) (g + 1) → FoldedWire K m g'
        | .input k => fw (.input k)
        | .gate j => Fin.lastCases res (fun j' ↦ fw (.gate j')) j
      have hfw''_cast (w : Wire (n * n) g) : fw'' w.castSucc = fw w := by
        cases w with
        | input k => rfl
        | gate j => exact Fin.lastCases_castSucc j
      have hfw''_last : fw'' (.gate (Fin.last g)) = res := Fin.lastCases_last
      refine ⟨g', p', fw'', by omega, hin_le, hp'_reg, ?_⟩
      intro w I hI
      induction w using Wire.lastCases with
      | castSucc w =>
        rw [wireInterval_gate_castSucc] at hI
        rw [Program.trace_gate_castSucc, hfw''_cast]
        exact hfw w I hI
      | last =>
        rw [hfw''_last]
        exact hres I hI
    let extGate (line' : Line (arithSignature K) (m * m) g')
        (hreg' : (regIntervalInterp K m line'.op
          (wireInterval (rowBlock m) σ' p' ∘ line'.wires)).isSome)
        (hin_step : (p'.gate line').innerGates.card ≤ (p.gate line).innerGates.card)
        (res : FoldedWire K m (g' + 1))
        (hres : ∀ I, wireInterval (rowBlock n) σ (p.gate line) (.gate (Fin.last g)) = some I →
          res.Sound σ' (p'.gate line') (I.restrict σ A)
            (projection (submatrixSubst K A)
              ((p.gate line).trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
                (.gate (Fin.last g))))) :
        ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
          (fw'' : Wire (n * n) (g + 1) → FoldedWire K m g''),
          g'' ≤ g + 1 ∧ p''.innerGates.card ≤ (p.gate line).innerGates.card ∧
          IsRegularProgram (rowBlock m) σ' p'' ∧
          ∀ w I, wireInterval (rowBlock n) σ (p.gate line) w = some I →
            (fw'' w).Sound σ' p'' (I.restrict σ A)
              (projection (submatrixSubst K A)
                ((p.gate line).trace (arithInterpretationWith K MvPolynomial.C)
                  MvPolynomial.X w)) := by
      let fw'' : Wire (n * n) (g + 1) → FoldedWire K m (g' + 1)
        | .input k => (fw (.input k)).castSucc
        | .gate j => Fin.lastCases res (fun j' ↦ (fw (.gate j')).castSucc) j
      have hfw''_cast (w : Wire (n * n) g) : fw'' w.castSucc = (fw w).castSucc := by
        cases w with
        | input k => rfl
        | gate j => exact Fin.lastCases_castSucc j
      have hfw''_last : fw'' (.gate (Fin.last g)) = res := Fin.lastCases_last
      refine ⟨g' + 1, p'.gate line', fw'', by omega, hin_step,
        isRegularProgram_gate_iff.mpr ⟨hp'_reg, hreg'⟩, ?_⟩
      intro w I hI
      induction w using Wire.lastCases with
      | castSucc w =>
        rw [wireInterval_gate_castSucc] at hI
        rw [Program.trace_gate_castSucc, hfw''_cast]
        exact (hfw w I hI).castSucc
      | last =>
        rw [hfw''_last]
        exact hres I hI
    rcases line with ⟨op, wires⟩
    cases op with
    | const c =>
      have hw : wires = Fin.elim0 := funext fun i ↦ i.elim0
      subst hw
      let line' : Line (arithSignature K) (m * m) g' := ⟨.const c, Fin.elim0⟩
      refine extGate line' (by simp [line'])
        (by rw [card_innerGates_gate_const, card_innerGates_gate_const]; exact hin')
        (.emptyConst c (some (.gate (Fin.last g')))) fun I hI ↦ ?_
      rw [wireInterval_gate_last] at hI
      simp only [regIntervalInterp_const, Option.some.injEq] at hI
      subst hI
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change projection (submatrixSubst K A)
            ((p.gate ⟨.const c, Fin.elim0⟩).eval _ _ (Fin.last g)) = _
        rw [Program.eval_gate_last]
        exact projection_C _ c
      · rw [wireInterval_gate_last]; simp [line']
      · change (p'.gate line').eval _ _ (Fin.last g') = MvPolynomial.C c
        rw [Program.eval_gate_last]; rfl
    | add =>
      cases hI0 : wireInterval (rowBlock n) σ p (wires 0) with
      | none =>
        have := hp_prev.wire_isSome (wires 0)
        simp [hI0] at this
      | some I₁ =>
        cases hI1 : wireInterval (rowBlock n) σ p (wires 1) with
        | none =>
          have := hp_prev.wire_isSome (wires 1)
          simp [hI1] at this
        | some I₂ =>
          have hIeq : I₁ = I₂ := by
            simp only [regIntervalInterp_add, Function.comp_apply, hI0, hI1] at hlast_some
            split_ifs at hlast_some with heq
            · exact heq
            · simp at hlast_some
          subst hIeq
          have hs0 := hfw (wires 0) I₁ hI0
          have hs1 := hfw (wires 1) I₁ hI1
          have hval_add :
              projection (submatrixSubst K A)
                ((p.gate ⟨.add, wires⟩).trace (arithInterpretationWith K MvPolynomial.C)
                  MvPolynomial.X (.gate (Fin.last g))) =
              projection (submatrixSubst K A)
                (p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (wires 0)) +
              projection (submatrixSubst K A)
                (p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (wires 1)) := by
            change projection (submatrixSubst K A)
              ((p.gate ⟨.add, wires⟩).eval _ _ (Fin.last g)) = _
            rw [Program.eval_gate_last]
            exact map_add _ _ _
          have hI_gate : ∀ I, wireInterval (rowBlock n) σ (p.gate ⟨.add, wires⟩)
              (.gate (Fin.last g)) = some I → I = I₁ := by
            intro I hI
            rw [wireInterval_gate_last] at hI
            simp only [regIntervalInterp_add, Function.comp_apply, hI0, hI1, ↓reduceIte,
              Option.some.injEq] at hI
            exact hI.symm
          cases hfw0 : fw (wires 0) with
          | emptyConst c₁ w₁? =>
            rw [hfw0] at hs0
            cases hfw1 : fw (wires 1) with
            | emptyConst c₂ w₂? =>
              rw [hfw1] at hs1
              let line' : Line (arithSignature K) (m * m) g' := ⟨.const (c₁ + c₂), Fin.elim0⟩
              refine extGate line' (by simp [line'])
                (by rw [card_innerGates_gate_const, card_innerGates_gate_add]; omega)
                (.emptyConst (c₁ + c₂) (some (.gate (Fin.last g')))) fun I hI ↦ ?_
              obtain rfl := hI_gate I hI
              refine ⟨hs0.1, ?_, ?_, ?_⟩
              · rw [hval_add, hs0.2.1, hs1.2.1, map_add]
              · rw [wireInterval_gate_last]; simp [line']
              · change (p'.gate line').eval _ _ (Fin.last g') = _
                rw [Program.eval_gate_last]; rfl
            | nonemptyZero =>
              rw [hfw1] at hs1
              exact (hs1.1 hs0.1).elim
            | nonemptyWire u₂ =>
              rw [hfw1] at hs1
              exact (hs1.1 hs0.1).elim
          | nonemptyZero =>
            rw [hfw0] at hs0
            refine extSame (fw (wires 1)) fun I hI ↦ ?_
            obtain rfl := hI_gate I hI
            rwa [hval_add, hs0.2, zero_add]
          | nonemptyWire u₁ =>
            rw [hfw0] at hs0
            cases hfw1 : fw (wires 1) with
            | emptyConst c₂ w₂? =>
              rw [hfw1] at hs1
              exact (hs0.1 hs1.1).elim
            | nonemptyZero =>
              rw [hfw1] at hs1
              refine extSame (.nonemptyWire u₁) fun I hI ↦ ?_
              obtain rfl := hI_gate I hI
              rwa [hval_add, hs1.2, add_zero]
            | nonemptyWire u₂ =>
              rw [hfw1] at hs1
              let line' : Line (arithSignature K) (m * m) g' :=
                ⟨.add, fun i ↦ if i = 0 then u₁ else u₂⟩
              have hlast' : regIntervalInterp K m line'.op
                  (wireInterval (rowBlock m) σ' p' ∘ line'.wires) = some (I₁.restrict σ A) := by
                simp [line', m, σ', hs0.2.1, hs1.2.1]
              refine extGate line' (by rw [hlast']; rfl)
                (by rw [card_innerGates_gate_add, card_innerGates_gate_add]; omega)
                (.nonemptyWire (.gate (Fin.last g'))) fun I hI ↦ ?_
              obtain rfl := hI_gate I hI
              refine ⟨hs0.1, by rw [wireInterval_gate_last, hlast'], ?_⟩
              change (p'.gate line').eval _ _ (Fin.last g') = _
              rw [Program.eval_gate_last]
              change p'.trace _ _ u₁ + p'.trace _ _ u₂ = _
              rw [hs0.2.2, hs1.2.2, hval_add]
    | mul =>
      cases hI0 : wireInterval (rowBlock n) σ p (wires 0) with
      | none =>
        have := hp_prev.wire_isSome (wires 0)
        simp [hI0] at this
      | some I₁ =>
        cases hI1 : wireInterval (rowBlock n) σ p (wires 1) with
        | none =>
          have := hp_prev.wire_isSome (wires 1)
          simp [hI1] at this
        | some I₂ =>
          cases happ : I₁.append? I₂ with
          | none =>
            simp only [regIntervalInterp_mul, Function.comp_apply, hI0, hI1, happ] at hlast_some
            simp at hlast_some
          | some I₀ =>
            have hs0 := hfw (wires 0) I₁ hI0
            have hs1 := hfw (wires 1) I₂ hI1
            have happ' : (I₁.restrict σ A).append? (I₂.restrict σ A) = some (I₀.restrict σ A) :=
              RegInterval.restrict_append? σ A happ
            have hval_mul :
                projection (submatrixSubst K A)
                  ((p.gate ⟨.mul, wires⟩).trace (arithInterpretationWith K MvPolynomial.C)
                    MvPolynomial.X (.gate (Fin.last g))) =
                projection (submatrixSubst K A)
                  (p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X (wires 0)) *
                projection (submatrixSubst K A)
                  (p.trace (arithInterpretationWith K MvPolynomial.C)
                    MvPolynomial.X (wires 1)) := by
              change projection (submatrixSubst K A)
                ((p.gate ⟨.mul, wires⟩).eval _ _ (Fin.last g)) = _
              rw [Program.eval_gate_last]
              exact map_mul _ _ _
            have hI_gate : ∀ I, wireInterval (rowBlock n) σ (p.gate ⟨.mul, wires⟩)
                (.gate (Fin.last g)) = some I → I = I₀ := by
              intro I hI
              rw [wireInterval_gate_last] at hI
              simp only [regIntervalInterp_mul, Function.comp_apply, hI0, hI1, happ,
                Option.some.injEq] at hI
              exact hI.symm
            have hnonempty_append : ∀ {J₁ J₂ J₀ : RegInterval m},
                J₁ ≠ .empty → J₁.append? J₂ = some J₀ → J₀ ≠ .empty := by
              intro J₁ J₂ J₀ hne ha
              cases J₁ with
              | empty => exact (hne rfl).elim
              | range a b hab hb =>
                cases J₂ with
                | empty =>
                  simp only [RegInterval.append?_empty_right, Option.some.injEq] at ha
                  rw [← ha]; simp
                | range c e hce he =>
                  rw [RegInterval.append?_range] at ha
                  split_ifs at ha with hbc
                  · obtain h' := Option.some.inj ha
                    rw [← h']; simp
            cases hfw0 : fw (wires 0) with
            | emptyConst c₁ w₁? =>
              rw [hfw0] at hs0
              have hJ0 : I₀.restrict σ A = I₂.restrict σ A := by
                rw [hs0.1, RegInterval.append?_empty_left, Option.some.injEq] at happ'
                exact happ'.symm
              cases hfw1 : fw (wires 1) with
              | emptyConst c₂ w₂? =>
                rw [hfw1] at hs1
                let line' : Line (arithSignature K) (m * m) g' := ⟨.const (c₁ * c₂), Fin.elim0⟩
                refine extGate line' (by simp [line'])
                  (by rw [card_innerGates_gate_const, card_innerGates_gate_mul]; omega)
                  (.emptyConst (c₁ * c₂) (some (.gate (Fin.last g')))) fun I hI ↦ ?_
                obtain rfl := hI_gate I hI
                refine ⟨hJ0.trans hs1.1, ?_, ?_, ?_⟩
                · rw [hval_mul, hs0.2.1, hs1.2.1, map_mul]
                · rw [wireInterval_gate_last]; simp [line']
                · change (p'.gate line').eval _ _ (Fin.last g') = _
                  rw [Program.eval_gate_last]; rfl
              | nonemptyZero =>
                rw [hfw1] at hs1
                refine extSame .nonemptyZero fun I hI ↦ ?_
                obtain rfl := hI_gate I hI
                exact ⟨hJ0.symm ▸ hs1.1, by rw [hval_mul, hs1.2, mul_zero]⟩
              | nonemptyWire u₂ =>
                rw [hfw1] at hs1
                cases w₁? with
                | none =>
                  rcases hs0.2.2 with rfl | rfl
                  · refine extSame .nonemptyZero fun I hI ↦ ?_
                    obtain rfl := hI_gate I hI
                    exact ⟨hJ0.symm ▸ hs1.1, by rw [hval_mul, hs0.2.1, map_zero, zero_mul]⟩
                  · refine extSame (.nonemptyWire u₂) fun I hI ↦ ?_
                    obtain rfl := hI_gate I hI
                    refine ⟨hJ0.symm ▸ hs1.1, hJ0.symm ▸ hs1.2.1, ?_⟩
                    rw [hval_mul, hs0.2.1, map_one, one_mul, hs1.2.2]
                | some u₁ =>
                  let line' : Line (arithSignature K) (m * m) g' :=
                    ⟨.mul, fun i ↦ if i = 0 then u₁ else u₂⟩
                  have hlast' : regIntervalInterp K m line'.op
                      (wireInterval (rowBlock m) σ' p' ∘ line'.wires) =
                      some (I₀.restrict σ A) := by
                    simp [line', m, σ', hs0.2.2.1, hs1.2.1, hJ0]
                  refine extGate line' (by rw [hlast']; rfl)
                    (by rw [card_innerGates_gate_mul, card_innerGates_gate_mul]; omega)
                    (.nonemptyWire (.gate (Fin.last g'))) fun I hI ↦ ?_
                  obtain rfl := hI_gate I hI
                  refine ⟨hJ0.symm ▸ hs1.1, by rw [wireInterval_gate_last, hlast'], ?_⟩
                  change (p'.gate line').eval _ _ (Fin.last g') = _
                  rw [Program.eval_gate_last]
                  change p'.trace _ _ u₁ * p'.trace _ _ u₂ = _
                  rw [hs0.2.2.2, hs1.2.2, hval_mul, hs0.2.1]
            | nonemptyZero =>
              rw [hfw0] at hs0
              have hJ0_ne : I₀.restrict σ A ≠ .empty := hnonempty_append hs0.1 happ'
              refine extSame .nonemptyZero fun I hI ↦ ?_
              obtain rfl := hI_gate I hI
              exact ⟨hJ0_ne, by rw [hval_mul, hs0.2, zero_mul]⟩
            | nonemptyWire u₁ =>
              rw [hfw0] at hs0
              cases hfw1 : fw (wires 1) with
              | emptyConst c₂ w₂? =>
                rw [hfw1] at hs1
                have hJ0 : I₀.restrict σ A = I₁.restrict σ A := by
                  rw [hs1.1, RegInterval.append?_empty_right, Option.some.injEq] at happ'
                  exact happ'.symm
                cases w₂? with
                | none =>
                  rcases hs1.2.2 with rfl | rfl
                  · refine extSame .nonemptyZero fun I hI ↦ ?_
                    obtain rfl := hI_gate I hI
                    exact ⟨hJ0.symm ▸ hs0.1, by rw [hval_mul, hs1.2.1, map_zero, mul_zero]⟩
                  · refine extSame (.nonemptyWire u₁) fun I hI ↦ ?_
                    obtain rfl := hI_gate I hI
                    refine ⟨hJ0.symm ▸ hs0.1, hJ0.symm ▸ hs0.2.1, ?_⟩
                    rw [hval_mul, hs1.2.1, map_one, mul_one, hs0.2.2]
                | some u₂ =>
                  let line' : Line (arithSignature K) (m * m) g' :=
                    ⟨.mul, fun i ↦ if i = 0 then u₁ else u₂⟩
                  have hlast' : regIntervalInterp K m line'.op
                      (wireInterval (rowBlock m) σ' p' ∘ line'.wires) =
                      some (I₀.restrict σ A) := by
                    simp [line', m, σ', hs0.2.1, hs1.2.2.1, hJ0]
                  refine extGate line' (by rw [hlast']; rfl)
                    (by rw [card_innerGates_gate_mul, card_innerGates_gate_mul]; omega)
                    (.nonemptyWire (.gate (Fin.last g'))) fun I hI ↦ ?_
                  obtain rfl := hI_gate I hI
                  refine ⟨hJ0.symm ▸ hs0.1, by rw [wireInterval_gate_last, hlast'], ?_⟩
                  change (p'.gate line').eval _ _ (Fin.last g') = _
                  rw [Program.eval_gate_last]
                  change p'.trace _ _ u₁ * p'.trace _ _ u₂ = _
                  rw [hs0.2.2, hs1.2.2.2, hval_mul, hs1.2.1]
              | nonemptyZero =>
                rw [hfw1] at hs1
                have hJ0_ne : I₀.restrict σ A ≠ .empty := hnonempty_append hs0.1 happ'
                refine extSame .nonemptyZero fun I hI ↦ ?_
                obtain rfl := hI_gate I hI
                exact ⟨hJ0_ne, by rw [hval_mul, hs1.2, mul_zero]⟩
              | nonemptyWire u₂ =>
                rw [hfw1] at hs1
                have hJ0_ne : I₀.restrict σ A ≠ .empty := hnonempty_append hs0.1 happ'
                let line' : Line (arithSignature K) (m * m) g' :=
                  ⟨.mul, fun i ↦ if i = 0 then u₁ else u₂⟩
                have hlast' : regIntervalInterp K m line'.op
                    (wireInterval (rowBlock m) σ' p' ∘ line'.wires) =
                    some (I₀.restrict σ A) := by
                  simp [line', m, σ', hs0.2.1, hs1.2.1, happ']
                refine extGate line' (by rw [hlast']; rfl)
                  (by rw [card_innerGates_gate_mul, card_innerGates_gate_mul]; omega)
                  (.nonemptyWire (.gate (Fin.last g'))) fun I hI ↦ ?_
                obtain rfl := hI_gate I hI
                refine ⟨hJ0_ne, by rw [wireInterval_gate_last, hlast'], ?_⟩
                change (p'.gate line').eval _ _ (Fin.last g') = _
                rw [Program.eval_gate_last]
                change p'.trace _ _ u₁ * p'.trace _ _ u₂ = _
                rw [hs0.2.2, hs1.2.2, hval_mul]

/-- **Principal submatrix restriction of a regular set-multilinear circuit**:
Restricting `C` to a nonempty `A : Finset (Fin n)` yields either `none` (when the restricted
polynomial is identically `0`) or `some C'` with `C'.perm = inducedPerm C.perm A`, computing
`projection (submatrixSubst K A) (C.circuit.polynomial 0)`, with `C'.circuit.size ≤ C.circuit.size`
and `C'.circuit.innerSize ≤ C.circuit.innerSize`. -/
theorem restrictRegularCircuit [CommRing K] {n : ℕ} (C : RegularCircuit K n)
    (A : Finset (Fin n)) (hA : A.Nonempty) :
    ∃ C'? : Option (RegularCircuit K A.card),
      (match C'? with
        | none => projection (submatrixSubst K A) (C.circuit.polynomial 0) = 0
        | some C' =>
            C'.perm = inducedPerm C.perm A ∧
            C'.circuit.polynomial 0 = projection (submatrixSubst K A) (C.circuit.polynomial 0) ∧
            C'.circuit.size ≤ C.circuit.size ∧
            C'.circuit.innerSize ≤ C.circuit.innerSize) := by
  obtain ⟨g', p', fw, hg', hin', hp'_reg, hfw⟩ :=
    restrictRegularProgram (K := K) C.perm A C.circuit.program C.isRegular.1
  have hs := hfw (C.circuit.outputs 0) (RegInterval.full n) C.isRegular.2
  rw [RegInterval.restrict_full] at hs
  have hfull_ne : RegInterval.full A.card ≠ .empty := by
    rw [RegInterval.full_of_pos (Finset.card_pos.mpr hA)]
    simp
  cases hout : fw (C.circuit.outputs 0) with
  | emptyConst c w? =>
    rw [hout] at hs
    exact (hfull_ne hs.1).elim
  | nonemptyZero =>
    rw [hout] at hs
    exact ⟨none, hs.2⟩
  | nonemptyWire u =>
    rw [hout] at hs
    refine ⟨some ⟨inducedPerm C.perm A, ⟨p', fun _ ↦ u⟩, ⟨hp'_reg, hs.2.1⟩⟩,
      rfl, hs.2.2, hg', hin'⟩

/-- If `(genericMatrix K d).det = 0`, then `K` is a subsingleton ring. -/
theorem subsingleton_of_det_genericMatrix_eq_zero [CommRing K] {d : ℕ}
    (h : (genericMatrix K d).det = 0) : Subsingleton K := by
  let ev : Fin (d * d) → K := fun k ↦
    if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then 1 else 0
  have heval := congrArg (MvPolynomial.eval ev) h
  have h1 : MvPolynomial.eval ev (genericMatrix K d).det = 1 := by
    rw [RingHom.map_det]
    have hmat : (MvPolynomial.eval ev).mapMatrix (genericMatrix K d) = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        MvPolynomial.eval_X, ev, Equiv.symm_apply_apply, Matrix.one_apply]
    rw [hmat, Matrix.det_one]
  rw [h1, map_zero] at heval
  exact subsingleton_iff_zero_eq_one.mp heval.symm

/-- If `(genericMatrix K d).permanent = 0`, then `K` is a subsingleton ring. -/
theorem subsingleton_of_permanent_genericMatrix_eq_zero [CommRing K] {d : ℕ}
    (h : (genericMatrix K d).permanent = 0) : Subsingleton K := by
  let ev : Fin (d * d) → K := fun k ↦
    if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then 1 else 0
  have heval := congrArg (MvPolynomial.eval ev) h
  have h1 : MvPolynomial.eval ev (genericMatrix K d).permanent = 1 := by
    rw [permanent_genericMatrix_eq_sum, map_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp only [map_prod, MvPolynomial.eval_X, ev, Equiv.symm_apply_apply, Equiv.Perm.coe_one,
        id_eq, ↓reduceIte, Finset.prod_const_one]
    · intro σ _ hσ
      obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hσ)
      rw [Equiv.Perm.coe_one, id_eq] at hi
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [MvPolynomial.eval_X, ev, Equiv.symm_apply_apply]
      exact ite_eq_right (Ne.symm hi)
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [h1, map_zero] at heval
  exact subsingleton_iff_zero_eq_one.mp heval.symm

private theorem card_filter_lt_le {d d₀ : ℕ} (hle : d₀ ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ i.val < d₀).card = d₀ := by
  have hbij : (Finset.univ.filter fun i : Fin d ↦ i.val < d₀).card =
      (Finset.univ : Finset (Fin d₀)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d₀ → ℕ) h))
      fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  simpa using hbij

private theorem regularCircuit_transport [CommRing K] {a b : ℕ} (h : a = b)
    (C : RegularCircuit K a) :
    ∃ C' : RegularCircuit K b,
      (C.perm = 1 → C'.perm = 1) ∧
      (C.circuit.polynomial 0 = (genericMatrix K a).det →
        C'.circuit.polynomial 0 = (genericMatrix K b).det) ∧
      (C.circuit.polynomial 0 = (genericMatrix K a).permanent →
        C'.circuit.polynomial 0 = (genericMatrix K b).permanent) ∧
      C'.circuit.size = C.circuit.size ∧
      C'.circuit.innerSize = C.circuit.innerSize := by
  subst h
  exact ⟨C, id, id, id, rfl, rfl⟩

/-- Restricting a regular set-multilinear circuit computing `DET_d` w.r.t. `1 ∈ S_d` to any
smaller degree `d₀ ≤ d` yields a regular set-multilinear circuit computing `DET_{d₀}` w.r.t.
`1 ∈ S_{d₀}` with `innerSize ≤ C.circuit.innerSize` and `size ≤ C.circuit.size + 1`. -/
theorem restrict_regular_det [CommRing K] {d d₀ : ℕ} (hle : d₀ ≤ d) (C : RegularCircuit K d)
    (hperm : C.perm = 1) (hpoly : C.circuit.polynomial 0 = (genericMatrix K d).det) :
    ∃ C' : RegularCircuit K d₀,
      C'.perm = 1 ∧
      C'.circuit.polynomial 0 = (genericMatrix K d₀).det ∧
      C'.circuit.size ≤ C.circuit.size + 1 ∧
      C'.circuit.innerSize ≤ C.circuit.innerSize := by
  rcases Nat.eq_zero_or_pos d₀ with rfl | hd₀
  · let p₀ : Program (arithSignature K) (0 * 0) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let c' : Circuit (arithSignature K) (0 * 0) 1 := ⟨p₀, fun _ ↦ .gate (Fin.last 0)⟩
    have hreg : IsRegularSetMultilinear (rowBlock 0) 1 c' := by
      refine ⟨isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by simp⟩, ?_⟩
      change wireInterval (rowBlock 0) 1 p₀ (.gate (Fin.last 0)) = _
      rw [wireInterval_gate_last]
      simp
    refine ⟨⟨1, c', hreg⟩, rfl, ?_, by simp [c'], ?_⟩
    · rw [Circuit.polynomial, Circuit.eval]
      simp only [c', p₀, Function.comp_apply]
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
    · change p₀.innerGates.card ≤ _
      rw [card_innerGates_gate_const]
      simp [Program.innerGates]
  · let A : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < d₀
    have hcard : A.card = d₀ := card_filter_lt_le hle
    have hAne : A.Nonempty := Finset.card_pos.mp (hcard ▸ hd₀)
    obtain ⟨C'?, hC'?⟩ := restrictRegularCircuit C A hAne
    have hproj : projection (submatrixSubst K A) (C.circuit.polynomial 0) =
        (genericMatrix K A.card).det := by
      rw [hpoly, projection_submatrixSubst_det]
    cases C'? with
    | none =>
      have hsub : Subsingleton K :=
        subsingleton_of_det_genericMatrix_eq_zero (hproj.symm.trans hC'?)
      obtain ⟨C', h1, h3, h4⟩ := trivial_regular_circuit_of_subsingleton (K := K) d₀
      have hmin := sub_one_le_innerSize_of_regular C
      have hle_size := C.circuit.innerSize_le_size
      exact ⟨C', h1, Subsingleton.elim _ _, by omega, by omega⟩
    | some C' =>
      rcases hC'? with ⟨hC'perm, hC'poly, hC'size, hC'inner⟩
      rw [hperm, inducedPerm_one] at hC'perm
      obtain ⟨C'', h1, h2, _, hsz, hin⟩ := regularCircuit_transport hcard C'
      exact ⟨C'', h1 hC'perm, h2 (hC'poly.trans hproj), by omega, by omega⟩

/-- Restricting a regular set-multilinear circuit computing `PERM_m` w.r.t. `1 ∈ S_m` to any
smaller degree `m₀ ≤ m` yields a regular set-multilinear circuit computing `PERM_{m₀}` w.r.t.
`1 ∈ S_{m₀}` with `innerSize ≤ C.circuit.innerSize` and `size ≤ C.circuit.size + 1`. -/
theorem restrict_regular_perm [CommRing K] {m m₀ : ℕ} (hle : m₀ ≤ m) (C : RegularCircuit K m)
    (hperm : C.perm = 1) (hpoly : C.circuit.polynomial 0 = (genericMatrix K m).permanent) :
    ∃ C' : RegularCircuit K m₀,
      C'.perm = 1 ∧
      C'.circuit.polynomial 0 = (genericMatrix K m₀).permanent ∧
      C'.circuit.size ≤ C.circuit.size + 1 ∧
      C'.circuit.innerSize ≤ C.circuit.innerSize := by
  rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀
  · let p₀ : Program (arithSignature K) (0 * 0) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let c' : Circuit (arithSignature K) (0 * 0) 1 := ⟨p₀, fun _ ↦ .gate (Fin.last 0)⟩
    have hreg : IsRegularSetMultilinear (rowBlock 0) 1 c' := by
      refine ⟨isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by simp⟩, ?_⟩
      change wireInterval (rowBlock 0) 1 p₀ (.gate (Fin.last 0)) = _
      rw [wireInterval_gate_last]
      simp
    refine ⟨⟨1, c', hreg⟩, rfl, ?_, by simp [c'], ?_⟩
    · rw [Circuit.polynomial, Circuit.eval, permanent_genericMatrix_eq_sum]
      simp only [c', p₀, Function.comp_apply]
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
    · change p₀.innerGates.card ≤ _
      rw [card_innerGates_gate_const]
      simp [Program.innerGates]
  · let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < m₀
    have hcard : A.card = m₀ := card_filter_lt_le hle
    have hAne : A.Nonempty := Finset.card_pos.mp (hcard ▸ hm₀)
    obtain ⟨C'?, hC'?⟩ := restrictRegularCircuit C A hAne
    have hproj : projection (submatrixSubst K A) (C.circuit.polynomial 0) =
        (genericMatrix K A.card).permanent := by
      rw [hpoly, projection_submatrixSubst_permanent]
    cases C'? with
    | none =>
      have hsub : Subsingleton K :=
        subsingleton_of_permanent_genericMatrix_eq_zero (hproj.symm.trans hC'?)
      obtain ⟨C', h1, h3, h4⟩ := trivial_regular_circuit_of_subsingleton (K := K) m₀
      have hmin := sub_one_le_innerSize_of_regular C
      have hle_size := C.circuit.innerSize_le_size
      exact ⟨C', h1, Subsingleton.elim _ _, by omega, by omega⟩
    | some C' =>
      rcases hC'? with ⟨hC'perm, hC'poly, hC'size, hC'inner⟩
      rw [hperm, inducedPerm_one] at hC'perm
      obtain ⟨C'', h1, _, h3, hsz, hin⟩ := regularCircuit_transport hcard C'
      exact ⟨C'', h1 hC'perm, h3 (hC'poly.trans hproj), by omega, by omega⟩

end Restriction

end Papers.arxiv_2109_10094
