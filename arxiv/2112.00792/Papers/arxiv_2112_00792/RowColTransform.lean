module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.ElementaryTransforms

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Row and Column Matrix Transforms (`lem:row/col transform`)

This module proves the exact signed form of Lemma `lem:row/col transform` of Andrews–Forbes
(`arXiv:2112.00792`, §3.1) for the left transform `M(Λ)` and right transform `N(Ξ) = M(Ξ)ᵀ`,
together with a compiling `2 × 2` witness documenting the sign factor omitted in the source text.
-/

public section

namespace Papers.arxiv_2112_00792

open scoped BigOperators Matrix LaurentPolynomial MonomialOrder
open MvPolynomial

section RowColTransform

/-! ### 2. Row and Column Transforms (`lem:row/col transform`) -/

/-- Lift a polynomial `f ∈ R[X]` to `MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R)`
by applying a matrix `M` with entries in `MvPolynomial (Fin L) R` on the left. -/
@[expose] noncomputable def evalLeftPoly {R : Type*} [CommRing R] {n m L : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin L) R)) :
    MvPolynomial (Fin n × Fin m) R →+*
      MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun p => ∑ k : Fin n,
      (M p.1 k).map MvPolynomial.C * MvPolynomial.C (MvPolynomial.X (k, p.2)))

theorem evalLeftPoly_def {R : Type*} [CommRing R] {n m L : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin L) R)) :
    evalLeftPoly (m := m) M =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (fun p => ∑ k : Fin n,
          (M p.1 k).map MvPolynomial.C * MvPolynomial.C (MvPolynomial.X (k, p.2))) := rfl

/-- Coefficient-wise action: applying `substLeftMat (M_const)` to every coefficient of a polynomial
in `MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R)`. -/
@[expose] noncomputable def mapCoeffSubstLeft {R : Type*} [CommRing R] {n m L : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R) →+*
      MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R) :=
  MvPolynomial.map (substLeftMat M).toRingHom

/-- Applying `elemMat n i j (X v)` to the coefficients of `g ∈ (R[X])[Λ]`, viewed in `(R[X])[Λ]`. -/
@[expose] noncomputable def applyElemPoly {R : Type*} [CommRing R] {n m L : ℕ}
    (i j : Fin n) (v : Fin L) :
    MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R) →+*
      MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R) :=
  MvPolynomial.eval₂Hom
    (evalLeftPoly (m := m) (elemMat n i j (MvPolynomial.X v)))
    MvPolynomial.X

private theorem mem_support_of_C_mul {R σ : Type*} [CommRing R] {c : R}
    {p : MvPolynomial σ R} {e : σ →₀ ℕ} (h : e ∈ (MvPolynomial.C c * p).support) :
    e ∈ p.support :=
  MvPolynomial.mem_support_iff.2 fun h0 =>
    MvPolynomial.mem_support_iff.1 h (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])

private theorem eq_zero_of_mem_support_C {R σ : Type*} [CommRing R] {c : R} {e : σ →₀ ℕ}
    (h : e ∈ (MvPolynomial.C c : MvPolynomial σ R).support) : e = 0 := by
  classical
  by_contra hne
  exact MvPolynomial.mem_support_iff.1 h (by rw [MvPolynomial.coeff_C]; simp [Ne.symm hne])

private theorem orderedPairs_lt_of_mem {n : ℕ} {p : Fin n × Fin n}
    (h : p ∈ orderedPairs n) : p.1 < p.2 := by
  rcases by simpa [orderedPairs_def] using h with ⟨a, b, hab, rfl⟩
  exact hab

private theorem applySubList_tabShape {n : ℕ} (L : List (Fin n × Fin n))
    (S : List (List (Fin n))) : tabShape (applySubList L S) = tabShape S := by
  induction L generalizing S with
  | nil => rfl
  | cons p tl ih =>
    change tabShape (applySubList tl (tabSub p.1 p.2 S)) = tabShape S
    rw [ih]
    simp only [tabShape_def, tabSub_def]
    rw [List.map_map]
    refine List.map_congr_left fun r _ => ?_
    dsimp only [Function.comp_apply]; simp only [rowSub_def]; split_ifs <;> simp

theorem applyElemPoly_evalLeftPoly {R : Type*} [CommRing R] {n m L : ℕ}
    (i j : Fin n) (v : Fin L)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin L) R))
    (f : MvPolynomial (Fin n × Fin m) R) :
    applyElemPoly (m := m) i j v (evalLeftPoly M f) =
      evalLeftPoly (M * elemMat n i j (MvPolynomial.X v)) f := by
  have hmap_id : ∀ q : MvPolynomial (Fin L) R,
      applyElemPoly (m := m) i j v (q.map MvPolynomial.C) = q.map MvPolynomial.C := by
    intro q
    have hEq : (applyElemPoly (R := R) (m := m) i j v).comp (MvPolynomial.map MvPolynomial.C) =
        MvPolynomial.map MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [applyElemPoly, evalLeftPoly]
      · intro l; simp [applyElemPoly]
    exact congrArg (fun φ => φ q) hEq
  have h : (applyElemPoly (R := R) (m := m) i j v).comp (evalLeftPoly M) =
      evalLeftPoly (M * elemMat n i j (MvPolynomial.X v)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [applyElemPoly, evalLeftPoly]
    · intro ⟨a, b⟩
      simp only [RingHom.comp_apply, evalLeftPoly, MvPolynomial.eval₂Hom_X', map_sum,
        Matrix.mul_apply]
      have h1 : ∀ k : Fin n,
          applyElemPoly (m := m) i j v
            ((M a k).map MvPolynomial.C * MvPolynomial.C (MvPolynomial.X (k, b))) =
          (M a k).map MvPolynomial.C *
            ∑ l : Fin n, (elemMat n i j (MvPolynomial.X v) k l).map MvPolynomial.C *
              MvPolynomial.C (MvPolynomial.X (l, b)) := by
        intro k
        rw [map_mul, hmap_id (M a k)]
        simp [applyElemPoly, evalLeftPoly]
      simp only [h1, Finset.mul_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  exact congrArg (fun φ => φ f) h

theorem mapCoeffSubstLeft_evalLeftPoly {R : Type*} [CommRing R] {n m L : ℕ}
    (M₂ : Matrix (Fin n) (Fin n) R)
    (M₁ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin L) R))
    (f : MvPolynomial (Fin n × Fin m) R) :
    mapCoeffSubstLeft M₂ (evalLeftPoly M₁ f) =
      evalLeftPoly (M₁ * M₂.map MvPolynomial.C) f := by
  have hmap_c : ∀ q : MvPolynomial (Fin L) R,
      mapCoeffSubstLeft (m := m) M₂ (q.map MvPolynomial.C) = q.map MvPolynomial.C := by
    intro q
    unfold mapCoeffSubstLeft
    rw [MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ q) (RingHom.ext fun r => by simp [substLeftMat_def])
  have h : (mapCoeffSubstLeft (m := m) (L := L) M₂).comp (evalLeftPoly M₁) =
      evalLeftPoly (M₁ * M₂.map MvPolynomial.C) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mapCoeffSubstLeft, evalLeftPoly, substLeftMat_def]
    · intro ⟨a, b⟩
      simp only [RingHom.comp_apply, evalLeftPoly, MvPolynomial.eval₂Hom_X', map_sum,
        Matrix.mul_apply, Matrix.map_apply]
      have h1 : ∀ k : Fin n,
          mapCoeffSubstLeft (m := m) M₂
            ((M₁ a k).map MvPolynomial.C * MvPolynomial.C (MvPolynomial.X (k, b))) =
          (M₁ a k).map MvPolynomial.C *
            ∑ l : Fin n, MvPolynomial.C (MvPolynomial.C (M₂ k l)) *
              MvPolynomial.C (MvPolynomial.X (l, b)) := by
        intro k
        rw [map_mul, hmap_c (M₁ a k)]
        simp [mapCoeffSubstLeft, substLeftMat_def]
      simp only [h1, map_mul, Finset.mul_sum, Finset.sum_mul, MvPolynomial.map_C]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  exact congrArg (fun φ => φ f) h

/-- Evaluating `elemMat n i j (X v)` on `rowMinor R r c` in `(R[X])[Λ]`. -/
theorem evalLeftPoly_elemMat_rowMinor {R : Type*} [CommRing R] {n m L : ℕ}
    {i j : Fin n} (hij : i < j) (v : Fin L)
    (r : List (Fin n)) (c : List (Fin m)) (hr : r.Pairwise (· < ·)) :
    evalLeftPoly (elemMat n i j (MvPolynomial.X v)) (rowMinor R r c) =
      MvPolynomial.C (rowMinor R r c) +
        if i ∈ r ∧ j ∉ r then
          MvPolynomial.X v *
            MvPolynomial.C (((rowSubSign i j r : ℤ) : MvPolynomial (Fin n × Fin m) R) *
              rowMinor R (rowSub i j r) c)
        else 0 := by
  let swapPoly : MvPolynomial (Fin n × Fin m) (MvPolynomial (Fin L) R) →+*
      MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R) :=
    MvPolynomial.eval₂Hom (MvPolynomial.map MvPolynomial.C)
      (fun p => MvPolynomial.C (MvPolynomial.X p))
  have hswap_left : ∀ f : MvPolynomial (Fin n × Fin m) R,
      evalLeftPoly (elemMat n i j (MvPolynomial.X v)) f =
        swapPoly (substLeftMat (elemMat n i j (MvPolynomial.X v)) (f.map MvPolynomial.C)) := by
    intro f
    have h : evalLeftPoly (m := m) (elemMat n i j (MvPolynomial.X v)) =
        swapPoly.comp ((substLeftMat (elemMat n i j (MvPolynomial.X v))).toRingHom.comp
          (MvPolynomial.map MvPolynomial.C)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [evalLeftPoly, swapPoly, substLeftMat_def]
      · intro ⟨a, b⟩
        simp [evalLeftPoly, swapPoly, substLeftMat_def]
    exact congrArg (fun φ => φ f) h
  have hswap_C_X : ∀ (z : MvPolynomial (Fin L) R) (g : MvPolynomial (Fin n × Fin m) R),
      swapPoly (MvPolynomial.C z * g.map MvPolynomial.C) =
        z.map MvPolynomial.C * MvPolynomial.C g := by
    intro z g
    rw [map_mul]
    congr 1
    · simp [swapPoly]
    · induction g using MvPolynomial.induction_on with
      | C r => simp [swapPoly]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p l hp => simp [map_mul, swapPoly, hp]
  rw [hswap_left, map_rowMinor, substLeftMat_elemMat_rowMinor hij (MvPolynomial.X v) r c hr,
    map_add]
  have h1 : swapPoly (rowMinor (MvPolynomial (Fin L) R) r c) = MvPolynomial.C (rowMinor R r c) := by
    rw [← map_rowMinor (MvPolynomial.C (R := R) (σ := Fin L))]
    simpa [one_mul] using hswap_C_X 1 (rowMinor R r c)
  rw [h1]
  congr 1
  split_ifs with hcond
  · rw [← map_rowMinor (MvPolynomial.C (R := R) (σ := Fin L))]
    have h2 := hswap_C_X (MvPolynomial.X v * ((rowSubSign i j r : ℤ) : MvPolynomial (Fin L) R))
      (rowMinor R (rowSub i j r) c)
    simpa [map_mul, map_intCast, mul_assoc] using h2
  · simp

/-- Action of `elemMat n i j (X v)` on a `bidet` in `(R[X])[Λ]`: every monomial in the result is
a multiple of `single v d` with `d ≤ subCount i j S`, and the coefficient of
`single v (subCount i j S)` is `(tabSubSign i j S : ℤ) * bidet R (tabSub i j S) T`. -/
theorem evalLeftPoly_elemMat_bidet {R : Type*} [CommRing R] {n m L : ℕ}
    {i j : Fin n} (hij : i < j) (v : Fin L)
    (S : List (List (Fin n))) (T : List (List (Fin m)))
    (hlen : S.length = T.length)
    (hinc : ∀ r ∈ S, r.Pairwise (· < ·)) :
    let p := evalLeftPoly (elemMat n i j (MvPolynomial.X v)) (bidet R S T)
    (∀ e ∈ p.support, ∃ d ≤ subCount i j S, e = Finsupp.single v d) ∧
    p.coeff (Finsupp.single v (subCount i j S)) =
      ((tabSubSign i j S : ℤ) : MvPolynomial (Fin n × Fin m) R) *
        bidet R (tabSub i j S) T := by
  induction S generalizing T with
  | nil =>
    cases T with
    | nil =>
      refine ⟨fun e he => ?_, ?_⟩
      · rw [bidet_nil, map_one, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
        have he0 : e = 0 := by by_contra hne; exact he (by simp [Ne.symm hne])
        exact ⟨0, le_rfl, by simp [he0]⟩
      · simp [subCount_def, tabSubSign_def, tabSub_def]
    | cons _ _ => simp at hlen
  | cons r S' ih =>
    cases T with
    | nil => simp at hlen
    | cons c T' =>
      have hlen' : S'.length = T'.length := Nat.succ.inj hlen
      have hinc_r : r.Pairwise (· < ·) := hinc r (List.mem_cons_self ..)
      have hinc' : ∀ x ∈ S', x.Pairwise (· < ·) := fun x hx => hinc x (List.mem_cons_of_mem _ hx)
      rcases ih T' hlen' hinc' with ⟨hsupp', hcoeff'⟩
      dsimp only
      rw [bidet_cons, map_mul, evalLeftPoly_elemMat_rowMinor hij v r c hinc_r]
      set q := evalLeftPoly (elemMat n i j (MvPolynomial.X v)) (bidet R S' T')
      set a₀ := rowMinor R r c
      by_cases hcond : i ∈ r ∧ j ∉ r
      · simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte]
        set a₁ := ((rowSubSign i j r : ℤ) : MvPolynomial (Fin n × Fin m) R) *
          rowMinor R (rowSub i j r) c
        have hcnt : subCount i j (r :: S') = subCount i j S' + 1 := by
          simp [subCount_def, hcond, Nat.add_comm]
        rw [add_mul]
        constructor
        · intro e he
          rcases Finset.mem_union.1 (MvPolynomial.support_add he) with h1 | h2
          · rcases hsupp' e (mem_support_of_C_mul h1) with ⟨d, hd, rfl⟩
            exact ⟨d, by omega, rfl⟩
          · rw [mul_assoc] at h2
            rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ h2) with ⟨e₁, he₁, e₂, he₂, rfl⟩
            have he₁' : e₁ = Finsupp.single v 1 := by
              have hsub := MvPolynomial.support_monomial_subset
                (s := Finsupp.single v 1) (a := (1 : MvPolynomial (Fin n × Fin m) R))
              have : e₁ ∈ ({Finsupp.single v 1} : Finset _) :=
                hsub (by simpa [MvPolynomial.X] using he₁)
              simpa using this
            rcases hsupp' e₂ (mem_support_of_C_mul he₂) with ⟨d, hd, rfl⟩
            exact ⟨d + 1, by omega, by rw [he₁', ← Finsupp.single_add, add_comm]⟩
        · rw [hcnt]
          change (MvPolynomial.C a₀ * q).coeff (Finsupp.single v (subCount i j S' + 1)) +
            (MvPolynomial.X v * MvPolynomial.C a₁ * q).coeff
              (Finsupp.single v (subCount i j S' + 1)) = _
          have hfirst : (MvPolynomial.C a₀ * q).coeff
              (Finsupp.single v (subCount i j S' + 1)) = 0 := by
            rw [MvPolynomial.coeff_C_mul]
            have hq0 : q.coeff (Finsupp.single v (subCount i j S' + 1)) = 0 := by
              by_contra hne
              rcases hsupp' _ (MvPolynomial.mem_support_iff.2 hne) with ⟨d, hd, hEq⟩
              have := congrArg (fun f : Fin L →₀ ℕ => f v) hEq
              simp at this; omega
            rw [hq0, mul_zero]
          have hsecond : (MvPolynomial.X v * MvPolynomial.C a₁ * q).coeff
              (Finsupp.single v (subCount i j S' + 1)) =
              a₁ * q.coeff (Finsupp.single v (subCount i j S')) := by
            have hadd : Finsupp.single v (subCount i j S' + 1) =
                Finsupp.single v 1 + Finsupp.single v (subCount i j S') := by
              rw [← Finsupp.single_add, add_comm]
            rw [mul_assoc, MvPolynomial.X, hadd, MvPolynomial.coeff_monomial_mul', one_mul,
              MvPolynomial.coeff_C_mul]
            simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]
          rw [hfirst, zero_add, hsecond, hcoeff']
          simp only [tabSubSign_def, List.map_cons, List.prod_cons, Units.val_mul, Int.cast_mul,
            tabSub_def, bidet_cons, a₁]
          ring
      · simp only [hcond, ↓reduceIte, add_zero]
        have hcnt : subCount i j (r :: S') = subCount i j S' := by
          simp [subCount_def, hcond]
        have hsign1 : rowSubSign i j r = 1 := by simp [rowSubSign_def, hcond]
        have hrow1 : rowSub i j r = r := by simp [rowSub_def, hcond]
        constructor
        · intro e he
          rcases hsupp' e (mem_support_of_C_mul he) with ⟨d, hd, rfl⟩
          exact ⟨d, by omega, rfl⟩
        · rw [hcnt, MvPolynomial.coeff_C_mul, hcoeff']
          simp only [tabSubSign_def, List.map_cons, List.prod_cons, hsign1, one_mul, tabSub_def,
            hrow1,
            bidet_cons, a₀]
          ring

/-- The exponent vector in `Fin (orderedPairs n).length →₀ ℕ` recording the substitution count
trace `subCountTrace (orderedPairs n) S` of a tableau `S`. -/
@[expose] noncomputable def traceExp {n : ℕ} (S : List (List (Fin n))) :
    Fin (orderedPairs n).length →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    let p := (orderedPairs n)[k]
    subCount p.1 p.2 (applySubList ((orderedPairs n).take k.1) S)

theorem traceExp_def {n : ℕ} (S : List (List (Fin n))) :
    traceExp S =
      Finsupp.equivFunOnFinite.symm fun k =>
        let p := (orderedPairs n)[k]
        subCount p.1 p.2 (applySubList ((orderedPairs n).take k.1) S) := rfl

/-- Total sign accumulated by applying all `orderedPairs n` substitutions and then `revMat n` to
a conjugate semistandard tableau `S`. -/
@[expose] def compositeSign {n : ℕ} (S : List (List (Fin n))) : ℤˣ :=
  ((List.finRange (orderedPairs n).length).map fun k =>
    let p := (orderedPairs n)[k]
    tabSubSign p.1 p.2 (applySubList ((orderedPairs n).take k.1) S)).prod *
    revTabSign (tabShape S)

theorem compositeSign_def {n : ℕ} (S : List (List (Fin n))) :
    compositeSign S =
      ((List.finRange (orderedPairs n).length).map fun k =>
        let p := (orderedPairs n)[k]
        tabSubSign p.1 p.2 (applySubList ((orderedPairs n).take k.1) S)).prod *
        revTabSign (tabShape S) := rfl

theorem traceExp_eq_iff_subCountTrace_eq {n : ℕ} (S₁ S₂ : List (List (Fin n))) :
    traceExp S₁ = traceExp S₂ ↔
      subCountTrace (orderedPairs n) S₁ = subCountTrace (orderedPairs n) S₂ := by
  have hget : ∀ (ops : List (Fin n × Fin n)) (T : List (List (Fin n)))
      (k : ℕ) (hk : k < ops.length),
      (subCountTrace ops T)[k]? =
        some (subCount (ops[k]'hk).1 (ops[k]'hk).2 (applySubList (ops.take k) T)) := by
    intro ops
    induction ops with
    | nil => intro _ _ hk; simp at hk
    | cons p rest ih =>
      intro T k hk
      cases k with
      | zero => simp [subCountTrace_cons, applySubList_def]
      | succ k' =>
        simp only [subCountTrace_cons, List.getElem?_cons_succ, List.getElem_cons_succ,
          List.take_succ_cons, applySubList_def, List.foldl_cons]
        exact ih (tabSub p.1 p.2 T) k' (Nat.lt_of_succ_lt_succ hk)
  have hlen : ∀ (ops : List (Fin n × Fin n)) (T : List (List (Fin n))),
      (subCountTrace ops T).length = ops.length := by
    intro ops
    induction ops with
    | nil => intro _; rfl
    | cons p rest ih => intro T; simp [subCountTrace_cons, ih]
  constructor
  · intro h
    apply List.ext_getElem (by rw [hlen, hlen])
    intro k hk₁ hk₂
    have hk : k < (orderedPairs n).length := by rwa [hlen] at hk₁
    have h1 := hget (orderedPairs n) S₁ k hk
    have h2 := hget (orderedPairs n) S₂ k hk
    rw [List.getElem?_eq_getElem hk₁] at h1
    rw [List.getElem?_eq_getElem hk₂] at h2
    have hEq : subCount ((orderedPairs n)[k]'hk).1 ((orderedPairs n)[k]'hk).2
        (applySubList ((orderedPairs n).take k) S₁) =
        subCount ((orderedPairs n)[k]'hk).1 ((orderedPairs n)[k]'hk).2
        (applySubList ((orderedPairs n).take k) S₂) := by
      simpa [traceExp] using congrArg (fun f : Fin (orderedPairs n).length →₀ ℕ => f ⟨k, hk⟩) h
    exact Option.some.inj (h1.trans (by rw [hEq]; exact h2.symm))
  · intro h
    ext k
    have h1 := hget (orderedPairs n) S₁ k.1 k.2
    have h2 := hget (orderedPairs n) S₂ k.1 k.2
    rw [h] at h1
    have hsub := Option.some.inj (h1.symm.trans h2)
    simpa [traceExp] using hsub

/-- Product of the first `k` elementary matrices `E_{p_0}(X 0) * ... * E_{p_{k-1}}(X (k-1))`. -/
@[expose] noncomputable def prefixElemMat (R : Type*) [CommRing R] (n : ℕ) :
    (k : ℕ) → k ≤ (orderedPairs n).length →
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin (orderedPairs n).length) R)
  | 0, _ => 1
  | k + 1, hk =>
    let p := (orderedPairs n)[k]'(by omega)
    prefixElemMat R n k (by omega) * elemMat n p.1 p.2 (MvPolynomial.X ⟨k, by omega⟩)

theorem det_prefixElemMat (R : Type*) [CommRing R] (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ (orderedPairs n).length), (prefixElemMat R n k hk).det = 1
  | 0, _ => Matrix.det_one
  | k + 1, hk => by
    unfold prefixElemMat
    rw [Matrix.det_mul, det_prefixElemMat R n k (by omega)]
    have hlt : ((orderedPairs n)[k]'(by omega)).1 < ((orderedPairs n)[k]'(by omega)).2 :=
      orderedPairs_lt_of_mem (List.getElem_mem _)
    rw [det_elemMat (ne_of_lt hlt), one_mul]

/-- The row transform matrix `M(Λ) = E_{1,2}(λ_{1,2}) · ... · E_{n-1,n}(λ_{n-1,n}) · J_n`
of Lemma `lem:row/col transform`. -/
@[expose] noncomputable def leftTransformMat (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (orderedPairs n).length) R) :=
  prefixElemMat R n (orderedPairs n).length le_rfl * revMat n

theorem leftTransformMat_def (R : Type*) [CommRing R] (n : ℕ) :
    leftTransformMat R n =
      prefixElemMat R n (orderedPairs n).length le_rfl * revMat n := rfl

/-- The column transform matrix `N(Ξ) = M(Ξ)ᵀ` of Lemma `lem:row/col transform` (with the
corrected transpose of each elementary matrix). -/
noncomputable def rightTransformMat (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin (orderedPairs m).length) R) :=
  (leftTransformMat R m)ᵀ

theorem det_leftTransformMat_isUnit (R : Type*) [CommRing R] (n : ℕ) :
    IsUnit (leftTransformMat R n).det := by
  unfold leftTransformMat
  rw [Matrix.det_mul, det_prefixElemMat, one_mul]
  exact det_revMat_isUnit n

theorem det_rightTransformMat_isUnit (R : Type*) [CommRing R] (m : ℕ) :
    IsUnit (rightTransformMat R m).det := by
  unfold rightTransformMat
  rw [Matrix.det_transpose]
  exact det_leftTransformMat_isUnit R m

/-- Prefix exponent vector of `traceExp S` truncated to the first `k` coordinates. -/
@[expose] noncomputable def prefixTraceExp {n : ℕ} (k : ℕ) (S : List (List (Fin n))) :
    Fin (orderedPairs n).length →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j =>
    if j.1 < k then traceExp S j else 0

theorem prefixTraceExp_def {n : ℕ} (k : ℕ) (S : List (List (Fin n))) :
    prefixTraceExp k S =
      Finsupp.equivFunOnFinite.symm fun j =>
        if j.1 < k then traceExp S j else 0 := rfl

/-- Core single-bideterminant bound for `prefixElemMat R n k`: every monomial `e` in
`evalLeftPoly (prefixElemMat R n k hk) (bidet R S T)` is supported in coordinates `< k`, satisfies
`e ≼[lex] prefixTraceExp k S`, and its coefficient at `prefixTraceExp k S` is the signed
substituted bideterminant. -/
theorem evalLeftPoly_prefixElemMat_bidet {R : Type*} [CommRing R] {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m)))
    (hshape : tabShape S = tabShape T) (hcss : IsConjSemistandard S) :
    ∀ (k : ℕ) (hk : k ≤ (orderedPairs n).length),
      let P := evalLeftPoly (prefixElemMat R n k hk) (bidet R S T)
      let eTop := prefixTraceExp k S
      let sgn : ℤˣ := ((List.finRange k).map fun (j : Fin k) =>
        let p : Fin n × Fin n := (orderedPairs n)[j.1]'(Nat.lt_of_lt_of_le j.2 hk)
        tabSubSign p.1 p.2 (applySubList ((orderedPairs n).take j.1) S)).prod
      (∀ e ∈ P.support, (∀ j : Fin (orderedPairs n).length, k ≤ j.1 → e j = 0) ∧
        e ≼[MonomialOrder.lex] eTop) ∧
      P.coeff eTop = ((sgn : ℤ) : MvPolynomial (Fin n × Fin m) R) *
        bidet R (applySubList ((orderedPairs n).take k) S) T := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h1 : evalLeftPoly (prefixElemMat R n 0 hk) (bidet R S T) =
        MvPolynomial.C (bidet R S T) := by
      have h : evalLeftPoly (m := m) (prefixElemMat R n 0 hk) = MvPolynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [evalLeftPoly]
        · intro ⟨a, b⟩
          simp only [evalLeftPoly, prefixElemMat, MvPolynomial.eval₂Hom_X', Matrix.one_apply]
          rw [Finset.sum_eq_single a]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact congrArg (fun φ => φ (bidet R S T)) h
    have he0 : prefixTraceExp 0 S = 0 := by ext j; simp [prefixTraceExp]
    dsimp only
    rw [h1, he0]
    refine ⟨fun e he => ?_, ?_⟩
    · have h0 : e = 0 := eq_zero_of_mem_support_C he
      subst h0; exact ⟨fun _ _ => rfl, le_rfl⟩
    · simp [applySubList_def]
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hsupp_prev, hcoeff_prev⟩
    dsimp only at hsupp_prev hcoeff_prev ⊢
    let p := (orderedPairs n)[k]'(by omega)
    let v : Fin (orderedPairs n).length := ⟨k, by omega⟩
    let Sprev := applySubList ((orderedPairs n).take k) S
    let ePrev := prefixTraceExp k S
    let eNext := prefixTraceExp (k + 1) S
    have heNext : eNext = ePrev + Finsupp.single v (subCount p.1 p.2 Sprev) := by
      ext j
      simp only [eNext, ePrev, prefixTraceExp, traceExp, Finsupp.add_apply,
        Finsupp.single_apply, v, p, Sprev]
      change (if j.1 < k + 1 then _ else 0) = (if j.1 < k then _ else 0) + _
      by_cases hj : j.1 < k
      · have hj1 : j.1 < k + 1 := by omega
        have hne : (⟨k, by omega⟩ : Fin (orderedPairs n).length) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hj, hj1, hne]
      · by_cases hjk : j.1 = k
        · have hjEq : j = (⟨k, by omega⟩ : Fin (orderedPairs n).length) := Fin.ext hjk
          rw [hjEq]; simp
        · have hj1 : ¬ j.1 < k + 1 := by omega
          have hne : (⟨k, by omega⟩ : Fin (orderedPairs n).length) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hj, hj1, hne]
    have hSprev_css : IsConjSemistandard Sprev := by
      have htake : ∀ t ≤ (orderedPairs n).length,
          IsConjSemistandard (applySubList ((orderedPairs n).take t) S) := by
        intro t
        induction t with
        | zero => intro _; simpa [applySubList_def] using hcss
        | succ t iht =>
          intro ht
          rw [List.take_succ_eq_append_getElem (by omega), applySubList_def, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
          exact tabSub_isConjSemistandard (orderedPairs_lt_of_mem (List.getElem_mem _))
            (iht (by omega)) (tabSub_chain_prop t (by omega) S)
      exact htake k (by omega)
    have hSprev_len : Sprev.length = T.length := by
      have h1 : tabShape Sprev = tabShape S := applySubList_tabShape _ S
      have h2 := congrArg List.length (h1.trans hshape)
      simpa [tabShape_def] using h2
    have hSnext_eq : applySubList ((orderedPairs n).take (k + 1)) S = tabSub p.1 p.2 Sprev := by
      rw [List.take_succ_eq_append_getElem (by omega), applySubList_def, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      rfl
    have hPnext : evalLeftPoly (prefixElemMat R n (k + 1) hk) (bidet R S T) =
        applyElemPoly p.1 p.2 v (evalLeftPoly (prefixElemMat R n k (by omega)) (bidet R S T)) := by
      change evalLeftPoly (prefixElemMat R n k (by omega) * elemMat n p.1 p.2 (MvPolynomial.X v))
        (bidet R S T) = _
      exact (applyElemPoly_evalLeftPoly (R := R) p.1 p.2 v _ _).symm
    set Pprev := evalLeftPoly (prefixElemMat R n k (by omega)) (bidet R S T)
    rw [hPnext]
    have hterm_supp : ∀ (e : Fin (orderedPairs n).length →₀ ℕ)
        (g : MvPolynomial (Fin n × Fin m) R),
        (∀ j, k ≤ j.1 → e j = 0) →
        ∀ e' ∈ (applyElemPoly p.1 p.2 v (MvPolynomial.monomial e g)).support,
          (∃ d : ℕ, e' = e + Finsupp.single v d) := by
      intro e g _ e' he'
      have hmon : applyElemPoly p.1 p.2 v (MvPolynomial.monomial e g) =
          MvPolynomial.monomial e 1 * evalLeftPoly (elemMat n p.1 p.2 (MvPolynomial.X v)) g := by
        have hcm : MvPolynomial.monomial e g = MvPolynomial.C g * MvPolynomial.monomial e 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hcm, map_mul, mul_comm]
        congr 1
        · rw [MvPolynomial.monomial_eq, map_mul, map_one, one_mul, map_finsuppProd]
          simp [applyElemPoly]
        · simp [applyElemPoly]
      rw [hmon] at he'
      rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ he') with ⟨e₁, he₁, e₂, he₂, rfl⟩
      have he₁' : e₁ = e := by simpa using MvPolynomial.support_monomial_subset he₁
      have hg_supp : ∀ (q : MvPolynomial (Fin n × Fin m) R) (a : Fin (orderedPairs n).length →₀ ℕ),
          a ∈ (evalLeftPoly (elemMat n p.1 p.2 (MvPolynomial.X v)) q).support →
          ∃ d : ℕ, a = Finsupp.single v d := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C r =>
          intro a ha
          have ha' : a ∈ (MvPolynomial.C (MvPolynomial.C r) :
              MvPolynomial (Fin (orderedPairs n).length)
                (MvPolynomial (Fin n × Fin m) R)).support := by
            simpa [evalLeftPoly] using ha
          exact ⟨0, by simp [eq_zero_of_mem_support_C ha']⟩
        | add q₁ q₂ hq₁ hq₂ =>
          intro a ha
          rw [map_add] at ha
          rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with h | h
          · exact hq₁ a h
          · exact hq₂ a h
        | mul_X q x hq =>
          intro a ha
          rw [map_mul] at ha
          rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ ha) with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
          rcases hq a₁ ha₁ with ⟨d₁, rfl⟩
          have hX_supp : ∃ d₂ : ℕ, a₂ = Finsupp.single v d₂ := by
            have hXeq : evalLeftPoly (elemMat n p.1 p.2 (MvPolynomial.X v))
                (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R) =
                MvPolynomial.C (MvPolynomial.X x) +
                  if x.1 = p.1 then MvPolynomial.X v * MvPolynomial.C (MvPolynomial.X (p.2, x.2))
                  else 0 := by
              simp only [evalLeftPoly, MvPolynomial.eval₂Hom_X', elemMat_def, Matrix.transvection,
                Matrix.add_apply, Matrix.one_apply, Matrix.single]
              by_cases hx : x.1 = p.1
              · simp only [hx, ↓reduceIte]
                have hne : p.1 ≠ p.2 := ne_of_lt (orderedPairs_lt_of_mem (List.getElem_mem _))
                rw [Finset.sum_eq_add p.1 p.2 hne]
                · have hpx : (p.1, x.2) = x := Prod.ext hx.symm rfl
                  simpa [hne, hne.symm] using congrArg (MvPolynomial.X (R := R)) hpx
                · intro l _ ⟨hl1, hl2⟩; simp [Ne.symm hl1, Ne.symm hl2]
                · intro h; exact absurd (Finset.mem_univ _) h
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp only [hx, ↓reduceIte, add_zero]
                have hne1 : p.1 ≠ x.1 := Ne.symm hx
                rw [Finset.sum_eq_single x.1]
                · simp [hne1]
                · intro l _ hl; simp [Ne.symm hl, hne1]
                · intro h; exact absurd (Finset.mem_univ _) h
            rw [hXeq] at ha₂
            rcases Finset.mem_union.1 (MvPolynomial.support_add ha₂) with h1 | h2
            · exact ⟨0, by simp [eq_zero_of_mem_support_C h1]⟩
            · split_ifs at h2 with hx
              · rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ h2) with
                    ⟨b₁, hb₁, b₂, hb₂, rfl⟩
                have hb₁' : b₁ = Finsupp.single v 1 := by
                  have hsub := MvPolynomial.support_monomial_subset
                    (s := Finsupp.single v 1) (a := (1 : MvPolynomial (Fin n × Fin m) R))
                  have : b₁ ∈ ({Finsupp.single v 1} : Finset _) :=
                    hsub (by simpa [MvPolynomial.X] using hb₁)
                  simpa using this
                have hb₂' : b₂ = 0 := eq_zero_of_mem_support_C hb₂
                exact ⟨1, by simp [hb₁', hb₂']⟩
              · simp at h2
          rcases hX_supp with ⟨d₂, rfl⟩
          exact ⟨d₁ + d₂, (Finsupp.single_add v d₁ d₂).symm⟩
      rcases hg_supp g e₂ he₂ with ⟨d, rfl⟩
      exact ⟨d, by rw [he₁']⟩
    let rest := Pprev - MvPolynomial.monomial ePrev (Pprev.coeff ePrev)
    have hPprev_eq : Pprev = MvPolynomial.monomial ePrev (Pprev.coeff ePrev) + rest := by
      simp [rest]
    have hrest_lt : ∀ e ∈ rest.support,
        (∀ j, k ≤ j.1 → e j = 0) ∧ e ≺[MonomialOrder.lex] ePrev := by
      intro e he
      have hne : e ≠ ePrev := by
        intro hEq; subst hEq
        have : rest.coeff ePrev = 0 := by simp [rest]
        exact (MvPolynomial.mem_support_iff.1 he) this
      have he_in : e ∈ Pprev.support := by
        by_contra hnot
        have h0 : Pprev.coeff e = 0 := MvPolynomial.notMem_support_iff.1 hnot
        have : rest.coeff e = 0 := by simp [rest, h0, hne.symm]
        exact (MvPolynomial.mem_support_iff.1 he) this
      have h1 := hsupp_prev e he_in
      exact ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne (MonomialOrder.lex.toSyn.injective h)⟩
    have hrest_apply_lt : ∀ e' ∈ (applyElemPoly p.1 p.2 v rest).support,
        (∀ j, k + 1 ≤ j.1 → e' j = 0) ∧ e' ≺[MonomialOrder.lex] eNext := by
      intro e' he'
      rw [rest.as_sum, map_sum] at he'
      rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he') with ⟨e, he_rest, he'_term⟩
      rcases hrest_lt e he_rest with ⟨he_zero, he_lt⟩
      rcases hterm_supp e (rest.coeff e) he_zero e' he'_term with ⟨d, rfl⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj1 : k ≤ j.1 := by omega
        have hne : v ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp [v] at this; omega
        simp [he_zero j hj1, Finsupp.single_eq_of_ne hne.symm]
      · rw [MonomialOrder.lex_lt_iff] at he_lt ⊢
        rcases he_lt with ⟨j₀, hj₀_eq, hj₀_lt⟩
        have hj₀_k : j₀.1 < k := by
          by_contra hge
          push Not at hge
          have h1 : e j₀ = 0 := he_zero j₀ hge
          have h2 : ePrev j₀ = 0 := by
            simp [ePrev, prefixTraceExp, show ¬ j₀.1 < k by omega]
          simp only [ofLex_toLex] at hj₀_lt
          rw [h1, h2] at hj₀_lt
          exact lt_irrefl 0 hj₀_lt
        refine ⟨j₀, fun j hj => ?_, ?_⟩
        · have hjk : j.1 < k := lt_trans hj hj₀_k
          have hne : v ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp [v] at this; omega
          simpa [heNext, Finsupp.single_eq_of_ne hne.symm] using hj₀_eq j hj
        · have hne : v ≠ j₀ := fun h => by
            have := congrArg Fin.val h; dsimp [v] at this; omega
          simpa [heNext, Finsupp.single_eq_of_ne hne.symm] using hj₀_lt
    let sgnPrev : ℤˣ := ((List.finRange k).map fun (j : Fin k) =>
      let q : Fin n × Fin n := (orderedPairs n)[j.1]'(Nat.lt_of_lt_of_le j.2 (by omega))
      tabSubSign q.1 q.2 (applySubList ((orderedPairs n).take j.1) S)).prod
    have htop_mon : applyElemPoly p.1 p.2 v (MvPolynomial.monomial ePrev (Pprev.coeff ePrev)) =
        MvPolynomial.monomial ePrev 1 *
          MvPolynomial.C ((sgnPrev : ℤ) : MvPolynomial (Fin n × Fin m) R) *
          evalLeftPoly (elemMat n p.1 p.2 (MvPolynomial.X v)) (bidet R Sprev T) := by
      have hcm : MvPolynomial.monomial ePrev (Pprev.coeff ePrev) =
          MvPolynomial.C (Pprev.coeff ePrev) * MvPolynomial.monomial ePrev 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hcm, map_mul, mul_comm, hcoeff_prev]
      have hm1 : applyElemPoly (R := R) (m := m) p.1 p.2 v (MvPolynomial.monomial ePrev 1) =
          MvPolynomial.monomial ePrev 1 := by
        rw [MvPolynomial.monomial_eq, map_mul, map_one, one_mul, map_finsuppProd]
        simp [applyElemPoly]
      rw [hm1, mul_assoc]
      congr 1
      simp only [applyElemPoly, MvPolynomial.eval₂Hom_C, map_mul, map_intCast, sgnPrev]
      rfl
    have hbid_step := evalLeftPoly_elemMat_bidet (R := R)
      (orderedPairs_lt_of_mem (List.getElem_mem (show k < (orderedPairs n).length by omega)))
      v Sprev T hSprev_len hSprev_css.2.1
    rw [hPprev_eq, map_add, htop_mon]
    set Qstep := evalLeftPoly (elemMat n p.1 p.2 (MvPolynomial.X v)) (bidet R Sprev T)
    constructor
    · intro e' he'
      rcases Finset.mem_union.1 (MvPolynomial.support_add he') with h1 | h2
      · rw [mul_assoc] at h1
        rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ h1) with ⟨e₁, he₁, e₂, he₂, rfl⟩
        have he₁' : e₁ = ePrev := by simpa using MvPolynomial.support_monomial_subset he₁
        rcases hbid_step.1 e₂ (mem_support_of_C_mul he₂) with ⟨d, hd, rfl⟩
        subst he₁'
        refine ⟨fun j hj => ?_, ?_⟩
        · have hne : v ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp [v] at this; omega
          simp [ePrev, prefixTraceExp, show ¬ j.1 < k by omega,
            Finsupp.single_eq_of_ne hne.symm]
        · change MonomialOrder.lex.toSyn (ePrev + Finsupp.single v d) ≤
            MonomialOrder.lex.toSyn eNext
          rw [heNext]
          rcases eq_or_lt_of_le hd with rfl | hlt
          · exact le_rfl
          · apply le_of_lt
            rw [MonomialOrder.lex_lt_iff]
            refine ⟨v, fun j hj => ?_, ?_⟩
            · have hne : j ≠ v := ne_of_lt hj
              simp [Finsupp.single_eq_of_ne hne]
            · simpa using hlt
      · exact ⟨(hrest_apply_lt e' h2).1, le_of_lt (hrest_apply_lt e' h2).2⟩
    · change ((MvPolynomial.monomial ePrev 1 *
          MvPolynomial.C ((sgnPrev : ℤ) : MvPolynomial (Fin n × Fin m) R) * Qstep).coeff eNext) +
          ((applyElemPoly p.1 p.2 v rest).coeff eNext) = _
      have hrest0 : (applyElemPoly p.1 p.2 v rest).coeff eNext = 0 := by
        by_contra hne
        exact lt_irrefl _ (hrest_apply_lt eNext (MvPolynomial.mem_support_iff.2 hne)).2
      rw [hrest0, add_zero, mul_assoc, heNext, MvPolynomial.coeff_monomial_mul', one_mul,
        MvPolynomial.coeff_C_mul]
      simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]
      rw [hbid_step.2, hSnext_eq]
      have hsgn_eq : (((List.finRange (k + 1)).map fun (j : Fin (k + 1)) =>
          let q : Fin n × Fin n := (orderedPairs n)[j.1]'(Nat.lt_of_lt_of_le j.2 hk)
          tabSubSign q.1 q.2 (applySubList ((orderedPairs n).take j.1) S)).prod : ℤˣ) =
          sgnPrev * tabSubSign p.1 p.2 Sprev := by
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton]
        congr 1
        simp only [sgnPrev, List.map_map]; rfl
      rw [hsgn_eq, Units.val_mul, Int.cast_mul]
      ring

/-- Non-dependent canonical tableau `K_σ` with entries in `Fin n` (truncating any part `> n`). -/
@[expose] def canonTab (n : ℕ) (σ : List ℕ) : List (List (Fin n)) :=
  σ.map fun len => (List.finRange (min len n)).map fun i =>
    ⟨i.1, lt_of_lt_of_le i.2 (min_le_right len n)⟩

theorem canonTab_def (n : ℕ) (σ : List ℕ) :
    canonTab n σ =
      σ.map fun len => (List.finRange (min len n)).map fun i =>
        ⟨i.1, lt_of_lt_of_le i.2 (min_le_right len n)⟩ := rfl

theorem canonTab_eq_stdCanonTab {n : ℕ} (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) :
    canonTab n σ = stdCanonTab σ hσ := by
  induction σ with
  | nil => rfl
  | cons k σ' ih =>
    have hk : k ≤ n := hσ k (List.mem_cons_self ..)
    have hσ' : ∀ x ∈ σ', x ≤ n := fun x hx => hσ x (List.mem_cons_of_mem _ hx)
    simp only [canonTab, stdCanonTab_def, List.attach_cons, List.map_cons, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · apply List.ext_getElem (by simp [min_eq_left hk])
      intro a ha₁ ha₂
      apply Fin.ext
      simp
    · have ih' := ih hσ'
      simp only [canonTab, stdCanonTab_def] at ih'
      rw [ih', List.map_map]
      rfl

theorem tabShape_canonTab {n : ℕ} {σ : List ℕ} (hσ : ∀ x ∈ σ, x ≤ n) :
    tabShape (canonTab n σ) = σ := by
  rw [canonTab_eq_stdCanonTab σ hσ, tabShape_stdCanonTab]

theorem isConjSemistandard_canonTab {n : ℕ} {σ : List ℕ}
    (hpart : IsPartition σ) (hσ : ∀ x ∈ σ, x ≤ n) :
    IsConjSemistandard (canonTab n σ) := by
  rw [canonTab_eq_stdCanonTab σ hσ]
  exact isConjSemistandard_stdCanonTab hpart hσ

theorem tabShape_le_of_isConjSemistandard {n : ℕ} {S : List (List (Fin n))}
    (hcss : IsConjSemistandard S) : ∀ x ∈ tabShape S, x ≤ n := by
  intro x hx
  simp only [tabShape_def, List.mem_map] at hx
  rcases hx with ⟨r, hr, rfl⟩
  have hnd : r.Nodup := (hcss.2.1 r hr).imp ne_of_lt
  have hle : r.length ≤ Fintype.card (Fin n) := by
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ r.toFinset
  simpa using hle

/-- Single-bideterminant action of `leftTransformMat R n` (`M(Λ)`): every monomial `e` in
`evalLeftPoly (leftTransformMat R n) (bidet R S T)` satisfies `e ≼[lex] traceExp S`, and its
coefficient at `traceExp S` is `(compositeSign S : ℤ) * bidet R (canonTab n (tabShape S)) T`. -/
theorem evalLeftPoly_leftTransformMat_bidet {R : Type*} [CommRing R] {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m)))
    (hshape : tabShape S = tabShape T) (hcss : IsConjSemistandard S) :
    let P := evalLeftPoly (leftTransformMat R n) (bidet R S T)
    (∀ e ∈ P.support, e ≼[MonomialOrder.lex] traceExp S) ∧
    P.coeff (traceExp S) =
      ((compositeSign S : ℤ) : MvPolynomial (Fin n × Fin m) R) *
        bidet R (canonTab n (tabShape S)) T := by
  have hrev_eq : leftTransformMat R n =
      prefixElemMat R n (orderedPairs n).length le_rfl *
        (revMat (S := R) n).map MvPolynomial.C := by
    unfold leftTransformMat
    congr 1
    ext a b
    simp [revMat_def, Matrix.map_apply]
  have hmap_eq : evalLeftPoly (leftTransformMat R n) (bidet R S T) =
      mapCoeffSubstLeft (revMat (S := R) n)
        (evalLeftPoly (prefixElemMat R n (orderedPairs n).length le_rfl) (bidet R S T)) := by
    rw [hrev_eq, mapCoeffSubstLeft_evalLeftPoly]
  have hpre := evalLeftPoly_prefixElemMat_bidet (R := R) S T hshape hcss
    (orderedPairs n).length le_rfl
  have heTop : prefixTraceExp (orderedPairs n).length S = traceExp S := by
    ext j; simp [prefixTraceExp]
  have hbd : ∀ x ∈ tabShape S, x ≤ n := tabShape_le_of_isConjSemistandard hcss
  have hcomp : applySubList ((orderedPairs n).take (orderedPairs n).length) S =
      revCanonTableau n (tabShape S) hbd := by
    rw [List.take_length]
    exact compositeSub_eq_revCanon hcss
  have hlen_ST : (tabShape S).length = T.length := by
    have := congrArg List.length hshape
    simpa [tabShape_def] using this
  dsimp only at hpre ⊢
  rw [hmap_eq]
  constructor
  · intro e he
    have he_pre : e ∈ (evalLeftPoly (prefixElemMat R n (orderedPairs n).length le_rfl)
        (bidet R S T)).support := MvPolynomial.support_map_subset _ _ he
    simpa [heTop] using (hpre.1 e he_pre).2
  · unfold mapCoeffSubstLeft
    rw [MvPolynomial.coeff_map, ← heTop, hpre.2, hcomp]
    let sgn0 : ℤˣ := ((List.finRange (orderedPairs n).length).map
      fun (j : Fin (orderedPairs n).length) =>
        let p : Fin n × Fin n := (orderedPairs n)[j.1]'j.2
        tabSubSign p.1 p.2 (applySubList ((orderedPairs n).take j.1) S)).prod
    change substLeftMat (revMat (S := R) n)
      (((sgn0 : ℤ) : MvPolynomial (Fin n × Fin m) R) *
        bidet R (revCanonTableau n (tabShape S) hbd) T) = _
    rw [map_mul, map_intCast, substLeftMat_revMat_bidet_revCanon (tabShape S) hbd T hlen_ST,
      ← canonTab_eq_stdCanonTab _ hbd]
    have hCint : MvPolynomial.C ((revTabSign (tabShape S) : ℤ) : R) =
        ((revTabSign (tabShape S) : ℤ) : MvPolynomial (Fin n × Fin m) R) := by simp
    rw [hCint]
    simp only [compositeSign, sgn0, Units.val_mul, Int.cast_mul, Fin.getElem_fin]
    ring

/-- Top-monomial coefficient theorem for the left transform `M(Λ)` (`lem:row/col transform`,
left half): for any finite nonempty combination `f = ∑_{k ∈ s} α_k (S_k | T_k)` of standard
bideterminants, let `eMax` be the lex-maximum of `traceExp S_k` over `k ∈ s` and
`A = {k ∈ s | traceExp S_k = eMax}`. Then `A` is nonempty, every monomial in
`evalLeftPoly (leftTransformMat R n) f` is `≼[lex] eMax`, and its coefficient at `eMax` is
`∑_{k ∈ A} C ((compositeSign (S k) : ℤ) * α k) * (K_{σ_k} | T_k)`. -/
theorem row_transform_top_coeff {R : Type*} [CommRing R] {n m : ℕ} {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (α : ι → R)
    (S : ι → List (List (Fin n))) (T : ι → List (List (Fin m)))
    (hstd : ∀ k ∈ s, IsStandardBitableau (S k) (T k)) :
    let eMax : Fin (orderedPairs n).length →₀ ℕ :=
      MonomialOrder.lex.toSyn.symm
        (s.sup' hs fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
    let A : Finset ι := s.filter fun k => traceExp (S k) = eMax
    let F := evalLeftPoly (leftTransformMat R n)
      (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k))
    A.Nonempty ∧
    (∀ e ∈ F.support, e ≼[MonomialOrder.lex] eMax) ∧
    F.coeff eMax = ∑ k ∈ A,
      MvPolynomial.C (((compositeSign (S k) : ℤ) : R) * α k) *
        bidet R (canonTab n (tabShape (S k))) (T k) := by
  classical
  dsimp only
  set eMax := MonomialOrder.lex.toSyn.symm
    (s.sup' hs fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
  set A := s.filter fun k => traceExp (S k) = eMax
  have hle_max : ∀ k ∈ s, traceExp (S k) ≼[MonomialOrder.lex] eMax := by
    intro k hk
    simp only [eMax]
    exact Finset.le_sup' (fun k => MonomialOrder.lex.toSyn (traceExp (S k))) hk
  have hA_ne : A.Nonempty := by
    obtain ⟨k₀, hk₀, hEq⟩ := Finset.exists_mem_eq_sup' hs
      (fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
    refine ⟨k₀, Finset.mem_filter.2 ⟨hk₀, ?_⟩⟩
    apply MonomialOrder.lex.toSyn.injective
    simp only [eMax]
    exact hEq.symm
  have hF_sum : evalLeftPoly (leftTransformMat R n)
      (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k)) =
      ∑ k ∈ s, MvPolynomial.C (MvPolynomial.C (α k)) *
        evalLeftPoly (leftTransformMat R n) (bidet R (S k) (T k)) := by
    simp only [evalLeftPoly, map_sum, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  refine ⟨hA_ne, ?_, ?_⟩
  · intro e he
    rw [hF_sum] at he
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he) with ⟨k, hk, hek⟩
    have hek' := mem_support_of_C_mul hek
    have h1 := (evalLeftPoly_leftTransformMat_bidet (R := R) (S k) (T k)
      (hstd k hk).1 (hstd k hk).2.1).1 e hek'
    exact le_trans h1 (hle_max k hk)
  · rw [hF_sum, MvPolynomial.coeff_sum, ← Finset.sum_filter_add_sum_filter_not s
      (fun k => traceExp (S k) = eMax)]
    have hzero : ∑ k ∈ s.filter (fun k => ¬ traceExp (S k) = eMax),
        (MvPolynomial.C (MvPolynomial.C (α k)) *
          evalLeftPoly (leftTransformMat R n) (bidet R (S k) (T k))).coeff eMax = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_filter] at hk
      rw [MvPolynomial.coeff_C_mul]
      have h0 : (evalLeftPoly (leftTransformMat R n) (bidet R (S k) (T k))).coeff eMax = 0 := by
        by_contra hne
        have hle := (evalLeftPoly_leftTransformMat_bidet (R := R) (S k) (T k)
          (hstd k hk.1).1 (hstd k hk.1).2.1).1 eMax (MvPolynomial.mem_support_iff.2 hne)
        have hge := hle_max k hk.1
        exact hk.2 (MonomialOrder.lex.toSyn.injective (le_antisymm hge hle))
      rw [h0, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [MvPolynomial.coeff_C_mul, ← hk.2,
      (evalLeftPoly_leftTransformMat_bidet (R := R) (S k) (T k)
        (hstd k hk.1).1 (hstd k hk.1).2.1).2]
    simp only [map_mul, map_intCast]
    ring

/-- Right polynomial transform `f(X * N)` in `(R[X])[Ξ]`. -/
@[expose] noncomputable def evalRightPoly {R : Type*} [CommRing R] {n m L : ℕ}
    (N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)) :
    MvPolynomial (Fin n × Fin m) R →+*
      MvPolynomial (Fin L) (MvPolynomial (Fin n × Fin m) R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun p => ∑ l : Fin m,
      (N l p.2).map MvPolynomial.C * MvPolynomial.C (MvPolynomial.X (p.1, l)))

theorem evalRightPoly_def {R : Type*} [CommRing R] {n m L : ℕ}
    (N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R)) :
    evalRightPoly (n := n) N =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (fun p => ∑ l : Fin m,
          (N l p.2).map MvPolynomial.C * MvPolynomial.C (MvPolynomial.X (p.1, l))) := rfl

theorem evalRightPoly_transpose_eq_swap {R : Type*} [CommRing R] {n m L : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin L) R))
    (f : MvPolynomial (Fin n × Fin m) R) :
    evalRightPoly (n := n) Mᵀ f =
      MvPolynomial.map (MvPolynomial.rename Prod.swap).toRingHom
        (evalLeftPoly M (MvPolynomial.rename Prod.swap f)) := by
  have hmap_c : ∀ q : MvPolynomial (Fin L) R,
      MvPolynomial.map (MvPolynomial.rename (R := R) (σ := Fin m × Fin n) Prod.swap).toRingHom
        (q.map MvPolynomial.C) = q.map MvPolynomial.C := by
    intro q
    rw [MvPolynomial.map_map]
    exact congrArg (fun φ => MvPolynomial.map φ q) (RingHom.ext fun r => by simp)
  have h : evalRightPoly (n := n) Mᵀ =
      (MvPolynomial.map (MvPolynomial.rename Prod.swap).toRingHom).comp
        ((evalLeftPoly (m := n) M).comp (MvPolynomial.rename Prod.swap).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evalRightPoly, evalLeftPoly]
    · intro ⟨a, b⟩
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change evalRightPoly (n := n) Mᵀ (MvPolynomial.X (a, b)) =
        MvPolynomial.map (MvPolynomial.rename Prod.swap).toRingHom
          (evalLeftPoly (m := n) M (MvPolynomial.rename Prod.swap (MvPolynomial.X (a, b))))
      rw [MvPolynomial.rename_X, Prod.swap_prod_mk]
      simp only [evalRightPoly, evalLeftPoly, MvPolynomial.eval₂Hom_X', Matrix.transpose_apply,
        map_sum, map_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hmap_c (M b l), MvPolynomial.map_C]
      change _ = _ * MvPolynomial.C (MvPolynomial.rename Prod.swap (MvPolynomial.X (l, a)))
      rw [MvPolynomial.rename_X, Prod.swap_prod_mk]
  exact congrArg (fun φ => φ f) h

/-- Top-monomial coefficient theorem for the right transform `N(Ξ) = M(Ξ)ᵀ`
(`lem:row/col transform`, right half): derived directly by transpose symmetry from
`row_transform_top_coeff`. -/
theorem col_transform_top_coeff {R : Type*} [CommRing R] {n m : ℕ} {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (α : ι → R)
    (S : ι → List (List (Fin n))) (T : ι → List (List (Fin m)))
    (hstd : ∀ k ∈ s, IsStandardBitableau (S k) (T k)) :
    let eMax : Fin (orderedPairs m).length →₀ ℕ :=
      MonomialOrder.lex.toSyn.symm
        (s.sup' hs fun k => MonomialOrder.lex.toSyn (traceExp (T k)))
    let B : Finset ι := s.filter fun k => traceExp (T k) = eMax
    let G := evalRightPoly (rightTransformMat R m)
      (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k))
    B.Nonempty ∧
    (∀ e ∈ G.support, e ≼[MonomialOrder.lex] eMax) ∧
    G.coeff eMax = ∑ k ∈ B,
      MvPolynomial.C (((compositeSign (T k) : ℤ) : R) * α k) *
        bidet R (S k) (canonTab m (tabShape (T k))) := by
  classical
  have hstd' : ∀ k ∈ s, IsStandardBitableau (T k) (S k) := fun k hk =>
    ⟨(hstd k hk).1.symm, (hstd k hk).2.2, (hstd k hk).2.1⟩
  have hrow := row_transform_top_coeff (R := R) s hs α T S hstd'
  have hswap : MvPolynomial.rename Prod.swap
      (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k)) =
      ∑ k ∈ s, MvPolynomial.C (α k) * bidet R (T k) (S k) := by
    simp [map_sum, map_mul, rename_swap_bidet]
  dsimp only at hrow ⊢
  rw [rightTransformMat, evalRightPoly_transpose_eq_swap, hswap]
  refine ⟨hrow.1, ?_, ?_⟩
  · intro e he
    exact hrow.2.1 e (MvPolynomial.support_map_subset _ _ he)
  · rw [MvPolynomial.coeff_map, hrow.2.2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change MvPolynomial.rename Prod.swap
      (MvPolynomial.C (((compositeSign (T k) : ℤ) : R) * α k) *
        bidet R (canonTab m (tabShape (T k))) (S k)) = _
    rw [map_mul, MvPolynomial.rename_C, rename_swap_bidet]

/-- **Compiling witness for the omitted sign in `lem:row/col transform` (Andrews–Forbes, L1326).**
For `n = m = 2` and `f(X) = ([0, 1] | [0, 1])(X) = det(X)`, `M(Λ) = E_{0,1}(λ) · J_2` has
`det(M(Λ)) = -1`, so `LC(f(M(Λ) X)) = -(K_{[2]} | K_{[2]})(X) ≠ (K_{[2]} | K_{[2]})(X)` over `ℤ`. -/
theorem row_transform_sign_counterexample :
    let S : List (List (Fin 2)) := [[0, 1]]
    let F := evalLeftPoly (leftTransformMat ℤ 2) (bidet ℤ S S)
    F.coeff (traceExp S) = - bidet ℤ (canonTab 2 [2]) S ∧
    F.coeff (traceExp S) ≠ bidet ℤ (canonTab 2 [2]) S := by
  let S : List (List (Fin 2)) := [[0, 1]]
  have hstd : IsStandardBitableau S S := by
    refine ⟨rfl, ?_, ?_⟩ <;>
    · refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
      · intro r hr; simp only [S, List.mem_singleton] at hr; subst hr; decide
      · intro i₁ i₂ h₁ h₂ hle j hj₁ hj₂
        have : i₁ = 0 := by simp [S] at h₁; omega
        have : i₂ = 0 := by simp [S] at h₂; omega
        subst_vars; exact le_rfl
  have hres := evalLeftPoly_leftTransformMat_bidet (R := ℤ) S S rfl hstd.2.1
  have hsgn : compositeSign S = -1 := by decide
  have hsh : tabShape S = [2] := rfl
  have hEq : (evalLeftPoly (leftTransformMat ℤ 2) (bidet ℤ S S)).coeff (traceExp S) =
      - bidet ℤ (canonTab 2 [2]) S := by
    rw [hres.2, hsgn, hsh]
    simp
  refine ⟨hEq, ?_⟩
  rw [hEq]
  intro hneg
  have hev := congrArg
    (MvPolynomial.eval fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (1 : ℤ) else 0) hneg
  have h1 : MvPolynomial.eval (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (1 : ℤ) else 0)
      (bidet ℤ (canonTab 2 [2]) S) = 1 := by
    have hcanon : canonTab 2 [2] = S := by decide
    rw [hcanon]
    simp only [S, bidet_cons, bidet_nil, mul_one, rowMinor_def, List.length_cons, List.length_nil,
      ↓reduceDIte]
    rw [RingHom.map_det, Matrix.det_fin_two]
    simp
  rw [map_neg, h1] at hev
  omega

/-- **Compiling witness for the untransposed `E_{i,j}` in `N(Ξ)`
(`lem:row/col transform`, L1408).** Right multiplication `X * E_{0,1}(z)` leaves column `0`
unchanged rather than adding `z · col 1` to `col 0`; taking `E_{0,1}(z)ᵀ` gives the intended
column operation `X_{0,0} + z · X_{0,1}`. -/
theorem col_transform_untransposed_counterexample :
    substRightMat (elemMat 2 (0 : Fin 2) 1 (1 : ℤ)) (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2))) =
      MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) ∧
    substRightMat (elemMat 2 (0 : Fin 2) 1 (1 : ℤ))ᵀ (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2))) =
      MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) + MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)) := by
  constructor
  · simp [substRightMat_def, elemMat_def, Matrix.transvection, Fin.sum_univ_two]
  · simp [substRightMat_def, elemMat_def, Matrix.transvection, Fin.sum_univ_two]

end RowColTransform

end Papers.arxiv_2112_00792

