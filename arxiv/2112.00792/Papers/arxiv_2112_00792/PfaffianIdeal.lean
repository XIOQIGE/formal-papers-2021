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

public import Papers.arxiv_2112_00792.PfaffianTransform

import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pfaffian Straightening Basis, Ideal Width, and Single-Monomial Sparsification

This module proves over every commutative ring `R` (`arXiv:2112.00792`, §2.6 and §4.1):

1. **Full Pfaffian Straightening Basis (`thm:pfaff straightening`)**: standard Pfaffian monomials
   are `R`-linearly independent (`standardPfaff_linearIndependent`) and form a free `R`-module
   basis (`pfaffianBasis`) of `MvPolynomial (StrictUpper m) R`.
2. **Pfaffian Ideal Width (`cor:pfaff ideal width`)**: `f ∈ pfaffianIdeal R m r` if and only if
   every standard Pfaffian monomial in the unique expansion of `f` has width at least `2r`.
3. **Single-Pfaffian Border Degeneration (`prop:sparsify pfaffian`)**: every nonzero
   `f ∈ pfaffianIdeal R m r` degenerates under an invertible congruence `X ↦ M(T) X M(T)ᵀ` with
   `M(T) ∈ GL_m(R[T; T⁻¹])` to `T^q · α · [K_σ](X) + O(T^{q+1})` with `α ≠ 0` and width `≥ 2r`.
-/

public section

namespace Papers.arxiv_2112_00792

open scoped BigOperators Matrix LaurentPolynomial MonomialOrder
open MvPolynomial Matrix

section SymplecticDiagonalAndBasis

/-! ### 1. Symplectic Diagonal Evaluation and Full Pfaffian Basis (`thm:pfaff straightening`) -/

/-- Specialize the `m × m` generic skew-symmetric matrix `X` to the block-diagonal symplectic
matrix with `2 × 2` blocks `[[0, Y_t], [-Y_t, 0]]` on indices `(2t, 2t + 1)` for `t < m / 2`. -/
noncomputable def sympDiagEval (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (StrictUpper m) R →ₐ[R] MvPolynomial (Fin (m / 2)) R :=
  MvPolynomial.aeval fun p =>
    if h : p.1.1.1 % 2 = 0 ∧ p.1.2.1 = p.1.1.1 + 1 then
      MvPolynomial.X ⟨p.1.1.1 / 2, by have := p.1.2.2; omega⟩
    else 0

/-- Helper: Pfaffian of the `2k × 2k` block-diagonal symplectic matrix with weights
`w 0, ..., w (k-1)` equals `∏ t : Fin k, w t`. -/
private theorem pfaffian_sympDiag_aux {S : Type*} [CommRing S] :
    ∀ (k : ℕ) (w : Fin k → S),
      pfaffian k (Matrix.of fun (a b : Fin (2 * k)) =>
        if h : a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then w ⟨a.1 / 2, by omega⟩
        else if h' : b.1 % 2 = 0 ∧ a.1 = b.1 + 1 then -w ⟨b.1 / 2, by omega⟩
        else 0) = ∏ t : Fin k, w t
  | 0, _ => by simp [pfaffian]
  | k + 1, w => by
    rw [pfaffian, Fin.prod_univ_succ]
    rw [Finset.sum_eq_single (0 : Fin (2 * k + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.val_succ,
        Nat.zero_mod, zero_add, and_self, ↓reduceDIte, Nat.zero_div]
      congr 1
      have hsub : (Matrix.of fun (a b : Fin (2 * (k + 1))) =>
            if h : a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then w ⟨a.1 / 2, by omega⟩
            else if h' : b.1 % 2 = 0 ∧ a.1 = b.1 + 1 then -w ⟨b.1 / 2, by omega⟩
            else 0).submatrix (deleteZeroAnd 0) (deleteZeroAnd 0) =
          Matrix.of fun (a b : Fin (2 * k)) =>
            if h : a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then w ⟨a.1 / 2 + 1, by omega⟩
            else if h' : b.1 % 2 = 0 ∧ a.1 = b.1 + 1 then -w ⟨b.1 / 2 + 1, by omega⟩
            else 0 := by
        ext a b
        have hdz : ∀ x : Fin (2 * k), (deleteZeroAnd 0 x).1 = x.1 + 2 := fun x => by
          simp [deleteZeroAnd_def]
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hdz]
        split_ifs <;>
          first
          | omega
          | rfl
          | (congr 1; exact Fin.ext (by dsimp; omega))
          | (congr 2; exact Fin.ext (by dsimp; omega))
      rw [hsub]
      exact pfaffian_sympDiag_aux k (fun t => w t.succ)
    · intro j _ hj
      have hjv : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      have h0 : (Matrix.of fun (a b : Fin (2 * (k + 1))) =>
            if h : a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then w ⟨a.1 / 2, by omega⟩
            else if h' : b.1 % 2 = 0 ∧ a.1 = b.1 + 1 then -w ⟨b.1 / 2, by omega⟩
            else 0) 0 j.succ = 0 := by
        simp only [Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; simp only [Fin.val_zero, Fin.val_succ] at h1; omega
        · exfalso; simp only [Fin.val_zero, Fin.val_succ] at h2; omega
        · rfl
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating a canonical Pfaffian monomial `[K_σ](X)` under `sympDiagEval R m` yields the single
monomial `Y^{conjVec (m / 2) (σ.map (· / 2))}` for every even-part list `σ` with all parts `≤ m`.
-/
theorem sympDiagEval_canonPfaffMonomial {R : Type*} [CommRing R] {m : ℕ}
    {σ : List ℕ} (hσm : ∀ x ∈ σ, x ≤ m) (hσev : ∀ x ∈ σ, x % 2 = 0) :
    sympDiagEval R m (pfaffMonomial R (canonTab m σ)) =
      MvPolynomial.monomial (conjVec (m / 2) (σ.map (· / 2))) 1 := by
  induction σ with
  | nil =>
    simp only [canonTab_def, List.map_nil, pfaffMonomial_nil, map_one]
    have h0 : conjVec (m / 2) [] = (0 : Fin (m / 2) →₀ ℕ) := by ext j; simp [conjVec_def]
    rw [h0]; simp
  | cons len σ' ih =>
    have hlen_m : len ≤ m := hσm len (List.mem_cons_self ..)
    have hlen_ev : len % 2 = 0 := hσev len (List.mem_cons_self ..)
    have hσ'm : ∀ x ∈ σ', x ≤ m := fun x hx => hσm x (List.mem_cons_of_mem _ hx)
    have hσ'ev : ∀ x ∈ σ', x % 2 = 0 := fun x hx => hσev x (List.mem_cons_of_mem _ hx)
    obtain ⟨k, rfl⟩ : ∃ k, len = 2 * k := ⟨len / 2, by omega⟩
    let rCan : List (Fin m) := (List.finRange (min (2 * k) m)).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (min_le_right (2 * k) m)⟩
    have hcons : canonTab m (2 * k :: σ') = rCan :: canonTab m σ' := rfl
    rw [hcons, pfaffMonomial_cons, map_mul, ih hσ'm hσ'ev]
    have hmin : min (2 * k) m = 2 * k := min_eq_left hlen_m
    have hlen : rCan.length = 2 * k := by simp [rCan, hmin]
    have hpf : sympDiagEval R m (pfaffList (genericSkewMatrix R m) rCan) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin (m / 2) =>
          if j.1 < k then 1 else 0) 1 := by
      change (sympDiagEval R m).toRingHom (pfaffList (genericSkewMatrix R m) rCan) = _
      rw [← pfaffList_map (sympDiagEval R m).toRingHom, pfaffList_of_even _ rCan hlen]
      let w : Fin k → MvPolynomial (Fin (m / 2)) R := fun t => MvPolynomial.X ⟨t.1, by omega⟩
      have hmat : ((genericSkewMatrix R m).map (sympDiagEval R m).toRingHom).submatrix
          (fun i : Fin (2 * k) => rCan[i.1]'(by omega))
          (fun i : Fin (2 * k) => rCan[i.1]'(by omega)) =
          Matrix.of fun (a b : Fin (2 * k)) =>
            if h : a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then w ⟨a.1 / 2, by omega⟩
            else if h' : b.1 % 2 = 0 ∧ a.1 = b.1 + 1 then -w ⟨b.1 / 2, by omega⟩
            else 0 := by
        refine Matrix.ext fun a b => ?_
        have ha : (rCan[a.1]'(by omega)).1 = a.1 := by simp [rCan]
        have hb : (rCan[b.1]'(by omega)).1 = b.1 := by simp [rCan]
        simp only [Matrix.submatrix_apply, Matrix.map_apply, genericSkewMatrix_def, Matrix.of_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        by_cases hab : a.1 < b.1
        · have hlt : rCan[a.1]'(by omega) < rCan[b.1]'(by omega) := Fin.lt_def.2 (by omega)
          simp only [hlt, ↓reduceDIte, sympDiagEval, MvPolynomial.aeval_X, ha, hb]
          split_ifs <;> first | rfl | omega
        · by_cases hba : b.1 < a.1
          · have hlt1 : ¬ rCan[a.1]'(by omega) < rCan[b.1]'(by omega) :=
              not_lt.2 (Fin.le_def.2 (by omega))
            have hlt2 : rCan[b.1]'(by omega) < rCan[a.1]'(by omega) := Fin.lt_def.2 (by omega)
            simp only [hlt1, hlt2, ↓reduceDIte, map_neg, sympDiagEval, MvPolynomial.aeval_X, ha, hb]
            split_ifs <;> first | rfl | omega | simp
          · have heq : a.1 = b.1 := by omega
            have hlt1 : ¬ rCan[a.1]'(by omega) < rCan[b.1]'(by omega) :=
              not_lt.2 (Fin.le_def.2 (by omega))
            have hlt2 : ¬ rCan[b.1]'(by omega) < rCan[a.1]'(by omega) :=
              not_lt.2 (Fin.le_def.2 (by omega))
            simp only [hlt1, hlt2, ↓reduceDIte, map_zero]
            split_ifs <;> first | rfl | omega
      rw [hmat, pfaffian_sympDiag_aux k w]
      dsimp only [w]
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      have hsupp : (Finsupp.equivFunOnFinite.symm fun j : Fin (m / 2) =>
          if j.1 < k then 1 else 0).support =
          Finset.univ.image fun i : Fin k => (⟨i.1, by omega⟩ : Fin (m / 2)) := by
        ext j
        simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hj
          have hj' : (if j.1 < k then 1 else 0) ≠ 0 := by simpa using hj
          have hjk : j.1 < k := by by_contra h; simp [h] at hj'
          exact ⟨⟨j.1, hjk⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; simp [i.2]
      rw [hsupp, Finset.prod_image]
      · refine Finset.prod_congr rfl fun i _ => by simp [i.2]
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
    rw [hpf, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun u => MvPolynomial.monomial u (1 : R)) ?_
    ext j
    simp only [conjVec_def, Finsupp.add_apply, List.map_cons, List.filter_cons]
    have hdiv : 2 * k / 2 = k := by omega
    rw [hdiv]
    change (if j.1 < k then 1 else 0) + ((σ'.map (· / 2)).filter fun x => decide (j.1 < x)).length =
      (if decide (j.1 < k) = true then k :: (σ'.map (· / 2)).filter fun x => decide (j.1 < x)
        else (σ'.map (· / 2)).filter fun x => decide (j.1 < x)).length
    by_cases hjk : j.1 < k <;> simp [hjk]; omega

/-- **Linear independence of standard Pfaffian monomials (`thm:pfaff straightening`, independence
part)** over every commutative ring `R`. -/
theorem standardPfaff_linearIndependent {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (α : ι → R) (S : ι → List (List (Fin m)))
    (hstd : ∀ k ∈ s, IsStandardPfaffTab (S k))
    (hinj : Set.InjOn S (s : Set ι))
    (hsum : ∑ k ∈ s, MvPolynomial.C (α k) * pfaffMonomial R (S k) = 0) :
    ∀ k ∈ s, α k = 0 := by
  classical
  let s' := s.filter fun k => α k ≠ 0
  suffices hs' : s' = ∅ by
    intro k hk
    by_contra hne
    have : k ∈ s' := Finset.mem_filter.2 ⟨hk, hne⟩
    rw [hs'] at this; simp at this
  by_contra hne_empty
  have hs'_ne : s'.Nonempty := Finset.nonempty_iff_ne_empty.2 hne_empty
  have hsum' : ∑ k ∈ s', MvPolynomial.C (α k) * pfaffMonomial R (S k) = 0 := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun k => α k ≠ 0)]
    have h0 : ∑ k ∈ s.filter (fun k => ¬ α k ≠ 0),
        MvPolynomial.C (α k) * pfaffMonomial R (S k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hα : α k = 0 := not_not.1 (Finset.mem_filter.1 hk).2
      simp [hα]
    rw [h0, add_zero]
  have hstd' : ∀ k ∈ s', IsStandardPfaffTab (S k) := fun k hk => hstd k (Finset.mem_filter.1 hk).1
  have hrow := pfaffian_row_transform_top_coeff (R := R) s' hs'_ne α S hstd'
  set eMax := MonomialOrder.lex.toSyn.symm
    (s'.sup' hs'_ne fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
  set A := s'.filter fun k => traceExp (S k) = eMax
  have hA_ne : A.Nonempty := hrow.1
  have hA_sum : ∑ k ∈ A, MvPolynomial.C (((compositeSign (S k) : ℤ) : R) * α k) *
      pfaffMonomial R (canonTab m (tabShape (S k))) = 0 := by
    have h1 := hrow.2.2
    rw [hsum', map_zero] at h1
    simpa using h1.symm
  have hshape_inj : Set.InjOn (fun k => tabShape (S k)) (A : Set ι) := by
    intro k₁ hk₁ k₂ hk₂ hsh
    have hk₁' := (Finset.mem_filter.1 hk₁).1
    have hk₂' := (Finset.mem_filter.1 hk₂).1
    have htr : subCountTrace (orderedPairs m) (S k₁) = subCountTrace (orderedPairs m) (S k₂) :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hk₁).2.trans (Finset.mem_filter.1 hk₂).2.symm)
    have hS : S k₁ = S k₂ :=
      compositeSub_injective (hstd' k₁ hk₁').1 (hstd' k₂ hk₂').1 hsh htr
    exact hinj (Finset.mem_filter.1 hk₁').1 (Finset.mem_filter.1 hk₂').1 hS
  have hev := congrArg (sympDiagEval R m) hA_sum
  rw [map_zero, map_sum] at hev
  obtain ⟨k₀, hk₀⟩ := hA_ne
  have hbd : ∀ k ∈ A, ∀ x ∈ tabShape (S k), x ≤ m := fun k hk =>
    tabShape_le_of_isConjSemistandard (hstd' k (Finset.mem_filter.1 hk).1).1
  have hev_even : ∀ k ∈ A, ∀ x ∈ tabShape (S k), x % 2 = 0 := fun k hk x hx => by
    rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩
    exact (hstd' k (Finset.mem_filter.1 hk).1).2 r hr
  have hev_mon : ∀ k ∈ A,
      sympDiagEval R m (MvPolynomial.C (((compositeSign (S k) : ℤ) : R) * α k) *
        pfaffMonomial R (canonTab m (tabShape (S k)))) =
      MvPolynomial.monomial (conjVec (m / 2) ((tabShape (S k)).map (· / 2)))
        (((compositeSign (S k) : ℤ) : R) * α k) := by
    intro k hk
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      sympDiagEval_canonPfaffMonomial (hbd k hk) (hev_even k hk),
      MvPolynomial.C_mul_monomial, mul_one]
  have hsum_mon : ∑ k ∈ A,
      MvPolynomial.monomial (conjVec (m / 2) ((tabShape (S k)).map (· / 2)))
        (((compositeSign (S k) : ℤ) : R) * α k) = 0 := by
    rw [← hev]; exact Finset.sum_congr rfl fun k hk => (hev_mon k hk).symm
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (m / 2)) R =>
    p.coeff (conjVec (m / 2) ((tabShape (S k₀)).map (· / 2)))) hsum_mon
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hsingle : ∑ k ∈ A,
      (MvPolynomial.monomial (conjVec (m / 2) ((tabShape (S k)).map (· / 2)))
        (((compositeSign (S k) : ℤ) : R) * α k)).coeff
        (conjVec (m / 2) ((tabShape (S k₀)).map (· / 2))) =
      ((compositeSign (S k₀) : ℤ) : R) * α k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k hk hne
      rw [MvPolynomial.coeff_monomial]
      have hne_vec : conjVec (m / 2) ((tabShape (S k)).map (· / 2)) ≠
          conjVec (m / 2) ((tabShape (S k₀)).map (· / 2)) := by
        intro hEq
        have hhalf_part : ∀ j ∈ A, IsPartition ((tabShape (S j)).map (· / 2)) := by
          intro j hj
          have hp := (hstd' j (Finset.mem_filter.1 hj).1).1.1
          refine ⟨List.pairwise_map.2 (hp.1.imp fun h => Nat.div_le_div_right h), fun y hy => ?_⟩
          rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
          have hx_pos := hp.2 x hx
          have hx_ev := hev_even j hj x hx
          omega
        have hhalf_le : ∀ j ∈ A, ∀ y ∈ (tabShape (S j)).map (· / 2), y ≤ m / 2 := by
          intro j hj y hy
          rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
          exact Nat.div_le_div_right (hbd j hj x hx)
        have hhalf_eq : (tabShape (S k)).map (· / 2) = (tabShape (S k₀)).map (· / 2) :=
          conjVec_injective (hhalf_part k hk) (hhalf_part k₀ hk₀)
            (hhalf_le k hk) (hhalf_le k₀ hk₀) hEq
        have hsh_eq : tabShape (S k) = tabShape (S k₀) := by
          have hlen : (tabShape (S k)).length = (tabShape (S k₀)).length := by
            simpa using congrArg List.length hhalf_eq
          apply List.ext_getElem hlen
          intro u hu₁ hu₂
          have h1 := congrArg (fun l => l[u]?) hhalf_eq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hu₁,
            List.getElem?_eq_getElem hu₂, Option.map_some, Option.some.injEq] at h1
          have he1 := hev_even k hk _ (List.getElem_mem hu₁)
          have he2 := hev_even k₀ hk₀ _ (List.getElem_mem hu₂)
          omega
        exact hne (hshape_inj hk hk₀ hsh_eq)
      simp [hne_vec]
    · intro h; exact absurd hk₀ h
  rw [hsingle] at hcoeff
  have hu : IsUnit (((compositeSign (S k₀) : ℤ) : R)) :=
    (compositeSign (S k₀)).isUnit.map (Int.castRingHom R)
  have hα0 : α k₀ = 0 := hu.mul_right_eq_zero.1 hcoeff
  exact (Finset.mem_filter.1 (Finset.mem_filter.1 hk₀).1).2 hα0

/-- The subtype of standard Pfaffian tableaux on `Fin m`. -/
abbrev StandardPfaffTab (m : ℕ) := { S : List (List (Fin m)) // IsStandardPfaffTab S }

/-- **Theorem `thm:pfaff straightening` (De Concini–Procesi 1976)**: over every commutative ring
`R`, the standard Pfaffian monomials `{[S](X) | IsStandardPfaffTab S}` form a free `R`-module
basis of `MvPolynomial (StrictUpper m) R`. -/
noncomputable def pfaffianBasis (R : Type*) [CommRing R] (m : ℕ) :
    Module.Basis (StandardPfaffTab m) R (MvPolynomial (StrictUpper m) R) :=
  Module.Basis.mk
    (v := fun S : StandardPfaffTab m => pfaffMonomial R S.1)
    (by
      rw [linearIndependent_iff']
      intro s g hsum
      have hsum' : ∑ k ∈ s, MvPolynomial.C (g k) * pfaffMonomial R k.1 = 0 := by
        simpa [Algebra.smul_def] using hsum
      exact standardPfaff_linearIndependent s g (fun k => k.1)
        (fun k _ => k.2) (fun _ _ _ _ h => Subtype.ext h) hsum')
    (by
      intro f hf
      clear hf
      rcases pfaffian_span_all f with ⟨L, hL, rfl⟩
      induction L with
      | nil => exact Submodule.zero_mem _
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Submodule.add_mem _ ?_ (ih fun t ht => hL t (List.mem_cons_of_mem _ ht))
        have hhd : IsStandardPfaffTab hd.2 := hL hd (List.mem_cons_self ..)
        have hmem : pfaffMonomial R hd.2 ∈
            Submodule.span R (Set.range fun S : StandardPfaffTab m => pfaffMonomial R S.1) :=
          Submodule.subset_span ⟨⟨hd.2, hhd⟩, rfl⟩
        simpa [Algebra.smul_def] using Submodule.smul_mem _ hd.1 hmem)

theorem pfaffianBasis_apply {R : Type*} [CommRing R] {m : ℕ} (S : StandardPfaffTab m) :
    pfaffianBasis R m S = pfaffMonomial R S.1 := by
  simp [pfaffianBasis]

end SymplecticDiagonalAndBasis

section PfaffianIdealAndSparsification

/-! ### 2. Pfaffian Ideal Width (`cor:pfaff ideal width`) and Sparsification -/

/-- The Pfaffian ideal `I^{Pf}_{m, 2r} ⊆ R[X]` generated by all principal `2r × 2r` sub-Pfaffians
of the generic `m × m` skew-symmetric matrix `X`. -/
@[expose] noncomputable def pfaffianIdeal (R : Type*) [CommRing R] (m r : ℕ) :
    Ideal (MvPolynomial (StrictUpper m) R) :=
  Ideal.span { p | ∃ row : List (Fin m), row.length = 2 * r ∧
    p = pfaffList (genericSkewMatrix R m) row }

/-- **Corollary `cor:pfaff ideal width`** over every commutative ring `R`: for `r ≥ 1`,
`f ∈ pfaffianIdeal R m r` if and only if every standard Pfaffian monomial in the unique expansion
of `f` in `pfaffianBasis R m` has width `≥ 2 * r`. -/
theorem pfaffianIdeal_width {R : Type*} [CommRing R] {m r : ℕ} (hr : 1 ≤ r)
    (f : MvPolynomial (StrictUpper m) R) :
    f ∈ pfaffianIdeal R m r ↔
      ∀ S ∈ ((pfaffianBasis R m).repr f).support, 2 * r ≤ tabWidth S.1 := by
  classical
  have hmem_list : ∀ (w : ℕ) (M : List (StandardPfaffTab m →₀ R)),
      (∀ u ∈ M, ∀ T ∈ u.support, w ≤ tabWidth T.1) →
      ∀ T ∈ M.sum.support, w ≤ tabWidth T.1 := by
    intro w M
    induction M with
    | nil => intro _ T hT; simp at hT
    | cons u us ih =>
      intro hM T hT
      rw [List.sum_cons] at hT
      rcases Finset.mem_union.1 (Finsupp.support_add hT) with h1 | h2
      · exact hM u (List.mem_cons_self ..) T h1
      · exact ih (fun v hv => hM v (List.mem_cons_of_mem _ hv)) T h2
  have hmem_finset : ∀ (s : Finset (StandardPfaffTab m))
      (g : StandardPfaffTab m → (StandardPfaffTab m →₀ R)) (T),
      T ∈ (∑ i ∈ s, g i).support → ∃ i ∈ s, T ∈ (g i).support := by
    intro s g T hT
    induction s using Finset.induction_on with
    | empty => simp at hT
    | insert a s ha ih =>
      rw [Finset.sum_insert ha] at hT
      rcases Finset.mem_union.1 (Finsupp.support_add hT) with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · rcases ih h2 with ⟨i, hi, hTi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hTi⟩
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro p ⟨row, hlen, rfl⟩ S hS
      have hmul : pfaffList (genericSkewMatrix R m) row =
          pfaffList (genericSkewMatrix R m) row * 1 := (mul_one _).symm
      rw [hmul] at hS
      rcases pfaffian_mul_span_width (R := R) row (by omega) (by omega) 1 with ⟨L, hL, hEq⟩
      have hrepr_eq : pfaffList (genericSkewMatrix R m) row * 1 =
          (L.attach.map fun t => t.1.1 • pfaffianBasis R m ⟨t.1.2, (hL t.1 t.2).1⟩).sum := by
        rw [hEq]
        clear hEq hmul
        induction L with
        | nil => simp
        | cons hd tl ih =>
          rw [List.attach_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
          congr 1
          · rw [pfaffianBasis_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
          · rw [List.map_map]
            exact ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
      rw [hrepr_eq, map_list_sum] at hS
      refine hmem_list (2 * r) _ (fun u hu T hT => ?_) S hS
      rcases List.mem_map.1 hu with ⟨x, hx, rfl⟩
      rcases List.mem_map.1 hx with ⟨t, _, rfl⟩
      rw [map_smul, Module.Basis.repr_self] at hT
      have hTeq : T = ⟨t.1.2, (hL t.1 t.2).1⟩ := by
        have := Finsupp.support_smul (b := t.1.1)
          (g := Finsupp.single (⟨t.1.2, (hL t.1 t.2).1⟩ : StandardPfaffTab m) (1 : R)) hT
        exact Finset.mem_singleton.1 (Finsupp.support_single_subset this)
      rw [hTeq]
      exact hlen ▸ (hL t.1 t.2).2
    · intro S hS; simp at hS
    · intro x y _ _ ihx ihy S hS
      rw [map_add] at hS
      rcases Finset.mem_union.1 (Finsupp.support_add hS) with h1 | h2
      · exact ihx S h1
      · exact ihy S h2
    · intro a x _ ihx S hS
      have hx_sum : x = ∑ T ∈ ((pfaffianBasis R m).repr x).support,
          ((pfaffianBasis R m).repr x T) • pfaffianBasis R m T := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          ((pfaffianBasis R m).linearCombination_repr x).symm
      rw [smul_eq_mul, hx_sum, Finset.mul_sum, map_sum] at hS
      rcases hmem_finset _ _ S hS with ⟨T, hT, hST⟩
      have hTw : 2 * r ≤ tabWidth T.1 := ihx T hT
      let cT : R := (pfaffianBasis R m).repr x T
      change S ∈ ((pfaffianBasis R m).repr (a * (cT • pfaffianBasis R m T))).support at hST
      cases hTlist : T.1 with
      | nil => simp [hTlist, tabWidth_def] at hTw; omega
      | cons r₀ tl =>
        have hr₀_len : 2 * r ≤ r₀.length := by simpa [hTlist, tabWidth_def] using hTw
        have hr₀_ev : r₀.length % 2 = 0 := T.2.2 r₀ (hTlist ▸ List.mem_cons_self ..)
        have hTbasis : pfaffianBasis R m T = pfaffMonomial R (r₀ :: tl) := by
          rw [pfaffianBasis_apply, hTlist]
        have hterm : a * (cT • pfaffianBasis R m T) =
            pfaffList (genericSkewMatrix R m) r₀ *
              (a * MvPolynomial.C cT * pfaffMonomial R tl) := by
          rw [hTbasis, pfaffMonomial_cons, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
        rw [hterm] at hST
        rcases pfaffian_mul_span_width (R := R) r₀ hr₀_ev (by omega)
          (a * MvPolynomial.C cT * pfaffMonomial R tl) with ⟨L, hL, hEq⟩
        have hrepr_eq : pfaffList (genericSkewMatrix R m) r₀ *
            (a * MvPolynomial.C cT * pfaffMonomial R tl) =
            (L.attach.map fun t => t.1.1 • pfaffianBasis R m ⟨t.1.2, (hL t.1 t.2).1⟩).sum := by
          rw [hEq]
          clear hEq hterm
          induction L with
          | nil => simp
          | cons hd tl' ihL =>
            rw [List.attach_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
            congr 1
            · rw [pfaffianBasis_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
            · rw [List.map_map]
              exact ihL (fun t ht => hL t (List.mem_cons_of_mem _ ht))
        rw [hrepr_eq, map_list_sum] at hST
        refine hr₀_len.trans (hmem_list r₀.length _ (fun u hu U hU => ?_) S hST)
        rcases List.mem_map.1 hu with ⟨y, hy, rfl⟩
        rcases List.mem_map.1 hy with ⟨t, _, rfl⟩
        rw [map_smul, Module.Basis.repr_self] at hU
        have hUeq : U = ⟨t.1.2, (hL t.1 t.2).1⟩ := by
          have := Finsupp.support_smul (b := t.1.1)
            (g := Finsupp.single (⟨t.1.2, (hL t.1 t.2).1⟩ : StandardPfaffTab m) (1 : R)) hU
          exact Finset.mem_singleton.1 (Finsupp.support_single_subset this)
        rw [hUeq]
        exact (hL t.1 t.2).2
  · intro hwidth
    have hf_sum : f = ∑ S ∈ ((pfaffianBasis R m).repr f).support,
        ((pfaffianBasis R m).repr f S) • pfaffianBasis R m S := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((pfaffianBasis R m).linearCombination_repr f).symm
    rw [hf_sum]
    refine Ideal.sum_mem _ fun S hS => ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, pfaffianBasis_apply]
    refine Ideal.mul_mem_left _ _ ?_
    have hSw : 2 * r ≤ tabWidth S.1 := hwidth S hS
    cases hSlist : S.1 with
    | nil => simp [hSlist, tabWidth_def] at hSw; omega
    | cons r₀ tl =>
      rw [pfaffMonomial_cons]
      refine Ideal.mul_mem_right _ _ ?_
      have hr₀_len : 2 * r ≤ r₀.length := by simpa [hSlist, tabWidth_def] using hSw
      have hr₀_ev : r₀.length % 2 = 0 := S.2.2 r₀ (hSlist ▸ List.mem_cons_self ..)
      obtain ⟨k, hk⟩ : ∃ k, r₀.length = 2 * k := ⟨r₀.length / 2, by omega⟩
      have hkr : r ≤ k := by omega
      have hlap : ∀ (d : ℕ) (row : List (Fin m)),
          row.length = 2 * (r + d) →
            pfaffList (genericSkewMatrix R m) row ∈ pfaffianIdeal R m r := by
        intro d
        induction d with
        | zero =>
          intro row hrow
          exact Ideal.subset_span ⟨row, by simpa using hrow, rfl⟩
        | succ d ihd =>
          intro row hrow
          have hrow' : row.length = 2 * ((r + d) + 1) := by omega
          rw [pfaffList_of_even _ row hrow', pfaffian_succ]
          refine Ideal.sum_mem _ fun j _ => ?_
          refine Ideal.mul_mem_left _ _ ?_
          let subRow : List (Fin m) := (List.finRange (2 * (r + d))).map fun u =>
            row[(deleteZeroAnd j u).1]'(by omega)
          have hsub_len : subRow.length = 2 * (r + d) := by simp [subRow]
          have hsub_eq : pfaffian (r + d) (((genericSkewMatrix R m).submatrix
              (fun i : Fin (2 * ((r + d) + 1)) => row[i.1]'(by omega))
              (fun i : Fin (2 * ((r + d) + 1)) => row[i.1]'(by omega))).submatrix
              (deleteZeroAnd j) (deleteZeroAnd j)) =
              pfaffList (genericSkewMatrix R m) subRow := by
            rw [pfaffList_of_even _ subRow hsub_len]
            congr 1; ext u v; simp [subRow]
          rw [hsub_eq]
          exact ihd subRow hsub_len
      have hkd : r₀.length = 2 * (r + (k - r)) := by omega
      exact hlap (k - r) r₀ hkd

/-- Congruence evaluation of `f ∈ R[X]` at `M(T) * X * M(T)ᵀ` for a Laurent-polynomial matrix
`M(T) ∈ Matrix (Fin m) (Fin m) R[T; T⁻¹]`, producing a polynomial in `(R[X])[T; T⁻¹]`. -/
@[expose] noncomputable def evalCongrLaurent {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R[T;T⁻¹]) :
    MvPolynomial (StrictUpper m) R →+* (MvPolynomial (StrictUpper m) R)[T;T⁻¹] :=
  let mapC : R[T;T⁻¹] →+* (MvPolynomial (StrictUpper m) R)[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := R) (σ := StrictUpper m))
  MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp MvPolynomial.C) fun p =>
    ∑ k : Fin m, ∑ l : Fin m,
      mapC (M p.1.1 k * M p.1.2 l) * LaurentPolynomial.C (genericSkewMatrix R m k l)

theorem evalCongrLaurent_def {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R[T;T⁻¹]) :
    evalCongrLaurent M =
      MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp MvPolynomial.C) fun p =>
        ∑ k : Fin m, ∑ l : Fin m,
          AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := R) (σ := StrictUpper m))
            (M p.1.1 k * M p.1.2 l) *
            LaurentPolynomial.C (genericSkewMatrix R m k l) := rfl

/-- Action of `diagPowMat R m base` by congruence on a canonical Pfaffian monomial `[K_σ](X)`. -/
theorem evalCongrPoly_diagPowMat_canonPfaffMonomial {R : Type*} [CommRing R] {m base : ℕ}
    {σ : List ℕ} (hσm : ∀ x ∈ σ, x ≤ m) (hσev : ∀ x ∈ σ, x % 2 = 0) :
    evalCongrPoly (diagPowMat R m base) (pfaffMonomial R (canonTab m σ)) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) (baseWeight m base σ))
        (pfaffMonomial R (canonTab m σ)) := by
  induction σ with
  | nil =>
    have h0 : baseWeight m base [] = 0 := by simp [baseWeight_def]
    simp only [canonTab_def, List.map_nil, pfaffMonomial_nil, map_one, h0, Finsupp.single_zero]
    simp
  | cons len σ' ih =>
    have hlen_m : len ≤ m := hσm len (List.mem_cons_self ..)
    have hlen_ev : len % 2 = 0 := hσev len (List.mem_cons_self ..)
    have hσ'm : ∀ x ∈ σ', x ≤ m := fun x hx => hσm x (List.mem_cons_of_mem _ hx)
    have hσ'ev : ∀ x ∈ σ', x % 2 = 0 := fun x hx => hσev x (List.mem_cons_of_mem _ hx)
    obtain ⟨k, rfl⟩ : ∃ k, len = 2 * k := ⟨len / 2, by omega⟩
    let rCan : List (Fin m) := (List.finRange (min (2 * k) m)).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (min_le_right (2 * k) m)⟩
    have hcons : canonTab m (2 * k :: σ') = rCan :: canonTab m σ' := rfl
    rw [hcons, pfaffMonomial_cons, map_mul, ih hσ'm hσ'ev]
    have hmin : min (2 * k) m = 2 * k := min_eq_left hlen_m
    have hlen : rCan.length = 2 * k := by simp [rCan, hmin]
    have hpf : evalCongrPoly (diagPowMat R m base) (pfaffList (genericSkewMatrix R m) rCan) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) (∑ i : Fin (2 * k), base ^ i.1))
          (pfaffList (genericSkewMatrix R m) rCan) := by
      rw [← pfaffList_map (evalCongrPoly (diagPowMat R m base)), pfaffList_of_even _ rCan hlen]
      have hmat : ((genericSkewMatrix R m).map
          (evalCongrPoly (diagPowMat R m base))).submatrix
          (fun i : Fin (2 * k) => rCan[i.1]'(by omega))
          (fun i : Fin (2 * k) => rCan[i.1]'(by omega)) =
          Matrix.diagonal (fun i : Fin (2 * k) =>
            (MvPolynomial.X (0 : Fin 1) :
              MvPolynomial (Fin 1) (MvPolynomial (StrictUpper m) R)) ^ (base ^ i.1)) *
            (((genericSkewMatrix R m).map MvPolynomial.C).submatrix
              (fun i : Fin (2 * k) => rCan[i.1]'(by omega))
              (fun i : Fin (2 * k) => rCan[i.1]'(by omega))) *
            (Matrix.diagonal (fun i : Fin (2 * k) =>
              (MvPolynomial.X (0 : Fin 1) :
                MvPolynomial (Fin 1) (MvPolynomial (StrictUpper m) R)) ^ (base ^ i.1)))ᵀ := by
        refine Matrix.ext fun a b => ?_
        have ha : rCan[a.1]'(by omega) = ⟨a.1, by omega⟩ := by
          apply Fin.ext; simp [rCan]
        have hb : rCan[b.1]'(by omega) = ⟨b.1, by omega⟩ := by
          apply Fin.ext; simp [rCan]
        simp only [Matrix.submatrix_apply, Matrix.map_apply, evalCongrPoly_genericSkew_entry,
          Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        rw [Finset.sum_eq_single (rCan[a.1]'(by omega))]
        · rw [Finset.sum_eq_single (rCan[b.1]'(by omega))]
          · simp only [diagPowMat_def, Matrix.diagonal_apply_eq, map_mul, map_pow,
              MvPolynomial.map_X]
            rw [ha, hb]
            ring
          · intro l _ hl
            simp [diagPowMat_def, Matrix.diagonal_apply_ne _ (Ne.symm hl)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u _ hu
          rw [Finset.sum_eq_zero]
          intro l _
          simp [diagPowMat_def, Matrix.diagonal_apply_ne _ (Ne.symm hu)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmat, pfaffian_diagonal, Finset.prod_pow_eq_pow_sum,
        ← pfaffList_of_even _ rCan hlen, pfaffList_map MvPolynomial.C,
        mul_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hpf, MvPolynomial.monomial_mul_monomial, ← Finsupp.single_add]
    congr 2
    have hbw : baseWeight m base (2 * k :: σ') =
        (∑ i : Fin m, (if i.1 < 2 * k then 1 else 0) * base ^ i.1) + baseWeight m base σ' := by
      simp only [baseWeight_def]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.filter_cons]
      by_cases hi : i.1 < 2 * k <;> simp [hi]; ring
    rw [hbw]
    have hsum_eq : ∑ i : Fin m, (if i.1 < 2 * k then 1 else 0) * base ^ i.1 =
        ∑ i : Fin (2 * k), base ^ i.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < 2 * k)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < 2 * k),
          (if i.1 < 2 * k then 1 else 0) * base ^ i.1 = 0 := by
        refine Finset.sum_eq_zero fun i hi => by
          have h := (Finset.mem_filter.1 hi).2; simp [h]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hlen_m⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
        (fun i hi => by have h := (Finset.mem_filter.1 hi).2; simp [h])
    exact congrArg (Finsupp.single (0 : Fin 1)) (congrArg (· + baseWeight m base σ') hsum_eq.symm)

/-- **Proposition `prop:sparsify pfaffian` (Andrews–Forbes §4.1)** over every commutative ring `R`:
for any nonzero `f ∈ pfaffianIdeal R m r` (`r ≥ 1`), there exist an invertible Laurent-polynomial
matrix `M(T) ∈ GL_m(R[T; T⁻¹])`, an integer `q`, a nonzero scalar `α ∈ R`, and an even-part
partition `σ` of width `≥ 2 * r` (with all parts `≤ m`) such that
`f(M(T) X M(T)ᵀ) = T^q · α · [K_σ](X) + O(T^{q+1})`. -/
theorem sparsify_pfaffian {R : Type*} [CommRing R] {m r : ℕ} (hr : 1 ≤ r)
    {f : MvPolynomial (StrictUpper m) R} (hf_mem : f ∈ pfaffianIdeal R m r) (hf_ne : f ≠ 0) :
    ∃ (Mmat : Matrix (Fin m) (Fin m) R[T;T⁻¹]) (q : ℤ) (α : R) (σ : List ℕ),
      IsUnit Mmat.det ∧ α ≠ 0 ∧ IsPartition σ ∧ (∀ x ∈ σ, x ≤ m) ∧ (∀ x ∈ σ, x % 2 = 0) ∧
      2 * r ≤ σ.headD 0 ∧
      ∀ t ≤ q,
        (evalCongrLaurent Mmat f).coeff t =
          if t = q then MvPolynomial.C α * pfaffMonomial R (canonTab m σ) else 0 := by
  classical
  let c := (pfaffianBasis R m).repr f
  have hc_ne : c.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    exact hf_ne (((pfaffianBasis R m).repr.map_eq_zero_iff).1 h)
  have hf_eq : f = ∑ S ∈ c.support, MvPolynomial.C (c S) * pfaffMonomial R S.1 := by
    have hlin := ((pfaffianBasis R m).linearCombination_repr f).symm
    simpa [c, Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def,
      pfaffianBasis_apply] using hlin
  have hwidth : ∀ S ∈ c.support, 2 * r ≤ tabWidth S.1 := (pfaffianIdeal_width hr f).1 hf_mem
  let L₁ := (orderedPairs m).length
  let F₁ : MvPolynomial (Fin L₁) (MvPolynomial (StrictUpper m) R) :=
    evalCongrPoly (leftTransformMat R m) f
  have hrow := pfaffian_row_transform_top_coeff (R := R) c.support hc_ne c (fun S => S.1)
    (fun S _ => S.2)
  set e₁ := MonomialOrder.lex.toSyn.symm
    (c.support.sup' hc_ne fun S => MonomialOrder.lex.toSyn (traceExp S.1))
  set A := c.support.filter fun S => traceExp S.1 = e₁
  have hA_ne : A.Nonempty := hrow.1
  let β : StandardPfaffTab m → R := fun S => ((compositeSign S.1 : ℤ) : R) * c S
  have hF₁_supp : ∀ e ∈ F₁.support, e ≼[MonomialOrder.lex] e₁ := by
    simpa [F₁, hf_eq] using hrow.2.1
  have hF₁_coeff : F₁.coeff e₁ =
      ∑ S ∈ A, MvPolynomial.C (β S) * pfaffMonomial R (canonTab m (tabShape S.1)) := by
    simpa [F₁, hf_eq, β] using hrow.2.2
  let maxLen : ℕ := A.sup' hA_ne fun S => (tabShape S.1).length
  let base : ℕ := maxLen + 1
  have hshape_inj : Set.InjOn (fun S : StandardPfaffTab m => tabShape S.1) (A : Set _) := by
    intro S₁ hS₁ S₂ hS₂ hsh
    have htr : subCountTrace (orderedPairs m) S₁.1 = subCountTrace (orderedPairs m) S₂.1 :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hS₁).2.trans (Finset.mem_filter.1 hS₂).2.symm)
    exact Subtype.ext (compositeSub_injective S₁.2.1 S₂.2.1 hsh htr)
  have hA_le : ∀ S ∈ A, ∀ x ∈ tabShape S.1, x ≤ m := fun S _ =>
    tabShape_le_of_isConjSemistandard S.2.1
  have hA_ev : ∀ S ∈ A, ∀ x ∈ tabShape S.1, x % 2 = 0 := fun S _ x hx => by
    rcases List.mem_map.1 hx with ⟨row, hrow, rfl⟩
    exact S.2.2 row hrow
  have hbw_inj : Set.InjOn (fun S : StandardPfaffTab m => baseWeight m base (tabShape S.1))
      (A : Set _) := by
    intro S₁ hS₁ S₂ hS₂ hbw
    have hdig : ∀ (S : StandardPfaffTab m), S ∈ A → ∀ i : Fin m,
        ((tabShape S.1).filter fun x => decide (i.1 < x)).length < base := fun S hS i => by
      have h1 : ((tabShape S.1).filter fun x => decide (i.1 < x)).length ≤ (tabShape S.1).length :=
        List.length_filter_le _ _
      have h2 : (tabShape S.1).length ≤ maxLen := Finset.le_sup' (fun T : StandardPfaffTab m =>
        (tabShape T.1).length) hS
      omega
    have hfn := baseWeight_injective_aux m base _ _ (hdig S₁ hS₁) (hdig S₂ hS₂) hbw
    have hconj : conjVec m (tabShape S₁.1) = conjVec m (tabShape S₂.1) := by
      ext i; simpa [conjVec_def] using congrFun hfn i
    exact hshape_inj hS₁ hS₂ (conjVec_injective S₁.2.1.1 S₂.2.1.1 (hA_le S₁ hS₁)
      (hA_le S₂ hS₂) hconj)
  obtain ⟨S₀, hS₀, hS₀_max⟩ := Finset.exists_max_image A
    (fun S => baseWeight m base (tabShape S.1)) hA_ne
  let wMax : ℕ := baseWeight m base (tabShape S₀.1)
  let e₂ : Fin 1 →₀ ℕ := Finsupp.single 0 wMax
  let g₁ := ∑ S ∈ A, MvPolynomial.C (β S) * pfaffMonomial R (canonTab m (tabShape S.1))
  have hD_eval : evalCongrPoly (diagPowMat R m base) g₁ =
      ∑ S ∈ A, MvPolynomial.monomial (Finsupp.single 0 (baseWeight m base (tabShape S.1)))
        (MvPolynomial.C (β S) * pfaffMonomial R (canonTab m (tabShape S.1))) := by
    simp only [g₁, map_sum, map_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [evalCongrPoly_diagPowMat_canonPfaffMonomial (hA_le S hS) (hA_ev S hS)]
    rw [evalCongrPoly_def, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.C_mul_monomial]
  have hD_supp : ∀ e ∈ (evalCongrPoly (diagPowMat R m base) g₁).support,
      e ≼[MonomialOrder.lex] e₂ := by
    intro e he
    rw [hD_eval] at he
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he) with ⟨S, hS, heS⟩
    have hEq : e = Finsupp.single 0 (baseWeight m base (tabShape S.1)) := by
      simpa using MvPolynomial.support_monomial_subset heS
    subst hEq
    have hle : baseWeight m base (tabShape S.1) ≤ wMax := hS₀_max S hS
    rcases eq_or_lt_of_le hle with hEq' | hlt
    · rw [hEq']
    · apply le_of_lt
      rw [MonomialOrder.lex_lt_iff]
      exact ⟨0, fun l hl => absurd hl (not_lt.2 (Fin.zero_le l)), by simp [e₂, hlt]⟩
  have hD_coeff : (evalCongrPoly (diagPowMat R m base) g₁).coeff e₂ =
      MvPolynomial.C (β S₀) * pfaffMonomial R (canonTab m (tabShape S₀.1)) := by
    rw [hD_eval, MvPolynomial.coeff_sum, Finset.sum_eq_single S₀]
    · simp [e₂, wMax]
    · intro S hS hne
      rw [MvPolynomial.coeff_monomial]
      have hne_exp : Finsupp.single (0 : Fin 1) (baseWeight m base (tabShape S.1)) ≠ e₂ := by
        intro hEq
        have hbw : baseWeight m base (tabShape S.1) = baseWeight m base (tabShape S₀.1) := by
          simpa [e₂, wMax] using congrArg (fun u : Fin 1 →₀ ℕ => u 0) hEq
        exact hne (hbw_inj hS hS₀ hbw)
      simp [hne_exp]
    · intro h; exact absurd hS₀ h
  let H : MvPolynomial (Fin (L₁ + 1)) (MvPolynomial (StrictUpper m) R) :=
    liftStage (evalCongrPoly (diagPowMat R m base)) F₁
  let eTop : Fin (L₁ + 1) →₀ ℕ := concatExp e₁ e₂
  have hH_top := liftStage_top_coeff (evalCongrPoly (diagPowMat R m base)) F₁
    hF₁_supp hF₁_coeff hD_supp hD_coeff
  have hβ₀_ne : β S₀ ≠ 0 := by
    intro h0
    have hu : IsUnit (((compositeSign S₀.1 : ℤ) : R)) :=
      (compositeSign S₀.1).isUnit.map (Int.castRingHom R)
    have hc0 : c S₀ = 0 := hu.mul_right_eq_zero.1 h0
    exact (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hS₀).1) hc0
  have htop_ne : H.coeff eTop ≠ 0 := by
    rw [hH_top.2]
    intro h0
    have hd := congrArg (sympDiagEval R m) h0
    rw [map_zero, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq,
      sympDiagEval_canonPfaffMonomial (hA_le S₀ hS₀) (hA_ev S₀ hS₀),
      MvPolynomial.C_mul_monomial, mul_one] at hd
    have hcoeff := congrArg (fun q : MvPolynomial (Fin (m / 2)) R =>
      q.coeff (conjVec (m / 2) ((tabShape S₀.1).map (· / 2)))) hd
    exact hβ₀_ne (by simpa using hcoeff)
  have hH_lc : MonomialOrder.lex.leadingCoeff H =
      MvPolynomial.C (β S₀) * pfaffMonomial R (canonTab m (tabShape S₀.1)) := by
    have hdeg : MonomialOrder.lex.degree H = eTop := by
      apply MonomialOrder.lex.toSyn.injective
      apply le_antisymm
      · exact MonomialOrder.lex.degree_le_iff.2 fun e he => hH_top.1 e he
      · exact MonomialOrder.lex.le_degree (MvPolynomial.mem_support_iff.2 htop_ne)
    rw [MonomialOrder.leadingCoeff, hdeg, hH_top.2]
  obtain ⟨q, d, _, happrox⟩ := approximate_leadingCoeff H MonomialOrder.lex _
    (lex_specifiedByNatWeights (L₁ + 1))
  let evL : MvPolynomial (Fin L₁) R →+* R[T;T⁻¹] :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C (fun i => LaurentPolynomial.T (d (Fin.castAdd 1 i)))
  let evD : MvPolynomial (Fin 1) R →+* R[T;T⁻¹] :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C (fun k => LaurentPolynomial.T (d (Fin.natAdd L₁ k)))
  let Mmat : Matrix (Fin m) (Fin m) R[T;T⁻¹] :=
    evL.mapMatrix (leftTransformMat R m) * evD.mapMatrix (diagPowMat R m base)
  have hM_unit : IsUnit Mmat.det := by
    rw [Matrix.det_mul, ← RingHom.map_det evL, ← RingHom.map_det evD]
    refine (det_leftTransformMat_isUnit R m |>.map evL).mul ?_
    have hD_det : (diagPowMat R m base).det =
        ∏ i : Fin m, (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ (base ^ i.1) := by
      simp [diagPowMat_def, Matrix.det_diagonal]
    rw [hD_det, map_prod]
    refine Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => ?_
    simp only [evD, map_pow, MvPolynomial.eval₂Hom_X']
    exact (LaurentPolynomial.isUnit_T _).pow _
  let evTot : MvPolynomial (Fin (L₁ + 1)) (MvPolynomial (StrictUpper m) R) →+*
      (MvPolynomial (StrictUpper m) R)[T;T⁻¹] :=
    (MvPolynomial.aeval fun i : Fin (L₁ + 1) =>
      (LaurentPolynomial.T (d i) : (MvPolynomial (StrictUpper m) R)[T;T⁻¹])).toRingHom
  have hTot_eq : evTot H = evalCongrLaurent Mmat f := by
    let Φ_tot : MvPolynomial (StrictUpper m) R →+* (MvPolynomial (StrictUpper m) R)[T;T⁻¹] :=
      evTot.comp ((liftStage (evalCongrPoly (diagPowMat R m base))).comp
        (evalCongrPoly (leftTransformMat R m)))
    have hΦ_eq : Φ_tot = evalCongrLaurent Mmat := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [Φ_tot, evTot, liftStage_C, evalCongrPoly_def, evalCongrLaurent]
      · intro p
        let mapC : R[T;T⁻¹] →+* (MvPolynomial (StrictUpper m) R)[T;T⁻¹] :=
          AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := R) (σ := StrictUpper m))
        have hmapC_T : ∀ z : ℤ, mapC (LaurentPolynomial.T z) = LaurentPolynomial.T z := fun z => by
          change AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single z 1) =
            AddMonoidAlgebra.single z 1
          rw [AddMonoidAlgebra.mapRingHom_single, map_one]
        have hmapC_C : ∀ a : R, mapC (LaurentPolynomial.C a) =
            LaurentPolynomial.C (MvPolynomial.C a) := fun a => by
          change AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single 0 a) =
            AddMonoidAlgebra.single 0 (MvPolynomial.C a)
          rw [AddMonoidAlgebra.mapRingHom_single]
        have hL_lift : ∀ q : MvPolynomial (Fin L₁) R,
            evTot (liftStage (evalCongrPoly (diagPowMat R m base)) (q.map MvPolynomial.C)) =
              mapC (evL q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C a =>
            simp only [MvPolynomial.map_C, liftStage_C, evalCongrPoly_def, MvPolynomial.eval₂Hom_C,
              MvPolynomial.rename_C, RingHom.comp_apply, evTot, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_C, evL, hmapC_C]; rfl
          | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X q i hq =>
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, hq]
            congr 1
            simp only [MvPolynomial.map_X, liftStage_X, evTot, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_X, evL, MvPolynomial.eval₂Hom_X', hmapC_T]
        have hD_lift : ∀ q : MvPolynomial (Fin 1) R,
            evTot (MvPolynomial.rename (Fin.natAdd L₁) (q.map MvPolynomial.C)) = mapC (evD q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C a =>
            simp only [MvPolynomial.map_C, MvPolynomial.rename_C, evTot, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_C, evD, MvPolynomial.eval₂Hom_C, hmapC_C]; rfl
          | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X q i hq =>
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, hq]
            congr 1
            simp only [MvPolynomial.map_X, MvPolynomial.rename_X, evTot, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_X, evD, MvPolynomial.eval₂Hom_X', hmapC_T]
        have hinner : ∀ k l : Fin m,
            evTot (liftStage (evalCongrPoly (diagPowMat R m base))
              (MvPolynomial.C (genericSkewMatrix R m k l))) =
            mapC (evD (diagPowMat R m base k k) * evD (diagPowMat R m base l l)) *
              LaurentPolynomial.C (genericSkewMatrix R m k l) := by
          intro k l
          rw [liftStage_C, evalCongrPoly_genericSkew_entry, map_sum, map_sum]
          rw [Finset.sum_eq_single k]
          · rw [map_sum, map_sum, Finset.sum_eq_single l]
            · rw [map_mul, map_mul, hD_lift, MvPolynomial.rename_C]
              simp only [evTot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
                map_mul]
              rfl
            · intro w _ hw
              simp [diagPowMat_def, Matrix.diagonal_apply_ne _ (Ne.symm hw)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u _ hu
            rw [map_sum, map_sum]
            refine Finset.sum_eq_zero fun w _ => ?_
            simp [diagPowMat_def, Matrix.diagonal_apply_ne _ (Ne.symm hu)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hXL : evalCongrPoly (leftTransformMat R m) (MvPolynomial.X p) =
            ∑ k : Fin m, ∑ l : Fin m,
              (leftTransformMat R m p.1.1 k * leftTransformMat R m p.1.2 l).map MvPolynomial.C *
                MvPolynomial.C (genericSkewMatrix R m k l) :=
          MvPolynomial.eval₂Hom_X' _ _ p
        have hXR : evalCongrLaurent Mmat (MvPolynomial.X p) =
            ∑ k : Fin m, ∑ l : Fin m,
              mapC (Mmat p.1.1 k * Mmat p.1.2 l) *
                LaurentPolynomial.C (genericSkewMatrix R m k l) :=
          MvPolynomial.eval₂Hom_X' _ _ p
        dsimp only [Φ_tot]
        rw [RingHom.comp_apply, RingHom.comp_apply, hXL, hXR]
        simp only [map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hL_lift, hL_lift, hinner]
        have hM1 : Mmat p.1.1 k =
            evL (leftTransformMat R m p.1.1 k) * evD (diagPowMat R m base k k) := by
          dsimp only [Mmat]
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp
          · intro x _ hx; simp [diagPowMat_def, Matrix.diagonal_apply_ne _ hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hM2 : Mmat p.1.2 l =
            evL (leftTransformMat R m p.1.2 l) * evD (diagPowMat R m base l l) := by
          dsimp only [Mmat]
          rw [Matrix.mul_apply, Finset.sum_eq_single l]
          · simp
          · intro x _ hx; simp [diagPowMat_def, Matrix.diagonal_apply_ne _ hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hM1, hM2]
        simp only [map_mul]
        ring
    exact congrArg (fun φ => φ f) hΦ_eq
  have hS₀_supp : S₀ ∈ c.support := (Finset.mem_filter.1 hS₀).1
  have hS₀_w : 2 * r ≤ (tabShape S₀.1).headD 0 := by
    have htw : (tabShape S₀.1).headD 0 = tabWidth S₀.1 := by
      cases S₀.1 <;> simp [tabShape_def, tabWidth_def]
    exact htw.symm ▸ hwidth S₀ hS₀_supp
  refine ⟨Mmat, q, β S₀, tabShape S₀.1, hM_unit, hβ₀_ne, S₀.2.1.1,
    hA_le S₀ hS₀, hA_ev S₀ hS₀, hS₀_w, fun t ht => ?_⟩
  rw [← hTot_eq]
  simpa [evTot, hH_lc] using happrox t ht

end PfaffianIdealAndSparsification

end Papers.arxiv_2112_00792
