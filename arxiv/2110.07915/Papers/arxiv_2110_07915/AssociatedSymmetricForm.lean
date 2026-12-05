module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Iterated Partial Derivatives, Euler Identity, and Associated Symmetric Multilinear Forms

Given `f : MvPolynomial σ k`, this module constructs the associated symmetric `d`-linear form on
`σ → k` and establishes its fundamental differential, homogeneity, and equivariance properties:
1. `iteratedPDerivLinearMap`, permutation invariance, `linearSubst` chain rule, and the iterated
   Euler identity.
2. `associatedSymmetricForm d f` (`ringChar k = 0 ∨ d < ringChar k`), diagonal evaluation
   `evalDiag`, injectivity on homogeneous polynomials, `linearSubst` contravariant equivariance,
   and `curryLeft` contractions at standard basis vectors (`\eqref{der}`).
3. `directionalPDeriv` and general single-slot `curryLeft` contraction along arbitrary directions
   `u : σ → k`.

## Main declarations

* `iteratedPDerivLinearMap`, `iteratedPDerivLinearMap_comp_perm`,
  `sum_prod_X_mul_iteratedPDerivLinearMap_of_isHomogeneous`: iterated formal partial derivatives,
  symmetry under index permutations, and the iterated Euler identity.
* `associatedSymmetricForm`, `isSymmetric_associatedSymmetricForm`,
  `eq_of_associatedSymmetricForm_eq`, `associatedSymmetricForm_linearSubst`,
  `curryLeft_associatedSymmetricForm_single`, `eval_pderiv_eq_mul_associatedSymmetricForm`:
  the associated symmetric `d`-linear form, diagonal polynomial recovery, injectivity, linear
  substitution equivariance, and Equation `\eqref{der}`.
* `directionalPDeriv`, `directionalPDeriv_eq_of_pderiv_eq`,
  `curryLeft_associatedSymmetricForm`: directional derivative linear map and single-slot
  contraction.

## Source correspondence

Corresponds to `main.tex` (lines 372–385):
* Iterated partial derivatives and the iterated Euler identity.
* Associated symmetric `d`-linear form (`lines 375–380`) and `\eqref{der}` (`lines 381–385`).
* Directional derivative and general single-slot contraction.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap MvPolynomial

/-! ### 1. Iterated partial derivatives and the iterated Euler identity -/

section IteratedPDerivSemiring

variable {σ k : Type*} [CommSemiring k]

/-- Iterated formal partial derivative along a finite tuple `m : Fin r → σ`, bundled as a
`k`-linear endomorphism of `MvPolynomial σ k`. -/
noncomputable def iteratedPDerivLinearMap :
    ∀ {r : ℕ}, (Fin r → σ) → MvPolynomial σ k →ₗ[k] MvPolynomial σ k
  | 0, _ => LinearMap.id
  | _ + 1, m =>
    (pderiv (m 0)).toLinearMap.comp (iteratedPDerivLinearMap (m ∘ Fin.succ))

/-- At order `0`, `iteratedPDerivLinearMap` is the identity linear map. -/
@[simp, grind =]
theorem iteratedPDerivLinearMap_zero (m : Fin 0 → σ) :
    iteratedPDerivLinearMap (k := k) m = LinearMap.id :=
  rfl

/-- Recursive unfolding of `iteratedPDerivLinearMap` at order `r + 1`. -/
theorem iteratedPDerivLinearMap_succ {r : ℕ} (m : Fin (r + 1) → σ) :
    iteratedPDerivLinearMap (k := k) m =
      (pderiv (m 0)).toLinearMap.comp (iteratedPDerivLinearMap (m ∘ Fin.succ)) :=
  rfl

@[simp, grind =]
theorem iteratedPDerivLinearMap_succ_apply {r : ℕ} (m : Fin (r + 1) → σ) (p : MvPolynomial σ k) :
    iteratedPDerivLinearMap m p = pderiv (m 0) (iteratedPDerivLinearMap (m ∘ Fin.succ) p) :=
  rfl

/-- Every coordinate partial derivative commutes with `iteratedPDerivLinearMap`. -/
theorem pderiv_iteratedPDerivLinearMap {r : ℕ} (i : σ) (m : Fin r → σ) (p : MvPolynomial σ k) :
    pderiv i (iteratedPDerivLinearMap m p) = iteratedPDerivLinearMap m (pderiv i p) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [iteratedPDerivLinearMap_succ_apply]
    rw [pderiv_comm, ih]

/-- Factoring out the `s`-th coordinate of `m : Fin (r + 1) → σ` from
`iteratedPDerivLinearMap`. -/
theorem iteratedPDerivLinearMap_removeNth {r : ℕ} (s : Fin (r + 1)) (m : Fin (r + 1) → σ)
    (p : MvPolynomial σ k) :
    iteratedPDerivLinearMap m p = pderiv (m s) (iteratedPDerivLinearMap (s.removeNth m) p) := by
  induction r with
  | zero =>
    have hs : s = 0 := Fin.eq_zero s
    subst hs
    rfl
  | succ r ih =>
    cases s using Fin.cases with
    | zero => rfl
    | succ t =>
      rw [iteratedPDerivLinearMap_succ_apply, ih t (m ∘ Fin.succ), pderiv_comm]
      have hrem0 : t.succ.removeNth m 0 = m 0 := by simp [Fin.removeNth]
      have hrem_succ : t.succ.removeNth m ∘ Fin.succ = t.removeNth (m ∘ Fin.succ) := by
        ext j; simp [Fin.removeNth]
      rw [iteratedPDerivLinearMap_succ_apply, hrem0, hrem_succ]
      rfl

/-- `iteratedPDerivLinearMap` is invariant under permuting the differentiation tuple along any
`π : Equiv.Perm (Fin r)`. -/
theorem iteratedPDerivLinearMap_comp_perm {r : ℕ} (m : Fin r → σ) (π : Equiv.Perm (Fin r))
    (p : MvPolynomial σ k) :
    iteratedPDerivLinearMap (m ∘ π) p = iteratedPDerivLinearMap m p := by
  induction r with
  | zero =>
    have h : m ∘ π = m := Subsingleton.elim _ _
    rw [h]
  | succ r ih =>
    cases r with
    | zero =>
      have hπ : π = 1 := by
        ext i
        have h1 : π i = 0 := Fin.eq_zero (π i)
        have h2 : (1 : Equiv.Perm (Fin 1)) i = 0 := Fin.eq_zero _
        exact congrArg Fin.val (h1.trans h2.symm)
      rw [hπ, Equiv.Perm.coe_one, Function.comp_id]
    | succ r =>
      let s : Fin (r + 2) := (Equiv.Perm.decomposeFin' π).1
      let π' : Equiv.Perm (Fin (r + 1)) := (Equiv.Perm.decomposeFin' π).2
      have hπ : π = Equiv.Perm.decomposeFin'Symm s π' :=
        (Equiv.Perm.decomposeFin'.symm_apply_apply π).symm
      have h0 : (m ∘ π) 0 = m s := by rw [hπ]; rfl
      have hsucc : (m ∘ π) ∘ Fin.succ = s.removeNth m ∘ π' := by
        ext j
        rw [hπ]
        simp [Function.comp_apply, Equiv.Perm.decomposeFin'Symm_succ, Fin.removeNth_apply]
      rw [iteratedPDerivLinearMap_succ_apply, h0, hsucc, ih (s.removeNth m) π',
        ← iteratedPDerivLinearMap_removeNth s m p]

/-- Applying `r` partial derivatives lowers homogeneity degree from `d` to `d - r`. -/
theorem isHomogeneous_iteratedPDerivLinearMap {d r : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (m : Fin r → σ) :
    (iteratedPDerivLinearMap m f).IsHomogeneous (d - r) := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    rw [iteratedPDerivLinearMap_succ_apply, Nat.sub_add_eq]
    exact (ih (m ∘ Fin.succ)).pderiv

/-- Applying `d` partial derivatives to a homogeneous polynomial of degree `d` yields a constant
polynomial equal to `C` of its constant coefficient. -/
theorem iteratedPDerivLinearMap_eq_C_of_isHomogeneous {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (m : Fin d → σ) :
    iteratedPDerivLinearMap m f = C (constantCoeff (iteratedPDerivLinearMap m f)) := by
  have h0 : (iteratedPDerivLinearMap m f).IsHomogeneous 0 := by
    simpa using isHomogeneous_iteratedPDerivLinearMap hf m
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h0
  exact h0

/-- Chain rule for `iteratedPDerivLinearMap` composed with `MvPolynomial.linearSubst`. -/
theorem iteratedPDerivLinearMap_linearSubst [Fintype σ] {r : ℕ} (M : Matrix σ σ k)
    (m : Fin r → σ) (f : MvPolynomial σ k) :
    iteratedPDerivLinearMap m (linearSubst M f) =
      ∑ n : Fin r → σ,
        C (∏ s : Fin r, M (n s) (m s)) * linearSubst M (iteratedPDerivLinearMap n f) := by
  induction r with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ r ih =>
    rw [iteratedPDerivLinearMap_succ_apply, ih (m ∘ Fin.succ), _root_.map_sum]
    simp_rw [pderiv_C_mul, pderiv_linearSubst, Finset.mul_sum, ← mul_assoc, ← map_mul,
      pderiv_iteratedPDerivLinearMap]
    rw [Finset.sum_comm]
    refine (Fintype.sum_prod_type (fun p : σ × (Fin r → σ) ↦
      C ((∏ s : Fin r, M (p.2 s) (m s.succ)) * M p.1 (m 0)) *
        linearSubst M (iteratedPDerivLinearMap p.2 (pderiv p.1 f)))).symm.trans ?_
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (r + 1) ↦ σ)
      (fun m' : Fin (r + 1) → σ ↦
        C (∏ s : Fin (r + 1), M (m' s) (m s)) *
          linearSubst M (iteratedPDerivLinearMap m' f)))
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hprod : (∏ s : Fin r, M (p.2 s) (m s.succ)) * M p.1 (m 0) =
        ∏ s : Fin (r + 1), M (Fin.cons (α := fun _ ↦ σ) p.1 p.2 s) (m s) := by
      rw [Fin.prod_univ_succ, mul_comm]; rfl
    have hcons : iteratedPDerivLinearMap p.2 (pderiv p.1 f) =
        iteratedPDerivLinearMap (Fin.cons (α := fun _ ↦ σ) p.1 p.2) f := by
      rw [← pderiv_iteratedPDerivLinearMap]; rfl
    change C ((∏ s : Fin r, M (p.2 s) (m s.succ)) * M p.1 (m 0)) *
        linearSubst M (iteratedPDerivLinearMap p.2 (pderiv p.1 f)) =
      C (∏ s : Fin (r + 1), M (Fin.cons (α := fun _ ↦ σ) p.1 p.2 s) (m s)) *
        linearSubst M (iteratedPDerivLinearMap (Fin.cons (α := fun _ ↦ σ) p.1 p.2) f)
    rw [hprod, hcons]

/-- **Iterated Euler identity**: for a homogeneous polynomial `f` of degree `d` in finitely many
variables, summing `(∏ s, X (m s)) * iteratedPDerivLinearMap m f` over `m : Fin r → σ` yields
`(Nat.descFactorial d r : MvPolynomial σ k) * f`. -/
theorem sum_prod_X_mul_iteratedPDerivLinearMap_of_isHomogeneous [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) (r : ℕ) :
    ∑ m : Fin r → σ, (∏ s : Fin r, X (m s)) * iteratedPDerivLinearMap m f =
      (Nat.descFactorial d r : MvPolynomial σ k) * f := by
  induction r generalizing d f with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ r ih =>
    cases d with
    | zero =>
      have hfC : f = C (constantCoeff f) := by
        have h := hf
        rwa [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
      have hzero (m : Fin (r + 1) → σ) : iteratedPDerivLinearMap m f = 0 := by
        rw [iteratedPDerivLinearMap_succ_apply, pderiv_iteratedPDerivLinearMap, hfC, pderiv_C,
          _root_.map_zero]
      simp [hzero]
    | succ e =>
      refine (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (r + 1) ↦ σ) _).symm.trans ?_
      rw [Fintype.sum_prod_type]
      have hinner (i : σ) :
          ∑ m' : Fin r → σ,
              (∏ s : Fin (r + 1), X (Fin.cons i m' s)) *
                iteratedPDerivLinearMap (Fin.cons i m') f =
            (Nat.descFactorial e r : MvPolynomial σ k) * (X i * pderiv i f) := by
        have hi := ih (show (pderiv i f).IsHomogeneous e by simpa using hf.pderiv)
        calc
          ∑ m' : Fin r → σ,
              (∏ s : Fin (r + 1), X (Fin.cons i m' s)) *
                iteratedPDerivLinearMap (Fin.cons i m') f =
            X i * ∑ m' : Fin r → σ,
              (∏ s : Fin r, X (m' s)) * iteratedPDerivLinearMap m' (pderiv i f) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m' _ ↦ ?_
            rw [Fin.prod_univ_succ, iteratedPDerivLinearMap_succ_apply,
              pderiv_iteratedPDerivLinearMap]
            simp [mul_assoc]
          _ = X i * ((Nat.descFactorial e r : MvPolynomial σ k) * pderiv i f) := by rw [hi]
          _ = (Nat.descFactorial e r : MvPolynomial σ k) * (X i * pderiv i f) := by ring
      simp_rw [Fin.consEquiv_apply, hinner, ← Finset.mul_sum, hf.sum_X_mul_pderiv, nsmul_eq_mul,
        ← mul_assoc, ← Nat.cast_mul, mul_comm (e.descFactorial r) (e + 1),
        ← Nat.succ_descFactorial_succ]

/-- Degree-`d` Euler expansion of a homogeneous polynomial `f` of degree `d`:
`∑ m : Fin d → σ, C (constantCoeff (iteratedPDerivLinearMap m f)) * ∏ s, X (m s) = d! * f`. -/
theorem sum_C_constantCoeff_iteratedPDerivLinearMap_mul_prod_X_of_isHomogeneous [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) :
    ∑ m : Fin d → σ,
        C (constantCoeff (iteratedPDerivLinearMap m f)) * ∏ s : Fin d, X (m s) =
      (d.factorial : MvPolynomial σ k) * f := by
  have heul := sum_prod_X_mul_iteratedPDerivLinearMap_of_isHomogeneous hf d
  rw [Nat.descFactorial_self] at heul
  rw [← heul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm, ← iteratedPDerivLinearMap_eq_C_of_isHomogeneous hf m]

end IteratedPDerivSemiring

/-! ### 2. Characteristic helpers and the associated symmetric `d`-linear form -/

section CharacteristicHelpers

variable {k : Type*} [Field k]

/-- If `ringChar k = 0` or `d < ringChar k`, then `(d.factorial : k) ≠ 0`. -/
theorem factorial_ne_zero_of_char_zero_or_lt {d : ℕ}
    (hchar : ringChar k = 0 ∨ d < ringChar k) : (d.factorial : k) ≠ 0 := by
  intro hzero
  have hdvd : ringChar k ∣ d.factorial := ringChar.dvd (by simpa using hzero)
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    exact Nat.factorial_ne_zero d hdvd
  · rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
    · exact absurd (hp.dvd_factorial.mp hdvd) (not_le.mpr hlt)
    · omega

/-- If `1 ≤ m`, `m ≤ d`, and `ringChar k = 0 ∨ d < ringChar k`, then `(m : k) ≠ 0`. -/
theorem natCast_ne_zero_of_pos_of_le_of_char_zero_or_lt {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) : (m : k) ≠ 0 := by
  intro hzero
  have hdvd : ringChar k ∣ m := ringChar.dvd (by simpa using hzero)
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    omega
  · have hle : ringChar k ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Specialization of `natCast_ne_zero_of_pos_of_le_of_char_zero_or_lt` to `m = d` when `1 ≤ d`. -/
theorem natCast_ne_zero_of_char_zero_or_lt {d : ℕ} (hd1 : 1 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) : (d : k) ≠ 0 :=
  natCast_ne_zero_of_pos_of_le_of_char_zero_or_lt hd1 le_rfl hchar

end CharacteristicHelpers

section AssociatedSymmetricForm

variable {σ k : Type*} [Field k] [Fintype σ]

/-- The **associated symmetric `d`-linear form** on `σ → k` attached to `f : MvPolynomial σ k`,
normalized by `(d.factorial : k)⁻¹` so that its diagonal recovers `eval x f` for homogeneous
polynomials of degree `d` when `ringChar k = 0 ∨ d < ringChar k`. -/
noncomputable def associatedSymmetricForm (d : ℕ) (f : MvPolynomial σ k) :
    (Fin d → (σ → k)) →ₘₗ[k] k :=
  (d.factorial : k)⁻¹ • ∑ m : Fin d → σ,
    constantCoeff (iteratedPDerivLinearMap m f) •
      (MultilinearMap.mkPiAlgebraFin k d k).compLinearMap (fun s ↦ LinearMap.proj (m s))

theorem associatedSymmetricForm_def (d : ℕ) (f : MvPolynomial σ k) :
    associatedSymmetricForm d f =
      (d.factorial : k)⁻¹ • ∑ m : Fin d → σ,
        constantCoeff (iteratedPDerivLinearMap m f) •
          (MultilinearMap.mkPiAlgebraFin k d k).compLinearMap (fun s ↦ LinearMap.proj (m s)) :=
  rfl

@[simp, grind =]
theorem associatedSymmetricForm_apply (d : ℕ) (f : MvPolynomial σ k) (v : Fin d → (σ → k)) :
    associatedSymmetricForm d f v =
      (d.factorial : k)⁻¹ * ∑ m : Fin d → σ,
        (∏ s : Fin d, v s (m s)) * constantCoeff (iteratedPDerivLinearMap m f) := by
  rw [associatedSymmetricForm_def, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [List.prod_ofFn, mul_comm]

@[simp]
theorem associatedSymmetricForm_zero (d : ℕ) :
    associatedSymmetricForm d (0 : MvPolynomial σ k) = 0 := by
  ext v
  simp

theorem associatedSymmetricForm_add (d : ℕ) (f g : MvPolynomial σ k) :
    associatedSymmetricForm d (f + g) =
      associatedSymmetricForm d f + associatedSymmetricForm d g := by
  ext v
  simp [mul_add, Finset.sum_add_distrib]

theorem associatedSymmetricForm_C_mul (d : ℕ) (c : k) (f : MvPolynomial σ k) :
    associatedSymmetricForm d (C c * f) = c • associatedSymmetricForm d f := by
  ext v
  simp only [associatedSymmetricForm_apply, smul_apply, smul_eq_mul, ← smul_eq_C_mul,
    map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [constantCoeff_smul, smul_eq_mul]
  ring

theorem associatedSymmetricForm_sum {ι : Type*} (s : Finset ι) (d : ℕ)
    (g : ι → MvPolynomial σ k) :
    associatedSymmetricForm d (∑ i ∈ s, g i) = ∑ i ∈ s, associatedSymmetricForm d (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, associatedSymmetricForm_add, ih, Finset.sum_insert ha]

/-- For every `d` and `f`, `associatedSymmetricForm d f` is symmetric. -/
theorem isSymmetric_associatedSymmetricForm (d : ℕ) (f : MvPolynomial σ k) :
    (associatedSymmetricForm d f).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro π v
  simp only [associatedSymmetricForm_apply, Function.comp_apply]
  congr 1
  let e : (Fin d → σ) ≃ (Fin d → σ) :=
    { toFun := fun m ↦ m ∘ π
      invFun := fun m ↦ m ∘ π.symm
      left_inv := fun m ↦ by ext s; simp
      right_inv := fun m ↦ by ext s; simp }
  refine (Equiv.sum_comp e _).symm.trans ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod : (∏ s : Fin d, v (π s) (e m s)) = ∏ s : Fin d, v s (m s) :=
    Fintype.prod_equiv π (fun t ↦ v (π t) (m (π t))) (fun t ↦ v t (m t)) fun t ↦ rfl
  rw [hprod]
  simp only [e, Equiv.coe_fn_mk, iteratedPDerivLinearMap_comp_perm]

/-- Evaluating `associatedSymmetricForm d f` on standard basis vectors `s ↦ Pi.single (m s) 1`
extracts `(d.factorial : k)⁻¹ * constantCoeff (iteratedPDerivLinearMap m f)`. -/
theorem associatedSymmetricForm_piSingle [DecidableEq σ] (d : ℕ) (f : MvPolynomial σ k)
    (m : Fin d → σ) :
    associatedSymmetricForm d f (fun s ↦ Pi.single (m s) 1) =
      (d.factorial : k)⁻¹ * constantCoeff (iteratedPDerivLinearMap m f) := by
  rw [associatedSymmetricForm_apply, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hm'
    have hs1 : (Pi.single (m s) (1 : k) : σ → k) (m' s) = 0 := by simp [hs.symm]
    have h0 : (∏ t : Fin d, (Pi.single (m t) (1 : k) : σ → k) (m' t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) hs1
    rw [h0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Symmetric monomial recovery of a homogeneous polynomial `f` of degree `d` when
`ringChar k = 0 ∨ d < ringChar k`. -/
theorem sum_C_constantCoeff_mul_inv_factorial_eq_of_isHomogeneous {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    ∑ m : Fin d → σ,
        C (constantCoeff (iteratedPDerivLinearMap m f) * (d.factorial : k)⁻¹) *
          ∏ s : Fin d, X (m s) = f := by
  have hfac : (d.factorial : k) ≠ 0 := factorial_ne_zero_of_char_zero_or_lt hchar
  have hterm :
      (∑ m : Fin d → σ,
          C (constantCoeff (iteratedPDerivLinearMap m f) *
            (d.factorial : k)⁻¹) * ∏ s : Fin d, X (m s)) =
        C (d.factorial : k)⁻¹ *
          ∑ m : Fin d → σ,
            C (constantCoeff (iteratedPDerivLinearMap m f)) *
              ∏ s : Fin d, X (m s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, mul_comm (C (constantCoeff _)), mul_assoc]
  rw [hterm, sum_C_constantCoeff_iteratedPDerivLinearMap_mul_prod_X_of_isHomogeneous hf,
    ← C_eq_natCast, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hfac, map_one, one_mul]

/-- Diagonal evaluation of `associatedSymmetricForm d f` at `x : σ → k` recovers `eval x f` for any
homogeneous polynomial `f` of degree `d` when `ringChar k = 0 ∨ d < ringChar k`. -/
theorem evalDiag_associatedSymmetricForm_of_isHomogeneous {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hchar : ringChar k = 0 ∨ d < ringChar k) (x : σ → k) :
    (associatedSymmetricForm d f).evalDiag x = eval x f := by
  conv_rhs => rw [← sum_C_constantCoeff_mul_inv_factorial_eq_of_isHomogeneous hf hchar]
  rw [MultilinearMap.evalDiag_apply, associatedSymmetricForm_apply, _root_.map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_mul, eval_C, map_prod, eval_X]
  ring

/-- `associatedSymmetricForm d` is injective on homogeneous polynomials of degree `d` when
`ringChar k = 0 ∨ d < ringChar k`. -/
theorem eq_of_associatedSymmetricForm_eq {d : ℕ} {f g : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    (heq : associatedSymmetricForm d f = associatedSymmetricForm d g) : f = g := by
  classical
  rw [← sum_C_constantCoeff_mul_inv_factorial_eq_of_isHomogeneous hf hchar,
    ← sum_C_constantCoeff_mul_inv_factorial_eq_of_isHomogeneous hg hchar]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm := DFunLike.congr_fun heq (fun s ↦ Pi.single (m s) 1)
  rw [associatedSymmetricForm_piSingle, associatedSymmetricForm_piSingle, mul_comm,
    mul_comm (d.factorial : k)⁻¹] at hm
  rw [hm]

/-- `associatedSymmetricForm` is contravariantly equivariant with respect to
`MvPolynomial.linearSubst M` and `Matrix.toLin' M`. -/
theorem associatedSymmetricForm_linearSubst [DecidableEq σ] (d : ℕ) (M : Matrix σ σ k)
    (f : MvPolynomial σ k) :
    associatedSymmetricForm d (linearSubst M f) =
      (associatedSymmetricForm d f).compLinearMap (fun _ ↦ Matrix.toLin' M) := by
  have hconst (q : MvPolynomial σ k) : constantCoeff (linearSubst M q) = constantCoeff q := by
    rw [← eval_zero, eval_linearSubst, Matrix.mulVec_zero, eval_zero]
  ext v
  rw [associatedSymmetricForm_apply, MultilinearMap.compLinearMap_apply,
    associatedSymmetricForm_apply]
  congr 1
  simp_rw [iteratedPDerivLinearMap_linearSubst, _root_.map_sum, map_mul, constantCoeff_C, hconst,
    Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have hprod :
      (∑ m : Fin d → σ, (∏ s : Fin d, v s (m s)) * ∏ s : Fin d, M (n s) (m s)) =
        ∏ s : Fin d, ∑ j : σ, M (n s) j * v s j := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ ↦ mul_comm _ _
  rw [hprod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- For homogeneous polynomials `f` and `g` of degree `d` with `ringChar k = 0 ∨ d < ringChar k`,
`g = linearSubst M f` holds if and only if `associatedSymmetricForm d g` equals the pullback of
`associatedSymmetricForm d f` along `Matrix.toLin' M`. -/
theorem eq_linearSubst_iff_associatedSymmetricForm_eq [DecidableEq σ] {d : ℕ}
    {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) (M : Matrix σ σ k) :
    g = linearSubst M f ↔
      associatedSymmetricForm d g =
        (associatedSymmetricForm d f).compLinearMap (fun _ ↦ Matrix.toLin' M) := by
  refine ⟨fun h ↦ h ▸ associatedSymmetricForm_linearSubst d M f, fun h ↦ ?_⟩
  rw [← associatedSymmetricForm_linearSubst] at h
  exact eq_of_associatedSymmetricForm_eq hg (hf.linearSubst M) hchar h

/-- Fixing slot `0` of `associatedSymmetricForm (e + 1) f` to the `i`-th standard basis vector
`Pi.single i 1` yields `((e + 1 : ℕ) : k)⁻¹ • associatedSymmetricForm e (pderiv i f)`. -/
theorem curryLeft_associatedSymmetricForm_single [DecidableEq σ] (e : ℕ) (f : MvPolynomial σ k)
    (i : σ) :
    (associatedSymmetricForm (e + 1) f).curryLeft (Pi.single i 1) =
      ((e + 1 : ℕ) : k)⁻¹ • associatedSymmetricForm e (pderiv i f) := by
  ext w
  rw [MultilinearMap.curryLeft_apply, smul_apply, smul_eq_mul,
    associatedSymmetricForm_apply, associatedSymmetricForm_apply]
  have hfac : (((e + 1).factorial : ℕ) : k)⁻¹ = ((e + 1 : ℕ) : k)⁻¹ * (e.factorial : k)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  rw [hfac, mul_assoc]
  congr 2
  refine (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (e + 1) ↦ σ) _).symm.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp [Fin.prod_univ_succ, pderiv_iteratedPDerivLinearMap]
  · intro j _ hji
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    simp [Fin.prod_univ_succ, Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- General `1 ≤ d` formulation of partial-derivative contraction: fixing slot `0` of
`associatedSymmetricForm d f` to `Pi.single i 1` yields
`(d : k)⁻¹ • associatedSymmetricForm (d - 1) (pderiv i f)`. -/
theorem curryLeft_domDomCongr_associatedSymmetricForm_single [DecidableEq σ] {d : ℕ} (hd1 : 1 ≤ d)
    (f : MvPolynomial σ k) (i : σ) :
    ((associatedSymmetricForm d f).domDomCongr
        (finCongr (Nat.sub_add_cancel hd1).symm)).curryLeft (Pi.single i 1) =
      (d : k)⁻¹ • associatedSymmetricForm (d - 1) (pderiv i f) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact curryLeft_associatedSymmetricForm_single e f i

/-- Diagonal partial-derivative identity: for a homogeneous polynomial `f` of degree `d ≥ 1` with
`ringChar k = 0 ∨ d < ringChar k`, `eval x (pderiv i f)` equals `(d : k)` times
`associatedSymmetricForm d f` evaluated at `(Pi.single i 1, x, …, x)`. -/
theorem eval_pderiv_eq_mul_associatedSymmetricForm [DecidableEq σ] {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous d) (hd1 : 1 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) (i : σ)
    (x : σ → k) :
    eval x (pderiv i f) =
      (d : k) * associatedSymmetricForm d f
        (Function.update (fun _ : Fin d ↦ x) ⟨0, hd1⟩ (Pi.single i 1)) := by
  have hd0 : (d : k) ≠ 0 := natCast_ne_zero_of_char_zero_or_lt hd1 hchar
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hchar' : ringChar k = 0 ∨ e < ringChar k := hchar.imp id (fun h ↦ by omega)
  have hupd : Function.update (fun _ : Fin (e + 1) ↦ x) ⟨0, hd1⟩ (Pi.single i 1) =
      Fin.cons (Pi.single i 1) (fun _ : Fin e ↦ x) := by
    ext s; cases s using Fin.cases <;> simp
  have hcur := DFunLike.congr_fun (curryLeft_associatedSymmetricForm_single e f i) (fun _ ↦ x)
  rw [MultilinearMap.curryLeft_apply, smul_apply, smul_eq_mul, ← hupd] at hcur
  have hdiag : associatedSymmetricForm e (pderiv i f) (fun _ ↦ x) = eval x (pderiv i f) :=
    evalDiag_associatedSymmetricForm_of_isHomogeneous
      (show (pderiv i f).IsHomogeneous e by simpa using hf.pderiv) hchar' x
  rw [hdiag] at hcur
  rw [hcur, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]

end AssociatedSymmetricForm

/-! ### 3. Directional derivative and general single-slot contraction -/

section DirectionalPDeriv

/-- The directional derivative `k`-linear map sending `u : σ → k` to
`∑ i : σ, C (u i) * pderiv i f`. -/
noncomputable def directionalPDeriv {σ k : Type*} [CommSemiring k] [Fintype σ]
    (f : MvPolynomial σ k) : (σ → k) →ₗ[k] MvPolynomial σ k where
  toFun u := ∑ i : σ, C (u i) * pderiv i f
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, smul_eq_C_mul, mul_assoc]

theorem directionalPDeriv_def {σ k : Type*} [CommSemiring k] [Fintype σ] (f : MvPolynomial σ k) :
    (directionalPDeriv f : (σ → k) → MvPolynomial σ k) =
      fun u ↦ ∑ i : σ, C (u i) * pderiv i f :=
  rfl

@[simp, grind =]
theorem directionalPDeriv_apply {σ k : Type*} [CommSemiring k] [Fintype σ] (f : MvPolynomial σ k)
    (u : σ → k) :
    directionalPDeriv f u = ∑ i : σ, C (u i) * pderiv i f :=
  rfl

/-- Evaluating `directionalPDeriv f` at the standard basis vector `Pi.single i 1` recovers
`pderiv i f`. -/
theorem directionalPDeriv_single {σ k : Type*} [CommSemiring k] [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ k) (i : σ) :
    directionalPDeriv f (Pi.single i 1) = pderiv i f := by
  rw [directionalPDeriv_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem pderiv_directionalPDeriv_comm {σ k : Type*} [CommSemiring k] [Fintype σ]
    (f : MvPolynomial σ k) (u : σ → k) (j : σ) :
    pderiv j (directionalPDeriv f u) = directionalPDeriv (pderiv j f) u := by
  simp [directionalPDeriv_apply, _root_.map_sum, pderiv_comm]

theorem isHomogeneous_directionalPDeriv {σ k : Type*} [CommSemiring k] [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) (u : σ → k) :
    (directionalPDeriv f u).IsHomogeneous (d - 1) := by
  rw [directionalPDeriv_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦
    (IsHomogeneous.pderiv hf).C_mul (u i)

theorem directionalPDeriv_eq_of_pderiv_eq {σ k : Type*} [CommSemiring k] [Fintype σ]
    [DecidableEq σ] {f g : MvPolynomial σ k} {A : Matrix σ σ k}
    (hjac : ∀ i : σ, pderiv i g = ∑ j : σ, C (A j i) * pderiv j f) (u : σ → k) :
    directionalPDeriv g u = directionalPDeriv f (Matrix.toLin' A u) := by
  simp only [directionalPDeriv_apply, hjac, Finset.mul_sum, ← mul_assoc, ← map_mul,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← _root_.map_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Fixing slot `0` of `associatedSymmetricForm (e + 1) f` to an arbitrary vector `u : σ → k`
yields `((e + 1 : ℕ) : k)⁻¹ • associatedSymmetricForm e (directionalPDeriv f u)`. -/
theorem curryLeft_associatedSymmetricForm {σ k : Type*} [Field k] [Fintype σ] (e : ℕ)
    (f : MvPolynomial σ k) (u : σ → k) :
    (associatedSymmetricForm (e + 1) f).curryLeft u =
      ((e + 1 : ℕ) : k)⁻¹ • associatedSymmetricForm e (directionalPDeriv f u) := by
  classical
  have hu : u = ∑ i : σ, u i • Pi.single i 1 := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hu]
  rw [_root_.map_sum, directionalPDeriv_apply, associatedSymmetricForm_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, curryLeft_associatedSymmetricForm_single, associatedSymmetricForm_C_mul,
    smul_comm]

end DirectionalPDeriv

end Papers.arxiv_2110_07915
