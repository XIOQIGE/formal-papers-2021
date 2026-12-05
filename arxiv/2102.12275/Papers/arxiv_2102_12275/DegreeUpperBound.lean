module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12275.AnalyticContinuation
public import Papers.arxiv_2102_12275.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Basic.Real.Basic

/-!
# Upper Bound on the Polynomial Degree for `arXiv:2102.12275v1`

This module formalizes Section 5 (`\label{L:growth}`, `\label{L:above}`) of Mark Agranovsky's
paper *"Domains with radical-polynomial X-ray transform"* (`arXiv:2102.12275v1`), proved under
standard Lean axioms.

## Main declarations

- `leadingHomog`, `leadingHomog_ne_zero`, `isHomogeneous_leadingHomog`: top homogeneous
  component $Q_N$ of a bivariate polynomial $Q \in \mathbb{R}[x_0, x_1]$.
- `finite_sphere_eval_leadingHomog_eq_zero`: finiteness of the set of exceptional asymptotic
  directions $\xi \in S^1$ with $Q_N(\xi^\perp) = 0$.
- `rotPoly`, `mvPolynomial_cauchy_bound_div_of_one_le`, `mvPolynomial_cauchy_bound_of_le_one`:
  coordinate rotation along $\xi_0$ and Cauchy root bounds for complex intersections.
- `lemma_growth_asymptotic`, `lemma_growth_of_notMem_closure_zero`: growth estimates along
  analytic branches (`\label{L:growth}`, both for $1 \le \|t\|$ on arbitrary $U$ and globally on
  $U$ when $0 \notin \overline{U}$).
- `lemma_above`: degree upper bound $\deg_t P(\xi, t) \le m$ outside the finite exceptional set
  of directions (`\label{L:above}`).
-/

public section

namespace Papers.arxiv_2102_12275

open InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Polynomial RealInnerProductSpace

/-! ### 1. Top Homogeneous Component and Non-Asymptotic Directions -/

section LeadingHomogeneous

/-- The top homogeneous component $Q_N$ of degree $N = \deg Q$ for
$Q \in \mathbb{R}[x_0, x_1]$. -/
noncomputable def leadingHomog (Q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  Q.homogeneousComponent Q.totalDegree

/-- Definitional unfolding of `leadingHomog`. -/
theorem leadingHomog_def (Q : MvPolynomial (Fin 2) ℝ) :
    leadingHomog Q = Q.homogeneousComponent Q.totalDegree := by
  rfl

/-- `leadingHomog Q` is homogeneous of degree `Q.totalDegree`. -/
theorem isHomogeneous_leadingHomog (Q : MvPolynomial (Fin 2) ℝ) :
    (leadingHomog Q).IsHomogeneous Q.totalDegree :=
  MvPolynomial.homogeneousComponent_isHomogeneous Q.totalDegree Q

/-- If `Q ≠ 0`, then its top homogeneous component `leadingHomog Q` is nonzero. -/
theorem leadingHomog_ne_zero {Q : MvPolynomial (Fin 2) ℝ} (hQ : Q ≠ 0) :
    leadingHomog Q ≠ 0 := by
  have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  obtain ⟨d, hd, hsup⟩ :=
    Finset.exists_mem_eq_sup Q.support hsupp fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e
  have hdeg : d.degree = Q.totalDegree := by
    rw [MvPolynomial.totalDegree, hsup]
    rfl
  intro hzero
  have hc0 : (leadingHomog Q).coeff d = 0 := by rw [hzero]; rfl
  rw [leadingHomog_def, MvPolynomial.coeff_homogeneousComponent,
    ite_eq_left_iff.mpr fun hne ↦ (hne hdeg).elim] at hc0
  exact (MvPolynomial.mem_support_iff.mp hd) hc0

private lemma isHomogeneous_eval_smul {R : Type*} [CommRing R]
    {φ : MvPolynomial (Fin 2) R} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : R) (x : Fin 2 → R) :
    MvPolynomial.eval (c • x) φ = c ^ n * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d 0 + d 1 = n := by
    have h := hφ.degree_eq_sum_deg_support hd
    have hsum : ∑ i ∈ d.support, d i = d 0 + d 1 := by
      simpa [Finsupp.sum] using
        (Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)).trans (Fin.sum_univ_two d)
    omega
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← hdeg, pow_add]
  ring

private lemma eval_aeval_poly_fin2 (f : Fin 2 → ℝ[X]) (P : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (MvPolynomial.aeval f P).eval t = MvPolynomial.eval (fun i ↦ (f i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P i ih => simp [ih]

private lemma perpUnit2_injective :
    Function.Injective (perpUnit2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  intro ξ₁ ξ₂ h
  ext i
  fin_cases i
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simpa [perpUnit2_ofLp_one] using h1
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp only [perpUnit2_ofLp_zero, neg_inj] at h0
    exact h0

/-- For any nonzero $Q \in \mathbb{R}[x_0, x_1]$, only finitely many unit vectors $\xi \in S^1$
satisfy $Q_N(\xi^\perp) = 0$. -/
theorem finite_sphere_eval_leadingHomog_eq_zero {Q : MvPolynomial (Fin 2) ℝ} (hQ : Q ≠ 0) :
    {ξ : EuclideanSpace ℝ (Fin 2) |
      ‖ξ‖ = 1 ∧ MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ)) (leadingHomog Q) = 0}.Finite := by
  classical
  let H : MvPolynomial (Fin 2) ℝ := leadingHomog Q
  let N : ℕ := Q.totalDegree
  have hH_ne : H ≠ 0 := leadingHomog_ne_zero hQ
  have hH_hom : H.IsHomogeneous N := isHomogeneous_leadingHomog Q
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | ‖v‖ = 1 ∧ MvPolynomial.eval (WithLp.ofLp v) H = 0}
  have hS_fin : S.Finite := by
    let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {v ∈ S | v.ofLp 1 = 0}
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {v ∈ S | v.ofLp 1 ≠ 0}
    have hS_eq : S = S₀ ∪ S₁ := by
      ext v
      simp only [mem_union, S₀, S₁, mem_sep_iff]
      tauto
    have hS₀_fin : S₀.Finite := by
      let T₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
        {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]}
      refine (Set.toFinite T₀).subset fun v ⟨hv, hv1⟩ ↦ ?_
      have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) hv.1
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      rw [hv1, zero_pow two_ne_zero, add_zero] at hv_sq
      have h0 : v.ofLp 0 = 1 ∨ v.ofLp 0 = -1 := sq_eq_one_iff.mp hv_sq
      rcases h0 with h0 | h0
      · left; ext i; fin_cases i <;> simp [h0, hv1]
      · right; ext i; fin_cases i <;> simp [h0, hv1]
    have hS₁_fin : S₁.Finite := by
      let P : ℝ[X] := MvPolynomial.aeval ![Polynomial.X, (1 : ℝ[X])] H
      have hP_eval : ∀ r : ℝ, P.eval r = MvPolynomial.eval ![r, 1] H := fun r ↦ by
        dsimp [P]
        rw [eval_aeval_poly_fin2]
        have hv : (fun i : Fin 2 ↦ (![Polynomial.X, (1 : ℝ[X])] i).eval r) = ![r, 1] := by
          ext i; fin_cases i <;> simp
        rw [hv]
      have hP_ne : P ≠ 0 := by
        intro hP0
        have hall : ∀ x : Fin 2 → ℝ, MvPolynomial.eval x H = 0 := fun x ↦ by
          by_cases hx1 : x 1 = 0
          · let R : ℝ[X] := MvPolynomial.aeval ![Polynomial.C (x 0), Polynomial.X] H
            have hR_inf : Set.Infinite {b : ℝ | R.eval b = (0 : ℝ[X]).eval b} := by
              refine (Set.Ioi_infinite (0 : ℝ)).mono fun b hb ↦ ?_
              have hb_ne : b ≠ 0 := ne_of_gt hb
              have hev : R.eval b = MvPolynomial.eval ![x 0, b] H := by
                dsimp [R]
                rw [eval_aeval_poly_fin2]
                have hv : (fun i : Fin 2 ↦
                    (![Polynomial.C (x 0), Polynomial.X] i).eval b) = ![x 0, b] := by
                  ext i; fin_cases i <;> simp
                rw [hv]
              have hsm : ![x 0, b] = b • ![x 0 / b, 1] := by
                ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb_ne]
              rw [Set.mem_ofPred_eq, Polynomial.eval_zero, hev, hsm,
                isHomogeneous_eval_smul hH_hom, ← hP_eval, hP0, Polynomial.eval_zero, mul_zero]
            have hR0 : R = 0 := Polynomial.eq_of_infinite_eval_eq R 0 hR_inf
            have hev0 : R.eval 0 = MvPolynomial.eval x H := by
              dsimp [R]
              rw [eval_aeval_poly_fin2]
              have hv : (fun i : Fin 2 ↦
                  (![Polynomial.C (x 0), Polynomial.X] i).eval 0) = x := by
                ext i; fin_cases i <;> simp [hx1]
              rw [hv]
            rw [← hev0, hR0, Polynomial.eval_zero]
          · have hsm : x = x 1 • ![x 0 / x 1, 1] := by
              ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hx1]
            rw [hsm, isHomogeneous_eval_smul hH_hom, ← hP_eval, hP0, Polynomial.eval_zero,
              mul_zero]
        exact hH_ne (hH_hom.eq_zero_of_forall_eval_eq_zero hall)
      let φ : EuclideanSpace ℝ (Fin 2) → ℝ × Bool :=
        fun v ↦ (v.ofLp 0 / v.ofLp 1, decide (0 ≤ v.ofLp 1))
      have hbox : ((P.roots.toFinset : Set ℝ) ×ˢ (Set.univ : Set Bool)).Finite :=
        P.roots.toFinset.finite_toSet.prod Set.finite_univ
      refine Set.Finite.of_finite_image (f := φ) (hbox.subset ?_) ?_
      · rintro _ ⟨v, ⟨⟨hv_norm, hv_H⟩, hv1⟩, rfl⟩
        refine ⟨?_, Set.mem_univ _⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
          Polynomial.IsRoot.def, hP_eval]
        have hvec : WithLp.ofLp v = v.ofLp 1 • ![v.ofLp 0 / v.ofLp 1, 1] := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv1]
        rw [hvec, isHomogeneous_eval_smul hH_hom] at hv_H
        rcases mul_eq_zero.mp hv_H with hpow | hzero
        · exact False.elim (pow_ne_zero N hv1 hpow)
        · exact hzero
      · intro v hv w hw hvw
        have hv1 : v.ofLp 1 ≠ 0 := hv.2
        have hw1 : w.ofLp 1 ≠ 0 := hw.2
        have hratio : v.ofLp 0 / v.ofLp 1 = w.ofLp 0 / w.ofLp 1 := congrArg Prod.fst hvw
        have hsgn : 0 ≤ v.ofLp 1 ↔ 0 ≤ w.ofLp 1 :=
          decide_eq_decide.mp (congrArg Prod.snd hvw)
        have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
          have hsq := congrArg (· ^ 2) hv.1.1
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
        have hw_sq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
          have hsq := congrArg (· ^ 2) hw.1.1
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
        have hv_fac : ((v.ofLp 0 / v.ofLp 1) ^ 2 + 1) * v.ofLp 1 ^ 2 = 1 := by
          field_simp [hv1]; exact hv_sq
        have hw_fac : ((w.ofLp 0 / w.ofLp 1) ^ 2 + 1) * w.ofLp 1 ^ 2 = 1 := by
          field_simp [hw1]; exact hw_sq
        have hpos : 0 < (v.ofLp 0 / v.ofLp 1) ^ 2 + 1 := by positivity
        have hsq_eq : v.ofLp 1 ^ 2 = w.ofLp 1 ^ 2 := by
          apply mul_left_cancel₀ hpos.ne'
          calc ((v.ofLp 0 / v.ofLp 1) ^ 2 + 1) * v.ofLp 1 ^ 2 = 1 := hv_fac
            _ = ((w.ofLp 0 / w.ofLp 1) ^ 2 + 1) * w.ofLp 1 ^ 2 := hw_fac.symm
            _ = ((v.ofLp 0 / v.ofLp 1) ^ 2 + 1) * w.ofLp 1 ^ 2 := by rw [hratio]
        have h1_eq : v.ofLp 1 = w.ofLp 1 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
          · exact heq
          · exfalso
            by_cases hv_pos : 0 ≤ v.ofLp 1
            · have hw_pos : 0 ≤ w.ofLp 1 := hsgn.mp hv_pos
              linarith [lt_of_le_of_ne hv_pos (Ne.symm hv1)]
            · have hv_neg : v.ofLp 1 < 0 := not_le.mp hv_pos
              have hw_neg : w.ofLp 1 < 0 := not_le.mp fun hw_pos ↦ hv_pos (hsgn.mpr hw_pos)
              linarith
        have h0_eq : v.ofLp 0 = w.ofLp 0 := by
          calc v.ofLp 0 = (v.ofLp 0 / v.ofLp 1) * v.ofLp 1 := (div_mul_cancel₀ _ hv1).symm
            _ = (w.ofLp 0 / w.ofLp 1) * w.ofLp 1 := by rw [hratio, h1_eq]
            _ = w.ofLp 0 := div_mul_cancel₀ _ hw1
        ext i; fin_cases i <;> [exact h0_eq; exact h1_eq]
    rw [hS_eq]
    exact hS₀_fin.union hS₁_fin
  refine (hS_fin.preimage perpUnit2_injective.injOn).subset ?_
  rintro ξ ⟨hξ, hH⟩
  exact ⟨by rw [norm_perpUnit2, hξ], hH⟩

end LeadingHomogeneous

/-! ### 2. Coordinate Rotation and Algebraic Cauchy Root Bound -/

section CauchyBound

private noncomputable def unrotCoords (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → MvPolynomial (Fin 2) ℝ :=
  fun i ↦ MvPolynomial.C (-(perpUnit2 ξ₀).ofLp i) * MvPolynomial.X 0 +
    MvPolynomial.C (ξ₀.ofLp i) * MvPolynomial.X 1

/-- Polynomial $Q$ expressed in the rotated coordinates $(w, t)$ associated with the
unit normal $\xi_0$, where $z = w(-\xi_0^\perp) + t\xi_0$. -/
noncomputable def rotPoly (Q : MvPolynomial (Fin 2) ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (unrotCoords ξ₀) Q

/-- Definitional unfolding of `rotPoly`. -/
theorem rotPoly_def (Q : MvPolynomial (Fin 2) ℝ) (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    rotPoly Q ξ₀ = MvPolynomial.aeval (fun i : Fin 2 ↦
      MvPolynomial.C (-(perpUnit2 ξ₀).ofLp i) * MvPolynomial.X 0 +
        MvPolynomial.C (ξ₀.ofLp i) * MvPolynomial.X 1) Q := by
  rfl

private lemma norm_sq_eq_one_two' {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 = 1 := by
  have hsq : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma eval_map_aeval_fin2_ℂ (f : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (Q : MvPolynomial (Fin 2) ℝ) (y : Fin 2 → ℂ) :
    MvPolynomial.eval y (MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval f Q)) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval y (MvPolynomial.map Complex.ofRealHom (f i)))
        (MvPolynomial.map Complex.ofRealHom Q) := by
  let L : MvPolynomial (Fin 2) ℝ →+* ℂ :=
    (MvPolynomial.eval y).comp
      ((MvPolynomial.map Complex.ofRealHom).comp (MvPolynomial.aeval f).toRingHom)
  let R : MvPolynomial (Fin 2) ℝ →+* ℂ :=
    (MvPolynomial.eval
        (fun i ↦ MvPolynomial.eval y (MvPolynomial.map Complex.ofRealHom (f i)))).comp
      (MvPolynomial.map Complex.ofRealHom)
  change L Q = R Q
  have hLR : L = R := MvPolynomial.ringHom_ext (fun r ↦ by simp [L, R]) (fun i ↦ by simp [L, R])
  exact RingHom.congr_fun hLR Q

private lemma complex_coord_decomp {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    (z : Fin 2 → ℂ) (i : Fin 2) :
    (-(perpUnit2 ξ₀).ofLp i : ℂ) * complexDot (-perpUnit2 ξ₀) z +
        (ξ₀.ofLp i : ℂ) * complexDot ξ₀ z = z i := by
  have h1 : (ξ₀.ofLp 0 : ℂ) ^ 2 + (ξ₀.ofLp 1 : ℂ) ^ 2 = 1 := by
    exact_mod_cast norm_sq_eq_one_two' hξ₀
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, complexDot_apply, PiLp.neg_apply,
      perpUnit2_ofLp_zero, perpUnit2_ofLp_one, Complex.ofReal_neg, neg_neg]
    linear_combination z 0 * h1
  · simp only [Fin.isValue, Fin.mk_one, complexDot_apply, PiLp.neg_apply,
      perpUnit2_ofLp_zero, perpUnit2_ofLp_one, Complex.ofReal_neg]
    linear_combination z 1 * h1

/-- Evaluating the complexified `rotPoly Q ξ₀` at
`![complexDot (-perpUnit2 ξ₀) z, complexDot ξ₀ z]` equals evaluating the complexified `Q` at
`z`. -/
theorem eval_map_rotPoly (Q : MvPolynomial (Fin 2) ℝ)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) (z : Fin 2 → ℂ) :
    MvPolynomial.eval ![complexDot (-perpUnit2 ξ₀) z, complexDot ξ₀ z]
        (MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)) =
      MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom Q) := by
  rw [rotPoly, eval_map_aeval_fin2_ℂ]
  have hv : (fun i ↦ MvPolynomial.eval ![complexDot (-perpUnit2 ξ₀) z, complexDot ξ₀ z]
      (MvPolynomial.map Complex.ofRealHom (unrotCoords ξ₀ i))) = z := by
    ext i
    simp only [unrotCoords, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofRealHom_eq_coe, Complex.ofReal_neg]
    exact complex_coord_decomp hξ₀ z i
  rw [hv]

private lemma isHomogeneous_unrotCoords (ξ₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (unrotCoords ξ₀ i).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_C_mul_X (-(perpUnit2 ξ₀).ofLp i) 0).add
    (MvPolynomial.isHomogeneous_C_mul_X (ξ₀.ofLp i) 1)

/-- Total degree of the complexified `rotPoly Q ξ₀` is at most `Q.totalDegree`. -/
theorem totalDegree_map_rotPoly_le (Q : MvPolynomial (Fin 2) ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    (MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)).totalDegree ≤ Q.totalDegree := by
  have hmap : (MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)).totalDegree ≤
      (rotPoly Q ξ₀).totalDegree := by
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  refine hmap.trans ?_
  have hdecomp : rotPoly Q ξ₀ = ∑ j ∈ Finset.range (Q.totalDegree + 1),
      MvPolynomial.aeval (unrotCoords ξ₀) (Q.homogeneousComponent j) := by
    rw [rotPoly, ← map_sum, MvPolynomial.sum_homogeneousComponent]
  rw [hdecomp]
  refine (MvPolynomial.totalDegree_finsetSum (Finset.range (Q.totalDegree + 1))
    (fun j ↦ MvPolynomial.aeval (unrotCoords ξ₀) (Q.homogeneousComponent j))).trans
    (Finset.sup_le fun j hj ↦ ?_)
  have hj_le : j ≤ Q.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hhom : (MvPolynomial.aeval (unrotCoords ξ₀) (Q.homogeneousComponent j)).IsHomogeneous
      (1 * j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous j Q).aeval (unrotCoords ξ₀)
      (isHomogeneous_unrotCoords ξ₀)
  rw [one_mul] at hhom
  exact hhom.totalDegree_le.trans hj_le

/-- Using `rotToE1_perp`, the coefficient of `X 0 ^ Q.totalDegree` in `rotPoly Q ξ₀` equals
`(-1) ^ Q.totalDegree * MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q)`. -/
theorem coeff_map_rotPoly_single_zero (Q : MvPolynomial (Fin 2) ℝ)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) :
    (MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)).coeff
        (Finsupp.single 0 Q.totalDegree) =
      (((-1 : ℝ) ^ Q.totalDegree *
        MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q) : ℝ) : ℂ) := by
  let N : ℕ := Q.totalDegree
  rw [MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe]
  congr 1
  have hdecomp : rotPoly Q ξ₀ =
      (∑ j ∈ Finset.range N, MvPolynomial.aeval (unrotCoords ξ₀) (Q.homogeneousComponent j)) +
        MvPolynomial.aeval (unrotCoords ξ₀) (leadingHomog Q) := by
    rw [rotPoly, leadingHomog_def, ← map_sum (MvPolynomial.aeval (unrotCoords ξ₀)), ← map_add,
      ← Finset.sum_range_succ, MvPolynomial.sum_homogeneousComponent]
  rw [hdecomp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
  have hlow : ∑ x ∈ Finset.range N,
      (MvPolynomial.aeval (unrotCoords ξ₀) (Q.homogeneousComponent x)).coeff
        (Finsupp.single 0 N) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : N ≠ j := (Finset.mem_range.mp hj).ne'
    have hhom : (MvPolynomial.aeval (unrotCoords ξ₀) (Q.homogeneousComponent j)).IsHomogeneous
        (1 * j) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous j Q).aeval (unrotCoords ξ₀)
        (isHomogeneous_unrotCoords ξ₀)
    rw [one_mul] at hhom
    exact hhom.coeff_eq_zero (by simpa [Finsupp.degree_single] using hj_ne)
  rw [hlow, zero_add]
  let H_rot := MvPolynomial.aeval (unrotCoords ξ₀) (leadingHomog Q)
  have hH_hom : H_rot.IsHomogeneous N := by
    simpa only [H_rot, one_mul] using
      (isHomogeneous_leadingHomog Q).aeval (unrotCoords ξ₀) (isHomogeneous_unrotCoords ξ₀)
  have heval : MvPolynomial.eval ![1, 0] H_rot = H_rot.coeff (Finsupp.single 0 N) := by
    rw [MvPolynomial.eval_eq']
    have hterm : ∀ d ∈ H_rot.support,
        H_rot.coeff d * (∏ i : Fin 2, (![(1 : ℝ), 0] i) ^ d i) =
          if d = Finsupp.single 0 N then H_rot.coeff (Finsupp.single 0 N) else 0 := by
      intro d hd
      rw [Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
      by_cases hds : d = Finsupp.single 0 N
      · subst hds; simp
      · rw [ite_eq_right_iff.mpr (fun hc ↦ (hds hc).elim)]
        have hd_deg : d 0 + d 1 = N := by
          have h := hH_hom.degree_eq_sum_deg_support hd
          have hsum : ∑ i ∈ d.support, d i = d 0 + d 1 := by
            simpa [Finsupp.sum] using
              (Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)).trans (Fin.sum_univ_two d)
          omega
        have hd1_ne : d 1 ≠ 0 := by
          intro hd1
          apply hds
          ext i; fin_cases i
          · simp [show d 0 = N by omega]
          · simp [hd1]
        rw [zero_pow hd1_ne, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  rw [← heval]
  have hsym : (rotToE1 ξ₀ hξ₀).symm (EuclideanSpace.single 0 1) = -perpUnit2 ξ₀ := by
    have h := congrArg (fun z ↦ -((rotToE1 ξ₀ hξ₀).symm z)) (rotToE1_perp ξ₀ hξ₀)
    simp only [map_neg, LinearIsometryEquiv.symm_apply_apply, neg_neg] at h
    exact h.symm
  have heval2 : MvPolynomial.eval ![1, 0] H_rot =
      MvPolynomial.eval (WithLp.ofLp ((rotToE1 ξ₀ hξ₀).symm (EuclideanSpace.single 0 1)))
        (leadingHomog Q) := by
    dsimp [H_rot]
    have hrot : WithLp.ofLp ((rotToE1 ξ₀ hξ₀).symm (EuclideanSpace.single 0 1)) =
        fun i : Fin 2 ↦ -(perpUnit2 ξ₀).ofLp i := by
      rw [hsym]
      ext i; simp
    rw [hrot]
    induction leadingHomog Q using MvPolynomial.induction_on with
    | C a => simp
    | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X P i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih, unrotCoords,
        MvPolynomial.eval_add, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero]
  have hsm : WithLp.ofLp ((rotToE1 ξ₀ hξ₀).symm (EuclideanSpace.single 0 1)) =
      (-1 : ℝ) • WithLp.ofLp (perpUnit2 ξ₀) := by
    rw [hsym]
    ext i; simp
  rw [heval2, hsm, isHomogeneous_eval_smul (isHomogeneous_leadingHomog Q)]

/-- If `MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q) ≠ 0`, then the leading
coefficient of `X 0 ^ Q.totalDegree` in the complexified `rotPoly Q ξ₀` is nonzero. -/
theorem coeff_map_rotPoly_single_zero_ne_zero {Q : MvPolynomial (Fin 2) ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    (hQ_nonasymp : MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q) ≠ 0) :
    (MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)).coeff
        (Finsupp.single 0 Q.totalDegree) ≠ 0 := by
  rw [coeff_map_rotPoly_single_zero Q hξ₀, Ne, Complex.ofReal_eq_zero]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hQ_nonasymp

private lemma mvPolynomial_eval_split_leading {N : ℕ} (R : MvPolynomial (Fin 2) ℂ)
    (hc : R.coeff (Finsupp.single 0 N) ≠ 0) (w t : ℂ) :
    R.eval ![w, t] = R.coeff (Finsupp.single 0 N) * w ^ N +
      ∑ d ∈ R.support.erase (Finsupp.single 0 N), R.coeff d * w ^ d 0 * t ^ d 1 := by
  have hmem : Finsupp.single 0 N ∈ R.support := MvPolynomial.mem_support_iff.mpr hc
  rw [MvPolynomial.eval_eq', ← Finset.add_sum_erase _ _ hmem]
  have hlead : R.coeff (Finsupp.single 0 N) *
      ∏ i : Fin 2, (![w, t] i) ^ (Finsupp.single 0 N i) =
      R.coeff (Finsupp.single 0 N) * w ^ N := by
    rw [Fin.prod_univ_two]
    simp
  rw [hlead]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma erase_single_zero_deg_lt {N : ℕ} {R : MvPolynomial (Fin 2) ℂ}
    (hdeg : R.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ R.support.erase (Finsupp.single 0 N)) :
    d 0 < N ∧ d 0 + d 1 ≤ N := by
  have hd_mem : d ∈ R.support := Finset.mem_of_mem_erase hd
  have hd_ne : d ≠ Finsupp.single 0 N := Finset.ne_of_mem_erase hd
  have hsum : d 0 + d 1 ≤ N := by
    have hle := MvPolynomial.le_totalDegree hd_mem
    rw [Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl), Fin.sum_univ_two] at hle
    exact hle.trans hdeg
  refine ⟨?_, hsum⟩
  by_contra hge
  push Not at hge
  apply hd_ne
  ext i; fin_cases i
  · simp; omega
  · simp; omega

private lemma degree_pos_of_eval_eq_zero {N : ℕ} {R : MvPolynomial (Fin 2) ℂ}
    (hdeg : R.totalDegree ≤ N) (hc : R.coeff (Finsupp.single 0 N) ≠ 0)
    {w t : ℂ} (hR : R.eval ![w, t] = 0) : 1 ≤ N := by
  by_contra hN0
  have hN : N = 0 := by omega
  subst hN
  have hsplit := mvPolynomial_eval_split_leading R hc w t
  have herase : R.support.erase (Finsupp.single 0 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    have h := (erase_single_zero_deg_lt hdeg hd).1
    omega
  rw [hR, herase, Finset.sum_empty, add_zero, pow_zero, mul_one] at hsplit
  exact hc hsplit.symm

/-- Elementary Cauchy root bound for `1 ≤ ‖t‖`: if `R : MvPolynomial (Fin 2) ℂ` has
`R.totalDegree ≤ N` and nonzero leading `X 0 ^ N` coefficient `cN₀ ≠ 0`, then any root `(w, t)`
with `1 ≤ ‖t‖` satisfies `‖w / t‖ ≤ max 1 (‖cN₀‖⁻¹ * ∑ d ∈ S, ‖R.coeff d‖)`. -/
theorem mvPolynomial_cauchy_bound_div_of_one_le {N : ℕ} {R : MvPolynomial (Fin 2) ℂ}
    (hdeg : R.totalDegree ≤ N) (hc : R.coeff (Finsupp.single 0 N) ≠ 0)
    {w t : ℂ} (hR : R.eval ![w, t] = 0) (ht : 1 ≤ ‖t‖) :
    ‖w / t‖ ≤
      max 1 (‖R.coeff (Finsupp.single 0 N)‖⁻¹ *
        ∑ d ∈ R.support.erase (Finsupp.single 0 N), ‖R.coeff d‖) := by
  by_cases hu : ‖w / t‖ ≤ 1
  · exact hu.trans (le_max_left _ _)
  push Not at hu
  have hN : 1 ≤ N := degree_pos_of_eval_eq_zero hdeg hc hR
  have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht
  have ht_ne : t ≠ 0 := norm_ne_zero_iff.mp ht_pos.ne'
  set cN₀ := R.coeff (Finsupp.single 0 N)
  set S := R.support.erase (Finsupp.single 0 N)
  have hsplit := mvPolynomial_eval_split_leading R hc w t
  rw [hR] at hsplit
  have hlead_eq : cN₀ * w ^ N = -∑ d ∈ S, R.coeff d * w ^ d 0 * t ^ d 1 :=
    eq_neg_of_add_eq_zero_left hsplit.symm
  have hnorm_le : ‖cN₀‖ * ‖w‖ ^ N ≤ ∑ d ∈ S, ‖R.coeff d‖ * ‖w‖ ^ d 0 * ‖t‖ ^ d 1 := by
    have h1 : ‖cN₀‖ * ‖w‖ ^ N = ‖cN₀ * w ^ N‖ := by rw [norm_mul, norm_pow]
    rw [h1, hlead_eq, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have htN_pos : 0 < ‖t‖ ^ N := pow_pos ht_pos N
  have hdiv_le : ‖cN₀‖ * ‖w / t‖ ^ N ≤
      (∑ d ∈ S, ‖R.coeff d‖) * ‖w / t‖ ^ (N - 1) := by
    have hLHS : ‖cN₀‖ * ‖w / t‖ ^ N = (‖cN₀‖ * ‖w‖ ^ N) / ‖t‖ ^ N := by
      rw [norm_div, div_pow, mul_div_assoc']
    rw [hLHS, Finset.sum_mul]
    refine (div_le_div_of_nonneg_right hnorm_le htN_pos.le).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    obtain ⟨hd0_lt, hd_sum⟩ := erase_single_zero_deg_lt hdeg hd
    have hw_eq : ‖w‖ = ‖w / t‖ * ‖t‖ := by rw [norm_div, div_mul_cancel₀ _ ht_pos.ne']
    have hpow_t : ‖t‖ ^ (d 0 + d 1) ≤ ‖t‖ ^ N := pow_le_pow_right₀ ht hd_sum
    have hpow_u : ‖w / t‖ ^ d 0 ≤ ‖w / t‖ ^ (N - 1) :=
      pow_le_pow_right₀ hu.le (Nat.le_pred_of_lt hd0_lt)
    have hterm : (‖R.coeff d‖ * ‖w‖ ^ d 0 * ‖t‖ ^ d 1) / ‖t‖ ^ N =
        ‖R.coeff d‖ * ‖w / t‖ ^ d 0 * (‖t‖ ^ (d 0 + d 1) / ‖t‖ ^ N) := by
      rw [hw_eq, mul_pow, pow_add]
      ring
    rw [hterm]
    have hfrac_le : ‖t‖ ^ (d 0 + d 1) / ‖t‖ ^ N ≤ 1 := (div_le_one htN_pos).mpr hpow_t
    calc ‖R.coeff d‖ * ‖w / t‖ ^ d 0 * (‖t‖ ^ (d 0 + d 1) / ‖t‖ ^ N)
        ≤ ‖R.coeff d‖ * ‖w / t‖ ^ d 0 * 1 := by
          gcongr
      _ ≤ ‖R.coeff d‖ * ‖w / t‖ ^ (N - 1) := by
          rw [mul_one]
          gcongr
  have hu_pow_pos : 0 < ‖w / t‖ ^ (N - 1) := pow_pos (lt_trans zero_lt_one hu) (N - 1)
  have hc_pos : 0 < ‖cN₀‖ := norm_pos_iff.mpr hc
  have hstep : ‖cN₀‖ * ‖w / t‖ ≤ ∑ d ∈ S, ‖R.coeff d‖ := by
    have hmul : (‖cN₀‖ * ‖w / t‖) * ‖w / t‖ ^ (N - 1) ≤
        (∑ d ∈ S, ‖R.coeff d‖) * ‖w / t‖ ^ (N - 1) := by
      have hpow : ‖w / t‖ ^ N = ‖w / t‖ * ‖w / t‖ ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
      rwa [mul_assoc, ← hpow]
    exact le_of_mul_le_mul_right hmul hu_pow_pos
  have hbound : ‖w / t‖ ≤ ‖cN₀‖⁻¹ * ∑ d ∈ S, ‖R.coeff d‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc_pos, mul_comm]
    exact hstep
  exact hbound.trans (le_max_right _ _)

/-- Elementary Cauchy root bound for `‖t‖ ≤ 1`: if `R : MvPolynomial (Fin 2) ℂ` has
`R.totalDegree ≤ N` and nonzero leading `X 0 ^ N` coefficient `cN₀ ≠ 0`, then any root `(w, t)`
with `‖t‖ ≤ 1` satisfies `‖w‖ ≤ max 1 (‖cN₀‖⁻¹ * ∑ d ∈ S, ‖R.coeff d‖)`. -/
theorem mvPolynomial_cauchy_bound_of_le_one {N : ℕ} {R : MvPolynomial (Fin 2) ℂ}
    (hdeg : R.totalDegree ≤ N) (hc : R.coeff (Finsupp.single 0 N) ≠ 0)
    {w t : ℂ} (hR : R.eval ![w, t] = 0) (ht : ‖t‖ ≤ 1) :
    ‖w‖ ≤
      max 1 (‖R.coeff (Finsupp.single 0 N)‖⁻¹ *
        ∑ d ∈ R.support.erase (Finsupp.single 0 N), ‖R.coeff d‖) := by
  by_cases hw : ‖w‖ ≤ 1
  · exact hw.trans (le_max_left _ _)
  push Not at hw
  have hN : 1 ≤ N := degree_pos_of_eval_eq_zero hdeg hc hR
  set cN₀ := R.coeff (Finsupp.single 0 N)
  set S := R.support.erase (Finsupp.single 0 N)
  have hsplit := mvPolynomial_eval_split_leading R hc w t
  rw [hR] at hsplit
  have hlead_eq : cN₀ * w ^ N = -∑ d ∈ S, R.coeff d * w ^ d 0 * t ^ d 1 :=
    eq_neg_of_add_eq_zero_left hsplit.symm
  have hnorm_le : ‖cN₀‖ * ‖w‖ ^ N ≤ (∑ d ∈ S, ‖R.coeff d‖) * ‖w‖ ^ (N - 1) := by
    have h1 : ‖cN₀‖ * ‖w‖ ^ N = ‖cN₀ * w ^ N‖ := by rw [norm_mul, norm_pow]
    rw [h1, hlead_eq, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    obtain ⟨hd0_lt, _⟩ := erase_single_zero_deg_lt hdeg hd
    have ht_pow : ‖t‖ ^ d 1 ≤ 1 := pow_le_one₀ (norm_nonneg t) ht
    have hw_pow : ‖w‖ ^ d 0 ≤ ‖w‖ ^ (N - 1) :=
      pow_le_pow_right₀ hw.le (Nat.le_pred_of_lt hd0_lt)
    calc ‖R.coeff d‖ * ‖w‖ ^ d 0 * ‖t‖ ^ d 1
        ≤ ‖R.coeff d‖ * ‖w‖ ^ d 0 * 1 := by gcongr
      _ ≤ ‖R.coeff d‖ * ‖w‖ ^ (N - 1) := by rw [mul_one]; gcongr
  have hw_pow_pos : 0 < ‖w‖ ^ (N - 1) := pow_pos (lt_trans zero_lt_one hw) (N - 1)
  have hc_pos : 0 < ‖cN₀‖ := norm_pos_iff.mpr hc
  have hstep : ‖cN₀‖ * ‖w‖ ≤ ∑ d ∈ S, ‖R.coeff d‖ := by
    have hmul : (‖cN₀‖ * ‖w‖) * ‖w‖ ^ (N - 1) ≤ (∑ d ∈ S, ‖R.coeff d‖) * ‖w‖ ^ (N - 1) := by
      have hpow : ‖w‖ ^ N = ‖w‖ * ‖w‖ ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
      rwa [mul_assoc, ← hpow]
    exact le_of_mul_le_mul_right hmul hw_pow_pos
  have hbound : ‖w‖ ≤ ‖cN₀‖⁻¹ * ∑ d ∈ S, ‖R.coeff d‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc_pos, mul_comm]
    exact hstep
  exact hbound.trans (le_max_right _ _)

end CauchyBound

/-! ### 3. Growth Bounds Along Branches (`\label{L:growth}`) -/

section GrowthLemma

private lemma abs_ofLp_le_one {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (i : Fin 2) :
    ‖(ξ.ofLp i : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le ξ i).trans_eq hξ

private lemma branch_eval_rotPoly_eq_zero {Q : MvPolynomial (Fin 2) ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) {t : ℂ} {z : Fin 2 → ℂ}
    (hz : z ∈ complexLine ξ₀ t ∩ complexCurve Q) :
    (MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)).eval
        ![complexDot (-perpUnit2 ξ₀) z, t] = 0 := by
  have hdot : complexDot ξ₀ z = t := (mem_complexLine_iff_complexDot.mp hz.1)
  rw [← hdot, eval_map_rotPoly Q hξ₀ z]
  exact mem_complexCurve_iff.mp hz.2

private lemma branch_coord_decomp {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    {t : ℂ} {z : Fin 2 → ℂ} (hz : z ∈ complexLine ξ₀ t) (i : Fin 2) :
    z i = (-(perpUnit2 ξ₀).ofLp i : ℂ) * complexDot (-perpUnit2 ξ₀) z +
      (ξ₀.ofLp i : ℂ) * t := by
  have hdot : complexDot ξ₀ z = t := mem_complexLine_iff_complexDot.mp hz
  rw [← hdot, complex_coord_decomp hξ₀ z i]

/-- **Lemma (`\label{L:growth}`, asymptotic repair, Section 5 of `arXiv:2102.12275v1`)**:
For any non-asymptotic direction $\xi_0$ with $Q_N(\xi_0^\perp) \neq 0$,
any map $F : U \to X(\xi_0, t) \cap \Gamma^{\mathbb{C}}$ satisfies $\|F(t)_i / t\| \le C$
for all $t \in U$ with $1 \le \|t\|$. -/
theorem lemma_growth_asymptotic {Q : MvPolynomial (Fin 2) ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    (hQ_nonasymp : MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q) ≠ 0)
    {U : Set ℂ} {F : ℂ → Fin 2 → ℂ}
    (hF : ∀ t ∈ U, F t ∈ complexLine ξ₀ t ∩ complexCurve Q) :
    ∃ C > 0, ∀ t ∈ U, 1 ≤ ‖t‖ → ∀ i : Fin 2, ‖F t i / t‖ ≤ C := by
  let R := MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)
  let N := Q.totalDegree
  have hdeg : R.totalDegree ≤ N := totalDegree_map_rotPoly_le Q ξ₀
  have hc : R.coeff (Finsupp.single 0 N) ≠ 0 :=
    coeff_map_rotPoly_single_zero_ne_zero hξ₀ hQ_nonasymp
  let B : ℝ := max 1 (‖R.coeff (Finsupp.single 0 N)‖⁻¹ *
    ∑ d ∈ R.support.erase (Finsupp.single 0 N), ‖R.coeff d‖)
  refine ⟨B + 1, by linarith [le_max_left 1 (‖R.coeff (Finsupp.single 0 N)‖⁻¹ *
    ∑ d ∈ R.support.erase (Finsupp.single 0 N), ‖R.coeff d‖)], fun t ht ht1 i ↦ ?_⟩
  have ht_ne : t ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one ht1).ne'
  have hbound : ‖complexDot (-perpUnit2 ξ₀) (F t) / t‖ ≤ B :=
    mvPolynomial_cauchy_bound_div_of_one_le hdeg hc
      (branch_eval_rotPoly_eq_zero hξ₀ (hF t ht)) ht1
  have hdiv : F t i / t =
      (-(perpUnit2 ξ₀).ofLp i : ℂ) * (complexDot (-perpUnit2 ξ₀) (F t) / t) +
        (ξ₀.ofLp i : ℂ) := by
    have hc_dec := branch_coord_decomp hξ₀ (hF t ht).1 i
    rw [hc_dec, add_div, mul_div_assoc', mul_div_cancel_right₀ _ ht_ne]
  rw [hdiv]
  have hperp_le : ‖(-(perpUnit2 ξ₀).ofLp i : ℂ)‖ ≤ 1 := by
    simpa using abs_ofLp_le_one (norm_perpUnit2 ξ₀ ▸ hξ₀) i
  have hξ_le : ‖(ξ₀.ofLp i : ℂ)‖ ≤ 1 := abs_ofLp_le_one hξ₀ i
  calc ‖(-(perpUnit2 ξ₀).ofLp i : ℂ) * (complexDot (-perpUnit2 ξ₀) (F t) / t) +
        (ξ₀.ofLp i : ℂ)‖
      ≤ ‖(-(perpUnit2 ξ₀).ofLp i : ℂ) * (complexDot (-perpUnit2 ξ₀) (F t) / t)‖ +
          ‖(ξ₀.ofLp i : ℂ)‖ := norm_add_le _ _
    _ = ‖(-(perpUnit2 ξ₀).ofLp i : ℂ)‖ * ‖complexDot (-perpUnit2 ξ₀) (F t) / t‖ +
          ‖(ξ₀.ofLp i : ℂ)‖ := by rw [norm_mul]
    _ ≤ 1 * B + 1 := by gcongr
    _ = B + 1 := one_mul B |>.symm ▸ by ring

/-- **Lemma (`\label{L:growth}`, global on $U$ avoiding $0$, Section 5 of `arXiv:2102.12275v1`)**:
Under the same hypotheses as `lemma_growth_asymptotic` together with $0 \notin \overline{U}$,
$\|F(t)_i / t\| \le C$ uniformly for all $t \in U$. -/
theorem lemma_growth_of_notMem_closure_zero {Q : MvPolynomial (Fin 2) ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    (hQ_nonasymp : MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q) ≠ 0)
    {U : Set ℂ} (h0 : (0 : ℂ) ∉ closure U) {F : ℂ → Fin 2 → ℂ}
    (hF : ∀ t ∈ U, F t ∈ complexLine ξ₀ t ∩ complexCurve Q) :
    ∃ C > 0, ∀ t ∈ U, ∀ i : Fin 2, ‖F t i / t‖ ≤ C := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0
  have hδ_le : ∀ t ∈ U, δ ≤ ‖t‖ := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    exact hball (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt)) (subset_closure ht)
  obtain ⟨C₁, hC₁, hgrowth⟩ := lemma_growth_asymptotic hξ₀ hQ_nonasymp hF
  let R := MvPolynomial.map Complex.ofRealHom (rotPoly Q ξ₀)
  let N := Q.totalDegree
  have hdeg : R.totalDegree ≤ N := totalDegree_map_rotPoly_le Q ξ₀
  have hc : R.coeff (Finsupp.single 0 N) ≠ 0 :=
    coeff_map_rotPoly_single_zero_ne_zero hξ₀ hQ_nonasymp
  let B : ℝ := max 1 (‖R.coeff (Finsupp.single 0 N)‖⁻¹ *
    ∑ d ∈ R.support.erase (Finsupp.single 0 N), ‖R.coeff d‖)
  refine ⟨max C₁ ((B + 1) / δ), lt_of_lt_of_le hC₁ (le_max_left _ _), fun t ht i ↦ ?_⟩
  rcases le_or_gt 1 ‖t‖ with ht1 | ht1
  · exact (hgrowth t ht ht1 i).trans (le_max_left _ _)
  · have hbound : ‖complexDot (-perpUnit2 ξ₀) (F t)‖ ≤ B :=
      mvPolynomial_cauchy_bound_of_le_one hdeg hc
        (branch_eval_rotPoly_eq_zero hξ₀ (hF t ht)) ht1.le
    have hc_dec := branch_coord_decomp hξ₀ (hF t ht).1 i
    have hperp_le : ‖(-(perpUnit2 ξ₀).ofLp i : ℂ)‖ ≤ 1 := by
      simpa using abs_ofLp_le_one (norm_perpUnit2 ξ₀ ▸ hξ₀) i
    have hξ_le : ‖(ξ₀.ofLp i : ℂ)‖ ≤ 1 := abs_ofLp_le_one hξ₀ i
    have hnum_le : ‖F t i‖ ≤ B + 1 := by
      rw [hc_dec]
      calc ‖(-(perpUnit2 ξ₀).ofLp i : ℂ) * complexDot (-perpUnit2 ξ₀) (F t) +
            (ξ₀.ofLp i : ℂ) * t‖
          ≤ ‖(-(perpUnit2 ξ₀).ofLp i : ℂ)‖ * ‖complexDot (-perpUnit2 ξ₀) (F t)‖ +
              ‖(ξ₀.ofLp i : ℂ)‖ * ‖t‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ 1 * B + 1 * 1 := by gcongr
        _ = B + 1 := by ring
    calc ‖F t i / t‖ = ‖F t i‖ / ‖t‖ := norm_div _ _
      _ ≤ (B + 1) / δ := div_le_div₀ (by positivity) hnum_le hδ (hδ_le t ht)
      _ ≤ max C₁ ((B + 1) / δ) := le_max_right _ _

end GrowthLemma

/-! ### 4. Polynomial Degree Upper Bound (`\label{L:above}`) -/

section DegreeUpperBound

/-- If a complex polynomial `PC : ℂ[X]` satisfies `‖PC.eval t‖ ≤ C * ‖t‖ ^ m` on an unbounded set
`S ⊆ ℂ`, then `PC.natDegree ≤ m`. -/
theorem natDegree_le_of_norm_eval_le {PC : ℂ[X]} {m : ℕ} {S : Set ℂ} {C R : ℝ}
    (hbound : ∀ t ∈ S, R ≤ ‖t‖ → ‖PC.eval t‖ ≤ C * ‖t‖ ^ m)
    (hunbdd : ∀ M : ℝ, ∃ t ∈ S, M ≤ ‖t‖) :
    PC.natDegree ≤ m := by
  by_contra hgt
  push Not at hgt
  set d := PC.natDegree
  have hd_pos : 1 ≤ d := by omega
  have hPC_ne : PC ≠ 0 := fun h0 ↦ by
    have hd0 : d = 0 := by simp [d, h0]
    omega
  have hlc_ne : PC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPC_ne
  have hlc_pos : 0 < ‖PC.leadingCoeff‖ := norm_pos_iff.mpr hlc_ne
  let A : ℝ := ∑ k ∈ Finset.range d, ‖PC.coeff k‖
  let M : ℝ := max (max 1 R) ((|C| + A + 1) / ‖PC.leadingCoeff‖)
  obtain ⟨t, htS, htM⟩ := hunbdd M
  have ht1 : 1 ≤ ‖t‖ := ((le_max_left 1 R).trans (le_max_left _ _)).trans htM
  have htR : R ≤ ‖t‖ := ((le_max_right 1 R).trans (le_max_left _ _)).trans htM
  have htm : (|C| + A + 1) / ‖PC.leadingCoeff‖ ≤ ‖t‖ := (le_max_right _ _).trans htM
  have hsplit : PC.leadingCoeff * t ^ d =
      PC.eval t - ∑ k ∈ Finset.range d, PC.coeff k * t ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    ring
  have hnorm_lead : ‖PC.leadingCoeff‖ * ‖t‖ ^ d ≤
      (|C| + A) * ‖t‖ ^ (d - 1) := by
    have h1 : ‖PC.leadingCoeff‖ * ‖t‖ ^ d = ‖PC.leadingCoeff * t ^ d‖ := by
      rw [norm_mul, norm_pow]
    rw [h1, hsplit]
    have hsum_le : ‖∑ k ∈ Finset.range d, PC.coeff k * t ^ k‖ ≤ A * ‖t‖ ^ (d - 1) := by
      rw [show A * ‖t‖ ^ (d - 1) = ∑ k ∈ Finset.range d, ‖PC.coeff k‖ * ‖t‖ ^ (d - 1) by
        dsimp [A]; rw [Finset.sum_mul]]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, norm_pow]
      have hk_le : k ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
      gcongr
    have hev_le : ‖PC.eval t‖ ≤ |C| * ‖t‖ ^ (d - 1) := by
      calc ‖PC.eval t‖ ≤ C * ‖t‖ ^ m := hbound t htS htR
        _ ≤ |C| * ‖t‖ ^ m := by
          gcongr
          exact le_abs_self C
        _ ≤ |C| * ‖t‖ ^ (d - 1) := by
          gcongr
          exact Nat.le_pred_of_lt hgt
    calc ‖PC.eval t - ∑ k ∈ Finset.range d, PC.coeff k * t ^ k‖
        ≤ ‖PC.eval t‖ + ‖∑ k ∈ Finset.range d, PC.coeff k * t ^ k‖ := norm_sub_le _ _
      _ ≤ |C| * ‖t‖ ^ (d - 1) + A * ‖t‖ ^ (d - 1) := add_le_add hev_le hsum_le
      _ = (|C| + A) * ‖t‖ ^ (d - 1) := by ring
  have ht_pow_pos : 0 < ‖t‖ ^ (d - 1) := pow_pos (lt_of_lt_of_le zero_lt_one ht1) (d - 1)
  have hlin : ‖PC.leadingCoeff‖ * ‖t‖ ≤ |C| + A := by
    have hmul : (‖PC.leadingCoeff‖ * ‖t‖) * ‖t‖ ^ (d - 1) ≤ (|C| + A) * ‖t‖ ^ (d - 1) := by
      have hpow : ‖t‖ ^ d = ‖t‖ * ‖t‖ ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
      rwa [mul_assoc, ← hpow]
    exact le_of_mul_le_mul_right hmul ht_pow_pos
  have hcontra : |C| + A + 1 ≤ ‖PC.leadingCoeff‖ * ‖t‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hlc_pos).mp htm
  linarith

/-- **Lemma (`\label{L:above}`, Section 5 of `arXiv:2102.12275v1`)**:
For a smooth semi-algebraic convex body $K \subset \mathbb{R}^2$ and any order $m \in \mathbb{N}$,
outside a finite exceptional set $E_0 \subset S^1$, every polynomial $P$ matching
$A_K(\xi, t)^m$ on $(\rho_-(\xi), \rho_+(\xi))$ satisfies $\deg_t P \le m$. -/
theorem lemma_above {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_irr : Irreducible (MvPolynomial.map Complex.ofRealHom Q))
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)
    {m : ℕ} :
    ∃ E₀ : Set (EuclideanSpace ℝ (Fin 2)), E₀.Finite ∧
      ∀ {ξ : EuclideanSpace ℝ (Fin 2)}, ‖ξ‖ = 1 → ξ ∉ E₀ →
        ∀ {P : ℝ[X]},
          (∀ t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ), planarChordLength K ξ t ^ m = P.eval t) →
          P.natDegree ≤ m := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    apply hQ_irr.ne_zero
    rw [h0, map_zero]
  let E₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {ξ | ‖ξ‖ = 1 ∧ MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ)) (leadingHomog Q) = 0}
  refine ⟨E₀, finite_sphere_eval_leadingHomog_eq_zero hQ_ne, fun {ξ} hξ hξE {P} hP ↦ ?_⟩
  have hQ_nonasymp : MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ)) (leadingHomog Q) ≠ 0 :=
    fun h0 ↦ hξE ⟨hξ, h0⟩
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hlt : rhoNeg K ξ < rhoPos K ξ := rhoNeg_lt_rhoPos hK hξ_ne
  obtain ⟨Z₀, hZ₀_fin, hpath⟩ := lemma_path hK hQ_irr hQ_zero hξ
  obtain ⟨t₀, ht₀_Ioo, ht₀_Z⟩ := ((Set.Ioo_infinite hlt).sdiff hZ₀_fin).nonempty
  let a : EuclideanSpace ℝ (Fin 2) := t₀ • ξ + chordLeft K ξ t₀ • perpUnit2 ξ
  let b : EuclideanSpace ℝ (Fin 2) := t₀ • ξ + chordRight K ξ t₀ • perpUnit2 ξ
  have ha_fr : a ∈ frontier K := add_chordLeft_smul_mem_frontier hK hξ ht₀_Ioo
  have hb_fr : b ∈ frontier K := add_chordRight_smul_mem_frontier hK hξ ht₀_Ioo
  have ha_line : ⟪a, ξ⟫_ℝ = t₀ := by
    dsimp [a]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one,
      inner_perpUnit2_left, mul_zero, add_zero]
  have hb_line : ⟪b, ξ⟫_ℝ = t₀ := by
    dsimp [b]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one,
      inner_perpUnit2_left, mul_zero, add_zero]
  have hab : a ≠ b := by
    intro heq
    have hin : ⟪a, perpUnit2 ξ⟫_ℝ = ⟪b, perpUnit2 ξ⟫_ℝ :=
      congrArg (fun v ↦ ⟪v, perpUnit2 ξ⟫_ℝ) heq
    have ha_p : ⟪a, perpUnit2 ξ⟫_ℝ = chordLeft K ξ t₀ := by
      dsimp [a]
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, inner_perpUnit2_right, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, norm_perpUnit2, hξ, one_pow, mul_one]
    have hb_p : ⟪b, perpUnit2 ξ⟫_ℝ = chordRight K ξ t₀ := by
      dsimp [b]
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, inner_perpUnit2_right, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, norm_perpUnit2, hξ, one_pow, mul_one]
    rw [ha_p, hb_p] at hin
    exact (chordLeft_lt_chordRight hK hξ ht₀_Ioo).ne hin
  have ha_trans : ⟪perpUnit2 ξ, polyGrad Q a⟫_ℝ ≠ 0 :=
    transversal_of_mem_frontier_Ioo hK hQ_zero hQ_grad hξ ht₀_Ioo ha_fr ha_line
  have hb_trans : ⟪perpUnit2 ξ, polyGrad Q b⟫_ℝ ≠ 0 :=
    transversal_of_mem_frontier_Ioo hK hQ_zero hQ_grad hξ ht₀_Ioo hb_fr hb_line
  obtain ⟨T, U, F_a, F_b, hTU, ht₀_T, _, hT_unbdd, hU_open, hU_conn, _, hFa_an, hFb_an,
    hLineCurve, hReal, hInit⟩ :=
    hpath ht₀_Z ha_fr hb_fr hab ha_line hb_line ha_trans hb_trans
  have hext := lemma_ext hK hξ hP ht₀_Ioo hab hU_open hU_conn (hTU ht₀_T) hFa_an hFb_an
    (fun t ht ↦ ⟨(hLineCurve t ht).1.1, (hLineCurve t ht).2.1⟩) hReal hInit
  obtain ⟨Ca, hCa, hFa_bd⟩ :=
    lemma_growth_asymptotic hξ hQ_nonasymp (fun t ht ↦ (hLineCurve t ht).1)
  obtain ⟨Cb, hCb, hFb_bd⟩ :=
    lemma_growth_asymptotic hξ hQ_nonasymp (fun t ht ↦ (hLineCurve t ht).2)
  let ξ_perp : EuclideanSpace ℝ (Fin 2) := ‖a - b‖⁻¹ • (a - b)
  have hnorm_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hperp_norm : ‖ξ_perp‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hPC_bound : ∀ t ∈ T, 1 ≤ ‖t‖ →
      ‖(P.map Complex.ofRealHom).eval t‖ ≤ (2 * (Ca + Cb)) ^ m * ‖t‖ ^ m := by
    intro t htT ht1
    have htU : t ∈ U := hTU htT
    have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht1
    have hFa_i : ∀ i : Fin 2, ‖F_a t i‖ ≤ Ca * ‖t‖ := fun i ↦ by
      have h1 := hFa_bd t htU ht1 i
      rw [norm_div, div_le_iff₀ ht_pos] at h1
      exact h1
    have hFb_i : ∀ i : Fin 2, ‖F_b t i‖ ≤ Cb * ‖t‖ := fun i ↦ by
      have h1 := hFb_bd t htU ht1 i
      rw [norm_div, div_le_iff₀ ht_pos] at h1
      exact h1
    have hdot_le : ‖complexDot ξ_perp (F_a t - F_b t)‖ ≤ (2 * (Ca + Cb)) * ‖t‖ := by
      rw [complexDot_apply]
      have h0 : ‖(ξ_perp.ofLp 0 : ℂ) * (F_a t - F_b t) 0‖ ≤ (Ca + Cb) * ‖t‖ := by
        rw [norm_mul, Pi.sub_apply]
        calc ‖(ξ_perp.ofLp 0 : ℂ)‖ * ‖F_a t 0 - F_b t 0‖
            ≤ 1 * (‖F_a t 0‖ + ‖F_b t 0‖) := by
              gcongr
              · exact abs_ofLp_le_one hperp_norm 0
              · exact norm_sub_le _ _
          _ ≤ 1 * (Ca * ‖t‖ + Cb * ‖t‖) := by
              gcongr
              · exact hFa_i 0
              · exact hFb_i 0
          _ = (Ca + Cb) * ‖t‖ := by ring
      have h1 : ‖(ξ_perp.ofLp 1 : ℂ) * (F_a t - F_b t) 1‖ ≤ (Ca + Cb) * ‖t‖ := by
        rw [norm_mul, Pi.sub_apply]
        calc ‖(ξ_perp.ofLp 1 : ℂ)‖ * ‖F_a t 1 - F_b t 1‖
            ≤ 1 * (‖F_a t 1‖ + ‖F_b t 1‖) := by
              gcongr
              · exact abs_ofLp_le_one hperp_norm 1
              · exact norm_sub_le _ _
          _ ≤ 1 * (Ca * ‖t‖ + Cb * ‖t‖) := by
              gcongr
              · exact hFa_i 1
              · exact hFb_i 1
          _ = (Ca + Cb) * ‖t‖ := by ring
      calc ‖(ξ_perp.ofLp 0 : ℂ) * (F_a t - F_b t) 0 +
            (ξ_perp.ofLp 1 : ℂ) * (F_a t - F_b t) 1‖
          ≤ ‖(ξ_perp.ofLp 0 : ℂ) * (F_a t - F_b t) 0‖ +
              ‖(ξ_perp.ofLp 1 : ℂ) * (F_a t - F_b t) 1‖ := norm_add_le _ _
        _ ≤ (Ca + Cb) * ‖t‖ + (Ca + Cb) * ‖t‖ := add_le_add h0 h1
        _ = (2 * (Ca + Cb)) * ‖t‖ := by ring
    rw [hext t htU, norm_pow]
    calc ‖complexDot ξ_perp (F_a t - F_b t)‖ ^ m
        ≤ ((2 * (Ca + Cb)) * ‖t‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) hdot_le m
      _ = (2 * (Ca + Cb)) ^ m * ‖t‖ ^ m := mul_pow _ _ _
  have hdeg_eq : P.natDegree = (P.map Complex.ofRealHom).natDegree :=
    (Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective P).symm
  rw [hdeg_eq]
  exact natDegree_le_of_norm_eval_le hPC_bound hT_unbdd

end DegreeUpperBound

end Papers.arxiv_2102_12275
