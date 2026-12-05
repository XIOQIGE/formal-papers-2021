module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Canteaut, Alain Couvreur, Léo Perrin,
   "Recovering or Testing Extended-Affine Equivalence", arXiv:2103.00078,
   https://arxiv.org/abs/2103.00078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00078.EquivalenceAndSpectra

/-!
# Algebraic Degree and Quadratic Polarization of Vectorial Boolean Functions

Formalizes the algebraic degree of Boolean and vectorial Boolean functions, the bridge
to binary Reed–Muller codes $\mathcal{R}_2(d, n)$, extended-affine invariance of degree for
$d \ge 2$, characterization of degree $\le 1$ maps as affine maps, the quadratic ANF expansion, and
bilinearity of the polarized derivative $\Delta_x \Delta_a F(0) = F(x+a) + F(x) + F(a) + F(0)$ for
quadratic functions.

## Main declarations

* `Papers.arxiv_2103_00078.boolDeg`, `Papers.arxiv_2103_00078.vecBoolDeg`: algebraic degree of
  scalar and vectorial Boolean functions via `BooleanFunction.anfPoly`.
* `Papers.arxiv_2103_00078.boolDeg_le_iff_mem_reedMullerCode`: equivalence between
  `boolDeg f ≤ d` and membership in `TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n`.
* `Papers.arxiv_2103_00078.boolDeg_comp_affineMap_le`,
  `Papers.arxiv_2103_00078.boolDeg_comp_affineEquiv`,
  `Papers.arxiv_2103_00078.vecBoolDeg_comp_affineEquiv`,
  `Papers.arxiv_2103_00078.vecBoolDeg_ea_eq_of_two_le`,
  `Papers.arxiv_2103_00078.vecBoolDeg_ea_le_two_iff`: invariance of degree under affine and
  extended-affine equivalence.
* `Papers.arxiv_2103_00078.isAffineMap_iff_vecBoolDeg_le_one`: vectorial Boolean functions of
  degree $\le 1$ are precisely affine maps.
* `Papers.arxiv_2103_00078.anfCoeff_eq_zero_of_boolDeg_lt`,
  `Papers.arxiv_2103_00078.quadratic_anf_expansion`,
  `Papers.arxiv_2103_00078.polarizedDeriv`,
  `Papers.arxiv_2103_00078.polarizedDeriv_bilinear_expansion`,
  `Papers.arxiv_2103_00078.polarizedDeriv_add_left_of_vecBoolDeg_le_two`,
  `Papers.arxiv_2103_00078.polarizedDeriv_add_right_of_vecBoolDeg_le_two`,
  `Papers.arxiv_2103_00078.derivVec_vecBoolDeg_le_one_of_vecBoolDeg_le_two`, and
`Papers.arxiv_2103_00078.isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two`
  give the ANF support bound, quadratic decomposition, bilinearity of polarized derivatives, and
  the quadratic kernel characterization of APN functions.

## Source correspondence

* Section 2, Degree (lines 629–637), and Section 4.1.1 (lines 2352–2355) of
  `ArXiv_final_2.tex`.
* Section 3.2–3.3 quadratic ANF expansion and derivative polarization (lines 879–1016, 1185–1200).
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset MvPolynomial BooleanFunction
open scoped BigOperators

section ANFCoeffAndTotalDegree

private lemma add_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma neg_eq_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zmod2 x)

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma prod_X_eq_monomial_finset {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_single_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

private lemma sum_single_injective {n : ℕ} :
    Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, Finsupp.single i (1 : ℕ)) := by
  intro S T hST
  ext i
  have hi := congrArg (fun g : Fin n →₀ ℕ ↦ g i) hST
  dsimp only at hi
  rw [sum_single_apply, sum_single_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

private lemma anfPoly_eq_sum_monomial {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    anfPoly f =
      ∑ S : Finset (Fin n), MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) (anfCoeff f S) := by
  rw [anfPoly_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [prod_X_eq_monomial_finset, MvPolynomial.C_mul_monomial, mul_one]

private lemma coeff_sum_single_anfPoly {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) :
    (anfPoly f).coeff (∑ i ∈ S, Finsupp.single i 1) = anfCoeff f S := by
  rw [anfPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    exact absurd (sum_single_injective h) hTS
  · intro hS
    exact absurd (Finset.mem_univ S) hS

@[local simp]
lemma anfPoly_zero {n : ℕ} : anfPoly (0 : (Fin n → ZMod 2) → ZMod 2) = 0 :=
  eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _)
    (fun m hm _ ↦ absurd hm (by simp)) fun x ↦ by simp [eval_anfPoly]

lemma anfPoly_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    anfPoly (f + g) = anfPoly f + anfPoly g := by
  refine eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _) ?_ fun x ↦ by
    simp [eval_anfPoly, map_add]
  intro m hm i
  classical
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ isMultilinearPoly_anfPoly f m h i) (fun h ↦ isMultilinearPoly_anfPoly g m h i)

lemma anfPoly_smul {n : ℕ} (c : ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    anfPoly (c • f) = MvPolynomial.C c * anfPoly f := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · rw [one_smul, map_one, one_mul]

end ANFCoeffAndTotalDegree

section AlgebraicDegree

/-- Algebraic degree $\deg(f)$ of a scalar Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$,
defined as the total degree of its Algebraic Normal Form `BooleanFunction.anfPoly f`. -/
noncomputable abbrev boolDeg {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  BooleanFunction.algebraicDegree f

lemma boolDeg_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolDeg f = (anfPoly f).totalDegree :=
  rfl

/-- Characterization of algebraic degree $\le d$ via membership in the binary Reed–Muller code
$\mathcal{R}_2(d, n)$. -/
theorem boolDeg_le_iff_mem_reedMullerCode {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolDeg f ≤ d ↔ f ∈ TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n := by
  constructor
  · intro hf
    have heval : TauCeti.evalFuncLinearMap (ZMod 2) n (anfPoly f) = f := by
      ext x
      rw [TauCeti.evalFuncLinearMap_apply, eval_anfPoly]
    rw [← heval]
    exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hf
  · intro hf
    rw [TauCeti.reedMullerCode_def] at hf
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hf
    · rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hi
      let M : MvPolynomial (Fin n) (ZMod 2) :=
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i) 1
      have hM_ml : IsMultilinearPoly M := by
        intro m hm j
        rw [MvPolynomial.support_monomial] at hm
        split_ifs at hm with h0
        · simp at hm
        · rw [Finset.mem_singleton] at hm
          subst hm
          have hj : i j < 2 := hi.1 j
          simpa [M] using Nat.le_of_lt_succ hj
      have hM_eval : ∀ x : Fin n → ZMod 2,
          MvPolynomial.eval x M = TauCeti.monomialFun (ZMod 2) i x := fun x ↦ by
        have h1 := congrFun (TauCeti.evalFuncLinearMap_monomial_one (ZMod 2)
          (Finsupp.equivFunOnFinite.symm i)) x
        rw [TauCeti.evalFuncLinearMap_apply] at h1
        simpa [M] using h1
      have hanf : anfPoly (TauCeti.monomialFun (ZMod 2) i) = M := by
        rw [← (funext hM_eval :
          (fun x ↦ MvPolynomial.eval x M) = TauCeti.monomialFun (ZMod 2) i)]
        exact anfPoly_eval_eq_self hM_ml
      rw [boolDeg_def, hanf]
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      have hsum : ((Finsupp.equivFunOnFinite.symm i).sum fun _ e ↦ e) = ∑ j : Fin n, i j := by
        simpa using Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm i) (fun _ e ↦ e)
          (fun _ ↦ rfl)
      change ((Finsupp.equivFunOnFinite.symm i).sum fun _ e ↦ e) ≤ d
      rw [hsum]
      have hcast := hi.2
      rw [← Nat.cast_sum] at hcast
      exact Int.ofNat_le.mp hcast
    · intro f₁ f₂ _ _ h₁ h₂
      rw [boolDeg_def, anfPoly_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le h₁ h₂)
    · intro c f₁ _ h₁
      rcases zmod2_cases c with rfl | rfl
      · simp
      · simpa using h₁

lemma boolDeg_zero {n : ℕ} : boolDeg (0 : (Fin n → ZMod 2) → ZMod 2) = 0 :=
  BooleanFunction.algebraicDegree_zero

lemma boolDeg_const {n : ℕ} (c : ZMod 2) : boolDeg (fun _ : Fin n → ZMod 2 ↦ c) = 0 := by
  classical
  have hml : IsMultilinearPoly (MvPolynomial.C c : MvPolynomial (Fin n) (ZMod 2)) := by
    intro m hm j
    rw [MvPolynomial.support_C] at hm
    split_ifs at hm with hc
    · simp at hm
    · rw [Finset.mem_singleton] at hm
      subst hm
      simp
  have hanf : anfPoly (fun _ : Fin n → ZMod 2 ↦ c) = MvPolynomial.C c := by
    simpa using anfPoly_eval_eq_self hml
  rw [boolDeg_def, hanf, MvPolynomial.totalDegree_C]

lemma boolDeg_add_le {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolDeg (f + g) ≤ max (boolDeg f) (boolDeg g) :=
  BooleanFunction.algebraicDegree_add_le f g

lemma boolDeg_smul_le {n : ℕ} (c : ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    boolDeg (c • f) ≤ boolDeg f := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · simp

lemma boolDeg_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ZMod 2) → ZMod 2)
    (d : ℕ) (hf : ∀ i ∈ s, boolDeg (f i) ≤ d) :
    boolDeg (∑ i ∈ s, f i) ≤ d :=
  (BooleanFunction.algebraicDegree_sum_le s f).trans (Finset.sup_le hf)

lemma boolDeg_eval_le {n : ℕ} (P : MvPolynomial (Fin n) (ZMod 2)) :
    boolDeg (fun x ↦ MvPolynomial.eval x P) ≤ P.totalDegree := by
  have heq : (fun x ↦ MvPolynomial.eval x P) = TauCeti.evalFuncLinearMap (ZMod 2) n P := by
    ext x
    rw [TauCeti.evalFuncLinearMap_apply]
  rw [boolDeg_le_iff_mem_reedMullerCode, heq]
  exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) le_rfl

private lemma totalDegree_aeval_le_of_deg_le_one {k n : ℕ}
    (L : Fin k → MvPolynomial (Fin n) (ZMod 2)) (hL : ∀ j, (L j).totalDegree ≤ 1)
    (P : MvPolynomial (Fin k) (ZMod 2)) :
    (MvPolynomial.aeval L P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (d.prod fun j e ↦ L j ^ e).totalDegree ≤ d.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (MvPolynomial.totalDegree_finsetProd d.support _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ (hL j))
  exact hprod.trans (MvPolynomial.le_totalDegree hd)

/-- Precomposition by any affine map does not increase scalar algebraic degree. -/
theorem boolDeg_comp_affineMap_le {n k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2)
    (B : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin k → ZMod 2)) :
    boolDeg (fun x ↦ f (B x)) ≤ boolDeg f := by
  let M := affineMapLinearMat B
  let b := B 0
  let L : Fin k → MvPolynomial (Fin n) (ZMod 2) := fun j ↦
    (∑ r : Fin n, MvPolynomial.C (M j r) * MvPolynomial.X r) + MvPolynomial.C (b j)
  have hL : ∀ j, (L j).totalDegree ≤ 1 := fun j ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
  let Q : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.aeval L (anfPoly f)
  have hQ_eval : ∀ x : Fin n → ZMod 2, MvPolynomial.eval x Q = f (B x) := fun x ↦ by
    have hLx : ∀ j : Fin k, MvPolynomial.eval x (L j) = B x j := fun j ↦ by
      simp only [L, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hBx := congrFun (affineMap_apply_eq_mulVec B x) j
      rw [hBx, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hev : ∀ P : MvPolynomial (Fin k) (ZMod 2),
        MvPolynomial.eval x (MvPolynomial.aeval L P) = MvPolynomial.eval (B x) P := by
      intro P
      apply MvPolynomial.induction_on P
      · intro r
        simp
      · intro p q hp hq
        simp only [map_add, hp, hq]
      · intro p j hp
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp, hLx j]
    dsimp only [Q]
    rw [hev, eval_anfPoly]
  rw [(funext hQ_eval).symm]
  exact (boolDeg_eval_le Q).trans (totalDegree_aeval_le_of_deg_le_one L hL (anfPoly f))

/-- Precomposition by an affine permutation preserves scalar algebraic degree. -/
theorem boolDeg_comp_affineEquiv {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2)) :
    boolDeg (fun x ↦ f (B x)) = boolDeg f := by
  refine le_antisymm (boolDeg_comp_affineMap_le f B.toAffineMap) ?_
  have hinv := boolDeg_comp_affineMap_le (fun x ↦ f (B x)) B.symm.toAffineMap
  simpa [Function.comp] using hinv

/-- Algebraic degree $\deg(F) = \max_{1 \le i \le m} \deg(F_i)$ of a vectorial Boolean function
$F : \mathbb{F}_2^n \to \mathbb{F}_2^m$. -/
noncomputable abbrev vecBoolDeg {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : ℕ :=
  BooleanFunction.vecAlgebraicDegree F

lemma vecBoolDeg_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    vecBoolDeg F = Finset.univ.sup fun i : Fin m ↦ boolDeg fun x ↦ F x i :=
  rfl

lemma vecBoolDeg_le_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (d : ℕ) :
    vecBoolDeg F ≤ d ↔ ∀ i : Fin m, boolDeg (fun x ↦ F x i) ≤ d :=
  BooleanFunction.vecAlgebraicDegree_le_iff

lemma boolDeg_coord_le_vecBoolDeg {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (i : Fin m) : boolDeg (fun x ↦ F x i) ≤ vecBoolDeg F := by
  rw [vecBoolDeg_def]
  exact Finset.le_sup (f := fun j : Fin m ↦ boolDeg fun x ↦ F x j) (Finset.mem_univ i)

lemma vecBoolDeg_zero {n m : ℕ} : vecBoolDeg (0 : (Fin n → ZMod 2) → (Fin m → ZMod 2)) = 0 :=
  BooleanFunction.vecAlgebraicDegree_zero

lemma vecBoolDeg_add_le {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    vecBoolDeg (F + G) ≤ max (vecBoolDeg F) (vecBoolDeg G) :=
  BooleanFunction.vecAlgebraicDegree_add_le F G

lemma anfCoeff_eq_zero_of_boolDeg_lt {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {S : Finset (Fin n)} (hS : boolDeg f < S.card) : anfCoeff f S = 0 := by
  rw [← coeff_sum_single_anfPoly]
  by_contra hne
  have hmem : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) ∈ (anfPoly f).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (∑ i ∈ S, Finsupp.single i (1 : ℕ)).sum (fun _ e ↦ e) = S.card := by
    have hsupp : (∑ i ∈ S, Finsupp.single i (1 : ℕ)).support = S := by
      ext i
      rw [Finsupp.mem_support_iff, sum_single_apply]
      split_ifs with hi <;> simp [hi]
    rw [Finsupp.sum, hsupp]
    have hcongr : (∑ i ∈ S, (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i) = ∑ _i ∈ S, (1 : ℕ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [sum_single_apply, hi]
    simpa [Finset.sum_const, smul_eq_mul] using hcongr
  rw [hsum, ← boolDeg_def] at hle
  omega

/-- An affine map `(Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)` has algebraic degree at most
`1`. -/
lemma vecBoolDeg_affineMap_le_one {n m : ℕ}
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)) : vecBoolDeg C ≤ 1 := by
  rw [vecBoolDeg_le_iff]
  intro i
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    (∑ j : Fin n, MvPolynomial.C (affineMapLinearMat C i j) * MvPolynomial.X j) +
      MvPolynomial.C (C 0 i)
  have hP_eval : (fun x ↦ MvPolynomial.eval x P) = fun x ↦ C x i := by
    ext x
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hCx := congrFun (affineMap_apply_eq_mulVec C x) i
    rw [hCx, Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← hP_eval]
  refine (boolDeg_eval_le P).trans ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp)))
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]

/-- Every vectorial Boolean function of degree at most `1` is an affine map. -/
theorem isAffineMap_iff_vecBoolDeg_le_one {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    (∃ C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2), (C : _ → _) = F) ↔
      vecBoolDeg F ≤ 1 := by
  constructor
  · rintro ⟨C, rfl⟩
    exact vecBoolDeg_affineMap_le_one C
  · intro hF
    rw [vecBoolDeg_le_iff] at hF
    let M : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ anfCoeff (fun x ↦ F x i) {j}
    let c : Fin m → ZMod 2 := fun i ↦ anfCoeff (fun x ↦ F x i) ∅
    refine ⟨affineMapOfMatrix M c, ?_⟩
    ext x i
    rw [affineMapOfMatrix_apply, Pi.add_apply]
    have hev : F x i = MvPolynomial.eval x (anfPoly (fun y ↦ F y i)) :=
      (eval_anfPoly (fun y ↦ F y i) x).symm
    rw [hev, anfPoly_def, map_sum]
    have hsupp : ∀ S : Finset (Fin n),
        MvPolynomial.eval x
          (MvPolynomial.C (anfCoeff (fun y ↦ F y i) S) * ∏ j ∈ S, MvPolynomial.X j) =
          if S = ∅ then c i else if ∃ j, S = {j} then
            anfCoeff (fun y ↦ F y i) S * ∏ j ∈ S, x j else 0 := by
      intro S
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      simp_rw [MvPolynomial.eval_X]
      by_cases h0 : S = ∅
      · subst h0; simp [c]
      · by_cases h1 : ∃ j, S = {j}
        · simp [h0, h1]
        · have hge : 2 ≤ S.card := by
            have hne := Finset.nonempty_iff_ne_empty.mpr h0
            have hpos := Finset.card_pos.mpr hne
            by_contra hlt
            have hcard1 : S.card = 1 := by omega
            exact h1 (Finset.card_eq_one.mp hcard1)
          have hzero : anfCoeff (fun y ↦ F y i) S = 0 :=
            anfCoeff_eq_zero_of_boolDeg_lt (lt_of_le_of_lt (hF i) hge)
          simp [h0, h1, hzero]
    rw [Finset.sum_congr rfl fun S _ ↦ hsupp S]
    have hsplit : (∑ S : Finset (Fin n), if S = ∅ then c i else if ∃ j, S = {j} then
          anfCoeff (fun y ↦ F y i) S * ∏ j ∈ S, x j else 0) =
        c i + ∑ j : Fin n, anfCoeff (fun y ↦ F y i) {j} * x j := by
      have hconst : (∑ S : Finset (Fin n), if S = ∅ then c i else 0) = c i := by simp
      have hlin : (∑ S : Finset (Fin n),
            if S ≠ ∅ ∧ (∃ j, S = {j}) then anfCoeff (fun y ↦ F y i) S * ∏ j ∈ S, x j else 0) =
          ∑ j : Fin n, anfCoeff (fun y ↦ F y i) {j} * x j := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun j _ ↦ ({j} : Finset (Fin n))) (fun j _ ↦ by simp)
          (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun S hS ↦ ?_) (fun j _ ↦ by simp)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rcases hS.2 with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ j, rfl⟩
      rw [← hconst, ← hlin, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases h0 : S = ∅
      · subst h0; simp
      · by_cases h1 : ∃ j, S = {j}
        · simp [h0, h1]
        · simp [h0, h1]
    rw [hsplit]
    change (M.mulVec x) i + c i = c i + ∑ j : Fin n, anfCoeff (fun y ↦ F y i) {j} * x j
    rw [add_comm]
    simp [M, Matrix.mulVec, dotProduct]

/-- Affine equivalence preserves vectorial algebraic degree. -/
theorem vecBoolDeg_comp_affineEquiv {n m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    vecBoolDeg (fun x ↦ A (F (B x))) = vecBoolDeg F := by
  have hle : ∀ (A' : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
      (B' : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
      (G : (Fin n → ZMod 2) → (Fin m → ZMod 2)),
      vecBoolDeg (fun x ↦ A' (G (B' x))) ≤ vecBoolDeg G := fun A' B' G ↦ by
    rw [vecBoolDeg_le_iff]
    intro i
    have hdecomp : (fun x ↦ A' (G (B' x)) i) =
        (∑ j : Fin m, affineLinearMat A' i j • (fun x ↦ G (B' x) j)) + fun _ ↦ A' 0 i := by
      ext x
      have hAx := congrFun (affineEquiv_apply_eq_mulVec A' (G (B' x))) i
      rw [hAx, Pi.add_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply]
      refine congrArg (· + A' 0 i) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rfl
    rw [hdecomp]
    refine (boolDeg_add_le _ _).trans (max_le ?_ ?_)
    · refine boolDeg_sum_le Finset.univ _ _ fun j _ ↦ ?_
      refine (boolDeg_smul_le _ _).trans ?_
      rw [boolDeg_comp_affineEquiv (fun x ↦ G x j) B']
      exact boolDeg_coord_le_vecBoolDeg G j
    · rw [boolDeg_const]
      exact Nat.zero_le _
  refine le_antisymm (hle A B F) ?_
  have hback := hle A.symm B.symm (fun x ↦ A (F (B x)))
  simpa using hback

/-- Extended-affine equivalence preserves vectorial algebraic degree whenever $\deg(F) \ge 2$. -/
theorem vecBoolDeg_ea_eq_of_two_le {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G)
    (hd : 2 ≤ vecBoolDeg F) : vecBoolDeg G = vecBoolDeg F := by
  rcases (isExtendedAffineEquiv_def _ _).mp h with ⟨A, B, C, rfl⟩
  have hC : vecBoolDeg C ≤ 1 := vecBoolDeg_affineMap_le_one C
  have hAB : vecBoolDeg (fun x ↦ A (F (B x))) = vecBoolDeg F :=
    vecBoolDeg_comp_affineEquiv A B F
  refine le_antisymm ?_ ?_
  · refine (vecBoolDeg_add_le (fun x ↦ A (F (B x))) C).trans (max_le ?_ ?_)
    · rw [hAB]
    · exact hC.trans (by omega)
  · have hF : (fun x ↦ A (F (B x))) = (fun x ↦ A (F (B x)) + C x) + (fun x ↦ C x) := by
      ext x i
      simp only [Pi.add_apply]
      rw [add_assoc, add_self_zmod2, add_zero]
    have hAB_ge : 2 ≤ vecBoolDeg (fun x ↦ A (F (B x))) := hAB.symm ▸ hd
    have hadd : vecBoolDeg ((fun x ↦ A (F (B x)) + C x) + (fun x ↦ C x)) ≤
        max (vecBoolDeg (fun x ↦ A (F (B x)) + C x)) (vecBoolDeg C) :=
      vecBoolDeg_add_le (fun x ↦ A (F (B x)) + C x) C
    rw [← hF] at hadd
    rw [← hAB]
    rcases le_max_iff.mp hadd with h1 | h2
    · exact h1
    · omega

/-- Extended-affine equivalence preserves the property $\deg(F) \le 2$ (for arbitrary $n, m$, even
when $\deg(F) \le 1$). -/
theorem vecBoolDeg_ea_le_two_iff {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    vecBoolDeg F ≤ 2 ↔ vecBoolDeg G ≤ 2 := by
  have hfwd : ∀ {F' G' : (Fin n → ZMod 2) → (Fin m → ZMod 2)},
      IsExtendedAffineEquiv F' G' → vecBoolDeg F' ≤ 2 → vecBoolDeg G' ≤ 2 := by
    intro F' G' hFG hF'
    rcases (isExtendedAffineEquiv_def _ _).mp hFG with ⟨A, B, C, rfl⟩
    refine (vecBoolDeg_add_le (fun x ↦ A (F' (B x))) C).trans (max_le ?_ ?_)
    · rw [vecBoolDeg_comp_affineEquiv]; exact hF'
    · exact (vecBoolDeg_affineMap_le_one C).trans (by decide)
  exact ⟨hfwd h, hfwd h.symm⟩

/-- Extended-affine equivalence preserves exact quadratic degree $\deg(F) = 2$. -/
theorem vecBoolDeg_ea_eq_two_iff {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    vecBoolDeg F = 2 ↔ vecBoolDeg G = 2 := by
  constructor <;> intro hd
  · exact vecBoolDeg_ea_eq_of_two_le h (by omega) ▸ hd
  · exact vecBoolDeg_ea_eq_of_two_le h.symm (by omega) ▸ hd

end AlgebraicDegree

section QuadraticPolarization

/-- Polarized (second-order) discrete derivative at zero:
$\Delta_x \Delta_a F(0) = F(x + a) + F(x) + F(a) + F(0)$. -/
def polarizedDeriv {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x a : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  BooleanFunction.secondDeriv x a F 0

@[simp, grind =]
lemma polarizedDeriv_apply {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x a : Fin n → ZMod 2) :
    polarizedDeriv F x a = F (x + a) + F x + F a + F 0 := by
  rw [polarizedDeriv, BooleanFunction.secondDeriv_apply, zero_add, zero_add, add_comm a x]

lemma polarizedDeriv_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x a : Fin n → ZMod 2) :
    polarizedDeriv F x a = F (x + a) + F x + F a + F 0 :=
  polarizedDeriv_apply F x a

lemma polarizedDeriv_comm {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x a : Fin n → ZMod 2) :
    polarizedDeriv F x a = polarizedDeriv F a x := by
  rw [polarizedDeriv, polarizedDeriv, BooleanFunction.secondDeriv_comm]

lemma polarizedDeriv_zero_left {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) :
    polarizedDeriv F 0 a = 0 := by
  rw [polarizedDeriv, BooleanFunction.secondDeriv_zero_left, Pi.zero_apply]

lemma polarizedDeriv_zero_right {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) :
    polarizedDeriv F x 0 = 0 := by
  rw [polarizedDeriv, BooleanFunction.secondDeriv_zero_right, Pi.zero_apply]

lemma polarizedDeriv_self {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) :
    polarizedDeriv F x x = 0 := by
  rw [polarizedDeriv, BooleanFunction.secondDeriv_self, Pi.zero_apply]

lemma polarizedDeriv_eq_derivVec_add {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x a : Fin n → ZMod 2) :
    polarizedDeriv F x a = derivVec F a x + derivVec F a 0 := by
  rw [polarizedDeriv, BooleanFunction.secondDeriv_def, BooleanFunction.firstDeriv_apply,
    zero_add]

/-- Canonical quadratic ANF expansion for any scalar Boolean function $f$ of degree $\le 2$:
$$f(x) = \varepsilon + \sum_{k} c_k x_k + \sum_{k < \ell} Q_{k,\ell} x_k x_\ell.$$ -/
theorem quadratic_anf_expansion {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : boolDeg f ≤ 2) (x : Fin n → ZMod 2) :
    f x = anfCoeff f ∅ + (∑ k : Fin n, anfCoeff f {k} * x k) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        anfCoeff f {p.1, p.2} * (x p.1 * x p.2) := by
  have hev : f x = MvPolynomial.eval x (anfPoly f) := (eval_anfPoly f x).symm
  rw [hev, anfPoly_def, map_sum]
  have hterm : ∀ S : Finset (Fin n),
      MvPolynomial.eval x (MvPolynomial.C (anfCoeff f S) * ∏ j ∈ S, MvPolynomial.X j) =
        if S = ∅ then anfCoeff f ∅
        else if S.card = 1 then anfCoeff f S * ∏ j ∈ S, x j
        else if S.card = 2 then anfCoeff f S * ∏ j ∈ S, x j
        else 0 := by
    intro S
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp_rw [MvPolynomial.eval_X]
    by_cases h0 : S = ∅
    · subst h0; simp
    · by_cases h1 : S.card = 1
      · simp [h0, h1]
      · by_cases h2 : S.card = 2
        · simp [h0, h2]
        · have hne := Finset.nonempty_iff_ne_empty.mpr h0
          have hpos := Finset.card_pos.mpr hne
          have hge : 3 ≤ S.card := by omega
          have hzero : anfCoeff f S = 0 :=
            anfCoeff_eq_zero_of_boolDeg_lt (lt_of_le_of_lt hf hge)
          simp [h0, h1, h2, hzero]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
  have h1 : (∑ S : Finset (Fin n),
        if S ≠ ∅ ∧ S.card = 1 then anfCoeff f S * ∏ j ∈ S, x j else 0) =
      ∑ k : Fin n, anfCoeff f {k} * x k := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ ↦ ({k} : Finset (Fin n))) (fun k _ ↦ by simp)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun S hS ↦ ?_) (fun k _ ↦ by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases Finset.card_eq_one.mp hS.2 with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_univ k, rfl⟩
  have h2 : (∑ S : Finset (Fin n),
        if S ≠ ∅ ∧ S.card ≠ 1 ∧ S.card = 2 then anfCoeff f S * ∏ j ∈ S, x j else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        anfCoeff f {p.1, p.2} * (x p.1 * x p.2) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n)))
      (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_) (fun S hS ↦ ?_) (fun p hp ↦ ?_)
    · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hcard2 : ({p.1, p.2} : Finset (Fin n)).card = 2 :=
        Finset.card_pair (ne_of_lt hlt)
      simp [hcard2]
    · have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hq1 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
      have hq2 : q.2 ∈ ({p.1, p.2} : Finset (Fin n)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hltq : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1 hq2
      ext <;> omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases Finset.card_eq_two.mp hS.2.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.prod_pair (ne_of_lt hlt)]
  have hsum_all :
      (∑ S : Finset (Fin n),
        if S = ∅ then anfCoeff f ∅
        else if S.card = 1 then anfCoeff f S * ∏ j ∈ S, x j
        else if S.card = 2 then anfCoeff f S * ∏ j ∈ S, x j
        else 0) =
      anfCoeff f ∅ +
        (∑ S : Finset (Fin n),
          if S ≠ ∅ ∧ S.card = 1 then anfCoeff f S * ∏ j ∈ S, x j else 0) +
        (∑ S : Finset (Fin n),
          if S ≠ ∅ ∧ S.card ≠ 1 ∧ S.card = 2 then anfCoeff f S * ∏ j ∈ S, x j else 0) := by
    have h0' : (∑ S : Finset (Fin n), if S = ∅ then anfCoeff f ∅ else 0) = anfCoeff f ∅ := by
      simp
    rw [← h0', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h0 : S = ∅
    · subst h0; simp
    · by_cases hs1 : S.card = 1
      · simp [h0, hs1]
      · by_cases hs2 : S.card = 2
        · simp [h0, hs2]
        · simp [h0, hs1, hs2]
  rw [hsum_all, h1, h2]

/-- Explicit bilinear formula for `polarizedDeriv F x a i` when $\deg(F) \le 2$:
$$(x, a) \mapsto \sum_{k < \ell} Q_{k,\ell}^i (x_k a_\ell + a_k x_\ell).$$ -/
theorem polarizedDeriv_bilinear_expansion {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x a : Fin n → ZMod 2) (i : Fin m) :
    polarizedDeriv F x a i =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * a p.2 + a p.1 * x p.2) := by
  let s := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  change polarizedDeriv F x a i =
    ∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * a p.2 + a p.1 * x p.2)
  have hi : boolDeg (fun y ↦ F y i) ≤ 2 := (vecBoolDeg_le_iff F 2).mp hF i
  rw [polarizedDeriv_apply]
  change F (x + a) i + F x i + F a i + F 0 i = _
  rw [quadratic_anf_expansion hi (x + a), quadratic_anf_expansion hi x,
    quadratic_anf_expansion hi a, quadratic_anf_expansion hi 0]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.add_apply]
  have hlin : (∑ k : Fin n, anfCoeff (fun y ↦ F y i) {k} * (x k + a k)) +
      (∑ k : Fin n, anfCoeff (fun y ↦ F y i) {k} * x k) +
      (∑ k : Fin n, anfCoeff (fun y ↦ F y i) {k} * a k) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hz : ∀ u v : ZMod 2, u + v + u + v = 0 := fun u v ↦ by
      rw [add_assoc u v u, add_comm v u, ← add_assoc, add_self_zmod2, zero_add, add_self_zmod2]
    calc
      anfCoeff (fun y ↦ F y i) {k} * (x k + a k) + anfCoeff (fun y ↦ F y i) {k} * x k +
          anfCoeff (fun y ↦ F y i) {k} * a k
        = (anfCoeff (fun y ↦ F y i) {k} * x k + anfCoeff (fun y ↦ F y i) {k} * a k) +
            anfCoeff (fun y ↦ F y i) {k} * x k + anfCoeff (fun y ↦ F y i) {k} * a k := by
          rw [mul_add]
      _ = 0 := hz _ _
  have hconst : anfCoeff (fun y ↦ F y i) ∅ + anfCoeff (fun y ↦ F y i) ∅ +
      anfCoeff (fun y ↦ F y i) ∅ + anfCoeff (fun y ↦ F y i) ∅ = 0 := by
    rw [add_self_zmod2, zero_add, add_self_zmod2]
  have hquad : ∀ p : Fin n × Fin n,
      anfCoeff (fun y ↦ F y i) {p.1, p.2} * ((x p.1 + a p.1) * (x p.2 + a p.2)) +
        anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * x p.2) +
        anfCoeff (fun y ↦ F y i) {p.1, p.2} * (a p.1 * a p.2) =
      anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * a p.2 + a p.1 * x p.2) := fun p ↦ by
    set q := anfCoeff (fun y ↦ F y i) {p.1, p.2}
    have h2 : q * (x p.1 * x p.2) + q * (x p.1 * x p.2) = 0 := add_self_zmod2 _
    have h2' : q * (a p.1 * a p.2) + q * (a p.1 * a p.2) = 0 := add_self_zmod2 _
    calc
      q * ((x p.1 + a p.1) * (x p.2 + a p.2)) + q * (x p.1 * x p.2) + q * (a p.1 * a p.2)
        = (q * (x p.1 * x p.2) + q * (x p.1 * x p.2)) +
            (q * (a p.1 * a p.2) + q * (a p.1 * a p.2)) +
            q * (x p.1 * a p.2 + a p.1 * x p.2) := by ring
      _ = q * (x p.1 * a p.2 + a p.1 * x p.2) := by rw [h2, h2', zero_add, zero_add]
  have hsumq : (∑ p ∈ s,
        anfCoeff (fun y ↦ F y i) {p.1, p.2} * ((x p.1 + a p.1) * (x p.2 + a p.2))) +
      (∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * x p.2)) +
      (∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (a p.1 * a p.2)) =
      ∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * a p.2 + a p.1 * x p.2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hquad p
  calc
    (anfCoeff (fun y ↦ F y i) ∅ + ∑ k, anfCoeff (fun y ↦ F y i) {k} * (x k + a k) +
        ∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * ((x p.1 + a p.1) * (x p.2 + a p.2))) +
      (anfCoeff (fun y ↦ F y i) ∅ + ∑ k, anfCoeff (fun y ↦ F y i) {k} * x k +
        ∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * x p.2)) +
      (anfCoeff (fun y ↦ F y i) ∅ + ∑ k, anfCoeff (fun y ↦ F y i) {k} * a k +
        ∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (a p.1 * a p.2)) +
      anfCoeff (fun y ↦ F y i) ∅
      = (anfCoeff (fun y ↦ F y i) ∅ + anfCoeff (fun y ↦ F y i) ∅ +
          anfCoeff (fun y ↦ F y i) ∅ + anfCoeff (fun y ↦ F y i) ∅) +
        ((∑ k, anfCoeff (fun y ↦ F y i) {k} * (x k + a k)) +
          (∑ k, anfCoeff (fun y ↦ F y i) {k} * x k) +
          (∑ k, anfCoeff (fun y ↦ F y i) {k} * a k)) +
        ((∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * ((x p.1 + a p.1) * (x p.2 + a p.2))) +
          (∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * x p.2)) +
          (∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (a p.1 * a p.2))) := by abel
    _ = ∑ p ∈ s, anfCoeff (fun y ↦ F y i) {p.1, p.2} * (x p.1 * a p.2 + a p.1 * x p.2) := by
        rw [hconst, hlin, hsumq, zero_add, zero_add]

/-- Polarized derivatives vanish identically when $\deg(F) \le 1$. -/
theorem polarizedDeriv_eq_zero_of_vecBoolDeg_le_one {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 1)
    (x a : Fin n → ZMod 2) : polarizedDeriv F x a = 0 := by
  ext i
  rw [polarizedDeriv_bilinear_expansion (hF.trans (by decide))]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hcard : ({p.1, p.2} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hlt)
  have hi : boolDeg (fun y ↦ F y i) ≤ 1 := (vecBoolDeg_le_iff F 1).mp hF i
  rw [anfCoeff_eq_zero_of_boolDeg_lt (by omega), zero_mul]

/-- Additivity in the first argument of `polarizedDeriv` for quadratic functions. -/
theorem polarizedDeriv_add_left_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x y a : Fin n → ZMod 2) :
    polarizedDeriv F (x + y) a = polarizedDeriv F x a + polarizedDeriv F y a := by
  ext i
  rw [Pi.add_apply, polarizedDeriv_bilinear_expansion hF, polarizedDeriv_bilinear_expansion hF,
    polarizedDeriv_bilinear_expansion hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Additivity in the second argument of `polarizedDeriv` for quadratic functions. -/
theorem polarizedDeriv_add_right_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x a b : Fin n → ZMod 2) :
    polarizedDeriv F x (a + b) = polarizedDeriv F x a + polarizedDeriv F x b := by
  rw [polarizedDeriv_comm, polarizedDeriv_add_left_of_vecBoolDeg_le_two hF,
    polarizedDeriv_comm, polarizedDeriv_comm F b x]

/-- For a quadratic function, `x ↦ polarizedDeriv F x a` is an $\mathbb{F}_2$-linear map. -/
def polarizedDerivLinear {n m : ℕ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) (a : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun x := polarizedDeriv F x a
  map_add' x y := polarizedDeriv_add_left_of_vecBoolDeg_le_two hF x y a
  map_smul' c x := by
    rcases zmod2_cases c with rfl | rfl
    · simp only [RingHom.id_apply, zero_smul, polarizedDeriv_zero_left]
    · simp

@[simp, grind =]
lemma polarizedDerivLinear_apply {n m : ℕ} {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hF : vecBoolDeg F ≤ 2) (a x : Fin n → ZMod 2) :
    polarizedDerivLinear hF a x = polarizedDeriv F x a :=
  rfl

/-- Every discrete derivative $\Delta_a F$ of a quadratic function $F$ has degree at most `1`,
and hence is an affine map. -/
theorem derivVec_vecBoolDeg_le_one_of_vecBoolDeg_le_two {n m : ℕ}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (a : Fin n → ZMod 2) : vecBoolDeg (derivVec F a) ≤ 1 := by
  rw [← isAffineMap_iff_vecBoolDeg_le_one]
  let L := polarizedDerivLinear hF a
  refine ⟨⟨fun x ↦ derivVec F a x, L, fun x v ↦ ?_⟩, rfl⟩
  change derivVec F a (v + x) = L v + derivVec F a x
  rw [polarizedDerivLinear_apply, polarizedDeriv_eq_derivVec_add]
  simp only [derivVec_apply, zero_add]
  ext i
  simp only [Pi.add_apply]
  have hpi := congrArg (· i) (polarizedDeriv_add_left_of_vecBoolDeg_le_two hF v x a)
  simp only [Pi.add_apply, polarizedDeriv_apply] at hpi
  have hcanc : ∀ u w : ZMod 2, (u + w) + w = u := fun u w ↦ by
    rw [add_assoc, add_self_zmod2, add_zero]
  have hrhs : ∀ y z w : ZMod 2, (y + (z + w)) + w = y + z := fun y z w ↦ by
    rw [add_assoc y (z + w) w, hcanc]
  have hpi' : (F (v + x + a) i + F (v + x) i) + (F a i + F 0 i) =
      (F (v + a) i + F v i + (F a i + F 0 i)) + ((F (x + a) i + F x i) + (F a i + F 0 i)) := by
    rwa [← add_assoc (F (v + x + a) i + F (v + x) i) (F a i) (F 0 i),
      ← add_assoc (F (v + a) i + F v i) (F a i) (F 0 i),
      ← add_assoc (F (x + a) i + F x i) (F a i) (F 0 i)]
  have hres := congrArg (· + (F a i + F 0 i)) hpi'
  rw [hcanc, hrhs] at hres
  exact hres

/-- Kernel characterization of quadratic APN functions: when $\deg(F) \le 2$ and $1 \le n$,
$F$ is APN if and only if for every $a \neq 0$, the linear map $x \mapsto \Delta_x \Delta_a F(0)$
has kernel $\{0, a\}$. -/
theorem isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two {n m : ℕ}
    (hn : 1 ≤ n) {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsAlmostPerfectNonlinear F ↔
      ∀ a ≠ 0, ∀ x : Fin n → ZMod 2, polarizedDeriv F x a = 0 → x = 0 ∨ x = a := by
  rw [isAlmostPerfectNonlinear_iff_forall_ne_zero_derivVec_eq hn]
  constructor
  · intro h a ha x hx
    rw [polarizedDeriv_eq_derivVec_add] at hx
    have heq : derivVec F a x = derivVec F a 0 := by
      have hz := add_eq_zero_iff_eq_neg.mp hx
      rwa [neg_eq_self_zmod2] at hz
    simpa using h a ha x 0 heq
  · intro h a ha x y hxy
    have hpd : polarizedDeriv F (x + y) a = 0 := by
      rw [polarizedDeriv_add_left_of_vecBoolDeg_le_two hF, polarizedDeriv_eq_derivVec_add,
        polarizedDeriv_eq_derivVec_add, hxy]
      abel_nf
      simp only [two_smul, add_self_zmod2]
    rcases h a ha (x + y) hpd with h0 | ha'
    · left
      have h1 := congrArg (· + y) h0
      simpa [add_assoc, add_self_zmod2] using h1
    · right
      have h1 := congrArg (· + y) ha'
      simpa [add_assoc, add_self_zmod2, add_comm a y] using h1

end QuadraticPolarization

end Papers.arxiv_2103_00078
