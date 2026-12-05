module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongfang Zhang and Changjing Li, "Nonlinear mixed Jordan triple *-derivations on *-algebras",
arXiv:2112.04103, https://arxiv.org/abs/2112.04103. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2112_04103.MainTheorem
public import Papers.arxiv_2112_04103.OperatorDerivation
public import Papers.arxiv_2112_04103.VonNeumannStructure

/-!
# Corollaries on Prime $*$-Algebras, Von Neumann Algebras, and Standard Operator Algebras

This module establishes the operator-algebraic corollaries characterizing nonlinear mixed Jordan
triple $*$-derivations across four classes of complex $*$-algebras:

1. **Prime unital complex $*$-algebras** containing a nontrivial $*$-projection $p \notin \{0, 1\}$,
   formulated directly in terms of the elementwise primality condition
   $(\forall r \in A,\; a r b = 0) \implies a = 0 \vee b = 0$;
2. **Von Neumann algebras with no central summands of type $\mathrm{I}_1$**, where nonlinear mixed
   Jordan triple $*$-derivations coincide unconditionally with additive $*$-derivations;
3. **Factor von Neumann algebras with $2 \le \mathrm{rank}_{\mathbb{C}} M$**, deduced from factor
   primality and existence of a nontrivial $*$-projection;
4. **Unital standard operator $*$-algebras on infinite-dimensional complex Hilbert spaces**, where
   nonlinear mixed Jordan triple $*$-derivations, additive $*$-derivations, $\mathbb{C}$-linear
   $*$-derivations, and skew-adjoint inner derivations $a \mapsto a T - T a$
   ($T \in \mathcal{B}(H)$, $T + T^* = 0$) all coincide.

Concrete joint non-vacuity witnesses are also proved on $\mathcal{B}(\mathbb{C}^2)$ and
$\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$.

## Main declarations

* `StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_prime`: elementwise-primality
  characterization of nonlinear mixed Jordan triple $*$-derivations on unital complex $*$-algebras
  with a nontrivial $*$-projection.
* `VonNeumannAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_hasNoTypeIOneCentralSummand`:
  equivalence between nonlinear mixed Jordan triple $*$-derivations and additive $*$-derivations on
  von Neumann algebras with no central summands of type $\mathrm{I}_1$.
* `VonNeumannAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_isFactor`: equivalence
  between nonlinear mixed Jordan triple $*$-derivations and additive $*$-derivations on factor von
  Neumann algebras of complex dimension at least $2$.
* `ContinuousLinearMap.isNonlinearMixedJordanTripleStarDerivation_iff_isLinearStarDerivation`,
  `ContinuousLinearMap.exists_skewAdjoint_inner_of_isNonlinearMixedJordanTripleStarDerivation`,
  `ContinuousLinearMap.isNonlinearMixedJordanTripleStarDerivation_tfae`: equivalence with
  $\mathbb{C}$-linear $*$-derivations, skew-adjoint inner representation in $\mathcal{B}(H)$, and
  four-way `List.TFAE` on standard operator $*$-algebras over infinite-dimensional complex Hilbert
  spaces.
* `VonNeumannAlgebra.exists_nonlinearMixedJordanTripleStarDerivation_top_fin_two`,
  `ContinuousLinearMap.exists_nonlinearMixedJordanTripleStarDerivation_lp_nat_complex`: joint
  intended-domain non-vacuity witnesses on $\mathcal{B}(\mathbb{C}^2)$ and
  $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$.

## Source correspondence

* `main.tex`, Section 3 (lines 435--490): corollaries of the main
  characterization for prime unital $*$-algebras with a nontrivial projection (lines 438--445),
  von Neumann algebras without central summands of type $\mathrm{I}_1$ (lines 448--453), factor von
  Neumann algebras with $\dim M \ge 2$ (lines 456--460), and unital standard operator $*$-algebras
  on infinite-dimensional complex Hilbert spaces (lines 462--490).

## Formalization Notes

None.
-/

@[expose] public section

namespace StarAlgebra

/-! ### Unbundled prime $*$-algebra corollary -/

/-- Let $A$ be a unital complex $*$-algebra satisfying the elementwise primality implication
$(\forall r \in A,\; a r b = 0) \implies a = 0 \vee b = 0$ and containing a $*$-projection
$p \in A$ with $p \neq 0$ and $p \neq 1$. Then a map $\Phi : A \to A$ is a nonlinear mixed Jordan
triple $*$-derivation if and only if $\Phi$ is an additive $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation_iff_of_prime
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (hprime : ∀ a b : A, (∀ r : A, a * r * b = 0) → a = 0 ∨ b = 0)
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (Φ : A → A) :
    IsNonlinearMixedJordanTripleStarDerivation Φ ↔ IsAdditiveStarDerivation Φ := by
  have : Nontrivial A := ⟨⟨p, 0, hp0⟩⟩
  let _ : IsPrimeRing A := isPrimeRing_of_forall_mul_mul_eq_zero hprime
  exact isNonlinearMixedJordanTripleStarDerivation_iff_of_isPrimeRing hp hp0 hp1 Φ

end StarAlgebra

namespace VonNeumannAlgebra

section VonNeumannCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Von Neumann algebras without central summands of type $\mathrm{I}_1$ and factors -/

/-- On any concrete von Neumann algebra $M$ with no central summands of type $\mathrm{I}_1$, a map
$\Phi : M \to M$ is a nonlinear mixed Jordan triple $*$-derivation if and only if $\Phi$ is an
additive $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation_iff_of_hasNoTypeIOneCentralSummand
    {M : VonNeumannAlgebra H} (hM : M.HasNoTypeIOneCentralSummand) (Φ : M → M) :
    StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation Φ ↔
      StarAlgebra.IsAdditiveStarDerivation Φ := by
  by_cases hnt : Nontrivial M
  · obtain ⟨p, hp, -, -, hspade, hclub⟩ :=
      exists_proj_fulfilling_annihilation_of_hasNoTypeIOneCentralSummand hM
    exact StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_isAdditiveStarDerivation
      hp hspade hclub Φ
  · have hsub : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨fun _ ↦ ?_,
      StarAlgebra.IsAdditiveStarDerivation.isNonlinearMixedJordanTripleStarDerivation⟩
    rw [StarAlgebra.isAdditiveStarDerivation_iff']
    exact ⟨fun _ _ ↦ hsub.elim _ _, fun _ _ ↦ hsub.elim _ _, fun _ ↦ hsub.elim _ _⟩

/-- On any factor von Neumann algebra $M$ with $2 \le \mathrm{rank}_{\mathbb{C}} M$, a map
$\Phi : M \to M$ is a nonlinear mixed Jordan triple $*$-derivation if and only if $\Phi$ is an
additive $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation_iff_of_isFactor
    {M : VonNeumannAlgebra H} (hM : M.IsFactor) (hrank : 2 ≤ Module.rank ℂ M) (Φ : M → M) :
    StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation Φ ↔
      StarAlgebra.IsAdditiveStarDerivation Φ := by
  obtain ⟨p, hp, hp0, hp1⟩ := exists_nontrivial_starProjection_of_isFactor hM hrank
  have : Nontrivial M := ⟨⟨p, 0, hp0⟩⟩
  let _ : IsPrimeRing M := isPrimeRing_of_isFactor hM
  exact StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_isPrimeRing hp hp0 hp1 Φ

end VonNeumannCorollaries

section VonNeumannWitness

/-- Joint non-vacuity witness on $M = \mathcal{B}(\mathbb{C}^2)$ (`⊤` on
`EuclideanSpace ℂ (Fin 2)`): $M$ is a factor of complex dimension at least $2$ with no central
summands of type $\mathrm{I}_1$ and admits a nonzero nonlinear mixed Jordan triple
$*$-derivation. -/
theorem exists_nonlinearMixedJordanTripleStarDerivation_top_fin_two :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsFactor ∧
      2 ≤ Module.rank ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).HasNoTypeIOneCentralSummand ∧
      ∃ Φ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
        Φ ≠ 0 ∧ StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation Φ := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have he_inner : ∀ i j : Fin 2, inner ℂ (e i) (e j) = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [e, EuclideanSpace.inner_single_left]
  refine ⟨isFactor_top, ?_, hasNoTypeIOneCentralSummand_top_fin_two, ?_⟩
  · refine (Module.le_rank_iff (R := ℂ)
      (M := (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) (n := 2)).mpr ?_
    let v : Fin 2 → (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
      fun i ↦ ⟨InnerProductSpace.rankOne ℂ (e i) (e i), mem_top⟩
    refine ⟨v, Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_⟩
    have heval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w j)
      (DFunLike.congr_fun (congrArg Subtype.val hg) (e j))
    fin_cases j <;>
      simpa [v, Fin.sum_univ_two, InnerProductSpace.rankOne_apply, he_inner, e] using heval
  · let t : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
      ⟨Complex.I • InnerProductSpace.rankOne ℂ (e 0) (e 0), mem_top⟩
    have ht : t + star t = 0 := by
      apply Subtype.ext
      change Complex.I • InnerProductSpace.rankOne ℂ (e 0) (e 0) +
        star (Complex.I • InnerProductSpace.rankOne ℂ (e 0) (e 0)) = 0
      rw [star_smul, Complex.star_def, Complex.conj_I, ContinuousLinearMap.star_eq_adjoint,
        InnerProductSpace.adjoint_rankOne, neg_smul, add_neg_cancel]
    let Φ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
      fun a ↦ a * t - t * a
    refine ⟨Φ, ?_,
      (StarAlgebra.innerDerivation_isLinearStarDerivation t ht
        ).isNonlinearMixedJordanTripleStarDerivation⟩
    intro hΦ0
    let a : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
      ⟨InnerProductSpace.rankOne ℂ (e 0) (e 1), mem_top⟩
    have ha : Φ a = 0 := congrFun hΦ0 a
    have heval := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val ha) (e 1))
    simp [Φ, t, a, InnerProductSpace.rankOne_apply, he_inner, e] at heval

end VonNeumannWitness

end VonNeumannAlgebra

namespace ContinuousLinearMap

section StandardOperatorCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Standard operator $*$-algebras on infinite-dimensional Hilbert spaces -/

/-- Let $H$ be an infinite-dimensional complex Hilbert space and $A$ be a unital standard operator
$*$-algebra on $H$. Then a map $\Phi : A \to A$ is a nonlinear mixed Jordan triple $*$-derivation
if and only if $\Phi$ is a $\mathbb{C}$-linear $*$-derivation. -/
theorem isNonlinearMixedJordanTripleStarDerivation_iff_isLinearStarDerivation
    (hinf : ¬ FiniteDimensional ℂ H) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) (Φ : A → A) :
    StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation Φ ↔
      StarAlgebra.IsLinearStarDerivation ℂ Φ := by
  refine ⟨fun hΦ ↦ ?_,
    StarAlgebra.IsLinearStarDerivation.isNonlinearMixedJordanTripleStarDerivation⟩
  obtain ⟨p, hp, hp0, hp1⟩ := exists_nontrivial_starProjection_of_isStandardOperatorAlgebra hinf hA
  have hntH : Nontrivial H := by
    have hp0' : (p : H →L[ℂ] H) ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
    obtain ⟨v, hv⟩ : ∃ v : H, p.1 v ≠ 0 := by
      by_contra! hall
      exact hp0' (ContinuousLinearMap.ext hall)
    exact ⟨⟨v, 0, fun hv0 ↦ hv (by simp [hv0])⟩⟩
  let _ : IsPrimeRing A := isPrimeRing_of_isStandardOperatorAlgebra hA
  have hadd : StarAlgebra.IsAdditiveStarDerivation Φ :=
    (StarAlgebra.isNonlinearMixedJordanTripleStarDerivation_iff_of_isPrimeRing hp hp0 hp1 Φ).mp hΦ
  exact (exists_skewAdjoint_inner_of_isAdditiveStarDerivation_of_isStandardOperatorAlgebra
    hinf hA hadd).1

/-- Let $H$ be an infinite-dimensional complex Hilbert space and $A$ be a unital standard operator
$*$-algebra on $H$. For every nonlinear mixed Jordan triple $*$-derivation $\Phi : A \to A$, there
exists a skew-adjoint bounded linear operator $T \in \mathcal{B}(H)$ ($T + T^* = 0$) such that
$\Phi(a) = a T - T a$ for all $a \in A$. -/
theorem exists_skewAdjoint_inner_of_isNonlinearMixedJordanTripleStarDerivation
    (hinf : ¬ FiniteDimensional ℂ H) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) {Φ : A → A}
    (hΦ : StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation Φ) :
    ∃ T : H →L[ℂ] H, T + star T = 0 ∧ ∀ a : A, (Φ a : H →L[ℂ] H) = a.1 * T - T * a.1 := by
  have hlin : StarAlgebra.IsLinearStarDerivation ℂ Φ :=
    (isNonlinearMixedJordanTripleStarDerivation_iff_isLinearStarDerivation hinf hA Φ).mp hΦ
  exact (exists_skewAdjoint_inner_of_isAdditiveStarDerivation_of_isStandardOperatorAlgebra
    hinf hA hlin.isAdditiveStarDerivation).2

/-- Four-way equivalence for a self-map $\Phi : A \to A$ on a unital standard operator $*$-algebra
$A$ over an infinite-dimensional complex Hilbert space $H$: nonlinear mixed Jordan triple
$*$-derivation, additive $*$-derivation, $\mathbb{C}$-linear $*$-derivation, and inner
implementation by a skew-adjoint operator $T \in \mathcal{B}(H)$ satisfying $T + T^* = 0$. -/
theorem isNonlinearMixedJordanTripleStarDerivation_tfae
    (hinf : ¬ FiniteDimensional ℂ H) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) (Φ : A → A) :
    List.TFAE [
      StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation Φ,
      StarAlgebra.IsAdditiveStarDerivation Φ,
      StarAlgebra.IsLinearStarDerivation ℂ Φ,
      ∃ T : H →L[ℂ] H, T + star T = 0 ∧ ∀ a : A, (Φ a : H →L[ℂ] H) = a.1 * T - T * a.1] := by
  tfae_have 1 → 4 := exists_skewAdjoint_inner_of_isNonlinearMixedJordanTripleStarDerivation hinf hA
  tfae_have 4 → 3 := by
    rintro ⟨T, hT, hinner⟩
    have hB : StarAlgebra.IsLinearStarDerivation ℂ (fun x : H →L[ℂ] H ↦ x * T - T * x) :=
      StarAlgebra.innerDerivation_isLinearStarDerivation T hT
    rw [StarAlgebra.isLinearStarDerivation_iff']
    refine ⟨fun a b ↦ Subtype.ext ?_, fun a b ↦ Subtype.ext ?_, fun a ↦ Subtype.ext ?_,
      fun r a ↦ Subtype.ext ?_⟩
    · simpa [hinner (a + b), hinner a, hinner b] using hB.map_add a.1 b.1
    · simpa [hinner (a * b), hinner a, hinner b] using hB.map_mul a.1 b.1
    · simpa [hinner (star a), hinner a] using hB.map_star a.1
    · simpa [hinner (r • a), hinner a] using hB.map_smul r a.1
  tfae_have 3 → 2 := StarAlgebra.IsLinearStarDerivation.isAdditiveStarDerivation
  tfae_have 2 → 1 := StarAlgebra.IsAdditiveStarDerivation.isNonlinearMixedJordanTripleStarDerivation
  tfae_finish

end StandardOperatorCorollaries

section LpStandardWitness

/-- Joint non-vacuity witness on $H = \ell^2(\mathbb{N}, \mathbb{C})$ and
$A = \mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$: $H$ is infinite-dimensional, $A$ is a unital
standard operator $*$-algebra on $H$, and $A$ admits a nonzero nonlinear mixed Jordan triple
$*$-derivation. -/
theorem exists_nonlinearMixedJordanTripleStarDerivation_lp_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      IsStandardOperatorAlgebra
        (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ∃ Φ : (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) →
          (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)),
        Φ ≠ 0 ∧ StarAlgebra.IsNonlinearMixedJordanTripleStarDerivation Φ := by
  refine ⟨not_finiteDimensional_lp_nat_complex, isStandardOperatorAlgebra_top_lp_nat_complex, ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  have he₀₁ : inner ℂ e₀ e₁ = 0 := by
    simp [e₀, e₁, lp.inner_single_left]
  let t : (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
    ⟨Complex.I • InnerProductSpace.rankOne ℂ e₀ e₀, trivial⟩
  have ht : t + star t = 0 := by
    apply Subtype.ext
    change Complex.I • InnerProductSpace.rankOne ℂ e₀ e₀ +
      star (Complex.I • InnerProductSpace.rankOne ℂ e₀ e₀) = 0
    rw [star_smul, Complex.star_def, Complex.conj_I, star_eq_adjoint,
      InnerProductSpace.adjoint_rankOne, neg_smul, add_neg_cancel]
  let Φ : (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) →
      (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
    fun a ↦ a * t - t * a
  refine ⟨Φ, ?_,
    (StarAlgebra.innerDerivation_isLinearStarDerivation t ht
      ).isNonlinearMixedJordanTripleStarDerivation⟩
  intro hΦ0
  let a : (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
    ⟨InnerProductSpace.rankOne ℂ e₀ e₁, trivial⟩
  have ha : Φ a = 0 := congrFun hΦ0 a
  have hnorm : ‖(Φ a).1 e₁‖ = 0 := by simp [ha]
  have hcalc : ‖(Φ a).1 e₁‖ = 1 := by
    change ‖(a.1 * t.1 - t.1 * a.1) e₁‖ = 1
    simp [a, t, InnerProductSpace.rankOne_apply, he₀₁, e₀, e₁, norm_smul]
  linarith

end LpStandardWitness

end ContinuousLinearMap
