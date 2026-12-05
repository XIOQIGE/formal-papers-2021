module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Belief Propagation as
   Diffusion", arXiv:2107.12230v1, https://arxiv.org/abs/2107.12230, DOI:
   https://doi.org/10.1007/978-3-030-80209-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12230.ChainComplex

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Degree-1 Divergence, Energy Conservation, and Dual Surjectivity

Section 3 and the dual surjectivity theorem of Section 2 of *Belief Propagation as Diffusion*
(`arXiv:2107.12230v1`, Olivier Peltre): degree-$1$ divergence $\delta : A_1 \to A_0$ and its
uniqueness as the adjoint of $d_0 : A_0^* \to A_1^*$, specialization from the general codifferential
`div K E 0`, total energy $\zeta_\Omega : A_0 \to A_\Omega$, the energy-conservation theorem
(`\label{conservation}`: $\ker \zeta_\Omega = \delta A_1$ and $[A_0] \simeq
\mathrm{Im}\,\zeta_\Omega$), invariance of global Gibbs graphical models across homology classes,
and dual surjectivity $A_\Omega^* \twoheadrightarrow [A_0^*] = \ker d_0$.

## Main declarations

- `Papers.arxiv_2107_12230.bracket0`, `bracket1`, `div1`, `bracket0_div1_eq_bracket1_diff0`,
  `div1_unique_of_bracket0`, `div_zero_eq_div1`: degree-$0/1$ duality brackets, explicit divergence
  formula $\delta(\varphi)_\beta = \sum_{\alpha \supset \beta} \varphi_{\alpha\beta} -
  \sum_{\gamma \subset \beta} j_{\beta\gamma} \varphi_{\beta\gamma}$, adjoint characterization, and
  compatibility with `div K E 0`.
- `Papers.arxiv_2107_12230.zetaOmega`, `zetaOmega_eq_hamiltonian`, `zetaOmega_div1_eq_zero`,
  `zetaOmega_eq_iff_exists_div1`, `range_div1_eq_ker_zetaOmega`, `quotientDivEquivRangeZetaOmega`,
  `gibbsDist_zetaOmega_add_div1`: total energy $\zeta_\Omega$, exactness $\ker \zeta_\Omega =
  \delta A_1$, potential homology isomorphism $[A_0] \simeq \mathrm{Im}\,\zeta_\Omega$, and Gibbs
  invariance under $\delta A_1$.
- `Papers.arxiv_2107_12230.range_marginalFamilyGlobal_eq_ker_diff0`: dual exactness
  $A_\Omega^* \twoheadrightarrow \ker d_0$ for intersection-closed hypergraphs.

## Source correspondence

- Section 2 (`main.tex`, line 283):
  `range_marginalFamilyGlobal_eq_ker_diff0`.
- Section 3 (`main.tex`, lines 290–404):
  - Proposition 1 (lines 322–368): `bracket0`, `bracket1`, `div1`,
    `bracket0_div1_eq_bracket1_diff0`, `div1_unique_of_bracket0`, `div_zero_eq_div1`.
  - Total energy & Theorem `\label{conservation}` (lines 370–404, 423–430): `zetaOmega`,
    `zetaOmega_eq_hamiltonian`, `zetaOmega_div1_eq_zero`, `zetaOmega_eq_iff_exists_div1`,
    `range_div1_eq_ker_zetaOmega`, `quotientDivEquivRangeZetaOmega`,
    `gibbsDist_zetaOmega_add_div1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

section DegreeOneDivergenceAndConservation

variable {Ω : Type*}

/-- Duality pairing on $A_0^* \times A_0$: $\langle \lambda, u \rangle = \sum_{\alpha \in K}
\langle \lambda_\alpha, u_\alpha \rangle$. -/
noncomputable def bracket0 (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (dens u : Potential0 K E) : ℝ :=
  ∑ α : K, localBracket α.1 (dens α) (u α)

/-- Definitional unfolding of `bracket0`. -/
lemma bracket0_def (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (dens u : Potential0 K E) :
    bracket0 K E dens u = ∑ α : K, localBracket α.1 (dens α) (u α) := rfl

/-- Left additivity of `bracket0`. -/
@[simp]
lemma bracket0_add_left (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (dens₁ dens₂ u : Potential0 K E) :
    bracket0 K E (dens₁ + dens₂) u = bracket0 K E dens₁ u + bracket0 K E dens₂ u := by
  simp [bracket0_def, Finset.sum_add_distrib]

/-- Right additivity of `bracket0`. -/
@[simp]
lemma bracket0_add_right (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (dens u₁ u₂ : Potential0 K E) :
    bracket0 K E dens (u₁ + u₂) = bracket0 K E dens u₁ + bracket0 K E dens u₂ := by
  simp [bracket0_def, Finset.sum_add_distrib]

/-- Left scalar linearity of `bracket0`. -/
@[simp]
lemma bracket0_smul_left (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (c : ℝ) (dens u : Potential0 K E) :
    bracket0 K E (c • dens) u = c * bracket0 K E dens u := by
  simp [bracket0_def, Finset.mul_sum]

/-- Right scalar linearity of `bracket0`. -/
@[simp]
lemma bracket0_smul_right (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (c : ℝ) (dens u : Potential0 K E) :
    bracket0 K E dens (c • u) = c * bracket0 K E dens u := by
  simp [bracket0_def, Finset.mul_sum]

/-- Duality pairing on $A_1^* \times A_1$: $\langle \eta, \varphi \rangle = \sum_{\alpha
\supset \beta} \langle \eta_{\alpha\beta}, \varphi_{\alpha\beta} \rangle$. -/
noncomputable def bracket1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (η φ : Cochain1 K E) : ℝ :=
  ∑ p : Chain1 K, localBracket p.1.2.1 (η p) (φ p)

/-- Definitional unfolding of `bracket1`. -/
lemma bracket1_def [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (η φ : Cochain1 K E) :
    bracket1 K E η φ = ∑ p : Chain1 K, localBracket p.1.2.1 (η p) (φ p) := rfl

private noncomputable def div1In [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) (β : K) (x : Microstate E β.1) : ℝ :=
  ∑ α : {α : K // β.1 ⊂ α.1}, φ ⟨(α.1, β), α.2⟩ x

private noncomputable def div1Out [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) (β : K) (x : Microstate E β.1) : ℝ :=
  ∑ γ : {γ : K // γ.1 ⊂ β.1}, extend γ.2.subset (φ ⟨(β, γ.1), γ.2⟩) x

/-- Divergence / codifferential $\delta : A_1 \to A_0$ acting by
$\delta(\varphi)_\beta = \sum_{\alpha \supset \beta} \varphi_{\alpha\beta} -
\sum_{\gamma \subset \beta} j_{\beta\gamma} \varphi_{\beta\gamma}$. -/
noncomputable def div1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Cochain1 K E →ₗ[ℝ] Potential0 K E where
  toFun φ β x :=
    (∑ α : {α : K // β.1 ⊂ α.1}, φ ⟨(α.1, β), α.2⟩ x) -
      ∑ γ : {γ : K // γ.1 ⊂ β.1}, extend γ.2.subset (φ ⟨(β, γ.1), γ.2⟩) x
  map_add' φ₁ φ₂ := by
    ext β x
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    ring
  map_smul' c φ := by
    ext β x
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]

/-- Explicit pointwise face evaluation formula for `div1`. -/
lemma div1_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) (β : K) (x : Microstate E β.1) :
    div1 K E φ β x =
      (∑ α : {α : K // β.1 ⊂ α.1}, φ ⟨(α.1, β), α.2⟩ x) -
        ∑ γ : {γ : K // γ.1 ⊂ β.1}, extend γ.2.subset (φ ⟨(β, γ.1), γ.2⟩) x := rfl

private lemma sum_in_filter_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) (β : K) (x : Microstate E β.1) :
    div1In K E φ β x = ∑ p : Chain1 K, if h : p.1.2 = β then φ p (h ▸ x) else 0 := by
  classical
  let s : Finset (Chain1 K) := Finset.univ.filter fun p ↦ p.1.2 = β
  have hs : (∑ p : Chain1 K, if h : p.1.2 = β then φ p (h ▸ x) else 0) =
      ∑ p : s, φ p.1 ((Finset.mem_filter.mp p.2).2 ▸ x) := by
    let g : Chain1 K → ℝ := fun p ↦ if h : p.1.2 = β then φ p (h ▸ x) else 0
    change ∑ p : Chain1 K, g p = ∑ p : s, φ p.1 ((Finset.mem_filter.mp p.2).2 ▸ x)
    have hsub : ∑ p : Chain1 K, g p = ∑ p ∈ s, g p := by
      rw [Finset.sum_filter (fun p : Chain1 K ↦ p.1.2 = β) g]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : p.1.2 = β <;> simp [g, h]
    rw [hsub, ← Finset.sum_coe_sort s g]
    exact Finset.sum_congr rfl fun p _ ↦ dite_eq_left (Finset.mem_filter.mp p.2).2
  let e : {α : K // β.1 ⊂ α.1} ≃ s :=
    { toFun := fun α ↦ ⟨⟨(α.1, β), α.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      invFun := fun p ↦ ⟨p.1.1.1, (Finset.mem_filter.mp p.2).2 ▸ p.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨_, b⟩, _⟩, hp⟩ ↦ by
        obtain rfl : b = β := (Finset.mem_filter.mp hp).2
        rfl }
  rw [hs]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma sum_out_filter_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) (β : K) (x : Microstate E β.1) :
    div1Out K E φ β x =
      ∑ p : Chain1 K, if h : p.1.1 = β then extend (h ▸ p.2.subset) (φ p) x else 0 := by
  classical
  let s : Finset (Chain1 K) := Finset.univ.filter fun p ↦ p.1.1 = β
  have hs : (∑ p : Chain1 K, if h : p.1.1 = β then extend (h ▸ p.2.subset) (φ p) x else 0) =
      ∑ p : s, extend ((Finset.mem_filter.mp p.2).2 ▸ p.1.2.subset) (φ p.1) x := by
    let g : Chain1 K → ℝ := fun p ↦ if h : p.1.1 = β then extend (h ▸ p.2.subset) (φ p) x else 0
    change ∑ p : Chain1 K, g p = _
    have hsub : ∑ p : Chain1 K, g p = ∑ p ∈ s, g p := by
      rw [Finset.sum_filter (fun p : Chain1 K ↦ p.1.1 = β) g]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : p.1.1 = β <;> simp [g, h]
    rw [hsub, ← Finset.sum_coe_sort s g]
    exact Finset.sum_congr rfl fun p _ ↦ dite_eq_left (Finset.mem_filter.mp p.2).2
  let e : {γ : K // γ.1 ⊂ β.1} ≃ s :=
    { toFun := fun γ ↦ ⟨⟨(β, γ.1), γ.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      invFun := fun p ↦ ⟨p.1.1.2, (Finset.mem_filter.mp p.2).2 ▸ p.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨a, _⟩, _⟩, hp⟩ ↦ by
        obtain rfl : a = β := (Finset.mem_filter.mp hp).2
        rfl }
  rw [hs]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Duality identity $\langle \lambda, \delta \varphi \rangle = \langle d_0 \lambda,
\varphi \rangle$. -/
lemma bracket0_div1_eq_bracket1_diff0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (dens : Potential0 K E) (φ : Cochain1 K E) :
    bracket0 K E dens (div1 K E φ) = bracket1 K E (diff0 K E dens) φ := by
  classical
  have h1 :
      (∑ β : K, localBracket β.1 (dens β) (div1In K E φ β)) =
        ∑ p : Chain1 K, localBracket p.1.2.1 (dens p.1.2) (φ p) := by
    have hsplit :
        (∑ β : K, localBracket β.1 (dens β) (div1In K E φ β)) =
          ∑ β : K, ∑ p : Chain1 K,
            if h : p.1.2 = β then localBracket p.1.2.1 (dens p.1.2) (φ p) else 0 := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      let _ : Fintype (Microstate E β.1) := Pi.instFintype
      simp_rw [localBracket_def, sum_in_filter_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : p.1.2 = β
      · subst h; simp
      · simp [h]
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p.1.2]
    · rw [dite_eq_left rfl]
    · intro β _ hβ; exact dite_eq_right (Ne.symm hβ)
    · simp
  have h2 :
      (∑ β : K, localBracket β.1 (dens β) (div1Out K E φ β)) =
        ∑ p : Chain1 K, localBracket p.1.2.1 (marginal p.2.subset (dens p.1.1)) (φ p) := by
    have hsplit :
        (∑ β : K, localBracket β.1 (dens β) (div1Out K E φ β)) =
          ∑ β : K, ∑ p : Chain1 K,
            if h : p.1.1 = β then
              localBracket p.1.2.1 (marginal p.2.subset (dens p.1.1)) (φ p) else 0 := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      let _ : Fintype (Microstate E β.1) := Pi.instFintype
      simp_rw [localBracket_def, sum_out_filter_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : p.1.1 = β
      · subst h
        rw [dite_eq_left rfl]
        have hdu := (duality_marginal_extend p.2.subset (dens p.1.1) (φ p)).symm
        let _ : Fintype (Microstate E p.1.1.1) := Pi.instFintype
        simpa [localBracket_def] using hdu
      · simp [h]
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p.1.1]
    · rw [dite_eq_left rfl]
    · intro β _ hβ; exact dite_eq_right (Ne.symm hβ)
    · simp
  rw [bracket0_def, bracket1_def]
  have hsub :
      (∑ β : K, localBracket β.1 (dens β) (div1 K E φ β)) =
        (∑ β : K, localBracket β.1 (dens β) (div1In K E φ β)) -
        ∑ β : K, localBracket β.1 (dens β) (div1Out K E φ β) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    let _ : Fintype (Microstate E β.1) := Pi.instFintype
    simp only [localBracket_def, div1_apply, mul_sub, Finset.sum_sub_distrib]
    rfl
  rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
  simp only [diff0_apply, localBracket_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Total energy linear map $\zeta_\Omega : A_0 \to A_\Omega$ given by $\zeta_\Omega(u) =
\sum_{\alpha \in K} j_{\Omega\alpha}(u_\alpha)$. -/
def zetaOmega (K : Finset (Finset Ω)) (E : Ω → Type*) :
    Potential0 K E →ₗ[ℝ] GlobalObservable E where
  toFun u := ∑ α : K, extendGlobal α.1 (u α)
  map_add' u₁ u₂ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' c u := by ext x; simp [Finset.mul_sum]

/-- Pointwise evaluation of `zetaOmega`. -/
@[simp, grind =]
lemma zetaOmega_apply (K : Finset (Finset Ω)) (E : Ω → Type*) (u : Potential0 K E)
    (x : GlobalMicrostate E) :
    zetaOmega K E u x = ∑ α : K, u α (restrictGlobal α.1 x) := by
  simp [zetaOmega]

/-- Every divergence $\delta \varphi$ preserves total energy: $\zeta_\Omega(\delta \varphi)
= 0$. -/
@[simp]
theorem zetaOmega_div1_eq_zero [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) :
    zetaOmega K E (div1 K E φ) = 0 := by
  ext x
  have h0 : zetaOmega K E (div1 K E φ) x =
      (∑ β : K, div1In K E φ β (restrictGlobal β.1 x)) -
      ∑ β : K, div1Out K E φ β (restrictGlobal β.1 x) := by
    rw [zetaOmega_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have h1 :
      (∑ β : K, div1In K E φ β (restrictGlobal β.1 x)) =
        ∑ p : Chain1 K, φ p (restrictGlobal p.1.2.1 x) := by
    let S := (β : K) × {α : K // β.1 ⊂ α.1}
    let e : S ≃ Chain1 K :=
      { toFun := fun ⟨β, α⟩ ↦ ⟨(α.1, β), α.2⟩
        invFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    dsimp only [div1In]
    rw [← Fintype.sum_sigma (f := fun s : S ↦ φ ⟨(s.2.1, s.1), s.2.2⟩ (restrictGlobal s.1.1 x))]
    exact Fintype.sum_equiv e _ _ fun ⟨_, _⟩ ↦ rfl
  have h2 :
      (∑ β : K, div1Out K E φ β (restrictGlobal β.1 x)) =
        ∑ p : Chain1 K, φ p (restrictGlobal p.1.2.1 x) := by
    let S := (β : K) × {γ : K // γ.1 ⊂ β.1}
    let e : S ≃ Chain1 K :=
      { toFun := fun ⟨β, γ⟩ ↦ ⟨(β, γ.1), γ.2⟩
        invFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    dsimp only [div1Out]
    rw [← Fintype.sum_sigma (f := fun s : S ↦
      extend s.2.2.subset (φ ⟨(s.1, s.2.1), s.2.2⟩) (restrictGlobal s.1.1 x))]
    exact Fintype.sum_equiv e _ _ fun ⟨_, _⟩ ↦ rfl
  rw [Pi.zero_apply, h0, h1, h2, sub_self]

private noncomputable def levelCard {K : Finset (Finset Ω)} {E : Ω → Type*}
    (m : ℕ) (u : Potential0 K E) : ℕ := by
  classical
  exact (Finset.univ.filter fun α : K ↦ u α ≠ 0 ∧ α.1.card + 1 = m).card

private lemma levelCard_eq {K : Finset (Finset Ω)} {E : Ω → Type*}
    (m : ℕ) (u : Potential0 K E) [DecidablePred fun α : K ↦ u α ≠ 0 ∧ α.1.card + 1 = m] :
    levelCard m u = (Finset.univ.filter fun α : K ↦ u α ≠ 0 ∧ α.1.card + 1 = m).card := by
  classical
  dsimp [levelCard]
  convert rfl

private lemma exists_div1_of_zetaOmega_eq_zero_aux [DecidableEq Ω]
    {K : Finset (Finset Ω)} (hK : IsInterClosed K) {E : Ω → Type*} [∀ i, Nonempty (E i)] :
    ∀ m c : ℕ, ∀ u : Potential0 K E,
      (∀ α : K, m ≤ α.1.card → u α = 0) →
      levelCard m u ≤ c →
      zetaOmega K E u = 0 →
      ∃ φ : Cochain1 K E, div1 K E φ = u := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ u hm _ _
    have hu0 : u = 0 := by ext α x; simp [hm α (Nat.zero_le _)]
    exact ⟨0, by rw [map_zero, hu0]⟩
  | succ m ihm =>
    intro c
    induction c with
    | zero =>
      intro u hm hc hz
      have hm' : ∀ α : K, m ≤ α.1.card → u α = 0 := by
        intro α hle
        rcases eq_or_lt_of_le hle with hEq | hLt
        · by_contra hne
          have hmem : α ∈ Finset.univ.filter fun α : K ↦ u α ≠ 0 ∧ α.1.card + 1 = m + 1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, by omega⟩
          have hpos : 0 < levelCard (m + 1) u := by
            rw [levelCard_eq]; exact Finset.card_pos.mpr ⟨α, hmem⟩
          omega
        · exact hm α hLt
      have hlc : levelCard m u ≤ (Finset.univ : Finset K).card := by
        rw [levelCard_eq]; exact Finset.card_filter_le _ _
      exact ihm (Finset.univ : Finset K).card u hm' hlc hz
    | succ c ihc =>
      intro u hm hc hz
      let S : Finset K := Finset.univ.filter fun α : K ↦ u α ≠ 0 ∧ α.1.card + 1 = m + 1
      by_cases hSne : S.Nonempty
      · obtain ⟨α₀, hα₀S⟩ := hSne
        have hα₀_props := (Finset.mem_filter.mp hα₀S).2
        have hα₀_card : α₀.1.card = m := by omega
        let xStar : GlobalMicrostate E := fun _ ↦ Classical.arbitrary _
        let proj (β : K) (y : Microstate E (β.1 ∩ α₀.1)) : Microstate E β.1 :=
          fun i ↦ if hi : i.1 ∈ α₀.1 then y ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hi⟩⟩ else xStar i.1
        have hproj_eq (β : K) (x : Microstate E α₀.1) :
            restrictGlobal β.1 (patchGlobal x xStar) =
              proj β (restrict Finset.inter_subset_right x) := by ext i; rfl
        let g (β : K) : Observable E (β.1 ∩ α₀.1) := fun y ↦ u β (proj β y)
        have hg_zero : ∀ β : K, α₀.1 ⊆ β.1 → β ≠ α₀ → g β = 0 := by
          intro β hsub hne
          have hlt : α₀.1.card < β.1.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hne (Subtype.ext heq.symm)⟩)
          have huβ : u β = 0 := hm β (by omega)
          ext y; simp [g, huβ]
        have hu_alpha0 :
            u α₀ = - ∑ β ∈ Finset.univ.erase α₀, extend Finset.inter_subset_right (g β) := by
          ext x
          have hzx := congrFun hz (patchGlobal x xStar)
          rw [zetaOmega_apply, Pi.zero_apply] at hzx
          have hsplit : (∑ β : K, u β (restrictGlobal β.1 (patchGlobal x xStar))) =
              u α₀ x + ∑ β ∈ Finset.univ.erase α₀,
                u β (restrictGlobal β.1 (patchGlobal x xStar)) := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun β : K ↦ u β (restrictGlobal β.1 (patchGlobal x xStar))) (Finset.mem_univ α₀),
              restrictGlobal_patchGlobal]
          have hsum_eq :
              (∑ β ∈ Finset.univ.erase α₀, u β (restrictGlobal β.1 (patchGlobal x xStar))) =
              (∑ β ∈ Finset.univ.erase α₀, extend Finset.inter_subset_right (g β)) x := by
            rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun β _ ↦ by rw [hproj_eq]; rfl
          rw [hsplit, hsum_eq, Finset.sum_apply] at hzx
          simp only [Pi.neg_apply, Finset.sum_apply]
          linarith
        let φ₀ : Cochain1 K E := fun p ↦
          if p.1.1 = α₀ then
            fun y ↦ ∑ β ∈ Finset.univ.erase α₀,
              if hEq : β.1 ∩ α₀.1 = p.1.2.1 then g β (fun i ↦ y ⟨i.1, hEq ▸ i.2⟩) else 0
          else 0
        have hdiv1_alpha0 : div1 K E φ₀ α₀ = u α₀ := by
          have hin_zero : div1In K E φ₀ α₀ = 0 := by
            ext x; simp only [div1In, Pi.zero_apply]
            refine Finset.sum_eq_zero fun α _ ↦ ?_
            have hne : α.1 ≠ α₀ := fun h ↦ α.2.ne' (congrArg Subtype.val h)
            change (if α.1 = α₀ then _ else (0 : Observable E α₀.1)) x = 0
            rw [ite_eq_right hne]; rfl
          have hout_eq : div1Out K E φ₀ α₀ = - u α₀ := by
            ext x
            rw [hu_alpha0, Pi.neg_apply, show -(- ∑ β ∈ Finset.univ.erase α₀,
                extend Finset.inter_subset_right (g β)) x =
                (∑ β ∈ Finset.univ.erase α₀, extend Finset.inter_subset_right (g β)) x by simp,
              Finset.sum_apply]
            dsimp only [div1Out]
            let s : Finset K := Finset.univ.filter fun γ : K ↦ γ.1 ⊂ α₀.1
            have hs_eq :
                (∑ γ : {γ : K // γ.1 ⊂ α₀.1}, extend γ.2.subset (φ₀ ⟨(α₀, γ.1), γ.2⟩) x) =
                ∑ γ ∈ s, ∑ β ∈ Finset.univ.erase α₀,
                  if hEq : β.1 ∩ α₀.1 = γ.1 then
                    extend Finset.inter_subset_right (g β) x
                  else 0 := by
              rw [← Finset.sum_coe_sort s]
              let e : {γ : K // γ.1 ⊂ α₀.1} ≃ s :=
                { toFun := fun γ ↦ ⟨γ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.2⟩⟩
                  invFun := fun γ ↦ ⟨γ.1, (Finset.mem_filter.mp γ.2).2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              rw [Fintype.sum_equiv e _ _ fun γ ↦ ?_]
              simp only [extend_apply, φ₀, ite_eq_left rfl]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              by_cases hEq : β.1 ∩ α₀.1 = γ.1.1
              · rw [dite_eq_left hEq, dite_eq_left (show β.1 ∩ α₀.1 = (e γ).1.1 from hEq)]; rfl
              · rw [dite_eq_right hEq, dite_eq_right (show ¬ β.1 ∩ α₀.1 = (e γ).1.1 from hEq)]
            rw [hs_eq, Finset.sum_comm]
            refine Finset.sum_congr rfl fun β hβ ↦ ?_
            have hne : β ≠ α₀ := (Finset.mem_erase.mp hβ).1
            by_cases hsub : α₀.1 ⊆ β.1
            · rw [hg_zero β hsub hne]
              exact Finset.sum_eq_zero fun γ _ ↦ by split_ifs <;> rfl
            · let γ₀ : K := ⟨β.1 ∩ α₀.1, hK β.2 α₀.2⟩
              have hγ₀_ss : γ₀.1 ⊂ α₀.1 := Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_right, fun hEq ↦ hsub (Finset.inter_eq_right.mp hEq)⟩
              have hγ₀s : γ₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ₀_ss⟩
              rw [Finset.sum_eq_single γ₀]
              · rw [dite_eq_left rfl]
              · intro γ _ hne_γ; exact dite_eq_right fun hEq ↦ hne_γ (Subtype.ext hEq.symm)
              · exact fun hnot ↦ False.elim (hnot hγ₀s)
          ext x
          change div1In K E φ₀ α₀ x - div1Out K E φ₀ α₀ x = u α₀ x
          rw [hin_zero, hout_eq]; simp
        have hdiv1_ge : ∀ δ : K, α₀.1.card ≤ δ.1.card → δ ≠ α₀ → div1 K E φ₀ δ = 0 := by
          intro δ hcard hne
          have hin : div1In K E φ₀ δ = 0 := by
            ext x; simp only [div1In, Pi.zero_apply]
            refine Finset.sum_eq_zero fun α _ ↦ ?_
            have hα : α.1 ≠ α₀ := fun hα ↦ by
              have hlt : δ.1.card < α₀.1.card := Finset.card_lt_card (hα ▸ α.2)
              omega
            change (if α.1 = α₀ then _ else (0 : Observable E δ.1)) x = 0
            rw [ite_eq_right hα]; rfl
          have hout : div1Out K E φ₀ δ = 0 := by
            ext x; simp only [div1Out, Pi.zero_apply]
            refine Finset.sum_eq_zero fun γ _ ↦ ?_
            have hite : φ₀ ⟨(δ, γ.1), γ.2⟩ = 0 := by
              change (if δ = α₀ then _ else 0) = 0; rw [ite_eq_right hne]
            rw [hite, map_zero]; rfl
          ext x
          change div1In K E φ₀ δ x - div1Out K E φ₀ δ x = 0
          rw [hin, hout]; simp
        let u' : Potential0 K E := u - div1 K E φ₀
        have hm' : ∀ α : K, m + 1 ≤ α.1.card → u' α = 0 := by
          intro α hle
          have hne : α ≠ α₀ := fun heq ↦ by rw [heq] at hle; omega
          ext x
          change u α x - div1 K E φ₀ α x = 0
          rw [hm α hle, hdiv1_ge α (by omega) hne]; simp
        have hu'_alpha0 : u' α₀ = 0 := by
          ext x; change u α₀ x - div1 K E φ₀ α₀ x = 0; rw [hdiv1_alpha0]; simp
        have hS'_sub :
            (Finset.univ.filter fun α : K ↦ u' α ≠ 0 ∧ α.1.card + 1 = m + 1) ⊆ S.erase α₀ := by
          intro α hα
          obtain ⟨_, hne', hcard'⟩ := Finset.mem_filter.mp hα
          have hneα₀ : α ≠ α₀ := fun heq ↦ hne' (heq ▸ hu'_alpha0)
          have hd : div1 K E φ₀ α = 0 := hdiv1_ge α (by omega) hneα₀
          have huα_ne : u α ≠ 0 := fun hu0 ↦ hne' (by
            ext x; change u α x - div1 K E φ₀ α x = 0; rw [hu0, hd]; simp)
          exact Finset.mem_erase.mpr
            ⟨hneα₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huα_ne, hcard'⟩⟩
        have hc' : levelCard (m + 1) u' ≤ c := by
          rw [levelCard_eq]
          have hle_er := Finset.card_le_card hS'_sub
          have hcard_er : (S.erase α₀).card = S.card - 1 := Finset.card_erase_of_mem hα₀S
          have hSc : S.card ≤ c + 1 := by rw [← levelCard_eq]; exact hc
          omega
        have hz' : zetaOmega K E u' = 0 := by
          dsimp only [u']; rw [map_sub, hz, zetaOmega_div1_eq_zero, sub_zero]
        obtain ⟨ψ, hψ⟩ := ihc u' hm' hc' hz'
        refine ⟨ψ + φ₀, ?_⟩
        rw [map_add, hψ]
        ext α x
        change (u α x - div1 K E φ₀ α x) + div1 K E φ₀ α x = u α x
        ring
      · have hc0 : levelCard (m + 1) u = 0 := by
          rw [levelCard_eq]
          change S.card = 0
          rw [Finset.card_eq_zero]
          exact Finset.not_nonempty_iff_eq_empty.mp hSne
        exact ihc u hm (by omega) hz

/-- Converse to `zetaOmega_div1_eq_zero` when `K` is intersection-closed and all local
state spaces are nonempty: $\ker \zeta_\Omega \subseteq \delta A_1$. -/
lemma exists_div1_of_zetaOmega_eq_zero [DecidableEq Ω]
    {K : Finset (Finset Ω)} (hK : IsInterClosed K) {E : Ω → Type*} [∀ i, Nonempty (E i)]
    {u : Potential0 K E} (hz : zetaOmega K E u = 0) :
    ∃ φ : Cochain1 K E, div1 K E φ = u := by
  classical
  let m : ℕ := K.sup Finset.card + 1
  have hm : ∀ α : K, m ≤ α.1.card → u α = 0 := by
    intro α hle
    have hsup : α.1.card ≤ K.sup Finset.card := Finset.le_sup α.2
    omega
  have hc : levelCard m u ≤ (Finset.univ : Finset K).card := by
    rw [levelCard_eq]
    exact Finset.card_filter_le _ _
  exact exists_div1_of_zetaOmega_eq_zero_aux hK m (Finset.univ : Finset K).card u hm hc hz

/-- Conservation of total energy: two potentials $u, u' \in A_0$ have the same total energy if and
only if $u' = u + \delta \varphi$ for some $\varphi \in A_1$. -/
theorem zetaOmega_eq_iff_exists_div1 [DecidableEq Ω]
    {K : Finset (Finset Ω)} (hK : IsInterClosed K) {E : Ω → Type*} [∀ i, Nonempty (E i)]
    (u u' : Potential0 K E) :
    zetaOmega K E u' = zetaOmega K E u ↔ ∃ φ : Cochain1 K E, u' = u + div1 K E φ := by
  constructor
  · intro h
    have hz : zetaOmega K E (u' - u) = 0 := by
      rw [map_sub, h, sub_self]
    obtain ⟨φ, hφ⟩ := exists_div1_of_zetaOmega_eq_zero hK hz
    refine ⟨φ, ?_⟩
    rw [hφ]
    ext α x
    simp
  · rintro ⟨φ, rfl⟩
    rw [map_add, zetaOmega_div1_eq_zero, add_zero]

/-- Exactness $\delta A_1 = \ker \zeta_\Omega$ when `K` is intersection-closed and local
state spaces are nonempty. -/
theorem range_div1_eq_ker_zetaOmega [DecidableEq Ω]
    {K : Finset (Finset Ω)} (hK : IsInterClosed K) {E : Ω → Type*} [∀ i, Nonempty (E i)] :
    LinearMap.range (div1 K E) = LinearMap.ker (zetaOmega K E) := by
  ext u
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ zetaOmega_div1_eq_zero K E φ,
    exists_div1_of_zetaOmega_eq_zero hK⟩

/-- Canonical linear isomorphism $[A_0] = A_0 / \delta A_1 \simeq \mathrm{Im}(\zeta_\Omega)$
between potential homology classes and global total energies. -/
noncomputable def quotientDivEquivRangeZetaOmega [DecidableEq Ω]
    {K : Finset (Finset Ω)} (hK : IsInterClosed K) (E : Ω → Type*) [∀ i, Nonempty (E i)] :
    (Potential0 K E ⧸ LinearMap.range (div1 K E)) ≃ₗ[ℝ] LinearMap.range (zetaOmega K E) :=
  (Submodule.quotEquivOfEq _ _ (range_div1_eq_ker_zetaOmega hK)).trans
    (LinearMap.quotKerEquivRange (zetaOmega K E))

private noncomputable def eval0EquivDual [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : Potential0 K E ≃ₗ[ℝ] Module.Dual ℝ (Potential0 K E) where
  toFun dens :=
    { toFun := fun v ↦ bracket0 K E dens v
      map_add' := fun v₁ v₂ ↦ by simp [bracket0_def, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [bracket0_def, Finset.mul_sum] }
  invFun φ α x := by
    classical
    exact φ fun β y ↦ if h : β = α then if y = h ▸ x then 1 else 0 else 0
  left_inv dens := by
    classical
    ext α x
    change bracket0 K E dens
      (fun β y ↦ if h : β = α then if y = h ▸ x then 1 else 0 else 0) = dens α x
    rw [bracket0_def, Finset.sum_eq_single α]
    · let _ : Fintype (Microstate E α.1) := Pi.instFintype
      rw [localBracket_def, Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    · intro β _ hβα
      let _ : Fintype (Microstate E β.1) := Pi.instFintype
      simp [localBracket_def, hβα]
    · simp
  right_inv φ := by
    classical
    refine LinearMap.ext fun v ↦ ?_
    change (∑ α : K, localBracket α.1
      (fun x ↦ φ fun β y ↦ if h : β = α then if y = h ▸ x then 1 else 0 else 0) (v α)) = φ v
    have hsum :
        (∑ α : K, localBracket α.1
          (fun x ↦ φ fun β y ↦ if h : β = α then if y = h ▸ x then 1 else 0 else 0) (v α)) =
        ∑ α : K, ∑ x : Microstate E α.1,
          φ (fun β y ↦ if h : β = α then if y = h ▸ x then v α x else 0 else 0) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      let _ : Fintype (Microstate E α.1) := Pi.instFintype
      rw [localBracket_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsmul : (v α x : ℝ) • (fun β : K ↦ fun y : Microstate E β.1 ↦
          if h : β = α then if y = h ▸ x then (1 : ℝ) else 0 else 0) =
          fun β y ↦ if h : β = α then if y = h ▸ x then v α x else 0 else 0 := by
        ext β y
        by_cases h : β = α
        · subst h
          by_cases hy : y = x <;> simp [hy]
        · simp [h]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, hsmul]
    have hsum1 :
        (∑ α : K, ∑ x : Microstate E α.1,
          φ (fun β y ↦ if h : β = α then if y = h ▸ x then v α x else 0 else 0)) =
        ∑ α : K, φ (∑ x : Microstate E α.1,
          fun β y ↦ if h : β = α then if y = h ▸ x then v α x else 0 else 0) :=
      Finset.sum_congr rfl fun α _ ↦ by
        let _ : Fintype (Microstate E α.1) := Pi.instFintype
        exact (map_sum φ _ _).symm
    rw [hsum, hsum1, ← map_sum]
    congr 1
    ext α x
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single α]
    · let _ : Fintype (Microstate E α.1) := Pi.instFintype
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy.symm]
      · simp
    · intro β _ hβα
      let _ : Fintype (Microstate E β.1) := Pi.instFintype
      simp [hβα.symm]
    · simp
  map_add' d₁ d₂ := by
    refine LinearMap.ext fun v ↦ ?_
    change bracket0 K E (d₁ + d₂) v = bracket0 K E d₁ v + bracket0 K E d₂ v
    simp [bracket0_def, Finset.sum_add_distrib]
  map_smul' c d := by
    refine LinearMap.ext fun v ↦ ?_
    change bracket0 K E (c • d) v = c * bracket0 K E d v
    simp [bracket0_def, Finset.mul_sum]

private noncomputable def evalGlobalEquivDual [Finite Ω] (E : Ω → Type*)
    [∀ i, Fintype (E i)] : GlobalObservable E ≃ₗ[ℝ] Module.Dual ℝ (GlobalObservable E) := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  exact
    { toFun := fun μ ↦
        { toFun := fun f ↦ globalBracket μ f
          map_add' := fun f₁ f₂ ↦ by simp [globalBracket_def, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by simp [globalBracket_def, Finset.mul_sum, mul_left_comm] }
      invFun := fun φ x ↦ φ (fun y : GlobalMicrostate E ↦ if y = x then 1 else 0)
      left_inv := fun μ ↦ by
        ext x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [globalBracket_def, Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      right_inv := fun φ ↦ by
        refine LinearMap.ext fun f ↦ ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [globalBracket_def]
        have hsum :
            (∑ x : GlobalMicrostate E,
              φ (fun y : GlobalMicrostate E ↦ if y = x then 1 else 0) * f x) =
            ∑ x : GlobalMicrostate E,
              φ (fun y : GlobalMicrostate E ↦ if y = x then f x else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hsmul : (f x : ℝ) • (fun y : GlobalMicrostate E ↦ if y = x then (1 : ℝ) else 0) =
              fun y : GlobalMicrostate E ↦ if y = x then f x else 0 := by
            ext y; by_cases hy : y = x <;> simp [hy]
          rw [mul_comm, ← smul_eq_mul, ← map_smul, hsmul]
        rw [hsum, ← map_sum]
        congr 1; ext x
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy.symm]
        · simp
      map_add' := fun μ₁ μ₂ ↦ LinearMap.ext fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change globalBracket (μ₁ + μ₂) f = globalBracket μ₁ f + globalBracket μ₂ f
        simp [globalBracket_def, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c μ ↦ LinearMap.ext fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change globalBracket (c • μ) f = c * globalBracket μ f
        simp [globalBracket_def, Finset.mul_sum, mul_assoc] }

/-- Dual exactness $A_\Omega^* \twoheadrightarrow [A_0^*] = \ker d_0$: when `K` is
intersection-closed and all local state spaces are nonempty, a $0$-density lies in
$\ker d_0$ if and only if it is the family of marginals of some global signed measure. -/
theorem range_marginalFamilyGlobal_eq_ker_diff0 [DecidableEq Ω] [Finite Ω]
    {K : Finset (Finset Ω)} (hK : IsInterClosed K) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    LinearMap.range (marginalFamilyGlobal K E) = LinearMap.ker (diff0 K E) := by
  classical
  have hcomp :
      (eval0EquivDual K E : Potential0 K E →ₗ[ℝ] Module.Dual ℝ (Potential0 K E)).comp
          (marginalFamilyGlobal K E) =
        (zetaOmega K E).dualMap.comp (evalGlobalEquivDual E : _ →ₗ[ℝ] _) := by
    refine LinearMap.ext fun μ ↦ LinearMap.ext fun v ↦ ?_
    change bracket0 K E (marginalFamilyGlobal K E μ) v = globalBracket μ (zetaOmega K E v)
    rw [bracket0_def]
    have hsum :
        (∑ α : K, localBracket α.1 (marginalFamilyGlobal K E μ α) (v α)) =
          ∑ α : K, globalBracket μ (extendGlobal α.1 (v α)) :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [marginalFamilyGlobal_apply]; exact duality_marginalGlobal_extendGlobal α.1 μ (v α)
    rw [hsum]
    let _ := Fintype.ofFinite Ω
    let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
    simp_rw [globalBracket_def]
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, zetaOmega_apply]
    rfl
  ext dens
  rw [LinearMap.mem_ker]
  have hr : dens ∈ LinearMap.range (marginalFamilyGlobal K E) ↔
      eval0EquivDual K E dens ∈ LinearMap.range ((zetaOmega K E).dualMap) := by
    constructor
    · rintro ⟨μ, hμ⟩
      have heq := LinearMap.congr_fun hcomp μ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hμ] at heq
      exact ⟨evalGlobalEquivDual E μ, heq.symm⟩
    · rintro ⟨ψ, hψ⟩
      let μ := (evalGlobalEquivDual E).symm ψ
      have heq := LinearMap.congr_fun hcomp μ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at heq
      change (eval0EquivDual K E) ((marginalFamilyGlobal K E) μ) =
        (zetaOmega K E).dualMap ((evalGlobalEquivDual E) μ) at heq
      rw [LinearEquiv.apply_symm_apply, hψ] at heq
      exact ⟨μ, (eval0EquivDual K E).injective heq⟩
  rw [hr, LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator,
    ← range_div1_eq_ker_zetaOmega hK]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  change (∀ φ : Cochain1 K E, bracket0 K E dens (div1 K E φ) = 0) ↔ diff0 K E dens = 0
  simp_rw [bracket0_div1_eq_bracket1_diff0]
  constructor
  · intro h
    ext p x
    let φ₀ : Cochain1 K E := fun q y ↦ if hq : q = p then if y = hq ▸ x then 1 else 0 else 0
    have h0 := h φ₀
    rw [bracket1_def, Finset.sum_eq_single p] at h0
    · let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
      rw [localBracket_def] at h0; simpa [φ₀] using h0
    · intro q _ hqp
      let _ : Fintype (Microstate E q.1.2.1) := Pi.instFintype
      simp [localBracket_def, φ₀, hqp]
    · simp
  · intro hd φ
    rw [bracket1_def, hd]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    let _ : Fintype (Microstate E p.1.2.1) := Pi.instFintype
    simp [localBracket_def]

/-- The degree-$1$ divergence `div1 K E` is uniquely characterized as the dual adjoint of
`diff0 K E` with respect to `bracket0` and `bracket1`. -/
theorem div1_unique_of_bracket0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (T : Cochain1 K E →ₗ[ℝ] Potential0 K E) :
    (∀ dens φ, bracket0 K E dens (T φ) = bracket1 K E (diff0 K E dens) φ) ↔
      T = div1 K E := by
  classical
  constructor
  · intro h
    refine LinearMap.ext fun φ ↦ ?_
    ext α x
    let d₀ : Potential0 K E := fun β y ↦ if hb : β = α then if y = hb ▸ x then 1 else 0 else 0
    have hval : ∀ u : Potential0 K E, bracket0 K E d₀ u = u α x := fun u ↦ by
      rw [bracket0_def, Finset.sum_eq_single α]
      · let _ : Fintype (Microstate E α.1) := Pi.instFintype
        rw [localBracket_def]
        simp [d₀]
      · intro β _ hβα
        let _ : Fintype (Microstate E β.1) := Pi.instFintype
        simp [localBracket_def, d₀, hβα]
      · simp
    have hEq : bracket0 K E d₀ (T φ) = bracket0 K E d₀ (div1 K E φ) :=
      (h d₀ φ).trans (bracket0_div1_eq_bracket1_diff0 K E d₀ φ).symm
    rwa [hval, hval] at hEq
  · rintro rfl dens φ
    exact bracket0_div1_eq_bracket1_diff0 K E dens φ

private lemma chain1_face_zero_eq {K : Finset (Finset Ω)} (p : Chain1 K) (β : K) :
    (chain1EquivChain K p).face 0 = chain0Equiv K β ↔ p.1.2 = β := by
  constructor
  · intro h
    exact congrArg (fun d : Chain K 0 ↦ d.1 0) h
  · intro h
    refine Chain.ext fun k ↦ ?_
    fin_cases k
    exact h

private lemma chain1_face_one_eq {K : Finset (Finset Ω)} (p : Chain1 K) (β : K) :
    (chain1EquivChain K p).face 1 = chain0Equiv K β ↔ p.1.1 = β := by
  constructor
  · intro h
    exact congrArg (fun d : Chain K 0 ↦ d.1 0) h
  · intro h
    refine Chain.ext fun k ↦ ?_
    fin_cases k
    exact h

/-- The general degree-`0` simplicial codifferential `div K E 0` specializes under
`cochain1EquivCochain` and `cochain0EquivPotential0` to `div1 K E`. -/
theorem div_zero_eq_div1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : Cochain1 K E) :
    cochain0EquivPotential0 K E (div K E 0 (cochain1EquivCochain K E φ)) = div1 K E φ := by
  classical
  ext β x
  let f : Chain K 1 → Observable E ((chain0Equiv K β).1 (Fin.last 0)).1 := fun c ↦
    ∑ i : Fin 2,
      if h : c.face i = chain0Equiv K β then
        (-1 : ℝ) ^ i.1 • extend (h ▸ chain_face_last_subset c i) (cochain1EquivCochain K E φ c)
      else 0
  have hsum :
      cochain0EquivPotential0 K E (div K E 0 (cochain1EquivCochain K E φ)) β x =
        ∑ p : Chain1 K, f (chain1EquivChain K p) x := by
    rw [cochain0EquivPotential0_apply, div_apply]
    exact (Finset.sum_apply x Finset.univ f).trans
      ((Fintype.sum_equiv (chain1EquivChain K) _ (fun c ↦ f c x) (fun _ ↦ rfl)).symm)
  rw [hsum]
  change (∑ p : Chain1 K, f (chain1EquivChain K p) x) = div1In K E φ β x - div1Out K E φ β x
  rw [sum_in_filter_eq, sum_out_filter_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨⟨α, γ⟩, hγα⟩
  refine (Finset.sum_apply x Finset.univ _).trans
    ((Fin.sum_univ_two _).trans (congrArg₂ (· + ·) ?_ ?_))
  · by_cases h0 : γ = β
    · subst h0
      have hf0 : (chain1EquivChain K ⟨(α, γ), hγα⟩).face 0 = chain0Equiv K γ :=
        (chain1_face_zero_eq ⟨(α, γ), hγα⟩ γ).mpr rfl
      refine (congrFun (dite_eq_left hf0) x).trans ?_
      rw [dite_eq_left rfl]
      change (1 : ℝ) * extend Finset.Subset.rfl (φ ⟨(α, γ), hγα⟩) x = φ ⟨(α, γ), hγα⟩ x
      simp
    · have hf0 : (chain1EquivChain K ⟨(α, γ), hγα⟩).face 0 ≠ chain0Equiv K β :=
        mt (chain1_face_zero_eq ⟨(α, γ), hγα⟩ β).mp h0
      refine (congrFun (dite_eq_right hf0) x).trans ?_
      rw [dite_eq_right h0]
      rfl
  · by_cases h1 : α = β
    · subst h1
      have hf1 : (chain1EquivChain K ⟨(α, γ), hγα⟩).face 1 = chain0Equiv K α :=
        (chain1_face_one_eq ⟨(α, γ), hγα⟩ α).mpr rfl
      refine (congrFun (dite_eq_left hf1) x).trans ?_
      rw [dite_eq_left rfl]
      change ((-1 : ℝ) ^ 1) * extend hγα.subset (φ ⟨(α, γ), hγα⟩) x =
        -extend hγα.subset (φ ⟨(α, γ), hγα⟩) x
      ring
    · have hf1 : (chain1EquivChain K ⟨(α, γ), hγα⟩).face 1 ≠ chain0Equiv K β :=
        mt (chain1_face_one_eq ⟨(α, γ), hγα⟩ β).mp h1
      refine (congrFun (dite_eq_right hf1) x).trans ?_
      rw [dite_eq_right h1]
      exact neg_zero.symm

/-- `zetaOmega K E u` coincides definitionally with the global Hamiltonian `hamiltonian K E u`. -/
lemma zetaOmega_eq_hamiltonian (K : Finset (Finset Ω)) (E : Ω → Type*) (u : Potential0 K E) :
    zetaOmega K E u = hamiltonian K E u := by
  ext x
  simp

/-- Adding any divergence `div1 K E φ` to a local potential `h` leaves the global Gibbs
graphical model `gibbsDist (zetaOmega K E h)` unchanged. -/
theorem gibbsDist_zetaOmega_add_div1 [DecidableEq Ω] [Finite Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (h : Potential0 K E) (φ : Cochain1 K E) :
    gibbsDist (zetaOmega K E (h + div1 K E φ)) = gibbsDist (zetaOmega K E h) := by
  rw [map_add, zetaOmega_div1_eq_zero, add_zero]

end DegreeOneDivergenceAndConservation

end Papers.arxiv_2107_12230
