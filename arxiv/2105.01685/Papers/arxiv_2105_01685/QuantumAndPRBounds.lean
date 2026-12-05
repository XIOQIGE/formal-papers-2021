module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Morris, Lukas J. Fiderer, Ben
   Lang, Daniel Goldwater, "Witnessing Bell violations through probabilistic negativity",
   arXiv:2105.01685 (v1), https://arxiv.org/abs/2105.01685, DOI:
   https://doi.org/10.1103/PhysRevA.105.032202. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01685.PhysicalTheories

/-!
# Tsirelson's Bound, Two-Qubit Bell Saturation, and the Popescu–Rohrlich Box

Sharp CHSH Bell bounds and strict separation witnesses for quantum and no-signalling conditional
probability tables: Tsirelson's $2\sqrt{2}$ bound via sum-of-squares operator positivity, exact
saturation by a two-qubit Bell state with rank-one projective measurements, the algebraic
no-signalling bound $4$, and saturation by the Popescu–Rohrlich box, establishing the strict
hierarchy $\mathrm{Classical} \subsetneq \mathrm{Quantum} \subsetneq \mathrm{NoSignalling}$.

## Main declarations

* `Papers.arxiv_2105_01685.abs_chshScore_le_two_sqrt_two_of_isQuantumCondProb`,
  `Papers.arxiv_2105_01685.obeysBellInequality_two_sqrt_two_of_isQuantumCondProb`: Tsirelson's
  bound $\lvert S \rvert \le 2\sqrt{2}$ for every finite-dimensional quantum Born-rule model.
* `Papers.arxiv_2105_01685.exists_isQuantumCondProb_chshScore_eq_two_sqrt_two`,
  `Papers.arxiv_2105_01685.exists_isQuantumCondProb_not_isClassicalCondProb`: saturation of
  $2\sqrt{2}$ by the maximally entangled two-qubit state $\lvert \Phi^+ \rangle$ and strict
  separation $\mathrm{Classical} \subsetneq \mathrm{Quantum}$.
* `Papers.arxiv_2105_01685.abs_chshScore_le_four_of_isNoSignalling`,
  `Papers.arxiv_2105_01685.obeysBellInequality_four_of_isNoSignalling`: no-signalling CHSH
  bound $\lvert S \rvert \le 4$.
* `Papers.arxiv_2105_01685.prBox`, `Papers.arxiv_2105_01685.isNoSignalling_prBox`,
  `Papers.arxiv_2105_01685.chshScore_prBox`,
  `Papers.arxiv_2105_01685.not_isQuantumCondProb_prBox`,
  `Papers.arxiv_2105_01685.exists_isNoSignalling_not_isQuantumCondProb`: the Popescu–Rohrlich
  box achieving $S = 4$ and strict separation $\mathrm{Quantum} \subsetneq \mathrm{NoSignalling}$.

## Source correspondence

Corresponds to Section 2 of Benjamin Morris, Lukas J. Fiderer, Ben Lang, and Daniel Goldwater,
*Witnessing Bell violations through probabilistic negativity* (`arXiv:2105.01685v1`), verified
under standard Lean axioms:
* Quantum Tsirelson bound $X = 2\sqrt{2}$ and Bell-inequality violation relative to $X = 2$.
* No-signalling bound $X = 4$ and Popescu–Rohrlich saturation exceeding Tsirelson's bound
  $2\sqrt{2}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01685

open QuantumInformation ProbabilityTheory
open scoped BigOperators InnerProductSpace ComplexOrder TensorProduct

private lemma tensorProduct_map_sub_left {HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (f₁ f₂ : HA →ₗ[ℂ] HA) (g : HB →ₗ[ℂ] HB) :
    TensorProduct.map (f₁ - f₂) g = TensorProduct.map f₁ g - TensorProduct.map f₂ g :=
  TensorProduct.ext' fun x y ↦ by simp [TensorProduct.sub_tmul]

private lemma tensorProduct_map_sub_right {HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (f : HA →ₗ[ℂ] HA) (g₁ g₂ : HB →ₗ[ℂ] HB) :
    TensorProduct.map f (g₁ - g₂) = TensorProduct.map f g₁ - TensorProduct.map f g₂ :=
  TensorProduct.ext' fun x y ↦ by simp [TensorProduct.tmul_sub]

private lemma tensorProduct_map_mul {HA HB : Type*}
    [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (f₁ f₂ : HA →ₗ[ℂ] HA) (g₁ g₂ : HB →ₗ[ℂ] HB) :
    TensorProduct.map f₁ g₁ * TensorProduct.map f₂ g₂ = TensorProduct.map (f₁ * f₂) (g₁ * g₂) :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-! ### Quantum Tsirelson Bound $2\sqrt{2}$ and Strict Separation from Classical Models -/

private lemma binary_observable_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {M : Bool → (H →ₗ[ℂ] H)} (hM : IsHilbertPOVM M) :
    (M true - M false).adjoint = M true - M false := by
  rw [map_sub, (hM.isSymmetric true).adjoint_eq, (hM.isSymmetric false).adjoint_eq]

private lemma one_sub_sq_isPositive_of_isHilbertPOVM {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {M : Bool → (H →ₗ[ℂ] H)} (hM : IsHilbertPOVM M) :
    (1 - (M true - M false) * (M true - M false)).IsPositive := by
  let P := M true
  let Q := M false
  have hsum : P + Q = 1 := by simpa [P, Q, Fintype.sum_bool] using hM.sum_eq_one
  have hcomm : P * Q = Q * P := by
    have hQ : Q = 1 - P := eq_sub_of_add_eq' hsum
    rw [hQ, mul_sub, sub_mul, mul_one, one_mul]
  have hdiff :
      1 - (P - Q) * (P - Q) =
        (4 : ℂ) • ((P ∘ₗ Q ∘ₗ P.adjoint) + (Q ∘ₗ P ∘ₗ Q.adjoint)) := by
    have h1 : (1 : H →ₗ[ℂ] H) = (P + Q) * (P + Q) := by rw [hsum, one_mul]
    rw [h1, (hM.isSymmetric true).adjoint_eq, (hM.isSymmetric false).adjoint_eq]
    change (P + Q) * (P + Q) - (P - Q) * (P - Q) = (4 : ℂ) • (P * Q * P + Q * P * Q)
    have hPQ1 : P * Q * P + Q * P * Q = P * Q := by
      calc P * Q * P + Q * P * Q = P * Q * P + P * Q * Q := by rw [hcomm]
        _ = P * Q * (P + Q) := by rw [← mul_add]
        _ = P * Q := by rw [hsum, mul_one]
    have h4 : (4 : ℂ) • (P * Q) = P * Q + P * Q + (P * Q + P * Q) := by
      simp only [show (4 : ℂ) = 1 + 1 + (1 + 1) by norm_num, add_smul, one_smul]
    have hcomm' : Q * P = P * Q := hcomm.symm
    rw [hPQ1, h4]
    simp only [add_mul, mul_add, sub_mul, mul_sub, hcomm']
    abel
  rw [hdiff]
  refine LinearMap.IsPositive.smul_of_nonneg ?_ (by norm_num)
  exact ((hM.isPositive false).conj_adjoint P).add ((hM.isPositive true).conj_adjoint Q)

private lemma tsirelson_sos_identity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {A₀ A₁ B₀ B₁ : H →ₗ[ℂ] H}
    (hA₀ : A₀.adjoint = A₀) (hA₁ : A₁.adjoint = A₁)
    (hB₀ : B₀.adjoint = B₀) (hB₁ : B₁.adjoint = B₁)
    (hAB₀₀ : A₀ * B₀ = B₀ * A₀) (hAB₀₁ : A₀ * B₁ = B₁ * A₀)
    (hAB₁₀ : A₁ * B₀ = B₀ * A₁) (hAB₁₁ : A₁ * B₁ = B₁ * A₁)
    (h1A₀ : (1 - A₀ * A₀).IsPositive) (h1A₁ : (1 - A₁ * A₁).IsPositive)
    (h1B₀ : (1 - B₀ * B₀).IsPositive) (h1B₁ : (1 - B₁ * B₁).IsPositive)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) -
        (s : ℂ) • (A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁)).IsPositive := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let S₁ : H →ₗ[ℂ] H := c • (A₀ + A₁) - (s : ℂ) • B₀
  let S₂ : H →ₗ[ℂ] H := c • (-A₀ + A₁) - (s : ℂ) • B₁
  have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc_sq : c * c = ((2⁻¹ : ℝ) : ℂ) := by
    simp only [c, ← Complex.ofReal_mul]; congr 1; rw [← mul_inv, hsq2]
  have hcs : ((s * Real.sqrt 2 : ℝ) : ℂ) = c * (s : ℂ) + (s : ℂ) * c := by
    have hr : s * Real.sqrt 2 = (Real.sqrt 2)⁻¹ * s + s * (Real.sqrt 2)⁻¹ := by
      calc s * Real.sqrt 2 = s * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
            field_simp [hpos]
        _ = (Real.sqrt 2)⁻¹ * s + s * (Real.sqrt 2)⁻¹ := by rw [hsq2]; ring
    simpa [c] using congr_arg Complex.ofReal hr
  have hs_sq : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hS₁_adj : S₁.adjoint = S₁ := by
    simp only [S₁, c, map_sub, map_add, map_smulₛₗ, Complex.conj_ofReal, hA₀, hA₁, hB₀]
  have hS₂_adj : S₂.adjoint = S₂ := by
    simp only [S₂, c, map_sub, map_add, map_neg, map_smulₛₗ, Complex.conj_ofReal, hA₀, hA₁, hB₁]
  have hS₁_eq :
      S₁ * S₁ = ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀ + A₀ * A₁ + A₁ * A₀ + A₁ * A₁) + B₀ * B₀ -
        ((s * Real.sqrt 2 : ℝ) : ℂ) • (A₀ * B₀ + A₁ * B₀) := by
    have hBA : (s : ℂ) • B₀ * (c • (A₀ + A₁)) = ((s : ℂ) * c) • (A₀ * B₀ + A₁ * B₀) := by
      rw [smul_mul_smul_comm, mul_add, ← hAB₀₀, ← hAB₁₀]
    have hAB : (c • (A₀ + A₁)) * ((s : ℂ) • B₀) = (c * (s : ℂ)) • (A₀ * B₀ + A₁ * B₀) := by
      rw [smul_mul_smul_comm, add_mul]
    simp only [S₁, sub_mul, mul_sub]
    rw [hAB, hBA, smul_mul_smul_comm, hc_sq, smul_mul_smul_comm, hs_sq, one_smul]
    simp only [add_mul, mul_add, hcs, add_smul]; abel_nf
  have hS₂_eq :
      S₂ * S₂ = ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀ - A₀ * A₁ - A₁ * A₀ + A₁ * A₁) + B₁ * B₁ -
        ((s * Real.sqrt 2 : ℝ) : ℂ) • (-A₀ * B₁ + A₁ * B₁) := by
    have hBA : (s : ℂ) • B₁ * (c • (-A₀ + A₁)) = ((s : ℂ) * c) • (-A₀ * B₁ + A₁ * B₁) := by
      rw [smul_mul_smul_comm, mul_add, mul_neg, neg_mul, ← hAB₀₁, ← hAB₁₁]
    have hAB : (c • (-A₀ + A₁)) * ((s : ℂ) • B₁) = (c * (s : ℂ)) • (-A₀ * B₁ + A₁ * B₁) := by
      rw [smul_mul_smul_comm, add_mul]
    simp only [S₂, sub_mul, mul_sub]
    rw [hAB, hBA, smul_mul_smul_comm, hc_sq, smul_mul_smul_comm, hs_sq, one_smul]
    simp only [add_mul, mul_add, neg_mul, mul_neg, hcs, add_smul]; abel_nf
  have hS_sq :
      S₁ * S₁ + S₂ * S₂ = A₀ * A₀ + A₁ * A₁ + B₀ * B₀ + B₁ * B₁ -
        ((s * Real.sqrt 2 : ℝ) : ℂ) • (A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁) := by
    have hhalf (X : H →ₗ[ℂ] H) : ((2⁻¹ : ℝ) : ℂ) • X + ((2⁻¹ : ℝ) : ℂ) • X = X := by
      rw [← add_smul]; norm_num
    rw [hS₁_eq, hS₂_eq]
    have hA :
        ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀ + A₀ * A₁ + A₁ * A₀ + A₁ * A₁) +
            ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀ - A₀ * A₁ - A₁ * A₀ + A₁ * A₁) =
          A₀ * A₀ + A₁ * A₁ := by
      simp only [smul_add, smul_sub]
      calc (((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀) + ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₁) +
              ((2⁻¹ : ℝ) : ℂ) • (A₁ * A₀) + ((2⁻¹ : ℝ) : ℂ) • (A₁ * A₁)) +
            (((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀) - ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₁) -
              ((2⁻¹ : ℝ) : ℂ) • (A₁ * A₀) + ((2⁻¹ : ℝ) : ℂ) • (A₁ * A₁))
          = (((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀) + ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀)) +
              (((2⁻¹ : ℝ) : ℂ) • (A₁ * A₁) + ((2⁻¹ : ℝ) : ℂ) • (A₁ * A₁)) := by abel
        _ = A₀ * A₀ + A₁ * A₁ := by rw [hhalf, hhalf]
    have hC :
        ((s * Real.sqrt 2 : ℝ) : ℂ) • (A₀ * B₀ + A₁ * B₀) +
            ((s * Real.sqrt 2 : ℝ) : ℂ) • (-A₀ * B₁ + A₁ * B₁) =
          ((s * Real.sqrt 2 : ℝ) : ℂ) • (A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁) := by
      rw [← smul_add]; congr 1; simp only [neg_mul]; abel
    calc _ = (((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀ + A₀ * A₁ + A₁ * A₀ + A₁ * A₁) +
              ((2⁻¹ : ℝ) : ℂ) • (A₀ * A₀ - A₀ * A₁ - A₁ * A₀ + A₁ * A₁)) + B₀ * B₀ + B₁ * B₁ -
            (((s * Real.sqrt 2 : ℝ) : ℂ) • (A₀ * B₀ + A₁ * B₀) +
              ((s * Real.sqrt 2 : ℝ) : ℂ) • (-A₀ * B₁ + A₁ * B₁)) := by abel
      _ = _ := by rw [hA, hC]
  have hid :
      ((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) -
          (s : ℂ) • (A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁) =
        c • ((1 - A₀ * A₀) + (1 - A₁ * A₁) + (1 - B₀ * B₀) + (1 - B₁ * B₁) +
          (S₁ ∘ₗ S₁.adjoint) + (S₂ ∘ₗ S₂.adjoint)) := by
    have hcomp1 : S₁ ∘ₗ S₁.adjoint = S₁ * S₁ := by rw [hS₁_adj]; rfl
    have hcomp2 : S₂ ∘ₗ S₂.adjoint = S₂ * S₂ := by rw [hS₂_adj]; rfl
    have h4 : (4 : ℂ) • (1 : H →ₗ[ℂ] H) = 1 + 1 + 1 + 1 := by
      simp only [show (4 : ℂ) = 1 + 1 + (1 + 1) by norm_num, add_smul, one_smul]
      abel
    have h4c : c * 4 = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
      have h1 : (Real.sqrt 2)⁻¹ * 4 = 2 * Real.sqrt 2 := by
        rw [show (4 : ℝ) = 2 * (Real.sqrt 2 * Real.sqrt 2) by linarith [hsq2]]
        field_simp [hpos]
      simpa [c] using congr_arg Complex.ofReal h1
    have hsc : c * ((s * Real.sqrt 2 : ℝ) : ℂ) = (s : ℂ) := by
      have h1 : (Real.sqrt 2)⁻¹ * (s * Real.sqrt 2) = s := by field_simp [hpos]
      simpa [c] using congr_arg Complex.ofReal h1
    rw [hcomp1, hcomp2, add_assoc _ (S₁ * S₁) (S₂ * S₂), hS_sq]
    have hsum4 :
        (1 - A₀ * A₀) + (1 - A₁ * A₁) + (1 - B₀ * B₀) + (1 - B₁ * B₁) +
            (A₀ * A₀ + A₁ * A₁ + B₀ * B₀ + B₁ * B₁ -
              ((s * Real.sqrt 2 : ℝ) : ℂ) • (A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁)) =
          (4 : ℂ) • (1 : H →ₗ[ℂ] H) -
            ((s * Real.sqrt 2 : ℝ) : ℂ) • (A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁) := by
      rw [h4]; abel
    rw [hsum4, smul_sub, smul_smul, smul_smul, h4c, hsc]
  rw [hid]
  refine LinearMap.IsPositive.smul_of_nonneg ?_ (Complex.zero_le_real.mpr (by positivity))
  exact ((((h1A₀.add h1A₁).add h1B₀).add h1B₁).add
    (LinearMap.isPositive_self_comp_adjoint S₁)).add (LinearMap.isPositive_self_comp_adjoint S₂)

/-- Every quantum conditional probability table obeys Tsirelson's bound
$\lvert E(0,0) - E(0,1) + E(1,0) + E(1,1) \rvert \le 2\sqrt{2}$. -/
theorem abs_chshScore_le_two_sqrt_two_of_isQuantumCondProb
    {P : Fin 2 → Fin 2 → Bool → Bool → ℝ} (hP : IsQuantumCondProb P) :
    |chshScore (bellCorrelation P)| ≤ 2 * Real.sqrt 2 := by
  obtain ⟨HA, HB, _, _, _, _, _, _, MA, MB, ρ, hMA, hMB, hρ, rfl⟩ :=
    (isQuantumCondProb_iff P).mp hP
  let A : Fin 2 → (HA →ₗ[ℂ] HA) := fun xA ↦ MA xA true - MA xA false
  let B : Fin 2 → (HB →ₗ[ℂ] HB) := fun xB ↦ MB xB true - MB xB false
  let A' : Fin 2 → ((HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) :=
    fun xA ↦ TensorProduct.map (A xA) (1 : HB →ₗ[ℂ] HB)
  let B' : Fin 2 → ((HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) :=
    fun xB ↦ TensorProduct.map (1 : HA →ₗ[ℂ] HA) (B xB)
  have hid : (1 : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) =
      TensorProduct.map (1 : HA →ₗ[ℂ] HA) (1 : HB →ₗ[ℂ] HB) := TensorProduct.ext' fun _ _ ↦ rfl
  have h1A (xA : Fin 2) : (1 - A' xA * A' xA).IsPositive := by
    rw [hid]
    simp only [A', tensorProduct_map_mul, one_mul, ← tensorProduct_map_sub_left]
    exact isPositive_tensorProduct_map (one_sub_sq_isPositive_of_isHilbertPOVM (hMA xA))
      LinearMap.isPositive_one
  have h1B (xB : Fin 2) : (1 - B' xB * B' xB).IsPositive := by
    rw [hid]
    simp only [B', tensorProduct_map_mul, one_mul, ← tensorProduct_map_sub_right]
    exact isPositive_tensorProduct_map LinearMap.isPositive_one
      (one_sub_sq_isPositive_of_isHilbertPOVM (hMB xB))
  have hE (xA xB : Fin 2) :
      bellCorrelation (quantumBornProb MA MB ρ) xA xB =
        (LinearMap.trace ℂ (HA ⊗[ℂ] HB) ((A' xA * B' xB) * ρ)).re := by
    rw [bellCorrelation_eq]
    have hAB : A' xA * B' xB = TensorProduct.map (A xA) (B xB) := by
      simp only [A', B', tensorProduct_map_mul, mul_one, one_mul]
    rw [hAB]
    simp only [quantumBornProb_apply, A, B, tensorProduct_map_sub_left,
      tensorProduct_map_sub_right, sub_mul, map_sub, Complex.sub_re]
    ring
  let C := A' 0 * B' 0 - A' 0 * B' 1 + A' 1 * B' 0 + A' 1 * B' 1
  have hscore :
      chshScore (bellCorrelation (quantumBornProb MA MB ρ)) =
        (LinearMap.trace ℂ (HA ⊗[ℂ] HB) (C * ρ)).re := by
    rw [chshScore_def, hE 0 0, hE 0 1, hE 1 0, hE 1 1]
    simp only [C, add_mul, sub_mul, map_add, map_sub, Complex.add_re, Complex.sub_re]
  have hsgn {s : ℝ} (hs : s = 1 ∨ s = -1) :
      s * chshScore (bellCorrelation (quantumBornProb MA MB ρ)) ≤ 2 * Real.sqrt 2 := by
    have hpos := tsirelson_sos_identity
      (by rw [TensorProduct.adjoint_map, binary_observable_isSelfAdjoint (hMA 0),
        LinearMap.adjoint_one])
      (by rw [TensorProduct.adjoint_map, binary_observable_isSelfAdjoint (hMA 1),
        LinearMap.adjoint_one])
      (by rw [TensorProduct.adjoint_map, LinearMap.adjoint_one,
        binary_observable_isSelfAdjoint (hMB 0)])
      (by rw [TensorProduct.adjoint_map, LinearMap.adjoint_one,
        binary_observable_isSelfAdjoint (hMB 1)])
      (by simp only [A', B', tensorProduct_map_mul, mul_one, one_mul])
      (by simp only [A', B', tensorProduct_map_mul, mul_one, one_mul])
      (by simp only [A', B', tensorProduct_map_mul, mul_one, one_mul])
      (by simp only [A', B', tensorProduct_map_mul, mul_one, one_mul])
      (h1A 0) (h1A 1) (h1B 0) (h1B 1) hs
    have htr := re_trace_mul_nonneg_of_isPositive hpos hρ.isPositive
    have heval :
        (LinearMap.trace ℂ (HA ⊗[ℂ] HB)
          ((((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : (HA ⊗[ℂ] HB) →ₗ[ℂ] (HA ⊗[ℂ] HB)) -
            (s : ℂ) • C) * ρ)).re =
          2 * Real.sqrt 2 - s * chshScore (bellCorrelation (quantumBornProb MA MB ρ)) := by
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_sub, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hρ.trace_eq_one, mul_one, Complex.sub_re,
        Complex.ofReal_re, Complex.re_ofReal_mul, hscore]
    linarith
  exact abs_le.mpr ⟨by linarith [hsgn (Or.inr rfl)], by linarith [hsgn (Or.inl rfl)]⟩

/-- Every quantum conditional probability table obeys the Bell inequality with bound $2\sqrt{2}$.
-/
theorem obeysBellInequality_two_sqrt_two_of_isQuantumCondProb
    {P : Fin 2 → Fin 2 → Bool → Bool → ℝ} (hP : IsQuantumCondProb P) :
    ObeysBellInequality P (2 * Real.sqrt 2) :=
  (obeysBellInequality_iff P (2 * Real.sqrt 2)).mpr
    ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
      abs_chshScore_le_two_sqrt_two_of_isQuantumCondProb hP⟩

private noncomputable def mkBinaryPOVM (x y : ℝ) :
    Bool → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  | true =>
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    (InnerProductSpace.rankOne ℂ ((x : ℂ) • e 0 + (y : ℂ) • e 1)
      ((x : ℂ) • e 0 + (y : ℂ) • e 1) :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  | false =>
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    (InnerProductSpace.rankOne ℂ ((-y : ℂ) • e 0 + (x : ℂ) • e 1)
      ((-y : ℂ) • e 0 + (x : ℂ) • e 1) :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))

private lemma inner_linComb_basisFun_zero (x y : ℝ) :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ⟪(x : ℂ) • e 0 + (y : ℂ) • e 1, e 0⟫_ℂ = (x : ℂ) := by
  intro e
  rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    orthonormal_iff_ite.mp e.orthonormal 0 0, orthonormal_iff_ite.mp e.orthonormal 1 0]
  simp

private lemma inner_linComb_basisFun_one (x y : ℝ) :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ⟪(x : ℂ) • e 0 + (y : ℂ) • e 1, e 1⟫_ℂ = (y : ℂ) := by
  intro e
  rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    orthonormal_iff_ite.mp e.orthonormal 0 1, orthonormal_iff_ite.mp e.orthonormal 1 1]
  simp

private lemma isHilbertPOVM_mkBinaryPOVM {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    IsHilbertPOVM (mkBinaryPOVM x y) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let u := (x : ℂ) • e 0 + (y : ℂ) • e 1
  let w := (-y : ℂ) • e 0 + (x : ℂ) • e 1
  have hu0 : ⟪u, e 0⟫_ℂ = (x : ℂ) := inner_linComb_basisFun_zero x y
  have hu1 : ⟪u, e 1⟫_ℂ = (y : ℂ) := inner_linComb_basisFun_one x y
  have hw0 : ⟪w, e 0⟫_ℂ = -(y : ℂ) := by
    have h0 := inner_linComb_basisFun_zero (-y) x
    dsimp only [w]
    rw [Complex.ofReal_neg] at h0
    exact h0
  have hw1 : ⟪w, e 1⟫_ℂ = (x : ℂ) := by
    have h1 := inner_linComb_basisFun_one (-y) x
    dsimp only [w]
    rw [Complex.ofReal_neg] at h1
    exact h1
  rw [isHilbertPOVM_iff]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b <;> exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self _)
  · rw [Fintype.sum_bool]
    apply e.toBasis.ext; intro i
    fin_cases i
    · change (InnerProductSpace.rankOne ℂ u u (e 0)) + (InnerProductSpace.rankOne ℂ w w (e 0)) =
        e 0
      simp only [InnerProductSpace.rankOne_apply, hu0, hw0]
      ext j
      simp only [u, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j
      · simp only [Fin.isValue, EuclideanSpace.basisFun_apply, Fin.zero_eta, PiLp.single_eq_same,
          mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero,
          mul_neg, neg_mul, neg_neg, e]
        have hxy' : x * x + y * y = 1 := by linarith
        exact_mod_cast hxy'
      · simp [e, EuclideanSpace.basisFun_apply]; ring
    · change (InnerProductSpace.rankOne ℂ u u (e 1)) + (InnerProductSpace.rankOne ℂ w w (e 1)) =
        e 1
      simp only [InnerProductSpace.rankOne_apply, hu1, hw1]
      ext j
      simp only [u, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j
      · simp [e, EuclideanSpace.basisFun_apply]; ring
      · simp only [Fin.isValue, EuclideanSpace.basisFun_apply, Fin.mk_one, ne_eq, one_ne_zero,
          not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, PiLp.single_eq_same, mul_one,
          zero_add, e]
        have hxy' : y * y + x * x = 1 := by linarith
        exact_mod_cast hxy'

private noncomputable def bellStatePhi :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e 0 ⊗ₜ[ℂ] e 0 + e 1 ⊗ₜ[ℂ] e 1)

private noncomputable def bellStateRho :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  InnerProductSpace.rankOne ℂ bellStatePhi bellStatePhi

private lemma isDensityOperator_bellStateRho : IsDensityOperator bellStateRho := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hin : ⟪bellStatePhi, bellStatePhi⟫_ℂ = 1 := by
    dsimp only [bellStatePhi]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_add_left, inner_add_right, inner_add_right]
    simp only [TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_one, mul_zero,
      add_zero, zero_add]
    norm_num [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm : ‖bellStatePhi‖ = 1 := by
    have h1 : (((‖bellStatePhi‖ ^ 2 : ℝ) : ℂ)).re = (1 : ℂ).re := by
      have hsq : (((‖bellStatePhi‖ ^ 2 : ℝ) : ℂ)) = ⟪bellStatePhi, bellStatePhi⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hsq, hin]
    rw [Complex.ofReal_re, Complex.one_re] at h1
    nlinarith [norm_nonneg bellStatePhi]
  exact isDensityOperator_rankOne hnorm

private lemma bellState_correlation
    {MA MB : Fin 2 → Bool → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))}
    {xA xB : Fin 2} {uA vA uB vB : ℝ}
    (hA : MA xA = mkBinaryPOVM uA vA) (hB : MB xB = mkBinaryPOVM uB vB) :
    bellCorrelation (quantumBornProb MA MB bellStateRho) xA xB =
      (uA ^ 2 - vA ^ 2) * (uB ^ 2 - vB ^ 2) + (2 * uA * vA) * (2 * uB * vB) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hobs (x y : ℝ) :
      let O := mkBinaryPOVM x y true - mkBinaryPOVM x y false
      O (e 0) = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) • e 0 + ((2 * x * y : ℝ) : ℂ) • e 1 ∧
      O (e 1) = ((2 * x * y : ℝ) : ℂ) • e 0 - ((x ^ 2 - y ^ 2 : ℝ) : ℂ) • e 1 := by
    intro O
    let u := (x : ℂ) • e 0 + (y : ℂ) • e 1
    let w := (-y : ℂ) • e 0 + (x : ℂ) • e 1
    have hu0 : ⟪u, e 0⟫_ℂ = (x : ℂ) := inner_linComb_basisFun_zero x y
    have hu1 : ⟪u, e 1⟫_ℂ = (y : ℂ) := inner_linComb_basisFun_one x y
    have hw0 : ⟪w, e 0⟫_ℂ = -(y : ℂ) := by
      have h0 := inner_linComb_basisFun_zero (-y) x
      dsimp only [w]
      rw [Complex.ofReal_neg] at h0
      exact h0
    have hw1 : ⟪w, e 1⟫_ℂ = (x : ℂ) := by
      have h1 := inner_linComb_basisFun_one (-y) x
      dsimp only [w]
      rw [Complex.ofReal_neg] at h1
      exact h1
    constructor
    · change (InnerProductSpace.rankOne ℂ u u (e 0)) - (InnerProductSpace.rankOne ℂ w w (e 0)) =
        ((x ^ 2 - y ^ 2 : ℝ) : ℂ) • e 0 + ((2 * x * y : ℝ) : ℂ) • e 1
      simp only [InnerProductSpace.rankOne_apply, hu0, hw0]
      ext j
      simp only [u, w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j <;> (simp [e, EuclideanSpace.basisFun_apply]; ring)
    · change (InnerProductSpace.rankOne ℂ u u (e 1)) - (InnerProductSpace.rankOne ℂ w w (e 1)) =
        ((2 * x * y : ℝ) : ℂ) • e 0 - ((x ^ 2 - y ^ 2 : ℝ) : ℂ) • e 1
      simp only [InnerProductSpace.rankOne_apply, hu1, hw1]
      ext j
      simp only [u, w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j <;> (simp [e, EuclideanSpace.basisFun_apply]; ring)
  let OA := mkBinaryPOVM uA vA true - mkBinaryPOVM uA vA false
  let OB := mkBinaryPOVM uB vB true - mkBinaryPOVM uB vB false
  have hE :
      bellCorrelation (quantumBornProb MA MB bellStateRho) xA xB =
        (⟪bellStatePhi, TensorProduct.map OA OB bellStatePhi⟫_ℂ).re := by
    rw [bellCorrelation_eq]
    simp only [quantumBornProb_apply, hA, hB]
    have hlin :
        LinearMap.trace ℂ _ (TensorProduct.map (mkBinaryPOVM uA vA true)
            (mkBinaryPOVM uB vB true) * bellStateRho) -
          LinearMap.trace ℂ _ (TensorProduct.map (mkBinaryPOVM uA vA true)
            (mkBinaryPOVM uB vB false) * bellStateRho) -
          LinearMap.trace ℂ _ (TensorProduct.map (mkBinaryPOVM uA vA false)
            (mkBinaryPOVM uB vB true) * bellStateRho) +
          LinearMap.trace ℂ _ (TensorProduct.map (mkBinaryPOVM uA vA false)
            (mkBinaryPOVM uB vB false) * bellStateRho) =
          LinearMap.trace ℂ _ (TensorProduct.map OA OB * bellStateRho) := by
      simp only [OA, OB, tensorProduct_map_sub_left, tensorProduct_map_sub_right, sub_mul, map_sub]
      ring
    have hre := congr_arg Complex.re hlin
    simp only [Complex.add_re, Complex.sub_re] at hre
    rw [hre, bellStateRho, trace_mul_rankOne_self]
  have hinner :
      ⟪e 0 ⊗ₜ[ℂ] e 0 + e 1 ⊗ₜ[ℂ] e 1,
          (OA (e 0)) ⊗ₜ[ℂ] (OB (e 0)) + (OA (e 1)) ⊗ₜ[ℂ] (OB (e 1))⟫_ℂ =
        ((2 * ((uA ^ 2 - vA ^ 2) * (uB ^ 2 - vB ^ 2) + (2 * uA * vA) * (2 * uB * vB)) : ℝ) :
          ℂ) := by
    rw [(hobs uA vA).1, (hobs uA vA).2, (hobs uB vB).1, (hobs uB vB).2]
    simp only [inner_add_left, inner_add_right, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, inner_sub_right, inner_smul_right, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp e.orthonormal]
    simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
    push_cast; ring
  have hΦ_apply :
      TensorProduct.map OA OB bellStatePhi =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ((OA (e 0)) ⊗ₜ[ℂ] (OB (e 0)) + (OA (e 1)) ⊗ₜ[ℂ] (OB (e 1))) := by
    dsimp only [e]
    simp only [bellStatePhi, map_smul, map_add, TensorProduct.map_tmul]
  rw [hE, hΦ_apply, inner_smul_right]
  conv_lhs => rw [bellStatePhi]
  rw [inner_smul_left, Complex.conj_ofReal]
  change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ⟪e 0 ⊗ₜ[ℂ] e 0 + e 1 ⊗ₜ[ℂ] e 1,
        (OA (e 0)) ⊗ₜ[ℂ] (OB (e 0)) + (OA (e 1)) ⊗ₜ[ℂ] (OB (e 1))⟫_ℂ)).re = _
  rw [hinner]
  have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [← mul_assoc, hhalf, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- There exists a quantum conditional probability table achieving Tsirelson's bound $2\sqrt{2}$.
-/
theorem exists_isQuantumCondProb_chshScore_eq_two_sqrt_two :
    ∃ P : Fin 2 → Fin 2 → Bool → Bool → ℝ,
      IsQuantumCondProb P ∧ chshScore (bellCorrelation P) = 2 * Real.sqrt 2 := by
  let H := EuclideanSpace ℂ (Fin 2)
  let r := (Real.sqrt 2)⁻¹
  have hr_sq : r ^ 2 = 2⁻¹ := by simp [r, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr_lt_one : r < 1 :=
    inv_lt_one_of_one_lt₀ (by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  let a := Real.sqrt ((1 + r) / 2)
  let b := Real.sqrt ((1 - r) / 2)
  have ha_sq : a ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have hab_diff : a ^ 2 - b ^ 2 = r := by linarith
  have hab_prod : 2 * a * b = r := by
    have hsq : (2 * a * b) ^ 2 = r ^ 2 := by
      calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        _ = 4 * ((1 + r) / 2) * ((1 - r) / 2) := by rw [ha_sq, hb_sq]
        _ = 1 - r ^ 2 := by ring
        _ = r ^ 2 := by rw [hr_sq]; norm_num
    nlinarith [show (0 : ℝ) ≤ 2 * a * b by positivity, show (0 : ℝ) ≤ r by positivity]
  let MA : Fin 2 → Bool → (H →ₗ[ℂ] H) :=
    fun xA ↦ if xA = 0 then mkBinaryPOVM 1 0 else mkBinaryPOVM r r
  let MB : Fin 2 → Bool → (H →ₗ[ℂ] H) :=
    fun xB ↦ if xB = 0 then mkBinaryPOVM a b else mkBinaryPOVM b a
  have hMA : ∀ xA, IsHilbertPOVM (MA xA) := fun xA ↦ by
    fin_cases xA <;> exact isHilbertPOVM_mkBinaryPOVM (by linarith [hr_sq])
  have hMB : ∀ xB, IsHilbertPOVM (MB xB) := fun xB ↦ by
    fin_cases xB <;> exact isHilbertPOVM_mkBinaryPOVM (by linarith [ha_sq, hb_sq])
  have hMA0 : MA 0 = mkBinaryPOVM 1 0 := by simp [MA]
  have hMA1 : MA 1 = mkBinaryPOVM r r := by simp [MA]
  have hMB0 : MB 0 = mkBinaryPOVM a b := by simp [MB]
  have hMB1 : MB 1 = mkBinaryPOVM b a := by simp [MB]
  refine ⟨quantumBornProb MA MB bellStateRho,
    (isQuantumCondProb_iff _).mpr ⟨H, H, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, MA, MB, bellStateRho, hMA, hMB,
      isDensityOperator_bellStateRho, rfl⟩, ?_⟩
  rw [chshScore_def]
  have h00 : bellCorrelation (quantumBornProb MA MB bellStateRho) 0 0 = r := by
    rw [bellState_correlation hMA0 hMB0, hab_diff]; ring
  have h01 : bellCorrelation (quantumBornProb MA MB bellStateRho) 0 1 = -r := by
    rw [bellState_correlation hMA0 hMB1]; linarith [hab_diff]
  have h10 : bellCorrelation (quantumBornProb MA MB bellStateRho) 1 0 = r := by
    rw [bellState_correlation hMA1 hMB0, sub_self, zero_mul, zero_add,
      show 2 * r * r * (2 * a * b) = (2 * r * r) * (2 * a * b) by ring,
      show 2 * r * r = 1 by linarith [hr_sq], one_mul, hab_prod]
  have h11 : bellCorrelation (quantumBornProb MA MB bellStateRho) 1 1 = r := by
    rw [bellState_correlation hMA1 hMB1, sub_self, zero_mul, zero_add,
      show 2 * r * r * (2 * b * a) = (2 * r * r) * (2 * a * b) by ring,
      show 2 * r * r = 1 by linarith [hr_sq], one_mul, hab_prod]
  rw [h00, h01, h10, h11]
  have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc r - -r + r + r = 4 * (Real.sqrt 2)⁻¹ := by simp only [r]; ring
    _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hsq]; ring
    _ = 2 * Real.sqrt 2 := by field_simp [hpos]

/-- Strict separation $\mathrm{Classical} \subsetneq \mathrm{Quantum}$: there exists a quantum
conditional probability table that is not classical. -/
theorem exists_isQuantumCondProb_not_isClassicalCondProb :
    ∃ P : Fin 2 → Fin 2 → Bool → Bool → ℝ,
      IsQuantumCondProb P ∧ ¬ IsClassicalCondProb P := by
  obtain ⟨P, hQ, hscore⟩ := exists_isQuantumCondProb_chshScore_eq_two_sqrt_two
  refine ⟨P, hQ, fun hC ↦ ?_⟩
  have hle := abs_chshScore_le_two_of_isClassicalCondProb hC
  rw [hscore] at hle
  have h1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_of_nonneg (by positivity)] at hle
  linarith

/-! ### No-Signalling Bound $4$ and the Popescu–Rohrlich Box -/

/-- Every no-signalling conditional probability table obeys the algebraic Bell bound
$\lvert E(0,0) - E(0,1) + E(1,0) + E(1,1) \rvert \le 4$. -/
theorem abs_chshScore_le_four_of_isNoSignalling {P : Fin 2 → Fin 2 → Bool → Bool → ℝ}
    (hP : IsNoSignalling P) : |chshScore (bellCorrelation P)| ≤ 4 :=
  abs_chshScore_le_four_of_isCondProbDist hP.isCondProbDist

/-- Every no-signalling conditional probability table obeys the Bell inequality with bound $4$. -/
theorem obeysBellInequality_four_of_isNoSignalling {P : Fin 2 → Fin 2 → Bool → Bool → ℝ}
    (hP : IsNoSignalling P) : ObeysBellInequality P 4 :=
  (obeysBellInequality_iff P 4).mpr ⟨by norm_num, abs_chshScore_le_four_of_isNoSignalling hP⟩

/-- The Popescu–Rohrlich (PR) box adapted to $E(0,0) - E(0,1) + E(1,0) + E(1,1) = 4$: outcomes
are uniform anti-correlated for $(x_A, x_B) = (0, 1)$ and uniform correlated otherwise. -/
noncomputable def prBox (xA xB : Fin 2) (yA yB : Bool) : ℝ :=
  if xA = 0 ∧ xB = 1 then
    if yA ≠ yB then (1 / 2 : ℝ) else 0
  else
    if yA = yB then (1 / 2 : ℝ) else 0

/-- Definitional unfolding of `prBox`. -/
lemma prBox_def (xA xB : Fin 2) (yA yB : Bool) :
    prBox xA xB yA yB =
      if xA = 0 ∧ xB = 1 then
        if yA ≠ yB then (1 / 2 : ℝ) else 0
      else
        if yA = yB then (1 / 2 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `prBox`. -/
@[simp]
lemma prBox_apply (xA xB : Fin 2) (yA yB : Bool) :
    prBox xA xB yA yB =
      if xA = 0 ∧ xB = 1 then
        if yA ≠ yB then (1 / 2 : ℝ) else 0
      else
        if yA = yB then (1 / 2 : ℝ) else 0 := by rfl

/-- The PR box satisfies the no-signalling principle. -/
theorem isNoSignalling_prBox : IsNoSignalling prBox := by
  rw [isNoSignalling_iff, isCondProbDist_iff]
  refine ⟨⟨fun xA xB yA yB ↦ ?_, fun xA xB ↦ ?_⟩,
    fun xA xB₁ xB₂ yA ↦ ?_, fun xA₁ xA₂ xB yB ↦ ?_⟩
  · fin_cases xA <;> fin_cases xB <;> cases yA <;> cases yB <;> norm_num [prBox_apply]
  · fin_cases xA <;> fin_cases xB <;> norm_num [Fintype.sum_bool, prBox_apply]
  · fin_cases xA <;> fin_cases xB₁ <;> fin_cases xB₂ <;> cases yA <;> simp [prBox_apply]
  · fin_cases xA₁ <;> fin_cases xA₂ <;> fin_cases xB <;> cases yB <;> simp [prBox_apply]

/-- The PR box saturates the no-signalling CHSH bound with score $4$. -/
theorem chshScore_prBox : chshScore (bellCorrelation prBox) = 4 := by
  rw [chshScore_def]
  have h00 : bellCorrelation prBox 0 0 = 1 := by
    rw [bellCorrelation_eq]; simp [prBox_apply]; norm_num
  have h01 : bellCorrelation prBox 0 1 = -1 := by
    rw [bellCorrelation_eq]; simp [prBox_apply]; norm_num
  have h10 : bellCorrelation prBox 1 0 = 1 := by
    rw [bellCorrelation_eq]; simp [prBox_apply]; norm_num
  have h11 : bellCorrelation prBox 1 1 = 1 := by
    rw [bellCorrelation_eq]; simp [prBox_apply]; norm_num
  rw [h00, h01, h10, h11]; norm_num

/-- The PR box cannot be realized by any quantum model. -/
theorem not_isQuantumCondProb_prBox : ¬ IsQuantumCondProb prBox := by
  intro hQ
  have hle := abs_chshScore_le_two_sqrt_two_of_isQuantumCondProb hQ
  rw [chshScore_prBox] at hle
  have h4 : (4 : ℝ) ≤ 2 * Real.sqrt 2 := (abs_le.mp hle).2
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Strict separation $\mathrm{Quantum} \subsetneq \mathrm{NoSignalling}$: there exists a
no-signalling conditional probability table that is not quantum. -/
theorem exists_isNoSignalling_not_isQuantumCondProb :
    ∃ P : Fin 2 → Fin 2 → Bool → Bool → ℝ,
      IsNoSignalling P ∧ ¬ IsQuantumCondProb P :=
  ⟨prBox, isNoSignalling_prBox, not_isQuantumCondProb_prBox⟩

end Papers.arxiv_2105_01685
