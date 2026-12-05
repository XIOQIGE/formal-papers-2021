module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.ParisiMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parisi Calculus: Partial Derivatives of the Parisi Functional

Differentiability and partial derivative identities for the Parisi potentials `\phi^T_k`,
`\phi^T_0`, and the Parisi functional `P^T(\boldsymbol{m})` with respect to the parameters
`m_j > 0`, expressing `\partial_j P^T(\boldsymbol{m})` in terms of the step-wise relative
entropies `H(G^T_{j+1} | G^T_j \otimes \mu^{(T_j)})`.

## Main declarations

- `parisiPhiDeriv`: recursive formula for `\partial_{m_j} \phi^T_l`.
- `hasDerivAt_parisiPhi_update`: partial derivative of `\phi^T_l` in `m_j`.
- `hasDerivAt_parisiPhiZero_update`: partial derivative of `\phi^T_0` in `m_j`.
- `hasDerivAt_parisiFunctional_update`, `hasDerivAt_normalizedParisiFunctional_update`:
  partial derivatives `\partial_j P^T(\boldsymbol{m})`.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 4: partial derivative formula `\label{derivative}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ProbabilityTheory ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 4. Partial derivatives of `parisiPhi`, `parisiPhiZero`, and `parisiFunctional` -/

private theorem update_pos {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (j : Fin n) (u : ℝ)
    (hu : 0 < u) : ∀ i, 0 < Function.update m j u i := fun i ↦ by
  by_cases hi : i = j <;> simp [hi, hm i, hu]

private theorem inv_le_two_mul_of_mem_Ioo {a u : ℝ} (ha : 0 < a)
    (hu : u ∈ Set.Ioo (a / 2) (2 * a)) : u⁻¹ ≤ 2 * a⁻¹ := by
  rw [show (2 : ℝ) * a⁻¹ = (a / 2)⁻¹ by ring]; exact inv_anti₀ (by linarith) hu.1.le

private theorem fin_eq_of_step {n : ℕ} (f : Fin (n + 1) → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hstep : ∀ k : Fin n, a ≤ k.1 → k.1 < b → f k.castSucc = f k.succ) :
    f ⟨a, by omega⟩ = f ⟨b, by omega⟩ := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (ih (by omega) fun k' h1 h2 ↦ hstep k' h1 (by omega)).trans
      (hstep ⟨b, by omega⟩ hab (by simp))

section Derivatives

section DerivBase

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

private def parisiPhiDerivDown (m : Fin n → ℝ) (j : Fin n) (φ : (PSet n → S) →ᵇ ℝ) :
    ℕ → (PSet n → S) → ℝ
  | 0, _ => 0
  | r + 1, x =>
    if hk : n - (r + 1) < n then
      let k : Fin n := ⟨n - (r + 1), hk⟩
      if j.1 < k.1 then 0
      else if k = j then
        ((m j) ^ 2)⁻¹ * ∫ y : levelSet T j → S,
          (m j * (parisiPhi μ T m φ j.succ (patchCoord (levelSet T j) x y) -
            parisiPhi μ T m φ j.castSucc x)) *
          Real.exp (m j * (parisiPhi μ T m φ j.succ (patchCoord (levelSet T j) x y) -
            parisiPhi μ T m φ j.castSucc x))
          ∂(marginal (productPSet μ) (levelSet T j) : Measure (levelSet T j → S))
      else
        ∫ y : levelSet T k → S,
          parisiPhiDerivDown m j φ r (patchCoord (levelSet T k) x y) *
          Real.exp (m k * (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
            parisiPhi μ T m φ k.castSucc x))
          ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))
    else 0

/-- Partial derivative `\partial_{m_j} \phi^T_l` with respect to the `j`-th Parisi parameter. -/
def parisiPhiDeriv (m : Fin n → ℝ) (j : Fin n) (φ : (PSet n → S) →ᵇ ℝ) (l : Fin (n + 1))
    (x : PSet n → S) : ℝ :=
  parisiPhiDerivDown μ T m j φ (n - l.1) x

theorem parisiPhiDeriv_last (m : Fin n → ℝ) (j : Fin n) (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    parisiPhiDeriv μ T m j φ (Fin.last n) x = 0 := by simp [parisiPhiDeriv, parisiPhiDerivDown]

theorem parisiPhiDeriv_of_lt (m : Fin n → ℝ) (j : Fin n) (φ : (PSet n → S) →ᵇ ℝ)
    {l : Fin (n + 1)} (hl : j.1 < l.1) (x : PSet n → S) :
    parisiPhiDeriv μ T m j φ l x = 0 := by
  by_cases hln : l.1 = n
  · rw [(Fin.ext (by simp [hln]) : l = Fin.last n), parisiPhiDeriv_last]
  · let k : Fin n := ⟨l.1, lt_of_le_of_ne (Nat.le_of_lt_succ l.isLt) hln⟩
    have hsub : n - l.1 = (n - k.succ.1) + 1 := by simp [k]; omega
    have hk2 : n - (n - k.succ.1 + 1) < n := by simp [k]; omega
    have hlt : j.1 < (⟨n - (n - k.succ.1 + 1), hk2⟩ : Fin n).1 := by simp [k] at hl ⊢; omega
    rw [parisiPhiDeriv, hsub, parisiPhiDerivDown]; simp only [hk2, ↓reduceDIte, hlt, ↓reduceIte]

theorem parisiPhiDeriv_castSucc_self (m : Fin n → ℝ) (j : Fin n) (φ : (PSet n → S) →ᵇ ℝ)
    (x : PSet n → S) :
    parisiPhiDeriv μ T m j φ j.castSucc x =
      ((m j) ^ 2)⁻¹ * ∫ y : levelSet T j → S,
        (m j * (parisiPhi μ T m φ j.succ (patchCoord (levelSet T j) x y) -
          parisiPhi μ T m φ j.castSucc x)) *
        Real.exp (m j * (parisiPhi μ T m φ j.succ (patchCoord (levelSet T j) x y) -
          parisiPhi μ T m φ j.castSucc x))
        ∂(marginal (productPSet μ) (levelSet T j) : Measure (levelSet T j → S)) := by
  have hsub : n - j.castSucc.1 = (n - j.succ.1) + 1 := by simp; omega
  have hk2 : n - (n - j.succ.1 + 1) < n := by simp; omega
  have hnot : ¬ j.1 < (⟨n - (n - j.succ.1 + 1), hk2⟩ : Fin n).1 := by simp; omega
  rw [parisiPhiDeriv, hsub, parisiPhiDerivDown]; simp only [hk2, ↓reduceDIte, hnot, ↓reduceIte]
  generalize hj' : (⟨n - (n - j.succ.1 + 1), hk2⟩ : Fin n) = j'
  obtain rfl : j' = j := by rw [← hj']; exact Fin.ext (by simp; omega)
  simp only [↓reduceIte]

theorem parisiPhiDeriv_castSucc_of_lt (m : Fin n → ℝ) {j k : Fin n} (hkj : k < j)
    (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    parisiPhiDeriv μ T m j φ k.castSucc x =
      ∫ y : levelSet T k → S,
        parisiPhiDeriv μ T m j φ k.succ (patchCoord (levelSet T k) x y) *
        Real.exp (m k * (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
          parisiPhi μ T m φ k.castSucc x))
        ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)) := by
  have hsub : n - k.castSucc.1 = (n - k.succ.1) + 1 := by simp; omega
  have hk2 : n - (n - k.succ.1 + 1) < n := by simp; omega
  have hnot : ¬ j.1 < (⟨n - (n - k.succ.1 + 1), hk2⟩ : Fin n).1 := by
    have : k.1 < j.1 := hkj; simp; omega
  rw [parisiPhiDeriv, hsub, parisiPhiDerivDown]; simp only [hk2, ↓reduceDIte, hnot, ↓reduceIte]
  generalize hk' : (⟨n - (n - k.succ.1 + 1), hk2⟩ : Fin n) = k'
  obtain rfl : k' = k := by rw [← hk']; exact Fin.ext (by simp; omega)
  simp only [hkj.ne, ↓reduceIte]; rfl

theorem parisiPhi_update_of_lt (m : Fin n → ℝ) (j : Fin n) (t : ℝ) (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ (r : ℕ) (l : Fin (n + 1)), n - l.1 = r → j.1 < l.1 → ∀ x : PSet n → S,
      parisiPhi μ T (Function.update m j t) φ l x = parisiPhi μ T m φ l x
  | 0, l, hl, _, x => by
    have hle : l = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega); subst hle
    simp [parisiPhi_last]
  | r + 1, l, hl, hjl, x => by
    have hln : l.1 < n := by omega
    let k : Fin n := ⟨l.1, hln⟩; have hk : k.castSucc = l := Fin.ext rfl
    rw [← hk, parisiPhi_castSucc, parisiPhi_castSucc, Function.update_of_ne (Fin.ne_of_gt hjl)]
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [parisiPhi_update_of_lt m j t φ r k.succ (by simp [k]; omega) (by simp [k]; omega)]

private def gibbsPrefixDensityReal (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1))
    (x : PSet n → S) : ℝ :=
  ∏ i : Fin n, if i.1 < k.1 then
    Real.exp (m i * (parisiPhi μ T m φ i.succ x - parisiPhi μ T m φ i.castSucc x)) else 1

private theorem gibbsPrefixDensityReal_zero (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (x : PSet n → S) : gibbsPrefixDensityReal μ T m φ 0 x = 1 := by simp [gibbsPrefixDensityReal]

private theorem gibbsPrefixDensityReal_succ (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n)
    (x : PSet n → S) :
    gibbsPrefixDensityReal μ T m φ k.succ x =
      gibbsPrefixDensityReal μ T m φ k.castSucc x * Real.exp (m k *
        (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)) := by
  simpa only [gibbsPrefixDensityReal, Fin.val_castSucc] using prod_lt_succ
    (fun i ↦ Real.exp (m i * (parisiPhi μ T m φ i.succ x - parisiPhi μ T m φ i.castSucc x))) k

private theorem gibbsPrefixDensityReal_succ_patchCoord (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin n) (x : PSet n → S) (y : levelSet T k → S) :
    gibbsPrefixDensityReal μ T m φ k.succ (patchCoord (levelSet T k) x y) =
      gibbsPrefixDensityReal μ T m φ k.castSucc x * Real.exp (m k *
        (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
          parisiPhi μ T m φ k.castSucc x)) := by
  have hdisj := disjoint_prefixPSet_levelSet T k
  have h1 : gibbsPrefixDensityReal μ T m φ k.castSucc (patchCoord (levelSet T k) x y) =
      gibbsPrefixDensityReal μ T m φ k.castSucc x := Finset.prod_congr rfl fun i _ ↦ by
    split_ifs with hi
    · have his : i.succ ≤ k.castSucc :=
        Fin.le_def.2 (by simpa [Fin.val_succ, Fin.val_castSucc] using hi)
      rw [parisiPhi_eq_of_coordProj μ T m φ i.succ (coordProj_patchCoord_of_disjoint
          (Disjoint.mono_left (prefixPSet_mono T his) hdisj) x y),
        parisiPhi_eq_of_coordProj μ T m φ i.castSucc (coordProj_patchCoord_of_disjoint
          (Disjoint.mono_left (prefixPSet_mono T ((Fin.castSucc_le_succ i).trans his)) hdisj) x y)]
    · rfl
  rw [gibbsPrefixDensityReal_succ, h1, parisiPhi_eq_of_coordProj μ T m φ k.castSucc
    (coordProj_patchCoord_of_disjoint hdisj x y)]

private theorem integral_gibbsPrefixDensityReal_mul_succ (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) {h : (PSet n → S) → ℝ}
    (hint : Integrable (fun x ↦ gibbsPrefixDensityReal μ T m φ k.succ x * h x)
      (productPSet μ : Measure (PSet n → S))) :
    ∫ x, gibbsPrefixDensityReal μ T m φ k.succ x * h x ∂(productPSet μ : Measure (PSet n → S)) =
      ∫ x, gibbsPrefixDensityReal μ T m φ k.castSucc x *
        ∫ y : levelSet T k → S, h (patchCoord (levelSet T k) x y) *
          Real.exp (m k * (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
            parisiPhi μ T m φ k.castSucc x))
        ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))
        ∂(productPSet μ : Measure (PSet n → S)) := by
  rw [integral_productPSet_eq_patchCoord μ (levelSet T k) hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [show (fun y : levelSet T k → S ↦ gibbsPrefixDensityReal μ T m φ k.succ
        (patchCoord (levelSet T k) x y) * h (patchCoord (levelSet T k) x y)) =
      fun y ↦ gibbsPrefixDensityReal μ T m φ k.castSucc x *
        (h (patchCoord (levelSet T k) x y) * Real.exp (m k *
          (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
            parisiPhi μ T m φ k.castSucc x))) from
      funext fun y ↦ by rw [gibbsPrefixDensityReal_succ_patchCoord]; ring,
    integral_const_mul]

private theorem gibbsPrefixDensityReal_pos (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) (x : PSet n → S) : 0 < gibbsPrefixDensityReal μ T m φ k x :=
  Finset.prod_pos fun _ _ ↦ by split_ifs; exacts [Real.exp_pos _, one_pos]

private theorem ennreal_ofReal_gibbsPrefixDensityReal (m : Fin n → ℝ) (φ : (PSet n → S) →ᵇ ℝ)
    (k : Fin (n + 1)) (x : PSet n → S) :
    ENNReal.ofReal (gibbsPrefixDensityReal μ T m φ k x) = gibbsPrefixDensity μ T m φ k x := by
  rw [gibbsPrefixDensityReal, gibbsPrefixDensity_def,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by split_ifs <;> positivity)]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs; exacts [(gibbsStepDensity_def ..).symm,
    ENNReal.ofReal_one]

end DerivBase

section DerivProps

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)

private theorem abs_integral_mul_exp_sub_le {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x : PSet n → S) (g : (levelSet T k → S) → ℝ)
    (hg : Continuous g) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ y, |g y| ≤ B) :
    |∫ y, g y * Real.exp (m k * (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
      parisiPhi μ T m φ k.castSucc x))
      ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))| ≤ B := by
  let μk : Measure (levelSet T k → S) := (marginal (productPSet μ) (levelSet T k) : Measure _)
  let E (y : levelSet T k → S) := Real.exp (m k *
    (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) - parisiPhi μ T m φ k.castSucc x))
  have hE_cont : Continuous E := Real.continuous_exp.comp (continuous_const.mul
    (((continuous_parisiPhi μ T hm φ k.succ).comp
      (continuous_patchCoord_snd (levelSet T k) x)).sub continuous_const))
  have hgE_int : Integrable (fun y ↦ g y * E y) μk := Integrable.of_bound
    (hg.mul hE_cont).aestronglyMeasurable (B * Real.exp (m k * (2 * ‖φ‖)))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hB y) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_sub_parisiPhi_le μ T hm φ k _ x)) (hm k).le))
        (Real.exp_pos _).le hB0)
  calc |∫ y, g y * E y ∂μk|
      = ‖∫ y, g y * E y ∂μk‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖g y * E y‖ ∂μk := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * E y ∂μk := integral_mono hgE_int.norm
        ((integrable_exp_parisiPhi_sub μ T hm φ k x).const_mul B) fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_right (hB y) (Real.exp_pos _).le
    _ = B := by rw [integral_const_mul, integral_exp_parisiPhi_sub_eq_one μ T hm φ k x, mul_one]

private theorem continuous_integral_mul_exp_sub {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (g : (PSet n → S) → (levelSet T k → S) → ℝ)
    (hg_x : ∀ x, Continuous (g x)) (hg_y : ∀ y, Continuous (fun x ↦ g x y))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x y, |g x y| ≤ B) :
    Continuous (fun x ↦ ∫ y, g x y * Real.exp (m k *
      (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
        parisiPhi μ T m φ k.castSucc x))
      ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))) :=
  continuous_of_dominated (bound := fun _ ↦ B * Real.exp (m k * (2 * ‖φ‖)))
    (fun x ↦ ((hg_x x).mul (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_parisiPhi μ T hm φ k.succ).comp
        (continuous_patchCoord_snd (levelSet T k) x)).sub continuous_const)))).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hB x y) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_sub_parisiPhi_le μ T hm φ k _ x)) (hm k).le))
        (Real.exp_pos _).le hB0)
    (integrable_const _) (Filter.Eventually.of_forall fun y ↦ (hg_y y).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_parisiPhi μ T hm φ k.succ).comp
          (continuous_patchCoord_fst (levelSet T k) y)).sub
          (continuous_parisiPhi μ T hm φ k.castSucc)))))

private theorem hasDerivAt_inv_mul_log_integral_exp {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {s : Set ℝ} (hs : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {w : ℝ → ℝ} {w' : ℝ} (hw : HasDerivAt w w' t) (hwt : 0 < w t) (g g' : ℝ → α → ℝ)
    (hF_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun y ↦ Real.exp (g u y)) ρ)
    (hFt_int : Integrable (fun y ↦ Real.exp (g t y)) ρ)
    (hF't_meas : AEStronglyMeasurable (fun y ↦ g' t y * Real.exp (g t y)) ρ) (C : ℝ)
    (hbound : ∀ y, ∀ u ∈ s, ‖g' u y * Real.exp (g u y)‖ ≤ C)
    (hderiv : ∀ y, ∀ u ∈ s, HasDerivAt (fun v ↦ g v y) (g' u y) u)
    (hpos : 0 < ∫ y, Real.exp (g t y) ∂ρ) :
    Integrable (fun y ↦ g' t y * Real.exp (g t y)) ρ ∧
    HasDerivAt (fun u ↦ (w u)⁻¹ * Real.log (∫ y, Real.exp (g u y) ∂ρ))
      (-w' * ((w t) ^ 2)⁻¹ * Real.log (∫ y, Real.exp (g t y) ∂ρ) +
        (w t)⁻¹ * (∫ y, Real.exp (g t y) ∂ρ)⁻¹ * ∫ y, g' t y * Real.exp (g t y) ∂ρ) t := by
  have hZ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (s := s)
    (F := fun u y ↦ Real.exp (g u y)) (F' := fun u y ↦ g' u y * Real.exp (g u y))
    (bound := fun _ ↦ C) (hs.mem_nhds ht) hF_meas hFt_int hF't_meas
    (Filter.Eventually.of_forall hbound) (integrable_const _)
    (Filter.Eventually.of_forall fun y u hu ↦ by
      simpa [mul_comm] using (hderiv y u hu).exp)
  refine ⟨hZ.1, ?_⟩
  convert (hw.inv hwt.ne').mul (hZ.2.log hpos.ne') using 1
  simp only [div_eq_mul_inv, Pi.inv_apply]; ring

private theorem parisiPhiDeriv_self_props (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) :
    ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
      (∀ x : PSet n → S, |parisiPhiDeriv μ T m k φ k.castSucc x| ≤ 2 * (m k)⁻¹ * ‖φ‖) ∧
      Continuous (parisiPhiDeriv μ T m k φ k.castSucc) ∧
      (∀ t ∈ Set.Ioo (m k / 2) (2 * m k), ∀ x : PSet n → S,
        HasDerivAt (fun u ↦ parisiPhi μ T (Function.update m k u) φ k.castSucc x)
          (parisiPhiDeriv μ T (Function.update m k t) k φ k.castSucc x) t) := by
  let μk : Measure (levelSet T k → S) := (marginal (productPSet μ) (levelSet T k) : Measure _)
  have hbound (m' : Fin n → ℝ) (hm' : ∀ i, 0 < m' i) (x : PSet n → S) :
      |parisiPhiDeriv μ T m' k φ k.castSucc x| ≤ 2 * (m' k)⁻¹ * ‖φ‖ := by
    rw [parisiPhiDeriv_castSucc_self, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg (m' k)))]
    have hle := abs_integral_mul_exp_sub_le μ T hm' φ k x
      (fun y ↦ m' k * (parisiPhi μ T m' φ k.succ (patchCoord (levelSet T k) x y) -
        parisiPhi μ T m' φ k.castSucc x))
      (continuous_const.mul (((continuous_parisiPhi μ T hm' φ k.succ).comp
        (continuous_patchCoord_snd (levelSet T k) x)).sub continuous_const))
      (m' k * (2 * ‖φ‖)) (mul_nonneg (hm' k).le (mul_nonneg (by norm_num) (norm_nonneg _)))
      (fun y ↦ by
        rw [abs_mul, abs_of_pos (hm' k)]
        exact mul_le_mul_of_nonneg_left (abs_sub_parisiPhi_le μ T hm' φ k _ x) (hm' k).le)
    refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (sq_nonneg (m' k)))).trans_eq ?_
    have hmk0 : m' k ≠ 0 := (hm' k).ne'; field_simp
  intro m hm; refine ⟨hbound m hm, ?_, ?_⟩
  · rw [show parisiPhiDeriv μ T m k φ k.castSucc = fun x ↦ ((m k) ^ 2)⁻¹ *
        ∫ y : levelSet T k → S, (m k * (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
          parisiPhi μ T m φ k.castSucc x)) * Real.exp (m k * (parisiPhi μ T m φ k.succ
            (patchCoord (levelSet T k) x y) - parisiPhi μ T m φ k.castSucc x)) ∂μk from
      funext (parisiPhiDeriv_castSucc_self μ T m k φ)]
    refine continuous_const.mul (continuous_integral_mul_exp_sub μ T hm φ k
      (fun x y ↦ m k * (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
        parisiPhi μ T m φ k.castSucc x))
      (fun x ↦ continuous_const.mul (((continuous_parisiPhi μ T hm φ k.succ).comp
        (continuous_patchCoord_snd (levelSet T k) x)).sub continuous_const))
      (fun y ↦ continuous_const.mul (((continuous_parisiPhi μ T hm φ k.succ).comp
        (continuous_patchCoord_fst (levelSet T k) y)).sub
        (continuous_parisiPhi μ T hm φ k.castSucc)))
      (m k * (2 * ‖φ‖)) (mul_nonneg (hm k).le (mul_nonneg (by norm_num) (norm_nonneg _)))
      (fun x y ↦ by
        rw [abs_mul, abs_of_pos (hm k)]
        exact mul_le_mul_of_nonneg_left (abs_sub_parisiPhi_le μ T hm φ k _ x) (hm k).le))
  · intro t ht x; have ht_pos : 0 < t := by linarith [hm k, ht.1]
    let m' := Function.update m k t; have hm' := update_pos hm k t ht_pos
    let ψ (y : levelSet T k → S) := parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y)
    have hψ_cont : Continuous ψ :=
      (continuous_parisiPhi μ T hm φ k.succ).comp (continuous_patchCoord_snd (levelSet T k) x)
    have hm'u (u : ℝ) (y : levelSet T k → S) :
        parisiPhi μ T (Function.update m k u) φ k.succ (patchCoord (levelSet T k) x y) = ψ y :=
      parisiPhi_update_of_lt μ T m k u φ (n - k.succ.1) k.succ rfl (by simp) _
    have hZt_pos : 0 < ∫ y, Real.exp (t * ψ y) ∂μk := integral_exp_parisiPhi_pos μ T hm φ k t x
    obtain ⟨hint_F', hderiv⟩ := hasDerivAt_inv_mul_log_integral_exp μk isOpen_Ioo ht
      (hasDerivAt_id' t) ht_pos (fun u y ↦ u * ψ y) (fun _ y ↦ ψ y)
      (Filter.Eventually.of_forall fun _ ↦
        (Real.continuous_exp.comp (continuous_const.mul hψ_cont)).aestronglyMeasurable)
      (integrable_exp_parisiPhi μ T hm φ k t x)
      (hψ_cont.mul (Real.continuous_exp.comp (continuous_const.mul hψ_cont))).aestronglyMeasurable
      (‖φ‖ * Real.exp (2 * m k * ‖φ‖))
      (fun y u hu ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |ψ y| ≤ ‖φ‖ := abs_parisiPhi_le μ T hm φ k.succ _
        exact mul_le_mul h1 (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans h1) (by linarith [hm k, hu.1] : 0 < u).le).trans
          (mul_le_mul_of_nonneg_right hu.2.le (norm_nonneg _))))
          (Real.exp_pos _).le (norm_nonneg _))
      (fun y u _ ↦ by simpa using (hasDerivAt_id' u).mul_const (ψ y)) hZt_pos
    rw [show (fun u ↦ parisiPhi μ T (Function.update m k u) φ k.castSucc x) =
        fun u ↦ u⁻¹ * Real.log (∫ y, Real.exp (u * ψ y) ∂μk) from funext fun u ↦ by
      rw [parisiPhi_castSucc, Function.update_self]; congr 2
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hm'u u y])]
    convert hderiv using 1; rw [parisiPhiDeriv_castSucc_self, Function.update_self]
    let φc := parisiPhi μ T m' φ k.castSucc x; let Zt := ∫ y, Real.exp (t * ψ y) ∂μk
    have hlog_eq : Real.log Zt = t * φc := by
      dsimp [Zt, φc, m']; rw [parisiPhi_castSucc, Function.update_self,
        show (∫ y, Real.exp (t * parisiPhi μ T (Function.update m k t) φ k.succ
          (patchCoord (levelSet T k) x y)) ∂μk) = Zt from
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hm'u t y]),
        ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
    have hZ_eq : Zt = Real.exp (t * φc) := by rw [← hlog_eq, Real.exp_log hZt_pos]
    have hψ_eq : (fun y ↦ Real.exp (t * (ψ y - φc))) = fun y ↦
        Real.exp (m' k * (parisiPhi μ T m' φ k.succ (patchCoord (levelSet T k) x y) -
          parisiPhi μ T m' φ k.castSucc x)) :=
      funext fun y ↦ by dsimp [m', φc]; rw [Function.update_self, hm'u t y]
    have hLHS_int : (∫ y, (t * (parisiPhi μ T (Function.update m k t) φ k.succ
        (patchCoord (levelSet T k) x y) - parisiPhi μ T (Function.update m k t) φ k.castSucc x)) *
        Real.exp (t * (parisiPhi μ T (Function.update m k t) φ k.succ
          (patchCoord (levelSet T k) x y) - parisiPhi μ T (Function.update m k t) φ k.castSucc x))
        ∂(marginal (productPSet μ) (levelSet T k) : Measure _)) =
        ∫ y, ((t * Zt⁻¹) * (ψ y * Real.exp (t * ψ y)) -
          (t * φc) * Real.exp (t * (ψ y - φc))) ∂μk :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [φc, m']
        rw [hm'u t y, show Real.exp (t * (ψ y - parisiPhi μ T (Function.update m k t) φ k.castSucc
            x)) = Real.exp (t * ψ y) * Zt⁻¹ by rw [mul_sub, Real.exp_sub, hZ_eq, div_eq_mul_inv]]
        ring)
    rw [hLHS_int, integral_sub (hint_F'.const_mul (t * Zt⁻¹)) (by
        simpa only [congr_fun hψ_eq] using
          (integrable_exp_parisiPhi_sub μ T hm' φ k x).const_mul (t * φc)),
      integral_const_mul, integral_const_mul,
      show ∫ y, Real.exp (t * (ψ y - φc)) ∂μk = 1 from by
        rw [hψ_eq]; exact integral_exp_parisiPhi_sub_eq_one μ T hm' φ k x,
      mul_one, show (∫ y, Real.exp (t * ψ y) ∂μk) = Zt from rfl, hlog_eq]
    have ht0 : t ≠ 0 := ht_pos.ne'; have hZt0 : Zt ≠ 0 := hZt_pos.ne'; field_simp; ring

private theorem parisiPhiDeriv_all_props (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ (r : ℕ) (l : Fin (n + 1)), n - l.1 = r →
      (∀ (m : Fin n → ℝ), (∀ i, 0 < m i) → ∀ (j : Fin n),
        (∀ x : PSet n → S, |parisiPhiDeriv μ T m j φ l x| ≤ 2 * (m j)⁻¹ * ‖φ‖) ∧
        Continuous (parisiPhiDeriv μ T m j φ l) ∧
        (∀ t ∈ Set.Ioo (m j / 2) (2 * m j), ∀ x : PSet n → S,
          HasDerivAt (fun u ↦ parisiPhi μ T (Function.update m j u) φ l x)
            (parisiPhiDeriv μ T (Function.update m j t) j φ l x) t))
  | 0, l, hl => fun m hm j ↦ by
    have hle : l = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega); subst hle
    refine ⟨fun x ↦ by
      rw [parisiPhiDeriv_last, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 (hm j).le)) (norm_nonneg _),
      (continuous_const (y := (0 : ℝ))).congr fun x ↦ (parisiPhiDeriv_last μ T m j φ x).symm,
      fun t _ x ↦ ?_⟩
    rw [show (fun u ↦ parisiPhi μ T (Function.update m j u) φ (Fin.last n) x) = fun _ ↦ φ x from
      funext fun u ↦ parisiPhi_last _ _ _ _ _, parisiPhiDeriv_last]; exact hasDerivAt_const t _
  | r + 1, l, hl => fun m hm j ↦ by
    have hln : l.1 < n := by omega
    let k : Fin n := ⟨l.1, hln⟩; have hk : k.castSucc = l := Fin.ext rfl
    have ih := parisiPhiDeriv_all_props φ r k.succ (by simp [k]; omega)
    by_cases hjk : j.1 < k.1
    · have hjl : j.1 < l.1 := hk ▸ hjk
      refine ⟨fun x ↦ by
        rw [parisiPhiDeriv_of_lt μ T m j φ hjl, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 (hm j).le)) (norm_nonneg _),
        (continuous_const (y := (0 : ℝ))).congr fun x ↦
          (parisiPhiDeriv_of_lt μ T m j φ hjl x).symm, fun t _ x ↦ ?_⟩
      rw [show (fun u ↦ parisiPhi μ T (Function.update m j u) φ l x) =
            fun _ ↦ parisiPhi μ T m φ l x from
          funext fun u ↦ parisiPhi_update_of_lt μ T m j u φ (r + 1) l hl hjl x,
        parisiPhiDeriv_of_lt μ T (Function.update m j t) j φ hjl]; exact hasDerivAt_const t _
    · rw [← hk]; by_cases hkj : k = j
      · subst hkj; exact parisiPhiDeriv_self_props μ T φ k m hm
      · have hkj_lt : k < j := lt_of_le_of_ne (not_lt.1 hjk) hkj
        let μk : Measure (levelSet T k → S) := (marginal (productPSet μ) (levelSet T k) : Measure _)
        have hB0 : 0 ≤ 2 * (m j)⁻¹ * ‖φ‖ :=
          mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 (hm j).le)) (norm_nonneg _)
        refine ⟨fun x ↦ ?_, ?_, fun t ht x ↦ ?_⟩
        · rw [parisiPhiDeriv_castSucc_of_lt μ T m hkj_lt]
          exact abs_integral_mul_exp_sub_le μ T hm φ k x
            (fun y ↦ parisiPhiDeriv μ T m j φ k.succ (patchCoord (levelSet T k) x y))
            ((ih m hm j).2.1.comp (continuous_patchCoord_snd (levelSet T k) x))
            (2 * (m j)⁻¹ * ‖φ‖) hB0 fun y ↦ (ih m hm j).1 _
        · rw [show parisiPhiDeriv μ T m j φ k.castSucc = fun x ↦ ∫ y : levelSet T k → S,
              parisiPhiDeriv μ T m j φ k.succ (patchCoord (levelSet T k) x y) *
              Real.exp (m k * (parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y) -
                parisiPhi μ T m φ k.castSucc x)) ∂μk from
            funext (parisiPhiDeriv_castSucc_of_lt μ T m hkj_lt φ)]
          exact continuous_integral_mul_exp_sub μ T hm φ k
            (fun x y ↦ parisiPhiDeriv μ T m j φ k.succ (patchCoord (levelSet T k) x y))
            (fun x ↦ (ih m hm j).2.1.comp (continuous_patchCoord_snd (levelSet T k) x))
            (fun y ↦ (ih m hm j).2.1.comp (continuous_patchCoord_fst (levelSet T k) y))
            (2 * (m j)⁻¹ * ‖φ‖) hB0 fun x y ↦ (ih m hm j).1 _
        · let m' := Function.update m j t
          have hm' := update_pos hm j t (by linarith [hm j, ht.1])
          let g (u : ℝ) (y : levelSet T k → S) := m k *
            parisiPhi μ T (Function.update m j u) φ k.succ (patchCoord (levelSet T k) x y)
          let g' (u : ℝ) (y : levelSet T k → S) := m k *
            parisiPhiDeriv μ T (Function.update m j u) j φ k.succ (patchCoord (levelSet T k) x y)
          have hF_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun y ↦ Real.exp (g u y)) μk := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
            have hm_u := update_pos hm j u (by linarith [hm j, hu.1])
            exact (Real.continuous_exp.comp (continuous_const.mul ((continuous_parisiPhi μ T hm_u φ
              k.succ).comp (continuous_patchCoord_snd (levelSet T k) x)))).aestronglyMeasurable
          have hF't_meas : AEStronglyMeasurable (fun y ↦ g' t y * Real.exp (g t y)) μk :=
            ((continuous_const.mul ((ih m' hm' j).2.1.comp (continuous_patchCoord_snd
              (levelSet T k) x))).mul (Real.continuous_exp.comp (continuous_const.mul
                ((continuous_parisiPhi μ T hm' φ k.succ).comp
                  (continuous_patchCoord_snd (levelSet T k) x))))).aestronglyMeasurable
          have hZt_pos : 0 < ∫ y, Real.exp (g t y) ∂μk :=
            integral_exp_parisiPhi_pos μ T hm' φ k (m k) x
          obtain ⟨_, hderiv⟩ := hasDerivAt_inv_mul_log_integral_exp μk isOpen_Ioo ht
            (hasDerivAt_const t (m k)) (hm k) g g' hF_meas
            (integrable_exp_parisiPhi μ T hm' φ k (m k) x) hF't_meas
            (m k * (4 * (m j)⁻¹ * ‖φ‖) * Real.exp (m k * ‖φ‖))
            (fun y u hu ↦ by
              have hm_u := update_pos hm j u (by linarith [hm j, hu.1])
              have h1 := (ih (Function.update m j u) hm_u j).1 (patchCoord (levelSet T k) x y)
              rw [Function.update_self] at h1
              have h_inv : 2 * u⁻¹ ≤ 4 * (m j)⁻¹ := by
                linarith [inv_le_two_mul_of_mem_Ioo (hm j) hu]
              have hD_bd : |parisiPhiDeriv μ T (Function.update m j u) j φ k.succ
                  (patchCoord (levelSet T k) x y)| ≤ 4 * (m j)⁻¹ * ‖φ‖ :=
                h1.trans (mul_le_mul_of_nonneg_right h_inv (norm_nonneg _))
              simp only [g', g, Real.norm_eq_abs, abs_mul, abs_of_pos (hm k),
                abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hD_bd (hm k).le)
                (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                  ((le_abs_self _).trans (abs_parisiPhi_le μ T hm_u φ k.succ _)) (hm k).le))
                (Real.exp_pos _).le (mul_nonneg (hm k).le (mul_nonneg (mul_nonneg (by norm_num)
                  (inv_nonneg.2 (hm j).le)) (norm_nonneg _))))
            (fun y u hu ↦ ((ih m hm j).2.2 u hu (patchCoord (levelSet T k) x y)).const_mul (m k))
            hZt_pos
          rw [show (fun u ↦ parisiPhi μ T (Function.update m j u) φ k.castSucc x) =
              fun u ↦ (m k)⁻¹ * Real.log (∫ y, Real.exp (g u y) ∂μk) from funext fun u ↦ by
            rw [parisiPhi_castSucc, Function.update_of_ne hkj_lt.ne]]
          convert hderiv using 1; rw [parisiPhiDeriv_castSucc_of_lt μ T m' hkj_lt φ x]
          dsimp only [m']; rw [Function.update_of_ne hkj_lt.ne]; let Zt := ∫ y, Real.exp (g t y) ∂μk
          have hZ_eq : Zt = Real.exp (m k * parisiPhi μ T m' φ k.castSucc x) := by
            dsimp [Zt, m']; rw [parisiPhi_castSucc, Function.update_of_ne hkj_lt.ne, ← mul_assoc,
              mul_inv_cancel₀ (hm k).ne', one_mul, Real.exp_log hZt_pos]
          have hsplit : (fun y ↦ parisiPhiDeriv μ T m' j φ k.succ (patchCoord (levelSet T k) x y) *
              Real.exp (m k * (parisiPhi μ T m' φ k.succ (patchCoord (levelSet T k) x y) -
                parisiPhi μ T m' φ k.castSucc x))) = fun y ↦ ((m k)⁻¹ * Zt⁻¹) * (g' t y *
              Real.exp (g t y)) := by
            ext y; dsimp [g', g]; rw [mul_sub, Real.exp_sub, hZ_eq, div_eq_mul_inv]
            dsimp [m']; have hmk0 : m k ≠ 0 := (hm k).ne'; field_simp
          rw [hsplit, integral_const_mul]; ring

theorem hasDerivAt_parisiPhi_update {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (j : Fin n)
    (φ : (PSet n → S) →ᵇ ℝ) (l : Fin (n + 1)) (x : PSet n → S) :
    HasDerivAt (fun t ↦ parisiPhi μ T (Function.update m j t) φ l x)
      (parisiPhiDeriv μ T m j φ l x) (m j) := by
  have h := (parisiPhiDeriv_all_props μ T φ (n - l.1) l rfl m hm j).2.2 (m j)
    ⟨by linarith [hm j], by linarith [hm j]⟩ x
  rwa [Function.update_eq_self] at h

private theorem continuous_gibbsPrefixDensityReal {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1)) : Continuous (gibbsPrefixDensityReal μ T m φ k) :=
  continuous_finsetProd _ fun i _ ↦ by
    split_ifs; exacts [continuous_exp_parisiPhi_sub μ T hm φ i, continuous_const]

private theorem abs_gibbsPrefixDensityReal_le {m : Fin n → ℝ} (hm : ∀ j, 0 < m j)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1)) (x : PSet n → S) :
    |gibbsPrefixDensityReal μ T m φ k x| ≤ Real.exp (∑ i : Fin n, m i * (2 * ‖φ‖)) := by
  rw [abs_of_pos (gibbsPrefixDensityReal_pos μ T m φ k x), gibbsPrefixDensityReal,
    show (∏ i : Fin n, if i.1 < k.1 then Real.exp (m i * (parisiPhi μ T m φ i.succ x -
      parisiPhi μ T m φ i.castSucc x)) else 1) = Real.exp (∑ i : Fin n, if i.1 < k.1 then
      m i * (parisiPhi μ T m φ i.succ x - parisiPhi μ T m φ i.castSucc x) else 0) from by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp]
  refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ ↦ ?_); split_ifs
  · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_sub_parisiPhi_le μ T hm φ i x x))
      (hm i).le
  · exact mul_nonneg (hm i).le (mul_nonneg (by norm_num) (norm_nonneg _))

private theorem integral_parisiPhiDeriv_zero {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (j : Fin n)
    (φ : (PSet n → S) →ᵇ ℝ) :
    ∫ x, parisiPhiDeriv μ T m j φ 0 x ∂(productPSet μ : Measure (PSet n → S)) =
      ((m j) ^ 2)⁻¹ * (stepKL μ T m hm φ j).toReal := by
  let P : Measure (PSet n → S) := (productPSet μ : Measure _)
  let Cρ := Real.exp (∑ i : Fin n, m i * (2 * ‖φ‖))
  have hint_D (l : Fin (n + 1)) : Integrable (fun x ↦
      gibbsPrefixDensityReal μ T m φ l x * parisiPhiDeriv μ T m j φ l x) P :=
    Integrable.of_bound ((continuous_gibbsPrefixDensityReal μ T hm φ l).mul
      (parisiPhiDeriv_all_props μ T φ (n - l.1) l rfl m hm j).2.1).aestronglyMeasurable
      (Cρ * (2 * (m j)⁻¹ * ‖φ‖)) (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul (abs_gibbsPrefixDensityReal_le μ T hm φ l x)
          ((parisiPhiDeriv_all_props μ T φ (n - l.1) l rfl m hm j).1 x) (abs_nonneg _)
          (Real.exp_pos _).le)
  have hj_eq : ∫ x, parisiPhiDeriv μ T m j φ 0 x ∂P =
      ∫ x, gibbsPrefixDensityReal μ T m φ j.castSucc x *
        parisiPhiDeriv μ T m j φ j.castSucc x ∂P := by
    have hstep := fin_eq_of_step (fun l ↦ ∫ x, gibbsPrefixDensityReal μ T m φ l x *
        parisiPhiDeriv μ T m j φ l x ∂P) (Nat.zero_le j.1) j.isLt.le fun k _ hkj ↦ by
      rw [integral_gibbsPrefixDensityReal_mul_succ μ T m φ k (hint_D k.succ)]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [parisiPhiDeriv_castSucc_of_lt μ T m hkj φ x])).symm
    rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from Fin.ext rfl,
      show (⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = j.castSucc from Fin.ext rfl] at hstep
    simpa only [gibbsPrefixDensityReal_zero, one_mul] using hstep
  let g (x : PSet n → S) := m j * (parisiPhi μ T m φ j.succ x - parisiPhi μ T m φ j.castSucc x)
  have hg_cont : Continuous g := continuous_const.mul
    ((continuous_parisiPhi μ T hm φ j.succ).sub (continuous_parisiPhi μ T hm φ j.castSucc))
  have hint_g (l : Fin (n + 1)) :
      Integrable (fun x ↦ gibbsPrefixDensityReal μ T m φ l x * g x) P :=
    Integrable.of_bound
      ((continuous_gibbsPrefixDensityReal μ T hm φ l).mul hg_cont).aestronglyMeasurable
      (Cρ * (m j * (2 * ‖φ‖))) (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (abs_gibbsPrefixDensityReal_le μ T hm φ l x)
          (by dsimp [g]; rw [abs_mul, abs_of_pos (hm j)]
              exact mul_le_mul_of_nonneg_left (abs_sub_parisiPhi_le μ T hm φ j x x) (hm j).le)
          (abs_nonneg _) (Real.exp_pos _).le)
  have hj_step :
      ∫ x, gibbsPrefixDensityReal μ T m φ j.castSucc x * parisiPhiDeriv μ T m j φ j.castSucc x ∂P =
        ((m j) ^ 2)⁻¹ * ∫ x, gibbsPrefixDensityReal μ T m φ j.succ x * g x ∂P := by
    rw [integral_gibbsPrefixDensityReal_mul_succ μ T m φ j (hint_g j.succ), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    have hcongr : (∫ y : levelSet T j → S, g (patchCoord (levelSet T j) x y) *
        Real.exp (m j * (parisiPhi μ T m φ j.succ (patchCoord (levelSet T j) x y) -
          parisiPhi μ T m φ j.castSucc x)) ∂(marginal (productPSet μ) (levelSet T j) : Measure _)) =
        (m j) ^ 2 * parisiPhiDeriv μ T m j φ j.castSucc x := by
      rw [parisiPhiDeriv_castSucc_self, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hm j).ne'),
        one_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp [g]
      rw [parisiPhi_eq_of_coordProj μ T m φ j.castSucc
        (coordProj_patchCoord_of_disjoint (disjoint_prefixPSet_levelSet T j) x y)]
    rw [hcongr]; have hmj0 : m j ≠ 0 := (hm j).ne'; field_simp
  have hlast : ∫ x, gibbsPrefixDensityReal μ T m φ j.succ x * g x ∂P =
      ∫ x, gibbsPrefixDensityReal μ T m φ (Fin.last n) x * g x ∂P := by
    have hstep := fin_eq_of_step (fun l ↦ ∫ x, gibbsPrefixDensityReal μ T m φ l x * g x ∂P)
      (Nat.le_of_lt_succ j.succ.isLt) (le_refl n) fun k hjk _ ↦ by
        rw [integral_gibbsPrefixDensityReal_mul_succ μ T m φ k (hint_g k.succ)]
        refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).symm
        have hdisj_s := disjoint_prefixPSet_levelSet_of_le T hjk
        have hg_y (y : levelSet T k → S) : g (patchCoord (levelSet T k) x y) = g x := by
          dsimp [g]; rw [parisiPhi_eq_of_coordProj μ T m φ j.succ
              (coordProj_patchCoord_of_disjoint hdisj_s x y),
            parisiPhi_eq_of_coordProj μ T m φ j.castSucc (coordProj_patchCoord_of_disjoint
              (Disjoint.mono_left (prefixPSet_mono T (Fin.castSucc_le_succ j)) hdisj_s) x y)]
        simp_rw [hg_y, integral_const_mul, integral_exp_parisiPhi_sub_eq_one μ T hm φ k x, mul_one]
    rwa [show (⟨j.succ.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ j.succ.isLt)⟩ : Fin (n + 1)) =
        j.succ from Fin.ext rfl,
      show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl] at hstep
  have hgibbs_int : ∫ x, gibbsPrefixDensityReal μ T m φ (Fin.last n) x * g x ∂P =
      ∫ x, g x ∂(gibbsMeasure μ T m hm φ : Measure (PSet n → S)) := by
    rw [toMeasure_gibbsMeasure, gibbsRawMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (f := gibbsDensity μ T m φ)
        (by rw [show gibbsDensity μ T m φ = gibbsPrefixDensity μ T m φ (Fin.last n) from
              funext fun x ↦ (gibbsPrefixDensity_last μ T m φ x).symm]
            exact measurable_gibbsPrefixDensity μ T hm φ _)
        (Filter.Eventually.of_forall fun x ↦ by rw [gibbsDensity_def]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [smul_eq_mul, ← gibbsPrefixDensity_last, ← ennreal_ofReal_gibbsPrefixDensityReal,
      ENNReal.toReal_ofReal (gibbsPrefixDensityReal_pos μ T m φ (Fin.last n) x).le]
  rw [hj_eq, hj_step, hlast, hgibbs_int, toReal_stepKL, integral_const_mul]

theorem hasDerivAt_parisiPhiZero_update {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (j : Fin n)
    (φ : (PSet n → S) →ᵇ ℝ) :
    HasDerivAt (fun t ↦ parisiPhiZero μ T (Function.update m j t) φ)
      (((m j) ^ 2)⁻¹ * (stepKL μ T m hm φ j).toReal) (m j) := by
  simp_rw [parisiPhiZero_def]
  have hmem : m j ∈ Set.Ioo (m j / 2) (2 * m j) := ⟨by linarith [hm j], by linarith [hm j]⟩
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (productPSet μ : Measure (PSet n → S))) (s := Set.Ioo (m j / 2) (2 * m j))
    (F := fun t x ↦ parisiPhi μ T (Function.update m j t) φ 0 x)
    (F' := fun t x ↦ parisiPhiDeriv μ T (Function.update m j t) j φ 0 x)
    (bound := fun _ ↦ 4 * (m j)⁻¹ * ‖φ‖) (isOpen_Ioo.mem_nhds hmem)
    (by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with u hu
      exact (continuous_parisiPhi μ T (update_pos hm j u (by linarith [hm j, hu.1])) φ
        0).aestronglyMeasurable)
    (Integrable.of_bound (by
      rw [Function.update_eq_self]; exact (continuous_parisiPhi μ T hm φ 0).aestronglyMeasurable)
      ‖φ‖ (Filter.Eventually.of_forall fun x ↦ by
        rw [Function.update_eq_self, Real.norm_eq_abs]; exact abs_parisiPhi_le μ T hm φ 0 x))
    (by
      rw [Function.update_eq_self]
      exact (parisiPhiDeriv_all_props μ T φ n 0 (by simp) m hm j).2.1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x u hu ↦ by
      have hm_u := update_pos hm j u (by linarith [hm j, hu.1])
      have h1 := (parisiPhiDeriv_all_props μ T φ n 0 (by simp) (Function.update m j u) hm_u j).1 x
      rw [Function.update_self] at h1
      rw [Real.norm_eq_abs]; exact h1.trans (mul_le_mul_of_nonneg_right
        (by linarith [inv_le_two_mul_of_mem_Ioo (hm j) hu]) (norm_nonneg _)))
    (integrable_const _) (Filter.Eventually.of_forall fun x u hu ↦
      (parisiPhiDeriv_all_props μ T φ n 0 (by simp) m hm j).2.2 u hu x)
  rw [Function.update_eq_self, integral_parisiPhiDeriv_zero μ T hm j φ] at hdiff; exact hdiff.2

theorem hasDerivAt_parisiFunctional_update {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (j : Fin n)
    (φ : (PSet n → S) →ᵇ ℝ) :
    HasDerivAt (fun t ↦ parisiFunctional n μ T (Function.update m j t) φ)
      (((m j) ^ 2)⁻¹ * ((stepKL μ T m hm φ j).toReal - Real.log 2 / (n : ℝ))) (m j) := by
  have hsum_fn : (fun t ↦ ∑ k : Fin n, (Function.update m j t k)⁻¹) =
      fun t ↦ t⁻¹ + ∑ k ∈ Finset.univ.erase j, (m k)⁻¹ := by
    ext t; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦
      congrArg Inv.inv (Function.update_of_ne (Finset.mem_erase.1 hk).1 t m))
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ k : Fin n, (Function.update m j t k)⁻¹)
      (-((m j) ^ 2)⁻¹) (m j) := by
    rw [hsum_fn]; exact (hasDerivAt_inv (hm j).ne').add_const _
  have hcomb := (hsum_deriv.const_mul (Real.log 2 / (n : ℝ))).add
    (hasDerivAt_parisiPhiZero_update μ T hm j φ)
  have hfun : (fun t ↦ parisiFunctional n μ T (Function.update m j t) φ) =
      (fun t ↦ (Real.log 2 / (n : ℝ)) * (∑ k : Fin n, (Function.update m j t k)⁻¹)) +
        fun t ↦ parisiPhiZero μ T (Function.update m j t) φ := by
    ext t; simp [parisiFunctional_def]
  rw [hfun]; convert hcomb using 1; ring

theorem hasDerivAt_normalizedParisiFunctional_update {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (j : Fin n) (φ : (PSet n → S) →ᵇ ℝ) :
    HasDerivAt (fun t ↦ normalizedParisiFunctional n μ T (Function.update m j t) φ)
      (((m j) ^ 2)⁻¹ * ((stepKL μ T m hm φ j).toReal - Real.log 2 / (n : ℝ))) (m j) := by
  simpa only [normalizedParisiFunctional_def] using
    (hasDerivAt_parisiFunctional_update μ T hm j φ).sub_const (Real.log 2)

end DerivProps

end Derivatives

end Papers.arxiv_2106_07279
