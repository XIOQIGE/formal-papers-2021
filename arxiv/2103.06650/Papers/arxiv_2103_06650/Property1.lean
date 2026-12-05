module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Tactic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Fourth-Order Jet Decay and Boundary Vanishing for Positive Schwartz Densities

Verification of `Property \ref{lemma4}` (`\eqref{lem4}`) and `HasFourthOrderJetDecay` for strictly
positive Schwartz densities on $\mathbb{R}^n$ in the degenerate-diffusion regime $p \ge 2$ under
standard Lean axioms:
- Closure of $\mathcal{S}(\mathbb{R}^n, \mathbb{R})$ under coordinate directional derivatives
  `coordDerivSchwartzCLM`, iterated coordinate partial derivatives `coordinateDerivSchwartz`, and
  all 15 fourth-order coordinate jet variables `jetVarSchwartz`.
- Continuity, global boundedness, vanishing at infinity along `Filter.cocompact`, and Lebesgue
  integrability of every fourth-order jet coordinate of a Schwartz function.
- `hasFourthOrderJetDecay_of_schwartz`: for $p \ge 2$, every strictly positive
  $f \in \mathcal{S}(\mathbb{R}^n, \mathbb{R})$ satisfies `HasFourthOrderJetDecay p f`.
- `rpow_mul_prod_jetVar_div_eq`, `tendsto_jetMonomial_cocompact_of_schwartz`,
  `tendsto_fluxMonomial_cocompact_of_schwartz`, `tendsto_lem4_integrand_cocompact_of_schwartz`,
  and `tendsto_fluxPoly_cocompact_of_schwartz`: pointwise algebraic bridge and cocompact boundary
  vanishing at infinity for third-order flux monomials/polynomials and fourth-order normalized jet
  products.

## Main declarations

- `Papers.arxiv_2103_06650.coordDerivSchwartzCLM`
- `Papers.arxiv_2103_06650.coordinateDerivSchwartz`
- `Papers.arxiv_2103_06650.jetVarSchwartz`
- `Papers.arxiv_2103_06650.hasFourthOrderJetDecay_of_schwartz`
- `Papers.arxiv_2103_06650.rpow_mul_prod_jetVar_div_eq`
- `Papers.arxiv_2103_06650.tendsto_jetMonomial_cocompact_of_schwartz`
- `Papers.arxiv_2103_06650.tendsto_fluxMonomial_cocompact_of_schwartz`
- `Papers.arxiv_2103_06650.tendsto_lem4_integrand_cocompact_of_schwartz`
- `Papers.arxiv_2103_06650.tendsto_fluxPoly_cocompact_of_schwartz`

## Source correspondence

- `arXiv:2103.06650v1`, Section 2.2 (`main.tex` lines 487--500), `Property \ref{lemma4}` and
  `\eqref{lem4}`: `hasFourthOrderJetDecay_of_schwartz`, `rpow_mul_prod_jetVar_div_eq`,
  `tendsto_fluxMonomial_cocompact_of_schwartz`, `tendsto_lem4_integrand_cocompact_of_schwartz`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped SchwartzMap Topology

namespace Papers.arxiv_2103_06650

section SchwartzJets

/-- Directional derivative in coordinate `c` as a continuous linear map on
`𝓢(EuclideanSpace ℝ (Fin n), ℝ)`. -/
def coordDerivSchwartzCLM {n : ℕ} (c : Fin n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) →L[ℝ] 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  (SchwartzMap.evalCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ (EuclideanSpace.single c 1)).comp
    (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

theorem coordDerivSchwartzCLM_def {n : ℕ} (c : Fin n) :
    coordDerivSchwartzCLM c =
      (SchwartzMap.evalCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ (EuclideanSpace.single c 1)).comp
        (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by rfl

@[simp] theorem coordDerivSchwartzCLM_apply {n : ℕ} (c : Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    coordDerivSchwartzCLM c g x =
      TauCeti.coordinateDeriv [c] (g : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  rw [coordDerivSchwartzCLM_def, ContinuousLinearMap.comp_apply,
    SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- Iterated coordinate partial derivative along `l : List (Fin n)` on Schwartz space. -/
def coordinateDerivSchwartz {n : ℕ} :
    List (Fin n) → 𝓢(EuclideanSpace ℝ (Fin n), ℝ) → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)
  | [], g => g
  | c :: l, g => coordDerivSchwartzCLM c (coordinateDerivSchwartz l g)

theorem coordinateDerivSchwartz_nil {n : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    coordinateDerivSchwartz [] g = g := by rfl

theorem coordinateDerivSchwartz_cons {n : ℕ} (c : Fin n) (l : List (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    coordinateDerivSchwartz (c :: l) g =
      coordDerivSchwartzCLM c (coordinateDerivSchwartz l g) := by rfl

@[simp] theorem coordinateDerivSchwartz_apply {n : ℕ} (l : List (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    coordinateDerivSchwartz l g x =
      TauCeti.coordinateDeriv l (g : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  induction l generalizing x with
  | nil =>
    rw [coordinateDerivSchwartz_nil, TauCeti.coordinateDeriv_nil]
  | cons c l ih =>
    rw [coordinateDerivSchwartz_cons, coordDerivSchwartzCLM_apply]
    have hfun : ((coordinateDerivSchwartz l g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
        EuclideanSpace ℝ (Fin n) → ℝ) =
        TauCeti.coordinateDeriv l (g : EuclideanSpace ℝ (Fin n) → ℝ) :=
      funext ih
    rw [hfun, ← TauCeti.coordinateDeriv_append]
    rfl

/-- Evaluating `coordinateDerivSchwartz l g` as a function reproduces
`TauCeti.coordinateDeriv l g`. -/
theorem coe_coordinateDerivSchwartz {n : ℕ} (l : List (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ((coordinateDerivSchwartz l g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =
      TauCeti.coordinateDeriv l (g : EuclideanSpace ℝ (Fin n) → ℝ) := by
  funext x
  exact coordinateDerivSchwartz_apply l g x

/-- Schwartz-space lift of the 15 fourth-order coordinate jet variables along `(a, b)`. -/
def jetVarSchwartz {n : ℕ} (a b : Fin n) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    Fin 15 → 𝓢(EuclideanSpace ℝ (Fin n), ℝ)
  | ⟨0, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 0 b) f
  | ⟨1, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 0 b) f
  | ⟨2, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 1 b) f
  | ⟨3, _⟩ => coordinateDerivSchwartz (List.replicate 2 a ++ List.replicate 0 b) f
  | ⟨4, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 1 b) f
  | ⟨5, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 2 b) f
  | ⟨6, _⟩ => coordinateDerivSchwartz (List.replicate 3 a ++ List.replicate 0 b) f
  | ⟨7, _⟩ => coordinateDerivSchwartz (List.replicate 2 a ++ List.replicate 1 b) f
  | ⟨8, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 2 b) f
  | ⟨9, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 3 b) f
  | ⟨10, _⟩ => coordinateDerivSchwartz (List.replicate 4 a ++ List.replicate 0 b) f
  | ⟨11, _⟩ => coordinateDerivSchwartz (List.replicate 3 a ++ List.replicate 1 b) f
  | ⟨12, _⟩ => coordinateDerivSchwartz (List.replicate 2 a ++ List.replicate 2 b) f
  | ⟨13, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 3 b) f
  | ⟨14, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 4 b) f

theorem jetVarSchwartz_def {n : ℕ} (a b : Fin n) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (k : Fin 15) :
    jetVarSchwartz a b f k = match k with
      | ⟨0, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 0 b) f
      | ⟨1, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 0 b) f
      | ⟨2, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 1 b) f
      | ⟨3, _⟩ => coordinateDerivSchwartz (List.replicate 2 a ++ List.replicate 0 b) f
      | ⟨4, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 1 b) f
      | ⟨5, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 2 b) f
      | ⟨6, _⟩ => coordinateDerivSchwartz (List.replicate 3 a ++ List.replicate 0 b) f
      | ⟨7, _⟩ => coordinateDerivSchwartz (List.replicate 2 a ++ List.replicate 1 b) f
      | ⟨8, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 2 b) f
      | ⟨9, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 3 b) f
      | ⟨10, _⟩ => coordinateDerivSchwartz (List.replicate 4 a ++ List.replicate 0 b) f
      | ⟨11, _⟩ => coordinateDerivSchwartz (List.replicate 3 a ++ List.replicate 1 b) f
      | ⟨12, _⟩ => coordinateDerivSchwartz (List.replicate 2 a ++ List.replicate 2 b) f
      | ⟨13, _⟩ => coordinateDerivSchwartz (List.replicate 1 a ++ List.replicate 3 b) f
      | ⟨14, _⟩ => coordinateDerivSchwartz (List.replicate 0 a ++ List.replicate 4 b) f := by rfl

@[simp] theorem jetVarSchwartz_apply {n : ℕ} (a b : Fin n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k : Fin 15) (x : EuclideanSpace ℝ (Fin n)) :
    jetVarSchwartz a b f k x = jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x k := by
  rw [jetVarSchwartz_def, jetVar_def]
  fin_cases k <;> simp [jetDeriv_def]

/-- Underlying function of `jetVarSchwartz a b f k` equals `x ↦ jetVar a b f x k`. -/
theorem coe_jetVarSchwartz {n : ℕ} (a b : Fin n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k : Fin 15) :
    ((jetVarSchwartz a b f k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x k := by
  funext x
  exact jetVarSchwartz_apply a b f k x

private lemma exists_norm_le_of_schwartz {n : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖g x‖ ≤ C :=
  ⟨‖g.toBoundedContinuousFunction‖, norm_nonneg _, fun x ↦ by
    simpa using g.toBoundedContinuousFunction.norm_coe_le_norm x⟩

private lemma tendsto_cocompact_of_schwartz {n : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    Tendsto g (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  have hcoe : (g.toZeroAtInfty : EuclideanSpace ℝ (Fin n) → ℝ) = g :=
    funext g.toZeroAtInfty_apply
  rw [← hcoe]
  exact ZeroAtInftyContinuousMapClass.zero_at_infty g.toZeroAtInfty

private lemma integrable_of_schwartz {n : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    Integrable g volume :=
  g.integrable

/-- Every fourth-order coordinate jet variable of a Schwartz function is continuous. -/
theorem continuous_jetVar_of_schwartz {n : ℕ} (a b : Fin n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k : Fin 15) :
    Continuous (fun x ↦ jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x k) := by
  rw [← coe_jetVarSchwartz]
  exact (jetVarSchwartz a b f k).continuous

/-- Every fourth-order coordinate jet variable of a Schwartz function is globally bounded. -/
theorem exists_norm_jetVar_le_of_schwartz {n : ℕ} (a b : Fin n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k : Fin 15) :
    ∃ C ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x k‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_of_schwartz (jetVarSchwartz a b f k)
  exact ⟨C, hC, fun x ↦ by simpa only [jetVarSchwartz_apply] using hbound x⟩

/-- Every fourth-order coordinate jet variable of a Schwartz function vanishes at infinity. -/
theorem tendsto_jetVar_cocompact_of_schwartz {n : ℕ} (a b : Fin n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k : Fin 15) :
    Tendsto (fun x ↦ jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x k)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  rw [← coe_jetVarSchwartz]
  exact tendsto_cocompact_of_schwartz (jetVarSchwartz a b f k)

/-- Every fourth-order coordinate jet variable of a Schwartz function is Lebesgue integrable. -/
theorem integrable_jetVar_of_schwartz {n : ℕ} (a b : Fin n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (k : Fin 15) :
    Integrable (fun x ↦ jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x k) volume := by
  rw [← coe_jetVarSchwartz]
  exact integrable_of_schwartz (jetVarSchwartz a b f k)

end SchwartzJets

section JetDecayAndVanishing

private lemma prod_pow_split_at {ι : Type*} [DecidableEq ι] [Fintype ι]
    (v : ι → ℝ) (m : ι → ℕ) {i₀ : ι} (hi₀ : 1 ≤ m i₀) :
    (∏ i : ι, v i ^ m i) =
      (∏ i : ι, v i ^ (if i = i₀ then m i - 1 else m i)) * v i₀ := by
  have hlhs := (Finset.mul_prod_erase Finset.univ (fun i ↦ v i ^ m i) (Finset.mem_univ i₀)).symm
  have hrhs := (Finset.mul_prod_erase Finset.univ
    (fun i ↦ v i ^ (if i = i₀ then m i - 1 else m i)) (Finset.mem_univ i₀)).symm
  have hrest : (∏ i ∈ Finset.univ.erase i₀, v i ^ (if i = i₀ then m i - 1 else m i)) =
      ∏ i ∈ Finset.univ.erase i₀, v i ^ m i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
  have hpow : v i₀ ^ m i₀ = v i₀ ^ (m i₀ - 1) * v i₀ := by
    conv_lhs => rw [show m i₀ = m i₀ - 1 + 1 by omega]
    exact pow_succ (v i₀) (m i₀ - 1)
  rw [hlhs, hrhs, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrest, hpow]
  ring

private lemma exists_norm_rpow_mul_jetMonomial_le_of_schwartz_at {n : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) {m : Fin 15 →₀ ℕ} {i₀ : Fin 15} (hi₀ : 1 ≤ m i₀) :
    ∃ K ≥ 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(f x) ^ q *
          evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1)‖ ≤
        K * ‖jetVarSchwartz a b f i₀ x‖ := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := exists_norm_le_of_schwartz f
  let M : Fin 15 → ℝ := fun i ↦ ‖(jetVarSchwartz a b f i).toBoundedContinuousFunction‖
  let m' : Fin 15 → ℕ := fun i ↦ if i = i₀ then m i - 1 else m i
  let K : ℝ := C₀ ^ q * ∏ i : Fin 15, M i ^ m' i
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg (Real.rpow_nonneg hC₀_nonneg q)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) _)
  refine ⟨K, hK_nonneg, fun x ↦ ?_⟩
  have hfx_nonneg : 0 ≤ f x := (hf_pos x).le
  have hfx_le : f x ≤ C₀ := by
    calc f x ≤ |f x| := le_abs_self (f x)
      _ = ‖f x‖ := (Real.norm_eq_abs (f x)).symm
      _ ≤ C₀ := hC₀ x
  have hrpow_le : ‖(f x) ^ q‖ ≤ C₀ ^ q := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx_nonneg q)]
    exact Real.rpow_le_rpow hfx_nonneg hfx_le hq
  have hprod_le : ‖∏ i : Fin 15, jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x i ^ m' i‖ ≤
      ∏ i : Fin 15, M i ^ m' i := by
    rw [norm_prod]
    gcongr with i
    rw [norm_pow, ← jetVarSchwartz_apply]
    gcongr
    simpa [M] using (jetVarSchwartz a b f i).toBoundedContinuousFunction.norm_coe_le_norm x
  rw [evalJet_monomial_one, prod_pow_split_at _ m hi₀, ← mul_assoc, norm_mul, norm_mul,
    ← jetVarSchwartz_apply]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul hrpow_le hprod_le (norm_nonneg _) (Real.rpow_nonneg hC₀_nonneg q)

private lemma exists_norm_rpow_mul_jetMonomial_le_of_schwartz {n : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) {m : Fin 15 →₀ ℕ} (hm : 1 ≤ ∑ i : Fin 15, m i) :
    ∃ (i₀ : Fin 15) (K : ℝ), 0 ≤ K ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(f x) ^ q *
          evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1)‖ ≤
        K * ‖jetVarSchwartz a b f i₀ x‖ := by
  obtain ⟨i₀, _, hi₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ i : Fin 15, m i) ≠ 0)
  obtain ⟨K, hK, hbound⟩ := exists_norm_rpow_mul_jetMonomial_le_of_schwartz_at hq f hf_pos a b
    (Nat.pos_of_ne_zero hi₀_ne)
  exact ⟨i₀, K, hK, hbound⟩

private lemma continuous_rpow_mul_jetMonomial_of_schwartz {n : ℕ} (q : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) (m : Fin 15 →₀ ℕ) :
    Continuous (fun x ↦ (f x) ^ q *
      evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1)) := by
  have hrew : (fun x ↦ (f x) ^ q *
      evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1)) =
      fun x ↦ (f x) ^ q * ∏ i : Fin 15, (jetVarSchwartz a b f i x) ^ m i := by
    funext x
    simp [evalJet_monomial_one]
  rw [hrew]
  have hprod : Continuous (fun x ↦ ∏ i : Fin 15, (jetVarSchwartz a b f i x) ^ m i) := by
    fun_prop
  exact (f.continuous.rpow_const fun x ↦ Or.inl (hf_pos x).ne').mul hprod

/-- Any non-constant fourth-order jet monomial of a strictly positive Schwartz function weighted by
`(f x) ^ q` with `q ≥ 0` is Lebesgue integrable on `ℝⁿ`. -/
theorem integrable_rpow_mul_jetMonomial_of_schwartz {n : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) {m : Fin 15 →₀ ℕ} (hm : 1 ≤ ∑ i : Fin 15, m i) :
    Integrable
      (fun x ↦ (f x) ^ q *
        evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1))
      volume := by
  obtain ⟨i₀, K, _, hbound⟩ :=
    exists_norm_rpow_mul_jetMonomial_le_of_schwartz hq f hf_pos a b hm
  exact (((integrable_of_schwartz (jetVarSchwartz a b f i₀)).norm).const_mul K).mono'
    (continuous_rpow_mul_jetMonomial_of_schwartz q f hf_pos a b m).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- When `2 ≤ p`, every strictly positive Schwartz function on `ℝⁿ` satisfies the fourth-order jet
integrability condition `HasFourthOrderJetDecay p f`. -/
theorem hasFourthOrderJetDecay_of_schwartz {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x) :
    HasFourthOrderJetDecay p (f : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [hasFourthOrderJetDecay_iff]
  intro a b m
  refine ⟨fun ⟨hdeg, _⟩ ↦ ?_, fun ⟨hdeg, _⟩ ↦ ?_⟩
  · exact integrable_rpow_mul_jetMonomial_of_schwartz (by linarith) f hf_pos a b (by omega)
  · exact integrable_rpow_mul_jetMonomial_of_schwartz (by linarith) f hf_pos a b (by omega)

/-- For `f x > 0` and an exponent multi-index `m` of total degree `4`, the normalized fourth-order
ratio product weighted by `(f x) ^ (3 * p - 2)` equals `(f x) ^ (3 * p - 6)` times the evaluated
jet monomial `evalJet a b f x (MvPolynomial.monomial m 1)`. -/
theorem rpow_mul_prod_jetVar_div_eq {n : ℕ} (p : ℝ) (a b : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (hf_pos : 0 < f x)
    {m : Fin 15 →₀ ℕ} (hdeg : (∑ i : Fin 15, m i) = 4) :
    (f x) ^ (3 * p - 2) * ∏ i : Fin 15, (jetVar a b f x i / f x) ^ m i =
      (f x) ^ (3 * p - 6) * evalJet a b f x (MvPolynomial.monomial m 1) := by
  have hprod : (∏ i : Fin 15, (jetVar a b f x i / f x) ^ m i) =
      (∏ i : Fin 15, jetVar a b f x i ^ m i) / (f x) ^ 4 := by
    calc (∏ i : Fin 15, (jetVar a b f x i / f x) ^ m i)
        = ∏ i : Fin 15, (jetVar a b f x i ^ m i / (f x) ^ m i) :=
          Finset.prod_congr rfl fun i _ ↦ div_pow _ _ _
      _ = (∏ i : Fin 15, jetVar a b f x i ^ m i) / ∏ i : Fin 15, (f x) ^ m i := by
          rw [Finset.prod_div_distrib]
      _ = (∏ i : Fin 15, jetVar a b f x i ^ m i) / (f x) ^ (∑ i : Fin 15, m i) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (∏ i : Fin 15, jetVar a b f x i ^ m i) / (f x) ^ 4 := by rw [hdeg]
  have hrpow : (f x) ^ (3 * p - 2) = (f x) ^ (3 * p - 6) * (f x) ^ 4 := by
    calc (f x) ^ (3 * p - 2)
        = (f x) ^ ((3 * p - 6) + ((4 : ℕ) : ℝ)) := by norm_num; ring_nf
      _ = (f x) ^ (3 * p - 6) * (f x) ^ ((4 : ℕ) : ℝ) := Real.rpow_add hf_pos (3 * p - 6) 4
      _ = (f x) ^ (3 * p - 6) * (f x) ^ 4 := by rw [Real.rpow_natCast]
  have hpow_ne : (f x) ^ 4 ≠ 0 := pow_ne_zero 4 hf_pos.ne'
  rw [hprod, hrpow, evalJet_monomial_one]
  field_simp

/-- Any non-constant fourth-order jet monomial of a strictly positive Schwartz function weighted by
`(f x) ^ q` with `q ≥ 0` vanishes at infinity along the cocompact filter on `ℝⁿ`. -/
theorem tendsto_jetMonomial_cocompact_of_schwartz {n : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) {m : Fin 15 →₀ ℕ} (hm : 1 ≤ ∑ i : Fin 15, m i) :
    Tendsto
      (fun x ↦ (f x) ^ q *
        evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1))
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  obtain ⟨i₀, K, _, hbound⟩ :=
    exists_norm_rpow_mul_jetMonomial_le_of_schwartz hq f hf_pos a b hm
  have hzero : Tendsto (fun x ↦ K * ‖jetVarSchwartz a b f i₀ x‖)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_cocompact_of_schwartz (jetVarSchwartz a b f i₀)).norm)
  exact squeeze_zero_norm hbound hzero

/-- When `2 ≤ p`, every `(3, 3)` boundary-flux jet monomial of a strictly positive Schwartz
function weighted by `(f x) ^ (3 * p - 5)` vanishes at infinity along `Filter.cocompact`. -/
theorem tendsto_fluxMonomial_cocompact_of_schwartz {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) {m : Fin 15 →₀ ℕ}
    (hm : (∑ i : Fin 15, m i) = 3 ∧ (∑ i : Fin 15, m i * jetVarOrder i) = 3) :
    Tendsto
      (fun x ↦ (f x) ^ (3 * p - 5) *
        evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1))
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) :=
  tendsto_jetMonomial_cocompact_of_schwartz (by linarith) f hf_pos a b (by omega)

/-- When `2 ≤ p`, the normalized fourth-order jet ratio product
`(f x) ^ (3 * p - 2) * ∏ i, (jetVar a b f x i / f x) ^ m i` of any `(4, 4)` multi-index `m`
vanishes at infinity along `Filter.cocompact` for every strictly positive Schwartz function `f`. -/
theorem tendsto_lem4_integrand_cocompact_of_schwartz {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) {m : Fin 15 →₀ ℕ}
    (hdeg : (∑ i : Fin 15, m i) = 4) (hord : (∑ i : Fin 15, m i * jetVarOrder i) = 4) :
    Tendsto
      (fun x ↦ (f x) ^ (3 * p - 2) *
        ∏ i : Fin 15, (jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x i / f x) ^ m i)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  obtain ⟨i₀, _, hi₀_mul⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (f := fun i : Fin 15 ↦ m i * jetVarOrder i) (by rw [hord]; decide)
  have hi₀ : 1 ≤ m i₀ := Nat.pos_of_ne_zero (left_ne_zero_of_mul hi₀_mul)
  obtain ⟨K, _, hbound⟩ :=
    exists_norm_rpow_mul_jetMonomial_le_of_schwartz_at (q := 3 * p - 6) (by linarith) f hf_pos a b
      hi₀
  have hrew : (fun x ↦ (f x) ^ (3 * p - 2) *
      ∏ i : Fin 15, (jetVar a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x i / f x) ^ m i) =
      fun x ↦ (f x) ^ (3 * p - 6) *
        evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1) :=
    funext fun x ↦ rpow_mul_prod_jetVar_div_eq p a b f x (hf_pos x) hdeg
  rw [hrew]
  have hzero : Tendsto (fun x ↦ K * ‖jetVarSchwartz a b f i₀ x‖)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_cocompact_of_schwartz (jetVarSchwartz a b f i₀)).norm)
  exact squeeze_zero_norm hbound hzero

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ k ∈ s, Tendsto (g k) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ k ∈ s, g k x) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    simpa only [add_zero] using
      (hg k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- When `2 ≤ p`, every `(3, 3)` differentially homogeneous boundary-flux polynomial `Q` evaluated
on a strictly positive Schwartz function and weighted by `(f x) ^ (3 * p - 5)` vanishes at infinity
along `Filter.cocompact`. -/
theorem tendsto_fluxPoly_cocompact_of_schwartz {n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hf_pos : ∀ x, 0 < f x)
    (a b : Fin n) {Q : MvPolynomial (Fin 15) ℝ} (hQ : IsDiffHomogeneous 3 3 Q) :
    Tendsto
      (fun x ↦ (f x) ^ (3 * p - 5) * evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x Q)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  have hrew : (fun x ↦ (f x) ^ (3 * p - 5) * evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x Q) =
      fun x ↦ ∑ m ∈ Q.support, Q.coeff m *
        ((f x) ^ (3 * p - 5) *
          evalJet a b (f : EuclideanSpace ℝ (Fin n) → ℝ) x (MvPolynomial.monomial m 1)) := by
    funext x
    rw [evalJet_def, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [evalJet_monomial_one]
    ring
  rw [hrew]
  exact tendsto_finset_sum_zero Q.support _ fun m hm ↦ by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_fluxMonomial_cocompact_of_schwartz hp f hf_pos a b
        ((isDiffHomogeneous_iff.mp hQ) m hm))

end JetDecayAndVanishing

end Papers.arxiv_2103_06650
