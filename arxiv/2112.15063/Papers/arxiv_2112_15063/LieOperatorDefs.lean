module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2112_15063.PoissonLieSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lie-Series Operators, Simplex Kernel `Φ_k`, Prepartitions, and Homogeneous Components

Shared definitions and basic algebraic APIs for Steps 1–8 (§2.2–§3) of D. Treschev,
*Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard Lean axioms:
multi-index sets `(ℤ_+^2)^k_*`, iterated exponential simplex kernel `PhiFunc` (`Φ_k`), polynomial
denominators `rhoPlus` / `rhoMinus`, symmetrized resonance operators `phiHatMu` / `psiHatMu`,
prepartitions `prepartitionSet` (`Par_n^{k, κ}`), resonance block operators `PBlock` / `PTuple`,
homogeneous components `WComponent` (`W^b`) of `WOp` (`W`), and shifted Taylor sums `sigmaHat` /
`pCoeff` (`p_d`).

## Main declarations

- `Papers.arxiv_2112_15063.IsHigherOrderTuple`, `Papers.arxiv_2112_15063.hProd`,
  `Papers.arxiv_2112_15063.adHamProd`, `Papers.arxiv_2112_15063.adHamMuProd`
- `Papers.arxiv_2112_15063.adH2Comm`, `Papers.arxiv_2112_15063.simplexDenom`,
  `Papers.arxiv_2112_15063.PhiFunc`, `Papers.arxiv_2112_15063.rhoPlus`,
  `Papers.arxiv_2112_15063.rhoMinus`, `Papers.arxiv_2112_15063.phiHatMu`,
  `Papers.arxiv_2112_15063.psiHatMu`
- `Papers.arxiv_2112_15063.wedgeInt`, `Papers.arxiv_2112_15063.shiftedSum`,
  `Papers.arxiv_2112_15063.shiftedTotal`, `Papers.arxiv_2112_15063.prepartitionSet`,
  `Papers.arxiv_2112_15063.IsCompatible`, `Papers.arxiv_2112_15063.alphaBlock`,
  `Papers.arxiv_2112_15063.PBlock`, `Papers.arxiv_2112_15063.symmOp`,
  `Papers.arxiv_2112_15063.PTuple`
- `Papers.arxiv_2112_15063.shiftedTupleSet`, `Papers.arxiv_2112_15063.WComponent`,
  `Papers.arxiv_2112_15063.WOp`, `Papers.arxiv_2112_15063.sigmaHat`,
  `Papers.arxiv_2112_15063.pCoeff`, `Papers.arxiv_2112_15063.forall_pCoeff_eq_zero_iff`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.2–§2.3 (lines 328–433): `IsHigherOrderTuple`, `hProd`, `adH2Comm`, `simplexDenom`,
  `PhiFunc`, `rhoPlus`, `rhoMinus`, `phiHatMu`.
- §2.5–§2.6 (lines 541–642): `psiHatMu`, `wedgeInt`, `shiftedSum`, `prepartitionSet`,
  `IsCompatible`, `alphaBlock`, `PBlock`, `symmOp`, `PTuple`.
- §2.7–§3 (lines 647–778): `shiftedTupleSet`, `WComponent`, `WOp`, `sigmaHat`, `pCoeff`,
  `forall_pCoeff_eq_zero_iff`.

## Formalization Notes

See `README.md#formalization-notes` for the resonance parameter `d_{K, b}` in `alphaBlock`,
multidegree shifts `b ∈ ℤ × ℤ` in `WComponent` / `sigmaHat`, and `pCoeff` summation bounds/signs.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset intervalIntegral

/-! ### 1. Multi-Index Tuples and Operator Products -/

/-- Predicate `b ∈ (ℤ_+^2)^k_*`: every component `b j` has total degree `|b j| ≥ 3`. -/
def IsHigherOrderTuple {k : ℕ} (b : Fin k → ℕ × ℕ) : Prop :=
  ∀ j : Fin k, 3 ≤ (b j).1 + (b j).2

/-- Definitional equation for `IsHigherOrderTuple`. -/
theorem isHigherOrderTuple_def {k : ℕ} (b : Fin k → ℕ × ℕ) :
    IsHigherOrderTuple b = ∀ j : Fin k, 3 ≤ (b j).1 + (b j).2 := by rfl

/-- Characterization of `IsHigherOrderTuple`. -/
@[simp, grind =]
theorem isHigherOrderTuple_iff {k : ℕ} {b : Fin k → ℕ × ℕ} :
    IsHigherOrderTuple b ↔ ∀ j : Fin k, 3 ≤ (b j).1 + (b j).2 := by exact Iff.rfl

/-- Product of Taylor coefficients `H^b = ∏ j, H_{b j}`. -/
def hProd (H : ℕ × ℕ → ℂ) {k : ℕ} (b : Fin k → ℕ × ℕ) : ℂ :=
  ∏ j : Fin k, H (b j)

/-- Definitional equation for `hProd`. -/
theorem hProd_def (H : ℕ × ℕ → ℂ) {k : ℕ} (b : Fin k → ℕ × ℕ) :
    hProd H b = ∏ j : Fin k, H (b j) := by rfl

/-- Evaluation formula for `hProd`. -/
@[simp, grind =]
theorem hProd_apply (H : ℕ × ℕ → ℂ) {k : ℕ} (b : Fin k → ℕ × ℕ) :
    hProd H b = ∏ j : Fin k, H (b j) := by rfl

/-- Ordered composition `adHam (F 0) * … * adHam (F (k - 1))` in `End_ℂ(ℂ[[z, z̄]])`. -/
noncomputable def adHamProd {k : ℕ} (F : Fin k → MvPowerSeries (Fin 2) ℂ) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  (List.ofFn fun j ↦ adHam (F j)).prod

/-- Definitional equation for `adHamProd`. -/
theorem adHamProd_def {k : ℕ} (F : Fin k → MvPowerSeries (Fin 2) ℂ) :
    adHamProd F = (List.ofFn fun j ↦ adHam (F j)).prod := by rfl

/-- Empty operator product equals the identity endomorphism. -/
@[simp]
theorem adHamProd_zero (F : Fin 0 → MvPowerSeries (Fin 2) ℂ) :
    adHamProd F = 1 := by simp [adHamProd_def]

/-- Singleton operator product equals `adHam (F 0)`. -/
@[simp]
theorem adHamProd_one (F : Fin 1 → MvPowerSeries (Fin 2) ℂ) :
    adHamProd F = adHam (F 0) := by
  rw [adHamProd_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

/-- Prepending a series `G` to `F` multiplies `adHamProd F` on the left by `adHam G`. -/
@[simp]
theorem adHamProd_cons {k : ℕ} (G : MvPowerSeries (Fin 2) ℂ)
    (F : Fin k → MvPowerSeries (Fin 2) ℂ) :
    adHamProd (Fin.cons G F) = adHam G * adHamProd F := by
  rw [adHamProd_def, List.ofFn_succ, List.prod_cons, Fin.cons_zero]
  simp only [Fin.cons_succ, adHamProd_def]

/-- Appending a series `G` to `F` multiplies `adHamProd F` on the right by `adHam G`. -/
@[simp]
theorem adHamProd_snoc {k : ℕ} (F : Fin k → MvPowerSeries (Fin 2) ℂ)
    (G : MvPowerSeries (Fin 2) ℂ) :
    adHamProd (Fin.snoc F G) = adHamProd F * adHam G := by
  rw [adHamProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, Fin.snoc_last]
  simp only [Fin.snoc_castSucc, adHamProd_def]

/-- Head-tail decomposition of `adHamProd` for length `k + 1`. -/
theorem adHamProd_succ {k : ℕ} (F : Fin (k + 1) → MvPowerSeries (Fin 2) ℂ) :
    adHamProd F = adHam (F 0) * adHamProd fun j : Fin k ↦ F j.succ := by
  rw [adHamProd_def, List.ofFn_succ, List.prod_cons, adHamProd_def]

/-- Init-last decomposition of `adHamProd` for length `k + 1`. -/
theorem adHamProd_eq_init_mul_last {k : ℕ} (F : Fin (k + 1) → MvPowerSeries (Fin 2) ℂ) :
    adHamProd F = adHamProd (Fin.init F) * adHam (F (Fin.last k)) := by
  rw [adHamProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, adHamProd_def]
  rfl

/-- Monomial operator product `adHam (μ^{b 0}) * … * adHam (μ^{b (k - 1)})`. -/
noncomputable def adHamMuProd {k : ℕ} (b : Fin k → ℕ × ℕ) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  adHamProd fun j ↦ mu (b j)

/-- Definitional equation for `adHamMuProd`. -/
theorem adHamMuProd_def {k : ℕ} (b : Fin k → ℕ × ℕ) :
    adHamMuProd b = adHamProd fun j ↦ mu (b j) := by rfl

/-- Empty monomial operator product equals the identity endomorphism. -/
@[simp]
theorem adHamMuProd_zero (b : Fin 0 → ℕ × ℕ) :
    adHamMuProd b = 1 := by
  rw [adHamMuProd_def, adHamProd_zero]

/-- Singleton monomial operator product equals `adHam (mu (b 0))`. -/
@[simp]
theorem adHamMuProd_one (b : Fin 1 → ℕ × ℕ) :
    adHamMuProd b = adHam (mu (b 0)) := by
  rw [adHamMuProd_def, adHamProd_one]

/-- Prepending an exponent `α` to `b` multiplies `adHamMuProd b` on the left by `adHam (mu α)`. -/
@[simp]
theorem adHamMuProd_cons {k : ℕ} (α : ℕ × ℕ) (b : Fin k → ℕ × ℕ) :
    adHamMuProd (Fin.cons α b) = adHam (mu α) * adHamMuProd b := by
  have hfn : (fun j : Fin (k + 1) ↦ mu (Fin.cons (α := fun _ ↦ ℕ × ℕ) α b j)) =
      Fin.cons (mu α) (fun j ↦ mu (b j)) := by
    ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
  rw [adHamMuProd_def, hfn, adHamProd_cons, adHamMuProd_def]

/-- Appending an exponent `α` to `b` multiplies `adHamMuProd b` on the right by `adHam (mu α)`. -/
@[simp]
theorem adHamMuProd_snoc {k : ℕ} (b : Fin k → ℕ × ℕ) (α : ℕ × ℕ) :
    adHamMuProd (Fin.snoc b α) = adHamMuProd b * adHam (mu α) := by
  have hfn : (fun j : Fin (k + 1) ↦ mu (Fin.snoc (α := fun _ ↦ ℕ × ℕ) b α j)) =
      Fin.snoc (fun j ↦ mu (b j)) (mu α) := by
    funext j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
  rw [adHamMuProd_def, hfn, adHamProd_snoc, adHamMuProd_def]

/-- Head-tail decomposition of `adHamMuProd` for length `k + 1`. -/
theorem adHamMuProd_succ {k : ℕ} (b : Fin (k + 1) → ℕ × ℕ) :
    adHamMuProd b = adHam (mu (b 0)) * adHamMuProd fun j : Fin k ↦ b j.succ := by
  rw [adHamMuProd_def, adHamProd_succ, adHamMuProd_def]

/-- Init-last decomposition of `adHamMuProd` for length `k + 1`. -/
theorem adHamMuProd_eq_init_mul_last {k : ℕ} (b : Fin (k + 1) → ℕ × ℕ) :
    adHamMuProd b = adHamMuProd (Fin.init b) * adHam (mu (b (Fin.last k))) := by
  rw [adHamMuProd_def, adHamProd_eq_init_mul_last, adHamMuProd_def]
  rfl

/-! ### 2. Commutator `h`, Simplex Kernel `Φ_k`, and Polynomials `ρ^±` -/

/-- Adjoint commutator operator `h L = [adHam H_2, L]`. -/
noncomputable def adH2Comm (L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  adHam H2 * L - L * adHam H2

/-- Definitional equation for `adH2Comm`. -/
theorem adH2Comm_def (L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    adH2Comm L = adHam H2 * L - L * adHam H2 := by rfl

/-- Evaluation formula for `adH2Comm`. -/
@[simp, grind =]
theorem adH2Comm_apply_op (L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    adH2Comm L = adHam H2 * L - L * adHam H2 := by rfl

/-- Simplex Taylor denominator `A_k(α) = ∏_{j=0}^{k-1} α_j! * (∑_{i ≤ j} α_i + j + 1)`. -/
def simplexDenom {k : ℕ} (α : Fin k → ℕ) : ℕ :=
  ∏ j : Fin k, (α j).factorial * ((∑ i ∈ Finset.Iic j, α i) + j.1 + 1)

/-- Definitional equation for `simplexDenom`. -/
theorem simplexDenom_def {k : ℕ} (α : Fin k → ℕ) :
    simplexDenom α =
      ∏ j : Fin k, (α j).factorial * ((∑ i ∈ Finset.Iic j, α i) + j.1 + 1) := by rfl

/-- Empty simplex Taylor denominator equals `1`. -/
@[simp]
theorem simplexDenom_zero (α : Fin 0 → ℕ) : simplexDenom α = 1 := by
  simp [simplexDenom_def]

/-- Positivity of `simplexDenom α`. -/
theorem simplexDenom_pos {k : ℕ} (α : Fin k → ℕ) : 0 < simplexDenom α :=
  Finset.prod_pos fun _ _ ↦ Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)

/-- Recursive relation for `simplexDenom` when appending a coordinate `a`. -/
theorem simplexDenom_snoc {k : ℕ} (α : Fin k → ℕ) (a : ℕ) :
    simplexDenom (Fin.snoc α a) =
      simplexDenom α * (a.factorial * ((∑ i : Fin k, α i) + a + k + 1)) := by
  rw [simplexDenom_def, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.val_last]
  have hsum_cast : ∀ j : Fin k,
      ∑ i ∈ Finset.Iic j.castSucc, Fin.snoc α a i = ∑ i ∈ Finset.Iic j, α i := fun j ↦ by
    symm
    refine Finset.sum_bij (fun (i : Fin k) _ ↦ i.castSucc)
      (fun i hi ↦ Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hi)))
      (fun _ _ _ _ h ↦ Fin.castSucc_injective k h) (fun i hi ↦ ?_)
      (fun _ _ ↦ by simp [Fin.snoc_castSucc])
    · have hi' : i.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Iic.mp hi)
      refine ⟨⟨i.1, by lia⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hi'), Fin.ext rfl⟩
  have hsum_last :
      ∑ i ∈ Finset.Iic (Fin.last k), Fin.snoc α a i = (∑ i : Fin k, α i) + a := by
    have huniv : Finset.Iic (Fin.last k) = Finset.univ := by
      ext i; simp [Fin.le_last]
    rw [huniv, Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
  rw [hsum_last, simplexDenom_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.snoc_castSucc, hsum_cast j, Fin.val_castSucc]

/-- Iterated simplex integral `∫_{0 ≤ u_1 ≤ … ≤ u_k ≤ u} exp(∑ u_j ξ_j) du` defining `Φ_k`. -/
noncomputable def phiIterAux : ∀ k : ℕ, (Fin k → ℂ) → ℝ → ℂ
  | 0, _, _ => 1
  | k + 1, ξ, u =>
    ∫ t in (0 : ℝ)..u, Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t

/-- Base case of the iterated simplex integral at `k = 0`. -/
@[simp]
theorem phiIterAux_zero (ξ : Fin 0 → ℂ) (u : ℝ) : phiIterAux 0 ξ u = 1 := by rfl

/-- Inductive step of the iterated simplex integral at `k + 1`. -/
@[simp]
theorem phiIterAux_succ {k : ℕ} (ξ : Fin (k + 1) → ℂ) (u : ℝ) :
    phiIterAux (k + 1) ξ u =
      ∫ t in (0 : ℝ)..u, Complex.exp ((t : ℂ) * ξ (Fin.last k)) * phiIterAux k (Fin.init ξ) t := by
  rfl

/-- Entire holomorphic function `Φ_k(ξ)` evaluated everywhere on `ℂ^k` via the ordered simplex
integral `phiIterAux k ξ 1`. -/
noncomputable def PhiFunc {k : ℕ} (ξ : Fin k → ℂ) : ℂ :=
  phiIterAux k ξ 1

/-- Definitional equation for `PhiFunc`. -/
theorem PhiFunc_def {k : ℕ} (ξ : Fin k → ℂ) : PhiFunc ξ = phiIterAux k ξ 1 := by rfl

/-- Value of `PhiFunc` on the empty tuple. -/
@[simp]
theorem PhiFunc_zero (ξ : Fin 0 → ℂ) : PhiFunc ξ = 1 := by rfl

/-- Single-variable formula for `PhiFunc` on `Fin 1 → ℂ`. -/
theorem PhiFunc_one (ξ : Fin 1 → ℂ) :
    PhiFunc ξ = ∫ t in (0 : ℝ)..1, Complex.exp ((t : ℂ) * ξ 0) := by
  rw [PhiFunc_def, phiIterAux_succ]
  simp only [phiIterAux_zero, mul_one, Fin.last_zero]

/-- Forward product polynomial `ρ^+_{m, n, ε}(ξ)` (with 1-indexed `m, n : ℕ`, equal to `1` when
`n < m`). -/
def rhoPlus {k : ℕ} (ξ : Fin k → ℂ) (m n : ℕ) (ε : ℂ) : ℂ :=
  ∏ r ∈ Finset.Icc m n,
    (ε + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m ≤ j.1 + 1 ∧ j.1 + 1 ≤ r), ξ j)

/-- Definitional equation for `rhoPlus`. -/
theorem rhoPlus_def {k : ℕ} (ξ : Fin k → ℂ) (m n : ℕ) (ε : ℂ) :
    rhoPlus ξ m n ε =
      ∏ r ∈ Finset.Icc m n,
        (ε + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m ≤ j.1 + 1 ∧ j.1 + 1 ≤ r), ξ j) := by
  rfl

/-- Empty-range value `rhoPlus ξ m n ε = 1` when `n < m`. -/
@[simp]
theorem rhoPlus_of_lt {k : ℕ} (ξ : Fin k → ℂ) {m n : ℕ} (h : n < m) (ε : ℂ) :
    rhoPlus ξ m n ε = 1 := by
  rw [rhoPlus_def, Finset.Icc_eq_empty_of_lt h, Finset.prod_empty]

/-- Diagonal value `rhoPlus ξ m m ε = ε + ξ ⟨m - 1, _⟩` for `1 ≤ m ≤ k`. -/
@[simp]
theorem rhoPlus_self {k : ℕ} (ξ : Fin k → ℂ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (ε : ℂ) :
    rhoPlus ξ m m ε = ε + ξ ⟨m - 1, by lia⟩ := by
  have hfilt : Finset.univ.filter (fun j : Fin k ↦ m ≤ j.1 + 1 ∧ j.1 + 1 ≤ m) =
      {⟨m - 1, by lia⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    constructor <;> intro hj <;> lia
  rw [rhoPlus_def, Finset.Icc_self, Finset.prod_singleton, hfilt, Finset.sum_singleton]

/-- Right step recurrence for `rhoPlus` when `m ≤ n + 1`. -/
theorem rhoPlus_succ_right {k : ℕ} (ξ : Fin k → ℂ) {m n : ℕ} (h : m ≤ n + 1) (ε : ℂ) :
    rhoPlus ξ m (n + 1) ε = rhoPlus ξ m n ε *
      (ε + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m ≤ j.1 + 1 ∧ j.1 + 1 ≤ n + 1), ξ j) := by
  rw [rhoPlus_def, Finset.prod_Icc_succ_top h, ← rhoPlus_def]

/-- Backward signed product polynomial `ρ^-_{m, n, ε}(ξ)` (with 1-indexed `m, n : ℕ`, equal to `1`
when `n < m`). -/
def rhoMinus {k : ℕ} (ξ : Fin k → ℂ) (m n : ℕ) (ε : ℂ) : ℂ :=
  if n < m then 1
  else (-1 : ℂ) ^ (n - m + 1) *
    ∏ r ∈ Finset.Icc m n,
      (ε + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1 + 1 ∧ j.1 + 1 ≤ n), ξ j)

/-- Definitional equation for `rhoMinus`. -/
theorem rhoMinus_def {k : ℕ} (ξ : Fin k → ℂ) (m n : ℕ) (ε : ℂ) :
    rhoMinus ξ m n ε =
      if n < m then 1
      else (-1 : ℂ) ^ (n - m + 1) *
        ∏ r ∈ Finset.Icc m n,
          (ε + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ r ≤ j.1 + 1 ∧ j.1 + 1 ≤ n), ξ j) := by
  rfl

/-- Empty-range value `rhoMinus ξ m n ε = 1` when `n < m`. -/
@[simp]
theorem rhoMinus_of_lt {k : ℕ} (ξ : Fin k → ℂ) {m n : ℕ} (h : n < m) (ε : ℂ) :
    rhoMinus ξ m n ε = 1 := by
  rw [rhoMinus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Diagonal value `rhoMinus ξ m m ε = -(ε + ξ ⟨m - 1, _⟩)` for `1 ≤ m ≤ k`. -/
@[simp]
theorem rhoMinus_self {k : ℕ} (ξ : Fin k → ℂ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (ε : ℂ) :
    rhoMinus ξ m m ε = -(ε + ξ ⟨m - 1, by lia⟩) := by
  have hfilt : Finset.univ.filter (fun j : Fin k ↦ m ≤ j.1 + 1 ∧ j.1 + 1 ≤ m) =
      {⟨m - 1, by lia⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    constructor <;> intro hj <;> lia
  rw [rhoMinus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by lia)), Nat.sub_self, zero_add,
    pow_one, Finset.Icc_self, Finset.prod_singleton, hfilt, Finset.sum_singleton, neg_one_mul]

/-- Left step recurrence for `rhoMinus` when `m ≤ n`. -/
theorem rhoMinus_eq_neg_mul_succ {k : ℕ} (ξ : Fin k → ℂ) {m n : ℕ} (h : m ≤ n) (ε : ℂ) :
    rhoMinus ξ m n ε =
      -(ε + ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ m ≤ j.1 + 1 ∧ j.1 + 1 ≤ n), ξ j) *
        rhoMinus ξ (m + 1) n ε := by
  rw [rhoMinus_def, ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by lia))]
  by_cases hmn : m = n
  · subst hmn
    simp only [Nat.sub_self, zero_add, pow_one, Finset.Icc_self, Finset.prod_singleton,
      rhoMinus_of_lt _ (Nat.lt_succ_self m), mul_one, neg_one_mul]
  · have hlt : m + 1 ≤ n := by lia
    have hsplit : Finset.Icc m n = insert m (Finset.Icc (m + 1) n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hnot : m ∉ Finset.Icc (m + 1) n := by simp
    rw [hsplit, Finset.prod_insert hnot, rhoMinus_def,
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by lia)),
      show n - m + 1 = (n - (m + 1) + 1) + 1 by lia, pow_succ']
    ring

/-- Operator `Φ̂_k(μ_b) = Φ_k(λ_{b_1}, …, λ_{b_k}) • (adHam μ^{b_1} ⋯ adHam μ^{b_k})`. -/
noncomputable def phiHatMu {k : ℕ} (b : Fin k → ℕ × ℕ) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  PhiFunc (fun j ↦ eigenvalue (b j)) • adHamMuProd b

/-- Definitional equation for `phiHatMu`. -/
theorem phiHatMu_def {k : ℕ} (b : Fin k → ℕ × ℕ) :
    phiHatMu b = PhiFunc (fun j ↦ eigenvalue (b j)) • adHamMuProd b := by rfl

/-- Evaluation of `phiHatMu b` on a power series `φ`. -/
@[simp, grind =]
theorem phiHatMu_apply {k : ℕ} (b : Fin k → ℕ × ℕ) (φ : MvPowerSeries (Fin 2) ℂ) :
    phiHatMu b φ = PhiFunc (fun j ↦ eigenvalue (b j)) • adHamMuProd b φ := by rfl

/-- Empty-tuple value `phiHatMu b = 1`. -/
@[simp]
theorem phiHatMu_zero (b : Fin 0 → ℕ × ℕ) : phiHatMu b = 1 := by
  rw [phiHatMu_def, PhiFunc_zero, adHamMuProd_zero, one_smul]

/-!
### 3. Symmetrization `Ψ̂_k`, Prepartitions `Par_n^{k, κ}`, and Resonance Operators `P_{T, b}`
-/

/-- Symmetrized operator `Ψ̂_k(μ_b) = ∑_{σ ∈ S_k} Φ̂_k(μ_{σ(b)})`. -/
noncomputable def psiHatMu {k : ℕ} (b : Fin k → ℕ × ℕ) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  ∑ σ : Equiv.Perm (Fin k), phiHatMu (fun j ↦ b (σ j))

/-- Definitional equation for `psiHatMu`. -/
theorem psiHatMu_def {k : ℕ} (b : Fin k → ℕ × ℕ) :
    psiHatMu b = ∑ σ : Equiv.Perm (Fin k), phiHatMu (fun j ↦ b (σ j)) := by rfl

/-- Evaluation of `psiHatMu b` on a power series `φ`. -/
theorem psiHatMu_apply {k : ℕ} (b : Fin k → ℕ × ℕ) (φ : MvPowerSeries (Fin 2) ℂ) :
    psiHatMu b φ = ∑ σ : Equiv.Perm (Fin k), phiHatMu (fun j ↦ b (σ j)) φ := by
  rw [psiHatMu_def, LinearMap.sum_apply]

/-- Empty-tuple value `psiHatMu b = 1`. -/
@[simp]
theorem psiHatMu_zero (b : Fin 0 → ℕ × ℕ) : psiHatMu b = 1 := by
  rw [psiHatMu_def]
  simp

/-- Integer skew product `u ∧ v = u₁ v₂ - u₂ v₁` on `ℤ × ℤ`. -/
def wedgeInt (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

/-- Definitional equation for `wedgeInt`. -/
theorem wedgeInt_def (u v : ℤ × ℤ) : wedgeInt u v = u.1 * v.2 - u.2 * v.1 := by rfl

/-- Evaluation formula for `wedgeInt`. -/
@[simp, grind =]
theorem wedgeInt_apply (u v : ℤ × ℤ) : wedgeInt u v = u.1 * v.2 - u.2 * v.1 := by rfl

/-- Shifted exponent sum `⟨b⟩_K = ∑_{j ∈ K} (b_j - (1, 1))` in `ℤ × ℤ`. -/
def shiftedSum {k : ℕ} (b : Fin k → ℕ × ℕ) (K : Finset (Fin k)) : ℤ × ℤ :=
  (∑ j ∈ K, (((b j).1 : ℤ) - 1), ∑ j ∈ K, (((b j).2 : ℤ) - 1))

/-- Definitional equation for `shiftedSum`. -/
theorem shiftedSum_def {k : ℕ} (b : Fin k → ℕ × ℕ) (K : Finset (Fin k)) :
    shiftedSum b K = (∑ j ∈ K, (((b j).1 : ℤ) - 1), ∑ j ∈ K, (((b j).2 : ℤ) - 1)) := by rfl

/-- Evaluation formula for `shiftedSum`. -/
@[simp, grind =]
theorem shiftedSum_apply {k : ℕ} (b : Fin k → ℕ × ℕ) (K : Finset (Fin k)) :
    shiftedSum b K = (∑ j ∈ K, (((b j).1 : ℤ) - 1), ∑ j ∈ K, (((b j).2 : ℤ) - 1)) := by rfl

/-- Total shifted multidegree `⟨b⟩ = ⟨b⟩_{univ}` in `ℤ × ℤ`. -/
def shiftedTotal {k : ℕ} (b : Fin k → ℕ × ℕ) : ℤ × ℤ :=
  shiftedSum b Finset.univ

/-- Definitional equation for `shiftedTotal`. -/
theorem shiftedTotal_def {k : ℕ} (b : Fin k → ℕ × ℕ) :
    shiftedTotal b = shiftedSum b Finset.univ := by rfl

/-- Evaluation formula for `shiftedTotal`. -/
@[simp, grind =]
theorem shiftedTotal_apply {k : ℕ} (b : Fin k → ℕ × ℕ) :
    shiftedTotal b = (∑ j : Fin k, (((b j).1 : ℤ) - 1), ∑ j : Fin k, (((b j).2 : ℤ) - 1)) := by
  rfl

/-- Set `Par_n^{k, κ}` of `n`-block prepartitions of `Fin k` of total cardinality `κ`, canonically
ordered by increasing minimum element of `A'_s ∪ A''_s` so each unordered collection of `n`
disjoint blocks `(A'_s, A''_s)` (`A'_s ≠ ∅`) is represented uniquely. -/
def prepartitionSet (k n κ : ℕ) : Finset (Fin n → Finset (Fin k) × Finset (Fin k)) :=
  Finset.univ.filter fun T ↦
    (∀ s : Fin n, (T s).1.Nonempty) ∧
    (∀ s : Fin n, Disjoint (T s).1 (T s).2) ∧
    (∀ s₁ s₂ : Fin n, s₁ ≠ s₂ → Disjoint ((T s₁).1 ∪ (T s₁).2) ((T s₂).1 ∪ (T s₂).2)) ∧
    (Finset.univ.biUnion fun s : Fin n ↦ (T s).1 ∪ (T s).2).card = κ ∧
    (∀ s₁ s₂ : Fin n, s₁ < s₂ →
      Finset.min ((T s₁).1 ∪ (T s₁).2) < Finset.min ((T s₂).1 ∪ (T s₂).2))

/-- Membership characterization for `prepartitionSet`. -/
@[simp, grind =]
theorem mem_prepartitionSet_iff {k n κ : ℕ} {T : Fin n → Finset (Fin k) × Finset (Fin k)} :
    T ∈ prepartitionSet k n κ ↔
      (∀ s : Fin n, (T s).1.Nonempty) ∧
      (∀ s : Fin n, Disjoint (T s).1 (T s).2) ∧
      (∀ s₁ s₂ : Fin n, s₁ ≠ s₂ → Disjoint ((T s₁).1 ∪ (T s₁).2) ((T s₂).1 ∪ (T s₂).2)) ∧
      (Finset.univ.biUnion fun s : Fin n ↦ (T s).1 ∪ (T s).2).card = κ ∧
      (∀ s₁ s₂ : Fin n, s₁ < s₂ →
        Finset.min ((T s₁).1 ∪ (T s₁).2) < Finset.min ((T s₂).1 ∪ (T s₂).2)) := by
  simp [prepartitionSet]

/-- Compatibility predicate `b ⊢ T`: `(1, 1) ∧ ⟨b⟩_{A'_s} = 0` for every block `s`. -/
def IsCompatible {k n : ℕ} (b : Fin k → ℕ × ℕ)
    (T : Fin n → Finset (Fin k) × Finset (Fin k)) : Prop :=
  ∀ s : Fin n, wedgeInt (1, 1) (shiftedSum b (T s).1) = 0

/-- Definitional equation for `IsCompatible`. -/
theorem isCompatible_def {k n : ℕ} (b : Fin k → ℕ × ℕ)
    (T : Fin n → Finset (Fin k) × Finset (Fin k)) :
    IsCompatible b T = ∀ s : Fin n, wedgeInt (1, 1) (shiftedSum b (T s).1) = 0 := by rfl

/-- Characterization of `IsCompatible`. -/
@[simp, grind =]
theorem isCompatible_iff {k n : ℕ} {b : Fin k → ℕ × ℕ}
    {T : Fin n → Finset (Fin k) × Finset (Fin k)} :
    IsCompatible b T ↔ ∀ s : Fin n, wedgeInt (1, 1) (shiftedSum b (T s).1) = 0 := by exact Iff.rfl

/-- Resonance scalar `α_{K, L, b} = (-1)^{#K - 1} (d + #K)_{#K + #L - 1} / (2π)^{#K + #L - 1}`
where `⟨b⟩_K = (d, d)` (so `∑_{j ∈ K} b_j = (d + #K, d + #K)`). -/
noncomputable def alphaBlock {k : ℕ} (K L : Finset (Fin k)) (b : Fin k → ℕ × ℕ) : ℂ :=
  if K.Nonempty ∧ (shiftedSum b K).1 = (shiftedSum b K).2 ∧ 1 ≤ (shiftedSum b K).1 then
    let d : ℕ := (shiftedSum b K).1.toNat
    ((-1 : ℂ) ^ (K.card - 1)) *
      ((Nat.descFactorial (d + K.card) (K.card + L.card - 1) : ℕ) : ℂ) /
      (((2 * Real.pi : ℝ) : ℂ) ^ (K.card + L.card - 1))
  else 0

/-- Definitional equation for `alphaBlock`. -/
theorem alphaBlock_def {k : ℕ} (K L : Finset (Fin k)) (b : Fin k → ℕ × ℕ) :
    alphaBlock K L b =
      if K.Nonempty ∧ (shiftedSum b K).1 = (shiftedSum b K).2 ∧ 1 ≤ (shiftedSum b K).1 then
        let d : ℕ := (shiftedSum b K).1.toNat
        ((-1 : ℂ) ^ (K.card - 1)) *
          ((Nat.descFactorial (d + K.card) (K.card + L.card - 1) : ℕ) : ℂ) /
          (((2 * Real.pi : ℝ) : ℂ) ^ (K.card + L.card - 1))
      else 0 := by rfl

/-- Vanishing of `alphaBlock` when the first block `K` is empty. -/
@[simp]
theorem alphaBlock_empty {k : ℕ} (L : Finset (Fin k)) (b : Fin k → ℕ × ℕ) :
    alphaBlock ∅ L b = 0 := by
  simp [alphaBlock_def]

/-- Shifted monomial `μ^{u + (1, 1)}` for `u : ℤ × ℤ` (zero when `u.1 + 1 < 0` or `u.2 + 1 < 0`). -/
noncomputable def muShifted (u : ℤ × ℤ) : MvPowerSeries (Fin 2) ℂ :=
  if 0 ≤ u.1 + 1 ∧ 0 ≤ u.2 + 1 then mu ((u.1 + 1).toNat, (u.2 + 1).toNat) else 0

/-- Definitional equation for `muShifted`. -/
theorem muShifted_def (u : ℤ × ℤ) :
    muShifted u =
      if 0 ≤ u.1 + 1 ∧ 0 ≤ u.2 + 1 then mu ((u.1 + 1).toNat, (u.2 + 1).toNat) else 0 := by rfl

/-- Explicit monomial formula for `muShifted u` when both components of `u + (1, 1)` are
nonnegative. -/
@[simp]
theorem muShifted_of_nonneg {u : ℤ × ℤ} (h1 : 0 ≤ u.1 + 1) (h2 : 0 ≤ u.2 + 1) :
    muShifted u = mu ((u.1 + 1).toNat, (u.2 + 1).toNat) := by
  rw [muShifted_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]

/-- Vanishing of `muShifted u` outside the shifted quadrant `0 ≤ u + (1, 1)`. -/
theorem muShifted_of_lt {u : ℤ × ℤ} (h : u.1 + 1 < 0 ∨ u.2 + 1 < 0) :
    muShifted u = 0 := by
  rw [muShifted_def, ite_eq_right_iff.mpr fun hc ↦ by rcases h with h1 | h2 <;> lia]

/-- Natural-number specialization `muShifted (a, b) = mu (a + 1, b + 1)`. -/
theorem muShifted_nat (a b : ℕ) :
    muShifted ((a : ℤ), (b : ℤ)) = mu (a + 1, b + 1) := by
  rw [muShifted_of_nonneg (by lia) (by lia)]
  congr 1

/-- Single-block resonance operator
`P_{K, L, b} = α_{K, L, b} • adHam(μ^{⟨b⟩_{K ∪ L} + (1, 1)})`. -/
noncomputable def PBlock {k : ℕ} (K L : Finset (Fin k)) (b : Fin k → ℕ × ℕ) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  alphaBlock K L b • adHam (muShifted (shiftedSum b (K ∪ L)))

/-- Definitional equation for `PBlock`. -/
theorem PBlock_def {k : ℕ} (K L : Finset (Fin k)) (b : Fin k → ℕ × ℕ) :
    PBlock K L b = alphaBlock K L b • adHam (muShifted (shiftedSum b (K ∪ L))) := by rfl

/-- Evaluation of `PBlock K L b` on a power series `φ`. -/
theorem PBlock_apply {k : ℕ} (K L : Finset (Fin k)) (b : Fin k → ℕ × ℕ)
    (φ : MvPowerSeries (Fin 2) ℂ) :
    PBlock K L b φ = alphaBlock K L b • adHam (muShifted (shiftedSum b (K ∪ L))) φ := by
  rw [PBlock_def, LinearMap.smul_apply]

/-- Vanishing of `PBlock` when the first block `K` is empty. -/
@[simp]
theorem PBlock_empty {k : ℕ} (L : Finset (Fin k)) (b : Fin k → ℕ × ℕ) :
    PBlock ∅ L b = 0 := by
  rw [PBlock_def, alphaBlock_empty, zero_smul]

/-- Symmetrized operator product `symm(F_1, …, F_n) = (1 / n!) ∑_{σ ∈ S_n} F_{σ(1)} ⋯ F_{σ(n)}`. -/
noncomputable def symmOp {n : ℕ} (F : Fin n → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  ((Nat.factorial n : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i ↦ F (σ i)).prod

/-- Definitional equation for `symmOp`. -/
theorem symmOp_def {n : ℕ} (F : Fin n → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    symmOp F =
      ((Nat.factorial n : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i ↦ F (σ i)).prod := by rfl

/-- Evaluation of `symmOp F` on a power series `φ`. -/
theorem symmOp_apply {n : ℕ} (F : Fin n → Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (φ : MvPowerSeries (Fin 2) ℂ) :
    symmOp F φ =
      ((Nat.factorial n : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i ↦ F (σ i)).prod φ := by
  rw [symmOp_def, LinearMap.smul_apply, LinearMap.sum_apply]

/-- Empty symmetrized product equals the identity endomorphism. -/
@[simp]
theorem symmOp_zero (F : Fin 0 → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    symmOp F = 1 := by
  rw [symmOp_def]
  simp

/-- Singleton symmetrized product equals `F 0`. -/
@[simp]
theorem symmOp_one (F : Fin 1 → Module.End ℂ (MvPowerSeries (Fin 2) ℂ)) :
    symmOp F = F 0 := by
  rw [symmOp_def]
  simp [List.ofFn_succ]

/-- Prepartition resonance operator `P_{T, b} = symm(P_{A'_1, A''_1, b}, …, P_{A'_n, A''_n, b})`. -/
noncomputable def PTuple {k n : ℕ} (T : Fin n → Finset (Fin k) × Finset (Fin k))
    (b : Fin k → ℕ × ℕ) : Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  symmOp fun s ↦ PBlock (T s).1 (T s).2 b

/-- Definitional equation for `PTuple`. -/
theorem PTuple_def {k n : ℕ} (T : Fin n → Finset (Fin k) × Finset (Fin k))
    (b : Fin k → ℕ × ℕ) :
    PTuple T b = symmOp fun s ↦ PBlock (T s).1 (T s).2 b := by rfl

/-- Empty-prepartition resonance operator equals the identity endomorphism. -/
@[simp]
theorem PTuple_zero {k : ℕ} (T : Fin 0 → Finset (Fin k) × Finset (Fin k))
    (b : Fin k → ℕ × ℕ) :
    PTuple T b = 1 := by
  rw [PTuple_def, symmOp_zero]

/-- Singleton-prepartition resonance operator equals `PBlock (T 0).1 (T 0).2 b`. -/
@[simp]
theorem PTuple_one {k : ℕ} (T : Fin 1 → Finset (Fin k) × Finset (Fin k))
    (b : Fin k → ℕ × ℕ) :
    PTuple T b = PBlock (T 0).1 (T 0).2 b := by
  rw [PTuple_def, symmOp_one]

/-! ### 4. Homogeneous Components `W^b`, Operator `W`, `Σ̂^b_κ`, and `p_d` -/

/-- Finite set of `k`-tuples `β ∈ (ℤ_+^2)^k_*` with total shifted multidegree `⟨β⟩ = b`. -/
def shiftedTupleSet (b : ℤ × ℤ) (k : ℕ) : Finset (Fin k → ℕ × ℕ) :=
  if b.1 + b.2 < 0 then ∅
  else
    let B : ℕ := (b.1 + b.2).toNat + 2
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic B ×ˢ Finset.Iic B).filter
      fun β ↦ (∀ j : Fin k, 3 ≤ (β j).1 + (β j).2) ∧ shiftedTotal β = b

/-- Membership characterization for `shiftedTupleSet`. -/
@[simp, grind =]
theorem mem_shiftedTupleSet_iff {b : ℤ × ℤ} {k : ℕ} {β : Fin k → ℕ × ℕ} :
    β ∈ shiftedTupleSet b k ↔ IsHigherOrderTuple β ∧ shiftedTotal β = b := by
  unfold shiftedTupleSet
  split_ifs with hneg
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h3, htot⟩
    rw [isHigherOrderTuple_iff] at h3
    have hge : (0 : ℤ) ≤ ∑ j : Fin k, ((((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1)) :=
      Finset.sum_nonneg fun j _ ↦ by have := h3 j; lia
    rw [Finset.sum_add_distrib] at hge
    have h1 : (∑ j : Fin k, (((β j).1 : ℤ) - 1)) = b.1 := by
      simpa [shiftedTotal_apply] using congrArg Prod.fst htot
    have h2 : (∑ j : Fin k, (((β j).2 : ℤ) - 1)) = b.2 := by
      simpa [shiftedTotal_apply] using congrArg Prod.snd htot
    lia
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_Iic,
      isHigherOrderTuple_iff, and_iff_right_iff_imp]
    rintro ⟨h3, htot⟩ j
    have h1 : (∑ i : Fin k, (((β i).1 : ℤ) - 1)) = b.1 := by
      simpa [shiftedTotal_apply] using congrArg Prod.fst htot
    have h2 : (∑ i : Fin k, (((β i).2 : ℤ) - 1)) = b.2 := by
      simpa [shiftedTotal_apply] using congrArg Prod.snd htot
    have hj_le : (((β j).1 : ℤ) - 1) + (((β j).2 : ℤ) - 1) ≤ b.1 + b.2 := by
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      exact Finset.single_le_sum (f := fun i ↦ (((β i).1 : ℤ) - 1) + (((β i).2 : ℤ) - 1))
        (fun i _ ↦ by have := h3 i; lia) (Finset.mem_univ j)
    constructor <;> lia

/-- Homogeneous multidegree-`b` component `W^b` of the formal period-1 Lie operator `W`. -/
noncomputable def WComponent (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) :
    Module.End ℂ (MvPowerSeries (Fin 2) ℂ) :=
  if b.1 + b.2 ≤ 0 then 0
  else
    ∑ k ∈ Finset.Icc 1 (b.1 + b.2).toNat,
      ∑ β ∈ shiftedTupleSet b k, hProd H β • phiHatMu β

/-- Definitional equation for `WComponent`. -/
theorem WComponent_def (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) :
    WComponent H b =
      if b.1 + b.2 ≤ 0 then 0
      else
        ∑ k ∈ Finset.Icc 1 (b.1 + b.2).toNat,
          ∑ β ∈ shiftedTupleSet b k, hProd H β • phiHatMu β := by rfl

/-- Vanishing of `WComponent H b` whenever total shifted degree `b.1 + b.2 ≤ 0`. -/
@[simp]
theorem WComponent_of_nonpos (H : ℕ × ℕ → ℂ) {b : ℤ × ℤ} (hb : b.1 + b.2 ≤ 0) :
    WComponent H b = 0 := by
  rw [WComponent_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]

/-- Expansion of `WComponent H b` when `0 < b.1 + b.2`. -/
theorem WComponent_of_pos (H : ℕ × ℕ → ℂ) {b : ℤ × ℤ} (hb : 0 < b.1 + b.2) :
    WComponent H b =
      ∑ k ∈ Finset.Icc 1 (b.1 + b.2).toNat,
        ∑ β ∈ shiftedTupleSet b k, hProd H β • phiHatMu β := by
  rw [WComponent_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by lia))]

/-- Evaluation of `WComponent H b` on a power series `φ`. -/
theorem WComponent_apply (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (φ : MvPowerSeries (Fin 2) ℂ) :
    WComponent H b φ =
      if b.1 + b.2 ≤ 0 then 0
      else
        ∑ k ∈ Finset.Icc 1 (b.1 + b.2).toNat,
          ∑ β ∈ shiftedTupleSet b k, hProd H β • phiHatMu β φ := by
  rw [WComponent_def]
  split_ifs
  · rfl
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply]

/-- Finite support box of shifted multidegrees `b` that can contribute to output exponent `d`. -/
def activeShiftBox (d : Fin 2 →₀ ℕ) : Finset (ℤ × ℤ) :=
  let N : ℤ := (d 0 + d 1 : ℕ)
  Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N

/-- Definitional equation for `activeShiftBox`. -/
theorem activeShiftBox_def (d : Fin 2 →₀ ℕ) :
    activeShiftBox d =
      Finset.Icc (-((d 0 + d 1 : ℕ) : ℤ)) (d 0 + d 1 : ℕ) ×ˢ
        Finset.Icc (-((d 0 + d 1 : ℕ) : ℤ)) (d 0 + d 1 : ℕ) := by rfl

/-- Membership characterization for `activeShiftBox`. -/
@[simp, grind =]
theorem mem_activeShiftBox_iff {d : Fin 2 →₀ ℕ} {b : ℤ × ℤ} :
    b ∈ activeShiftBox d ↔
      -((d 0 + d 1 : ℕ) : ℤ) ≤ b.1 ∧ b.1 ≤ (d 0 + d 1 : ℕ) ∧
      -((d 0 + d 1 : ℕ) : ℤ) ≤ b.2 ∧ b.2 ≤ (d 0 + d 1 : ℕ) := by
  simp [activeShiftBox_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Total formal Lie-series operator `W = ∑_{b ∈ ℤ × ℤ} W^b` on `ℂ[[z, z̄]]`. -/
noncomputable def WOp (H : ℕ × ℕ → ℂ) : Module.End ℂ (MvPowerSeries (Fin 2) ℂ) where
  toFun φ := fun d ↦ ∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b φ)
  map_add' φ ψ := by
    ext d
    change ∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b (φ + ψ)) =
      (∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b φ)) +
        ∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b ψ)
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext d
    change ∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b (c • φ)) =
      c * ∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b φ)
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]

/-- Evaluation formula for `WOp H` applied to a power series `φ`. -/
theorem WOp_apply (H : ℕ × ℕ → ℂ) (φ : MvPowerSeries (Fin 2) ℂ) :
    WOp H φ = fun d ↦ ∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b φ) := by rfl

/-- Coefficient formula for `WOp H φ`. -/
@[simp, grind =]
theorem coeff_WOp (H : ℕ × ℕ → ℂ) (φ : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (WOp H φ) =
      ∑ b ∈ activeShiftBox d, MvPowerSeries.coeff d (WComponent H b φ) := by rfl

/-- Shifted Taylor-monomial sum `Σ̂^b_κ` (`Σ̂^{(0,0)}_0 = 1`, `Σ̂^b_0 = 0` for `b ≠ (0, 0)`). -/
noncomputable def sigmaHat (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ : ℕ) : ℂ :=
  if κ = 0 then
    if b = (0, 0) then 1 else 0
  else
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ κ * ∑ β ∈ shiftedTupleSet b κ, hProd H β

/-- Definitional equation for `sigmaHat`. -/
theorem sigmaHat_def (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) (κ : ℕ) :
    sigmaHat H b κ =
      if κ = 0 then
        if b = (0, 0) then 1 else 0
      else
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ κ * ∑ β ∈ shiftedTupleSet b κ, hProd H β := by rfl

/-- Base value `sigmaHat H (0, 0) 0 = 1`. -/
@[simp]
theorem sigmaHat_zero_zero (H : ℕ × ℕ → ℂ) : sigmaHat H (0, 0) 0 = 1 := by
  simp [sigmaHat_def]

/-- Vanishing `sigmaHat H b 0 = 0` for nonzero shifted multidegree `b ≠ (0, 0)`. -/
@[simp]
theorem sigmaHat_zero_of_ne (H : ℕ × ℕ → ℂ) {b : ℤ × ℤ} (hb : b ≠ (0, 0)) :
    sigmaHat H b 0 = 0 := by
  simp [sigmaHat_def, hb]

/-- Formula for `sigmaHat H b κ` when `κ ≠ 0`. -/
theorem sigmaHat_of_ne_zero (H : ℕ × ℕ → ℂ) (b : ℤ × ℤ) {κ : ℕ} (hκ : κ ≠ 0) :
    sigmaHat H b κ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ κ * ∑ β ∈ shiftedTupleSet b κ, hProd H β := by
  rw [sigmaHat_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hκ)]

/-- Diagonal identity `Σ̂^{(d, d)}_s = Σ^d_s` for all `d ≥ 1` and `s ≥ 1`. -/
theorem sigmaHat_diag_eq_sigmaSum (H : ℕ × ℕ → ℂ) (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    sigmaHat H (d, d) s = sigmaSum H d s := by
  have hs0 : s ≠ 0 := by lia
  rw [sigmaHat_of_ne_zero H (d, d) hs0, sigmaSum_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext β
  rw [mem_shiftedTupleSet_iff, mem_sigmaIndexSet_iff]
  simp only [isHigherOrderTuple_iff, shiftedTotal_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Prod.ext_iff]
  constructor <;> rintro ⟨h3, h1, h2⟩ <;> refine ⟨h3, ?_, ?_⟩
  · have : (∑ j : Fin s, ((β j).1 : ℤ)) = (d : ℤ) + (s : ℤ) := by lia
    exact_mod_cast this
  · have : (∑ j : Fin s, ((β j).2 : ℤ)) = (d : ℤ) + (s : ℤ) := by lia
    exact_mod_cast this
  · have : (∑ j : Fin s, ((β j).1 : ℤ)) = (d : ℤ) + (s : ℤ) := by exact_mod_cast h1
    lia
  · have : (∑ j : Fin s, ((β j).2 : ℤ)) = (d : ℤ) + (s : ℤ) := by exact_mod_cast h2
    lia

/-- Algebraic isochronicity quantity
`p_d = ∑_{s=1}^{2d} (-1)^{s-1} (d + s)! / (s! (d + 1)!) Σ̂^{(d,d)}_s`. -/
noncomputable def pCoeff (H : ℕ × ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s * sigmaHat H (d, d) s

/-- Definitional equation for `pCoeff`. -/
theorem pCoeff_def (H : ℕ × ℕ → ℂ) (d : ℕ) :
    pCoeff H d = ∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s * sigmaHat H (d, d) s := by
  rfl

/-- Expansion of `pCoeff H d` as a weighted sum of Taylor-monomial sums `sigmaSum H d s`. -/
theorem pCoeff_eq_sum_sigmaSum (H : ℕ × ℕ → ℂ) (d : ℕ) :
    pCoeff H d = ∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s * sigmaSum H d s := by
  rw [pCoeff_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [sigmaHat_diag_eq_sigmaSum H d (Finset.mem_Icc.mp hs).1]

/-- Vanishing of `p_d` for all `d ≥ 1` is equivalent to `IsochronicityConditions H`. -/
theorem forall_pCoeff_eq_zero_iff (H : ℕ × ℕ → ℂ) :
    (∀ d ≥ 1, pCoeff H d = 0) ↔ IsochronicityConditions H := by
  simp_rw [pCoeff_eq_sum_sigmaSum, isochronicityConditions_iff]

end Papers.arxiv_2112_15063
