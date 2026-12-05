module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Hu, Kade Head-Marsden, David A.
   Mazziotti, Prineha Narang, Sabre Kais, "A general quantum algorithm for open quantum dynamics
   demonstrated with the Fenna-Matthews-Olson complex", arXiv:2101.05287,
   https://arxiv.org/abs/2101.05287, DOI: https://doi.org/10.22331/q-2022-05-30-726. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2101_05287.KrausLindblad
import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Analysis.Matrix.PosDef

/-!
# Fenna–Matthews–Olson (FMO) Complex Open Quantum Dynamics Model

Formalizes the 5-state Fenna–Matthews–Olson (FMO) photosynthetic complex model in
`arXiv:2101.05287` (Main Text Eqs. 9–11, `main.tex:149-176`; Methods, `main.tex:223-226`;
SI Section S3, Eq. S14 & Table 1, `main.tex:380-400`; SI Section S6, `main.tex:441-451`):

* 5-state basis (`Fin 5`): `0` (ground state `|0⟩`), `1, 2, 3` (chromophores 1–3), `4` (sink `|4⟩`).
* General single-excitation FMO Hamiltonian (Eq. 9, `main.tex:150`) and the concrete numerical
  Hamiltonian `H_FMO` in eV (Eq. S14, `main.tex:384`), proving Hermiticity and exact ground/sink
  decoupling.
* Seven Lindblad jump operators (dephasing `L₁–L₃`, dissipation `L₄–L₆`, sink `L₇`, Eq. 10,
  `main.tex:155-160`), equivalence between the folded-rate and rate-separated Lindblad dissipators,
  and closed-form diagonal jump sum `∑_{k=1}^7 L_kᴴ L_k`.
* Eight FMO Kraus operators (Eq. 11, `main.tex:162-175`) with explicit diagonal `M₀`: exact
  equality with `CFC.sqrt (I - ∑_{k>0} M_kᴴ M_k)`, exact trace preservation for both dissipative
  and coherent-plus-dissipative (`e^{-i H δt} M_k`) channels, and global continuum convergence
  `(ℰ_{t/S})^[S](ρ₀) → exp(t ℒ_H)(ρ₀)` as `S → ∞`.
* Ground-state and sink-state trapping/monotonicity, algebraic sparsity and closed-group product
  reduction laws (Methods, `main.tex:225`), Table 1 physical parameter admissibility, unreduced
  6-step term count `8^6 = 262144` (`fmoPaper_six_step_word_card`, `main.tex:176`), and
  10-dimensional unitary dilation embedding in 4 qubits (`fmoPaper_dilation_dim`, `main.tex:451`).
-/

public section

namespace Papers.arxiv_2101_05287

open Matrix Finset Filter Topology Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section RankOneBasis

/-- Rank-one matrix unit `|a⟩⟨b|` on the 5-state FMO Hilbert space `Fin 5`. -/
@[expose] def ketBra5 (a b : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- Adjoint of a rank-one matrix unit: `(|a⟩⟨b|)ᴴ = |b⟩⟨a|`. -/
theorem ketBra5_conjTranspose (a b : Fin 5) : (ketBra5 a b)ᴴ = ketBra5 b a := by
  ext i j
  by_cases h : i = b ∧ j = a <;> simp [ketBra5, Matrix.conjTranspose_apply, h, and_comm]

/-- Multiplication law for rank-one matrix units: `|a⟩⟨b| * |c⟩⟨d| = δ_{bc} |a⟩⟨d|`. -/
theorem ketBra5_mul_ketBra5 (a b c d : Fin 5) :
    ketBra5 a b * ketBra5 c d = if b = c then ketBra5 a d else 0 := by
  ext i j
  simp only [ketBra5, Matrix.mul_apply, Matrix.of_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = a <;> by_cases hj : j = d <;> simp [hi, hj]
    · intro k _ hk
      simp [hk]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkb : k = b
    · subst hkb
      simp [hbc]
    · simp [hkb]

/-- Sandwich action `|a⟩⟨b| * ρ * |c⟩⟨d|` extracts entry `ρ b c` at position `(a, d)`. -/
theorem ketBra5_mul_matrix_mul_ketBra5 (a b c d : Fin 5) (ρ : Matrix (Fin 5) (Fin 5) ℂ) :
    ketBra5 a b * ρ * ketBra5 c d = Matrix.of fun i j => if i = a ∧ j = d then ρ b c else 0 := by
  ext i j
  simp only [ketBra5, Matrix.mul_apply, Matrix.of_apply]
  have hinner : ∀ k : Fin 5,
      (∑ x : Fin 5, (if i = a ∧ x = b then (1 : ℂ) else 0) * ρ x k) =
        if i = a then ρ b k else 0 := by
    intro k
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = a <;> simp [hi]
    · intro x _ hx
      simp [hx]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  simp_rw [hinner]
  rw [Finset.sum_eq_single c]
  · by_cases hi : i = a <;> by_cases hj : j = d <;> simp [hi, hj]
  · intro k _ hk
    simp [hk]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

end RankOneBasis

section FMOHamiltonian

/-- General 5-state single-excitation FMO Hamiltonian
`H = ∑_i ω_i |i⟩⟨i| + ∑_{i < j} J_{ij} (|i⟩⟨j| + |j⟩⟨i|)` (Main Text Eq. 9, `main.tex:150`). -/
@[expose] def fmoHamiltonian (ω : Fin 5 → ℝ) (J : Fin 5 → Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  ∑ i : Fin 5, ((ω i : ℝ) : ℂ) • ketBra5 i i +
    ∑ i : Fin 5, ∑ j : Fin 5,
      if i < j then ((J i j : ℝ) : ℂ) • (ketBra5 i j + ketBra5 j i) else 0

/-- Entry formula for the general 5-state FMO Hamiltonian. -/
theorem fmoHamiltonian_apply (ω : Fin 5 → ℝ) (J : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) :
    fmoHamiltonian ω J a b =
      if a = b then ((ω a : ℝ) : ℂ)
      else if a < b then ((J a b : ℝ) : ℂ)
      else ((J b a : ℝ) : ℂ) := by
  rw [fmoHamiltonian, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  have hdiag : (∑ i : Fin 5, (((ω i : ℝ) : ℂ) • ketBra5 i i) a b) =
      if a = b then ((ω a : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single a]
    · simp [ketBra5, eq_comm]
    · intro i _ hi
      simp [ketBra5, Ne.symm hi]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hoff : (∑ i : Fin 5,
      (∑ j : Fin 5, if i < j then ((J i j : ℝ) : ℂ) • (ketBra5 i j + ketBra5 j i) else 0) a b) =
      if a = b then 0 else if a < b then ((J a b : ℝ) : ℂ) else ((J b a : ℝ) : ℂ) := by
    simp only [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · have hne : i ≠ j := ne_of_lt hij
        simp only [Matrix.smul_apply, Matrix.add_apply, ketBra5, Matrix.of_apply, smul_eq_mul]
        have h1 : ¬ (a = i ∧ a = j) := fun h => hne (h.1.symm.trans h.2)
        have h2 : ¬ (a = j ∧ a = i) := fun h => hne (h.2.symm.trans h.1)
        simp [h1, h2]
      · simp
    · simp only [hab, ↓reduceIte]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp only [hlt, ↓reduceIte]
            have hne : b ≠ a := ne_of_gt hlt
            simp [ketBra5, hne]
          · intro j _ hjb
            split_ifs with haj
            · simp [ketBra5, Ne.symm hjb, Ne.symm hab]
            · simp
          · intro hb
            exact absurd (Finset.mem_univ b) hb
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hij
          · have h1 : ¬ (a = i ∧ b = j) := fun h => hia h.1.symm
            have h2 : ¬ (a = j ∧ b = i) := fun h => by
              have hji : b < a := h.2 ▸ h.1 ▸ hij
              exact lt_asymm hlt hji
            simp [ketBra5, h1, h2]
          · simp
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · simp only [not_lt_of_gt hgt, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [hgt, ↓reduceIte]
            have hne : a ≠ b := ne_of_gt hgt
            simp [ketBra5, hne]
          · intro j _ hja
            split_ifs with hbj
            · simp [ketBra5, hab, Ne.symm hja]
            · simp
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        · intro i _ hib
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hij
          · have h1 : ¬ (a = i ∧ b = j) := fun h => by
              have hab' : a < b := h.1 ▸ h.2 ▸ hij
              exact lt_asymm hgt hab'
            have h2 : ¬ (a = j ∧ b = i) := fun h => hib h.2.symm
            simp [ketBra5, h1, h2]
          · simp
        · intro hb
          exact absurd (Finset.mem_univ b) hb
  rw [hdiag, hoff]
  split_ifs <;> simp

/-- Every 5-state FMO Hamiltonian with real site energies and real couplings is Hermitian. -/
theorem fmoHamiltonian_isHermitian (ω : Fin 5 → ℝ) (J : Fin 5 → Fin 5 → ℝ) :
    (fmoHamiltonian ω J).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, fmoHamiltonian_apply, fmoHamiltonian_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · have hba : b ≠ a := Ne.symm hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simp [hab, hba, hlt, not_lt_of_gt hlt]
    · simp [hab, hba, hgt, not_lt_of_gt hgt]

/-- Site energies (in eV) for the 3-chromophore FMO complex (SI Eq. S14, `main.tex:384`). -/
@[expose] noncomputable def fmoPaperOmega : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 267 / 10000
  | ⟨2, _⟩ => 273 / 10000
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0

/-- Inter-chromophore couplings (in eV) for the FMO complex (SI Eq. S14, `main.tex:384`). -/
@[expose] noncomputable def fmoPaperCoupling (i j : Fin 5) : ℝ :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -129 / 10000
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 632 / 1000000
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 404 / 100000
  else 0

/-- Concrete numerical FMO Hamiltonian `H_FMO` in eV (SI Eq. S14, `main.tex:384`). -/
@[expose] noncomputable def fmoPaperHamiltonian : Matrix (Fin 5) (Fin 5) ℂ :=
  fmoHamiltonian fmoPaperOmega fmoPaperCoupling

/-- The paper's numerical FMO Hamiltonian `H_FMO` is Hermitian. -/
theorem fmoPaperHamiltonian_isHermitian : fmoPaperHamiltonian.IsHermitian :=
  fmoHamiltonian_isHermitian fmoPaperOmega fmoPaperCoupling

/-- Verification of the chromophore-block entries of `H_FMO` (SI Eq. S14, `main.tex:384`). -/
theorem fmoPaperHamiltonian_chromophore_entries :
    fmoPaperHamiltonian 1 1 = ((267 / 10000 : ℝ) : ℂ) ∧
    fmoPaperHamiltonian 2 2 = ((273 / 10000 : ℝ) : ℂ) ∧
    fmoPaperHamiltonian 3 3 = 0 ∧
    fmoPaperHamiltonian 1 2 = ((-129 / 10000 : ℝ) : ℂ) ∧
    fmoPaperHamiltonian 2 1 = ((-129 / 10000 : ℝ) : ℂ) ∧
    fmoPaperHamiltonian 1 3 = ((632 / 1000000 : ℝ) : ℂ) ∧
    fmoPaperHamiltonian 3 1 = ((632 / 1000000 : ℝ) : ℂ) ∧
    fmoPaperHamiltonian 2 3 = ((404 / 100000 : ℝ) : ℂ) ∧
    fmoPaperHamiltonian 3 2 = ((404 / 100000 : ℝ) : ℂ) := by
  simp only [fmoPaperHamiltonian, fmoHamiltonian_apply, fmoPaperOmega, fmoPaperCoupling]
  norm_num

/-- In `H_FMO` (SI Eq. S14), both the ground state `|0⟩` and the sink state `|4⟩` are completely
decoupled from all states under the coherent Hamiltonian. -/
theorem fmoPaperHamiltonian_ground_sink_zero (i : Fin 5) :
    fmoPaperHamiltonian 0 i = 0 ∧ fmoPaperHamiltonian i 0 = 0 ∧
    fmoPaperHamiltonian 4 i = 0 ∧ fmoPaperHamiltonian i 4 = 0 := by
  fin_cases i <;>
    simp [fmoPaperHamiltonian, fmoHamiltonian_apply, fmoPaperOmega, fmoPaperCoupling]

end FMOHamiltonian

section FMOLindbladAndKraus

/-- Seven bare FMO jump operators (`main.tex:160`):
* `0, 1, 2`: dephasing `|1⟩⟨1|, |2⟩⟨2|, |3⟩⟨3|`
* `3, 4, 5`: dissipation `|0⟩⟨1|, |0⟩⟨2|, |0⟩⟨3|`
* `6`: sink trapping `|4⟩⟨3|`. -/
@[expose] def fmoBareJumps : Fin 7 → Matrix (Fin 5) (Fin 5) ℂ
  | ⟨0, _⟩ => ketBra5 1 1
  | ⟨1, _⟩ => ketBra5 2 2
  | ⟨2, _⟩ => ketBra5 3 3
  | ⟨3, _⟩ => ketBra5 0 1
  | ⟨4, _⟩ => ketBra5 0 2
  | ⟨5, _⟩ => ketBra5 0 3
  | ⟨6, _⟩ => ketBra5 4 3

/-- Physical rate vector `(α, α, α, β, β, β, γ)` associated with the seven FMO channels
(Table 1, `main.tex:160, 393-395`). -/
@[expose] def fmoRates (α β γ : ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => α
  | ⟨2, _⟩ => α
  | ⟨3, _⟩ => β
  | ⟨4, _⟩ => β
  | ⟨5, _⟩ => β
  | ⟨6, _⟩ => γ

/-- Nonnegativity of all seven FMO rates when `α, β, γ ≥ 0`. -/
theorem fmoRates_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (k : Fin 7) :
    0 ≤ fmoRates α β γ k := by
  fin_cases k <;> simpa [fmoRates]

/-- Seven rate-folded FMO Lindblad operators `L₁..L₇` exactly as defined in Main Text Eq. (10)
(`main.tex:155-160`). -/
@[expose] noncomputable def fmoLindbladOps (α β γ : ℝ) (k : Fin 7) : Matrix (Fin 5) (Fin 5) ℂ :=
  ((Real.sqrt (fmoRates α β γ k) : ℝ) : ℂ) • fmoBareJumps k

/-- Equivalence between the rate-folded FMO Lindblad dissipator (Eq. 10, `main.tex:155-158`) and
the rate-separated form `lindbladDissipator (fmoRates α β γ) fmoBareJumps`. -/
theorem lindbladDissipator_fmoLindbladOps_eq {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ρ : Matrix (Fin 5) (Fin 5) ℂ) :
    lindbladDissipator (fun _ : Fin 7 => (1 : ℝ)) (fmoLindbladOps α β γ) ρ =
      lindbladDissipator (fmoRates α β γ) fmoBareJumps ρ := by
  rw [lindbladDissipator_eq_sum, lindbladDissipator_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hr : 0 ≤ fmoRates α β γ k := fmoRates_nonneg hα hβ hγ k
  have hsq : ((Real.sqrt (fmoRates α β γ k) : ℝ) : ℂ) *
      ((Real.sqrt (fmoRates α β γ k) : ℝ) : ℂ) = ((fmoRates α β γ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  simp only [fmoLindbladOps, Complex.ofReal_one, anticommutator_eq_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq, smul_sub, smul_add]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Closed-form diagonal jump sum `∑_{k=1}^7 γ_k L_kᴴ L_k` for the FMO model:
`diag(0, α + β, α + β, α + β + γ, 0)`. -/
theorem fmoJumpSum_eq_diagonal (α β γ : ℝ) :
    jumpSum (fmoRates α β γ) fmoBareJumps =
      Matrix.diagonal fun i : Fin 5 =>
        match i with
        | ⟨0, _⟩ => (0 : ℂ)
        | ⟨1, _⟩ => ((α + β : ℝ) : ℂ)
        | ⟨2, _⟩ => ((α + β : ℝ) : ℂ)
        | ⟨3, _⟩ => ((α + β + γ : ℝ) : ℂ)
        | ⟨4, _⟩ => (0 : ℂ) := by
  rw [jumpSum_eq_sum, Fin.sum_univ_seven]
  simp only [fmoRates, fmoBareJumps, ketBra5_conjTranspose, ketBra5_mul_ketBra5, ↓reduceIte]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ketBra5, Matrix.diagonal]

/-- Explicit diagonal entries `1 - δt (∑_{k>0} γ_k L_kᴴ L_k)_{ii}` under the square root of `M₀`
(Main Text Eq. 11, `main.tex:173`). -/
@[expose] def fmoDiagWeight (α β γ dt : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 - (α + β) * dt
  | ⟨2, _⟩ => 1 - (α + β) * dt
  | ⟨3, _⟩ => 1 - (α + β + γ) * dt
  | ⟨4, _⟩ => 1

/-- Nonnegativity of every diagonal weight in `M₀` whenever `γ, dt ≥ 0` and
`(α + β + γ) * dt ≤ 1`. -/
theorem fmoDiagWeight_nonneg {α β γ dt : ℝ} (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hbound : (α + β + γ) * dt ≤ 1) (i : Fin 5) :
    0 ≤ fmoDiagWeight α β γ dt i := by
  fin_cases i <;> simp only [fmoDiagWeight] <;> nlinarith

/-- Explicit diagonal form of `I - δt ∑_{k=1}^7 γ_k L_kᴴ L_k`. -/
theorem one_sub_smul_fmoJumpSum_eq_diagonal (α β γ dt : ℝ) :
    1 - (dt : ℂ) • jumpSum (fmoRates α β γ) fmoBareJumps =
      Matrix.diagonal fun i : Fin 5 => ((fmoDiagWeight α β γ dt i : ℝ) : ℂ) := by
  rw [fmoJumpSum_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fmoDiagWeight, Matrix.diagonal] <;> ring

/-- Explicit closed-form diagonal no-jump FMO Kraus operator
`M₀ = diag(1, √(1-(α+β)δt), √(1-(α+β)δt), √(1-(α+β+γ)δt), 1)` (Eq. 11, `main.tex:173`). -/
@[expose] noncomputable def fmoKrausZero (α β γ dt : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal fun i : Fin 5 => ((Real.sqrt (fmoDiagWeight α β γ dt i) : ℝ) : ℂ)

/-- The explicit diagonal operator `fmoKrausZero` agrees identically with the spectral matrix
square root `eulerKrausExactZero = √(I - ∑_{k=1}^7 M_kᴴ M_k)` (Eq. 11, `main.tex:173`). -/
theorem fmoKrausZero_eq_eulerKrausExactZero {α β γ dt : ℝ} (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hbound : (α + β + γ) * dt ≤ 1) :
    fmoKrausZero α β γ dt = eulerKrausExactZero (fmoRates α β γ) fmoBareJumps dt := by
  symm
  refine eulerKrausExactZero_eq_of_sq ?_ ?_
  · rw [fmoKrausZero, Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.2 (Real.sqrt_nonneg _)
  · rw [one_sub_smul_fmoJumpSum_eq_diagonal, fmoKrausZero, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (fmoDiagWeight_nonneg hγ hdt hbound i)]

/-- Eight dissipative FMO Kraus operators `{M₀, M₁, …, M₇}` indexed by `Option (Fin 7)`
(Main Text Eq. 11, `main.tex:162-175`). -/
@[expose] noncomputable def fmoKrausOps (α β γ dt : ℝ) :
    Option (Fin 7) → Matrix (Fin 5) (Fin 5) ℂ
  | none => fmoKrausZero α β γ dt
  | some k => eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k

/-- Exact trace preservation of the eight dissipative FMO Kraus operators (Eq. 11). -/
theorem fmoKrausOps_isTracePreserving {α β γ dt : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hdt : 0 ≤ dt) (hbound : (α + β + γ) * dt ≤ 1) :
    IsTracePreservingKraus (fmoKrausOps α β γ dt) := by
  rw [isTracePreservingKraus_iff, Fintype.sum_option]
  change (fmoKrausZero α β γ dt)ᴴ * fmoKrausZero α β γ dt +
      ∑ k : Fin 7, (eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k)ᴴ *
        eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k = 1
  have hzero : (fmoKrausZero α β γ dt)ᴴ * fmoKrausZero α β γ dt =
      1 - (dt : ℂ) • jumpSum (fmoRates α β γ) fmoBareJumps := by
    rw [one_sub_smul_fmoJumpSum_eq_diagonal, fmoKrausZero, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (fmoDiagWeight_nonneg hγ hdt hbound i)]
  have hjumps : ∑ k : Fin 7, (eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k)ᴴ *
        eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k =
      (dt : ℂ) • jumpSum (fmoRates α β γ) fmoBareJumps := by
    rw [jumpSum_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eulerKrausJump_eq_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (mul_nonneg (fmoRates_nonneg hα hβ hγ k) hdt), mul_comm]
  rw [hzero, hjumps, sub_add_cancel]

/-- Eight coherent-plus-dissipative FMO Kraus operators `M̃_k(δt) = exp(-i δt H) M_k(δt)`
(Main Text Eqs. 10–11, `main.tex:160-175`). -/
@[expose] noncomputable def fmoCoherentKrausOps (H : Matrix (Fin 5) (Fin 5) ℂ) (α β γ dt : ℝ) :
    Option (Fin 7) → Matrix (Fin 5) (Fin 5) ℂ :=
  fun k => coherentUnitary H dt * fmoKrausOps α β γ dt k

/-- When `(α + β + γ) * dt ≤ 1`, `fmoCoherentKrausOps` matches the general `coherentEulerKraus`
operator family identically. -/
theorem fmoCoherentKrausOps_eq_coherentEulerKraus (H : Matrix (Fin 5) (Fin 5) ℂ)
    {α β γ dt : ℝ} (hγ : 0 ≤ γ) (hdt : 0 ≤ dt) (hbound : (α + β + γ) * dt ≤ 1) :
    fmoCoherentKrausOps H α β γ dt =
      coherentEulerKraus H (fmoRates α β γ) fmoBareJumps dt := by
  funext k
  cases k with
  | none =>
    simp only [fmoCoherentKrausOps, fmoKrausOps, coherentEulerKraus_none,
      fmoKrausZero_eq_eulerKrausExactZero hγ hdt hbound]
  | some j =>
    rw [fmoCoherentKrausOps, fmoKrausOps, coherentEulerKraus_some]

/-- Exact trace preservation of the coherent-plus-dissipative FMO Kraus operators for every
Hermitian Hamiltonian `H` (in particular `fmoPaperHamiltonian`). -/
theorem fmoCoherentKrausOps_isTracePreserving {H : Matrix (Fin 5) (Fin 5) ℂ} (hH : H.IsHermitian)
    {α β γ dt : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hdt : 0 ≤ dt)
    (hbound : (α + β + γ) * dt ≤ 1) :
    IsTracePreservingKraus (fmoCoherentKrausOps H α β γ dt) := by
  have hU := coherentUnitary_mem_unitaryGroup hH dt
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [isTracePreservingKraus_iff]
  calc
    ∑ k : Option (Fin 7), (fmoCoherentKrausOps H α β γ dt k)ᴴ * fmoCoherentKrausOps H α β γ dt k
        = ∑ k : Option (Fin 7), (fmoKrausOps α β γ dt k)ᴴ *
            ((coherentUnitary H dt)ᴴ * coherentUnitary H dt) * fmoKrausOps α β γ dt k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [fmoCoherentKrausOps, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ k : Option (Fin 7), (fmoKrausOps α β γ dt k)ᴴ * fmoKrausOps α β γ dt k := by
          simp only [hU, Matrix.mul_one]
    _ = 1 := (isTracePreservingKraus_iff _).1 (fmoKrausOps_isTracePreserving hα hβ hγ hdt hbound)

/-- Global continuum convergence of the iterated coherent-plus-dissipative FMO Kraus evolution to
the exact FMO Lindblad semigroup `exp(t ℒ_H)(ρ₀)` as `S → ∞`. -/
theorem tendsto_iterKraus_fmo {H : Matrix (Fin 5) (Fin 5) ℂ} (hH : H.IsHermitian)
    {α β γ t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (ρ₀ : Matrix (Fin 5) (Fin 5) ℂ) :
    Tendsto (fun S : ℕ => iterKraus (fmoCoherentKrausOps H α β γ (t / S)) S ρ₀)
      atTop (𝓝 (lindbladSemigroup H (fmoRates α β γ) fmoBareJumps t ρ₀)) := by
  have hlim := tendsto_iterKraus_coherentEulerKraus hH (fmoRates_nonneg hα hβ hγ) fmoBareJumps ht ρ₀
  set N0 : ℕ := Nat.ceil ((α + β + γ) * t) + 1
  have hev : (fun S : ℕ => iterKraus (fmoCoherentKrausOps H α β γ (t / S)) S ρ₀) =ᶠ[atTop]
      fun S : ℕ => iterKraus (coherentEulerKraus H (fmoRates α β γ) fmoBareJumps (t / S)) S ρ₀ := by
    filter_upwards [Filter.eventually_ge_atTop N0] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
    have hdt : 0 ≤ t / S := div_nonneg ht hSpos.le
    have hbound : (α + β + γ) * (t / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hSpos]
      have hceil : (α + β + γ) * t ≤ (Nat.ceil ((α + β + γ) * t) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil ((α + β + γ) * t) : ℝ) ≤ S := by
        exact_mod_cast (by omega : Nat.ceil ((α + β + γ) * t) ≤ S)
      linarith
    rw [fmoCoherentKrausOps_eq_coherentEulerKraus H hγ hdt hbound]
  exact hlim.congr' hev.symm

end FMOLindbladAndKraus

section FMOTrappingAndSparsity

/-- Exact one-step ground-state (`|0⟩`) and sink-state (`|4⟩`) population update equations under
the dissipative FMO Kraus channel. -/
theorem fmoKrausMap_ground_and_sink_pop {α β γ dt : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hdt : 0 ≤ dt) (ρ : Matrix (Fin 5) (Fin 5) ℂ) :
    krausMap (fmoKrausOps α β γ dt) ρ 0 0 =
      ρ 0 0 + ((β * dt : ℝ) : ℂ) * (ρ 1 1 + ρ 2 2 + ρ 3 3) ∧
    krausMap (fmoKrausOps α β γ dt) ρ 4 4 =
      ρ 4 4 + ((γ * dt : ℝ) : ℂ) * ρ 3 3 := by
  have hterm : ∀ k : Fin 7,
      eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k * ρ *
        (eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k)ᴴ =
      ((fmoRates α β γ k * dt : ℝ) : ℂ) •
        (fmoBareJumps k * ρ * (fmoBareJumps k)ᴴ) := by
    intro k
    rw [eulerKrausJump_eq_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg (fmoRates_nonneg hα hβ hγ k) hdt)]
  have hdiag0 : (fmoKrausZero α β γ dt * ρ * (fmoKrausZero α β γ dt)ᴴ) 0 0 = ρ 0 0 := by
    simp [fmoKrausZero, fmoDiagWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hdiag4 : (fmoKrausZero α β γ dt * ρ * (fmoKrausZero α β γ dt)ᴴ) 4 4 = ρ 4 4 := by
    simp [fmoKrausZero, fmoDiagWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨?_, ?_⟩
  · rw [krausMap_eq_sum, Fintype.sum_option]
    change (fmoKrausZero α β γ dt * ρ * (fmoKrausZero α β γ dt)ᴴ +
      ∑ k : Fin 7, eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k * ρ *
        (eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k)ᴴ) 0 0 = _
    simp_rw [hterm]
    rw [Matrix.add_apply, hdiag0, Matrix.sum_apply, Fin.sum_univ_seven]
    simp only [fmoRates, fmoBareJumps, ketBra5_conjTranspose, ketBra5_mul_matrix_mul_ketBra5,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
    ring
  · rw [krausMap_eq_sum, Fintype.sum_option]
    change (fmoKrausZero α β γ dt * ρ * (fmoKrausZero α β γ dt)ᴴ +
      ∑ k : Fin 7, eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k * ρ *
        (eulerKrausJump (fmoRates α β γ) fmoBareJumps dt k)ᴴ) 4 4 = _
    simp_rw [hterm]
    rw [Matrix.add_apply, hdiag4, Matrix.sum_apply, Fin.sum_univ_seven]
    simp only [fmoRates, fmoBareJumps, ketBra5_conjTranspose, ketBra5_mul_matrix_mul_ketBra5,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    norm_num

/-- Helper: diagonal entries of a positive semidefinite complex matrix have nonnegative real
part. -/
private lemma posSemidef_diag_re_nonneg {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosSemidef)
    (i : Fin 5) : 0 ≤ (ρ i i).re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hρ).2 (Pi.single i (1 : ℂ))
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (ρ *ᵥ Pi.single i (1 : ℂ)) = ρ i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq, Complex.nonneg_iff] at h
  exact h.1

/-- Ground-state and sink-state populations are monotonically nondecreasing under each dissipative
FMO step for every positive semidefinite state `ρ`. -/
theorem fmoKrausMap_ground_and_sink_mono {α β γ dt : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hdt : 0 ≤ dt) {ρ : Matrix (Fin 5) (Fin 5) ℂ} (hρ : ρ.PosSemidef) :
    (ρ 0 0).re ≤ (krausMap (fmoKrausOps α β γ dt) ρ 0 0).re ∧
    (ρ 4 4).re ≤ (krausMap (fmoKrausOps α β γ dt) ρ 4 4).re := by
  obtain ⟨h0, h4⟩ := fmoKrausMap_ground_and_sink_pop hα hβ hγ hdt ρ
  have h1 := posSemidef_diag_re_nonneg hρ 1
  have h2 := posSemidef_diag_re_nonneg hρ 2
  have h3 := posSemidef_diag_re_nonneg hρ 3
  rw [h0, h4]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  exact ⟨by nlinarith [mul_nonneg hβ hdt], by nlinarith [mul_nonneg hγ hdt]⟩

/-- Algebraic sparsity law (Methods, `main.tex:225`): every FMO jump operator `M₁..M₇` annihilates
the output of every dissipation or sink operator `M₄..M₇`, producing `28` exact zero products
at every iteration step. -/
theorem fmoJump_mul_dissipation_or_sink_eq_zero (α β γ dt : ℝ) (k : Fin 7) (j : Fin 7)
    (hj : 3 ≤ j.val) :
    fmoKrausOps α β γ dt (some k) * fmoKrausOps α β γ dt (some j) = 0 := by
  simp only [fmoKrausOps, eulerKrausJump_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  suffices h : fmoBareJumps k * fmoBareJumps j = 0 by rw [h, smul_zero]
  fin_cases k <;> fin_cases j <;> simp_all [fmoBareJumps, ketBra5_mul_ketBra5]

/-- Orthogonal dephasing sparsity (Methods, `main.tex:225`): distinct chromophore dephasing
operators `M_i, M_j` (`i ≠ j ∈ {0, 1, 2}`) have zero product. -/
theorem fmoDephasing_mul_ne_eq_zero (α β γ dt : ℝ) (i j : Fin 7)
    (hi : i.val < 3) (hj : j.val < 3) (hne : i ≠ j) :
    fmoKrausOps α β γ dt (some i) * fmoKrausOps α β γ dt (some j) = 0 := by
  simp only [fmoKrausOps, eulerKrausJump_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  suffices h : fmoBareJumps i * fmoBareJumps j = 0 by rw [h, smul_zero]
  fin_cases i <;> fin_cases j <;> simp_all [fmoBareJumps, ketBra5_mul_ketBra5]

/-- Closed-group proportionality law (Methods, `main.tex:225`): squaring any dephasing Kraus
operator reproduces a scalar multiple `√(α δt) • M_i` of itself, and composing chromophore-`i`
dissipation or sink with chromophore-`i` dephasing reproduces a scalar multiple of the jump
operator. -/
theorem fmoJump_closed_group_reduction (α β γ dt : ℝ) :
    (∀ i : Fin 7, i.val < 3 →
      fmoKrausOps α β γ dt (some i) * fmoKrausOps α β γ dt (some i) =
        ((Real.sqrt (α * dt) : ℝ) : ℂ) • fmoKrausOps α β γ dt (some i)) ∧
    fmoKrausOps α β γ dt (some 3) * fmoKrausOps α β γ dt (some 0) =
      ((Real.sqrt (α * dt) : ℝ) : ℂ) • fmoKrausOps α β γ dt (some 3) ∧
    fmoKrausOps α β γ dt (some 4) * fmoKrausOps α β γ dt (some 1) =
      ((Real.sqrt (α * dt) : ℝ) : ℂ) • fmoKrausOps α β γ dt (some 4) ∧
    fmoKrausOps α β γ dt (some 5) * fmoKrausOps α β γ dt (some 2) =
      ((Real.sqrt (α * dt) : ℝ) : ℂ) • fmoKrausOps α β γ dt (some 5) ∧
    fmoKrausOps α β γ dt (some 6) * fmoKrausOps α β γ dt (some 2) =
      ((Real.sqrt (α * dt) : ℝ) : ℂ) • fmoKrausOps α β γ dt (some 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    fin_cases i <;>
      simp_all [fmoKrausOps, eulerKrausJump_eq_smul, fmoRates, fmoBareJumps, ketBra5_mul_ketBra5,
        smul_smul]
  · simp [fmoKrausOps, eulerKrausJump_eq_smul, fmoRates, fmoBareJumps, ketBra5_mul_ketBra5,
      smul_smul]
  · simp [fmoKrausOps, eulerKrausJump_eq_smul, fmoRates, fmoBareJumps, ketBra5_mul_ketBra5,
      smul_smul]
  · simp [fmoKrausOps, eulerKrausJump_eq_smul, fmoRates, fmoBareJumps, ketBra5_mul_ketBra5,
      smul_smul]
  · simp [fmoKrausOps, eulerKrausJump_eq_smul, fmoRates, fmoBareJumps, ketBra5_mul_ketBra5,
      smul_smul]

end FMOTrappingAndSparsity

section FMOPaperParameters

/-- Dephasing rate `α = 3.00 × 10⁻³ fs⁻¹` (SI Table 1, `main.tex:393`). -/
@[expose] noncomputable def fmoPaperAlpha : ℝ := 3 / 1000

/-- Dissipation rate `β = 5.00 × 10⁻⁷ fs⁻¹` (SI Table 1, `main.tex:394`). -/
@[expose] noncomputable def fmoPaperBeta : ℝ := 5 / 10000000

/-- Sink trapping rate `γ = 6.28 × 10⁻³ fs⁻¹` (SI Table 1, `main.tex:395`). -/
@[expose] noncomputable def fmoPaperGamma : ℝ := 628 / 100000

/-- Time step `δt = 48.4 fs` (2000 a.u., Main Text `main.tex:176`). -/
@[expose] noncomputable def fmoPaperDt : ℝ := 484 / 10

/-- Admissibility of the Table 1 physical parameters and `δt = 48.4 fs`: all rates and `δt` are
strictly positive and `(α + β + γ) * δt = 0.4491762 < 1`, ensuring real diagonal square roots in
Eq. (11). -/
theorem fmoPaper_params_admissible :
    0 < fmoPaperAlpha ∧ 0 < fmoPaperBeta ∧ 0 < fmoPaperGamma ∧ 0 < fmoPaperDt ∧
    (fmoPaperAlpha + fmoPaperBeta + fmoPaperGamma) * fmoPaperDt < 1 := by
  unfold fmoPaperAlpha fmoPaperBeta fmoPaperGamma fmoPaperDt
  norm_num

/-- Unreduced 6-step Kraus word count for the 8-operator FMO model: `8^6 = 262144`
(Main Text `main.tex:176, 206`). -/
theorem fmoPaper_six_step_word_card :
    Fintype.card (Fin 6 → Option (Fin 7)) = 262144 := by
  simp

/-- Unitary 1-dilation dimension for each 5×5 FMO Kraus operator: `2 × 5 = 10 ≤ 2^4 = 16`, so
4 qubits suffice to embed `U_{M_k}` (SI Section S6, `main.tex:451`). -/
theorem fmoPaper_dilation_dim :
    Fintype.card (Fin 5 ⊕ Fin 5) = 10 ∧ Fintype.card (Fin 5 ⊕ Fin 5) ≤ 2 ^ 4 := by
  simp

/-- Non-degenerate joint witness verifying that the concrete paper FMO model (`H_FMO` from Eq. S14,
rates from Table 1, `δt = 48.4 fs`, initial excitation on chromophore 3 `ρ₀ = |3⟩⟨3|`) satisfies
exact CPTP preservation, density-matrix preservation, and strictly positive sink transfer. -/
theorem fmo_nonvacuity_witness :
    ∃ (ρ₀ : Matrix (Fin 5) (Fin 5) ℂ),
      IsDensityMatrix ρ₀ ∧
      IsTracePreservingKraus
        (fmoCoherentKrausOps fmoPaperHamiltonian fmoPaperAlpha fmoPaperBeta fmoPaperGamma
          fmoPaperDt) ∧
      IsDensityMatrix
        (krausMap (fmoCoherentKrausOps fmoPaperHamiltonian fmoPaperAlpha fmoPaperBeta
          fmoPaperGamma fmoPaperDt) ρ₀) ∧
      (0 : ℝ) < (krausMap (fmoKrausOps fmoPaperAlpha fmoPaperBeta fmoPaperGamma fmoPaperDt)
        ρ₀ 4 4).re := by
  obtain ⟨hα, hβ, hγ, hdt, hbound⟩ := fmoPaper_params_admissible
  have htp := fmoCoherentKrausOps_isTracePreserving fmoPaperHamiltonian_isHermitian
    hα.le hβ.le hγ.le hdt.le hbound.le
  refine ⟨pureState (ket (3 : Fin 5)), isDensityMatrix_pureState (norm_ket (3 : Fin 5)),
    htp, krausMap_isDensityMatrix htp (isDensityMatrix_pureState (norm_ket (3 : Fin 5))), ?_⟩
  have h4 := (fmoKrausMap_ground_and_sink_pop hα.le hβ.le hγ.le hdt.le
    (pureState (ket (3 : Fin 5)))).2
  rw [h4]
  have h33 : pureState (ket (3 : Fin 5)) 3 3 = 1 := by
    simp [pureState_apply, ket]
  have h44 : pureState (ket (3 : Fin 5)) 4 4 = 0 := by
    simp [pureState_apply, ket]
  rw [h33, h44]
  simp only [zero_add, mul_one, Complex.ofReal_re]
  exact mul_pos hγ hdt

end FMOPaperParameters

end Papers.arxiv_2101_05287
