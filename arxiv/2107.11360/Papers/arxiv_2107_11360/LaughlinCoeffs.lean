module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Matos, Bruno Mera, José M. Mourão,
   Paulo D. Mourão, João P. Nunes, "Laughlin States Change Under Large Geometry Deformations and
   Imaginary Time Hamiltonian Dynamics", arXiv:2107.11360, https://arxiv.org/abs/2107.11360,
   DOI: https://doi.org/10.1007/s00220-022-04590-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.OddVandermondeBunched
public import Papers.arxiv_2107_11360.DeformedSurfaces

/-!
# Laughlin Slater Coefficients and Asymptotic Peak Weights

Algebraic Slater–alternant coefficients of fractional quantum Hall Laughlin polynomials
$\Delta(X)^m$, exact Dunne expansions for $N_e = 2, 3$ at $\nu = 1/3$, geometric
symplectic-potential state factors, asymptotic weights, peak heights, peak ratios, and
test-function reorganization for Matos–Mera–Mourão–Mourão–Nunes (`arXiv:2107.11360`).

## Main declarations

- `laughlinCoeff`, `coeff_vandermondePoly_pow_eq_laughlinCoeff`, `laughlinCoeff_comp_perm`,
  `sum_eq_of_laughlinCoeff_ne_zero`, `apply_le_of_laughlinCoeff_ne_zero`,
  `mem_strictMonoTuples_of_laughlinCoeff_ne_zero`,
  `vandermondePoly_pow_eq_sum_strictMonoTuples_laughlinCoeff`: integer Slater–alternant
  coefficients of $\Delta(X)^m$, individual degree and homogeneity bounds, and unique expansion in
  the `TauCeti.alternant` basis over any commutative ring when $m$ is odd.
- `eq_of_strictMono_of_laughlinCoeff_two_three_ne_zero`, `sum_strictMonoTuples_two_four`,
  `vandermondePoly_cube_fin_two_eq_alternant`,
  `eq_of_strictMono_of_laughlinCoeff_three_three_ne_zero`, `sum_strictMonoTuples_three_seven`,
  `vandermondePoly_cube_fin_three_eq_alternant`: exact Dunne Slater expansions of the $\nu = 1/3$
  Laughlin polynomial $\Delta(X)^3$ for $N_e = 2$ and $N_e = 3$, together with complete
  classifications of all nonzero strictly increasing exponent tuples.
- `potentialStateFactor`, `asymptoticStateWeight`, `asymptoticTotalWeight`,
  `asymptoticTotalWeight_pos`, `asymptoticPeakHeight`, `asymptoticPeakRatio`,
  `sum_asymptoticStateWeight_mul_sum_eq_sum_range`, `asymptoticTotalWeight_eq_of_gt`,
  `asymptoticPeakHeight_eq_of_gt`, `asymptoticPeakRatio_eq_of_gt`: geometric state factor
  $S(\mu) = \exp(2 \sum_i g(\mu_i))$, asymptotic state weights $|a_\mu|^2 S(\mu)$, total weight
  positivity, test-function reorganization bridge, and cutoff stabilization for $N > m(N_e - 1)$.

## Source correspondence

From `M4N.tex`:
- ``, ``, ``:
  `laughlinCoeff`, `coeff_vandermondePoly_pow_eq_laughlinCoeff`,
  `vandermondePoly_pow_eq_sum_strictMonoTuples_laughlinCoeff`,
  `vandermondePoly_cube_fin_two_eq_alternant`, `vandermondePoly_cube_fin_three_eq_alternant`.
- ``, ``, ``:
  `potentialStateFactor`, `asymptoticStateWeight`, `asymptoticTotalWeight`,
  `asymptoticTotalWeight_pos`, `asymptoticPeakHeight`, `asymptoticPeakRatio`,
  `sum_asymptoticStateWeight_mul_sum_eq_sum_range`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2107_11360

/-! ### Slater Coefficients of Laughlin Polynomials and Dunne Expansions -/

section SlaterCoefficients

/-- The integer Slater–alternant coefficient $a^{\nu}_{\mu} \in \mathbb{Z}$ of the Laughlin
polynomial $\Delta(X)^m$, defined as the coefficient of $X^{\mu}$ in
`MvPolynomial.vandermondePoly N_e ℤ ^ m`. -/
def laughlinCoeff (N_e m : ℕ) (μ : Fin N_e → ℕ) : ℤ :=
  (MvPolynomial.vandermondePoly N_e ℤ ^ m).coeff (Finsupp.equivFunOnFinite.symm μ)

theorem laughlinCoeff_def (N_e m : ℕ) (μ : Fin N_e → ℕ) :
    laughlinCoeff N_e m μ =
      (MvPolynomial.vandermondePoly N_e ℤ ^ m).coeff (Finsupp.equivFunOnFinite.symm μ) := (rfl)

/-- Over any commutative ring `R`, the coefficient of $X^{\mu}$ in `vandermondePoly N_e R ^ m` is
the integer cast `(laughlinCoeff N_e m μ : R)`. -/
@[simp, grind =]
theorem coeff_vandermondePoly_pow_eq_laughlinCoeff {R : Type*} [CommRing R] (N_e m : ℕ)
    (μ : Fin N_e → ℕ) :
    (MvPolynomial.vandermondePoly N_e R ^ m).coeff (Finsupp.equivFunOnFinite.symm μ) =
      (laughlinCoeff N_e m μ : R) := by
  have hmap : MvPolynomial.map (Int.castRingHom R) (MvPolynomial.vandermondePoly N_e ℤ ^ m) =
      MvPolynomial.vandermondePoly N_e R ^ m := by
    rw [map_pow, MvPolynomial.map_vandermondePoly]
  rw [← hmap, MvPolynomial.coeff_map, laughlinCoeff_def, Int.coe_castRingHom]

@[simp, grind =]
theorem laughlinCoeff_zero_vars (m : ℕ) (μ : Fin 0 → ℕ) : laughlinCoeff 0 m μ = 1 := by
  have h0 : Finsupp.equivFunOnFinite.symm μ = 0 := by ext i; exact Fin.elim0 i
  rw [laughlinCoeff_def, MvPolynomial.vandermondePoly_zero, one_pow, h0, MvPolynomial.coeff_one]
  simp

/-- Permuting the exponent tuple along `e : Equiv.Perm (Fin N_e)` multiplies `laughlinCoeff N_e m`
by `(Equiv.Perm.sign e : ℤ) ^ m`. -/
theorem laughlinCoeff_comp_perm {N_e m : ℕ} (μ : Fin N_e → ℕ) (e : Equiv.Perm (Fin N_e)) :
    laughlinCoeff N_e m (μ ∘ e) = (Equiv.Perm.sign e : ℤ) ^ m * laughlinCoeff N_e m μ := by
  let P := MvPolynomial.vandermondePoly N_e ℤ ^ m
  have hren : MvPolynomial.rename e.symm P = (Equiv.Perm.sign e : ℤ) ^ m • P := by
    dsimp only [P]
    rw [map_pow, MvPolynomial.isAntisymmetric_vandermondePoly N_e ℤ e.symm, Equiv.Perm.sign_symm,
      Units.smul_def, smul_pow]
  have hc := MvPolynomial.coeff_rename_mapDomain e.symm e.symm.injective P
    (Finsupp.equivFunOnFinite.symm μ)
  have hdom : (Finsupp.equivFunOnFinite.symm μ).mapDomain e.symm =
      Finsupp.equivFunOnFinite.symm (μ ∘ e) := by
    ext i
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    simp
  rw [hren, hdom, MvPolynomial.coeff_smul, smul_eq_mul] at hc
  have hunit : ((Equiv.Perm.sign e : ℤ) ^ m) * ((Equiv.Perm.sign e : ℤ) ^ m) = 1 := by
    rw [← mul_pow, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_pow]
  calc
    laughlinCoeff N_e m (μ ∘ e)
      = ((Equiv.Perm.sign e : ℤ) ^ m * (Equiv.Perm.sign e : ℤ) ^ m) *
          laughlinCoeff N_e m (μ ∘ e) := by rw [hunit, one_mul]
    _ = (Equiv.Perm.sign e : ℤ) ^ m * laughlinCoeff N_e m μ := by
          rw [mul_assoc, laughlinCoeff_def, laughlinCoeff_def, ← hc]

/-- Total homogeneity: any exponent tuple `μ` with `laughlinCoeff N_e m μ ≠ 0` has sum
`∑ i, μ i = m * N_e.choose 2`. -/
theorem sum_eq_of_laughlinCoeff_ne_zero {N_e m : ℕ} {μ : Fin N_e → ℕ}
    (hμ : laughlinCoeff N_e m μ ≠ 0) :
    ∑ i : Fin N_e, μ i = m * N_e.choose 2 := by
  have hsupp : Finsupp.equivFunOnFinite.symm μ ∈
      (MvPolynomial.vandermondePoly N_e ℤ ^ m).support :=
    MvPolynomial.mem_support_iff.mpr (by rwa [← laughlinCoeff_def])
  simpa using MvPolynomial.sum_eq_of_mem_support_vandermondePoly_pow hsupp

/-- Individual variable degree bound: if `laughlinCoeff N_e m μ ≠ 0`, then every entry `μ i` is at
most `m * (N_e - 1)`. -/
theorem apply_le_of_laughlinCoeff_ne_zero {N_e m : ℕ} {μ : Fin N_e → ℕ}
    (hμ : laughlinCoeff N_e m μ ≠ 0) (i : Fin N_e) :
    μ i ≤ m * (N_e - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  let e : Equiv.Perm (Fin (k + 1)) := Equiv.swap i (Fin.last k)
  have hcomp_ne : laughlinCoeff (k + 1) m (μ ∘ e) ≠ 0 := by
    rw [laughlinCoeff_comp_perm]
    refine mul_ne_zero (pow_ne_zero m ?_) hμ
    exact Units.ne_zero (Equiv.Perm.sign e)
  have hsupp : Finsupp.equivFunOnFinite.symm (μ ∘ e) ∈
      (MvPolynomial.vandermondePoly (k + 1) ℤ ^ m).support :=
    MvPolynomial.mem_support_iff.mpr (by rwa [← laughlinCoeff_def])
  have hsuff := MvPolynomial.suffixSum_le_of_mem_support_vandermondePoly_pow hsupp k
  have hfilt : (univ.filter fun j : Fin (k + 1) ↦ k ≤ j.val) = {Fin.last k} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_last]
    have hj := j.isLt
    omega
  rw [hfilt] at hsuff
  simpa [e] using hsuff

/-- Any strictly increasing tuple `μ` with `laughlinCoeff N_e m μ ≠ 0` belongs to
`MvPolynomial.strictMonoTuples N_e N` whenever `0 < N_e → m * (N_e - 1) < N`. -/
theorem mem_strictMonoTuples_of_laughlinCoeff_ne_zero {N_e N m : ℕ} {μ : Fin N_e → ℕ}
    (hmono : StrictMono μ) (hμ : laughlinCoeff N_e m μ ≠ 0)
    (hN : 0 < N_e → m * (N_e - 1) < N) :
    μ ∈ MvPolynomial.strictMonoTuples N_e N :=
  MvPolynomial.mem_strictMonoTuples.mpr
    ⟨fun i ↦ (apply_le_of_laughlinCoeff_ne_zero hμ i).trans_lt (hN i.pos), hmono⟩

private lemma map_alternant {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]
    (f : R →+* S) (α : σ → ℕ) :
    MvPolynomial.map f (TauCeti.alternant σ R α) = TauCeti.alternant σ S α := by
  rw [TauCeti.alternant_eq_sum, TauCeti.alternant_eq_sum, map_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    ← _root_.map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R),
    ← _root_.map_intCast (MvPolynomial.C : S →+* MvPolynomial σ S),
    map_mul, MvPolynomial.map_C, _root_.map_intCast f, map_prod]
  congr 1
  exact prod_congr rfl fun i _ ↦ by rw [map_pow, MvPolynomial.map_X]

private lemma map_intCast_zsmul_alternant {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (n : ℤ) (α : σ → ℕ) :
    MvPolynomial.map (Int.castRingHom R) (n • TauCeti.alternant σ ℤ α) =
      (n : R) • TauCeti.alternant σ R α := by
  rw [zsmul_eq_mul, ← _root_.map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ),
    map_mul, MvPolynomial.map_C, Int.coe_castRingHom, map_alternant]
  exact (MvPolynomial.smul_eq_C_mul _ _).symm

/-- **Unique alternant expansion of odd Laughlin polynomials**: for any commutative ring `R`, any
odd `m`, and any cutoff `N` satisfying `0 < N_e → m * (N_e - 1) < N`,
`MvPolynomial.vandermondePoly N_e R ^ m` expands over `MvPolynomial.strictMonoTuples N_e N` with
coefficients `laughlinCoeff N_e m μ`. -/
theorem vandermondePoly_pow_eq_sum_strictMonoTuples_laughlinCoeff {R : Type*} [CommRing R]
    {N_e N m : ℕ} (hm : Odd m) (hN : 0 < N_e → m * (N_e - 1) < N) :
    MvPolynomial.vandermondePoly N_e R ^ m =
      ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : R) • TauCeti.alternant (Fin N_e) R μ := by
  have hint : MvPolynomial.vandermondePoly N_e ℤ ^ m =
      ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        laughlinCoeff N_e m μ • TauCeti.alternant (Fin N_e) ℤ μ := by
    refine (MvPolynomial.isAntisymmetric_vandermondePoly_pow_odd N_e ℤ hm)
      |>.eq_sum_strictMonoTuples_alternant (fun r hr ↦ by omega) fun d hd i ↦ ?_
    let μ : Fin N_e → ℕ := d
    have hd_eq : d = Finsupp.equivFunOnFinite.symm μ := by ext j; rfl
    have hne : laughlinCoeff N_e m μ ≠ 0 := by
      rw [laughlinCoeff_def, ← hd_eq]
      exact MvPolynomial.mem_support_iff.mp hd
    exact (apply_le_of_laughlinCoeff_ne_zero hne i).trans_lt (hN i.pos)
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hint
  rw [map_pow, MvPolynomial.map_vandermondePoly, map_sum] at hmap
  exact hmap.trans (sum_congr rfl fun μ _ ↦ map_intCast_zsmul_alternant _ _)

/-- Exact Slater coefficient `laughlinCoeff 2 3 ![0, 3] = 1` for $N_e = 2$, $\nu = 1/3$. -/
@[simp, grind =]
theorem laughlinCoeff_two_three_zero_three : laughlinCoeff 2 3 ![0, 3] = 1 :=
  MvPolynomial.coeff_vandermondePoly_cube_fin_two_witness.2

/-- Exact Slater coefficient `laughlinCoeff 2 3 ![1, 2] = -3` for $N_e = 2$, $\nu = 1/3$. -/
@[simp, grind =]
theorem laughlinCoeff_two_three_one_two : laughlinCoeff 2 3 ![1, 2] = -3 :=
  MvPolynomial.coeff_vandermondePoly_cube_fin_two_witness.1

/-- Complete classification of strictly increasing tuples with nonzero `laughlinCoeff 2 3`: only
`![0, 3]` and `![1, 2]` occur. -/
theorem eq_of_strictMono_of_laughlinCoeff_two_three_ne_zero {μ : Fin 2 → ℕ}
    (hmono : StrictMono μ) (hμ : laughlinCoeff 2 3 μ ≠ 0) :
    μ = ![0, 3] ∨ μ = ![1, 2] := by
  have hsum : μ 0 + μ 1 = 3 := by
    simpa [Fin.sum_univ_two] using sum_eq_of_laughlinCoeff_ne_zero hμ
  have hlt : μ 0 < μ 1 := hmono (by decide : (0 : Fin 2) < 1)
  have h01 : μ 0 = 0 ∨ μ 0 = 1 := by omega
  rcases h01 with h0 | h1
  · left; ext i; fin_cases i <;> simp <;> omega
  · right; ext i; fin_cases i <;> simp <;> omega

/-- Every strictly increasing tuple `μ : Fin 2 → ℕ` distinct from `![0, 3]` and `![1, 2]` has
`laughlinCoeff 2 3 μ = 0`. -/
theorem laughlinCoeff_two_three_eq_zero_of_ne {μ : Fin 2 → ℕ} (hmono : StrictMono μ)
    (h₁ : μ ≠ ![0, 3]) (h₂ : μ ≠ ![1, 2]) :
    laughlinCoeff 2 3 μ = 0 := by
  by_contra hne
  rcases eq_of_strictMono_of_laughlinCoeff_two_three_ne_zero hmono hne with rfl | rfl
  · exact h₁ rfl
  · exact h₂ rfl

/-- Any function on `Fin 2 → ℕ` vanishing whenever `laughlinCoeff 2 3 μ = 0` sums over
`MvPolynomial.strictMonoTuples 2 4` to its two Dunne terms `![0, 3]` and `![1, 2]`. -/
theorem sum_strictMonoTuples_two_four {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → ℕ) → M) (hf : ∀ μ, StrictMono μ → laughlinCoeff 2 3 μ = 0 → f μ = 0) :
    ∑ μ ∈ MvPolynomial.strictMonoTuples 2 4, f μ = f ![0, 3] + f ![1, 2] := by
  let S : Finset (Fin 2 → ℕ) := {![0, 3], ![1, 2]}
  have hsub : S ⊆ MvPolynomial.strictMonoTuples 2 4 := by
    intro μ hμ; simp only [S, mem_insert, mem_singleton] at hμ
    rcases hμ with rfl | rfl <;>
    · rw [MvPolynomial.mem_strictMonoTuples]
      refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [← sum_subset hsub]
  · have hne : (![0, 3] : Fin 2 → ℕ) ≠ ![1, 2] := fun h ↦ by
      have := congr_fun h 0; norm_num at this
    simp [S, sum_insert (notMem_singleton.mpr hne)]
  · intro μ hmem hnot; simp only [S, mem_insert, mem_singleton, not_or] at hnot
    exact hf μ (MvPolynomial.mem_strictMonoTuples.mp hmem).2
      (laughlinCoeff_two_three_eq_zero_of_ne (MvPolynomial.mem_strictMonoTuples.mp hmem).2
        hnot.1 hnot.2)

/-- **Dunne expansion for $N_e = 2, \nu = 1/3$**: over any commutative ring `R`,
`vandermondePoly 2 R ^ 3 = alternant ![0, 3] - 3 • alternant ![1, 2]`. -/
theorem vandermondePoly_cube_fin_two_eq_alternant (R : Type*) [CommRing R] :
    MvPolynomial.vandermondePoly 2 R ^ 3 =
      TauCeti.alternant (Fin 2) R ![0, 3] - 3 • TauCeti.alternant (Fin 2) R ![1, 2] := by
  rw [vandermondePoly_pow_eq_sum_strictMonoTuples_laughlinCoeff (N := 4) ⟨1, by ring⟩
    (fun _ ↦ by decide),
    sum_strictMonoTuples_two_four _ (fun μ _ h0 ↦ by rw [h0, Int.cast_zero, zero_smul])]
  simp only [laughlinCoeff_two_three_zero_three, laughlinCoeff_two_three_one_two, Int.cast_one,
    one_smul, Int.cast_neg, Int.cast_ofNat, neg_smul, MvPolynomial.smul_eq_C_mul, map_ofNat,
    nsmul_eq_mul]
  ring

/-- Complete classification of strictly increasing tuples `μ : Fin 3 → ℕ` with
`laughlinCoeff 3 3 μ ≠ 0`: only the 5 Dunne tuples occur. -/
theorem eq_of_strictMono_of_laughlinCoeff_three_three_ne_zero {μ : Fin 3 → ℕ}
    (hmono : StrictMono μ) (hμ : laughlinCoeff 3 3 μ ≠ 0) :
    μ = ![0, 3, 6] ∨ μ = ![1, 2, 6] ∨ μ = ![0, 4, 5] ∨ μ = ![1, 3, 5] ∨ μ = ![2, 3, 4] := by
  have hsum : μ 0 + μ 1 + μ 2 = 9 := by
    have hs := sum_eq_of_laughlinCoeff_ne_zero hμ
    rw [Fin.sum_univ_three] at hs
    simpa [add_assoc] using hs
  have h01 : μ 0 < μ 1 := hmono (by decide : (0 : Fin 3) < 1)
  have h12 : μ 1 < μ 2 := hmono (by decide : (1 : Fin 3) < 2)
  have h2le : μ 2 ≤ 6 := apply_le_of_laughlinCoeff_ne_zero hμ 2
  have hcases : (μ 0 = 0 ∧ μ 1 = 3 ∧ μ 2 = 6) ∨ (μ 0 = 1 ∧ μ 1 = 2 ∧ μ 2 = 6) ∨
      (μ 0 = 0 ∧ μ 1 = 4 ∧ μ 2 = 5) ∨ (μ 0 = 1 ∧ μ 1 = 3 ∧ μ 2 = 5) ∨
      (μ 0 = 2 ∧ μ 1 = 3 ∧ μ 2 = 4) := by omega
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]

/-- Every strictly increasing tuple `μ : Fin 3 → ℕ` distinct from the 5 Dunne tuples has
`laughlinCoeff 3 3 μ = 0`. -/
theorem laughlinCoeff_three_three_eq_zero_of_ne {μ : Fin 3 → ℕ} (hmono : StrictMono μ)
    (h₁ : μ ≠ ![0, 3, 6]) (h₂ : μ ≠ ![1, 2, 6]) (h₃ : μ ≠ ![0, 4, 5])
    (h₄ : μ ≠ ![1, 3, 5]) (h₅ : μ ≠ ![2, 3, 4]) :
    laughlinCoeff 3 3 μ = 0 := by
  by_contra hne
  rcases eq_of_strictMono_of_laughlinCoeff_three_three_ne_zero hmono hne with
    rfl | rfl | rfl | rfl | rfl
  · exact h₁ rfl
  · exact h₂ rfl
  · exact h₃ rfl
  · exact h₄ rfl
  · exact h₅ rfl

/-- Exact Slater coefficient `laughlinCoeff 3 3 ![0, 3, 6] = 1` for $N_e = 3$, $\nu = 1/3$. -/
@[simp, grind =]
theorem laughlinCoeff_three_three_zero_three_six : laughlinCoeff 3 3 ![0, 3, 6] = 1 :=
  MvPolynomial.coeff_vandermondePoly_cube_fin_three_witness.2

/-- Exact Slater coefficient `laughlinCoeff 3 3 ![2, 3, 4] = -15` for $N_e = 3$, $\nu = 1/3$. -/
@[simp, grind =]
theorem laughlinCoeff_three_three_two_three_four : laughlinCoeff 3 3 ![2, 3, 4] = -15 :=
  MvPolynomial.coeff_vandermondePoly_cube_fin_three_witness.1

/-- Exact Slater coefficient `laughlinCoeff 3 3 ![1, 2, 6] = -3` for $N_e = 3$, $\nu = 1/3$. -/
@[simp, grind =]
theorem laughlinCoeff_three_three_one_two_six : laughlinCoeff 3 3 ![1, 2, 6] = -3 := by
  rw [laughlinCoeff_def, MvPolynomial.vandermondePoly_succ, mul_pow, ← map_pow, ← prod_pow]
  have hcast : ∀ i : Fin 2, (Finsupp.equivFunOnFinite.symm (![1, 2, 6] : Fin 3 → ℕ)) i.castSucc =
      (Finsupp.equivFunOnFinite.symm (![1, 2] : Fin 2 → ℕ)) i := by
    intro i; fin_cases i <;> rfl
  have hlast : (Finsupp.equivFunOnFinite.symm (![1, 2, 6] : Fin 3 → ℕ)) (Fin.last 2) =
      ∑ _i : Fin 2, 3 := by decide
  rw [MvPolynomial.coeff_rename_castSucc_mul_prod_X_last_sub_pow _ (fun _ ↦ 3) _ _ hcast hlast,
    ← laughlinCoeff_def, laughlinCoeff_two_three_one_two]

private lemma eval_alternant_fin_three (x : Fin 3 → ℤ) (α : Fin 3 → ℕ) :
    MvPolynomial.eval x (TauCeti.alternant (Fin 3) ℤ α) =
      x 0 ^ α 0 * (x 1 ^ α 1 * x 2 ^ α 2 - x 1 ^ α 2 * x 2 ^ α 1) -
      x 0 ^ α 1 * (x 1 ^ α 0 * x 2 ^ α 2 - x 1 ^ α 2 * x 2 ^ α 0) +
      x 0 ^ α 2 * (x 1 ^ α 0 * x 2 ^ α 1 - x 1 ^ α 1 * x 2 ^ α 0) := by
  rw [TauCeti.alternant_def, RingHom.map_det (MvPolynomial.eval x)]
  have hmat : RingHom.mapMatrix (MvPolynomial.eval x)
      (Matrix.of fun i j : Fin 3 ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ) ^ α j) =
      Matrix.of fun i j : Fin 3 ↦ x i ^ α j := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  rw [hmat, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

private lemma eval_vandermondePoly_cube_fin_three (x : Fin 3 → ℤ) :
    MvPolynomial.eval x (MvPolynomial.vandermondePoly 3 ℤ ^ 3) =
      ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) ^ 3 := by
  rw [map_pow, MvPolynomial.vandermondePoly_def, Fin.prod_univ_three]
  have h0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Ioi (2 : Fin 3) = ∅ := by decide
  simp only [h0, h1, h2, prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    prod_singleton, prod_empty, map_mul, map_one, map_sub, MvPolynomial.eval_X]
  ring

/-- Any function on `Fin 3 → ℕ` vanishing whenever `laughlinCoeff 3 3 μ = 0` sums over
`MvPolynomial.strictMonoTuples 3 7` to its 5 Dunne terms. -/
theorem sum_strictMonoTuples_three_seven {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 → ℕ) → M) (hf : ∀ μ, StrictMono μ → laughlinCoeff 3 3 μ = 0 → f μ = 0) :
    ∑ μ ∈ MvPolynomial.strictMonoTuples 3 7, f μ =
      f ![0, 3, 6] + f ![1, 2, 6] + f ![0, 4, 5] + f ![1, 3, 5] + f ![2, 3, 4] := by
  let S : Finset (Fin 3 → ℕ) := {![0, 3, 6], ![1, 2, 6], ![0, 4, 5], ![1, 3, 5], ![2, 3, 4]}
  have hsub : S ⊆ MvPolynomial.strictMonoTuples 3 7 := by
    intro μ hμ; simp only [S, mem_insert, mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl | rfl | rfl <;>
    · rw [MvPolynomial.mem_strictMonoTuples]
      refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [← sum_subset hsub]
  · have hm1 : (![0, 3, 6] : Fin 3 → ℕ) ∉
        ({![1, 2, 6], ![0, 4, 5], ![1, 3, 5], ![2, 3, 4]} : Finset (Fin 3 → ℕ)) := by decide
    have hm2 : (![1, 2, 6] : Fin 3 → ℕ) ∉
        ({![0, 4, 5], ![1, 3, 5], ![2, 3, 4]} : Finset (Fin 3 → ℕ)) := by decide
    have hm3 : (![0, 4, 5] : Fin 3 → ℕ) ∉
        ({![1, 3, 5], ![2, 3, 4]} : Finset (Fin 3 → ℕ)) := by decide
    have hm4 : (![1, 3, 5] : Fin 3 → ℕ) ∉ ({![2, 3, 4]} : Finset (Fin 3 → ℕ)) := by decide
    simp only [S, sum_insert hm1, sum_insert hm2, sum_insert hm3, sum_insert hm4, sum_singleton,
      add_assoc]
  · intro μ hmem hnot; simp only [S, mem_insert, mem_singleton, not_or] at hnot
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnot
    exact hf μ (MvPolynomial.mem_strictMonoTuples.mp hmem).2
      (laughlinCoeff_three_three_eq_zero_of_ne (MvPolynomial.mem_strictMonoTuples.mp hmem).2
        h1 h2 h3 h4 h5)

private lemma vandermondePoly_cube_fin_three_int_raw :
    MvPolynomial.vandermondePoly 3 ℤ ^ 3 =
      TauCeti.alternant (Fin 3) ℤ ![0, 3, 6] +
      (-3 : ℤ) • TauCeti.alternant (Fin 3) ℤ ![1, 2, 6] +
      laughlinCoeff 3 3 ![0, 4, 5] • TauCeti.alternant (Fin 3) ℤ ![0, 4, 5] +
      laughlinCoeff 3 3 ![1, 3, 5] • TauCeti.alternant (Fin 3) ℤ ![1, 3, 5] +
      (-15 : ℤ) • TauCeti.alternant (Fin 3) ℤ ![2, 3, 4] := by
  rw [vandermondePoly_pow_eq_sum_strictMonoTuples_laughlinCoeff (N := 7) ⟨1, by ring⟩
    (fun _ ↦ by decide),
    sum_strictMonoTuples_three_seven _ (fun μ _ h0 ↦ by rw [h0, Int.cast_zero, zero_smul])]
  simp [laughlinCoeff_three_three_zero_three_six, laughlinCoeff_three_three_one_two_six,
    laughlinCoeff_three_three_two_three_four]

/-- Exact Slater coefficient `laughlinCoeff 3 3 ![0, 4, 5] = -3` for $N_e = 3$, $\nu = 1/3$. -/
@[simp, grind =]
theorem laughlinCoeff_three_three_zero_four_five : laughlinCoeff 3 3 ![0, 4, 5] = -3 := by
  have hev := congrArg (MvPolynomial.eval (![0, 1, 2] : Fin 3 → ℤ))
    vandermondePoly_cube_fin_three_int_raw
  simp only [eval_vandermondePoly_cube_fin_three, map_add, map_zsmul, eval_alternant_fin_three,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
  omega

/-- Exact Slater coefficient `laughlinCoeff 3 3 ![1, 3, 5] = 6` for $N_e = 3$, $\nu = 1/3$. -/
@[simp, grind =]
theorem laughlinCoeff_three_three_one_three_five : laughlinCoeff 3 3 ![1, 3, 5] = 6 := by
  have hev := congrArg (MvPolynomial.eval (![1, 2, 3] : Fin 3 → ℤ))
    vandermondePoly_cube_fin_three_int_raw
  rw [laughlinCoeff_three_three_zero_four_five] at hev
  simp only [eval_vandermondePoly_cube_fin_three, map_add, map_zsmul, eval_alternant_fin_three,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
  omega

/-- **Dunne expansion for $N_e = 3, \nu = 1/3$**: over any commutative ring `R`,
`vandermondePoly 3 R ^ 3` equals the exact 5-term Slater–alternant combination
`alternant ![0, 3, 6] - 3 • alternant ![1, 2, 6] - 3 • alternant ![0, 4, 5] +
6 • alternant ![1, 3, 5] - 15 • alternant ![2, 3, 4]`. -/
theorem vandermondePoly_cube_fin_three_eq_alternant (R : Type*) [CommRing R] :
    MvPolynomial.vandermondePoly 3 R ^ 3 =
      TauCeti.alternant (Fin 3) R ![0, 3, 6] -
      3 • TauCeti.alternant (Fin 3) R ![1, 2, 6] -
      3 • TauCeti.alternant (Fin 3) R ![0, 4, 5] +
      6 • TauCeti.alternant (Fin 3) R ![1, 3, 5] -
      15 • TauCeti.alternant (Fin 3) R ![2, 3, 4] := by
  have hint := vandermondePoly_cube_fin_three_int_raw
  rw [laughlinCoeff_three_three_zero_four_five, laughlinCoeff_three_three_one_three_five] at hint
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hint
  rw [map_pow, MvPolynomial.map_vandermondePoly] at hmap
  simp only [map_add, map_alternant, map_intCast_zsmul_alternant, Int.cast_neg, Int.cast_ofNat]
    at hmap
  rw [hmap]
  simp only [neg_smul, MvPolynomial.smul_eq_C_mul, map_ofNat, nsmul_eq_mul]
  ring

end SlaterCoefficients

/-! ### Geometric Potential Factor, Asymptotic Weights, Peak Heights, and Ratios -/

section AsymptoticWeightsAndRatios

/-- Geometric symplectic-potential factor $S(\mu) = \exp(2 \sum_{i} g(\mu_i))$ governing the
large-$s$ norm of the Slater determinant $\Psi_s^{\mu}$. -/
def potentialStateFactor (g : ℝ → ℝ) {N_e : ℕ} (μ : Fin N_e → ℕ) : ℝ :=
  Real.exp (2 * ∑ i : Fin N_e, g (μ i : ℝ))

theorem potentialStateFactor_def (g : ℝ → ℝ) {N_e : ℕ} (μ : Fin N_e → ℕ) :
    potentialStateFactor g μ = Real.exp (2 * ∑ i : Fin N_e, g (μ i : ℝ)) := (rfl)

@[simp]
theorem potentialStateFactor_pos (g : ℝ → ℝ) {N_e : ℕ} (μ : Fin N_e → ℕ) :
    0 < potentialStateFactor g μ :=
  Real.exp_pos _

/-- Product factorization $S(\mu) = \prod_i \exp(2 g(\mu_i))$. -/
theorem potentialStateFactor_eq_prod (g : ℝ → ℝ) {N_e : ℕ} (μ : Fin N_e → ℕ) :
    potentialStateFactor g μ = ∏ i : Fin N_e, Real.exp (2 * g (μ i : ℝ)) := by
  rw [potentialStateFactor_def, mul_sum, Real.exp_sum]

@[simp, grind =]
theorem potentialStateFactor_zero_vars (g : ℝ → ℝ) (μ : Fin 0 → ℕ) :
    potentialStateFactor g μ = 1 := by
  simp [potentialStateFactor_def]

/-- Asymptotic state weight $|a_{\mu}|^2 S(\mu)$ of a Slater tuple $\mu$ in the $s \to \infty$
density profile. -/
def asymptoticStateWeight (g : ℝ → ℝ) (N_e m : ℕ) (μ : Fin N_e → ℕ) : ℝ :=
  ((laughlinCoeff N_e m μ : ℝ) ^ 2) * potentialStateFactor g μ

theorem asymptoticStateWeight_def (g : ℝ → ℝ) (N_e m : ℕ) (μ : Fin N_e → ℕ) :
    asymptoticStateWeight g N_e m μ =
      ((laughlinCoeff N_e m μ : ℝ) ^ 2) * potentialStateFactor g μ := (rfl)

/-- Every asymptotic state weight `asymptoticStateWeight g N_e m μ` is nonnegative. -/
theorem asymptoticStateWeight_nonneg (g : ℝ → ℝ) (N_e m : ℕ) (μ : Fin N_e → ℕ) :
    0 ≤ asymptoticStateWeight g N_e m μ :=
  mul_nonneg (sq_nonneg _) (potentialStateFactor_pos g μ).le

/-- Any exponent tuple with `laughlinCoeff N_e m μ ≠ 0` has strictly positive asymptotic weight. -/
theorem asymptoticStateWeight_pos_of_laughlinCoeff_ne_zero (g : ℝ → ℝ) {N_e m : ℕ}
    {μ : Fin N_e → ℕ} (hμ : laughlinCoeff N_e m μ ≠ 0) :
    0 < asymptoticStateWeight g N_e m μ :=
  mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hμ)) (potentialStateFactor_pos g μ)

/-- Any exponent tuple with `laughlinCoeff N_e m μ = 0` has zero asymptotic weight. -/
theorem asymptoticStateWeight_eq_zero_of_laughlinCoeff_eq_zero (g : ℝ → ℝ) {N_e m : ℕ}
    {μ : Fin N_e → ℕ} (hμ : laughlinCoeff N_e m μ = 0) :
    asymptoticStateWeight g N_e m μ = 0 := by
  rw [asymptoticStateWeight_def, hμ, Int.cast_zero, zero_pow two_ne_zero, zero_mul]

/-- Total asymptotic normalization denominator $\sum_{\mu} |a_{\mu}|^2 S(\mu)$ over
`MvPolynomial.strictMonoTuples N_e N`. -/
def asymptoticTotalWeight (g : ℝ → ℝ) (N N_e m : ℕ) : ℝ :=
  ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N, asymptoticStateWeight g N_e m μ

theorem asymptoticTotalWeight_def (g : ℝ → ℝ) (N N_e m : ℕ) :
    asymptoticTotalWeight g N N_e m =
      ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N, asymptoticStateWeight g N_e m μ := (rfl)

/-- Nonnegativity of `asymptoticTotalWeight g N N_e m`. -/
theorem asymptoticTotalWeight_nonneg (g : ℝ → ℝ) (N N_e m : ℕ) :
    0 ≤ asymptoticTotalWeight g N N_e m :=
  sum_nonneg fun μ _ ↦ asymptoticStateWeight_nonneg g N_e m μ

/-- Strict positivity of `asymptoticTotalWeight` whenever `0 < m` and
`0 < N_e → m * (N_e - 1) < N`, witnessed by the uniform Laughlin state `i ↦ m * i`. -/
theorem asymptoticTotalWeight_pos (g : ℝ → ℝ) {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) :
    0 < asymptoticTotalWeight g N N_e m := by
  let μ₀ : Fin N_e → ℕ := fun i ↦ m * (i : ℕ)
  have hmem : μ₀ ∈ MvPolynomial.strictMonoTuples N_e N := by
    rw [MvPolynomial.mem_strictMonoTuples]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ Nat.mul_lt_mul_of_pos_left hij hm⟩
    exact (Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt i.isLt)).trans_lt (hN i.pos)
  have hcoeff : laughlinCoeff N_e m μ₀ = 1 :=
    MvPolynomial.coeff_vandermondePoly_pow_uniform N_e m ℤ
  rw [asymptoticTotalWeight_def]
  exact sum_pos' (fun μ _ ↦ asymptoticStateWeight_nonneg g N_e m μ)
    ⟨μ₀, hmem, asymptoticStateWeight_pos_of_laughlinCoeff_ne_zero g (by rw [hcoeff]; decide)⟩

private lemma sum_strictMonoTuples_eq_of_gt {N₁ N₂ N_e m : ℕ}
    (hN₁ : 0 < N_e → m * (N_e - 1) < N₁) (hN₂ : 0 < N_e → m * (N_e - 1) < N₂)
    (F : (Fin N_e → ℕ) → ℝ) (hF : ∀ μ, laughlinCoeff N_e m μ = 0 → F μ = 0) :
    ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N₁, F μ =
      ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N₂, F μ := by
  have hle : ∀ {A B : ℕ}, A ≤ B → (0 < N_e → m * (N_e - 1) < A) →
      ∑ μ ∈ MvPolynomial.strictMonoTuples N_e A, F μ =
        ∑ μ ∈ MvPolynomial.strictMonoTuples N_e B, F μ := fun {A B} hAB hA ↦ by
    refine sum_subset (fun μ hμ ↦ ?_) fun μ hμB hnotA ↦ ?_
    · obtain ⟨hbdd, hmono⟩ := MvPolynomial.mem_strictMonoTuples.mp hμ
      exact MvPolynomial.mem_strictMonoTuples.mpr ⟨fun i ↦ (hbdd i).trans_le hAB, hmono⟩
    · by_contra hne
      exact hnotA (mem_strictMonoTuples_of_laughlinCoeff_ne_zero
        (MvPolynomial.mem_strictMonoTuples.mp hμB).2 (fun h0 ↦ hne (hF μ h0)) hA)
  exact (le_total N₁ N₂).elim (fun h ↦ hle h hN₁) (fun h ↦ (hle h hN₂).symm)

/-- Cutoff stabilization of `asymptoticTotalWeight` once `0 < N_e → m * (N_e - 1) < N₁, N₂`. -/
theorem asymptoticTotalWeight_eq_of_gt (g : ℝ → ℝ) {N₁ N₂ N_e m : ℕ}
    (hN₁ : 0 < N_e → m * (N_e - 1) < N₁) (hN₂ : 0 < N_e → m * (N_e - 1) < N₂) :
    asymptoticTotalWeight g N₁ N_e m = asymptoticTotalWeight g N₂ N_e m :=
  sum_strictMonoTuples_eq_of_gt hN₁ hN₂ _ fun _ ↦
    asymptoticStateWeight_eq_zero_of_laughlinCoeff_eq_zero g

/-- Unnormalized asymptotic peak height $\sum_{\mu : k \in \mu} |a_{\mu}|^2 S(\mu)$ at lattice site
$x = k$. -/
def asymptoticPeakHeight (g : ℝ → ℝ) (N N_e m k : ℕ) : ℝ :=
  ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N with ∃ i, μ i = k, asymptoticStateWeight g N_e m μ

theorem asymptoticPeakHeight_def (g : ℝ → ℝ) (N N_e m k : ℕ) :
    asymptoticPeakHeight g N N_e m k =
      ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N with ∃ i, μ i = k,
        asymptoticStateWeight g N_e m μ := (rfl)

/-- Nonnegativity of `asymptoticPeakHeight g N N_e m k`. -/
theorem asymptoticPeakHeight_nonneg (g : ℝ → ℝ) (N N_e m k : ℕ) :
    0 ≤ asymptoticPeakHeight g N N_e m k :=
  sum_nonneg fun μ _ ↦ asymptoticStateWeight_nonneg g N_e m μ

/-- Asymptotic peak-height ratio $R_{k, l}$ between Bohr–Sommerfeld peaks at $x = k$ and $x = l$. -/
def asymptoticPeakRatio (g : ℝ → ℝ) (N N_e m k l : ℕ) : ℝ :=
  asymptoticPeakHeight g N N_e m k / asymptoticPeakHeight g N N_e m l

theorem asymptoticPeakRatio_def (g : ℝ → ℝ) (N N_e m k l : ℕ) :
    asymptoticPeakRatio g N N_e m k l =
      asymptoticPeakHeight g N N_e m k / asymptoticPeakHeight g N N_e m l := (rfl)

/-- **Test-function reorganization bridge**: pairing the Slater-sum numerator of the asymptotic
density profile against any test function `f : ℝ → ℝ` reorganizes over lattice sites
`k ∈ Finset.range N` weighted by `asymptoticPeakHeight g N N_e m k`. -/
theorem sum_asymptoticStateWeight_mul_sum_eq_sum_range (g : ℝ → ℝ) (N N_e m : ℕ) (f : ℝ → ℝ) :
    (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        asymptoticStateWeight g N_e m μ * ∑ j : Fin N_e, f (μ j : ℝ)) =
      ∑ k ∈ range N, asymptoticPeakHeight g N N_e m k * f (k : ℝ) := by
  have hinner : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N,
      (∑ j : Fin N_e, f (μ j : ℝ)) =
        ∑ k ∈ range N, if (∃ i, μ i = k) then f (k : ℝ) else 0 := by
    intro μ hμ
    obtain ⟨hbdd, hmono⟩ := MvPolynomial.mem_strictMonoTuples.mp hμ
    have himg : (univ.image μ) = (range N).filter (fun k ↦ ∃ i, μ i = k) := by
      ext k
      simp only [mem_image, mem_univ, true_and, mem_filter, mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨hi ▸ hbdd i, i, hi⟩, fun ⟨_, i, hi⟩ ↦ ⟨i, hi⟩⟩
    rw [← sum_filter, ← himg, sum_image (fun i _ j _ hij ↦ hmono.injective hij)]
  calc
    (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        asymptoticStateWeight g N_e m μ * ∑ j : Fin N_e, f (μ j : ℝ))
      = ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
          ∑ k ∈ range N,
            (if (∃ i, μ i = k) then asymptoticStateWeight g N_e m μ * f (k : ℝ) else 0) := by
          refine sum_congr rfl fun μ hμ ↦ ?_
          rw [hinner μ hμ, mul_sum]
          exact sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    _ = ∑ k ∈ range N,
          ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
            (if (∃ i, μ i = k) then asymptoticStateWeight g N_e m μ * f (k : ℝ) else 0) :=
          sum_comm
    _ = ∑ k ∈ range N, asymptoticPeakHeight g N N_e m k * f (k : ℝ) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [← sum_filter, ← sum_mul, ← asymptoticPeakHeight_def]

/-- Cutoff stabilization of `asymptoticPeakHeight` once `0 < N_e → m * (N_e - 1) < N₁, N₂`. -/
theorem asymptoticPeakHeight_eq_of_gt (g : ℝ → ℝ) {N₁ N₂ N_e m : ℕ}
    (hN₁ : 0 < N_e → m * (N_e - 1) < N₁) (hN₂ : 0 < N_e → m * (N_e - 1) < N₂) (k : ℕ) :
    asymptoticPeakHeight g N₁ N_e m k = asymptoticPeakHeight g N₂ N_e m k := by
  rw [asymptoticPeakHeight_def, sum_filter, asymptoticPeakHeight_def, sum_filter]
  exact sum_strictMonoTuples_eq_of_gt hN₁ hN₂ _ fun μ h0 ↦ by
    rw [asymptoticStateWeight_eq_zero_of_laughlinCoeff_eq_zero g h0, ite_self]

/-- Cutoff stabilization of `asymptoticPeakRatio` once `0 < N_e → m * (N_e - 1) < N₁, N₂`. -/
theorem asymptoticPeakRatio_eq_of_gt (g : ℝ → ℝ) {N₁ N₂ N_e m : ℕ}
    (hN₁ : 0 < N_e → m * (N_e - 1) < N₁) (hN₂ : 0 < N_e → m * (N_e - 1) < N₂) (k l : ℕ) :
    asymptoticPeakRatio g N₁ N_e m k l = asymptoticPeakRatio g N₂ N_e m k l := by
  rw [asymptoticPeakRatio_def, asymptoticPeakRatio_def,
    asymptoticPeakHeight_eq_of_gt g hN₁ hN₂ k, asymptoticPeakHeight_eq_of_gt g hN₁ hN₂ l]

end AsymptoticWeightsAndRatios

end Papers.arxiv_2107_11360
