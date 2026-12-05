module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01512.OrthogonalGroup

/-!
# Integer Action, Modulo-3 Crank Cycle, and Integral Solutions of $x^2 + 3y^2 = 12n + 4$

Formalizes the integer-coordinate action of the order-$6$ cyclic subgroup
$G = \langle R \rangle \le \mathcal{O}_2(D)$ on the solution set $\mathcal{U}_k$ of
$x^2 + 3y^2 = k$ for even $k$, the modulo-$3$ residue map $\mathfrak{c}$, the directed $6$-cycle
of coordinate residues modulo $3$, the main group-action theorem on $\mathcal{U}_{12n+4}$ in both
concrete and existential forms, congruence obstructions, orbit representatives congruent to
$(1, 1) \pmod{3}$, and explicit $k = 16$ and $k = 12$ benchmarks under standard Lean axioms.

## Main declarations

- `stepR`, `stepR_mem_intSolSet`, `intCast_stepR_eq_mulVec`, `rMat_pow_mulVec_int`: integer step
  map and compatibility with `rMat` powers.
- `intSolToEllipse`, `intSolMulAction`, `crankG_smul_intSolSet_eq_self_iff`: free `crankG`-action
  on `intSolSet k` for positive even `k`.
- `crankMap`, `crankStep`, `crankImage`, `crankCycle`, `crankStep_crankCycle`,
  `mod_three_stepR_crankCycle`, `crankRestricted`, `crankRestrictedFiberEquiv`: modulo-$3$
  residue cycle and fiber bijections.
- `thm_action`, `exists_cyclic_subgroup_thm_action`: concrete and existential formulations of the
  order-$6$ cyclic action on $\mathcal{U}_{12n+4}$ and fibers of $\mathfrak{c}$.
- `intSolSet_eq_empty_of_six_mul_add_four_odd`, `rMat_notMem_intMatrices`,
  `isCrank_crankRestricted`, `six_dvd_intSolCount_of_even_pos`, `not_isCrank_crankMap_sixteen`,
  `erratum_remark_crank_twelve`, `existsUnique_mod_three_one_one_in_orbit`.

## Source correspondence

- `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`):
  - Section 2, , ,
    , : `stepR`, `intCast_stepR_eq_mulVec`,
    `mod_three_stepR_eq_crankMap`, `crankImage`, `crankCycle`, `crankStep_crankCycle`,
    `surjective_crankCycle_on_crankImage`, `mod_three_stepR_crankCycle`.
  - Theorem 2.1: `thm_action`, `exists_cyclic_subgroup_thm_action`,
    `rGen_pow_smul_fiber_crankRestricted`, `crankRestrictedFiberEquivStep`,
    `crankRestrictedFiberEquiv`.
  - Remark 2.2: (i) `even_and_mod_three_eq_one_iff`,
    `intSolSet_eq_empty_of_mod_twelve_eq_ten`, `intSolSet_eq_empty_of_six_mul_add_four_odd`,
    `intSolCount_eq_zero_of_six_mul_add_four_odd`; (ii) `rMat_notMem_intMatrices`;
    (iii) `isCrank_crankRestricted`, `six_dvd_intSolCount_of_even_pos`,
    `not_isCrank_crankMap_sixteen`, `erratum_remark_crank_twelve`;
    (iv) `existsUnique_mod_three_one_one_in_orbit`, `existsUnique_finSix_pow_mod_three_one_one`.

## Formalization Notes

- In `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`, Remark 2.2(iii), , lines
  666–670), the text states that $\mathfrak{c} : \mathcal{U}_k \to (\mathbb{Z}/3\mathbb{Z})^2$ is
  a crank for any positive even $k$: (1) on $\mathcal{U}_{12n+4}$ (e.g., $k = 16$), $\mathfrak{c}$
  misses $(0, b)$ so the codomain must be restricted to `crankImage`
  (`not_isCrank_crankMap_sixteen`, `isCrank_crankRestricted`); (2) when $3 \mid k$ (e.g.,
  $k = 12$, where $(3, 1) \in \mathcal{U}_{12}$), $\mathfrak{c}(\mathcal{U}_{12})$ is disjoint
  from `crankImage` (`erratum_remark_crank_twelve`). Nevertheless, $6 \mid u(k)$ holds for all
  positive even $k$ via the free `crankG`-action (`six_dvd_intSolCount_of_even_pos`).
-/

public section

namespace Papers.arxiv_2101_01512

open Matrix

/-! ### Integer action `stepR` and `MulAction crankG (intSolSet k)` -/

/-- Integer-coordinate counterpart of `rMat`: `(x, y) ↦ ((x - 3y) / 2, (x + y) / 2)`. -/
def stepR (p : ℤ × ℤ) : ℤ × ℤ := ((p.1 - 3 * p.2) / 2, (p.1 + p.2) / 2)
theorem stepR_def (p : ℤ × ℤ) : stepR p = ((p.1 - 3 * p.2) / 2, (p.1 + p.2) / 2) := (rfl)
@[simp, grind =] theorem fst_stepR (p : ℤ × ℤ) : (stepR p).1 = (p.1 - 3 * p.2) / 2 := (rfl)
@[simp, grind =] theorem snd_stepR (p : ℤ × ℤ) : (stepR p).2 = (p.1 + p.2) / 2 := (rfl)

/-- When `k` is even, every `(x, y) ∈ intSolSet k` satisfies `2 ∣ x + y`. -/
theorem two_dvd_add_of_mem_intSolSet {k : ℕ} (heven : Even k) {p : ℤ × ℤ}
    (hp : p ∈ intSolSet k) : 2 ∣ p.1 + p.2 := by
  obtain ⟨m, hm⟩ := heven
  have hp' : p.1 ^ 2 + 3 * p.2 ^ 2 = (2 * m : ℤ) := by rw [mem_intSolSet_iff] at hp; omega
  rcases Int.emod_two_eq_zero_or_one p.1 with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one p.2 with h2 | h2
  · omega
  · have := congrArg (· % 2) hp'
    have hs1 : p.1 ^ 2 % 2 = 0 := by simp [sq, Int.mul_emod, h1]
    have hs2 : 3 * p.2 ^ 2 % 2 = 1 := by simp [sq, Int.mul_emod, h2]
    omega
  · have := congrArg (· % 2) hp'
    have hs1 : p.1 ^ 2 % 2 = 1 := by simp [sq, Int.mul_emod, h1]
    have hs2 : 3 * p.2 ^ 2 % 2 = 0 := by simp [sq, Int.mul_emod, h2]
    omega
  · omega

/-- Whenever `2 ∣ p.1 + p.2`, `2` also divides `p.1 - 3 * p.2`. -/
theorem two_dvd_sub_three_mul_of_dvd_add {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    2 ∣ p.1 - 3 * p.2 := by obtain ⟨t, ht⟩ := hpar; exact ⟨t - 2 * p.2, by linarith⟩

/-- The step map `stepR` preserves the parity condition `2 ∣ p.1 + p.2`. -/
theorem two_dvd_add_stepR {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    2 ∣ (stepR p).1 + (stepR p).2 := by
  obtain ⟨t, ht⟩ := hpar
  have h1 : (stepR p).1 = t - 2 * p.2 := by
    rw [fst_stepR, show p.1 - 3 * p.2 = 2 * (t - 2 * p.2) by linarith]; omega
  have h2 : (stepR p).2 = t := by rw [snd_stepR, ht]; omega
  rw [h1, h2]; exact ⟨t - p.2, by ring⟩

/-- For even `k`, `stepR` maps `intSolSet k` into itself. -/
theorem stepR_mem_intSolSet {k : ℕ} (heven : Even k) {p : ℤ × ℤ} (hp : p ∈ intSolSet k) :
    stepR p ∈ intSolSet k := by
  rw [mem_intSolSet_iff] at hp ⊢
  have hpar := two_dvd_add_of_mem_intSolSet heven (mem_intSolSet_iff.2 hp)
  have h2a : 2 * (stepR p).1 = p.1 - 3 * p.2 :=
    Int.mul_ediv_cancel' (two_dvd_sub_three_mul_of_dvd_add hpar)
  have h2b : 2 * (stepR p).2 = p.1 + p.2 := Int.mul_ediv_cancel' hpar
  have h4 : 4 * ((stepR p).1 ^ 2 + 3 * (stepR p).2 ^ 2) = 4 * (k : ℤ) := by
    calc 4 * ((stepR p).1 ^ 2 + 3 * (stepR p).2 ^ 2)
      _ = (2 * (stepR p).1) ^ 2 + 3 * (2 * (stepR p).2) ^ 2 := by ring
      _ = 4 * (p.1 ^ 2 + 3 * p.2 ^ 2) := by rw [h2a, h2b]; ring
      _ = 4 * (k : ℤ) := by rw [hp]
  omega

/-- Whenever `2 ∣ p.1 + p.2`, the real cast of `stepR p` equals left multiplication by `rMat`. -/
theorem intCast_stepR_eq_mulVec_of_dvd_add {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    vecOfProd (((stepR p).1 : ℝ), ((stepR p).2 : ℝ)) =
      (rMat : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd ((p.1 : ℝ), (p.2 : ℝ)) := by
  have h2a : (2 : ℝ) * ((stepR p).1 : ℝ) = (p.1 : ℝ) - 3 * (p.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (two_dvd_sub_three_mul_of_dvd_add hpar)
  have h2b : (2 : ℝ) * ((stepR p).2 : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hpar
  refine funext fun i ↦ ?_
  match i with
  | 0 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecOfProd_zero, vecOfProd_one,
      rMat_00, rMat_01]
    linarith
  | 1 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecOfProd_zero, vecOfProd_one,
      rMat_10, rMat_11]
    linarith

/-- On `intSolSet k` for even `k`, `stepR` agrees with left multiplication by `rMat` in `ℝ²`. -/
theorem intCast_stepR_eq_mulVec {k : ℕ} (heven : Even k) {p : ℤ × ℤ} (hp : p ∈ intSolSet k) :
    vecOfProd (((stepR p).1 : ℝ), ((stepR p).2 : ℝ)) =
      (rMat : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vecOfProd ((p.1 : ℝ), (p.2 : ℝ)) :=
  intCast_stepR_eq_mulVec_of_dvd_add (two_dvd_add_of_mem_intSolSet heven hp)

/-- Whenever `2 ∣ p.1 + p.2`, iterating `stepR` `m` times agrees with `rMat ^ m` in `ℝ²`. -/
theorem rMat_pow_mulVec_int {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) (m : ℕ) :
    (rMat ^ m : GL (Fin 2) ℝ).val *ᵥ vecOfProd ((p.1 : ℝ), (p.2 : ℝ)) =
      vecOfProd (((stepR^[m] p).1 : ℝ), ((stepR^[m] p).2 : ℝ)) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, pow_succ, Matrix.GeneralLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, ← intCast_stepR_eq_mulVec_of_dvd_add hpar]
    exact ih (two_dvd_add_stepR hpar)

/-- First iterate of `stepR`. -/
theorem stepR_iter_one (p : ℤ × ℤ) : stepR^[1] p = ((p.1 - 3 * p.2) / 2, (p.1 + p.2) / 2) := (rfl)
/-- Second iterate of `stepR` when `2 ∣ p.1 + p.2`. -/
theorem stepR_iter_two {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    stepR^[2] p = ((-p.1 - 3 * p.2) / 2, (p.1 - p.2) / 2) := by
  obtain ⟨t, ht⟩ := hpar
  have h1 : (stepR p).1 = t - 2 * p.2 := by
    rw [fst_stepR, show p.1 - 3 * p.2 = 2 * (t - 2 * p.2) by linarith]; omega
  have h2 : (stepR p).2 = t := by rw [snd_stepR, ht]; omega
  rw [Function.iterate_succ_apply', Function.iterate_one, stepR_def, h1, h2]
  ext <;> dsimp only
  · rw [show t - 2 * p.2 - 3 * t = 2 * (-t - p.2) by ring,
      show -p.1 - 3 * p.2 = 2 * (-t - p.2) by linarith]
  · rw [show t - 2 * p.2 + t = 2 * (t - p.2) by ring,
      show p.1 - p.2 = 2 * (t - p.2) by linarith]
/-- Third iterate of `stepR` equals negation when `2 ∣ p.1 + p.2`. -/
theorem stepR_iter_three {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) : stepR^[3] p = (-p.1, -p.2) := by
  have h := rMat_pow_mulVec_int hpar 3
  rw [rMat_cube_eq_neg_one, Units.val_neg, Units.val_one, Matrix.neg_mulVec,
    Matrix.one_mulVec] at h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [Pi.neg_apply, vecOfProd_zero, vecOfProd_one] at h0 h1
  ext <;> [exact_mod_cast h0.symm; exact_mod_cast h1.symm]
/-- Fourth iterate of `stepR` when `2 ∣ p.1 + p.2`. -/
theorem stepR_iter_four {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    stepR^[4] p = ((-p.1 + 3 * p.2) / 2, (-p.1 - p.2) / 2) := by
  rw [show (4 : ℕ) = 1 + 3 by rfl, Function.iterate_add_apply, stepR_iter_three hpar,
    Function.iterate_one, stepR_def]; ring_nf
/-- Fifth iterate of `stepR` when `2 ∣ p.1 + p.2`. -/
theorem stepR_iter_five {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    stepR^[5] p = ((p.1 + 3 * p.2) / 2, (-p.1 + p.2) / 2) := by
  rw [show (5 : ℕ) = 2 + 3 by rfl, Function.iterate_add_apply, stepR_iter_three hpar,
    stepR_iter_two (by obtain ⟨t, ht⟩ := hpar; exact ⟨-t, by linarith⟩)]; ring_nf
/-- Sixth iterate of `stepR` is the identity when `2 ∣ p.1 + p.2`. -/
theorem stepR_iter_six {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) : stepR^[6] p = p := by
  rw [show (6 : ℕ) = 3 + 3 by rfl, Function.iterate_add_apply, stepR_iter_three hpar,
    stepR_iter_three (by obtain ⟨t, ht⟩ := hpar; exact ⟨-t, by linarith⟩)]; ext <;> simp

/-- Canonical inclusion of `intSolSet k` into `ellipseSet k` via integer-to-real casting. -/
def intSolToEllipse (k : ℕ) (p : intSolSet k) : ellipseSet k :=
  ⟨((p.1.1 : ℝ), (p.1.2 : ℝ)), intCast_mem_ellipseSet_iff.2 p.2⟩
theorem intSolToEllipse_def (k : ℕ) (p : intSolSet k) :
    intSolToEllipse k p = ⟨((p.1.1 : ℝ), (p.1.2 : ℝ)), intCast_mem_ellipseSet_iff.2 p.2⟩ := (rfl)
@[simp, grind =] theorem coe_intSolToEllipse {k : ℕ} (p : intSolSet k) :
    (intSolToEllipse k p : ℝ × ℝ) = ((p.1.1 : ℝ), (p.1.2 : ℝ)) := (rfl)
/-- The inclusion `intSolToEllipse k` is injective. -/
theorem intSolToEllipse_injective (k : ℕ) : Function.Injective (intSolToEllipse k) := fun _ _ h ↦
  Subtype.ext <| Prod.ext (Int.cast_injective (congrArg (fun x ↦ x.1.1) h))
    (Int.cast_injective (congrArg (fun x ↦ x.1.2) h))

/-- Iterating `stepR` stabilizes `intSolSet k` for even `k`. -/
theorem stepR_iter_mem_intSolSet {k : ℕ} (heven : Even k) (m : ℕ) {p : ℤ × ℤ}
    (hp : p ∈ intSolSet k) : stepR^[m] p ∈ intSolSet k := by
  induction m generalizing p with
  | zero => exact hp
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih (stepR_mem_intSolSet heven hp)

private lemma exists_intSolToEllipse_smul {k : ℕ} (heven : Even k) (g : crankG)
    (p : intSolSet k) : ∃ q : intSolSet k, intSolToEllipse k q =
      (g : orthogonalGroupOf dMat) • intSolToEllipse k p := by
  obtain ⟨i, rfl⟩ := exists_pow_lt_six_of_mem_crankG g
  refine ⟨⟨stepR^[i] p.1, stepR_iter_mem_intSolSet heven i p.2⟩, Subtype.ext ?_⟩
  rw [coe_intSolToEllipse, coe_smul_ellipseSet, coe_intSolToEllipse]
  have hcoe : (((rGen ^ (i : ℕ) : crankG) : orthogonalGroupOf dMat).1 :
      Matrix (Fin 2) (Fin 2) ℝ) = (rMat ^ (i : ℕ) : GL (Fin 2) ℝ).val := by simp
  rw [hcoe, rMat_pow_mulVec_int (two_dvd_add_of_mem_intSolSet heven p.2) i, prodOfVec_vecOfProd]

/-- For even `k`, `crankG` acts on `intSolSet k` compatibly with `ellipseSet k`. -/
@[instance_reducible]
noncomputable def intSolMulAction {k : ℕ} (heven : Even k) : MulAction crankG (intSolSet k) where
  smul g p := Classical.choose (exists_intSolToEllipse_smul heven g p)
  one_smul p := intSolToEllipse_injective k <|
    (Classical.choose_spec (exists_intSolToEllipse_smul heven 1 p)).trans (by simp)
  mul_smul g₁ g₂ p := intSolToEllipse_injective k <| by
    have h12 := Classical.choose_spec (exists_intSolToEllipse_smul heven (g₁ * g₂) p)
    have h2 := Classical.choose_spec (exists_intSolToEllipse_smul heven g₂ p)
    have h1 := Classical.choose_spec (exists_intSolToEllipse_smul heven g₁
      (Classical.choose (exists_intSolToEllipse_smul heven g₂ p)))
    calc intSolToEllipse k (Classical.choose (exists_intSolToEllipse_smul heven (g₁ * g₂) p))
      _ = ((g₁ * g₂ : crankG) : orthogonalGroupOf dMat) • intSolToEllipse k p := h12
      _ = (g₁ : orthogonalGroupOf dMat) • ((g₂ : orthogonalGroupOf dMat) •
            intSolToEllipse k p) := by simp [mul_smul]
      _ = (g₁ : orthogonalGroupOf dMat) • intSolToEllipse k
            (Classical.choose (exists_intSolToEllipse_smul heven g₂ p)) :=
          congrArg ((g₁ : orthogonalGroupOf dMat) • ·) h2.symm
      _ = intSolToEllipse k (Classical.choose (exists_intSolToEllipse_smul heven g₁
            (Classical.choose (exists_intSolToEllipse_smul heven g₂ p)))) := h1.symm
/-- Scoped `MulAction` of `crankG` on `intSolSet k` when `[Fact (Even k)]` holds. -/
noncomputable scoped instance instMulActionCrankGIntSolSet {k : ℕ} [Fact (Even k)] :
    MulAction crankG (intSolSet k) := intSolMulAction Fact.out
/-- Scoped parity fact `Even (12 * n + 4)`. -/
scoped instance instFactEvenTwelveMulAddFour (n : ℕ) : Fact (Even (12 * n + 4)) :=
  ⟨⟨6 * n + 2, by ring⟩⟩
/-- Scoped parity fact `Even 16`. -/
scoped instance instFactEvenSixteen : Fact (Even 16) := ⟨⟨8, by norm_num⟩⟩

@[simp, grind =]
theorem coe_intSolToEllipse_smul {k : ℕ} [Fact (Even k)] (g : crankG) (p : intSolSet k) :
    intSolToEllipse k (g • p) = (g : orthogonalGroupOf dMat) • intSolToEllipse k p :=
  Classical.choose_spec (exists_intSolToEllipse_smul Fact.out g p)
@[simp, grind =]
theorem rGen_pow_smul_intSolSet {k : ℕ} [Fact (Even k)] (m : ℕ) (p : intSolSet k) :
    ((rGen ^ m • p : intSolSet k) : ℤ × ℤ) = stepR^[m] p.1 := by
  have h1 : intSolToEllipse k (rGen ^ m • p) =
      intSolToEllipse k ⟨stepR^[m] p.1, stepR_iter_mem_intSolSet Fact.out m p.2⟩ := by
    rw [coe_intSolToEllipse_smul]
    apply Subtype.ext; rw [coe_smul_ellipseSet, coe_intSolToEllipse, coe_intSolToEllipse]
    have hcoe : ((rGen ^ m : crankG).1.1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (rMat ^ m : GL (Fin 2) ℝ).val := by simp
    rw [hcoe, rMat_pow_mulVec_int (two_dvd_add_of_mem_intSolSet Fact.out p.2) m,
      prodOfVec_vecOfProd]
  exact congrArg Subtype.val (intSolToEllipse_injective k h1)
@[simp, grind =] theorem rGen_smul_intSolSet {k : ℕ} [Fact (Even k)] (p : intSolSet k) :
    ((rGen • p : intSolSet k) : ℤ × ℤ) = stepR p.1 := by simpa using rGen_pow_smul_intSolSet 1 p

/-- For any positive even `k`, `crankG` acts freely on `intSolSet k`. -/
theorem crankG_smul_intSolSet_eq_self_iff {k : ℕ} [Fact (Even k)] (hk : 0 < k)
    (g : crankG) (p : intSolSet k) : g • p = p ↔ g = 1 := by
  refine ⟨fun hg ↦ ?_, fun h ↦ by simp [h]⟩
  have hg' : (g : orthogonalGroupOf dMat) • intSolToEllipse k p = intSolToEllipse k p := by
    rw [← coe_intSolToEllipse_smul, hg]
  exact (crankG_smul_ellipseSet_eq_self_iff hk g (intSolToEllipse k p)).1 hg'

/-! ### Modulo-3 crank map, directed 6-cycle, and fiber equivalences -/

/-- Modulo-`3` crank map $\mathfrak{c} : \mathbb{Z}^2 \to (\mathbb{Z}/3\mathbb{Z})^2$,
`(x, y) ↦ (2x, 2(x + y))`. -/
def crankMap (p : ℤ × ℤ) : ZMod 3 × ZMod 3 := ((2 : ZMod 3) * p.1, (2 : ZMod 3) * (p.1 + p.2))
theorem crankMap_def (p : ℤ × ℤ) :
    crankMap p = ((2 : ZMod 3) * p.1, (2 : ZMod 3) * (p.1 + p.2)) := (rfl)
@[simp, grind =] theorem fst_crankMap (p : ℤ × ℤ) : (crankMap p).1 = (2 : ZMod 3) * p.1 := (rfl)
@[simp, grind =] theorem snd_crankMap (p : ℤ × ℤ) :
    (crankMap p).2 = (2 : ZMod 3) * (p.1 + p.2) := (rfl)

/-- Induced modulo-`3` step map on $(\mathbb{Z}/3\mathbb{Z})^2$: `(u, v) ↦ (2u, 2(u + v))`. -/
def crankStep (w : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (2 * w.1, 2 * (w.1 + w.2))
theorem crankStep_def (w : ZMod 3 × ZMod 3) : crankStep w = (2 * w.1, 2 * (w.1 + w.2)) := (rfl)
@[simp, grind =] theorem fst_crankStep (w : ZMod 3 × ZMod 3) : (crankStep w).1 = 2 * w.1 := (rfl)
@[simp, grind =] theorem snd_crankStep (w : ZMod 3 × ZMod 3) :
    (crankStep w).2 = 2 * (w.1 + w.2) := (rfl)

/-- The `6`-element subset `{(1, 1), (2, 1), (1, 0), (2, 2), (1, 2), (2, 0)}` of
`ZMod 3 × ZMod 3` with nonzero first coordinate. -/
def crankImage : Finset (ZMod 3 × ZMod 3) := {(1, 1), (2, 1), (1, 0), (2, 2), (1, 2), (2, 0)}
theorem crankImage_def : crankImage = {(1, 1), (2, 1), (1, 0), (2, 2), (1, 2), (2, 0)} := (rfl)
@[simp, grind =] theorem mem_crankImage_iff {w : ZMod 3 × ZMod 3} : w ∈ crankImage ↔ w.1 ≠ 0 := by
  rcases w with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
/-- The finite set `crankImage` has cardinality `6`. -/
@[simp] theorem crankImage_card : crankImage.card = 6 := by decide
/-- The subtype `{w // w ∈ crankImage}` has `Nat.card` equal to `6`. -/
theorem natCard_crankImage : Nat.card {w // w ∈ crankImage} = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, crankImage_card]
/-- Membership in `crankImage` is preserved and reflected by `crankStep`. -/
theorem crankStep_mem_crankImage_iff {w : ZMod 3 × ZMod 3} :
    crankStep w ∈ crankImage ↔ w ∈ crankImage := by
  rcases w with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- Explicit `6`-cycle ordering `![(1, 1), (2, 1), (1, 0), (2, 2), (1, 2), (2, 0)]` of
modulo-`3` coordinate residues under `crankStep`. -/
def crankCycle : Fin 6 → ZMod 3 × ZMod 3 := ![(1, 1), (2, 1), (1, 0), (2, 2), (1, 2), (2, 0)]
theorem crankCycle_def : crankCycle = ![(1, 1), (2, 1), (1, 0), (2, 2), (1, 2), (2, 0)] := (rfl)
@[simp, grind =] theorem crankCycle_zero : crankCycle 0 = (1, 1) := (rfl)
@[simp, grind =] theorem crankCycle_one : crankCycle 1 = (2, 1) := (rfl)
@[simp, grind =] theorem crankCycle_two : crankCycle 2 = (1, 0) := (rfl)
@[simp, grind =] theorem crankCycle_three : crankCycle 3 = (2, 2) := (rfl)
@[simp, grind =] theorem crankCycle_four : crankCycle 4 = (1, 2) := (rfl)
@[simp, grind =] theorem crankCycle_five : crankCycle 5 = (2, 0) := (rfl)
/-- Every vertex of `crankCycle` belongs to `crankImage`. -/
theorem crankCycle_mem_crankImage (i : Fin 6) : crankCycle i ∈ crankImage := by revert i; decide
/-- Applying `crankStep` advances `crankCycle` by `+ 1` in `Fin 6`. -/
theorem crankStep_crankCycle (i : Fin 6) : crankStep (crankCycle i) = crankCycle (i + 1) := by
  revert i; decide
/-- Every element of `crankImage` occurs at a unique index of `crankCycle`. -/
theorem surjective_crankCycle_on_crankImage :
    ∀ w ∈ crankImage, ∃! i : Fin 6, crankCycle i = w := by
  change ∀ w ∈ crankImage, ∃ i : Fin 6, crankCycle i = w ∧ ∀ j : Fin 6, crankCycle j = w → j = i
  decide

/-- Whenever `2 ∣ p.1 + p.2`, the modulo-`3` residue of `stepR p` equals `crankMap p`. -/
theorem mod_three_stepR_eq_crankMap {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    (((stepR p).1 : ZMod 3), ((stepR p).2 : ZMod 3)) = crankMap p := by
  have h2a : (2 : ZMod 3) * ((stepR p).1 : ZMod 3) = (p.1 : ZMod 3) := by
    have h := congrArg (Int.cast : ℤ → ZMod 3)
      (Int.mul_ediv_cancel' (two_dvd_sub_three_mul_of_dvd_add hpar))
    push_cast at h; simpa [show (3 : ZMod 3) = 0 by decide] using h
  have h2b : (2 : ZMod 3) * ((stepR p).2 : ZMod 3) = (p.1 : ZMod 3) + (p.2 : ZMod 3) := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) (Int.mul_ediv_cancel' hpar)
    push_cast at h; exact h
  ext <;> dsimp only
  · rw [fst_crankMap, ← h2a, ← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  · rw [snd_crankMap, ← h2b, ← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]

/-- `12 * n + 4` is even for every `n : ℕ`. -/
theorem even_twelve_mul_add_four (n : ℕ) : Even (12 * n + 4) := ⟨6 * n + 2, by ring⟩

/-- For `p ∈ intSolSet (12 * n + 4)`, if the modulo-`3` residue of `p` equals `crankCycle i`,
then the modulo-`3` residue of `stepR p` equals `crankCycle (i + 1)`. -/
theorem mod_three_stepR_crankCycle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ intSolSet (12 * n + 4))
    {i : Fin 6} (hi : ((p.1 : ZMod 3), (p.2 : ZMod 3)) = crankCycle i) :
    (((stepR p).1 : ZMod 3), ((stepR p).2 : ZMod 3)) = crankCycle (i + 1) := by
  rw [mod_three_stepR_eq_crankMap (two_dvd_add_of_mem_intSolSet (even_twelve_mul_add_four n) hp),
    show crankMap p = crankStep ((p.1 : ZMod 3), (p.2 : ZMod 3)) from rfl, hi,
    crankStep_crankCycle]

/-- Restriction of `crankStep` to `{w // w ∈ crankImage}`. -/
def crankStepRestricted (w : {w // w ∈ crankImage}) : {w // w ∈ crankImage} :=
  ⟨crankStep w.1, crankStep_mem_crankImage_iff.2 w.2⟩
theorem crankStepRestricted_def (w : {w // w ∈ crankImage}) :
    crankStepRestricted w = ⟨crankStep w.1, crankStep_mem_crankImage_iff.2 w.2⟩ := (rfl)
@[simp, grind =] theorem coe_crankStepRestricted (w : {w // w ∈ crankImage}) :
    (crankStepRestricted w : ZMod 3 × ZMod 3) = crankStep w.1 := (rfl)

/-- Six-fold iteration of `crankStep` is the identity on `ZMod 3 × ZMod 3`. -/
theorem crankStep_pow_six (w : ZMod 3 × ZMod 3) : crankStep^[6] w = w := by
  rcases w with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- `crankStep` acts transitively as a `6`-cycle on `crankImage`. -/
theorem crankStep_transitive_on_crankImage (w₁ w₂ : ZMod 3 × ZMod 3)
    (h₁ : w₁ ∈ crankImage) (h₂ : w₂ ∈ crankImage) : ∃ i : Fin 6, crankStep^[i] w₁ = w₂ := by
  revert w₁ w₂ h₁ h₂; decide

/-- The orbit map `i ↦ crankStep^[i] w` is injective on `Fin 6` for every `w ∈ crankImage`. -/
theorem crankStep_iter_injective_on_finSix {w : ZMod 3 × ZMod 3} (hw : w ∈ crankImage) :
    Function.Injective (fun i : Fin 6 ↦ crankStep^[i] w) := by revert w hw; decide

/-- Every solution in `intSolSet (12 * n + 4)` has `crankMap` value in `crankImage`. -/
theorem crankMap_mem_crankImage {n : ℕ} (x : intSolSet (12 * n + 4)) :
    crankMap x.1 ∈ crankImage := by
  rw [mem_crankImage_iff, fst_crankMap]
  have hz : (x.1.1 : ZMod 3) ^ 2 = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod 3) (mem_intSolSet_iff.1 x.2); push_cast at hcast
    simpa [show (3 : ZMod 3) = 0 by decide, show (12 : ZMod 3) = 0 by decide,
      show (4 : ZMod 3) = 1 by decide] using hcast
  intro hzero
  have hx0 : (x.1.1 : ZMod 3) = 0 := by
    have : (2 : ZMod 3) * (2 * (x.1.1 : ZMod 3)) = 0 := by rw [hzero, mul_zero]
    rwa [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul] at this
  rw [hx0] at hz; norm_num at hz

/-- Codomain-restricted crank map $\mathfrak{c} : \mathcal{U}_{12n+4} \to \mathrm{crankImage}$. -/
def crankRestricted (n : ℕ) (x : intSolSet (12 * n + 4)) : {w // w ∈ crankImage} :=
  ⟨crankMap x.1, crankMap_mem_crankImage x⟩
theorem crankRestricted_def (n : ℕ) (x : intSolSet (12 * n + 4)) :
    crankRestricted n x = ⟨crankMap x.1, crankMap_mem_crankImage x⟩ := (rfl)
@[simp, grind =] theorem coe_crankRestricted_apply (n : ℕ) (x : intSolSet (12 * n + 4)) :
    (crankRestricted n x : ZMod 3 × ZMod 3) = crankMap x.1 := (rfl)

/-- `crankMap` intertwines `stepR` with `crankStep` whenever `2 ∣ p.1 + p.2`. -/
theorem crankMap_stepR {p : ℤ × ℤ} (hpar : 2 ∣ p.1 + p.2) :
    crankMap (stepR p) = crankStep (crankMap p) := by
  have h := mod_three_stepR_eq_crankMap hpar
  rw [crankMap_def, show ((stepR p).1 : ZMod 3) = (crankMap p).1 from congrArg Prod.fst h,
    show ((stepR p).2 : ZMod 3) = (crankMap p).2 from congrArg Prod.snd h]; rfl

/-- On `intSolSet k` for even `k`, `crankMap (stepR x.1) = crankStep (crankMap x.1)`. -/
theorem crankMap_stepR_intSolSet {k : ℕ} (heven : Even k) (x : intSolSet k) :
    crankMap (stepR x.1) = crankStep (crankMap x.1) :=
  crankMap_stepR (two_dvd_add_of_mem_intSolSet heven x.2)

/-- For even `k`, `stepR` induces a permutation of `intSolSet k`. -/
def stepREquiv {k : ℕ} (heven : Even k) : intSolSet k ≃ intSolSet k where
  toFun x := ⟨stepR x.1, stepR_mem_intSolSet heven x.2⟩
  invFun x := ⟨stepR^[5] x.1, stepR_iter_mem_intSolSet heven 5 x.2⟩
  left_inv x := Subtype.ext <| by
    simpa [Function.iterate_succ_apply'] using
      stepR_iter_six (two_dvd_add_of_mem_intSolSet heven x.2)
  right_inv x := Subtype.ext <| by
    simpa only [show (6 : ℕ) = 1 + 5 by rfl, Function.iterate_add_apply, Function.iterate_one]
      using stepR_iter_six (two_dvd_add_of_mem_intSolSet heven x.2)

@[simp, grind =] theorem coe_stepREquiv_apply {k : ℕ} (heven : Even k) (x : intSolSet k) :
    ((stepREquiv heven x : intSolSet k) : ℤ × ℤ) = stepR x.1 := (rfl)

private lemma crankStep_injective : Function.Injective crankStep := by decide
private lemma crankStepRestricted_injective : Function.Injective crankStepRestricted :=
  fun _ _ h ↦ Subtype.ext (crankStep_injective (congrArg Subtype.val h))

private lemma coe_crankStepRestricted_iter (m : ℕ) (w : {w // w ∈ crankImage}) :
    (crankStepRestricted^[m] w : ZMod 3 × ZMod 3) = crankStep^[m] w.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_crankStepRestricted, ih]

/-- Applying `stepR` gives a bijection between adjacent fibers of `crankRestricted n`. -/
def crankRestrictedFiberEquivStep (n : ℕ) (w : {w // w ∈ crankImage}) :
    (crankRestricted n ⁻¹' {w}) ≃ (crankRestricted n ⁻¹' {crankStepRestricted w}) where
  toFun x := ⟨stepREquiv (even_twelve_mul_add_four n) x.1, by
    have hx : crankMap x.1.1 = w.1 := congrArg Subtype.val x.2
    apply Subtype.ext; rw [coe_crankRestricted_apply, coe_stepREquiv_apply,
      crankMap_stepR_intSolSet (even_twelve_mul_add_four n) x.1, hx]; rfl⟩
  invFun y := ⟨(stepREquiv (even_twelve_mul_add_four n)).symm y.1, by
    have hy : crankMap y.1.1 = crankStep w.1 := congrArg Subtype.val y.2
    have hstep := congrArg (fun z : intSolSet (12 * n + 4) ↦ crankMap z.1)
      ((stepREquiv (even_twelve_mul_add_four n)).apply_symm_apply y.1)
    rw [coe_stepREquiv_apply, crankMap_stepR_intSolSet (even_twelve_mul_add_four n)] at hstep
    exact Subtype.ext (crankStep_injective (hstep.trans hy))⟩
  left_inv x := Subtype.ext <| (stepREquiv (even_twelve_mul_add_four n)).left_inv x.1
  right_inv y := Subtype.ext <| (stepREquiv (even_twelve_mul_add_four n)).right_inv y.1

private def crankRestrictedFiberEquivStepIter (n : ℕ) :
    ∀ (m : ℕ) (w : {w // w ∈ crankImage}),
      (crankRestricted n ⁻¹' {w}) ≃ (crankRestricted n ⁻¹' {crankStepRestricted^[m] w})
  | 0, _ => Equiv.refl _
  | m + 1, w => by
    rw [Function.iterate_succ_apply']
    exact (crankRestrictedFiberEquivStepIter n m w).trans
      (crankRestrictedFiberEquivStep n (crankStepRestricted^[m] w))

/-- All fibers of `crankRestricted n` over `crankImage` are in bijection. -/
noncomputable def crankRestrictedFiberEquiv (n : ℕ) (w₁ w₂ : {w // w ∈ crankImage}) :
    (crankRestricted n ⁻¹' {w₁}) ≃ (crankRestricted n ⁻¹' {w₂}) :=
  have htr : ∃ i : Fin 6, crankStepRestricted^[i] w₁ = w₂ := by
    obtain ⟨i, hi⟩ := crankStep_transitive_on_crankImage w₁.1 w₂.1 w₁.2 w₂.2
    exact ⟨i, Subtype.ext ((coe_crankStepRestricted_iter i w₁).trans hi)⟩
  let i := Classical.choose htr
  (crankRestrictedFiberEquivStepIter n i w₁).trans
    (Equiv.cast (by rw [Classical.choose_spec htr]))

private lemma crankRestricted_rGen_pow_smul (n m : ℕ) (x : intSolSet (12 * n + 4)) :
    crankRestricted n (rGen ^ m • x) = crankStepRestricted^[m] (crankRestricted n x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, Function.iterate_succ_apply', ← ih]
    exact Subtype.ext <| by
      rw [coe_crankRestricted_apply, coe_crankStepRestricted, coe_crankRestricted_apply,
        rGen_smul_intSolSet, crankMap_stepR_intSolSet (even_twelve_mul_add_four n)]

/-- Acting by `rGen ^ m` maps the fiber of `crankRestricted n` over `w` onto the fiber over
`crankStepRestricted^[m] w`. -/
theorem rGen_pow_smul_fiber_crankRestricted (n m : ℕ) (w : {w // w ∈ crankImage}) :
    ((rGen ^ m : crankG) • ·) '' (crankRestricted n ⁻¹' {w}) =
      crankRestricted n ⁻¹' {crankStepRestricted^[m] w} := by
  ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx ▸ crankRestricted_rGen_pow_smul n m x, fun hy ↦ ?_⟩
  refine ⟨(rGen ^ m)⁻¹ • y, crankStepRestricted_injective.iterate m ?_, smul_inv_smul _ y⟩
  rw [← crankRestricted_rGen_pow_smul n m, smul_inv_smul, hy]

/-- Concrete group-action properties on `intSolSet (12 * n + 4)`: `crankG` acts freely,
`crankMap` lands in `crankImage`, `stepR` intertwines `crankMap` with `crankStep`, `crankStep`
acts transitively as a `6`-cycle on `crankImage`, and `stepR` maps adjacent fibers bijectively. -/
theorem thm_action (n : ℕ) :
    (∀ (g : crankG) (x : intSolSet (12 * n + 4)), g • x = x → g = 1) ∧
    (∀ x : intSolSet (12 * n + 4), crankMap x.1 ∈ crankImage) ∧
    (∀ x : intSolSet (12 * n + 4), crankMap (stepR x.1) = crankStep (crankMap x.1)) ∧
    (∀ w₁ ∈ crankImage, ∀ w₂ ∈ crankImage, ∃ i : Fin 6, crankStep^[i] w₁ = w₂) ∧
    (∀ w : {w // w ∈ crankImage}, Function.Bijective (crankRestrictedFiberEquivStep n w)) :=
  ⟨fun g x hg ↦ (crankG_smul_intSolSet_eq_self_iff (by omega) g x).1 hg,
   fun x ↦ crankMap_mem_crankImage x,
   fun x ↦ crankMap_stepR_intSolSet (even_twelve_mul_add_four n) x,
   fun w₁ h₁ w₂ h₂ ↦ crankStep_transitive_on_crankImage w₁ w₂ h₁ h₂,
   fun w ↦ (crankRestrictedFiberEquivStep n w).bijective⟩

/-- For every `n : ℕ`, there exists an order-`6` cyclic subgroup `G ≤ orthogonalGroupOf dMat`
whose restricted matrix action stabilizes `intSolSet (12 * n + 4)`, acts freely on
`intSolSet (12 * n + 4)`, and permutes the six fibers of `crankRestricted n` transitively. -/
theorem exists_cyclic_subgroup_thm_action (n : ℕ) :
    ∃ (G : Subgroup (orthogonalGroupOf dMat)) (_ : IsCyclic G)
      (_ : MulAction G (intSolSet (12 * n + 4))),
      Nat.card G = 6 ∧
      (∀ (g : G) (p : intSolSet (12 * n + 4)),
        intSolToEllipse (12 * n + 4) (g • p) =
          (g : orthogonalGroupOf dMat) • intSolToEllipse (12 * n + 4) p) ∧
      (∀ (g : G) (p : intSolSet (12 * n + 4)), g • p = p → g = 1) ∧
      (∀ (g : G) (w : {w // w ∈ crankImage}),
        ∃ w' : {w // w ∈ crankImage},
          (g • ·) '' (crankRestricted n ⁻¹' {w}) = crankRestricted n ⁻¹' {w'}) ∧
      (∀ w₁ w₂ : {w // w ∈ crankImage},
        ∃ g : G, (g • ·) '' (crankRestricted n ⁻¹' {w₁}) = crankRestricted n ⁻¹' {w₂}) := by
  refine ⟨crankG, instIsCyclicCrankG, inferInstance, natCard_crankG,
    fun g p ↦ coe_intSolToEllipse_smul g p,
    fun g p hg ↦ (crankG_smul_intSolSet_eq_self_iff (by omega) g p).1 hg, ?_, ?_⟩
  · intro g w; obtain ⟨i, rfl⟩ := exists_pow_lt_six_of_mem_crankG g
    exact ⟨crankStepRestricted^[i] w, rGen_pow_smul_fiber_crankRestricted n i w⟩
  · intro w₁ w₂
    obtain ⟨i, hi⟩ := crankStep_transitive_on_crankImage w₁.1 w₂.1 w₁.2 w₂.2
    have hwi : crankStepRestricted^[i] w₁ = w₂ :=
      Subtype.ext ((coe_crankStepRestricted_iter i w₁).trans hi)
    exact ⟨rGen ^ (i : ℕ), hwi ▸ rGen_pow_smul_fiber_crankRestricted n i w₁⟩

/-! ### Congruence obstructions, non-integrality, repaired crank, Erratum 2, and orbits -/

/-- `k` is even and congruent to `1` modulo `3` if and only if `k ≡ 4 [MOD 6]`. -/
theorem even_and_mod_three_eq_one_iff (k : ℕ) : Even k ∧ k % 3 = 1 ↔ k % 6 = 4 := by
  rw [Nat.even_iff]; omega

private lemma zmod_twelve_sq_add_three_mul_sq_ne_ten (a b : ZMod 12) :
    a ^ 2 + 3 * b ^ 2 ≠ 10 := by fin_cases a <;> fin_cases b <;> decide

/-- If `k % 12 = 10`, then `intSolSet k` is empty. -/
theorem intSolSet_eq_empty_of_mod_twelve_eq_ten {k : ℕ} (hk : k % 12 = 10) : intSolSet k = ∅ := by
  ext ⟨x, y⟩; simp only [mem_intSolSet_iff, Set.mem_empty_iff_false, iff_false]; intro hxy
  have hcast := congrArg (Int.cast : ℤ → ZMod 12) hxy; push_cast at hcast
  have hk12 : (k : ZMod 12) = 10 := by rw [← ZMod.natCast_mod, hk]; norm_num
  rw [hk12] at hcast
  exact zmod_twelve_sq_add_three_mul_sq_ne_ten (x : ZMod 12) (y : ZMod 12) hcast

/-- If `k % 12 = 10`, then `intSolCount k = 0`. -/
theorem intSolCount_eq_zero_of_mod_twelve_eq_ten {k : ℕ} (hk : k % 12 = 10) :
    intSolCount k = 0 :=
  (intSolCount_eq_zero_iff k).2 (intSolSet_eq_empty_of_mod_twelve_eq_ten hk)

/-- If `q` is odd, then `intSolSet (6 * q + 4)` is empty. -/
theorem intSolSet_eq_empty_of_six_mul_add_four_odd {q : ℕ} (hq : Odd q) :
    intSolSet (6 * q + 4) = ∅ := by
  obtain ⟨m, rfl⟩ := hq; exact intSolSet_eq_empty_of_mod_twelve_eq_ten (by omega)

/-- If `q` is odd, then `intSolCount (6 * q + 4) = 0`. -/
theorem intSolCount_eq_zero_of_six_mul_add_four_odd {q : ℕ} (hq : Odd q) :
    intSolCount (6 * q + 4) = 0 :=
  (intSolCount_eq_zero_iff (6 * q + 4)).2 (intSolSet_eq_empty_of_six_mul_add_four_odd hq)

/-- The matrix `rMat` does not have integer entries. -/
theorem rMat_notMem_intMatrices :
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map (Int.cast : ℤ → ℝ) = (rMat : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨M, hM⟩
  have h00 := congrFun (congrFun hM 0) 0; simp only [Matrix.map_apply, rMat_00] at h00
  have hZ : 2 * M 0 0 = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (M 0 0 : ℤ) = 1)
  omega

/-- The codomain-restricted map `crankRestricted n` is a Dyson crank for every `n : ℕ`. -/
theorem isCrank_crankRestricted (n : ℕ) : IsCrank (crankRestricted n) :=
  (isCrank_iff _).2 ⟨instFiniteIntSolSet (12 * n + 4), fun w₁ w₂ ↦
    Nat.card_congr (crankRestrictedFiberEquiv n w₁ w₂)⟩

/-- For every positive even integer `k`, `6 ∣ intSolCount k`. -/
theorem six_dvd_intSolCount_of_even_pos {k : ℕ} (hk : 0 < k) (heven : Even k) :
    6 ∣ intSolCount k := by
  classical
  have : Fact (Even k) := ⟨heven⟩
  let Ω := Quotient (MulAction.orbitRel crankG (intSolSet k))
  have horb : ∀ ω : Ω, MulAction.orbit crankG ω.out ≃ crankG := fun ω ↦
    Equiv.symm <| Equiv.ofBijective (fun g ↦ ⟨g • ω.out, g, rfl⟩)
      ⟨fun g₁ g₂ hg ↦ by
        have h12 : g₁ • ω.out = g₂ • ω.out := congrArg Subtype.val hg
        have h' : (g₁⁻¹ * g₂) • ω.out = ω.out := by rw [mul_smul, ← h12, inv_smul_smul]
        exact eq_of_inv_mul_eq_one ((crankG_smul_intSolSet_eq_self_iff hk (g₁⁻¹ * g₂)
          ω.out).1 h'),
       fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  have _ : Finite Ω := Quotient.finite _
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hcard : intSolCount k = ∑ _ : Ω, 6 := by
    rw [intSolCount_def, Nat.card_congr (MulAction.selfEquivSigmaOrbits crankG (intSolSet k)),
      Nat.card_sigma]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [Nat.card_congr (horb ω), natCard_crankG]
  rw [hcard, Finset.sum_const, smul_eq_mul, mul_comm]; exact dvd_mul_right 6 _

/-- Without restricting the codomain to `crankImage`, the full map into `ZMod 3 × ZMod 3` fails
`IsCrank` on `intSolSet 16`. -/
theorem not_isCrank_crankMap_sixteen : ¬ IsCrank (fun x : intSolSet 16 ↦ crankMap x.1) := by
  intro hc
  have h22 : ((2 : ℤ), (2 : ℤ)) ∈ intSolSet 16 := by simp
  have hfib0 : ((fun x : intSolSet 16 ↦ crankMap x.1) ⁻¹' {(0, 0)}) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h0; have hm := crankMap_mem_crankImage (n := 1) x
    rw [h0] at hm; exact absurd hm (by decide)
  have heq := hc.card_fiber_eq (0, 0) (crankMap (2, 2))
  rw [hfib0, Nat.card_of_isEmpty] at heq
  have hpos : 0 < Nat.card ((fun x : intSolSet 16 ↦ crankMap x.1) ⁻¹' {crankMap (2, 2)}) :=
    (Set.natCard_pos (Set.toFinite _)).2 ⟨⟨(2, 2), h22⟩, rfl⟩
  omega

/-- At `k = 12`, `(3, 1)` belongs to `intSolSet 12`, yet every `p ∈ intSolSet 12` satisfies
`crankMap p ∉ crankImage` and `(x ↦ crankMap x.1)` fails `IsCrank`. -/
theorem erratum_remark_crank_twelve :
    0 < 12 ∧ Even 12 ∧ ((3 : ℤ), (1 : ℤ)) ∈ intSolSet 12 ∧
    (∀ p ∈ intSolSet 12, crankMap p ∉ crankImage) ∧
    ¬ IsCrank (fun x : intSolSet 12 ↦ crankMap x.1) := by
  have h31 : ((3 : ℤ), (1 : ℤ)) ∈ intSolSet 12 := by simp
  have hnot_img : ∀ p ∈ intSolSet 12, crankMap p ∉ crankImage := by
    intro p hp; rw [mem_crankImage_iff, fst_crankMap, not_not]
    have hcast := congrArg (Int.cast : ℤ → ZMod 3) (mem_intSolSet_iff.1 hp); push_cast at hcast
    have hz : (p.1 : ZMod 3) ^ 2 = 0 := by
      simpa [show (3 : ZMod 3) = 0 by decide, show (12 : ZMod 3) = 0 by decide] using hcast
    rw [(by decide : ∀ a : ZMod 3, a ^ 2 = 0 → a = 0) _ hz, mul_zero]
  refine ⟨by norm_num, ⟨6, by norm_num⟩, h31, hnot_img, fun hc ↦ ?_⟩
  have hfib11 : ((fun x : intSolSet 12 ↦ crankMap x.1) ⁻¹' {(1, 1)}) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hx ↦ hnot_img x.1 x.2 (hx ▸ (by decide : ((1 : ZMod 3), (1 : ZMod 3)) ∈ crankImage))
  have heq := hc.card_fiber_eq (1, 1) (crankMap (3, 1))
  rw [hfib11, Nat.card_of_isEmpty] at heq
  have hpos : 0 < Nat.card ((fun x : intSolSet 12 ↦ crankMap x.1) ⁻¹' {crankMap (3, 1)}) :=
    (Set.natCard_pos (Set.toFinite _)).2 ⟨⟨(3, 1), h31⟩, rfl⟩
  omega

/-- Each `crankG`-orbit on `intSolSet (12 * n + 4)` contains a unique representative whose
coordinates are both congruent to `1` modulo `3`. -/
theorem existsUnique_mod_three_one_one_in_orbit {n : ℕ} (p : intSolSet (12 * n + 4)) :
    ∃! q : intSolSet (12 * n + 4),
      q ∈ MulAction.orbit crankG p ∧ q.1.1 ≡ 1 [ZMOD 3] ∧ q.1.2 ≡ 1 [ZMOD 3] := by
  have hres_step : ∀ (m : ℕ) (x : intSolSet (12 * n + 4)),
      (((stepR^[m] x.1).1 : ZMod 3), ((stepR^[m] x.1).2 : ZMod 3)) =
        crankStep^[m] ((x.1.1 : ZMod 3), (x.1.2 : ZMod 3)) := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hpar := two_dvd_add_of_mem_intSolSet Fact.out (stepR_iter_mem_intSolSet Fact.out m x.2)
      rw [mod_three_stepR_eq_crankMap hpar,
        show crankMap (stepR^[m] x.1) = crankStep (((stepR^[m] x.1).1 : ZMod 3),
          ((stepR^[m] x.1).2 : ZMod 3)) from rfl, ih x]
  have hp_mem : (((p.1.1 : ZMod 3), (p.1.2 : ZMod 3)) : ZMod 3 × ZMod 3) ∈ crankImage := by
    have hcm := crankMap_mem_crankImage p
    rw [mem_crankImage_iff, fst_crankMap] at hcm; rw [mem_crankImage_iff]
    intro h0; dsimp only at h0; exact hcm (by rw [h0, mul_zero])
  have h11_mem : ((1 : ZMod 3), (1 : ZMod 3)) ∈ crankImage := by decide
  obtain ⟨i, hi⟩ := crankStep_transitive_on_crankImage _ _ hp_mem h11_mem
  have hres_i : (((rGen ^ (i : ℕ) • p).1.1 : ZMod 3), ((rGen ^ (i : ℕ) • p).1.2 : ZMod 3)) =
      ((1 : ZMod 3), (1 : ZMod 3)) := by rw [rGen_pow_smul_intSolSet, hres_step i p, hi]
  refine ⟨rGen ^ (i : ℕ) • p, ⟨⟨rGen ^ (i : ℕ), rfl⟩,
    (ZMod.intCast_eq_intCast_iff _ 1 3).1 (by simpa using congrArg Prod.fst hres_i),
    (ZMod.intCast_eq_intCast_iff _ 1 3).1 (by simpa using congrArg Prod.snd hres_i)⟩, ?_⟩
  rintro q ⟨⟨g, hg⟩, hq1, hq2⟩
  have hq1' : (q.1.1 : ZMod 3) = 1 := by simpa using (ZMod.intCast_eq_intCast_iff q.1.1 1 3).2 hq1
  have hq2' : (q.1.2 : ZMod 3) = 1 := by simpa using (ZMod.intCast_eq_intCast_iff q.1.2 1 3).2 hq2
  obtain ⟨j, hj⟩ := exists_pow_lt_six_of_mem_crankG (g * (rGen ^ (i : ℕ))⁻¹)
  have hshift : q = rGen ^ (j : ℕ) • (rGen ^ (i : ℕ) • p) := by
    rw [← hg, ← hj, smul_smul, inv_mul_cancel_right]
  have hstep_j : crankStep^[j] ((1 : ZMod 3), (1 : ZMod 3)) = ((1 : ZMod 3), (1 : ZMod 3)) := by
    have hres_q := hres_step j (rGen ^ (i : ℕ) • p)
    rw [← rGen_pow_smul_intSolSet, ← hshift, hq1', hq2', hres_i] at hres_q; exact hres_q.symm
  have hj0 : j = 0 := crankStep_iter_injective_on_finSix h11_mem (by simpa using hstep_j)
  rw [hshift, hj0]; simp

/-- Each `crankG`-orbit of `p : intSolSet (12 * n + 4)` has a unique exponent `i : Fin 6` such
that `rGen ^ (i : ℕ) • p` reduces to `(1, 1)` in `ZMod 3`. -/
theorem existsUnique_finSix_pow_mod_three_one_one {n : ℕ} (p : intSolSet (12 * n + 4)) :
    ∃! i : Fin 6,
      ((rGen ^ (i : ℕ) • p).1.1 : ZMod 3) = 1 ∧ ((rGen ^ (i : ℕ) • p).1.2 : ZMod 3) = 1 := by
  obtain ⟨q, ⟨⟨g, hgp⟩, hq1, hq2⟩, huniq⟩ := existsUnique_mod_three_one_one_in_orbit p
  obtain ⟨i, rfl⟩ := exists_pow_lt_six_of_mem_crankG g
  refine ⟨i, ⟨by simpa [hgp] using (ZMod.intCast_eq_intCast_iff q.1.1 1 3).2 hq1,
      by simpa [hgp] using (ZMod.intCast_eq_intCast_iff q.1.2 1 3).2 hq2⟩, ?_⟩
  rintro j ⟨hj1, hj2⟩
  have hqj : rGen ^ (j : ℕ) • p = q := huniq _ ⟨⟨rGen ^ (j : ℕ), rfl⟩,
    (ZMod.intCast_eq_intCast_iff _ 1 3).1 (by simpa using hj1),
    (ZMod.intCast_eq_intCast_iff _ 1 3).1 (by simpa using hj2)⟩
  have hpow : rGen ^ (j : ℕ) = rGen ^ (i : ℕ) := by
    have hfix : ((rGen ^ (i : ℕ))⁻¹ * rGen ^ (j : ℕ)) • p = p := by
      rw [mul_smul, hqj, ← hgp, inv_smul_smul]
    exact (eq_of_inv_mul_eq_one ((crankG_smul_intSolSet_eq_self_iff (by omega)
      ((rGen ^ (i : ℕ))⁻¹ * rGen ^ (j : ℕ)) p).1 hfix)).symm
  have hmod : (j : ℕ) ≡ (i : ℕ) [MOD 6] := by
    have := pow_eq_pow_iff_modEq.1 hpow; rwa [orderOf_rGen] at this
  exact Fin.ext (hmod.eq_of_lt_of_lt j.2 i.2)

/-! ### Non-vacuity benchmark at $k = 16$ ($n = 1$) -/

/-- `(2, 2)` is an integral solution to $x^2 + 3y^2 = 16$ ($12 \cdot 1 + 4$). -/
theorem two_two_mem_intSolSet_sixteen : ((2 : ℤ), (2 : ℤ)) ∈ intSolSet 16 := by simp

/-- Complete enumeration of `intSolFinset 16`. -/
theorem intSolFinset_sixteen_eq :
    intSolFinset 16 = {(2, 2), (-2, 2), (-4, 0), (-2, -2), (2, -2), (4, 0)} := by
  ext ⟨x, y⟩
  simp only [mem_intSolFinset_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h; change x ^ 2 + 3 * y ^ 2 = 16 at h
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by
      by_contra h'; have : 3 ≤ y ∨ y ≤ -3 := by omega
      rcases this with h1 | h1 <;> nlinarith [sq_nonneg x]
    have hx_bnd : (-3 ≤ x ∧ x ≤ 3) ∨ (4 ≤ x ∨ x ≤ -4) := by omega
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : x ^ 2 = 2 ^ 2) with rfl | rfl <;> simp
    · exfalso; rcases hx_bnd with ⟨_, _⟩ | h1 | h1 <;> nlinarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : x ^ 2 = 4 ^ 2) with rfl | rfl <;> simp
    · exfalso; rcases hx_bnd with ⟨_, _⟩ | h1 | h1 <;> nlinarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : x ^ 2 = 2 ^ 2) with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num

/-- There are `6` integral solutions to $x^2 + 3y^2 = 16$. -/
theorem intSolCount_sixteen : intSolCount 16 = 6 := by
  rw [intSolCount_eq_card_intSolFinset, intSolFinset_sixteen_eq]; decide

/-- The `crankG`-orbit of `(2, 2)` in `intSolSet 16` has `6` distinct elements. -/
theorem rGen_pow_two_two_sixteen_injective :
    Function.Injective (fun i : Fin 6 ↦
      rGen ^ (i : ℕ) • (⟨(2, 2), two_two_mem_intSolSet_sixteen⟩ : intSolSet 16)) := by
  intro i j hij; dsimp only at hij
  let p₀ : intSolSet 16 := ⟨(2, 2), two_two_mem_intSolSet_sixteen⟩
  have h1 : ((rGen ^ (i : ℕ))⁻¹ * rGen ^ (j : ℕ)) • p₀ = p₀ := by
    rw [mul_smul, ← hij, inv_smul_smul]
  have hpow : rGen ^ (j : ℕ) = rGen ^ (i : ℕ) := (eq_of_inv_mul_eq_one
    ((crankG_smul_intSolSet_eq_self_iff (k := 16) (by norm_num)
      ((rGen ^ (i : ℕ))⁻¹ * rGen ^ (j : ℕ)) p₀).1 h1)).symm
  have hmod : (j : ℕ) ≡ (i : ℕ) [MOD 6] := by
    have := pow_eq_pow_iff_modEq.1 hpow; rwa [orderOf_rGen] at this
  exact Fin.ext (hmod.eq_of_lt_of_lt j.2 i.2).symm

/-- The `crankG`-orbit of `(2, 2)` in `intSolSet 16` has cardinality `6`. -/
theorem orbit_two_two_sixteen_card : Nat.card (MulAction.orbit crankG
    (⟨(2, 2), two_two_mem_intSolSet_sixteen⟩ : intSolSet 16)) = 6 := by
  let p₀ : intSolSet 16 := ⟨(2, 2), two_two_mem_intSolSet_sixteen⟩
  have heq : MulAction.orbit crankG p₀ ≃ crankG :=
    Equiv.symm <| Equiv.ofBijective (fun g : crankG ↦ ⟨g • p₀, g, rfl⟩)
      ⟨fun g₁ g₂ hg ↦ by
        have h12 : g₁ • p₀ = g₂ • p₀ := congrArg Subtype.val hg
        have h' : (g₁⁻¹ * g₂) • p₀ = p₀ := by rw [mul_smul, ← h12, inv_smul_smul]
        exact eq_of_inv_mul_eq_one ((crankG_smul_intSolSet_eq_self_iff (k := 16) (by norm_num)
          (g₁⁻¹ * g₂) p₀).1 h'),
       fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  rw [Nat.card_congr heq, natCard_crankG]

end Papers.arxiv_2101_01512
