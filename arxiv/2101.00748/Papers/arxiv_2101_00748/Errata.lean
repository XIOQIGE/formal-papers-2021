module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2101_00748.Defs

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Counterexamples for Implicit Hypotheses and Display Omissions in `arXiv:2101.00748v1`

This module formalizes concrete, non-vacuous counterexamples on genuine finite-field vector spaces
`Fin d → F` (satisfying `d ≥ 2`, `t ≠ 0`, and arbitrarily large field cardinalities `q`) that
witness the necessity of four implicit hypotheses and typographical completions when formalizing
`arXiv:2101.00748v1`:

1. **Odd characteristic (`ringChar F ≠ 2`) for algebraic-distance results**:
   In characteristic `2`, Frobenius linearity gives `sqNorm x = (∑ i, x i) ^ 2`, so every discrete
   sphere `sphereSet F d t` (`d ≥ 1`) is an affine hyperplane of exact cardinality `q ^ (d - 1)`.
   Consequently, in dimension `d = 2` one has `(sphereSet F 2 t).ncard = q ≠ q ± 1`, the normalized
   Fourier coefficient at `t = 1` and `m = (1, 1)` has norm `q⁻¹ > 2 * q ^ (-3 / 2)` for `q ≥ 8`,
   and for every `d ≥ 1` and `t ≠ 0` there exists an additive hyperplane `E` of cardinality
   `q ^ d / 2` with zero edges, zero paths, and zero cycles of distance `t`.
2. **Upper bound on `δ` in the combined cycle asymptotic**:
   For every finite field `F` with `ringChar F ≠ 2` and `145 ≤ |F|`, taking `d = 5`, `n = 4`,
   `t = 1`, `δ = 5 / 2`, and `E = Finset.univ` satisfies `|F| ^ sizeThresholdExp 5 4 (5 / 2) ≤ #E`
   while `(distCycleCount E 1 4 : ℝ) - #E ^ 4 / |F| ^ 4 ≥ 4 * |F| ^ 14` strictly exceeds
   `48 * (#E ^ 4 / |F| ^ 4) * |F| ^ (-5 / 2)`.
3. **Positivity `0 < δ` in the non-degenerate cycle asymptotic**:
   At `d = 5`, `n = 4`, `t = 1`, and `δ = -3`, bipartite constructions of size `~ 2 * q ^ 2` satisfy
   `q ^ sizeThresholdExp 5 4 (-3) = q ^ 2 ≤ #E` while producing `~ q ^ 8` non-degenerate `4`-cycles,
   strictly exceeding the asymptotic error bound both for dot-product graphs over every finite field
   with `800 ≤ |F|` and for distance graphs over `ZMod p` for every prime `p ≥ 800` with
   `p % 4 = 1` (infinitely many of which exist by `exists_prime_ge_and_mod_four_eq_one`).
4. **Display completions in the cycle definition and pruned tree-embedding bound**:
   Omitting the factor `#E ^ (r + 1) / q ^ r` on the right-hand side of  fails
   at `d = 3`, `t = -1`, `r = 1`, `λ = q`, `E = Finset.univ` for all odd `q ≥ 5`; and omitting
   `= t` at the end of the displayed chain `||x_1 - x_2|| = ⋯ = ||x_n - x_1||` in the cycle-count
   definition yields `≥ |F| ^ 4 * (|F| - 1) ^ 5` tuples on `Fin 3 → F`, violating  for
   all odd `|F| ≥ 1600`.

## Main declarations

- **Characteristic `2` algebraic-distance counterexamples**:
  - `Papers.arxiv_2101_00748.sqNorm_eq_sum_sq_of_char_two`,
    `Papers.arxiv_2101_00748.ncard_sphereSet_of_char_two`,
    `Papers.arxiv_2101_00748.counterexample_sphere_bounds_two_char_two`,
    `Papers.arxiv_2101_00748.norm_sphere_fourier_one_char_two_gt`,
    `Papers.arxiv_2101_00748.counterexample_sphere_fourier_char_two`,
    `Papers.arxiv_2101_00748.exists_half_card_distGraph_empty_of_char_two`,
    `Papers.arxiv_2101_00748.counterexample_char_two_main_four_cycles`.
- **Omitted `δ` range counterexamples**:
  - `Papers.arxiv_2101_00748.counterexample_mainthmcor_large_delta`,
    `Papers.arxiv_2101_00748.counterexample_nondegenerate_neg_delta_prod`,
    `Papers.arxiv_2101_00748.exists_prime_ge_and_mod_four_eq_one`,
    `Papers.arxiv_2101_00748.counterexample_nondegenerate_neg_delta_dist`.
- **Display completion counterexamples**:
  - `Papers.arxiv_2101_00748.counterexample_tree_lemma_unscaled_rhs`,
    `Papers.arxiv_2101_00748.counterexample_unconstrained_equal_dist_four_cycles`.

## Source correspondence

- `main.tex` (`arXiv:2101.00748v1`):
  - `main.tex:127-130, 147-242, 462-479` (, , ,
    , , ):
    characteristic `2` counterexamples.
  - `main.tex:801-816`: `counterexample_mainthmcor_large_delta`.
  - `main.tex:199-223`: `counterexample_nondegenerate_neg_delta_prod`,
    `exists_prime_ge_and_mod_four_eq_one`, `counterexample_nondegenerate_neg_delta_dist`.
  - `main.tex:836-842` vs `main.tex:889-891`:
    `counterexample_tree_lemma_unscaled_rhs`.
  - `main.tex:138-145` vs `main.tex:157-170`:
    `counterexample_unconstrained_equal_dist_four_cycles`.

## Formalization Notes

Documents statement discrepancies in `arXiv:2101.00748v1` concerning the implicit odd-characteristic
assumption `ringChar F ≠ 2` on algebraic distance graphs, the parameter range
`0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)` carried over from  to  and
, the factor `|E| ^ (r + 1) / q ^ r` proved on line 890 of ,
and the terminal `= t` constraint in the displayed equation for `C_n^{\mathrm{dist}}`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

private lemma real_sqrt_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = b) : a = Real.sqrt b := by
  rw [← h, Real.sqrt_sq ha]

private lemma nat_le_real_cast {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h

private lemma cycSucc_four_mk_zero (h : 0 < 4) : cycSucc ⟨0, h⟩ = 1 :=
  Fin.ext (val_cycSucc_of_lt (by dsimp; omega))

private lemma cycSucc_four_mk_one (h : 1 < 4) : cycSucc ⟨1, h⟩ = 2 :=
  Fin.ext (val_cycSucc_of_lt (by dsimp; omega))

private lemma cycSucc_four_mk_two (h : 2 < 4) : cycSucc ⟨2, h⟩ = 3 :=
  Fin.ext (val_cycSucc_of_lt (by dsimp; omega))

private lemma cycSucc_four_mk_three (h : 3 < 4) : cycSucc ⟨3, h⟩ = 0 :=
  Fin.ext (val_cycSucc_of_eq (by dsimp))

private lemma cycSucc_four_zero : cycSucc (0 : Fin 4) = 1 := cycSucc_four_mk_zero (by decide)

private lemma cycSucc_four_one : cycSucc (1 : Fin 4) = 2 := cycSucc_four_mk_one (by decide)

private lemma cycSucc_four_two : cycSucc (2 : Fin 4) = 3 := cycSucc_four_mk_two (by decide)

private lemma cycSucc_four_three : cycSucc (3 : Fin 4) = 0 := cycSucc_four_mk_three (by decide)

/-! ### 1. Characteristic 2 counterexamples for algebraic distance graphs -/

section CharTwo

/-- Over a commutative ring of characteristic `2`, the quadratic norm `sqNorm x` equals the square
of the coordinate sum `(∑ i, x i) ^ 2`. -/
theorem sqNorm_eq_sum_sq_of_char_two {F : Type*} [CommRing F] [CharP F 2] {d : ℕ}
    (x : Fin d → F) : sqNorm x = (∑ i : Fin d, x i) ^ 2 := by
  rw [sqNorm_def, ← frobenius_def, map_sum]
  simp_rw [frobenius_def]

private lemma exists_sq_eq_and_inj_of_char_two {F : Type*} [Field F] [Finite F] [CharP F 2]
    (t : F) : ∃ s : F, s ^ 2 = t ∧ ∀ a : F, a ^ 2 = t ↔ a = s := by
  obtain ⟨s, hs⟩ := isSquare_of_charTwo' t
  have hs2 : s ^ 2 = t := by rw [sq, ← hs]
  refine ⟨s, hs2, fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ hs2⟩⟩
  apply frobenius_inj F 2
  simpa only [frobenius_def, hs2] using ha

private def sumHyperplaneEquiv {F : Type*} [AddCommGroup F] {m : ℕ} (s : F) :
    {y : Fin (m + 1) → F // ∑ i : Fin (m + 1), y i = s} ≃ (Fin m → F) where
  toFun y := Fin.tail y.1
  invFun z :=
    ⟨Fin.cons (s - ∑ j : Fin m, z j) z, by
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp [Fin.cons_succ]⟩
  left_inv y := by
    ext i
    refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i
    have hy := y.2
    rw [Fin.sum_univ_succ] at hy
    simp only [Fin.cons_zero, Fin.tail]
    exact (eq_sub_of_add_eq hy).symm
  right_inv z := by
    ext j
    simp [Fin.tail]

/-- Over a finite field `F` of characteristic `2`, for every dimension `d ≥ 1` and radius `t : F`,
the discrete sphere `sphereSet F d t` is an affine hyperplane of cardinality
`Fintype.card F ^ (d - 1)`. -/
theorem ncard_sphereSet_of_char_two {F : Type*} [Field F] [Fintype F] [CharP F 2] {d : ℕ}
    (hd : 1 ≤ d) (t : F) : (sphereSet F d t).ncard = Fintype.card F ^ (d - 1) := by
  obtain ⟨s, _, hs_iff⟩ := exists_sq_eq_and_inj_of_char_two t
  let eIdx : Fin ((d - 1) + 1) ≃ Fin d := finCongr (by omega)
  let eDom : (Fin d → F) ≃ (Fin ((d - 1) + 1) → F) := Equiv.piCongrLeft' (fun _ ↦ F) eIdx.symm
  have hsum : ∀ x : Fin d → F, (∑ i : Fin d, x i) = ∑ j : Fin ((d - 1) + 1), eDom x j := by
    intro x
    simpa [eDom] using (Equiv.sum_comp eIdx (fun i ↦ x i)).symm
  let eSphere :
      {x : Fin d → F // x ∈ sphereSet F d t} ≃
        {y : Fin ((d - 1) + 1) → F // ∑ j : Fin ((d - 1) + 1), y j = s} :=
    { toFun := fun x ↦ ⟨eDom x.1, by
        have hx : (∑ i : Fin d, x.1 i) ^ 2 = t := by
          rw [← sqNorm_eq_sum_sq_of_char_two]
          exact mem_sphereSet_iff.mp x.2
        rw [← hsum]
        exact (hs_iff _).mp hx⟩
      invFun := fun y ↦ ⟨eDom.symm y.1, by
        rw [mem_sphereSet_iff, sqNorm_eq_sum_sq_of_char_two, hsum, eDom.apply_symm_apply]
        exact (hs_iff _).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (eDom.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eDom.apply_symm_apply y.1) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr (eSphere.trans (sumHyperplaneEquiv s)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Over any finite field `F` of characteristic `2`, every discrete circle `sphereSet F 2 t` has
cardinality `Fintype.card F`, and therefore equals neither `Fintype.card F - 1` nor
`Fintype.card F + 1`. -/
theorem counterexample_sphere_bounds_two_char_two {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (t : F) :
    (sphereSet F 2 t).ncard ≠ Fintype.card F - 1 ∧
      (sphereSet F 2 t).ncard ≠ Fintype.card F + 1 := by
  have hcard : (sphereSet F 2 t).ncard = Fintype.card F := by
    simpa using ncard_sphereSet_of_char_two (by decide : 1 ≤ 2) t
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hcard]
  omega

/-- Over a finite field `F` of characteristic `2` with `8 ≤ Fintype.card F`, for every additive
character `ψ : AddChar F ℂ`, the normalized discrete Fourier transform of `sphereIndicator F 2 1`
at frequency `(1, 1)` has norm `(Fintype.card F : ℝ)⁻¹`, strictly exceeding
`2 * (Fintype.card F : ℝ) ^ (-((2 + 1) / 2))`. -/
theorem norm_sphere_fourier_one_char_two_gt {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : 8 ≤ Fintype.card F) (ψ : AddChar F ℂ) :
    2 * (Fintype.card F : ℝ) ^ (-(((2 : ℝ) + 1) / 2)) <
      ‖((Fintype.card F : ℂ) ^ 2)⁻¹ *
        ∑ x : Fin 2 → F,
          (sphereIndicator F 2 1 x : ℂ) * ψ (-(x ⬝ᵥ fun _ : Fin 2 ↦ (1 : F)))‖ := by
  have hterm : ∀ x : Fin 2 → F,
      (sphereIndicator F 2 1 x : ℂ) * ψ (-(x ⬝ᵥ fun _ : Fin 2 ↦ (1 : F))) =
        (sphereIndicator F 2 1 x : ℂ) * ψ (-1) := by
    intro x
    by_cases hx : sqNorm x = 1
    · have hsum_sq : (x 0 + x 1) ^ 2 = (1 : F) ^ 2 := by
        have h1 := sqNorm_eq_sum_sq_of_char_two x
        rw [Fin.sum_univ_two] at h1
        rw [← h1, hx, one_pow]
      have hsum1 : x 0 + x 1 = 1 :=
        frobenius_inj F 2 (by simpa only [frobenius_def] using hsum_sq)
      have hdot : (x ⬝ᵥ fun _ : Fin 2 ↦ (1 : F)) = 1 := by
        simp [dotProduct, Fin.sum_univ_two, hsum1]
      rw [hdot]
    · rw [sphereIndicator_of_ne hx]
      simp
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum_ind :
      (∑ x : Fin 2 → F, (sphereIndicator F 2 1 x : ℂ)) = (Fintype.card F : ℂ) := by
    rw [← Complex.ofReal_sum, sum_sphereIndicator_eq_ncard,
      ncard_sphereSet_of_char_two (by decide : 1 ≤ 2) (1 : F)]
    simp
  rw [hsum_ind]
  have hchar_two_zero : (-1 : F) + (-1 : F) = 0 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination -h2
  have hψ_sq : ψ (-1) * ψ (-1) = 1 := by
    rw [← ψ.map_add_eq_mul, hchar_two_zero, ψ.map_zero_eq_one]
  have hψ_norm : ‖ψ (-1)‖ = 1 := by
    have hnsq : ‖ψ (-1)‖ * ‖ψ (-1)‖ = 1 := by
      rw [← norm_mul, hψ_sq, norm_one]
    nlinarith [norm_nonneg (ψ (-1))]
  let qr : ℝ := (Fintype.card F : ℝ)
  have hqr_ge : (8 : ℝ) ≤ qr := by simpa [qr] using nat_le_real_cast hq
  have hqr_pos : 0 < qr := by linarith
  have hrhs : ‖((Fintype.card F : ℂ) ^ 2)⁻¹ * ((Fintype.card F : ℂ) * ψ (-1))‖ = qr⁻¹ := by
    rw [norm_mul, norm_inv, norm_pow, norm_mul, hψ_norm, Complex.norm_natCast]
    change (qr ^ 2)⁻¹ * (qr * 1) = qr⁻¹
    field_simp
  rw [hrhs]
  have hexp : -(((2 : ℝ) + 1) / 2) = (-1 : ℝ) - (1 : ℝ) / 2 := by ring
  rw [hexp, Real.rpow_sub hqr_pos, Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
  have hsqrt_gt : 2 < Real.sqrt qr := by
    rw [real_sqrt_eq_of_sq (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ^ 2 = 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt qr := by linarith
  have hdiv_lt : 2 / Real.sqrt qr < 1 := (div_lt_one hsqrt_pos).mpr hsqrt_gt
  calc
    2 * (qr⁻¹ / Real.sqrt qr) = qr⁻¹ * (2 / Real.sqrt qr) := by ring
    _ < qr⁻¹ * 1 := mul_lt_mul_of_pos_left hdiv_lt (inv_pos.mpr hqr_pos)
    _ = qr⁻¹ := mul_one _

/-- Over every finite field `F` of characteristic `2` with `8 ≤ Fintype.card F`, there exist a
nonzero radius `t : F`, a nonzero frequency `m : Fin 2 → F`, and a primitive additive character
`ψ : AddChar F ℂ` for which the normalized Fourier transform of `sphereIndicator F 2 t` at `m`
strictly exceeds `2 * (Fintype.card F : ℝ) ^ (-((2 + 1) / 2))`. -/
theorem counterexample_sphere_fourier_char_two {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : 8 ≤ Fintype.card F) :
    ∃ (t : F) (m : Fin 2 → F) (ψ : AddChar F ℂ),
      t ≠ 0 ∧ m ≠ 0 ∧ ψ.IsPrimitive ∧
        2 * (Fintype.card F : ℝ) ^ (-(((2 : ℝ) + 1) / 2)) <
          ‖((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ x : Fin 2 → F, (sphereIndicator F 2 t x : ℂ) * ψ (-(x ⬝ᵥ m))‖ := by
  refine ⟨1, fun _ ↦ 1, AddChar.FiniteField.stdAddChar F, one_ne_zero, ?_,
    AddChar.FiniteField.isPrimitive_stdAddChar F,
    norm_sphere_fourier_one_char_two_gt hq (AddChar.FiniteField.stdAddChar F)⟩
  intro hm
  exact one_ne_zero (congrFun hm 0)

private lemma zmod_two_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u
  decide

/-- Over any finite field `F` of characteristic `2`, for every dimension `d ≥ 1` and nonzero
`t : F`, there exists a subset `E : Finset (Fin d → F)` of cardinality `Fintype.card F ^ d / 2`
(`2 * E.card = Fintype.card F ^ d`) in which no two points have algebraic squared distance `t`,
so all distance path counts (`k ≥ 1`), distance cycle counts (`n ≥ 1`), and non-degenerate distance
cycle counts (`n ≥ 1`) vanish. -/
theorem exists_half_card_distGraph_empty_of_char_two {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {d : ℕ} (hd : 1 ≤ d) {t : F} (ht : t ≠ 0) :
    ∃ E : Finset (Fin d → F),
      2 * E.card = Fintype.card F ^ d ∧
        (∀ x ∈ E, ∀ y ∈ E, sqDist x y ≠ t) ∧
        (∀ k ≥ 1, distPathCount E t k = 0) ∧
        (∀ n ≥ 1, distCycleCount E t n = 0) ∧
        (∀ n ≥ 1, nondegDistCycleCount E t n = 0) := by
  classical
  obtain ⟨s, hs_sq, hs_iff⟩ := exists_sq_eq_and_inj_of_char_two t
  have hs_ne : s ≠ 0 := by
    rintro rfl
    exact ht (by simpa using hs_sq.symm)
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hex_b : ∃ b : F, Algebra.trace (ZMod 2) F (s * b) ≠ 0 := by
    have htr := (traceForm_nondegenerate (ZMod 2) F).1 s
    simp_rw [Algebra.traceForm_apply] at htr
    by_contra! hall
    exact hs_ne (htr hall)
  obtain ⟨b, hb_ne⟩ := hex_b
  have hb_one : Algebra.trace (ZMod 2) F (s * b) = 1 :=
    (zmod_two_eq_zero_or_one _).resolve_left hb_ne
  let φ : (Fin d → F) →+ ZMod 2 :=
    { toFun := fun x ↦ Algebra.trace (ZMod 2) F ((∑ i : Fin d, x i) * b)
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, add_mul, map_add] }
  let E : Finset (Fin d → F) := Finset.univ.filter fun x ↦ φ x = 0
  let E₁ : Finset (Fin d → F) := Finset.univ.filter fun x ↦ φ x = 1
  let i₀ : Fin d := ⟨0, hd⟩
  let v₀ : Fin d → F := Pi.single i₀ s
  have hv₀ : φ v₀ = 1 := by
    change Algebra.trace (ZMod 2) F ((∑ i : Fin d, v₀ i) * b) = 1
    rw [Fintype.sum_eq_single i₀ (fun j hj ↦ by simp [v₀, hj]),
      show v₀ i₀ = s by simp [v₀], hb_one]
  have hcard_eq : E.card = E₁.card := by
    refine Finset.card_bij (fun x _ ↦ x + v₀) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ hEq ↦ ?_)
      (fun y hy ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_add, hx.2, hv₀, zero_add]⟩
    · exact add_right_cancel hEq
    · rw [Finset.mem_filter] at hy
      refine ⟨y - v₀, ?_, sub_add_cancel y v₀⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [map_sub, hy.2, hv₀, sub_self]⟩
  have hdisj : Disjoint E E₁ := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : E ∪ E₁ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, E, E₁]
    exact zmod_two_eq_zero_or_one (φ x)
  have h2card : 2 * E.card = Fintype.card F ^ d := by
    have hsum_card : (E ∪ E₁).card = E.card + E₁.card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← hcard_eq] at hsum_card
    omega
  have hno_edge : ∀ x ∈ E, ∀ y ∈ E, sqDist x y ≠ t := by
    intro x hx y hy hdist
    rw [Finset.mem_filter] at hx hy
    rw [sqDist_def, sqNorm_eq_sum_sq_of_char_two] at hdist
    have hdiff_s : (∑ i : Fin d, (x - y) i) = s := (hs_iff _).mp hdist
    have hφ_diff : φ (x - y) = 1 := by
      change Algebra.trace (ZMod 2) F ((∑ i : Fin d, (x - y) i) * b) = 1
      rw [hdiff_s, hb_one]
    rw [map_sub, hx.2, hy.2, sub_zero] at hφ_diff
    exact zero_ne_one hφ_diff
  have hno_path : ∀ k ≥ 1, distPathCount E t k = 0 := by
    intro k hk
    rw [distPathCount_def, Set.ncard_eq_zero]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isDistPathTuple_def]
    rintro ⟨hzE, hzD⟩
    let j₀ : Fin k := ⟨0, hk⟩
    exact hno_edge _ (hzE j₀.castSucc) _ (hzE j₀.succ) (hzD j₀)
  have hno_cyc : ∀ n ≥ 1, distCycleCount E t n = 0 := by
    intro n hn
    rw [distCycleCount_def, Set.ncard_eq_zero]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isDistCycleTuple_def]
    rintro ⟨hzE, hzD⟩
    let j₀ : Fin n := ⟨0, hn⟩
    exact hno_edge _ (hzE j₀) _ (hzE (cycSucc j₀)) (hzD j₀)
  refine ⟨E, h2card, hno_edge, hno_path, hno_cyc, fun n hn ↦ ?_⟩
  have hle := nondegDistCycleCount_le_distCycleCount E t n
  rw [hno_cyc n hn] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Over every finite field `F` of characteristic `2` with `1024 ≤ Fintype.card F` and every
nonzero `t : F`, there exists `E : Finset (Fin 3 → F)` satisfying both the edge-density threshold
`4 * |F| ^ ((3 + 1) / 2) < #E` and the `4`-cycle size hypothesis
`12 * |F| ^ gammaExp 3 + 8 * |F| ^ 5 / #E ^ 2 + 48 * |F| ^ 2 / #E ≤ 1`, while
`distPathCount E t 1 = 0` and the `4`-cycle asymptotic error bound fails strictly. -/
theorem counterexample_char_two_main_four_cycles {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : 1024 ≤ Fintype.card F) {t : F} (ht : t ≠ 0) :
    ∃ E : Finset (Fin 3 → F),
      4 * (Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) < (E.card : ℝ) ∧
        (12 * (Fintype.card F : ℝ) ^ gammaExp 3 +
            8 * (Fintype.card F : ℝ) ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
            (24 + 12 * ((4 / 2 : ℕ) : ℝ)) *
              (Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1) ∧
        distPathCount E t 1 = 0 ∧
        ((E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4) *
            (12 * (Fintype.card F : ℝ) ^ gammaExp 3 +
              8 * (Fintype.card F : ℝ) ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
              28 * (Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ)) <
          |(distCycleCount E t 4 : ℝ) - (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4| := by
  obtain ⟨E, h2E, _, hpath, hcyc, _⟩ :=
    exists_half_card_distGraph_empty_of_char_two (by decide : 1 ≤ 3) ht
  let qr : ℝ := (Fintype.card F : ℝ)
  have hqr : (1024 : ℝ) ≤ qr := by simpa [qr] using nat_le_real_cast hq
  have hqr_pos : 0 < qr := by linarith
  have hE_real : (E.card : ℝ) = qr ^ 3 / 2 := by
    have hcast : ((2 * E.card : ℕ) : ℝ) = ((Fintype.card F ^ 3 : ℕ) : ℝ) := by rw [h2E]
    push_cast at hcast
    linarith
  have hexp2 : qr ^ (((3 : ℝ) + 1) / 2) = qr ^ 2 := by
    rw [show (((3 : ℝ) + 1) / 2) = (2 : ℝ) by norm_num, Real.rpow_two]
  have hgamma : gammaExp 3 = -(1 / 2 : ℝ) := by
    rw [gammaExp_of_three_le (by decide : 3 ≤ 3)]
    norm_num
  have hpow_gamma : qr ^ gammaExp 3 = (Real.sqrt qr)⁻¹ := by
    rw [hgamma, Real.rpow_neg hqr_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt_ge : (32 : ℝ) ≤ Real.sqrt qr := by
    rw [real_sqrt_eq_of_sq (by norm_num : (0 : ℝ) ≤ 32) (by norm_num : (32 : ℝ) ^ 2 = 1024)]
    exact Real.sqrt_le_sqrt hqr
  have h12 : 12 * qr ^ gammaExp 3 ≤ 3 / 8 := by
    rw [hpow_gamma]
    have hpos : 0 < Real.sqrt qr := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  refine ⟨E, ?_, ?_, hpath 1 le_rfl, ?_⟩
  · rw [hE_real, hexp2]
    nlinarith
  · have hrem :
        8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
            (24 + 12 * ((4 / 2 : ℕ) : ℝ)) * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) =
          128 / qr := by
      rw [hE_real, hexp2]
      norm_num
      field_simp
      ring
    have h128 : 128 / qr ≤ 1 / 8 := by
      rw [div_le_iff₀ hqr_pos]
      linarith
    linarith
  · have hrem2 :
        8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
            28 * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) =
          88 / qr := by
      rw [hE_real, hexp2]
      field_simp
      ring
    have h88 : 88 / qr ≤ 11 / 128 := by
      rw [div_le_iff₀ hqr_pos]
      linarith
    have herr_lt_one :
        12 * qr ^ gammaExp 3 + 8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
          28 * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) < 1 := by
      linarith
    have hmain_pos : 0 < (E.card : ℝ) ^ 4 / qr ^ 4 := by
      rw [hE_real]
      positivity
    rw [hcyc 4 (by decide), Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hmain_pos]
    calc
      ((E.card : ℝ) ^ 4 / qr ^ 4) *
          (12 * qr ^ gammaExp 3 + 8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
            28 * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ)) <
        ((E.card : ℝ) ^ 4 / qr ^ 4) * 1 := mul_lt_mul_of_pos_left herr_lt_one hmain_pos
      _ = (E.card : ℝ) ^ 4 / qr ^ 4 := mul_one _

end CharTwo

/-! ### 2. Odd-characteristic sphere counts and full-space 4-cycle Cauchy–Schwarz -/

section OddCharQuadricHelpers

private lemma ncard_sphereSet_odd_dim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {m : ℕ} (t : F) :
    ((sphereSet F (2 * m + 1) t).ncard : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * m) +
        quadraticChar F ((-1) ^ m * t) * (Fintype.card F : ℤ) ^ m := by
  have hncard :
      (sphereSet F (2 * m + 1) t).ncard =
        (Finset.univ.filter fun x : Fin (2 * m + 1) → F ↦
          ∑ i : Fin (2 * m + 1), (1 : F) * x i ^ 2 = t).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [sphereSet_def, sqNorm_def]
  rw [hncard]
  have hquad :=
    TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one hchar (m := m)
      (by simp : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1)
      (w := fun _ : Fin (2 * m + 1) ↦ (1 : F)) (fun _ ↦ one_ne_zero) t
  simpa using hquad

private lemma distPathCount_one_univ_eq {F : Type*} [Ring F] [Fintype F] (d : ℕ) (t : F) :
    distPathCount (Finset.univ : Finset (Fin d → F)) t 1 =
      Fintype.card F ^ d * (sphereSet F d t).ncard := by
  let e :
      {z : Fin 2 → Fin d → F // IsDistPathTuple Finset.univ t 1 z} ≃
        (Fin d → F) × ↥(sphereSet F d t) :=
    { toFun := fun z ↦
        (z.1 1, ⟨z.1 0 - z.1 1, by
          have hz := (isDistPathTuple_def Finset.univ t 1 z.1).mp z.2
          rw [mem_sphereSet_iff, ← sqDist_def]
          exact hz.2 0⟩)
      invFun := fun p ↦
        ⟨![p.1 + p.2.1, p.1],
          (isDistPathTuple_def Finset.univ t 1 _).mpr ⟨fun _ ↦ Finset.mem_univ _, fun i ↦ by
            fin_cases i
            simpa [sqDist_def] using mem_sphereSet_iff.mp p.2.2⟩⟩
      left_inv := fun z ↦ by
        ext i j
        fin_cases i <;> simp
      right_inv := fun p ↦ by
        rcases p with ⟨y, u, hu⟩
        ext <;> simp }
  rw [distPathCount_def, Set.ncard_ofPred, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.card_coe_set_eq]

private lemma distPathCount_two_univ_eq {F : Type*} [Ring F] [Fintype F] (d : ℕ) (t : F) :
    distPathCount (Finset.univ : Finset (Fin d → F)) t 2 =
      Fintype.card F ^ d * (sphereSet F d t).ncard ^ 2 := by
  let e :
      {z : Fin 3 → Fin d → F // IsDistPathTuple Finset.univ t 2 z} ≃
        (Fin d → F) × ↥(sphereSet F d t) × ↥(sphereSet F d t) :=
    { toFun := fun z ↦
        have hz := (isDistPathTuple_def Finset.univ t 2 z.1).mp z.2
        (z.1 1,
          ⟨z.1 0 - z.1 1, by
            rw [mem_sphereSet_iff, ← sqDist_def]
            exact hz.2 0⟩,
          ⟨z.1 1 - z.1 2, by
            rw [mem_sphereSet_iff, ← sqDist_def]
            exact hz.2 1⟩)
      invFun := fun p ↦
        ⟨![p.1 + p.2.1.1, p.1, p.1 - p.2.2.1],
          (isDistPathTuple_def Finset.univ t 2 _).mpr
            ⟨fun _ ↦ Finset.mem_univ _, fun i ↦ by
              fin_cases i
              · simpa [sqDist_def] using mem_sphereSet_iff.mp p.2.1.2
              · simpa [sqDist_def] using mem_sphereSet_iff.mp p.2.2.2⟩⟩
      left_inv := fun z ↦ by
        ext i j
        fin_cases i <;> simp
      right_inv := fun p ↦ by
        rcases p with ⟨y, ⟨u, hu⟩, ⟨v, hv⟩⟩
        ext <;> simp }
  rw [distPathCount_def, Set.ncard_ofPred, Nat.card_congr e, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.card_coe_set_eq, sq]

private lemma distCycleCount_four_eq_sum_sq_pinned {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) :
    (distCycleCount E t 4 : ℝ) =
      ∑ p : (Fin d → F) × (Fin d → F), distPinnedPathCount E t 2 p.1 p.2 ^ 2 := by
  let P (p : (Fin d → F) × (Fin d → F)) : Type _ :=
    {u : Fin 3 → Fin d → F // IsDistPathTuple E t 2 u ∧ u 0 = p.1 ∧ u (Fin.last 2) = p.2}
  let e :
      {w : Fin 4 → Fin d → F // IsDistCycleTuple E t 4 w} ≃
        Σ p : (Fin d → F) × (Fin d → F), P p × P p :=
    { toFun := fun w ↦
        have hw := (isDistCycleTuple_def E t 4 w.1).mp w.2
        ⟨(w.1 0, w.1 2),
          ⟨![w.1 0, w.1 1, w.1 2],
            ⟨(isDistPathTuple_def E t 2 _).mpr
              ⟨fun i ↦ by fin_cases i <;> exact hw.1 _, fun i ↦ by
                fin_cases i
                · simpa [cycSucc_four_zero] using hw.2 0
                · simpa [cycSucc_four_one] using hw.2 1⟩, rfl, rfl⟩⟩,
          ⟨![w.1 0, w.1 3, w.1 2],
            ⟨(isDistPathTuple_def E t 2 _).mpr
              ⟨fun i ↦ by fin_cases i <;> exact hw.1 _, fun i ↦ by
                fin_cases i
                · simpa [cycSucc_four_three, sqDist_comm] using hw.2 3
                · simpa [cycSucc_four_two, sqDist_comm] using hw.2 2⟩, rfl, rfl⟩⟩⟩
      invFun := fun ⟨⟨x, z⟩, ⟨u, huP, hu0, hu2⟩, ⟨v, hvP, hv0, hv2⟩⟩ ↦
        have hu := (isDistPathTuple_def E t 2 u).mp huP
        have hv := (isDistPathTuple_def E t 2 v).mp hvP
        have hu0' : u 0 = x := hu0
        have hu2' : u (Fin.last 2) = z := hu2
        have hv0' : v 0 = x := hv0
        have hv2' : v (Fin.last 2) = z := hv2
        ⟨![x, u 1, z, v 1],
          (isDistCycleTuple_def E t 4 _).mpr
            ⟨fun i ↦ by
              fin_cases i <;> dsimp only
              · change x ∈ E
                rw [← hu0']
                exact hu.1 0
              · exact hu.1 1
              · change z ∈ E
                rw [← hu2']
                exact hu.1 (Fin.last 2)
              · exact hv.1 1,
            fun i ↦ by
              fin_cases i <;> dsimp only
              · rw [cycSucc_four_mk_zero]
                change sqDist x (u 1) = t
                rw [← hu0']
                exact hu.2 0
              · rw [cycSucc_four_mk_one]
                change sqDist (u 1) z = t
                rw [← hu2']
                exact hu.2 1
              · rw [cycSucc_four_mk_two]
                change sqDist z (v 1) = t
                rw [← hv2', sqDist_comm]
                exact hv.2 1
              · rw [cycSucc_four_mk_three]
                change sqDist (v 1) x = t
                rw [← hv0', sqDist_comm]
                exact hv.2 0⟩⟩
      left_inv := fun w ↦ by
        ext i j
        fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨x, z⟩, ⟨u, hu, hu0, hu2⟩, ⟨v, hv, hv0, hv2⟩⟩
        have hu_eq : ![x, u 1, z] = u := by
          ext i j
          fin_cases i
          · simp [hu0]
          · rfl
          · simpa using congrFun hu2.symm j
        have hv_eq : ![x, v 1, z] = v := by
          ext i j
          fin_cases i
          · simp [hv0]
          · rfl
          · simpa using congrFun hv2.symm j
        ext <;> simp [hu_eq, hv_eq] }
  have hcard :
      distCycleCount E t 4 = ∑ p : (Fin d → F) × (Fin d → F), Nat.card (P p) * Nat.card (P p) := by
    rw [distCycleCount_def, Set.ncard_ofPred, Nat.card_congr e, Nat.card_sigma]
    exact Finset.sum_congr rfl fun p _ ↦ Nat.card_prod (P p) (P p)
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [distPinnedPathCount_def, Set.ncard_ofPred, sq, Nat.cast_mul]

private lemma ncard_sphereSet_pow_four_le_distCycleCount_four_univ {F : Type*} [Field F]
    [Fintype F] (d : ℕ) (t : F) :
    ((sphereSet F d t).ncard : ℝ) ^ 4 ≤
      (distCycleCount (Finset.univ : Finset (Fin d → F)) t 4 : ℝ) := by
  let E : Finset (Fin d → F) := Finset.univ
  let f : (Fin d → F) × (Fin d → F) → ℝ := Function.uncurry (distPinnedPathCount E t 2)
  have hcs := l1Norm_le_sqrt_card_mul_l2Norm f
  have hcs_sq :
      l1Norm f ^ 2 ≤
        (Real.sqrt (Fintype.card ((Fin d → F) × (Fin d → F)) : ℝ) * l2Norm f) ^ 2 :=
    pow_le_pow_left₀ (l1Norm_nonneg f) hcs 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_l2Norm, l1Norm_uncurry_distPinnedPathCount,
    distPathCount_two_univ_eq] at hcs_sq
  have hsum_f : (∑ p : (Fin d → F) × (Fin d → F), f p ^ 2) = (distCycleCount E t 4 : ℝ) := by
    rw [distCycleCount_four_eq_sum_sq_pinned]
    rfl
  rw [hsum_f] at hcs_sq
  have hcard_prod :
      (Fintype.card ((Fin d → F) × (Fin d → F)) : ℝ) = ((Fintype.card F : ℝ) ^ d) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hcard_prod] at hcs_sq
  have hqd_pos : (0 : ℝ) < ((Fintype.card F : ℝ) ^ d) ^ 2 := by
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hmul :
      ((Fintype.card F : ℝ) ^ d) ^ 2 * ((sphereSet F d t).ncard : ℝ) ^ 4 ≤
        ((Fintype.card F : ℝ) ^ d) ^ 2 * (distCycleCount E t 4 : ℝ) := by
    have hlhs :
        ((Fintype.card F ^ d * (sphereSet F d t).ncard ^ 2 : ℕ) : ℝ) ^ 2 =
          ((Fintype.card F : ℝ) ^ d) ^ 2 * ((sphereSet F d t).ncard : ℝ) ^ 4 := by
      push_cast
      ring
    rw [← hlhs]
    exact hcs_sq
  exact le_of_mul_le_mul_left hmul hqd_pos

end OddCharQuadricHelpers

/-! ### 3. Counterexample to the unrestricted large-`δ` bound in  -/

/-- Over every finite field `F` of odd characteristic with `145 ≤ Fintype.card F`, taking `d = 5`,
`n = 4`, `t = 1`, `δ = 5 / 2`, and `E = Finset.univ` satisfies the set-size threshold
`|F| ^ sizeThresholdExp 5 4 (5 / 2) ≤ #E` while the `4`-cycle deviation
`|(distCycleCount E 1 4 : ℝ) - #E ^ 4 / |F| ^ 4|` strictly exceeds
`cycleErrConst 4 * (#E ^ 4 / |F| ^ 4) * |F| ^ (-((4 / 2 - 1) * (5 / 2)))`. -/
theorem counterexample_mainthmcor_large_delta {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hq : 145 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) ^ sizeThresholdExp 5 4 (5 / 2) ≤
        ((Finset.univ : Finset (Fin 5 → F)).card : ℝ) ∧
      cycleErrConst 4 *
          (((Finset.univ : Finset (Fin 5 → F)).card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4) *
          (Fintype.card F : ℝ) ^ (-(((4 : ℝ) / 2 - 1) * (5 / 2))) <
        |(distCycleCount (Finset.univ : Finset (Fin 5 → F)) (1 : F) 4 : ℝ) -
          ((Finset.univ : Finset (Fin 5 → F)).card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4| := by
  classical
  let E : Finset (Fin 5 → F) := Finset.univ
  let qr : ℝ := (Fintype.card F : ℝ)
  have hqr : (145 : ℝ) ≤ qr := by simpa [qr] using nat_le_real_cast hq
  have hqr_pos : 0 < qr := by linarith
  have hE_card : (E.card : ℝ) = qr ^ 5 := by
    simp [E, qr]
  constructor
  · have hthresh : sizeThresholdExp 5 4 (5 / 2) = 19 / 4 := by
      rw [sizeThresholdExp_def]
      simp only [show Even 4 by decide, ↓reduceIte]
      norm_num
    rw [hthresh, hE_card, show qr ^ 5 = qr ^ (5 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · have hsphere_int :
        ((sphereSet F 5 (1 : F)).ncard : ℤ) =
          (Fintype.card F : ℤ) ^ 4 + (Fintype.card F : ℤ) ^ 2 := by
      have h := ncard_sphereSet_odd_dim hchar (m := 2) (1 : F)
      have h1 : (-1 : F) ^ 2 * 1 = 1 := by ring
      rw [h1, map_one, one_mul] at h
      exact h
    have hsphere_real : ((sphereSet F 5 (1 : F)).ncard : ℝ) = qr ^ 4 + qr ^ 2 := by
      have hcast : (((sphereSet F 5 (1 : F)).ncard : ℤ) : ℝ) = qr ^ 4 + qr ^ 2 := by
        rw [hsphere_int]
        push_cast
        rfl
      exact_mod_cast hcast
    have hcyc_ge : (qr ^ 4 + qr ^ 2) ^ 4 ≤ (distCycleCount E (1 : F) 4 : ℝ) := by
      rw [← hsphere_real]
      exact ncard_sphereSet_pow_four_le_distCycleCount_four_univ 5 (1 : F)
    have hbinom_ge : qr ^ 16 + 4 * qr ^ 14 ≤ (qr ^ 4 + qr ^ 2) ^ 4 := by
      have hdiff :
          (qr ^ 4 + qr ^ 2) ^ 4 - (qr ^ 16 + 4 * qr ^ 14) =
            6 * qr ^ 12 + 4 * qr ^ 10 + qr ^ 8 := by ring
      have hpos_rem : 0 ≤ 6 * qr ^ 12 + 4 * qr ^ 10 + qr ^ 8 := by positivity
      linarith
    have hmain_eq : (E.card : ℝ) ^ 4 / qr ^ 4 = qr ^ 16 := by
      rw [hE_card]
      field_simp
    have hdev_ge :
        4 * qr ^ 14 ≤ |(distCycleCount E (1 : F) 4 : ℝ) - (E.card : ℝ) ^ 4 / qr ^ 4| := by
      have hsub : 4 * qr ^ 14 ≤ (distCycleCount E (1 : F) 4 : ℝ) - (E.card : ℝ) ^ 4 / qr ^ 4 := by
        rw [hmain_eq]
        linarith
      exact hsub.trans (le_abs_self _)
    have hexp :
        qr ^ (-(((4 : ℝ) / 2 - 1) * (5 / 2))) = (qr ^ 2)⁻¹ / Real.sqrt qr := by
      have heq : -(((4 : ℝ) / 2 - 1) * (5 / 2)) = (-2 : ℝ) - (1 : ℝ) / 2 := by ring
      rw [heq, Real.rpow_sub hqr_pos, ← Real.sqrt_eq_rpow]
      have hneg2 : qr ^ (-2 : ℝ) = (qr ^ 2)⁻¹ := by
        rw [Real.rpow_neg hqr_pos.le, Real.rpow_two]
      rw [hneg2]
    have hsqrt_gt : (12 : ℝ) < Real.sqrt qr := by
      rw [real_sqrt_eq_of_sq (by norm_num : (0 : ℝ) ≤ 12) (by norm_num : (12 : ℝ) ^ 2 = 144)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsqrt_pos : 0 < Real.sqrt qr := by linarith
    have hdiv_lt : 12 / Real.sqrt qr < 1 := (div_lt_one hsqrt_pos).mpr hsqrt_gt
    have hrhs_lt :
        cycleErrConst 4 * ((E.card : ℝ) ^ 4 / qr ^ 4) *
          qr ^ (-(((4 : ℝ) / 2 - 1) * (5 / 2))) < 4 * qr ^ 14 := by
      rw [cycleErrConst_four, hmain_eq, hexp]
      have hsimp : 48 * qr ^ 16 * ((qr ^ 2)⁻¹ / Real.sqrt qr) = 4 * qr ^ 14 * (12 / Real.sqrt qr) :=
        by
        field_simp
        ring
      rw [hsimp]
      calc
        4 * qr ^ 14 * (12 / Real.sqrt qr) < 4 * qr ^ 14 * 1 :=
          mul_lt_mul_of_pos_left hdiv_lt (by positivity)
        _ = 4 * qr ^ 14 := mul_one _
    exact lt_of_lt_of_le hrhs_lt hdev_ge

/-! ### 4. Counterexamples to negative `δ` in  -/

section NegativeDeltaCounterexamples

private lemma bipartite_four_cycle_ncard_le {α β : Type*} {E : Finset β}
    {R : β → β → Prop} {emb₁ emb₂ : α → β} (hinj₁ : Function.Injective emb₁)
    (hinj₂ : Function.Injective emb₂) {U : Finset α} {P : Finset (α × α)}
    (hP : ∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2)
    (hU₁ : ∀ a ∈ U, emb₁ a ∈ E) (hU₂ : ∀ b ∈ U, emb₂ b ∈ E)
    (hdisj : ∀ a ∈ U, ∀ b ∈ U, emb₁ a ≠ emb₂ b)
    (hR₁₂ : ∀ a ∈ U, ∀ b ∈ U, R (emb₁ a) (emb₂ b))
    (hR₂₁ : ∀ a ∈ U, ∀ b ∈ U, R (emb₂ b) (emb₁ a)) :
    P.card ^ 2 ≤
      {w : Fin 4 → β |
        ((∀ i, w i ∈ E) ∧ ∀ i : Fin 4, R (w i) (w (cycSucc i))) ∧
          Function.Injective w}.ncard := by
  let Φ : ↥P × ↥P → Fin 4 → β := fun x ↦
    ![emb₁ x.1.1.1, emb₂ x.2.1.1, emb₁ x.1.1.2, emb₂ x.2.1.2]
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have h0 : emb₁ x.1.1.1 = emb₁ y.1.1.1 := congrFun hxy 0
    have h1 : emb₂ x.2.1.1 = emb₂ y.2.1.1 := congrFun hxy 1
    have h2 : emb₁ x.1.1.2 = emb₁ y.1.1.2 := congrFun hxy 2
    have h3 : emb₂ x.2.1.2 = emb₂ y.2.1.2 := congrFun hxy 3
    ext
    · exact hinj₁ h0
    · exact hinj₁ h2
    · exact hinj₂ h1
    · exact hinj₂ h3
  have hΦ_mem :
      Set.range Φ ⊆
        {w : Fin 4 → β |
          ((∀ i, w i ∈ E) ∧ ∀ i : Fin 4, R (w i) (w (cycSucc i))) ∧ Function.Injective w} := by
    rintro _ ⟨⟨⟨⟨a₁, a₂⟩, ha_mem⟩, ⟨⟨b₁, b₂⟩, hb_mem⟩⟩, rfl⟩
    have ha := hP (a₁, a₂) ha_mem
    have hb := hP (b₁, b₂) hb_mem
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact hU₁ a₁ ha.1
      · exact hU₂ b₁ hb.1
      · exact hU₁ a₂ ha.2.1
      · exact hU₂ b₂ hb.2.1
    · fin_cases i <;> dsimp only
      · rw [cycSucc_four_mk_zero]
        exact hR₁₂ a₁ ha.1 b₁ hb.1
      · rw [cycSucc_four_mk_one]
        exact hR₂₁ a₂ ha.2.1 b₁ hb.1
      · rw [cycSucc_four_mk_two]
        exact hR₁₂ a₂ ha.2.1 b₂ hb.2.1
      · rw [cycSucc_four_mk_three]
        exact hR₂₁ a₁ ha.1 b₂ hb.2.1
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij (hdisj a₁ ha.1 b₁ hb.1)
      · exact absurd (hinj₁ hij) ha.2.2
      · exact absurd hij (hdisj a₁ ha.1 b₂ hb.2.1)
      · exact absurd hij.symm (hdisj a₁ ha.1 b₁ hb.1)
      · rfl
      · exact absurd hij.symm (hdisj a₂ ha.2.1 b₁ hb.1)
      · exact absurd (hinj₂ hij) hb.2.2
      · exact absurd (hinj₁ hij.symm) ha.2.2
      · exact absurd hij (hdisj a₂ ha.2.1 b₁ hb.1)
      · rfl
      · exact absurd hij (hdisj a₂ ha.2.1 b₂ hb.2.1)
      · exact absurd hij.symm (hdisj a₁ ha.1 b₂ hb.2.1)
      · exact absurd (hinj₂ hij.symm) hb.2.2
      · exact absurd hij.symm (hdisj a₂ ha.2.1 b₂ hb.2.1)
      · rfl
  have hfin :
      {w : Fin 4 → β |
        ((∀ i, w i ∈ E) ∧ ∀ i : Fin 4, R (w i) (w (cycSucc i))) ∧
          Function.Injective w}.Finite := by
    refine (Set.finite_range fun (u : Fin 4 → ↥E) i ↦ (u i).1).subset fun w hw ↦ ?_
    exact ⟨fun i ↦ ⟨w i, hw.1.1 i⟩, rfl⟩
  have hle := Set.ncard_le_ncard hΦ_mem hfin
  rw [Set.ncard_range_of_injective hΦ_inj, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_coe, ← sq] at hle
  exact hle

private lemma neg_delta_four_cycle_real_lt {qr ecard ncyc : ℝ} (hqr : 800 ≤ qr)
    (he_lo : qr ^ 2 ≤ ecard) (he_hi : ecard ≤ 2 * qr ^ 2)
    (hncyc : ((qr ^ 2 - 1) * (qr ^ 2 - 2)) ^ 2 ≤ ncyc) :
    qr ^ sizeThresholdExp 5 4 (-3) ≤ ecard ∧
      (ecard ^ 4 / qr ^ 4) *
          (cycleErrConst 4 * qr ^ (-(((4 : ℝ) / 2 - 1) * (-3))) +
            2 * 4 * qr ^ (-(2 / (4 - 1 : ℝ))) +
            degenTreeConst 4 * qr ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3))) <
        |ncyc - ecard ^ 4 / qr ^ 4| := by
  have hqr_pos : 0 < qr := by linarith
  have he_nonneg : 0 ≤ ecard := by nlinarith
  constructor
  · have hthresh : sizeThresholdExp 5 4 (-3) = 2 := by
      rw [sizeThresholdExp_def]
      simp only [show Even 4 by decide, ↓reduceIte]
      norm_num
    rw [hthresh, Real.rpow_two]
    exact he_lo
  · have hexp_main : qr ^ (-(((4 : ℝ) / 2 - 1) * (-3))) = qr ^ 3 := by
      rw [show -(((4 : ℝ) / 2 - 1) * (-3)) = (3 : ℝ) by norm_num]
      exact_mod_cast Real.rpow_natCast qr 3
    have hexp_mid : qr ^ (-(2 / (4 - 1 : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hexp_tree : qr ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3)) = qr := by
      have heps : epsExp 4 (-3) = -2 := by
        rw [epsExp_of_even (by decide : Even 4)]
        norm_num
      rw [heps, show -((5 - 3 : ℝ) / 2) - (-2 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]
    have hfac_le :
        cycleErrConst 4 * qr ^ (-(((4 : ℝ) / 2 - 1) * (-3))) +
            2 * 4 * qr ^ (-(2 / (4 - 1 : ℝ))) +
            degenTreeConst 4 * qr ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3)) ≤
          49 * qr ^ 3 := by
      rw [cycleErrConst_four, degenTreeConst_four, hexp_main, hexp_tree]
      nlinarith [sq_nonneg qr]
    have hmain_le : ecard ^ 4 / qr ^ 4 ≤ 16 * qr ^ 4 := by
      have hpow4 : ecard ^ 4 ≤ (2 * qr ^ 2) ^ 4 := pow_le_pow_left₀ he_nonneg he_hi 4
      rw [div_le_iff₀ (by positivity)]
      calc
        ecard ^ 4 ≤ (2 * qr ^ 2) ^ 4 := hpow4
        _ = 16 * qr ^ 4 * qr ^ 4 := by ring
    have hrhs_le :
        (ecard ^ 4 / qr ^ 4) *
            (cycleErrConst 4 * qr ^ (-(((4 : ℝ) / 2 - 1) * (-3))) +
              2 * 4 * qr ^ (-(2 / (4 - 1 : ℝ))) +
              degenTreeConst 4 * qr ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3))) ≤
          784 * qr ^ 7 := by
      have hfac_nonneg :
          0 ≤ cycleErrConst 4 * qr ^ (-(((4 : ℝ) / 2 - 1) * (-3))) +
            2 * 4 * qr ^ (-(2 / (4 - 1 : ℝ))) +
            degenTreeConst 4 * qr ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3)) := by
        rw [cycleErrConst_four, degenTreeConst_four, hexp_main, hexp_tree]
        positivity
      calc
        (ecard ^ 4 / qr ^ 4) *
            (cycleErrConst 4 * qr ^ (-(((4 : ℝ) / 2 - 1) * (-3))) +
              2 * 4 * qr ^ (-(2 / (4 - 1 : ℝ))) +
              degenTreeConst 4 * qr ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3))) ≤
          (16 * qr ^ 4) * (49 * qr ^ 3) :=
          mul_le_mul hmain_le hfac_le hfac_nonneg (by positivity)
        _ = 784 * qr ^ 7 := by ring
    have hprod_ge : qr ^ 4 - 3 * qr ^ 2 ≤ (qr ^ 2 - 1) * (qr ^ 2 - 2) := by nlinarith
    have hsq_ge : (qr ^ 4 - 3 * qr ^ 2) ^ 2 ≤ ((qr ^ 2 - 1) * (qr ^ 2 - 2)) ^ 2 := by
      refine pow_le_pow_left₀ ?_ hprod_ge 2
      have hq2 : 3 ≤ qr ^ 2 := by nlinarith
      nlinarith
    have hgap : 784 * qr ^ 7 + 16 * qr ^ 4 < (qr ^ 4 - 3 * qr ^ 2) ^ 2 := by
      have h1 : 6 < qr * (qr - 784) := by nlinarith
      have h2 : 7 < qr ^ 2 * (qr * (qr - 784) - 6) := by
        have hq2 : 640000 ≤ qr ^ 2 := by nlinarith
        nlinarith
      have hpos4 : 0 < qr ^ 4 := by positivity
      have hmul : 0 < qr ^ 4 * (qr ^ 2 * (qr * (qr - 784) - 6) - 7) := by nlinarith
      have hid :
          (qr ^ 4 - 3 * qr ^ 2) ^ 2 - (784 * qr ^ 7 + 16 * qr ^ 4) =
            qr ^ 4 * (qr ^ 2 * (qr * (qr - 784) - 6) - 7) := by ring
      linarith
    have hlhs_gt : 784 * qr ^ 7 < ncyc - ecard ^ 4 / qr ^ 4 := by linarith
    exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le hlhs_gt (le_abs_self _))

/-- Over every finite field `F` with `800 ≤ Fintype.card F`, at `d = 5`, `n = 4`, `t = 1`, and
`δ = -3`, there exists a subset `E : Finset (Fin 5 → F)` satisfying
`|F| ^ sizeThresholdExp 5 4 (-3) ≤ #E` whose non-degenerate dot-product `4`-cycle count violates
the upper error bound when `0 < δ` is omitted. -/
theorem counterexample_nondegenerate_neg_delta_prod {F : Type*} [Field F] [Fintype F]
    (hq : 800 ≤ Fintype.card F) :
    ∃ E : Finset (Fin 5 → F),
      (Fintype.card F : ℝ) ^ sizeThresholdExp 5 4 (-3) ≤ (E.card : ℝ) ∧
        ((E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4) *
            (cycleErrConst 4 * (Fintype.card F : ℝ) ^ (-(((4 : ℝ) / 2 - 1) * (-3))) +
              2 * 4 * (Fintype.card F : ℝ) ^ (-(2 / (4 - 1 : ℝ))) +
              degenTreeConst 4 *
                (Fintype.card F : ℝ) ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3))) <
          |(nondegProdCycleCount E (1 : F) 4 : ℝ) -
            (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4| := by
  classical
  let emb₁ : F × F → Fin 5 → F := fun a ↦ ![a.1, a.2, 0, 0, 1]
  let emb₂ : F × F → Fin 5 → F := fun b ↦ ![0, 0, b.1, b.2, 1]
  have hinj₁ : Function.Injective emb₁ := fun a a' h ↦
    Prod.ext (congrFun h 0) (congrFun h 1)
  have hinj₂ : Function.Injective emb₂ := fun b b' h ↦
    Prod.ext (congrFun h 2) (congrFun h 3)
  let W₁ : Finset (Fin 5 → F) := Finset.univ.map ⟨emb₁, hinj₁⟩
  let W₂ : Finset (Fin 5 → F) := Finset.univ.map ⟨emb₂, hinj₂⟩
  let E : Finset (Fin 5 → F) := W₁ ∪ W₂
  have hW₁_card : W₁.card = Fintype.card F ^ 2 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, sq]
  have hW₂_card : W₂.card = Fintype.card F ^ 2 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, sq]
  have hinter : W₁ ∩ W₂ = {emb₁ (0, 0)} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, Finset.mem_singleton, W₁, W₂]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      have ha1 : a.1 = 0 := (congrFun hb 0).symm
      have ha2 : a.2 = 0 := (congrFun hb 1).symm
      have ha0 : a = (0, 0) := Prod.ext ha1 ha2
      rw [ha0]
    · rintro rfl
      exact ⟨⟨(0, 0), rfl⟩, ⟨(0, 0), rfl⟩⟩
  have hE_card : E.card = 2 * Fintype.card F ^ 2 - 1 := by
    have hu := Finset.card_union_add_card_inter W₁ W₂
    rw [hinter, Finset.card_singleton, hW₁_card, hW₂_card] at hu
    change E.card + 1 = Fintype.card F ^ 2 + Fintype.card F ^ 2 at hu
    omega
  let U : Finset (F × F) := Finset.univ.erase (0, 0)
  have hU_card : U.card = Fintype.card F ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, sq]
  have hoff_card : U.offDiag.card = (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - 2) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one U.card U.card, hU_card]
    have hq2 : 2 ≤ Fintype.card F ^ 2 := by nlinarith
    have hsub : Fintype.card F ^ 2 - 1 - 1 = Fintype.card F ^ 2 - 2 := by omega
    rw [hsub]
  have hcyc_nat :
      ((Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - 2)) ^ 2 ≤
        nondegProdCycleCount E (1 : F) 4 := by
    rw [← hoff_card, nondegProdCycleCount_def]
    simp_rw [isProdCycleTuple_def]
    refine bipartite_four_cycle_ncard_le (R := fun x y ↦ x ⬝ᵥ y = (1 : F)) hinj₁ hinj₂
      (U := U) (P := U.offDiag) (fun _ hp ↦ Finset.mem_offDiag.mp hp)
      (fun a _ ↦ Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩))
      (fun b _ ↦ Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩))
      (fun a ha _ _ hEq ↦ ?_) (fun a _ b _ ↦ ?_) (fun a _ b _ ↦ ?_)
    · rw [Finset.mem_erase] at ha
      exact ha.1 (Prod.ext (congrFun hEq 0) (congrFun hEq 1))
    · simp [emb₁, emb₂, dotProduct, Fin.sum_univ_five]
    · simp [emb₁, emb₂, dotProduct, Fin.sum_univ_five]
  refine ⟨E, ?_⟩
  let qr : ℝ := (Fintype.card F : ℝ)
  have hqr : (800 : ℝ) ≤ qr := by simpa [qr] using nat_le_real_cast hq
  have hq2_ge : 2 ≤ Fintype.card F ^ 2 := by nlinarith
  have he_lo : qr ^ 2 ≤ (E.card : ℝ) := by
    have hnat : Fintype.card F ^ 2 ≤ E.card := by omega
    simpa [qr] using nat_le_real_cast hnat
  have he_hi : (E.card : ℝ) ≤ 2 * qr ^ 2 := by
    have hnat : E.card ≤ 2 * Fintype.card F ^ 2 := by omega
    simpa [qr] using nat_le_real_cast hnat
  have hncyc : ((qr ^ 2 - 1) * (qr ^ 2 - 2)) ^ 2 ≤ (nondegProdCycleCount E (1 : F) 4 : ℝ) := by
    have hcast :
        (((Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - 2)) ^ 2 : ℕ) ≤
          nondegProdCycleCount E (1 : F) 4 := hcyc_nat
    have hreal :
        ((((Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - 2)) ^ 2 : ℕ) : ℝ) =
          ((qr ^ 2 - 1) * (qr ^ 2 - 2)) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hq2_ge]
      push_cast
      rfl
    rw [← hreal]
    exact_mod_cast hcast
  exact neg_delta_four_cycle_real_lt hqr he_lo he_hi hncyc

/-- For every bound `N : ℕ`, there exists a prime `p ≥ N` congruent to `1` modulo `4`. -/
theorem exists_prime_ge_and_mod_four_eq_one (N : ℕ) : ∃ p ≥ N, p.Prime ∧ p % 4 = 1 := by
  obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one N (by decide : 4 ≠ 0)
  exact ⟨p, hgt.le, hp, hmod⟩

/-- For every prime `p ≥ 800` with `p % 4 = 1`, at `d = 5`, `n = 4`, `t = 1`, and `δ = -3`, there
exists a subset `E : Finset (Fin 5 → ZMod p)` satisfying
`|ZMod p| ^ sizeThresholdExp 5 4 (-3) ≤ #E` whose non-degenerate algebraic-distance `4`-cycle
count violates the upper error bound when `0 < δ` is omitted. -/
theorem counterexample_nondegenerate_neg_delta_dist {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hp : 800 ≤ p) :
    ∃ E : Finset (Fin 5 → ZMod p),
      (Fintype.card (ZMod p) : ℝ) ^ sizeThresholdExp 5 4 (-3) ≤ (E.card : ℝ) ∧
        ((E.card : ℝ) ^ 4 / (Fintype.card (ZMod p) : ℝ) ^ 4) *
            (cycleErrConst 4 *
                (Fintype.card (ZMod p) : ℝ) ^ (-(((4 : ℝ) / 2 - 1) * (-3))) +
              2 * 4 * (Fintype.card (ZMod p) : ℝ) ^ (-(2 / (4 - 1 : ℝ))) +
              degenTreeConst 4 *
                (Fintype.card (ZMod p) : ℝ) ^ (-((5 - 3 : ℝ) / 2) - epsExp 4 (-3))) <
          |(nondegDistCycleCount E (1 : ZMod p) 4 : ℝ) -
            (E.card : ℝ) ^ 4 / (Fintype.card (ZMod p) : ℝ) ^ 4| := by
  have hp_ne3 : p % 4 ≠ 3 := by omega
  obtain ⟨ι, hι⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hp_ne3
  have hι_sq : ι ^ 2 = -1 := by rw [sq, ← hι]
  let emb₀ : ZMod p × ZMod p → Fin 5 → ZMod p := fun u ↦ ![u.1, ι * u.1, u.2, ι * u.2, 0]
  let emb₁ : ZMod p × ZMod p → Fin 5 → ZMod p := fun v ↦ ![v.1, ι * v.1, v.2, ι * v.2, 1]
  have hinj₀ : Function.Injective emb₀ := fun u u' h ↦
    Prod.ext (congrFun h 0) (congrFun h 2)
  have hinj₁ : Function.Injective emb₁ := fun v v' h ↦
    Prod.ext (congrFun h 0) (congrFun h 2)
  let W₀ : Finset (Fin 5 → ZMod p) := Finset.univ.map ⟨emb₀, hinj₀⟩
  let W₁ : Finset (Fin 5 → ZMod p) := Finset.univ.map ⟨emb₁, hinj₁⟩
  let E : Finset (Fin 5 → ZMod p) := W₀ ∪ W₁
  have hdisj_W : Disjoint W₀ W₁ := by
    rw [Finset.disjoint_left]
    rintro _ h0 h1
    rw [Finset.mem_map] at h0 h1
    rcases h0 with ⟨u, _, rfl⟩
    rcases h1 with ⟨v, _, hv⟩
    exact zero_ne_one (congrFun hv.symm 4)
  have hE_card : E.card = 2 * p ^ 2 := by
    rw [Finset.card_union_of_disjoint hdisj_W, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    ring
  have hdist₀₁ : ∀ u v : ZMod p × ZMod p, sqDist (emb₀ u) (emb₁ v) = 1 := by
    intro u v
    rw [sqDist_eq_sum, Fin.sum_univ_five]
    simp only [emb₀, emb₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc
      (u.1 - v.1) ^ 2 + (ι * u.1 - ι * v.1) ^ 2 + (u.2 - v.2) ^ 2 +
          (ι * u.2 - ι * v.2) ^ 2 + (0 - 1 : ZMod p) ^ 2 =
        (1 + ι ^ 2) * (u.1 - v.1) ^ 2 + (1 + ι ^ 2) * (u.2 - v.2) ^ 2 + 1 := by ring
      _ = 1 := by rw [hι_sq]; ring
  let U : Finset (ZMod p × ZMod p) := Finset.univ
  have hoff_card : U.offDiag.card = p ^ 2 * (p ^ 2 - 1) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one U.card U.card, Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hcyc_nat :
      (p ^ 2 * (p ^ 2 - 1)) ^ 2 ≤ nondegDistCycleCount E (1 : ZMod p) 4 := by
    rw [← hoff_card, nondegDistCycleCount_def]
    simp_rw [isDistCycleTuple_def]
    refine bipartite_four_cycle_ncard_le (R := fun x y ↦ sqDist x y = (1 : ZMod p)) hinj₀ hinj₁
      (U := U) (P := U.offDiag) (fun _ hmem ↦ Finset.mem_offDiag.mp hmem)
      (fun u _ ↦ Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩))
      (fun v _ ↦ Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩))
      (fun _ _ _ _ hEq ↦ zero_ne_one (congrFun hEq 4))
      (fun u _ v _ ↦ hdist₀₁ u v)
      (fun u _ v _ ↦ by rw [sqDist_comm]; exact hdist₀₁ u v)
  refine ⟨E, ?_⟩
  let pr : ℝ := (Fintype.card (ZMod p) : ℝ)
  have hpr_eq : pr = (p : ℝ) := by simp [pr, ZMod.card]
  have hpr : (800 : ℝ) ≤ pr := by
    rw [hpr_eq]
    simpa using nat_le_real_cast hp
  have he_real : (E.card : ℝ) = 2 * pr ^ 2 := by
    rw [hE_card, hpr_eq]
    push_cast
    rfl
  have he_lo : pr ^ 2 ≤ (E.card : ℝ) := by
    rw [he_real]
    nlinarith
  have he_hi : (E.card : ℝ) ≤ 2 * pr ^ 2 := by
    rw [he_real]
  have hncyc : ((pr ^ 2 - 1) * (pr ^ 2 - 2)) ^ 2 ≤ (nondegDistCycleCount E (1 : ZMod p) 4 : ℝ) := by
    have hnat_le :
        ((p ^ 2 - 1) * (p ^ 2 - 2)) ^ 2 ≤ (p ^ 2 * (p ^ 2 - 1)) ^ 2 := by
      refine Nat.pow_le_pow_left ?_ 2
      rw [mul_comm (p ^ 2)]
      exact Nat.mul_le_mul_left _ (by omega)
    have htrans := hnat_le.trans hcyc_nat
    have hp2 : 2 ≤ p ^ 2 := by nlinarith
    have hreal :
        ((((p ^ 2 - 1) * (p ^ 2 - 2)) ^ 2 : ℕ) : ℝ) = ((pr ^ 2 - 1) * (pr ^ 2 - 2)) ^ 2 := by
      rw [hpr_eq, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hp2]
      push_cast
      rfl
    rw [← hreal]
    exact_mod_cast htrans
  exact neg_delta_four_cycle_real_lt hpr he_lo he_hi hncyc

end NegativeDeltaCounterexamples

/-! ### 5. Counterexamples to typographical omissions in displayed formulas -/

section DisplayOmissions

/-- Over every finite field `F` of odd characteristic with `5 ≤ Fintype.card F`, taking `d = 3`,
`t = -1`, `r = 1`, `λ = |F|`, and `E = Finset.univ` ensures that `(-1 : F) ≠ 0` and every vertex in
`E` satisfies the degree bound `distEdgeOp (-1) (setIndicator E) x ≤ λ * (#E / |F|)` (so the
degree-pruned subset equals `E`), yet `|(distPathCount E (-1) 1 : ℝ) - #E ^ 2 / |F|| = |F| ^ 4`
strictly exceeds the unscaled expression `4 * 1 * (λ⁻¹ + λ ^ 0 * (|F| ^ 2 / #E))`. -/
theorem counterexample_tree_lemma_unscaled_rhs {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hq : 5 ≤ Fintype.card F) :
    (-1 : F) ≠ 0 ∧
      (∀ x ∈ (Finset.univ : Finset (Fin 3 → F)),
        distEdgeOp (-1 : F) (setIndicator (Finset.univ : Finset (Fin 3 → F))) x ≤
          (Fintype.card F : ℝ) *
            (((Finset.univ : Finset (Fin 3 → F)).card : ℝ) / (Fintype.card F : ℝ))) ∧
      4 * (1 : ℝ) *
          ((Fintype.card F : ℝ)⁻¹ +
            (Fintype.card F : ℝ) ^ (((1 : ℝ) - 1) / 2) *
              ((Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) /
                ((Finset.univ : Finset (Fin 3 → F)).card : ℝ))) <
        |(distPathCount (Finset.univ : Finset (Fin 3 → F)) (-1 : F) 1 : ℝ) -
          ((Finset.univ : Finset (Fin 3 → F)).card : ℝ) ^ (1 + 1) /
            (Fintype.card F : ℝ) ^ 1| := by
  classical
  let E : Finset (Fin 3 → F) := Finset.univ
  let qr : ℝ := (Fintype.card F : ℝ)
  have hqr : (5 : ℝ) ≤ qr := by simpa [qr] using nat_le_real_cast hq
  have hqr_pos : 0 < qr := by linarith
  have hE_card : (E.card : ℝ) = qr ^ 3 := by simp [E, qr]
  have hsphere_int :
      ((sphereSet F 3 (-1 : F)).ncard : ℤ) =
        (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) := by
    have h := ncard_sphereSet_odd_dim hchar (m := 1) (-1 : F)
    have h1 : (-1 : F) ^ 1 * (-1 : F) = 1 := by ring
    rw [h1, map_one, one_mul, pow_one] at h
    exact h
  have hsphere_real : ((sphereSet F 3 (-1 : F)).ncard : ℝ) = qr ^ 2 + qr := by
    have hcast : (((sphereSet F 3 (-1 : F)).ncard : ℤ) : ℝ) = qr ^ 2 + qr := by
      rw [hsphere_int]
      push_cast
      rfl
    exact_mod_cast hcast
  refine ⟨neg_ne_zero.mpr one_ne_zero, fun x _ ↦ ?_, ?_⟩
  · have hdeg : distEdgeOp (-1 : F) (setIndicator E) x = ((sphereSet F 3 (-1 : F)).ncard : ℝ) := by
      rw [distEdgeOp_eq_sum_distKernel]
      have hterm : ∀ y : Fin 3 → F,
          distKernel (-1 : F) x y * setIndicator E y = sphereIndicator F 3 (-1 : F) (x - y) := by
        intro y
        rw [setIndicator_of_mem (Finset.mem_univ y), mul_one, distKernel_eq_sphereIndicator_sub]
      simp_rw [hterm]
      have hbij := Equiv.sum_comp (Equiv.subLeft x) (sphereIndicator F 3 (-1 : F))
      simp only [Equiv.subLeft_apply] at hbij
      rw [hbij, sum_sphereIndicator_eq_ncard]
    rw [hdeg, hsphere_real, hE_card]
    have hsimp : qr * (qr ^ 3 / qr) = qr ^ 3 := by
      field_simp
    rw [hsimp]
    nlinarith [sq_nonneg qr]
  · have hpath : (distPathCount E (-1 : F) 1 : ℝ) = qr ^ 5 + qr ^ 4 := by
      rw [distPathCount_one_univ_eq, Nat.cast_mul, hsphere_real]
      push_cast
      ring
    have hlhs :
        |(distPathCount E (-1 : F) 1 : ℝ) - (E.card : ℝ) ^ (1 + 1) / qr ^ 1| = qr ^ 4 := by
      rw [hpath, hE_card]
      have hsub : qr ^ 5 + qr ^ 4 - (qr ^ 3) ^ (1 + 1) / qr ^ 1 = qr ^ 4 := by
        field_simp
        ring
      rw [hsub, abs_of_pos (by positivity)]
    have hrhs :
        4 * (1 : ℝ) * (qr⁻¹ + qr ^ (((1 : ℝ) - 1) / 2) * (qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ)))
          = 8 / qr := by
      rw [hE_card, show ((1 : ℝ) - 1) / 2 = 0 by norm_num, Real.rpow_zero,
        show (((3 : ℝ) + 1) / 2) = (2 : ℝ) by norm_num, Real.rpow_two]
      field_simp
      ring
    rw [hlhs, hrhs, div_lt_iff₀ hqr_pos]
    have hq5 : (5 : ℝ) ^ 5 ≤ qr ^ 5 := pow_le_pow_left₀ (by norm_num) hqr 5
    have hnum : (8 : ℝ) < (5 : ℝ) ^ 5 := by norm_num
    have hmul : qr ^ 4 * qr = qr ^ 5 := by ring
    linarith

/-- Over every finite field `F` of odd characteristic with `1600 ≤ Fintype.card F`, taking `d = 3`
and `E = Finset.univ` satisfies the `4`-cycle size condition
`12 * |F| ^ gammaExp 3 + 8 * |F| ^ 5 / #E ^ 2 + 48 * |F| ^ 2 / #E ≤ 1`, whereas counting `4`-tuples
with unconstrained equal consecutive distances `sqDist (x 0) (x 1) = ⋯ = sqDist (x 3) (x 0)`
(without fixing `= t`) produces at least `|F| ^ 4 * (|F| - 1) ^ 5` tuples and strictly violates the
`4`-cycle asymptotic bound. -/
theorem counterexample_unconstrained_equal_dist_four_cycles {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hq : 1600 ≤ Fintype.card F) :
    (12 * (Fintype.card F : ℝ) ^ gammaExp 3 +
        8 * (Fintype.card F : ℝ) ^ (3 + 2) /
          (((Finset.univ : Finset (Fin 3 → F)).card : ℝ) ^ 2) +
        (24 + 12 * ((4 / 2 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) /
          ((Finset.univ : Finset (Fin 3 → F)).card : ℝ) ≤ 1) ∧
      (((Finset.univ : Finset (Fin 3 → F)).card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4) *
          (12 * (Fintype.card F : ℝ) ^ gammaExp 3 +
            8 * (Fintype.card F : ℝ) ^ (3 + 2) /
              (((Finset.univ : Finset (Fin 3 → F)).card : ℝ) ^ 2) +
            28 * (Fintype.card F : ℝ) ^ (((3 : ℝ) + 1) / 2) /
              ((Finset.univ : Finset (Fin 3 → F)).card : ℝ)) <
        |({x : Fin 4 → Fin 3 → F |
              (∀ i, x i ∈ (Finset.univ : Finset (Fin 3 → F))) ∧
                sqDist (x 0) (x 1) = sqDist (x 1) (x 2) ∧
                sqDist (x 1) (x 2) = sqDist (x 2) (x 3) ∧
                sqDist (x 2) (x 3) = sqDist (x 3) (x 0)}.ncard : ℝ) -
          ((Finset.univ : Finset (Fin 3 → F)).card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 4| := by
  classical
  let E : Finset (Fin 3 → F) := Finset.univ
  let qr : ℝ := (Fintype.card F : ℝ)
  have hqr : (1600 : ℝ) ≤ qr := by simpa [qr] using nat_le_real_cast hq
  have hqr_pos : 0 < qr := by linarith
  have hE_card : (E.card : ℝ) = qr ^ 3 := by simp [E, qr]
  have hexp2 : qr ^ (((3 : ℝ) + 1) / 2) = qr ^ 2 := by
    rw [show (((3 : ℝ) + 1) / 2) = (2 : ℝ) by norm_num, Real.rpow_two]
  have hgamma : gammaExp 3 = -(1 / 2 : ℝ) := by
    rw [gammaExp_of_three_le (by decide : 3 ≤ 3)]
    norm_num
  have hpow_gamma : qr ^ gammaExp 3 = (Real.sqrt qr)⁻¹ := by
    rw [hgamma, Real.rpow_neg hqr_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt_ge : (40 : ℝ) ≤ Real.sqrt qr := by
    rw [real_sqrt_eq_of_sq (by norm_num : (0 : ℝ) ≤ 40) (by norm_num : (40 : ℝ) ^ 2 = 1600)]
    exact Real.sqrt_le_sqrt hqr
  have h12 : 12 * qr ^ gammaExp 3 ≤ 3 / 10 := by
    rw [hpow_gamma]
    have hpos : 0 < Real.sqrt qr := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  have hhyp :
      12 * qr ^ gammaExp 3 + 8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
        (24 + 12 * ((4 / 2 : ℕ) : ℝ)) * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1 := by
    have hrem :
        8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
            (24 + 12 * ((4 / 2 : ℕ) : ℝ)) * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) =
          56 / qr := by
      rw [hE_card, hexp2]
      norm_num
      field_simp
      ring
    have h56 : 56 / qr ≤ 7 / 200 := by
      rw [div_le_iff₀ hqr_pos]
      linarith
    linarith
  refine ⟨hhyp, ?_⟩
  let S : Set (Fin 4 → Fin 3 → F) :=
    {x | (∀ i, x i ∈ E) ∧
      sqDist (x 0) (x 1) = sqDist (x 1) (x 2) ∧
      sqDist (x 1) (x 2) = sqDist (x 2) (x 3) ∧
      sqDist (x 2) (x 3) = sqDist (x 3) (x 0)}
  have hsum_le_S :
      (∑ s ∈ Finset.univ.erase (0 : F), (distCycleCount E s 4 : ℝ)) ≤ (S.ncard : ℝ) := by
    let T (s : F) : Finset (Fin 4 → Fin 3 → F) :=
      Finset.univ.filter fun x ↦ IsDistCycleTuple E s 4 x
    have hT_card : ∀ s : F, (T s).card = distCycleCount E s 4 := by
      intro s
      rw [distCycleCount_def, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [T]
    have hdisj :
        (Finset.univ.erase (0 : F) : Set F).PairwiseDisjoint T := by
      intro s₁ _ s₂ _ hne
      change Disjoint (T s₁) (T s₂)
      rw [Finset.disjoint_filter]
      intro x _ hx₁ hx₂
      have hx₁' := (isDistCycleTuple_def E s₁ 4 x).mp hx₁
      have hx₂' := (isDistCycleTuple_def E s₂ 4 x).mp hx₂
      exact hne ((hx₁'.2 0).symm.trans (hx₂'.2 0))
    have hsub :
        ((Finset.univ.erase (0 : F)).biUnion T : Set (Fin 4 → Fin 3 → F)) ⊆ S := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      rcases hx with ⟨s, _, hxs⟩
      rw [Finset.mem_filter] at hxs
      have hxs' := (isDistCycleTuple_def E s 4 x).mp hxs.2
      have h0 : sqDist (x 0) (x 1) = s := by simpa [cycSucc_four_zero] using hxs'.2 0
      have h1 : sqDist (x 1) (x 2) = s := by simpa [cycSucc_four_one] using hxs'.2 1
      have h2 : sqDist (x 2) (x 3) = s := by simpa [cycSucc_four_two] using hxs'.2 2
      have h3 : sqDist (x 3) (x 0) = s := by simpa [cycSucc_four_three] using hxs'.2 3
      exact ⟨hxs'.1, h0.trans h1.symm, h1.trans h2.symm, h2.trans h3.symm⟩
    have hnat :
        (∑ s ∈ Finset.univ.erase (0 : F), distCycleCount E s 4) ≤ S.ncard := by
      simp_rw [← hT_card]
      rw [← Finset.card_biUnion hdisj, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite S)
    exact_mod_cast hnat
  have hs_lower : ∀ s ∈ Finset.univ.erase (0 : F),
      qr ^ 4 * (qr - 1) ^ 4 ≤ (distCycleCount E s 4 : ℝ) := by
    intro s hs
    have hs_ne : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have hne_neg : -s ≠ 0 := neg_ne_zero.mpr hs_ne
    have hquad_ge : (-1 : ℤ) ≤ quadraticChar F (-s) := by
      rcases quadraticChar_dichotomy hne_neg with h1 | hm1 <;> omega
    have hsphere_ge_int :
        (Fintype.card F : ℤ) ^ 2 - (Fintype.card F : ℤ) ≤
          ((sphereSet F 3 s).ncard : ℤ) := by
      have h := ncard_sphereSet_odd_dim hchar (m := 1) s
      change ((sphereSet F 3 s).ncard : ℤ) =
        (Fintype.card F : ℤ) ^ 2 +
          quadraticChar F ((-1) ^ 1 * s) * (Fintype.card F : ℤ) ^ 1 at h
      have hneg1 : (-1 : F) ^ 1 * s = -s := by ring
      rw [hneg1, pow_one] at h
      rw [h]
      have hq_nonneg : (0 : ℤ) ≤ (Fintype.card F : ℤ) := Nat.cast_nonneg _
      nlinarith
    have hsphere_ge_real : qr * (qr - 1) ≤ ((sphereSet F 3 s).ncard : ℝ) := by
      have hcast :
          ((Fintype.card F : ℤ) ^ 2 - (Fintype.card F : ℤ) : ℝ) ≤
            (((sphereSet F 3 s).ncard : ℤ) : ℝ) := by exact_mod_cast hsphere_ge_int
      have hlhs : ((Fintype.card F : ℤ) ^ 2 - (Fintype.card F : ℤ) : ℝ) = qr * (qr - 1) := by
        push_cast
        ring
      rw [hlhs] at hcast
      exact_mod_cast hcast
    have hpow4 : (qr * (qr - 1)) ^ 4 ≤ ((sphereSet F 3 s).ncard : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by nlinarith) hsphere_ge_real 4
    calc
      qr ^ 4 * (qr - 1) ^ 4 = (qr * (qr - 1)) ^ 4 := by ring
      _ ≤ ((sphereSet F 3 s).ncard : ℝ) ^ 4 := hpow4
      _ ≤ (distCycleCount E s 4 : ℝ) := ncard_sphereSet_pow_four_le_distCycleCount_four_univ 3 s
  have hS_ge : qr ^ 4 * (qr - 1) ^ 5 ≤ (S.ncard : ℝ) := by
    have hsum_ge :
        (∑ _s ∈ Finset.univ.erase (0 : F), qr ^ 4 * (qr - 1) ^ 4) ≤
          ∑ s ∈ Finset.univ.erase (0 : F), (distCycleCount E s 4 : ℝ) :=
      Finset.sum_le_sum hs_lower
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hsum_ge
    calc
      qr ^ 4 * (qr - 1) ^ 5 = (qr - 1) * (qr ^ 4 * (qr - 1) ^ 4) := by ring
      _ ≤ (S.ncard : ℝ) := hsum_ge.trans hsum_le_S
  have hpow5 : (qr / 2) ^ 5 ≤ (qr - 1) ^ 5 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h50 : 50 * qr ^ 8 ≤ qr ^ 4 * (qr - 1) ^ 5 := by
    have h1 : 50 * qr ^ 8 ≤ qr ^ 4 * (qr / 2) ^ 5 := by
      have hid : qr ^ 4 * (qr / 2) ^ 5 - 50 * qr ^ 8 = qr ^ 8 * (qr - 1600) / 32 := by ring
      have hpos : 0 ≤ qr ^ 8 * (qr - 1600) / 32 := by
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hpow5 (by positivity))
  have hmain_eq : (E.card : ℝ) ^ 4 / qr ^ 4 = qr ^ 8 := by
    rw [hE_card]
    field_simp
  have herr_le_one :
      12 * qr ^ gammaExp 3 + 8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
        28 * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) ≤ 1 := by
    have h28_le_48 :
        28 * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) ≤
          (24 + 12 * ((4 / 2 : ℕ) : ℝ)) * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ) := by
      gcongr
      norm_num
    linarith
  have hrhs_le :
      ((E.card : ℝ) ^ 4 / qr ^ 4) *
          (12 * qr ^ gammaExp 3 + 8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
            28 * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ)) ≤
        qr ^ 8 := by
    rw [hmain_eq]
    calc
      qr ^ 8 *
          (12 * qr ^ gammaExp 3 + 8 * qr ^ (3 + 2) / ((E.card : ℝ) ^ 2) +
            28 * qr ^ (((3 : ℝ) + 1) / 2) / (E.card : ℝ)) ≤
        qr ^ 8 * 1 := mul_le_mul_of_nonneg_left herr_le_one (by positivity)
      _ = qr ^ 8 := mul_one _
  have hlhs_gt : qr ^ 8 < (S.ncard : ℝ) - (E.card : ℝ) ^ 4 / qr ^ 4 := by
    rw [hmain_eq]
    have hq8_pos : 0 < qr ^ 8 := by positivity
    linarith
  exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le hlhs_gt (le_abs_self _))

end DisplayOmissions

end Papers.arxiv_2101_00748
