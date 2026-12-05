module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhul, Arne Winterhof, "Normality of
   the Thue-Morse function for finite fields along polynomial values", arXiv:2106.12218,
   https://arxiv.org/abs/2106.12218, DOI: https://doi.org/10.1007/s40993-022-00335-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12218.Defs

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Counterexamples for Compiled-Source Discrepancies

This module establishes compiling counterexamples on genuine mathematical objects satisfying every
standing assumption of Mehdi Makhul and Arne Winterhof, *"Normality of the Thue-Morse function for
finite fields along polynomial values"* (`arXiv:2106.12218`), witnessing three statement
discrepancies in the compiled source (`main.tex`).

## Main declarations

- `erratum_momo_counterexample`: counterexample over `GaloisField 2 3` ($\mathbb{F}_8$) showing
  that for a non-canonical additive character $\psi = \psi_0(\alpha \cdot -)$ ($\alpha \in
  \mathbb{F}_8 \setminus \mathbb{F}_2$), $f / g = \alpha^{-1}(1 + X)/X^2$ is not of the form
  $H^2 - H$ over $\overline{\mathbb{F}_8}$ yet violates the untwisted Moreno–Moreno bound
  (`\ref{th:momo}`).
- `exists_basis_dualBasisSum_eq_one`: constructs an ordered $\mathbb{F}_p$-basis $\mathcal{B}$ of
  any finite field $\mathbb{F}_q$ with $\delta = \sum \delta_i = 1$.
- `erratum_Xd_part1_counterexample_three`: counterexample at $p = 2, r = 8, q = 256, d = 3, s = 2$
  violating the unguarded bound of `\ref{Xd}` Part 1 (`64 > 32`).
- `erratum_Xd_r_normality_disproof`: shows that for every even $r = 2t \ge 2$, the bound and limit
  $\lim_{r \to \infty} |\mathcal{T}(\underline{c}, \mathcal{A}, X^3)| / 2^{r-2} = 1$ fail along
  even $r$ when $\delta = 1, \mathcal{A} = \{0, 1\}, \underline{c} = (0, 1)$.
- `erratum_Xd_part1_counterexample_seven`: counterexample at $p = 2, r = 14, q = 16384, d = 7$
  ($k = 1$ consecutive $(p-1)$-digit), $s = 4$, $\mathcal{A} = \mathbb{F}_4 \subset \mathbb{F}_q$
  violating the unguarded bound of `\ref{Xd}` Part 1 (`1024 > 768`).
- `erratum_arb_part3_counterexample`: counterexample at $p = 2, r = 1, q = 2, d = 1, s = d r = 1$
  over $\mathbb{F}_2$ showing `q ≥ s ≥ d * r` in `\ref{arb}` Part 3 requires strict `s > d * r`.

## Source correspondence

`main.tex` (`arXiv:2106.12218`):
- Section 2, Lemma `\ref{th:momo}` (lines 281–286): `erratum_momo_counterexample`.
- Section 1.3, Theorem `\ref{Xd}` Part 1 (lines 129–148) & lines 179–184:
  `erratum_Xd_part1_counterexample_three`, `erratum_Xd_r_normality_disproof`,
  `erratum_Xd_part1_counterexample_seven`.
- Section 1.3, Theorem `\ref{arb}` Part 3 (lines 232–236): `erratum_arb_part3_counterexample`.
-/

public section

open Polynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2106_12218

section SharedHelpers

private lemma algebra_zmod_eq {p : ℕ} {R : Type*} [CommSemiring R]
    (h₁ h₂ : Algebra (ZMod p) R) : h₁ = h₂ :=
  Algebra.algebra_ext h₁ h₂ fun r ↦
    DFunLike.congr_fun
      (Subsingleton.elim (@algebraMap (ZMod p) R _ _ h₁) (@algebraMap (ZMod p) R _ _ h₂)) r

private lemma trace_zmod_pow_char (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [CharP Fq p]
    [Algebra (ZMod p) Fq] (x : Fq) :
    Algebra.trace (ZMod p) Fq (x ^ p) = Algebra.trace (ZMod p) Fq x := by
  have halg : ZMod.algebra Fq p = ‹Algebra (ZMod p) Fq› := algebra_zmod_eq _ _
  have hchar : FiniteField.traceAddChar p Fq (x ^ p) = FiniteField.traceAddChar p Fq x :=
    FiniteField.traceAddChar_pow_char p x
  rw [FiniteField.traceAddChar_apply, FiniteField.traceAddChar_apply,
    ZMod.injective_stdAddChar.eq_iff, halg] at hchar
  exact hchar

private lemma galoisField_finrank (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Module.finrank (ZMod p) (GaloisField p r) = r := by
  let Fq := GaloisField p r
  have _ : Fintype Fq := Fintype.ofFinite Fq
  have hcard1 : Nat.card Fq = p ^ r := GaloisField.card p r (by omega)
  have hcard2 : Nat.card Fq = p ^ Module.finrank (ZMod p) Fq := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Fq), Nat.card_zmod]
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard2.symm.trans hcard1)

end SharedHelpers

section BasisConstruction

/-- For any finite field `Fq` of dimension `r ≥ 1` over `ZMod p`, there exists an ordered
`ZMod p`-basis `B` whose trace-dual basis sum `dualBasisSum B` equals `1`. -/
theorem exists_basis_dualBasisSum_eq_one {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {Fq : Type*} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    (hfin : Module.finrank (ZMod p) Fq = r) :
    ∃ B : Module.Basis (Fin r) (ZMod p) Fq, dualBasisSum B = 1 := by
  classical
  have _ : PerfectField (ZMod p) := PerfectField.ofFinite
  let T : Fq →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) Fq
  have hsurj : Function.Surjective T := Algebra.trace_surjective (ZMod p) Fq
  obtain ⟨b₀, hb₀⟩ := hsurj 1
  let K := LinearMap.ker T
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim_sum : Module.finrank (ZMod p) (LinearMap.range T) + Module.finrank (ZMod p) K =
      Module.finrank (ZMod p) Fq := T.finrank_range_add_finrank_ker
  have hdim_range : Module.finrank (ZMod p) (LinearMap.range T) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hdimK : Module.finrank (ZMod p) K = r - 1 := by omega
  let v : Module.Basis (Fin (r - 1)) (ZMod p) K :=
    (Module.finBasis (ZMod p) K).reindex (finCongr hdimK)
  let b : Fin r → Fq := fun i ↦
    if h : i.1 = 0 then b₀ else b₀ + (v ⟨i.1 - 1, by omega⟩ : Fq)
  have hTb : ∀ i : Fin r, T (b i) = 1 := fun i ↦ by
    dsimp only [b]
    split_ifs with hi
    · exact hb₀
    · rw [map_add, hb₀, LinearMap.mem_ker.mp (v ⟨i.1 - 1, by omega⟩).2, add_zero]
  have hli : LinearIndependent (ZMod p) b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcT := congrArg T hc
    rw [map_zero, map_sum] at hcT
    have hsum_c : ∑ i : Fin r, c i = 0 := by
      simpa only [LinearMap.map_smul, smul_eq_mul, hTb, mul_one] using hcT
    have hsplit : ∑ i : Fin r, c i • b i =
        (∑ i : Fin r, c i) • b₀ +
          ∑ i : Fin r, c i • (if h : i.1 = 0 then (0 : Fq) else (v ⟨i.1 - 1, by omega⟩ : Fq)) := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      split_ifs <;> simp [smul_add]
    rw [hsplit, hsum_c, zero_smul, zero_add] at hc
    have hc_tail : ∑ j : Fin (r - 1), c ⟨j.1 + 1, by omega⟩ • (v j : Fq) = 0 := by
      have hsub := Fin.sum_univ_succ (n := r - 1) (fun k : Fin ((r - 1) + 1) ↦
        c ⟨k.1, by omega⟩ • (if h : k.1 = 0 then (0 : Fq) else (v ⟨k.1 - 1, by omega⟩ : Fq)))
      have hre : ∑ i : Fin r, c i •
            (if h : i.1 = 0 then (0 : Fq) else (v ⟨i.1 - 1, by omega⟩ : Fq)) =
          ∑ k : Fin ((r - 1) + 1), c ⟨k.1, by omega⟩ •
            (if h : k.1 = 0 then (0 : Fq) else (v ⟨k.1 - 1, by omega⟩ : Fq)) := by
        refine Finset.sum_nbij' (fun i ↦ ⟨i.1, by omega⟩) (fun k ↦ ⟨k.1, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun i _ ↦ rfl
      rw [hre, hsub] at hc
      simpa using hc
    have hcoe : ((∑ j : Fin (r - 1), c ⟨j.1 + 1, by omega⟩ • v j : K) : Fq) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc_tail
    have hK0 : ∑ j : Fin (r - 1), c ⟨j.1 + 1, by omega⟩ • v j = 0 := Subtype.ext hcoe
    have hc_pos : ∀ j : Fin (r - 1), c ⟨j.1 + 1, by omega⟩ = 0 :=
      (Fintype.linearIndependent_iff.mp v.linearIndependent) _ hK0
    intro i
    by_cases hi0 : i.1 = 0
    · have h0 : c i = -∑ j : Fin (r - 1), c ⟨j.1 + 1, by omega⟩ := by
        have hsum_split : ∑ k : Fin r, c k =
            c i + ∑ j : Fin (r - 1), c ⟨j.1 + 1, by omega⟩ := by
          have hi_eq : i = ⟨0, hr⟩ := Fin.ext hi0
          rw [hi_eq]
          have hfin_eq := Fin.sum_univ_succ (n := r - 1) (fun k : Fin ((r - 1) + 1) ↦
            c ⟨k.1, by omega⟩)
          have hre : ∑ k : Fin r, c k = ∑ k : Fin ((r - 1) + 1), c ⟨k.1, by omega⟩ :=
            Finset.sum_nbij' (fun k ↦ ⟨k.1, by omega⟩) (fun k ↦ ⟨k.1, by omega⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun _ _ ↦ rfl
          rw [hre, hfin_eq]
          rfl
        rw [hsum_split] at hsum_c
        exact eq_neg_of_add_eq_zero_left hsum_c
      rw [h0]
      simp [hc_pos]
    · convert hc_pos ⟨i.1 - 1, by omega⟩ using 2
      exact Fin.ext (by simp; omega)
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let B : Module.Basis (Fin r) (ZMod p) Fq :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  refine ⟨B, ?_⟩
  have hrepr : ∀ i : Fin r, (dualBasis B).repr 1 i = 1 := fun i ↦ by
    rw [dualBasis_repr_apply, one_mul]
    have hBi : B i = b i := by
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hBi]
    exact hTb i
  conv_rhs => rw [← (dualBasis B).sum_repr 1]
  rw [dualBasisSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hrepr i, one_smul]

end BasisConstruction

section ErratumMorenoMoreno

private lemma traceAddChar_pow_two_sub_self {Fq : Type*} [Field Fq] [CharP Fq 2] (y : Fq) :
    FiniteField.traceAddChar 2 Fq (y ^ 2 - y) = 1 := by
  have hne : (FiniteField.traceAddChar 2 Fq y : ℂ) ≠ 0 := fun h0 ↦ by
    have hn := FiniteField.norm_traceAddChar 2 y
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    FiniteField.traceAddChar_pow_char, mul_inv_cancel₀ hne]

/-- Counterexample to the untwisted Moreno–Moreno rational character-sum estimate over
$\mathbb{F}_8 = \mathrm{GaloisField}\; 2\; 3$: taking $\alpha \in \mathbb{F}_8 \setminus
\mathbb{F}_2$, $\psi = \psi_0(\alpha \cdot -)$, $f = \alpha^{-1}(1 + X)$, and $g = X^2$, the
rational function $f / g$ is not of the form $H^2 - H$ over $\overline{\mathbb{F}_8}$, yet the
untwisted exponential sum equals $7 > \sqrt{8} + 1$. -/
theorem erratum_momo_counterexample :
    let Fq := GaloisField 2 3
    let _ : Fintype Fq := Fintype.ofFinite Fq
    let _ : DecidableEq Fq := Classical.decEq Fq
    ∃ (ψ : AddChar Fq ℂ) (f g : Fq[X]),
      ψ ≠ 1 ∧ g ≠ 0 ∧ f.natDegree ≤ g.natDegree ∧
      (¬ ∃ H : RatFunc (AlgebraicClosure Fq),
        RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
          (algebraMap _ (RatFunc Fq) f / algebraMap _ (RatFunc Fq) g) = H ^ 2 - H) ∧
      ((g.natDegree : ℝ) + ((g.rootSet (AlgebraicClosure Fq)).ncard : ℝ) - 2) *
          Real.sqrt (Fintype.card Fq) + 1 <
        ‖∑ x ∈ (Finset.univ : Finset Fq).filter (fun ξ : Fq ↦ g.eval ξ ≠ 0),
          (ψ (f.eval x / g.eval x) : ℂ)‖ := by
  classical
  intro Fq _ _
  have hcard : Fintype.card Fq = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  obtain ⟨α, hα0, hα1⟩ : ∃ α : Fq, α ≠ 0 ∧ α ≠ 1 := by
    by_contra! hall
    have hsub : (Finset.univ : Finset Fq) ⊆ {0, 1} := fun x _ ↦ by
      by_cases hx0 : x = 0 <;> simp [hx0, hall]
    have h2 : Fintype.card Fq ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  let ψ : AddChar Fq ℂ := (FiniteField.traceAddChar 2 Fq).mulShift α
  let f : Fq[X] := Polynomial.C α⁻¹ * (1 + Polynomial.X)
  let g : Fq[X] := Polynomial.X ^ 2
  have hψ : ψ ≠ 1 := (ExponentialSum.mulShift_traceAddChar_eq_one_iff 2 α).ne.mpr hα0
  have hg : g ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hf_deg : f.natDegree ≤ g.natDegree := by
    have hf_le : f.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (by simp))
    exact hf_le.trans (by simp [g])
  have hnot_H : ¬ ∃ H : RatFunc (AlgebraicClosure Fq),
      RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
        (algebraMap Fq[X] (RatFunc Fq) f / algebraMap Fq[X] (RatFunc Fq) g) = H ^ 2 - H := by
    rintro ⟨H, hH⟩
    let L := AlgebraicClosure Fq
    let φ := algebraMap Fq L
    rw [RatFunc.liftFieldHom_div_eq_pow_sub_iff φ (by decide) hg] at hH
    set u := H.num
    set v := H.denom
    have hf_map : f.map φ = Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) := by simp [f]
    have hg_map : g.map φ = Polynomial.X ^ 2 := by simp [g]
    rw [hf_map, hg_map] at hH
    have hX_dvd_v : Polynomial.X ∣ v := by
      have hX2_dvd : Polynomial.X ^ 2 ∣ Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v ^ 2 :=
        ⟨u ^ 2 - u * v ^ (2 - 1), by rw [hH, mul_comm]⟩
      by_contra hXv
      have hX_dvd_sq : Polynomial.X ∣ Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v ^ 2 :=
        (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hX2_dvd
      rcases Polynomial.irreducible_X.prime.dvd_mul.mp hX_dvd_sq with hl | hr
      · have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hl
          (Polynomial.eval_X (x := (0 : L)))
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X, add_zero, mul_one] at hev
        exact hα0 ((map_eq_zero_iff φ φ.injective).mp
          (inv_eq_zero.mp (by simpa [map_inv₀] using hev)))
      · exact hXv (Polynomial.irreducible_X.prime.dvd_of_dvd_pow hr)
    obtain ⟨v₁, hv₁⟩ := hX_dvd_v
    have hcancel : Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v₁ ^ 2 =
        u ^ 2 - u * (Polynomial.X * v₁) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := L)))
      calc Polynomial.X ^ 2 * (Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v₁ ^ 2)
          = Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * (Polynomial.X * v₁) ^ 2 := by ring
        _ = (u ^ 2 - u * (Polynomial.X * v₁) ^ (2 - 1)) * Polynomial.X ^ 2 := hv₁ ▸ hH
        _ = Polynomial.X ^ 2 * (u ^ 2 - u * (Polynomial.X * v₁)) := by simp; ring
    have hchar_L : CharP L 2 := charP_of_injective_algebraMap φ.injective 2
    have hsq_coeff1 : ∀ P : L[X], (P ^ 2).coeff 1 = 0 := fun P ↦ by
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h2 : (2 : L) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff L 2 2).mpr dvd_rfl
      simp only [Nat.sub_zero, Nat.sub_self]
      calc P.coeff 0 * P.coeff 1 + P.coeff 1 * P.coeff 0
          = (2 : L) * (P.coeff 0 * P.coeff 1) := by ring
        _ = 0 := by rw [h2, zero_mul]
    have hcancel_rw : Polynomial.C (φ α⁻¹) * (v₁ ^ 2 + v₁ ^ 2 * Polynomial.X) =
        u ^ 2 - u * v₁ * Polynomial.X := by
      calc Polynomial.C (φ α⁻¹) * (v₁ ^ 2 + v₁ ^ 2 * Polynomial.X)
          = Polynomial.C (φ α⁻¹) * (1 + Polynomial.X) * v₁ ^ 2 := by ring
        _ = u ^ 2 - u * (Polynomial.X * v₁) := hcancel
        _ = u ^ 2 - u * v₁ * Polynomial.X := by ring
    have hsq0 : ∀ P : L[X], (P ^ 2).coeff 0 = (P.coeff 0) ^ 2 := fun P ↦ by
      rw [sq, Polynomial.mul_coeff_zero, sq]
    have hmul0 : (u * v₁).coeff 0 = u.coeff 0 * v₁.coeff 0 := Polynomial.mul_coeff_zero u v₁
    have hc0 := congrArg (fun P : L[X] ↦ P.coeff 0) hcancel_rw
    have hc1 := congrArg (fun P : L[X] ↦ P.coeff 1) hcancel_rw
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_sub, hsq0, add_zero, zero_add, sub_zero, Polynomial.coeff_mul_X,
      hsq_coeff1, zero_sub, hmul0] at hc0 hc1
    have hneg_eq : ∀ z : L, -z = z := fun z ↦ by
      have h2 := (CharP.cast_eq_zero_iff L 2 2).mpr dvd_rfl
      have h2z : z + z = 0 := by rw [← two_mul, show (2 : L) = 0 by exact_mod_cast h2, zero_mul]
      exact (eq_neg_of_add_eq_zero_right h2z).symm
    rw [hneg_eq] at hc1
    have hu0_ne : u.coeff 0 ≠ 0 := fun hu0 ↦ Polynomial.irreducible_X.not_isUnit <|
      H.isCoprime_num_denom.isUnit_of_dvd' (Polynomial.X_dvd_iff.mpr hu0)
        (show Polynomial.X ∣ v from hv₁ ▸ dvd_mul_right _ _)
    have hu_eq_v₁ : u.coeff 0 = v₁.coeff 0 := mul_left_cancel₀ hu0_ne <| by
      calc u.coeff 0 * u.coeff 0 = (u.coeff 0) ^ 2 := (sq _).symm
        _ = φ α⁻¹ * (v₁.coeff 0) ^ 2 := hc0.symm
        _ = u.coeff 0 * v₁.coeff 0 := hc1
    have hφ1 : φ α⁻¹ = 1 := mul_right_cancel₀ (pow_ne_zero 2 (hu_eq_v₁ ▸ hu0_ne))
      (by rw [hc0, hu_eq_v₁, one_mul])
    exact hα1 (by simpa using congrArg Inv.inv (φ.injective (by simpa using hφ1)))
  refine ⟨ψ, f, g, hψ, hg, hf_deg, hnot_H, ?_⟩
  have hsum : ∑ x ∈ (Finset.univ : Finset Fq).filter (fun ξ : Fq ↦ g.eval ξ ≠ 0),
        (ψ (f.eval x / g.eval x) : ℂ) = 7 := by
    rw [show (Finset.univ : Finset Fq).filter (fun ξ : Fq ↦ g.eval ξ ≠ 0) =
        Finset.univ.erase (0 : Fq) by ext ξ; simp [g]]
    have hterm : ∀ ξ ∈ Finset.univ.erase (0 : Fq), (ψ (f.eval ξ / g.eval ξ) : ℂ) = 1 :=
      fun ξ hξ ↦ by
        have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
        have h2z : ξ⁻¹ + ξ⁻¹ = 0 := by
          have h2 := (CharP.cast_eq_zero_iff Fq 2 2).mpr dvd_rfl
          rw [← two_mul, show (2 : Fq) = 0 by exact_mod_cast h2, zero_mul]
        have harg : α * (f.eval ξ / g.eval ξ) = (ξ⁻¹) ^ 2 - ξ⁻¹ := by
          have hmul_eq : α * (f.eval ξ / g.eval ξ) = (ξ⁻¹) ^ 2 + ξ⁻¹ := by
            simp only [f, g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
              Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
            field_simp [hα0, hξ0]
          rw [hmul_eq, sub_eq_add_neg]
          congr 1
          exact eq_neg_of_add_eq_zero_right h2z
        change (FiniteField.traceAddChar 2 Fq (α * (f.eval ξ / g.eval ξ)) : ℂ) = 1
        rw [harg, traceAddChar_pow_two_sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]
    norm_num
  have hg_roots : (g.rootSet (AlgebraicClosure Fq)).ncard = 1 := by
    have hset : g.rootSet (AlgebraicClosure Fq) = {0} := by
      ext a
      rw [Polynomial.mem_rootSet_of_ne hg]
      simp [g]
    rw [hset, Set.ncard_singleton]
  rw [hsum, show g.natDegree = 2 from Polynomial.natDegree_X_pow 2, hg_roots, hcard]
  norm_num
  have hlt : Real.sqrt 8 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end ErratumMorenoMoreno

section ErratumMonomialsPart1

private lemma sum_thueMorse_cube_pair_even {r : ℕ} (hr : 1 ≤ r) (heven : Even r) :
    let Fq := GaloisField 2 r
    let _ : Fintype Fq := Fintype.ofFinite Fq
    ∃ (B : Module.Basis (Fin r) (ZMod 2) Fq) (α : Fin 2 → Fq) (c : Fin 2 → ZMod 2),
      Function.Injective α ∧ patternSet B (X ^ 3) α c = ∅ := by
  classical
  intro Fq _
  obtain ⟨B, hB⟩ := exists_basis_dualBasisSum_eq_one (p := 2) (r := r) hr
    (galoisField_finrank 2 r hr)
  let α : Fin 2 → Fq := ![0, 1]
  have hα : Function.Injective α := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [α] at h ⊢
  let c : Fin 2 → ZMod 2 := ![0, 1]
  refine ⟨B, α, c, hα, Finset.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ ?_⟩
  have h0 := (mem_patternSet B (X ^ 3) α c ξ).mp hξ 0
  have h1 := (mem_patternSet B (X ^ 3) α c ξ).mp hξ 1
  simp only [α, c, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, Polynomial.eval_pow,
    Polynomial.eval_X, thueMorse_eq_trace_dualBasisSum, hB, one_mul] at h0 h1
  have hcube : (ξ + 1) ^ 3 = ξ ^ 3 + ξ ^ 2 + ξ + 1 := by
    have h2 : (2 : Fq) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff Fq 2 2).mpr dvd_rfl
    have h3 : (3 : Fq) = 1 := by
      calc (3 : Fq) = 2 + 1 := by norm_num
        _ = 1 := by rw [h2, zero_add]
    calc (ξ + 1) ^ 3 = ξ ^ 3 + 3 * ξ ^ 2 + 3 * ξ + 1 := by ring
      _ = ξ ^ 3 + 1 * ξ ^ 2 + 1 * ξ + 1 := by rw [h3]
      _ = ξ ^ 3 + ξ ^ 2 + ξ + 1 := by ring
  rw [hcube, map_add, map_add, map_add, trace_zmod_pow_char 2 ξ] at h1
  have htr1 : Algebra.trace (ZMod 2) Fq 1 = 0 := by
    rw [← map_one (algebraMap (ZMod 2) Fq), Algebra.trace_algebraMap_of_basis B, Fintype.card_fin]
    obtain ⟨t, ht⟩ := heven
    have hr_cast : (r : ZMod 2) = 0 := by
      rw [ht, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    simpa [nsmul_eq_mul] using hr_cast
  have h2z : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by
    rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rw [htr1, add_zero, add_assoc, h2z, add_zero, h0] at h1
  exact zero_ne_one h1

/-- Counterexample to the unguarded monomial pattern-set bound at $p = 2, r = 8, q = 256,
d = 3 = 1 + 1\cdot 2, s = 2$: taking $\delta = 1$, $\mathcal{A} = \{0, 1\}$, and
$\underline{c} = (0, 1)$, we have $\mathcal{T}(\underline{c}, \mathcal{A}, X^3) = \emptyset$ and
$|0 - 2^{8-2}| = 64 > (3 - 1)\sqrt{256} = 32$. -/
theorem erratum_Xd_part1_counterexample_three :
    let Fq := GaloisField 2 8
    let _ : Fintype Fq := Fintype.ofFinite Fq
    ∃ (B : Module.Basis (Fin 8) (ZMod 2) Fq) (α : Fin 2 → Fq) (c : Fin 2 → ZMod 2),
      Function.Injective α ∧ (patternSet B (X ^ 3) α c).card = 0 ∧
      ((3 : ℝ) - 1) * Real.sqrt (Fintype.card Fq) <
        |(patternSet B (X ^ 3) α c).card - (2 : ℝ) ^ ((8 : ℤ) - (2 : ℤ))| := by
  intro Fq _
  obtain ⟨B, α, c, hα, hempty⟩ := sum_thueMorse_cube_pair_even (r := 8) (by decide) ⟨4, rfl⟩
  refine ⟨B, α, c, hα, by simp [hempty], ?_⟩
  have hcard : Fintype.card Fq = 256 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
    norm_num
  have hsqrt : Real.sqrt 256 = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hempty, Finset.card_empty, hcard]
  norm_num [hsqrt]

/-- Disproof of the unguarded $r$-normality limit remark for `f_3(X) = X^3` over $\mathbb{F}_{2^r}$
at $p = 2, s = 2$: along every even $r = 2t \ge 2$, choosing $\delta = 1$, $\mathcal{A} = \{0, 1\}$,
and $\underline{c} = (0, 1)$ gives $|\mathcal{T}(\underline{c}, \mathcal{A}, X^3)| / 2^{r-2} = 0$,
preventing convergence to $1$ as $r \to \infty$. -/
theorem erratum_Xd_r_normality_disproof :
    ∀ t : ℕ, 1 ≤ t →
      let Fq := GaloisField 2 (2 * t)
      let _ : Fintype Fq := Fintype.ofFinite Fq
      ∃ (B : Module.Basis (Fin (2 * t)) (ZMod 2) Fq) (α : Fin 2 → Fq) (c : Fin 2 → ZMod 2),
        Function.Injective α ∧
        ((patternSet B (X ^ 3) α c).card : ℝ) / (2 : ℝ) ^ (((2 * t : ℕ) : ℤ) - (2 : ℤ)) = 0 := by
  intro t ht Fq _
  obtain ⟨B, α, c, hα, hempty⟩ :=
    sum_thueMorse_cube_pair_even (r := 2 * t) (by omega) ⟨t, by ring⟩
  refine ⟨B, α, c, hα, ?_⟩
  simp [hempty]

/-- Counterexample with $k = 1 > 0$ consecutive $(p-1)$-digits to the unguarded monomial
pattern-set bound at $p = 2, r = 14, q = 16384, d = 7 = 1 + 1\cdot 2 + 1\cdot 4, s = 4$: taking
$\delta = 1$ and $\mathcal{A} = \mathbb{F}_4 \subset \mathbb{F}_{2^{14}}$ gives
$\sum_{\alpha \in \mathbb{F}_4} T((\xi + \alpha)^7) = 0$ identically, so
$\mathcal{T}((0, 0, 0, 1), \mathbb{F}_4, X^7) = \emptyset$ and $|0 - 2^{10}| = 1024 > 768$. -/
theorem erratum_Xd_part1_counterexample_seven :
    let Fq := GaloisField 2 14
    let _ : Fintype Fq := Fintype.ofFinite Fq
    ∃ (B : Module.Basis (Fin 14) (ZMod 2) Fq) (α : Fin 4 → Fq) (c : Fin 4 → ZMod 2),
      Function.Injective α ∧ (patternSet B (X ^ 7) α c).card = 0 ∧
      ((7 : ℝ) - 1) * Real.sqrt (Fintype.card Fq) <
        |(patternSet B (X ^ 7) α c).card - (2 : ℝ) ^ ((14 : ℤ) - (4 : ℤ))| := by
  classical
  intro Fq _
  obtain ⟨B, hB⟩ := exists_basis_dualBasisSum_eq_one (p := 2) (r := 14) (by decide)
    (galoisField_finrank 2 14 (by decide))
  have hcard : Fintype.card Fq = 2 ^ 14 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 14 (by decide)]
  have hcard_units : 3 ∣ Fintype.card Fqˣ := by
    rw [Fintype.card_units, hcard]
    decide
  obtain ⟨ωu, hω_ord⟩ := exists_prime_orderOf_dvd_card 3 hcard_units
  let ω : Fq := (ωu : Fq)
  have hω3 : ω ^ 3 = 1 := by
    have hu : ωu ^ 3 = 1 := hω_ord ▸ pow_orderOf_eq_one ωu
    simpa [ω, ← Units.val_pow_eq_pow_val] using congrArg Units.val hu
  have hω1 : ω ≠ 1 := fun h ↦ by
    have hu : ωu = 1 := Units.ext h
    rw [hu, orderOf_one] at hω_ord
    omega
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h ↦ by
    have hu : ωu ^ 2 = 1 := Units.ext (by simpa [ω] using h)
    have hdvd : 3 ∣ 2 := hω_ord ▸ orderOf_dvd_of_pow_eq_one hu
    omega
  have hω2_ne_ω : ω ^ 2 ≠ ω := fun h ↦
    hω1 (mul_left_cancel₀ (Units.ne_zero ωu) (show ω * ω = ω * 1 by simpa [sq, mul_one] using h))
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hmul : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
    rw [hω3, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω1)
  let α : Fin 4 → Fq := fun k ↦ match k.1 with
    | 0 => 0
    | 1 => 1
    | 2 => ω
    | _ => ω ^ 2
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [α] at hij
    · rfl
    · exact absurd hij.symm one_ne_zero
    · exact absurd hij.symm (Units.ne_zero ωu)
    · exact absurd hij.symm (pow_ne_zero 2 (Units.ne_zero ωu))
    · exact absurd hij one_ne_zero
    · rfl
    · exact absurd hij.symm hω1
    · exact absurd hij.symm hω2_ne1
    · exact absurd hij (Units.ne_zero ωu)
    · exact absurd hij hω1
    · rfl
    · exact absurd hij.symm hω2_ne_ω
    · exact absurd hij (pow_ne_zero 2 (Units.ne_zero ωu))
    · exact absurd hij hω2_ne1
    · exact absurd hij hω2_ne_ω
    · rfl
  have h2z : ∀ z : Fq, z + z = 0 := fun z ↦ by
    have h2 : (2 : Fq) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff Fq 2 2).mpr dvd_rfl
    rw [← two_mul, h2, zero_mul]
  have h4z : ∀ z : Fq, z + z + z + z = 0 := fun z ↦ by
    calc z + z + z + z = (z + z) + (z + z) := by ring
      _ = 0 + 0 := by rw [h2z, h2z]
      _ = 0 := zero_add 0
  have hpow_sum : ∀ ξ : Fq, ∑ i : Fin 4, (ξ + α i) ^ 7 = ξ ^ 4 + ξ := fun ξ ↦ by
    have h7 : ∀ x y : Fq, (x + y) ^ 7 =
        x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 +
          x ^ 3 * y ^ 4 + x ^ 2 * y ^ 5 + x * y ^ 6 + y ^ 7 := fun x y ↦ by
      have hbin : (x + y) ^ 7 =
          x ^ 7 + 7 * x ^ 6 * y + 21 * x ^ 5 * y ^ 2 + 35 * x ^ 4 * y ^ 3 +
            35 * x ^ 3 * y ^ 4 + 21 * x ^ 2 * y ^ 5 + 7 * x * y ^ 6 + y ^ 7 := by ring
      have h2 : (2 : Fq) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff Fq 2 2).mpr dvd_rfl
      have h7_1 : (7 : Fq) = 1 := by
        calc (7 : Fq) = 2 * 3 + 1 := by norm_num
          _ = 1 := by rw [h2, zero_mul, zero_add]
      have h21_1 : (21 : Fq) = 1 := by
        calc (21 : Fq) = 2 * 10 + 1 := by norm_num
          _ = 1 := by rw [h2, zero_mul, zero_add]
      have h35_1 : (35 : Fq) = 1 := by
        calc (35 : Fq) = 2 * 17 + 1 := by norm_num
          _ = 1 := by rw [h2, zero_mul, zero_add]
      rw [hbin, h7_1, h21_1, h35_1]
      ring
    have hα0 : α 0 = 0 := rfl
    have hα1 : α 1 = 1 := rfl
    have hα2 : α 2 = ω := rfl
    have hα3 : α 3 = ω ^ 2 := rfl
    rw [Fin.sum_univ_four, hα0, hα1, hα2, hα3, add_zero, h7, h7, h7]
    have hω4 : ω ^ 4 = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
    have hω5 : ω ^ 5 = ω ^ 2 := by calc ω ^ 5 = ω ^ 3 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hω3, one_mul]
    have hω6 : ω ^ 6 = 1 := by calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
    have hω7 : ω ^ 7 = ω := by calc ω ^ 7 = ω ^ 6 * ω := by ring
      _ = ω := by rw [hω6, one_mul]
    have hω10 : (ω ^ 2) ^ 5 = ω := by calc (ω ^ 2) ^ 5 = (ω ^ 3) ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_pow, one_mul]
    have hω12 : (ω ^ 2) ^ 6 = 1 := by calc (ω ^ 2) ^ 6 = (ω ^ 3) ^ 4 := by ring
      _ = 1 := by rw [hω3, one_pow]
    have hω14 : (ω ^ 2) ^ 7 = ω ^ 2 := by calc (ω ^ 2) ^ 7 = (ω ^ 3) ^ 4 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hω3, one_pow, one_mul]
    have hω_sq_pow3 : (ω ^ 2) ^ 3 = 1 := by calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
    have hω_sq_pow4 : (ω ^ 2) ^ 4 = ω ^ 2 := by calc (ω ^ 2) ^ 4 = (ω ^ 3) ^ 2 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hω3, one_pow, one_mul]
    have hω_sum1 : 1 + ω + ω ^ 2 = 0 := by linear_combination hω_quad
    have h3z : (1 : Fq) + 1 + 1 = 1 := by
      calc (1 : Fq) + 1 + 1 = (1 + 1) + 1 := rfl
        _ = 0 + 1 := by rw [h2z]
        _ = 1 := zero_add 1
    calc ξ ^ 7 +
          (ξ ^ 7 + ξ ^ 6 * 1 + ξ ^ 5 * 1 ^ 2 + ξ ^ 4 * 1 ^ 3 +
            ξ ^ 3 * 1 ^ 4 + ξ ^ 2 * 1 ^ 5 + ξ * 1 ^ 6 + 1 ^ 7) +
          (ξ ^ 7 + ξ ^ 6 * ω + ξ ^ 5 * ω ^ 2 + ξ ^ 4 * ω ^ 3 +
            ξ ^ 3 * ω ^ 4 + ξ ^ 2 * ω ^ 5 + ξ * ω ^ 6 + ω ^ 7) +
          (ξ ^ 7 + ξ ^ 6 * ω ^ 2 + ξ ^ 5 * (ω ^ 2) ^ 2 + ξ ^ 4 * (ω ^ 2) ^ 3 +
            ξ ^ 3 * (ω ^ 2) ^ 4 + ξ ^ 2 * (ω ^ 2) ^ 5 + ξ * (ω ^ 2) ^ 6 + (ω ^ 2) ^ 7)
        = (ξ ^ 7 + ξ ^ 7 + ξ ^ 7 + ξ ^ 7) + ξ ^ 6 * (1 + ω + ω ^ 2) +
            ξ ^ 5 * (1 + ω ^ 2 + ω) + ξ ^ 4 * (1 + 1 + 1) + ξ ^ 3 * (1 + ω + ω ^ 2) +
            ξ ^ 2 * (1 + ω ^ 2 + ω) + ξ * (1 + 1 + 1) + (1 + ω + ω ^ 2) := by
          rw [hω3, hω4, hω5, hω6, hω7, show (ω ^ 2) ^ 2 = ω ^ 4 from by ring, hω4,
            hω_sq_pow3, hω_sq_pow4, hω10, hω12, hω14]
          ring
      _ = 0 + ξ ^ 6 * 0 + ξ ^ 5 * 0 + ξ ^ 4 * 1 + ξ ^ 3 * 0 + ξ ^ 2 * 0 + ξ * 1 + 0 := by
          rw [h4z, hω_sum1, show (1 : Fq) + ω ^ 2 + ω = 0 from by linear_combination hω_sum1, h3z]
      _ = ξ ^ 4 + ξ := by ring
  let c : Fin 4 → ZMod 2 := ![0, 0, 0, 1]
  have hempty : patternSet B (X ^ 7) α c = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ ?_
    have hmem := (mem_patternSet B (X ^ 7) α c ξ).mp hξ
    have hsumT : ∑ i : Fin 4, thueMorse B ((X ^ 7 : Fq[X]).eval (ξ + α i)) = 0 := by
      rw [← thueMorse_sum]
      simp only [Polynomial.eval_pow, Polynomial.eval_X, hpow_sum,
        thueMorse_eq_trace_dualBasisSum, hB, one_mul, map_add]
      have h4 : ξ ^ 4 = ((ξ ^ 2) ^ 2) := by ring
      rw [h4, trace_zmod_pow_char 2 (ξ ^ 2), trace_zmod_pow_char 2 ξ]
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    have hsumC : ∑ i : Fin 4, thueMorse B ((X ^ 7 : Fq[X]).eval (ξ + α i)) = 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hmem i]
      decide
    rw [hsumT] at hsumC
    exact zero_ne_one hsumC
  refine ⟨B, α, c, hα, by simp [hempty], ?_⟩
  have hsqrt : Real.sqrt 16384 = 128 := by
    rw [show (16384 : ℝ) = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hempty, Finset.card_empty, hcard]
  norm_num [hsqrt]

end ErratumMonomialsPart1

section ErratumArbitraryPolysPart3

/-- Counterexample to the non-strict inequality `q ≥ s ≥ d * r` for arbitrary polynomials: taking
$p = 2, r = 1, q = 2$ ($\mathbb{F}_2$), $f(X) = X$ ($d = 1$), $s = d r = 1$, and
$\mathcal{A} = \{0\}$, every pattern $\underline{c} \in \mathbb{F}_2^1$ is attained at
$\xi = c_1$. -/
theorem erratum_arb_part3_counterexample :
    let Fq := ZMod 2
    let B : Module.Basis (Fin 1) (ZMod 2) Fq := Module.Basis.singleton (Fin 1) (ZMod 2)
    let f : Fq[X] := Polynomial.X
    let α : Fin 1 → Fq := ![0]
    1 ≤ f.natDegree ∧ f.natDegree < Fintype.card Fq ∧
      Nat.Coprime f.natDegree (Fintype.card Fq) ∧
      1 ≤ 1 ∧ 1 ≤ Fintype.card Fq ∧ f.natDegree * 1 ≤ 1 ∧ Function.Injective α ∧
      ∀ c : Fin 1 → ZMod 2, (patternSet B f α c).Nonempty := by
  intro Fq B f α
  have hdeg : f.natDegree = 1 := Polynomial.natDegree_X
  have hcard : Fintype.card Fq = 2 := ZMod.card 2
  refine ⟨by omega, by omega, by rw [hdeg, hcard]; decide, le_rfl, by omega, by omega,
    fun i j _ ↦ Subsingleton.elim i j, fun c ↦ ?_⟩
  refine ⟨c 0, (mem_patternSet B f α c (c 0)).mpr fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0, Polynomial.eval_X, show α 0 = 0 from rfl, add_zero, thueMorse_def,
    Fin.sum_univ_one]
  exact Module.Basis.singleton_repr (Fin 1) (ZMod 2) (c 0) 0

end ErratumArbitraryPolysPart3

end Papers.arxiv_2106_12218
