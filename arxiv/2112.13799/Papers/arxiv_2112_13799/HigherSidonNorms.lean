module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.HigherSidonCesaro

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Order Sidon Sets and $L^{2j}$ Norm Equality for All Exact Minorants

Formalizes the Section 5 characterization of functions $G \in L^{2j}$ with nonnegative Fourier
coefficients that have the same $L^{2j}$ norm as every exact minorant $k$
(John J. F. Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"*,
`arXiv:2112.13799`, 2021-12-24):

* `forall_isExactMajorant_eLpNorm_eq_iff_isAddSidonOfOrder`: for $1 \le j$, $G \in L^{2j}$, and
  $\hat G \ge 0$, every exact minorant $k$ of $G$ satisfies $\|k\|_{2j} = \|G\|_{2j}$ if and only
  if $\mathrm{supp}\,\hat G$ is a $B_j$ set (`Set.IsAddSidonOfOrder · j 1`).
* `isAddSidonOfOrder_range_of_lacunary` and `exists_lacunary_isAddSidonOfOrder`: strongly lacunary
  sequences of positive integers ($\lambda_{i+1} > (1 + \varepsilon)\lambda_i$,
  $j \le 1 + \varepsilon$) produce $B_j$ sets in $\mathbb{Z}$.

## Source correspondence

* Section 5 (`\eqref{eq:Order j}`, `\eqref{PowerProduct}`, L3755–3920)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section HigherSidonNorms

private lemma exp_nat_mul_I (θ : ℝ) (c : ℕ) :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ c = Complex.exp (((c : ℝ) * θ : ℝ) * Complex.I) := by
  induction c with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private lemma norm_exp_I_add_exp_I_lt_two {α β : ℝ} (hne : α ≠ β) (hdiff : |α - β| < Real.pi) :
    ‖Complex.exp ((α : ℂ) * Complex.I) + Complex.exp ((β : ℂ) * Complex.I)‖ < 2 := by
  let z₁ := Complex.exp ((α : ℂ) * Complex.I)
  let z₂ := Complex.exp ((β : ℂ) * Complex.I)
  have hz₁_re : z₁.re = Real.cos α := by simp [z₁, Complex.exp_re]
  have hz₁_im : z₁.im = Real.sin α := by simp [z₁, Complex.exp_im]
  have hz₂_re : z₂.re = Real.cos β := by simp [z₂, Complex.exp_re]
  have hz₂_im : z₂.im = Real.sin β := by simp [z₂, Complex.exp_im]
  have hcos_lt : Real.cos (α - β) < 1 := by
    rw [← Real.cos_abs (α - β), ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨abs_nonneg _, hdiff.le⟩
      (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hsq : ‖z₁ + z₂‖ ^ 2 = 2 + 2 * Real.cos (α - β) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      hz₁_re, hz₂_re, hz₁_im, hz₂_im]
    have h1 := Real.cos_sq_add_sin_sq α
    have h2 := Real.cos_sq_add_sin_sq β
    rw [Real.cos_sub]
    linarith
  have hsq_lt : ‖z₁ + z₂‖ ^ 2 < (2 : ℝ) ^ 2 := by linarith
  nlinarith [norm_nonneg (z₁ + z₂)]

private lemma list_ofFn_get_eq {α : Type*} (l : List α) {k : ℕ} (hk : l.length = k) :
    List.ofFn (fun i : Fin k ↦ l.get (i.cast hk.symm)) = l := by
  refine List.ext_get (by simp [hk]) fun i h₁ h₂ ↦ ?_
  simp

private lemma prod_perturb_eq {j : ℕ} (d₁ d₂ : ℤ → ℂ) (m₀ : ℤ) (ζ : ℂ)
    (hd : ∀ m : ℤ, d₁ m = if m = m₀ then ζ * d₂ m₀ else d₂ m) (a : Fin j → ℤ) :
    (∏ i : Fin j, d₁ (a i)) =
      ζ ^ (Finset.univ.filter fun i : Fin j ↦ a i = m₀).card * ∏ i : Fin j, d₂ (a i) := by
  classical
  have hterm : (∏ i : Fin j, d₁ (a i)) =
      ∏ i : Fin j, (if a i = m₀ then ζ else 1) * d₂ (a i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [hd (a i)]
      split_ifs with h
      · rw [h]
      · rw [one_mul]
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]

/-- A function $G \in L^{2j}$ ($1 \le j$) with nonnegative Fourier coefficients has the same
$L^{2j}$ norm as all its exact minorants $k$ if and only if $\mathrm{supp}\,\hat G$ is a
$B_j$ set (Sidon set of order $j$). -/
theorem forall_isExactMajorant_eLpNorm_eq_iff_isAddSidonOfOrder {T : ℝ} [Fact (0 < T)]
    {j : ℕ} (hj : 1 ≤ j) {G : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G) :
    (∀ k : AddCircle T → ℂ, IsExactMajorant k G →
      eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle =
        eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) ↔
      Set.IsAddSidonOfOrder (Function.support (fourierCoeff G)) j 1 := by
  classical
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (by omega : 2 ≤ 2 * j))
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := one_le_two.trans h2_le
  have hG_int : Integrable G AddCircle.haarAddCircle := hG.integrable h2j1
  have hGj_mem : MemLp (G ^ j) 2 AddCircle.haarAddCircle :=
    memLp_pow_two_of_memLp_two_mul hj le_rfl hG
  constructor
  · intro hall
    by_contra hnot
    rw [Set.isAddSidonOfOrder_iff] at hnot
    push Not at hnot
    obtain ⟨p, F, hF, hcard_gt⟩ := hnot
    have hcard_two : ∃ m₁ ∈ F, ∃ m₂ ∈ F, m₁ ≠ m₂ := by
      by_contra h1
      push Not at h1
      exact absurd (Finset.card_le_one.mpr h1) (by omega)
    obtain ⟨m₁, hm₁F, m₂, hm₂F, hm_ne⟩ := hcard_two
    have hm₁ := hF m₁ hm₁F
    have hm₂ := hF m₂ hm₂F
    let α₁ := Multiset.toFinsupp (m₁ : Multiset ℤ)
    let α₂ := Multiset.toFinsupp (m₂ : Multiset ℤ)
    have hα_ne : α₁ ≠ α₂ := fun heq ↦ hm_ne (Sym.coe_injective (Multiset.toFinsupp.injective heq))
    have hex_m₀ : ∃ m₀ : ℤ, α₁ m₀ ≠ α₂ m₀ := by
      by_contra hall_eq
      push Not at hall_eq
      exact hα_ne (Finsupp.ext hall_eq)
    obtain ⟨m₀, hm₀⟩ := hex_m₀
    let c₁ : ℕ := α₁ m₀
    let c₂ : ℕ := α₂ m₀
    have hc₁_le : c₁ ≤ j := by
      change (m₁ : Multiset ℤ).count m₀ ≤ j
      calc (m₁ : Multiset ℤ).count m₀ ≤ (m₁ : Multiset ℤ).card := Multiset.count_le_card _ _
        _ = j := m₁.2
    have hc₂_le : c₂ ≤ j := by
      change (m₂ : Multiset ℤ).count m₀ ≤ j
      calc (m₂ : Multiset ℤ).count m₀ ≤ (m₂ : Multiset ℤ).card := Multiset.count_le_card _ _
        _ = j := m₂.2
    have hm₀_mem : m₀ ∈ Function.support (fourierCoeff G) := by
      by_cases hc1 : c₁ = 0
      · have hc2 : c₂ ≠ 0 := fun h ↦ hm₀ (hc1.trans h.symm)
        exact hm₂.1 m₀ (Sym.mem_coe.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc2)))
      · exact hm₁.1 m₀ (Sym.mem_coe.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc1)))
    let θ : ℝ := Real.pi / ((j : ℝ) + 1)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hζ_lt : ‖ζ ^ c₁ + ζ ^ c₂‖ < 2 := by
      dsimp only [ζ]
      rw [exp_nat_mul_I, exp_nat_mul_I]
      refine norm_exp_I_add_exp_I_lt_two ?_ ?_
      · intro h
        have hθ_ne : θ ≠ 0 := (div_pos Real.pi_pos (by positivity)).ne'
        exact hm₀ (by exact_mod_cast (mul_right_cancel₀ hθ_ne h))
      · have hc_abs : |(c₁ : ℝ) - (c₂ : ℝ)| ≤ (j : ℝ) := by
          rw [abs_le]
          have h1 : (c₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hc₁_le
          have h2 : (c₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hc₂_le
          constructor <;> linarith
        have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
        calc |(c₁ : ℝ) * θ - (c₂ : ℝ) * θ|
            = |(c₁ : ℝ) - (c₂ : ℝ)| * θ := by rw [← sub_mul, abs_mul, abs_of_pos hθ_pos]
          _ ≤ (j : ℝ) * θ := mul_le_mul_of_nonneg_right hc_abs hθ_pos.le
          _ < Real.pi := by
              dsimp only [θ]
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
              nlinarith [Real.pi_pos]
    let k : AddCircle T → ℂ := fun x ↦ G x + (ζ - 1) * fourierCoeff G m₀ * fourier m₀ x
    have hk_cont_mem : MemLp (fun x : AddCircle T ↦ (ζ - 1) * fourierCoeff G m₀ * fourier m₀ x)
        (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
      ((continuous_const.mul (fourier m₀).continuous).memLp_top_of_hasCompactSupport
        (.of_compactSpace _) _).mono_exponent le_top
    have hk_mem : MemLp k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
      hG.add hk_cont_mem
    have hk_coeff : ∀ n : ℤ, fourierCoeff k n =
        if n = m₀ then ζ * fourierCoeff G m₀ else fourierCoeff G n := fun n ↦ by
      rw [show k = G + fun x ↦ ((ζ - 1) * fourierCoeff G m₀) * fourier m₀ x from rfl,
        fourierCoeff.add hG_int (hk_cont_mem.integrable h2j1), Pi.add_apply,
        fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
      split_ifs with hnm
      · subst hnm; ring
      · simp
    have hk_ex : IsExactMajorant k G := by
      refine ⟨hk_mem.integrable h2j1, hG_int, fun n ↦ ?_⟩
      rw [hk_coeff n]
      have hG_real : fourierCoeff G n = (((fourierCoeff G n).re : ℝ) : ℂ) :=
        Complex.ext rfl (hG_nn n).1
      have hGn_norm : ‖fourierCoeff G n‖ = (fourierCoeff G n).re := by
        conv_lhs => rw [hG_real, Complex.norm_real, Real.norm_of_nonneg (hG_nn n).2]
      split_ifs with hnm
      · subst hnm
        rw [norm_mul, hζ_norm, one_mul, hGn_norm, ← hG_real]
      · rw [hGn_norm, ← hG_real]
    have hk_eq_G := hall k hk_ex
    let l₁ : List ℤ := Quotient.out (m₁ : Multiset ℤ)
    let l₂ : List ℤ := Quotient.out (m₂ : Multiset ℤ)
    have hl₁_coe : (l₁ : Multiset ℤ) = (m₁ : Multiset ℤ) := Quotient.out_eq _
    have hl₂_coe : (l₂ : Multiset ℤ) = (m₂ : Multiset ℤ) := Quotient.out_eq _
    have hl₁_len : l₁.length = j := by
      rw [← Multiset.coe_card, hl₁_coe]; exact m₁.2
    have hl₂_len : l₂.length = j := by
      rw [← Multiset.coe_card, hl₂_coe]; exact m₂.2
    let a₁ : Fin j → ℤ := fun i ↦ l₁.get (i.cast hl₁_len.symm)
    let a₂ : Fin j → ℤ := fun i ↦ l₂.get (i.cast hl₂_len.symm)
    have ha₁_ofFn : List.ofFn a₁ = l₁ := list_ofFn_get_eq l₁ hl₁_len
    have ha₂_ofFn : List.ofFn a₂ = l₂ := list_ofFn_get_eq l₂ hl₂_len
    have ha₁_mem : ∀ i : Fin j, a₁ i ∈ Function.support (fourierCoeff G) := fun i ↦ by
      have hm : a₁ i ∈ (m₁ : Multiset ℤ) := by
        rw [← hl₁_coe, ← ha₁_ofFn, Multiset.mem_coe, List.mem_ofFn]
        exact Set.mem_range_self i
      exact hm₁.1 (a₁ i) (Sym.mem_coe.mp hm)
    have ha₂_mem : ∀ i : Fin j, a₂ i ∈ Function.support (fourierCoeff G) := fun i ↦ by
      have hm : a₂ i ∈ (m₂ : Multiset ℤ) := by
        rw [← hl₂_coe, ← ha₂_ofFn, Multiset.mem_coe, List.mem_ofFn]
        exact Set.mem_range_self i
      exact hm₂.1 (a₂ i) (Sym.mem_coe.mp hm)
    have ha₁_sum : (∑ i : Fin j, a₁ i) = p := by
      calc ∑ i : Fin j, a₁ i = (List.ofFn a₁).sum := (List.sum_ofFn).symm
        _ = (l₁ : Multiset ℤ).sum := by rw [ha₁_ofFn]; rfl
        _ = (m₁ : Multiset ℤ).sum := by rw [hl₁_coe]
        _ = p := hm₁.2
    have ha₂_sum : (∑ i : Fin j, a₂ i) = p := by
      calc ∑ i : Fin j, a₂ i = (List.ofFn a₂).sum := (List.sum_ofFn).symm
        _ = (l₂ : Multiset ℤ).sum := by rw [ha₂_ofFn]; rfl
        _ = (m₂ : Multiset ℤ).sum := by rw [hl₂_coe]
        _ = p := hm₂.2
    have ha₁_cnt : (Finset.univ.filter fun i : Fin j ↦ a₁ i = m₀).card = c₁ := by
      have h1 : (Finset.univ.filter fun i : Fin j ↦ a₁ i = m₀).card = (List.ofFn a₁).count m₀ := by
        rw [← List.count_ofFn]
      rw [h1, ha₁_ofFn, ← Multiset.coe_count, hl₁_coe]
      rfl
    have ha₂_cnt : (Finset.univ.filter fun i : Fin j ↦ a₂ i = m₀).card = c₂ := by
      have h1 : (Finset.univ.filter fun i : Fin j ↦ a₂ i = m₀).card = (List.ofFn a₂).count m₀ := by
        rw [← List.count_ofFn]
      rw [h1, ha₂_ofFn, ← Multiset.coe_count, hl₂_coe]
      rfl
    have ha₁_ne_a₂ : a₁ ≠ a₂ := fun heq ↦
      hm₀ (ha₁_cnt.symm.trans (by rw [heq, ha₂_cnt]))
    let N₀ : ℕ := m₀.natAbs +
      (Finset.univ.sup fun i : Fin j ↦ (a₁ i).natAbs) +
      (Finset.univ.sup fun i : Fin j ↦ (a₂ i).natAbs) + 1
    let r₁ : ℝ := ∏ i : Fin j, (1 / 2 : ℝ) * (fourierCoeff G (a₁ i)).re
    let r₂ : ℝ := ∏ i : Fin j, (1 / 2 : ℝ) * (fourierCoeff G (a₂ i)).re
    have hr₁_pos : 0 < r₁ := Finset.prod_pos fun i _ ↦ by
      have hne : fourierCoeff G (a₁ i) ≠ 0 := ha₁_mem i
      have hpos : 0 < (fourierCoeff G (a₁ i)).re :=
        lt_of_le_of_ne (hG_nn _).2 fun h0 ↦ hne (Complex.ext h0.symm (hG_nn _).1)
      positivity
    have hr₂_pos : 0 < r₂ := Finset.prod_pos fun i _ ↦ by
      have hne : fourierCoeff G (a₂ i) ≠ 0 := ha₂_mem i
      have hpos : 0 < (fourierCoeff G (a₂ i)).re :=
        lt_of_le_of_ne (hG_nn _).2 fun h0 ↦ hne (Complex.ext h0.symm (hG_nn _).1)
      positivity
    let δ₀ : ℝ := min r₁ r₂
    have hδ₀_pos : 0 < δ₀ := lt_min hr₁_pos hr₂_pos
    let η : ℝ := (2 - ‖ζ ^ c₁ + ζ ^ c₂‖) * δ₀
    have hη_pos : 0 < η := mul_pos (sub_pos.mpr hζ_lt) hδ₀_pos
    have hces_drop : ∀ N : ℕ, 2 * N₀ ≤ N →
        (let kN := AddCircle.circleCesaroMean (T := T) N k
         let GN := AddCircle.circleCesaroMean (T := T) N G
         ∀ (hkLj : MemLp (kN ^ j) 2 AddCircle.haarAddCircle)
           (hgLj : MemLp (GN ^ j) 2 AddCircle.haarAddCircle),
         ‖hkLj.toLp (kN ^ j)‖ ^ 2 + η ^ 2 ≤ ‖hgLj.toLp (GN ^ j)‖ ^ 2) := by
      intro N hN kN GN hkLj hgLj
      have hN_pos : 0 < N := by omega
      have hGN_nn := hasNonnegFourierCoeff_circleCesaroMean hG_int hG_nn N
      let S_N : Finset ℤ := Finset.Ioo (-(N : ℤ)) N
      have hkN_eq : kN = AddCircle.trigExpSum S_N (fourierCoeff kN) :=
        circleCesaroMean_eq_trigExpSum_of_subset N fun _ hm hnot ↦ absurd hm hnot
      have hGN_eq : GN = AddCircle.trigExpSum S_N (fourierCoeff GN) :=
        circleCesaroMean_eq_trigExpSum_of_subset N fun _ hm hnot ↦ absurd hm hnot
      have hkN_coeff : ∀ m : ℤ, fourierCoeff kN m =
          if m = m₀ then ζ * fourierCoeff GN m₀ else fourierCoeff GN m := fun m ↦ by
        dsimp only [kN, GN]
        by_cases hm_eq : m = m₀
        · subst hm_eq
          have hmS : m ∈ Finset.Ioo (-(N : ℤ)) N := Finset.mem_Ioo.mpr (by omega)
          simp only [↓reduceIte, fourierCoeff_circleCesaroMean_Ioo, hmS, hk_coeff m]
          ring
        · simp only [hm_eq, ↓reduceIte, fourierCoeff_circleCesaroMean_Ioo]
          split_ifs with hmS
          · rw [hk_coeff m, ite_eq_right_iff.mpr fun h ↦ absurd h hm_eq]
          · rfl
      let fib : ℤ → Finset (Fin j → ℤ) := fun n ↦
        (Fintype.piFinset fun _ : Fin j ↦ S_N).filter (fun a ↦ ∑ i, a i = n)
      let P_G : (Fin j → ℤ) → ℝ := fun a ↦ ∏ i : Fin j, (fourierCoeff GN (a i)).re
      have hP_G_nn : ∀ a : Fin j → ℤ, 0 ≤ P_G a :=
        fun a ↦ Finset.prod_nonneg fun i _ ↦ (hGN_nn (a i)).2
      have hGN_pow_coeff : ∀ n : ℤ,
          fourierCoeff (GN ^ j) n = ((∑ a ∈ fib n, P_G a : ℝ) : ℂ) := fun n ↦ by
        conv_lhs => rw [hGN_eq, fourierCoeff_trigExpSum_pow]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [P_G]
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ Complex.ext rfl (hGN_nn (a i)).1
      have hkN_pow_coeff : ∀ n : ℤ,
          fourierCoeff (kN ^ j) n =
            ∑ a ∈ fib n, ζ ^ (Finset.univ.filter fun i : Fin j ↦ a i = m₀).card *
              ((P_G a : ℝ) : ℂ) := fun n ↦ by
        conv_lhs => rw [hkN_eq, fourierCoeff_trigExpSum_pow]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [prod_perturb_eq (fourierCoeff kN) (fourierCoeff GN) m₀ ζ hkN_coeff a]
        congr 1
        dsimp only [P_G]
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ Complex.ext rfl (hGN_nn (a i)).1
      have hle_all : ∀ n : ℤ, ‖fourierCoeff (kN ^ j) n‖ ≤ ‖fourierCoeff (GN ^ j) n‖ := fun n ↦ by
        rw [hkN_pow_coeff n, hGN_pow_coeff n, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun a _ ↦ hP_G_nn a)]
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hP_G_nn a)]
      have hdrop_p : ‖fourierCoeff (kN ^ j) p‖ ≤ ‖fourierCoeff (GN ^ j) p‖ - η := by
        have ha₁_fib : a₁ ∈ fib p := Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ioo.mpr (by
            have hle : (a₁ i).natAbs ≤ N₀ := by
              have hsup := Finset.le_sup (f := fun k : Fin j ↦ (a₁ k).natAbs) (Finset.mem_univ i)
              omega
            omega), ha₁_sum⟩
        have ha₂_fib : a₂ ∈ fib p := Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ioo.mpr (by
            have hle : (a₂ i).natAbs ≤ N₀ := by
              have hsup := Finset.le_sup (f := fun k : Fin j ↦ (a₂ k).natAbs) (Finset.mem_univ i)
              omega
            omega), ha₂_sum⟩
        have hw_half : ∀ a : Fin j → ℤ,
            (∀ i : Fin j, (a i).natAbs ≤ N₀) →
            ∀ i : Fin j, (1 / 2 : ℝ) * (fourierCoeff G (a i)).re ≤
              (fourierCoeff GN (a i)).re := fun a ha i ↦ by
          have hmS : a i ∈ S_N := Finset.mem_Ioo.mpr (by have := ha i; omega)
          dsimp only [GN]
          rw [fourierCoeff_circleCesaroMean_Ioo, ite_eq_left_iff.mpr fun h ↦ absurd hmS h,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hw : (1 / 2 : ℝ) ≤ 1 - |(a i : ℝ)| / N := by
            have hab : |(a i : ℝ)| ≤ (N₀ : ℝ) := by
              have h1 : (a i).natAbs ≤ N₀ := ha i
              rcases Int.natAbs_eq (a i) with h | h
              · rw [h, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast h1
              · rw [h, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast h1
            have hN_le : (2 * (N₀ : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hN
            have hdiv : |(a i : ℝ)| / N ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
          exact mul_le_mul_of_nonneg_right hw (hG_nn _).2
        have hr₁_le : r₁ ≤ P_G a₁ := Finset.prod_le_prod₀
            (fun i _ ↦ mul_nonneg (by positivity) (hG_nn _).2) fun i _ ↦
          hw_half a₁ (fun k ↦ by
            have hsup := Finset.le_sup (f := fun x : Fin j ↦ (a₁ x).natAbs) (Finset.mem_univ k)
            omega) i
        have hr₂_le : r₂ ≤ P_G a₂ := Finset.prod_le_prod₀
            (fun i _ ↦ mul_nonneg (by positivity) (hG_nn _).2) fun i _ ↦
          hw_half a₂ (fun k ↦ by
            have hsup := Finset.le_sup (f := fun x : Fin j ↦ (a₂ x).natAbs) (Finset.mem_univ k)
            omega) i
        have hδ₁ : δ₀ ≤ P_G a₁ := (min_le_left r₁ r₂).trans hr₁_le
        have hδ₂ : δ₀ ≤ P_G a₂ := (min_le_right r₁ r₂).trans hr₂_le
        have hsub : {a₁, a₂} ⊆ fib p :=
          Finset.insert_subset_iff.mpr ⟨ha₁_fib, Finset.singleton_subset_iff.mpr ha₂_fib⟩
        have hpair_norm :
            ‖ζ ^ c₁ * ((P_G a₁ : ℝ) : ℂ) + ζ ^ c₂ * ((P_G a₂ : ℝ) : ℂ)‖ ≤
              P_G a₁ + P_G a₂ - η := by
          have heq : ζ ^ c₁ * ((P_G a₁ : ℝ) : ℂ) + ζ ^ c₂ * ((P_G a₂ : ℝ) : ℂ) =
              (ζ ^ c₁ + ζ ^ c₂) * ((δ₀ : ℝ) : ℂ) +
                (ζ ^ c₁ * (((P_G a₁ - δ₀ : ℝ) : ℂ)) + ζ ^ c₂ * (((P_G a₂ - δ₀ : ℝ) : ℂ))) := by
            push_cast; ring
          rw [heq]
          have htri1 := norm_add_le ((ζ ^ c₁ + ζ ^ c₂) * ((δ₀ : ℝ) : ℂ))
            (ζ ^ c₁ * (((P_G a₁ - δ₀ : ℝ) : ℂ)) + ζ ^ c₂ * (((P_G a₂ - δ₀ : ℝ) : ℂ)))
          have htri2 := norm_add_le (ζ ^ c₁ * (((P_G a₁ - δ₀ : ℝ) : ℂ)))
            (ζ ^ c₂ * (((P_G a₂ - δ₀ : ℝ) : ℂ)))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₀_pos.le] at htri1
          simp only [norm_mul, norm_pow, hζ_norm, one_pow, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hδ₁),
            Real.norm_of_nonneg (sub_nonneg.mpr hδ₂)] at htri2
          dsimp only [η]
          linarith
        rw [hkN_pow_coeff p, hGN_pow_coeff p, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun a _ ↦ hP_G_nn a)]
        rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub,
          Finset.sum_pair ha₁_ne_a₂, Finset.sum_pair ha₁_ne_a₂, ha₁_cnt, ha₂_cnt]
        have htri := norm_add_le
          (∑ a ∈ fib p \ {a₁, a₂},
            ζ ^ (Finset.univ.filter fun i : Fin j ↦ a i = m₀).card * ((P_G a : ℝ) : ℂ))
          (ζ ^ c₁ * ((P_G a₁ : ℝ) : ℂ) + ζ ^ c₂ * ((P_G a₂ : ℝ) : ℂ))
        have hrest : ‖∑ a ∈ fib p \ {a₁, a₂},
            ζ ^ (Finset.univ.filter fun i : Fin j ↦ a i = m₀).card * ((P_G a : ℝ) : ℂ)‖ ≤
            ∑ a ∈ fib p \ {a₁, a₂}, P_G a := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (hP_G_nn a)]
        linarith
      have hdrop_p_sq : ‖fourierCoeff (kN ^ j) p‖ ^ 2 + η ^ 2 ≤ ‖fourierCoeff (GN ^ j) p‖ ^ 2 := by
        have hG_ge_η : η ≤ ‖fourierCoeff (GN ^ j) p‖ := by
          linarith [norm_nonneg (fourierCoeff (kN ^ j) p)]
        have hsq1 : ‖fourierCoeff (kN ^ j) p‖ ^ 2 ≤ (‖fourierCoeff (GN ^ j) p‖ - η) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdrop_p 2
        nlinarith
      rw [← Lp.integral_norm_sq_eq_norm_sq (hkLj.toLp (kN ^ j)),
        ← Lp.integral_norm_sq_eq_norm_sq (hgLj.toLp (GN ^ j)),
        ← tsum_sq_fourierCoeff (hkLj.toLp (kN ^ j)),
        ← tsum_sq_fourierCoeff (hgLj.toLp (GN ^ j))]
      have hsum_k : Summable fun n : ℤ ↦ ‖fourierCoeff (⇑(hkLj.toLp (kN ^ j))) n‖ ^ 2 :=
        (hasSum_sq_fourierCoeff (hkLj.toLp (kN ^ j))).summable
      have hsum_g : Summable fun n : ℤ ↦ ‖fourierCoeff (⇑(hgLj.toLp (GN ^ j))) n‖ ^ 2 :=
        (hasSum_sq_fourierCoeff (hgLj.toLp (GN ^ j))).summable
      have hsum_ite : Summable fun n : ℤ ↦ if n = p then η ^ 2 else 0 :=
        summable_of_ne_finset_zero (s := {p}) fun n hn ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_singleton.mp hn)
      calc (∑' n : ℤ, ‖fourierCoeff (⇑(hkLj.toLp (kN ^ j))) n‖ ^ 2) + η ^ 2
          = (∑' n : ℤ, ‖fourierCoeff (⇑(hkLj.toLp (kN ^ j))) n‖ ^ 2) +
              ∑' n : ℤ, (if n = p then η ^ 2 else 0) := by rw [tsum_ite_eq]
        _ = ∑' n : ℤ, (‖fourierCoeff (⇑(hkLj.toLp (kN ^ j))) n‖ ^ 2 +
              if n = p then η ^ 2 else 0) := (hsum_k.tsum_add hsum_ite).symm
        _ ≤ ∑' n : ℤ, ‖fourierCoeff (⇑(hgLj.toLp (GN ^ j))) n‖ ^ 2 := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum_k.add hsum_ite) hsum_g
            rw [fourierCoeff_congr_ae hkLj.coeFn_toLp, fourierCoeff_congr_ae hgLj.coeFn_toLp]
            split_ifs with hnp
            · subst hnp; exact hdrop_p_sq
            · rw [add_zero]
              exact pow_le_pow_left₀ (norm_nonneg _) (hle_all n) 2
    have hkj_mem : MemLp (k ^ j) 2 AddCircle.haarAddCircle :=
      memLp_pow_two_of_memLp_two_mul hj le_rfl hk_mem
    have hlim_k := tendsto_norm_sq_circleCesaroMean_pow hj hk_mem hkj_mem
    have hlim_G := tendsto_norm_sq_circleCesaroMean_pow hj hG hGj_mem
    have hlim_le : ‖hkj_mem.toLp (k ^ j)‖ ^ 2 + η ^ 2 ≤ ‖hGj_mem.toLp (G ^ j)‖ ^ 2 := by
      refine le_of_tendsto_of_tendsto (hlim_k.add tendsto_const_nhds) hlim_G ?_
      exact eventually_atTop.mpr ⟨2 * N₀, fun N hN ↦ hces_drop N hN _ _⟩
    have hnorm_k := norm_sq_toLp_pow_eq_hs hj hk_mem hkj_mem
    have hnorm_G := norm_sq_toLp_pow_eq_hs hj hG hGj_mem
    rw [hnorm_k, hnorm_G, hk_eq_G] at hlim_le
    nlinarith [sq_pos_of_pos hη_pos]
  · intro hSid k hk_ex
    obtain ⟨hk_mem, hk_le_G⟩ := memLp_and_l2j_norm_le_of_isFourierMajorant hj
      hk_ex.isFourierMajorant hG
    have hkj_mem : MemLp (k ^ j) 2 AddCircle.haarAddCircle :=
      memLp_pow_two_of_memLp_two_mul hj le_rfl hk_mem
    have hces_eq : ∀ N : ℕ,
        ∀ (hkLj : MemLp (AddCircle.circleCesaroMean (T := T) N k ^ j) 2 AddCircle.haarAddCircle)
          (hgLj : MemLp (AddCircle.circleCesaroMean (T := T) N G ^ j) 2 AddCircle.haarAddCircle),
        ‖hkLj.toLp (AddCircle.circleCesaroMean (T := T) N k ^ j)‖ ^ 2 =
          ‖hgLj.toLp (AddCircle.circleCesaroMean (T := T) N G ^ j)‖ ^ 2 := by
      intro N hkLj hgLj
      let kN := AddCircle.circleCesaroMean (T := T) N k
      let GN := AddCircle.circleCesaroMean (T := T) N G
      let S_N : Finset ℤ := (Finset.Ioo (-(N : ℤ)) N).filter (fun m ↦ fourierCoeff G m ≠ 0)
      have hS_N_sub : ∀ m ∈ S_N, m ∈ Function.support (fourierCoeff G) :=
        fun m hm ↦ (Finset.mem_filter.mp hm).2
      have hkN_eq : kN = AddCircle.trigExpSum S_N (fourierCoeff kN) :=
        circleCesaroMean_eq_trigExpSum_of_subset N fun m hm hnot ↦ by
          have hmG0 : fourierCoeff G m = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨hm, hne⟩)
          have hkm0 : ‖fourierCoeff k m‖ = 0 := by
            simpa [hmG0] using congrArg Complex.re (hk_ex.2.2 m).symm
          exact norm_eq_zero.mp hkm0
      have hGN_eq : GN = AddCircle.trigExpSum S_N (fourierCoeff GN) :=
        circleCesaroMean_eq_trigExpSum_of_subset N fun m hm hnot ↦ by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hm, hne⟩)
      have hcoeff_eq : ∀ n : ℤ, ‖fourierCoeff (kN ^ j) n‖ = ‖fourierCoeff (GN ^ j) n‖ := by
        intro n
        let fib : Finset (Fin j → ℤ) :=
          (Fintype.piFinset fun _ : Fin j ↦ S_N).filter (fun a ↦ ∑ i, a i = n)
        conv_lhs => rw [hkN_eq, fourierCoeff_trigExpSum_pow]
        conv_rhs => rw [hGN_eq, fourierCoeff_trigExpSum_pow]
        rcases fib.eq_empty_or_nonempty with hempty | ⟨a₀, ha₀⟩
        · simp [fib, hempty]
        · have ha₀' := Finset.mem_filter.mp ha₀
          let m₀ : Sym ℤ j := ⟨↑(List.ofFn a₀), by simp⟩
          have hm₀_S : ∀ x ∈ m₀, x ∈ Function.support (fourierCoeff G) := by
            intro x hx
            rw [← Sym.mem_coe] at hx
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m₀] using hx)
            exact hS_N_sub _ (Fintype.mem_piFinset.mp ha₀'.1 i)
          have hm₀_sum : (m₀ : Multiset ℤ).sum = n := by
            change ((List.ofFn a₀ : Multiset ℤ)).sum = n
            rw [Multiset.sum_coe, List.sum_ofFn, ha₀'.2]
          have hsame_prod : ∀ (d : ℤ → ℂ), ∀ a ∈ fib,
              (∏ i : Fin j, d (a i)) = ∏ i : Fin j, d (a₀ i) := by
            intro d a ha
            have ha' := Finset.mem_filter.mp ha
            let m : Sym ℤ j := ⟨↑(List.ofFn a), by simp⟩
            have hm_S : ∀ x ∈ m, x ∈ Function.support (fourierCoeff G) := by
              intro x hx
              rw [← Sym.mem_coe] at hx
              obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m] using hx)
              exact hS_N_sub _ (Fintype.mem_piFinset.mp ha'.1 i)
            have hm_sum : (m : Multiset ℤ).sum = n := by
              change ((List.ofFn a : Multiset ℤ)).sum = n
              rw [Multiset.sum_coe, List.sum_ofFn, ha'.2]
            have hcard := hSid n {m, m₀} fun s hs ↦
              (Finset.mem_insert.mp hs).elim (· ▸ ⟨hm_S, hm_sum⟩) fun hs' ↦
                (Finset.mem_singleton.mp hs') ▸ ⟨hm₀_S, hm₀_sum⟩
            have hm_eq : m = m₀ := by
              by_contra hne
              rw [Finset.card_pair hne] at hcard
              omega
            have hmult : ((List.ofFn a : Multiset ℤ)) = (List.ofFn a₀ : Multiset ℤ) :=
              congrArg Sym.toMultiset hm_eq
            have hprod_eq : ∀ b : Fin j → ℤ,
                ((List.ofFn b : Multiset ℤ).map d).prod = ∏ i : Fin j, d (b i) := fun b ↦ by
              rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
              rfl
            rw [← hprod_eq a, hmult, hprod_eq a₀]
          rw [Finset.sum_congr rfl (hsame_prod (fourierCoeff kN)),
            Finset.sum_congr rfl (hsame_prod (fourierCoeff GN)),
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            norm_mul, norm_mul, norm_prod, norm_prod]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [kN, GN]
          rw [fourierCoeff_circleCesaroMean_Ioo, fourierCoeff_circleCesaroMean_Ioo]
          split_ifs
          · rw [norm_mul, norm_mul, hk_ex.2.2 (a₀ i), Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (norm_nonneg _)]
          · rfl
      rw [← Lp.integral_norm_sq_eq_norm_sq (hkLj.toLp (kN ^ j)),
        ← Lp.integral_norm_sq_eq_norm_sq (hgLj.toLp (GN ^ j)),
        ← tsum_sq_fourierCoeff (hkLj.toLp (kN ^ j)),
        ← tsum_sq_fourierCoeff (hgLj.toLp (GN ^ j))]
      refine tsum_congr fun n ↦ ?_
      rw [fourierCoeff_congr_ae hkLj.coeFn_toLp, fourierCoeff_congr_ae hgLj.coeFn_toLp,
        hcoeff_eq n]
    have hlim_k := tendsto_norm_sq_circleCesaroMean_pow hj hk_mem hkj_mem
    have hlim_G := tendsto_norm_sq_circleCesaroMean_pow hj hG hGj_mem
    have hnorm_sq_eq : ‖hkj_mem.toLp (k ^ j)‖ ^ 2 = ‖hGj_mem.toLp (G ^ j)‖ ^ 2 :=
      tendsto_nhds_unique (hlim_k.congr fun N ↦ hces_eq N _ _) hlim_G
    have hnorm_k := norm_sq_toLp_pow_eq_hs hj hk_mem hkj_mem
    have hnorm_G := norm_sq_toLp_pow_eq_hs hj hG hGj_mem
    rw [hnorm_k, hnorm_G] at hnorm_sq_eq
    have htoReal_eq : (eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal =
        (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
      (pow_left_inj₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by omega : 2 * j ≠ 0)).mp
        hnorm_sq_eq
    rw [← ENNReal.ofReal_toReal hk_mem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hG.eLpNorm_ne_top,
      htoReal_eq]

private lemma lacunary_contra {j : ℕ} {ε : ℝ} (hε : (j : ℝ) ≤ 1 + ε)
    {seq : ℕ → ℤ} (h0 : 0 < seq 0)
    (hlac : ∀ i : ℕ, (1 + ε) * (seq i : ℝ) < seq (i + 1))
    (hseq_pos : ∀ i : ℕ, 0 < seq i) (hseq_mono : StrictMono seq)
    {α₁ α₂ : ℤ →₀ ℕ} (hS₁ : (↑α₁.support : Set ℤ) ⊆ Set.range seq)
    (hS₂ : (↑α₂.support : Set ℤ) ⊆ Set.range seq)
    (hj₂ : α₂.sum (fun _ c ↦ c) = j)
    (hsum : α₁.sum (fun k c ↦ (c : ℤ) * k) = α₂.sum (fun k c ↦ (c : ℤ) * k))
    (M : ℕ) (hmax : ∀ i : ℕ, M < i → α₁ (seq i) = α₂ (seq i))
    (hgt : α₂ (seq M) < α₁ (seq M)) : False := by
  classical
  let I : Finset ℤ := (Finset.range (M + 1)).image seq
  let U : Finset ℤ := α₁.support ∪ α₂.support ∪ I
  have hI_sub : I ⊆ U := Finset.subset_union_right
  have heq_range : ∀ α : ℤ →₀ ℕ, α.support ⊆ U →
      α.sum (fun k c ↦ (c : ℤ) * k) =
        (∑ i ∈ Finset.range (M + 1), (α (seq i) : ℤ) * seq i) +
          ∑ a ∈ U \ I, (α a : ℤ) * a := by
    intro α hU
    have h1 : α.sum (fun k c ↦ (c : ℤ) * k) = ∑ a ∈ U, (α a : ℤ) * a :=
      Finset.sum_subset hU fun a _ hna ↦ by simp [Finsupp.notMem_support_iff.mp hna]
    rw [h1, ← Finset.sum_sdiff hI_sub, add_comm]
    congr 1
    exact Finset.sum_image fun a _ b _ hab ↦ hseq_mono.injective hab
  have htail_eq : ∑ a ∈ U \ I, (α₁ a : ℤ) * a = ∑ a ∈ U \ I, (α₂ a : ℤ) * a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_sdiff.mp ha
    have ha_supp : a ∈ α₁.support ∪ α₂.support := by
      rcases Finset.mem_union.mp ha'.1 with h | h
      · exact h
      · exact absurd h ha'.2
    obtain ⟨i, rfl⟩ := (Finset.mem_union.mp ha_supp).elim (fun h ↦ hS₁ h) (fun h ↦ hS₂ h)
    have hi_gt : M < i := by
      by_contra hle
      exact ha'.2 (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    rw [hmax i hi_gt]
  rw [heq_range _ (Finset.subset_union_left.trans Finset.subset_union_left),
    heq_range _ (Finset.subset_union_right.trans Finset.subset_union_left), htail_eq] at hsum
  have hpref : ∑ i ∈ Finset.range (M + 1), (α₁ (seq i) : ℤ) * seq i =
      ∑ i ∈ Finset.range (M + 1), (α₂ (seq i) : ℤ) * seq i := add_right_cancel hsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hpref
  have hlhs_ge : seq M ≤ ((α₁ (seq M) : ℤ) - (α₂ (seq M) : ℤ)) * seq M := by
    have h1 : (1 : ℤ) ≤ (α₁ (seq M) : ℤ) - (α₂ (seq M) : ℤ) := by omega
    nlinarith [hseq_pos M]
  have hdiff : ((α₁ (seq M) : ℤ) - (α₂ (seq M) : ℤ)) * seq M =
      ∑ i ∈ Finset.range M, ((α₂ (seq i) : ℤ) - (α₁ (seq i) : ℤ)) * seq i := by
    have hsub_sum : (∑ i ∈ Finset.range M, ((α₂ (seq i) : ℤ) - (α₁ (seq i) : ℤ)) * seq i) =
        (∑ i ∈ Finset.range M, (α₂ (seq i) : ℤ) * seq i) -
          ∑ i ∈ Finset.range M, (α₁ (seq i) : ℤ) * seq i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp only [Finset.range_zero, Finset.sum_empty] at hdiff
    linarith [h0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
    have hrhs_le : (∑ i ∈ Finset.range (m + 1), ((α₂ (seq i) : ℤ) - (α₁ (seq i) : ℤ)) * seq i) ≤
        (∑ i ∈ Finset.range (m + 1), (α₂ (seq i) : ℤ)) * seq m := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hle_seq : seq i ≤ seq m := hseq_mono.monotone him
      have hsub_le : (α₂ (seq i) : ℤ) - (α₁ (seq i) : ℤ) ≤ (α₂ (seq i) : ℤ) :=
        sub_le_self _ (Int.natCast_nonneg _)
      have h1 : ((α₂ (seq i) : ℤ) - (α₁ (seq i) : ℤ)) * seq i ≤ (α₂ (seq i) : ℤ) * seq i :=
        mul_le_mul_of_nonneg_right hsub_le (hseq_pos i).le
      have h2 : (α₂ (seq i) : ℤ) * seq i ≤ (α₂ (seq i) : ℤ) * seq m :=
        mul_le_mul_of_nonneg_left hle_seq (Int.natCast_nonneg _)
      exact h1.trans h2
    have hsum_le_j : ∑ i ∈ Finset.range (m + 1), α₂ (seq i) ≤ j := by
      rw [← Finset.sum_image (f := α₂) (fun a _ b _ hab ↦ hseq_mono.injective hab),
        ← hj₂, Finsupp.sum]
      let I' := (Finset.range (m + 1)).image seq
      calc ∑ a ∈ I', α₂ a
          ≤ ∑ a ∈ I' ∪ α₂.support, α₂ a :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ ↦ Nat.zero_le _)
        _ = ∑ a ∈ α₂.support, α₂ a :=
            (Finset.sum_subset Finset.subset_union_right fun a _ hna ↦
              Finsupp.notMem_support_iff.mp hna).symm
    have hreal_lt : ((seq (m + 1) : ℤ) : ℝ) ≤ (j : ℝ) * (seq m : ℝ) := by
      have hle_z : seq (m + 1) ≤ (∑ i ∈ Finset.range (m + 1), (α₂ (seq i) : ℤ)) * seq m :=
        hlhs_ge.trans (hdiff ▸ hrhs_le)
      have hle_r : ((seq (m + 1) : ℤ) : ℝ) ≤
          ((∑ i ∈ Finset.range (m + 1), (α₂ (seq i) : ℤ)) : ℝ) * (seq m : ℝ) := by
        exact_mod_cast hle_z
      have hsum_r : ((∑ i ∈ Finset.range (m + 1), (α₂ (seq i) : ℤ)) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast hsum_le_j
      exact hle_r.trans (mul_le_mul_of_nonneg_right hsum_r (by exact_mod_cast (hseq_pos m).le))
    have hgap : (j : ℝ) * (seq m : ℝ) < (seq (m + 1) : ℝ) := by
      calc (j : ℝ) * (seq m : ℝ) ≤ (1 + ε) * (seq m : ℝ) :=
            mul_le_mul_of_nonneg_right hε (by exact_mod_cast (hseq_pos m).le)
        _ < (seq (m + 1) : ℝ) := hlac m
    exact lt_irrefl _ (hgap.trans_le hreal_lt)

/-- The range of a lacunary sequence of positive integers `seq : ℕ → ℤ` satisfying
`seq (i + 1) > (1 + ε) * seq i` with `(j : ℝ) ≤ 1 + ε` is a $B_j$ set
(`Set.IsAddSidonOfOrder (Set.range seq) j 1`). -/
theorem isAddSidonOfOrder_range_of_lacunary {j : ℕ} {ε : ℝ} (hε : (j : ℝ) ≤ 1 + ε)
    {seq : ℕ → ℤ} (h0 : 0 < seq 0) (hlac : ∀ i : ℕ, (1 + ε) * (seq i : ℝ) < seq (i + 1)) :
    Set.IsAddSidonOfOrder (Set.range seq) j 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Set.isAddSidonOfOrder_zero le_rfl
  · have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hε0 : 0 ≤ ε := by linarith
    have hseq_pos : ∀ i : ℕ, 0 < seq i := by
      intro i
      induction i with
      | zero => exact h0
      | succ m ih =>
        have hlt : (seq m : ℝ) < seq (m + 1) := by
          have hm : (0 : ℝ) < seq m := by exact_mod_cast ih
          calc (seq m : ℝ) ≤ (1 + ε) * (seq m : ℝ) := le_mul_of_one_le_left hm.le (by linarith)
            _ < (seq (m + 1) : ℝ) := hlac m
        exact ih.trans (by exact_mod_cast hlt)
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun m ↦ by
      have hm : (0 : ℝ) < seq m := by exact_mod_cast hseq_pos m
      have hlt : (seq m : ℝ) < seq (m + 1) :=
        (le_mul_of_one_le_left hm.le (by linarith)).trans_lt (hlac m)
      exact_mod_cast hlt
    rw [isAddSidonOfOrder_iff_unique_coeff_mult]
    intro n α₁ α₂ hS₁ hj₁ hn₁ hS₂ hj₂ hn₂
    by_contra hne
    have hmem_union : ∀ a : ℤ, α₁ a ≠ α₂ a → a ∈ α₁.support ∪ α₂.support := fun a ha ↦ by
      by_cases ha1 : α₁ a = 0
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr fun h ↦ ha (ha1.trans h.symm))
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ha1)
    have hne_i : ∃ i : ℕ, α₁ (seq i) ≠ α₂ (seq i) := by
      have hex : ∃ a : ℤ, α₁ a ≠ α₂ a := by
        by_contra hall
        push Not at hall
        exact hne (Finsupp.ext hall)
      obtain ⟨a, ha⟩ := hex
      obtain ⟨i, rfl⟩ := (Finset.mem_union.mp (hmem_union a ha)).elim
        (fun h ↦ hS₁ h) (fun h ↦ hS₂ h)
      exact ⟨i, ha⟩
    let preFin : Finset ℕ :=
      (α₁.support ∪ α₂.support).preimage seq (fun x _ y _ h ↦ hseq_mono.injective h)
    let diffFin : Finset ℕ := preFin.filter fun i ↦ α₁ (seq i) ≠ α₂ (seq i)
    have hdiff_ne : diffFin.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hne_i
      exact ⟨i₀, Finset.mem_filter.mpr
        ⟨Finset.mem_preimage.mpr (hmem_union _ hi₀), hi₀⟩⟩
    let M : ℕ := diffFin.max' hdiff_ne
    have hM_mem := Finset.max'_mem diffFin hdiff_ne
    have hM_ne : α₁ (seq M) ≠ α₂ (seq M) := (Finset.mem_filter.mp hM_mem).2
    have hmax : ∀ i : ℕ, M < i → α₁ (seq i) = α₂ (seq i) := fun i hi ↦ by
      by_contra hne_i
      have hle := Finset.le_max' diffFin i
        (Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (hmem_union _ hne_i), hne_i⟩)
      omega
    rcases lt_or_gt_of_ne hM_ne with hlt | hgt
    · exact lacunary_contra hε h0 hlac hseq_pos hseq_mono hS₂ hS₁ hj₁ (hn₂.trans hn₁.symm)
        M (fun i hi ↦ (hmax i hi).symm) hlt
    · exact lacunary_contra hε h0 hlac hseq_pos hseq_mono hS₁ hS₂ hj₂ (hn₁.trans hn₂.symm)
        M hmax hgt

/-- Concrete infinite lacunary witness `seq i = ((j : ℤ) + 2) ^ i` forming an infinite $B_j$ set
in `ℤ` for every `j : ℕ`. -/
theorem exists_lacunary_isAddSidonOfOrder (j : ℕ) :
    ∃ seq : ℕ → ℤ, StrictMono seq ∧ (∀ i : ℕ, 0 < seq i) ∧
      Set.IsAddSidonOfOrder (Set.range seq) j 1 := by
  let seq : ℕ → ℤ := fun i ↦ ((j : ℤ) + 2) ^ i
  have hbase : (1 : ℤ) < (j : ℤ) + 2 := by omega
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun i ↦ by
    dsimp only [seq]
    rw [pow_succ]
    have hpos : 0 < ((j : ℤ) + 2) ^ i := pow_pos (by omega) i
    nlinarith
  have hpos : ∀ i : ℕ, 0 < seq i := fun i ↦ pow_pos (by omega) i
  refine ⟨seq, hmono, hpos, isAddSidonOfOrder_range_of_lacunary (j := j) (ε := (j : ℝ))
    (by linarith) (by simp [seq]) fun i ↦ ?_⟩
  dsimp only [seq]
  rw [pow_succ]
  push_cast
  have hpos_r : (0 : ℝ) < ((j : ℝ) + 2) ^ i := by positivity
  linarith

end HigherSidonNorms

end Papers.arxiv_2112_13799
