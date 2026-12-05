module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05742.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pólya–Szegő Inequality and Degree-Product Equality Helpers

Formalization of Lemma 3.1 (``, Pólya–Szegő inequality) of `arXiv:2107.05742`
(`main.tex`), together with shared Cauchy–Schwarz and degree-product
helpers for the product and sum Nordhaus–Gaddum bounds, under standard Lean axioms inside
`Papers.arxiv_2107_05742`.

## Main declarations

- **Pólya–Szegő and Cauchy–Schwarz**:
  `sum_mul_sq_eq_sq_mul_sq_iff`, `polya_szego_inequality_finset`, `polya_szego_inequality`.
- **Shared real/degree helpers**:
  `cast_sub_one_nat`, `cast_sub_sub_one`, `card_verts_and_degrees_pos`,
  `prod_le_prod_nonneg_real`, `eq_of_prod_eq_of_le_nat`, `sum_eq_sum_iff_of_le_real`,
  `sqrtProdDeg`, `sqrtProdDeg_sq`, `sqrtProdDeg_mul_compl`, `degree_mul_compl_ge_minDegree`,
  `degree_mul_compl_ge_maxDegree`, `degree_mul_compl_eq_minDegree_iff`,
  `degree_mul_compl_eq_maxDegree_iff`, `isRegular_of_cross_prod_eq_of_lt_card`,
  `forall_degree_mul_compl_eq_minDegree_imp`, `forall_degree_mul_compl_eq_maxDegree_imp`,
  `forall_degree_mul_compl_eq_of_forall_prod_eq`, `prod_compl_eq_prod_sub`.

## Source correspondence

Corresponds to `main.tex`, Section 3 Lemma 3.1
(``, `lines 725–733`) and shared proof helpers for Theorems 3.2 and 3.3.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

/-! ### 1. Pólya–Szegő Inequality and Cauchy–Schwarz Equality -/

section PolyaSzego

private lemma two_mul_sq_mul_sq_sub_sum_mul_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    2 * ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s,
        (f i ^ 2 * g j ^ 2 - 2 * (f i * g i) * (f j * g j) + f j ^ 2 * g i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Equality holds in the finite Cauchy–Schwarz inequality if and only if all pairwise
cross-products `f i * g j = f j * g i` agree. -/
theorem sum_mul_sq_eq_sq_mul_sq_iff {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 = (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) ↔
      ∀ i ∈ s, ∀ j ∈ s, f i * g j = f j * g i := by
  have hle := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hlag := two_mul_sq_mul_sq_sub_sum_mul_sq s f g
  constructor
  · intro heq
    have hzero : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      at hzero
    intro i hi j hj
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (hzero i hi) j hj
    linarith [sq_eq_zero_iff.mp hinner]
  · intro hprop
    have hzero : ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [hprop i hi j hj, sub_self, sq, zero_mul]
    linarith

/-- **Pólya–Szegő inequality** over an arbitrary nonempty finite index set `s`. -/
theorem polya_szego_inequality_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b : ι → ℝ} {m₁ M₁ m₂ M₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ i ∈ s, m₁ ≤ a i ∧ a i ≤ M₁) (hb : ∀ i ∈ s, m₂ ≤ b i ∧ b i ≤ M₂) :
    ((∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2)) / (∑ i ∈ s, a i * b i) ^ 2 ≤
      (1 / 4 : ℝ) *
        (Real.sqrt ((M₁ * M₂) / (m₁ * m₂)) + Real.sqrt ((m₁ * m₂) / (M₁ * M₂))) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hm₁ ((ha i₀ hi₀).1.trans (ha i₀ hi₀).2)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hm₂ ((hb i₀ hi₀).1.trans (hb i₀ hi₀).2)
  have hterm : ∀ i ∈ s,
      (a i) ^ 2 * (m₂ * M₂) + (b i) ^ 2 * (m₁ * M₁) ≤ (M₁ * M₂ + m₁ * m₂) * (a i * b i) := by
    intro i hi
    obtain ⟨hma, hMa⟩ := ha i hi
    obtain ⟨hmb, hMb⟩ := hb i hi
    have h1 : 0 ≤ a i * M₂ - b i * m₁ := by nlinarith
    have h2 : 0 ≤ b i * M₁ - a i * m₂ := by nlinarith
    nlinarith
  let A : ℝ := ∑ i ∈ s, (a i) ^ 2
  let B : ℝ := ∑ i ∈ s, (b i) ^ 2
  let C : ℝ := ∑ i ∈ s, a i * b i
  have hsum : A * (m₂ * M₂) + B * (m₁ * M₁) ≤ (M₁ * M₂ + m₁ * m₂) * C := by
    calc A * (m₂ * M₂) + B * (m₁ * M₁)
        = ∑ i ∈ s, ((a i) ^ 2 * (m₂ * M₂) + (b i) ^ 2 * (m₁ * M₁)) := by
          simp_rw [A, B, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ ∑ i ∈ s, (M₁ * M₂ + m₁ * m₂) * (a i * b i) := Finset.sum_le_sum hterm
      _ = (M₁ * M₂ + m₁ * m₂) * C := by rw [← Finset.mul_sum]
  have hC_pos : 0 < C := lt_of_lt_of_le
    (mul_pos (lt_of_lt_of_le hm₁ (ha i₀ hi₀).1) (lt_of_lt_of_le hm₂ (hb i₀ hi₀).1))
    (Finset.single_le_sum (fun i hi ↦
      mul_nonneg (hm₁.le.trans (ha i hi).1) (hm₂.le.trans (hb i hi).1)) hi₀)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_sum := pow_le_pow_left₀ (by positivity : 0 ≤ A * (m₂ * M₂) + B * (m₁ * M₁)) hsum 2
  have hfour : 4 * (A * (m₂ * M₂)) * (B * (m₁ * M₁)) ≤ (A * (m₂ * M₂) + B * (m₁ * M₁)) ^ 2 := by
    linarith [sq_nonneg (A * (m₂ * M₂) - B * (m₁ * M₁))]
  have hdiv : (A * B) / C ^ 2 ≤ (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * (m₁ * m₂) * (M₁ * M₂)) := by
    rw [div_le_div_iff₀ (pow_pos hC_pos 2) (by positivity)]
    linarith [hfour, hsq_sum]
  have hp : 0 < M₁ * M₂ := mul_pos hM₁ hM₂
  have hq : 0 < m₁ * m₂ := mul_pos hm₁ hm₂
  have hmul : Real.sqrt ((M₁ * M₂) / (m₁ * m₂)) * Real.sqrt ((m₁ * m₂) / (M₁ * M₂)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hp.le hq.le),
      show ((M₁ * M₂) / (m₁ * m₂)) * ((m₁ * m₂) / (M₁ * M₂)) = 1 by field_simp [hp.ne', hq.ne'],
      Real.sqrt_one]
  refine hdiv.trans_eq ?_
  conv_rhs =>
    rw [add_sq, Real.sq_sqrt (div_nonneg hp.le hq.le), Real.sq_sqrt (div_nonneg hq.le hp.le),
      mul_assoc, hmul, mul_one]
  field_simp [hp.ne', hq.ne']
  ring

/-- **Pólya–Szegő inequality** for positive `r`-tuples bounded in `[m₁, M₁]` and `[m₂, M₂]`. -/
theorem polya_szego_inequality {r : ℕ} (hr : 1 ≤ r) {a b : Fin r → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ha : ∀ i, m₁ ≤ a i ∧ a i ≤ M₁)
    (hb : ∀ i, m₂ ≤ b i ∧ b i ≤ M₂) :
    ((∑ i : Fin r, (a i) ^ 2) * (∑ i : Fin r, (b i) ^ 2)) / (∑ i : Fin r, a i * b i) ^ 2 ≤
      (1 / 4 : ℝ) *
        (Real.sqrt ((M₁ * M₂) / (m₁ * m₂)) + Real.sqrt ((m₁ * m₂) / (M₁ * M₂))) ^ 2 :=
  polya_szego_inequality_finset ⟨⟨0, hr⟩, Finset.mem_univ _⟩ hm₁ hm₂
    (fun i _ ↦ ha i) (fun i _ ↦ hb i)

end PolyaSzego

/-! ### 2. Shared Degree-Product and Equality Helpers -/

section DegreeHelpers

variable {V : Type*}

/-- Real cast identity `((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1` for `1 ≤ n`. -/
lemma cast_sub_one_nat (n : ℕ) (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

/-- Real cast identity `(n : ℝ) - d - 1 = ((n - 1 - d : ℕ) : ℝ)` for `d + 1 ≤ n`. -/
lemma cast_sub_sub_one (n d : ℕ) (hd : d + 1 ≤ n) :
    (n - d - 1 : ℝ) = ((n - 1 - d : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by omega : d ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

/-- Basic order and degree positivity facts when both `G` and `Gᶜ` are connected and
`2 ≤ k ≤ Fintype.card V`. -/
lemma card_verts_and_degrees_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    4 ≤ Fintype.card V ∧ 1 ≤ G.minDegree ∧ G.minDegree ≤ G.maxDegree ∧
      G.maxDegree ≤ Fintype.card V - 2 ∧
      (∀ v : V, 0 < G.degree v) ∧ (∀ v : V, 0 < Fintype.card V - 1 - G.degree v) := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨hn4, hdeg.1, (G.minDegree_le_degree v₀).trans (G.degree_le_maxDegree v₀), hdeg.2,
    fun v ↦ degree_pos_of_connected hG hn2 v,
    fun v ↦ by rw [← G.degree_compl v]; exact degree_pos_of_connected hGc hn2 v⟩

/-- Monotonicity of finite products of nonnegative real-valued functions. -/
lemma prod_le_prod_nonneg_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih hfs fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg hfs) (hfa.trans (hle a (Finset.mem_insert_self a s)))

/-- If `f ≤ g` pointwise on `s` with `0 < f` and equal products, then `f = g` on `s` (for `ℕ`). -/
lemma eq_of_prod_eq_of_le_nat {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∏ i ∈ s, f i = ∏ i ∈ s, g i) {i : ι} (hi : i ∈ s) : f i = g i := by
  classical
  by_contra hne
  have h1 : f i * ∏ j ∈ s.erase i, f j < g i * ∏ j ∈ s.erase i, f j :=
    Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle i hi) hne)
      (Finset.prod_pos fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))
  have h2 : g i * ∏ j ∈ s.erase i, f j ≤ g i * ∏ j ∈ s.erase i, g j :=
    Nat.mul_le_mul_left _ (Finset.prod_le_prod fun j hj ↦ hle j (Finset.mem_of_mem_erase hj))
  have hlt : ∏ j ∈ s, f j < ∏ j ∈ s, g j := by
    rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase s g hi]
    exact h1.trans_le h2
  omega

/-- Equality of sums under pointwise real domination holds iff every term is equal. -/
lemma sum_eq_sum_iff_of_le_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hle : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i ↔ ∀ i ∈ s, f i = g i := by
  constructor
  · intro heq i hi
    by_contra hne
    have hlt := Finset.sum_lt_sum hle ⟨i, hi, lt_of_le_of_ne (hle i hi) hne⟩
    linarith
  · exact fun hall ↦ Finset.sum_congr rfl hall

/-- Square root of the product of vertex degrees in `G` over a vertex subset `S`. -/
noncomputable def sqrtProdDeg [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℝ := by
  classical
  exact Real.sqrt (∏ v ∈ S, (G.degree v : ℝ))

/-- Definitional formula for `sqrtProdDeg`. -/
lemma sqrtProdDeg_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    sqrtProdDeg G S = Real.sqrt (∏ v ∈ S, (G.degree v : ℝ)) := by
  simp only [sqrtProdDeg]
  congr!

/-- The square of `sqrtProdDeg G S` equals the product of real degrees on `S`. -/
@[simp]
lemma sqrtProdDeg_sq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    sqrtProdDeg G S ^ 2 = ∏ v ∈ S, (G.degree v : ℝ) := by
  rw [sqrtProdDeg_def, Real.sq_sqrt (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]

/-- Product of `sqrtProdDeg G S` and `sqrtProdDeg Gᶜ S`. -/
lemma sqrtProdDeg_mul_compl [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    sqrtProdDeg G S * sqrtProdDeg Gᶜ S =
      Real.sqrt (∏ v ∈ S, ((G.degree v : ℝ) * ((Fintype.card V - 1 - G.degree v : ℕ) : ℝ))) := by
  classical
  rw [sqrtProdDeg_def, sqrtProdDeg_def,
    ← Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), ← Finset.prod_mul_distrib]
  exact congrArg Real.sqrt (Finset.prod_congr rfl fun v _ ↦ by rw [G.degree_compl v])

/-- Minimum of `d * (n - 1 - d)` on `[δ, Δ]` when `Δ + δ ≤ n - 1` is attained at `δ`. -/
lemma degree_mul_compl_ge_minDegree {n δ Δ d : ℕ} (hn1 : 1 ≤ n) (hδ : δ ≤ d)
    (hd : d ≤ Δ) (hΔ : Δ ≤ n - 1) (hadd : Δ + δ ≤ n - 1) :
    δ * (n - 1 - δ) ≤ d * (n - 1 - d) := by
  have hdn : d ≤ n - 1 := hd.trans hΔ
  have hδn : δ ≤ n - 1 := hδ.trans hdn
  zify [hn1, hdn, hδn]
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ d - δ)
    (by omega : (0 : ℤ) ≤ (n : ℤ) - 1 - d - δ)]

/-- Minimum of `d * (n - 1 - d)` on `[δ, Δ]` when `n - 1 ≤ Δ + δ` is attained at `Δ`. -/
lemma degree_mul_compl_ge_maxDegree {n δ Δ d : ℕ} (hn1 : 1 ≤ n) (hδ : δ ≤ d)
    (hd : d ≤ Δ) (hΔ : Δ ≤ n - 1) (hadd : n - 1 ≤ Δ + δ) :
    Δ * (n - 1 - Δ) ≤ d * (n - 1 - d) := by
  have hdn : d ≤ n - 1 := hd.trans hΔ
  zify [hn1, hdn, hΔ]
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ Δ - d)
    (by omega : (0 : ℤ) ≤ (d : ℤ) + Δ - ((n : ℤ) - 1))]

/-- Equality condition in `degree_mul_compl_ge_minDegree`. -/
lemma degree_mul_compl_eq_minDegree_iff {n δ Δ d : ℕ} (hn1 : 1 ≤ n) (hδ : δ ≤ d)
    (hd : d ≤ Δ) (hΔ : Δ ≤ n - 1) (hadd : Δ + δ ≤ n - 1) :
    d * (n - 1 - d) = δ * (n - 1 - δ) ↔ d = δ ∨ (Δ + δ = n - 1 ∧ d = Δ) := by
  have hdn : d ≤ n - 1 := hd.trans hΔ
  have hδn : δ ≤ n - 1 := hδ.trans hdn
  constructor
  · intro h
    zify [hn1, hdn, hδn] at h
    have hfac : ((d : ℤ) - δ) * ((n : ℤ) - 1 - d - δ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
  · rintro (rfl | ⟨heq, rfl⟩)
    · rfl
    · rw [← heq, Nat.add_sub_cancel, Nat.add_sub_cancel_left, mul_comm]

/-- Equality condition in `degree_mul_compl_ge_maxDegree`. -/
lemma degree_mul_compl_eq_maxDegree_iff {n δ Δ d : ℕ} (hn1 : 1 ≤ n) (hδ : δ ≤ d)
    (hd : d ≤ Δ) (hΔ : Δ ≤ n - 1) (hadd : n - 1 ≤ Δ + δ) :
    d * (n - 1 - d) = Δ * (n - 1 - Δ) ↔ d = Δ ∨ (Δ + δ = n - 1 ∧ d = δ) := by
  have hdn : d ≤ n - 1 := hd.trans hΔ
  constructor
  · intro h
    zify [hn1, hdn, hΔ] at h
    have hfac : ((Δ : ℤ) - d) * ((d : ℤ) + Δ - ((n : ℤ) - 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
  · rintro (rfl | ⟨heq, rfl⟩)
    · rfl
    · rw [← heq, Nat.add_sub_cancel, Nat.add_sub_cancel_left, mul_comm]

/-- When `k < Fintype.card V`, proportionality of degree products and complement degree products
across all `k`-element vertex subsets forces `G` to be regular. -/
lemma isRegular_of_cross_prod_eq_of_lt_card [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k < Fintype.card V)
    (hcross : ∀ S₁ ∈ (Finset.univ : Finset V).powersetCard k,
      ∀ S₂ ∈ (Finset.univ : Finset V).powersetCard k,
        (∏ v ∈ S₁, G.degree v) * (∏ v ∈ S₂, (Fintype.card V - 1 - G.degree v)) =
          (∏ v ∈ S₂, G.degree v) * (∏ v ∈ S₁, (Fintype.card V - 1 - G.degree v))) :
    G.IsRegular := by
  classical
  have ⟨hn4, _, _, _, hdeg_pos, hcdeg_pos⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn.le
  obtain ⟨u₀⟩ := hG.nonempty
  refine ⟨G.degree u₀, fun v ↦ ?_⟩
  rcases eq_or_ne v u₀ with rfl | hne
  · rfl
  · have hsub : k - 1 ≤ ((Finset.univ : Finset V) \ {v, u₀}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hne]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsub
    have hvT : v ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTsub h)).2 (by simp)
    have huT : u₀ ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTsub h)).2 (by simp)
    have hcr := hcross (insert v T)
      (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hvT, hTcard]; omega⟩)
      (insert u₀ T)
      (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem huT, hTcard]; omega⟩)
    simp only [Finset.prod_insert hvT, Finset.prod_insert huT] at hcr
    have hTpos : 0 < (∏ w ∈ T, G.degree w) * (∏ w ∈ T, (Fintype.card V - 1 - G.degree w)) :=
      mul_pos (Finset.prod_pos fun w _ ↦ hdeg_pos w) (Finset.prod_pos fun w _ ↦ hcdeg_pos w)
    have hcr' :
        (G.degree v * (Fintype.card V - 1 - G.degree u₀)) *
            ((∏ w ∈ T, G.degree w) * (∏ w ∈ T, (Fintype.card V - 1 - G.degree w))) =
          (G.degree u₀ * (Fintype.card V - 1 - G.degree v)) *
            ((∏ w ∈ T, G.degree w) * (∏ w ∈ T, (Fintype.card V - 1 - G.degree w))) := by
      ring_nf at hcr ⊢
      exact hcr
    have hdeg_eq := Nat.mul_right_cancel hTpos hcr'
    zify [show 1 ≤ Fintype.card V by omega,
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts v),
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts u₀)] at hdeg_eq
    have hmul : ((G.degree v : ℤ) - G.degree u₀) * ((Fintype.card V : ℤ) - 1) = 0 := by linarith
    have hdiff := (mul_eq_zero.mp hmul).resolve_right (by omega : (Fintype.card V : ℤ) - 1 ≠ 0)
    omega

/-- Non-regular graphs attaining `d * (n - 1 - d) = δ * (n - 1 - δ)` everywhere with
`Δ + δ ≤ n - 1` have `Δ + δ = n - 1` and all degrees in `{δ, Δ}`. -/
lemma forall_degree_mul_compl_eq_minDegree_imp [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hadd : G.maxDegree + G.minDegree ≤ Fintype.card V - 1)
    (hnonreg : ¬ G.IsRegular)
    (hall : ∀ v : V,
      G.degree v * (Fintype.card V - 1 - G.degree v) =
        G.minDegree * (Fintype.card V - 1 - G.minDegree)) :
    G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
      ∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree := by
  rcases isEmpty_or_nonempty V with hempty | ⟨⟨v₀⟩⟩
  · exact absurd ⟨0, IsRegularOfDegree.of_isEmpty⟩ hnonreg
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  have hlt : G.minDegree < G.maxDegree :=
    lt_of_le_of_ne ((G.minDegree_le_degree w).trans (G.degree_le_maxDegree w))
      (fun h ↦ hnonreg ((isRegular_iff_minDegree_eq_maxDegree G).mpr h))
  have hΔ_le : G.maxDegree ≤ Fintype.card V - 1 :=
    hw ▸ Nat.le_sub_one_of_lt (G.degree_lt_card_verts w)
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hw_eq := (degree_mul_compl_eq_minDegree_iff hn1 (G.minDegree_le_degree w)
    (G.degree_le_maxDegree w) hΔ_le hadd).mp (hall w)
  rw [← hw] at hw_eq
  have hsum : G.maxDegree + G.minDegree = Fintype.card V - 1 := by
    rcases hw_eq with h1 | ⟨h1, _⟩ <;> [omega; exact h1]
  refine ⟨hsum, fun v ↦ ?_⟩
  rcases (degree_mul_compl_eq_minDegree_iff hn1 (G.minDegree_le_degree v)
    (G.degree_le_maxDegree v) hΔ_le hadd).mp (hall v) with h1 | ⟨_, h1⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- Non-regular graphs attaining `d * (n - 1 - d) = Δ * (n - 1 - Δ)` everywhere with
`n - 1 ≤ Δ + δ` have `Δ + δ = n - 1` and all degrees in `{δ, Δ}`. -/
lemma forall_degree_mul_compl_eq_maxDegree_imp [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hadd : Fintype.card V - 1 ≤ G.maxDegree + G.minDegree)
    (hnonreg : ¬ G.IsRegular)
    (hall : ∀ v : V,
      G.degree v * (Fintype.card V - 1 - G.degree v) =
        G.maxDegree * (Fintype.card V - 1 - G.maxDegree)) :
    G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
      ∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree := by
  rcases isEmpty_or_nonempty V with hempty | ⟨⟨v₀⟩⟩
  · exact absurd ⟨0, IsRegularOfDegree.of_isEmpty⟩ hnonreg
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  have hlt : G.minDegree < G.maxDegree :=
    lt_of_le_of_ne ((G.minDegree_le_degree u).trans (G.degree_le_maxDegree u))
      (fun h ↦ hnonreg ((isRegular_iff_minDegree_eq_maxDegree G).mpr h))
  have hΔ_le : G.maxDegree ≤ Fintype.card V - 1 :=
    hw ▸ Nat.le_sub_one_of_lt (G.degree_lt_card_verts w)
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hu_eq := (degree_mul_compl_eq_maxDegree_iff hn1 (G.minDegree_le_degree u)
    (G.degree_le_maxDegree u) hΔ_le hadd).mp (hall u)
  rw [← hu] at hu_eq
  have hsum : G.maxDegree + G.minDegree = Fintype.card V - 1 := by
    rcases hu_eq with h1 | ⟨h1, _⟩ <;> [omega; exact h1]
  refine ⟨hsum, fun v ↦ ?_⟩
  rcases (degree_mul_compl_eq_maxDegree_iff hn1 (G.minDegree_le_degree v)
    (G.degree_le_maxDegree v) hΔ_le hadd).mp (hall v) with h1 | ⟨_, h1⟩
  · exact Or.inr h1
  · exact Or.inl h1

/-- Pointwise extraction of `d * (n - 1 - d) = d₀ * (n - 1 - d₀)` from `k`-subset products. -/
lemma forall_degree_mul_compl_eq_of_forall_prod_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k d₀ : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (hd₀_pos : 0 < d₀) (hd₀_le : d₀ + 2 ≤ Fintype.card V)
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v))
    (hprod : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      ∏ v ∈ S, G.degree v * (Fintype.card V - 1 - G.degree v) =
        ∏ _v ∈ S, (d₀ * (Fintype.card V - 1 - d₀))) :
    ∀ v : V, G.degree v * (Fintype.card V - 1 - G.degree v) = d₀ * (Fintype.card V - 1 - d₀) := by
  classical
  intro v
  have hsub_v : k - 1 ≤ (Finset.univ.erase v : Finset V).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  obtain ⟨T, hTv, hTcard⟩ := Finset.exists_subset_card_eq hsub_v
  have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hTv h)).1 rfl
  have hS : insert v T ∈ (Finset.univ : Finset V).powersetCard k := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hvT, hTcard]; omega⟩
  have hsub_pos : 0 < Fintype.card V - 1 - d₀ := by omega
  exact (eq_of_prod_eq_of_le_nat (insert v T) (fun _ _ ↦ mul_pos hd₀_pos hsub_pos)
    (fun w _ ↦ hd₀ w) (hprod _ hS).symm (Finset.mem_insert_self v T)).symm

/-- Complement degree product expansion on `S : Finset V`. -/
lemma prod_compl_eq_prod_sub [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (S : Finset V) :
    ∏ v ∈ S, Gᶜ.degree v = ∏ v ∈ S, (Fintype.card V - 1 - G.degree v) :=
  Finset.prod_congr rfl fun v _ ↦ G.degree_compl v

end DegreeHelpers

end Papers.arxiv_2107_05742

end
