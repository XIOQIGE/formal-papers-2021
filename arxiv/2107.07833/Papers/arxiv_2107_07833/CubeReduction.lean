module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypercube Embedding, Pivot-Minor Calculus, and Exact FKN on $S_n$

Section 2.2 hypercube reduction `cubeEmbed`, pivot-minor representation
`sum_permCoord_eq_pivot_rectMinor`, pair-slot expectation formulas, and Theorem 2.8
(Ellis–Friedgut–Pilpel) on `Equiv.Perm (Fin n)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.rectMinor`,
  `Papers.arxiv_2107_07833.sum_permCoord_eq_pivot_rectMinor`:
  $2 \times 2$ rectangular minors and pivot-minor reparametrization of linear functions on $S_n$.
- `Papers.arxiv_2107_07833.pairSwapPerm`, `Papers.arxiv_2107_07833.cubeEmbed`,
  `Papers.arxiv_2107_07833.mem_range_cubeEmbed_iff`,
  `Papers.arxiv_2107_07833.symExpect_cubeEmbed`,
  `Papers.arxiv_2107_07833.symProb_cubeEmbed`,
  `Papers.arxiv_2107_07833.cubeEmbedOffset`,
  `Papers.arxiv_2107_07833.linear_comp_cubeEmbed`,
  `Papers.arxiv_2107_07833.symExpect_perm_pair`,
  `Papers.arxiv_2107_07833.symExpect_sum_pair_slots`: Section 2.2 hypercube reduction and
  pair-slot uniform expectations.
- `Papers.arxiv_2107_07833.thm_efp`: Theorem 2.8 (Ellis–Friedgut–Pilpel) on
  `Equiv.Perm (Fin n)`.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 2.2: `rectMinor`, `pairSwapPerm`, `cubeEmbed`,
    `mem_range_cubeEmbed_iff`, `symExpect_cubeEmbed`, `symProb_cubeEmbed`, `cubeEmbedOffset`,
    `linear_comp_cubeEmbed`, `symExpect_perm_pair`, `symExpect_sum_pair_slots`.
  - Section 2.3 (lines 378–386): `sum_permCoord_eq_pivot_rectMinor`.
  - Theorem 2.8: `thm_efp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Rectangular Minors and Pivot Reparametrization -/

section RectMinors

/-- The $2 \times 2$ rectangular minor
$c_{i_1, j_1} + c_{i_2, j_2} - c_{i_1, j_2} - c_{i_2, j_1}$. -/
def rectMinor {n : ℕ} (c : Fin n → Fin n → ℝ) (i₁ i₂ j₁ j₂ : Fin n) : ℝ :=
  c i₁ j₁ + c i₂ j₂ - c i₁ j₂ - c i₂ j₁

/-- Definitional unfolding of `rectMinor`. -/
theorem rectMinor_def {n : ℕ} (c : Fin n → Fin n → ℝ) :
    rectMinor c = fun i₁ i₂ j₁ j₂ ↦ c i₁ j₁ + c i₂ j₂ - c i₁ j₂ - c i₂ j₁ := by rfl

@[grind =] theorem rectMinor_apply {n : ℕ} (c : Fin n → Fin n → ℝ) (i₁ i₂ j₁ j₂ : Fin n) :
    rectMinor c i₁ i₂ j₁ j₂ = c i₁ j₁ + c i₂ j₂ - c i₁ j₂ - c i₂ j₁ := by rfl

@[simp, grind =] theorem rectMinor_self_left {n : ℕ} (c : Fin n → Fin n → ℝ)
    (i j₁ j₂ : Fin n) : rectMinor c i i j₁ j₂ = 0 := by
  rw [rectMinor_apply]; ring

@[simp, grind =] theorem rectMinor_self_right {n : ℕ} (c : Fin n → Fin n → ℝ)
    (i₁ i₂ j : Fin n) : rectMinor c i₁ i₂ j j = 0 := by
  rw [rectMinor_apply]; ring

theorem rectMinor_swap_left {n : ℕ} (c : Fin n → Fin n → ℝ) (i₁ i₂ j₁ j₂ : Fin n) :
    rectMinor c i₂ i₁ j₁ j₂ = -rectMinor c i₁ i₂ j₁ j₂ := by
  rw [rectMinor_apply, rectMinor_apply]; ring

theorem rectMinor_swap_right {n : ℕ} (c : Fin n → Fin n → ℝ) (i₁ i₂ j₁ j₂ : Fin n) :
    rectMinor c i₁ i₂ j₂ j₁ = -rectMinor c i₁ i₂ j₁ j₂ := by
  rw [rectMinor_apply, rectMinor_apply]; ring

/-- Pivot-minor reparametrization of any linear form $\sum_{i, j} c_{i, j} x_{i, j}(\pi)$ around a
fixed pivot $(i_1, j_1) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
theorem sum_permCoord_eq_pivot_rectMinor {n : ℕ} (c : Fin n → Fin n → ℝ) (i₁ j₁ : Fin n)
    (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, c i j * permCoord i j π) =
      (-(n : ℝ) * c i₁ j₁ + (∑ j : Fin n, c i₁ j) + (∑ i : Fin n, c i j₁)) +
        ∑ i : Fin n, ∑ j : Fin n, rectMinor c i₁ i j₁ j * permCoord i j π := by
  have hterm : (∑ i : Fin n, ∑ j : Fin n, rectMinor c i₁ i j₁ j * permCoord i j π) =
      (∑ i : Fin n, ∑ j : Fin n, c i₁ j₁ * permCoord i j π) +
        (∑ i : Fin n, ∑ j : Fin n, c i j * permCoord i j π) -
        (∑ i : Fin n, ∑ j : Fin n, c i₁ j * permCoord i j π) -
        (∑ i : Fin n, ∑ j : Fin n, c i j₁ * permCoord i j π) := by
    simp_rw [rectMinor_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h00 : (∑ i : Fin n, ∑ j : Fin n, c i₁ j₁ * permCoord i j π) = (n : ℝ) * c i₁ j₁ := by
    simp_rw [← Finset.mul_sum, sum_permCoord_right]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrow : (∑ i : Fin n, ∑ j : Fin n, c i₁ j * permCoord i j π) = ∑ j : Fin n, c i₁ j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_permCoord_left, mul_one]
  have hcol : (∑ i : Fin n, ∑ j : Fin n, c i j₁ * permCoord i j π) = ∑ i : Fin n, c i j₁ := by
    simp_rw [← Finset.mul_sum, sum_permCoord_right, mul_one]
  rw [hterm, h00, hrow, hcol]
  ring

end RectMinors

/-! ### Section 2.2 Hypercube Embedding and Pair-Slot Expectations -/

section CubeEmbedding

private def pairSwapIndex (n : ℕ) (x : Fin (n / 2) → Bool) (k : Fin n) : Fin n :=
  if h : k.1 / 2 < n / 2 then
    if x ⟨k.1 / 2, h⟩ then k
    else ⟨2 * (k.1 / 2) + (1 - k.1 % 2), by omega⟩
  else k

private lemma pairSwapIndex_involutive (n : ℕ) (x : Fin (n / 2) → Bool) :
    Function.Involutive (pairSwapIndex n x) := fun k ↦ by
  by_cases h : k.1 / 2 < n / 2
  · by_cases hx : x ⟨k.1 / 2, h⟩ = true
    · have hk1 : pairSwapIndex n x k = k := by simp [pairSwapIndex, h, hx]
      rw [hk1, hk1]
    · have hxf : x ⟨k.1 / 2, h⟩ = false := Bool.eq_false_iff.mpr hx
      have hk1 : pairSwapIndex n x k = ⟨2 * (k.1 / 2) + (1 - k.1 % 2), by omega⟩ := by
        simp [pairSwapIndex, h, hxf]
      have h' : (2 * (k.1 / 2) + (1 - k.1 % 2)) / 2 < n / 2 := by omega
      have hfin : (⟨(2 * (k.1 / 2) + (1 - k.1 % 2)) / 2, h'⟩ : Fin (n / 2)) = ⟨k.1 / 2, h⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hk1]
      simp only [pairSwapIndex, h', ↓reduceDIte, hfin, hxf, Bool.false_eq_true, ↓reduceIte,
        Fin.ext_iff]
      rcases Nat.mod_two_eq_zero_or_one k.1 with hm | hm <;> omega
  · simp [pairSwapIndex, h]

/-- Adjacent-pair permutation on `Fin n` controlled by $x : \mathrm{Fin}\,(n / 2) \to
\mathrm{Bool}$: for each $t < \lfloor n / 2 \rfloor$, fixes $(2t, 2t + 1)$ when $x_t =
\mathrm{true}$ and swaps $2t \leftrightarrow 2t + 1$ when $x_t = \mathrm{false}$. -/
def pairSwapPerm (n : ℕ) (x : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) :=
  (pairSwapIndex_involutive n x).toPerm (pairSwapIndex n x)

theorem pairSwapPerm_apply_even (n : ℕ) (x : Fin (n / 2) → Bool) (t : Fin (n / 2)) :
    pairSwapPerm n x ⟨2 * t.1, by omega⟩ =
      if x t then ⟨2 * t.1, by omega⟩ else ⟨2 * t.1 + 1, by omega⟩ := by
  change pairSwapIndex n x ⟨2 * t.1, by omega⟩ = _
  dsimp [pairSwapIndex]
  have h : (2 * t.1) / 2 < n / 2 := by omega
  simp only [h, ↓reduceDIte]
  have ht : (⟨(2 * t.1) / 2, h⟩ : Fin (n / 2)) = t := Fin.ext (by dsimp only; omega)
  rw [ht]
  cases x t <;> simp

theorem pairSwapPerm_apply_odd (n : ℕ) (x : Fin (n / 2) → Bool) (t : Fin (n / 2)) :
    pairSwapPerm n x ⟨2 * t.1 + 1, by omega⟩ =
      if x t then ⟨2 * t.1 + 1, by omega⟩ else ⟨2 * t.1, by omega⟩ := by
  change pairSwapIndex n x ⟨2 * t.1 + 1, by omega⟩ = _
  dsimp [pairSwapIndex]
  have h : (2 * t.1 + 1) / 2 < n / 2 := by omega
  simp only [h, ↓reduceDIte]
  have ht : (⟨(2 * t.1 + 1) / 2, h⟩ : Fin (n / 2)) = t := Fin.ext (by dsimp only; omega)
  rw [ht]
  cases x t <;> simp [Fin.ext_iff]
  omega

theorem pairSwapPerm_apply_of_not_lt (n : ℕ) (x : Fin (n / 2) → Bool) {k : Fin n}
    (hk : ¬ k.1 / 2 < n / 2) : pairSwapPerm n x k = k := by
  change pairSwapIndex n x k = k
  simp [pairSwapIndex, hk]

/-- Section 2.2 hypercube embedding $\{0, 1\}^{\lfloor n / 2 \rfloor} \hookrightarrow S_n$ sending
$x$ to the permutation mapping $(a(2t), a(2t + 1))$ to $(b(2t), b(2t + 1))$ when $x_t =
\mathrm{true}$ and to $(b(2t + 1), b(2t))$ when $x_t = \mathrm{false}$ (and mapping $a(n - 1)$ to
$b(n - 1)$ when $n$ is odd). -/
def cubeEmbed {n : ℕ} (a b : Equiv.Perm (Fin n)) (x : Fin (n / 2) → Bool) :
    Equiv.Perm (Fin n) :=
  a.symm.trans ((pairSwapPerm n x).trans b)

/-- Definitional unfolding of `cubeEmbed`. -/
theorem cubeEmbed_def {n : ℕ} (a b : Equiv.Perm (Fin n)) (x : Fin (n / 2) → Bool) :
    cubeEmbed a b x = a.symm.trans ((pairSwapPerm n x).trans b) := by rfl

@[simp, grind =] theorem cubeEmbed_apply {n : ℕ} (a b : Equiv.Perm (Fin n))
    (x : Fin (n / 2) → Bool) (k : Fin n) :
    cubeEmbed a b x (a k) = b (pairSwapPerm n x k) := by
  simp [cubeEmbed_def]

theorem cubeEmbed_apply_even {n : ℕ} (a b : Equiv.Perm (Fin n)) (x : Fin (n / 2) → Bool)
    (t : Fin (n / 2)) :
    cubeEmbed a b x (a ⟨2 * t.1, by omega⟩) =
      if x t then b ⟨2 * t.1, by omega⟩ else b ⟨2 * t.1 + 1, by omega⟩ := by
  rw [cubeEmbed_apply, pairSwapPerm_apply_even]
  cases x t <;> rfl

theorem cubeEmbed_apply_odd {n : ℕ} (a b : Equiv.Perm (Fin n)) (x : Fin (n / 2) → Bool)
    (t : Fin (n / 2)) :
    cubeEmbed a b x (a ⟨2 * t.1 + 1, by omega⟩) =
      if x t then b ⟨2 * t.1 + 1, by omega⟩ else b ⟨2 * t.1, by omega⟩ := by
  rw [cubeEmbed_apply, pairSwapPerm_apply_odd]
  cases x t <;> rfl

theorem cubeEmbed_apply_odd_tail {n : ℕ} (hn : n % 2 = 1) (a b : Equiv.Perm (Fin n))
    (x : Fin (n / 2) → Bool) :
    cubeEmbed a b x (a ⟨n - 1, by omega⟩) = b ⟨n - 1, by omega⟩ := by
  rw [cubeEmbed_apply, pairSwapPerm_apply_of_not_lt n x (by dsimp; omega)]

/-- For fixed $a, b \in S_n$, the hypercube embedding `cubeEmbed a b` is injective. -/
theorem cubeEmbed_injective {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    Function.Injective (cubeEmbed a b) := by
  intro x y hxy
  ext t
  have hev := congrArg (fun π : Equiv.Perm (Fin n) ↦ π (a ⟨2 * t.1, by omega⟩)) hxy
  rw [cubeEmbed_apply_even, cubeEmbed_apply_even] at hev
  cases hx : x t <;> cases hy : y t
  · rfl
  · rw [hx, hy] at hev
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    have hidx := Fin.mk.inj (b.injective hev)
    omega
  · rw [hx, hy] at hev
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    have hidx := Fin.mk.inj (b.injective hev)
    omega
  · rfl

/-- Exact characterization of the image $S_{a, b} = \mathrm{range}(\mathrm{cubeEmbed}\,a\,b)$ as the
set of permutations mapping $\{a(2t), a(2t + 1)\}$ onto $\{b(2t), b(2t + 1)\}$ for every
$t < \lfloor n / 2 \rfloor$. -/
theorem mem_range_cubeEmbed_iff {n : ℕ} {a b π : Equiv.Perm (Fin n)} :
    π ∈ Set.range (cubeEmbed a b) ↔
      ∀ t : Fin (n / 2),
        ({π (a ⟨2 * t.1, by omega⟩), π (a ⟨2 * t.1 + 1, by omega⟩)} : Finset (Fin n)) =
          {b ⟨2 * t.1, by omega⟩, b ⟨2 * t.1 + 1, by omega⟩} := by
  refine ⟨?_, fun hblocks ↦ ?_⟩
  · rintro ⟨x, rfl⟩ t
    rw [cubeEmbed_apply_even, cubeEmbed_apply_odd]
    cases x t <;> simp [Finset.pair_comm]
  · let x : Fin (n / 2) → Bool := fun t ↦
      decide (π (a ⟨2 * t.1, by omega⟩) = b ⟨2 * t.1, by omega⟩)
    refine ⟨x, ?_⟩
    have hpaired : ∀ k : Fin n, k.1 / 2 < n / 2 → cubeEmbed a b x (a k) = π (a k) := by
      intro k hk
      let t : Fin (n / 2) := ⟨k.1 / 2, hk⟩
      have hbt := hblocks t
      have hne_dom : (a ⟨2 * t.1, by omega⟩ : Fin n) ≠ a ⟨2 * t.1 + 1, by omega⟩ := fun e ↦ by
        have := Fin.mk.inj (a.injective e); omega
      have hne_π : π (a ⟨2 * t.1, by omega⟩) ≠ π (a ⟨2 * t.1 + 1, by omega⟩) :=
        π.injective.ne hne_dom
      have hev_mem : π (a ⟨2 * t.1, by omega⟩) = b ⟨2 * t.1, by omega⟩ ∨
          π (a ⟨2 * t.1, by omega⟩) = b ⟨2 * t.1 + 1, by omega⟩ := by
        simpa using (Finset.ext_iff.mp hbt (π (a ⟨2 * t.1, by omega⟩))).mp (by simp)
      have hodd_mem : π (a ⟨2 * t.1 + 1, by omega⟩) = b ⟨2 * t.1, by omega⟩ ∨
          π (a ⟨2 * t.1 + 1, by omega⟩) = b ⟨2 * t.1 + 1, by omega⟩ := by
        simpa using (Finset.ext_iff.mp hbt (π (a ⟨2 * t.1 + 1, by omega⟩))).mp (by simp)
      have heven_eq : cubeEmbed a b x (a ⟨2 * t.1, by omega⟩) = π (a ⟨2 * t.1, by omega⟩) := by
        rw [cubeEmbed_apply_even]
        rcases hev_mem with h0 | h1
        · simp [x, h0]
        · have hnot0 : π (a ⟨2 * t.1, by omega⟩) ≠ b ⟨2 * t.1, by omega⟩ := by
            rw [h1]; intro e; have := Fin.mk.inj (b.injective e); omega
          simp [x, h1]
      have hodd_eq : cubeEmbed a b x (a ⟨2 * t.1 + 1, by omega⟩) =
          π (a ⟨2 * t.1 + 1, by omega⟩) := by
        rw [cubeEmbed_apply_odd]
        rcases hev_mem with h0 | h1
        · have h1' : π (a ⟨2 * t.1 + 1, by omega⟩) = b ⟨2 * t.1 + 1, by omega⟩ :=
            hodd_mem.resolve_left fun e ↦ hne_π (h0.trans e.symm)
          simp [x, h0, h1']
        · have hnot0 : π (a ⟨2 * t.1, by omega⟩) ≠ b ⟨2 * t.1, by omega⟩ := by
            rw [h1]; intro e; have := Fin.mk.inj (b.injective e); omega
          have h0' : π (a ⟨2 * t.1 + 1, by omega⟩) = b ⟨2 * t.1, by omega⟩ :=
            hodd_mem.resolve_right fun e ↦ hne_π (h1.trans e.symm)
          simp [x, hnot0, h0']
      rcases show k = ⟨2 * t.1, by omega⟩ ∨ k = ⟨2 * t.1 + 1, by omega⟩ by
          rcases Nat.mod_two_eq_zero_or_one k.1 with hm | hm
          · exact Or.inl (Fin.ext (by dsimp [t]; omega))
          · exact Or.inr (Fin.ext (by dsimp [t]; omega))
        with hk_eq | hk_eq <;> rw [hk_eq]
      · exact heven_eq
      · exact hodd_eq
    suffices hall : ∀ k : Fin n, cubeEmbed a b x (a k) = π (a k) from
      Equiv.ext fun z ↦ by simpa using hall (a.symm z)
    intro k
    by_cases hk : k.1 / 2 < n / 2
    · exact hpaired k hk
    · obtain ⟨w, hw⟩ := a.surjective (π.symm (cubeEmbed a b x (a k)))
      have hwk : cubeEmbed a b x (a k) = π (a w) := by
        have := congrArg π hw; simpa using this.symm
      by_cases hw_lt : w.1 / 2 < n / 2
      · exfalso
        have hce := (hpaired w hw_lt).trans hwk.symm
        have hk_eq_w : k = w := a.injective ((cubeEmbed a b x).injective hce.symm)
        exact hk (hk_eq_w ▸ hw_lt)
      · have hk_eq_w : k = w := Fin.ext (by omega)
        exact hk_eq_w ▸ hwk

/-- Sampling $a, b \in S_n$ uniformly and $x \in \{0, 1\}^{\lfloor n / 2 \rfloor}$ uniformly
yields a uniformly random permutation $\pi \in S_n$. -/
theorem symExpect_cubeEmbed {n : ℕ} (φ : Equiv.Perm (Fin n) → ℝ) :
    symExpect (fun a ↦ symExpect (fun b ↦ cubeExpect (fun x ↦ φ (cubeEmbed a b x)))) =
      symExpect φ := by
  have hb_unif : ∀ (a : Equiv.Perm (Fin n)) (x : Fin (n / 2) → Bool),
      symExpect (fun b ↦ φ (cubeEmbed a b x)) = symExpect φ := fun a x ↦ by
    have heq : (fun b : Equiv.Perm (Fin n) ↦ φ (cubeEmbed a b x)) =
        fun b ↦ φ (b * (pairSwapPerm n x * a⁻¹)) :=
      funext fun b ↦ congrArg φ (Equiv.ext fun z ↦ by simp [cubeEmbed_def, Equiv.Perm.mul_apply])
    rw [heq, symExpect_mul_right]
  have hswap : ∀ a : Equiv.Perm (Fin n),
      symExpect (fun b ↦ cubeExpect (fun x ↦ φ (cubeEmbed a b x))) =
        cubeExpect (fun x ↦ symExpect (fun b ↦ φ (cubeEmbed a b x))) := fun a ↦ by
    simp only [symExpect_apply, cubeExpect_def, div_eq_inv_mul]
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact mul_left_comm _ _ _
  simp_rw [hswap, hb_unif, cubeExpect_const, symExpect_const]

/-- Uniform probability version of `symExpect_cubeEmbed`: sampling $a, b \in S_n$ uniformly and
$x \in \{0, 1\}^{\lfloor n / 2 \rfloor}$ uniformly yields event probability $\mathbb{P}[P]$. -/
theorem symProb_cubeEmbed {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) :
    symExpect (fun a ↦ symExpect (fun b ↦ cubeProb (fun x ↦ P (cubeEmbed a b x)))) =
      symProb P := by
  classical
  simpa only [symProb_def, cubeProb_def] using
    symExpect_cubeEmbed (fun π : Equiv.Perm (Fin n) ↦ if P π then (1 : ℝ) else 0)

private lemma sum_fin_pair_split {n : ℕ} (g : Fin n → ℝ) :
    (∑ k : Fin n, g k) =
      (∑ t : Fin (n / 2), (g ⟨2 * t.1, by omega⟩ + g ⟨2 * t.1 + 1, by omega⟩)) +
        if h : n % 2 = 1 then g ⟨n - 1, by omega⟩ else 0 := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 / 2 < n / 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 / 2 < n / 2)]
  congr 1
  · have heq : (∑ k ∈ S₀, g k) = ∑ p : Fin (n / 2) × Bool,
        g ⟨2 * p.1.1 + (if p.2 then 0 else 1), by split_ifs; all_goals omega⟩ := by
      refine (Finset.sum_bij
        (fun p _ ↦ (⟨2 * p.1.1 + (if p.2 then 0 else 1), by split_ifs; all_goals omega⟩ : Fin n))
        (fun p _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by (cases p.2 <;> simp); omega⟩)
        ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro p₁ _ p₂ _ h
        have hv := congrArg Fin.val h; dsimp at hv
        rcases p₁ with ⟨i₁, b₁⟩; rcases p₂ with ⟨i₂, b₂⟩
        cases b₁ <;> cases b₂ <;> simp at hv
        · exact Prod.ext (Fin.ext (by omega)) rfl
        · omega
        · omega
        · exact Prod.ext (Fin.ext (by omega)) rfl
      · intro k hk
        have hk_lt : k.1 / 2 < n / 2 := (Finset.mem_filter.mp hk).2
        refine ⟨(⟨k.1 / 2, hk_lt⟩, decide (k.1 % 2 = 0)), Finset.mem_univ _, Fin.ext ?_⟩
        rcases Nat.mod_two_eq_zero_or_one k.1 with hm | hm <;> simp [hm] <;> omega
    rw [heq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
  · by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      refine Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun k hk hne ↦ ?_) (fun hm ↦ ?_)
      · exfalso
        have hk' := (Finset.mem_filter.mp hk).2
        apply hne; exact Fin.ext (by dsimp only; omega)
      · exfalso
        exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    · simp only [hodd, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exfalso
      have hk' := (Finset.mem_filter.mp hk).2
      omega

/-- Constant term of the linear form $\sum_{i, j} c_{i, j} x_{i, j}(\mathrm{cubeEmbed}\,a\,b\,x)$
at $x = (0, \dots, 0)$. -/
def cubeEmbedOffset {n : ℕ} (c : Fin n → Fin n → ℝ) (a b : Equiv.Perm (Fin n)) : ℝ :=
  (∑ t : Fin (n / 2),
    (c (a ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) +
     c (a ⟨2 * t.1 + 1, by omega⟩) (b ⟨2 * t.1, by omega⟩))) +
  if _h : n % 2 = 1 then c (a ⟨n - 1, by omega⟩) (b ⟨n - 1, by omega⟩) else 0

/-- Restriction of a linear function $f(\pi) = \sum_{i, j} c_{i, j} x_{i, j}(\pi)$ along
`cubeEmbed a b` is an affine function on $\{0, 1\}^{\lfloor n / 2 \rfloor}$ with slopes
`rectMinor c (a (2t)) (a (2t + 1)) (b (2t)) (b (2t + 1))`. -/
theorem linear_comp_cubeEmbed {n : ℕ} (c : Fin n → Fin n → ℝ) (a b : Equiv.Perm (Fin n))
    (x : Fin (n / 2) → Bool) :
    (∑ i : Fin n, ∑ j : Fin n, c i j * permCoord i j (cubeEmbed a b x)) =
      cubeEmbedOffset c a b +
        ∑ t : Fin (n / 2),
          rectMinor c (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) * cubeCoord01 t x := by
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, c i j * permCoord i j (cubeEmbed a b x)) =
      ∑ k : Fin n, c (a k) (cubeEmbed a b x (a k)) := by
    have h1 : ∀ i : Fin n, (∑ j : Fin n, c i j * permCoord i j (cubeEmbed a b x)) =
        c i (cubeEmbed a b x i) := fun i ↦ by
      classical
      rw [Finset.sum_eq_single (cubeEmbed a b x i)
        (fun j _ hj ↦ by simp [permCoord_of_ne hj.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), permCoord_apply_self, mul_one]
    simp_rw [h1]
    exact (Fintype.sum_equiv a (fun k ↦ c (a k) (cubeEmbed a b x (a k)))
      (fun i ↦ c i (cubeEmbed a b x i)) fun _ ↦ rfl).symm
  rw [hdiag, sum_fin_pair_split]
  dsimp [cubeEmbedOffset]
  have hpair : ∑ t : Fin (n / 2),
      (c (a ⟨2 * t.1, by omega⟩) (cubeEmbed a b x (a ⟨2 * t.1, by omega⟩)) +
       c (a ⟨2 * t.1 + 1, by omega⟩) (cubeEmbed a b x (a ⟨2 * t.1 + 1, by omega⟩))) =
      (∑ t : Fin (n / 2),
        (c (a ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) +
         c (a ⟨2 * t.1 + 1, by omega⟩) (b ⟨2 * t.1, by omega⟩))) +
      ∑ t : Fin (n / 2),
        rectMinor c (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩) * cubeCoord01 t x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [cubeEmbed_apply_even, cubeEmbed_apply_odd, cubeCoord01_def, rectMinor_apply]
    cases x t <;> simp
  rw [hpair]
  by_cases hodd : n % 2 = 1
  · simp [hodd, cubeEmbed_apply_odd_tail hodd]; ring
  · simp [hodd]

/-- Uniform expectation of $g(a(u), a(v))$ for distinct $u \neq v \in \mathrm{Fin}\,n$ over
$a \in S_n$. -/
theorem symExpect_perm_pair {n : ℕ} (_hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v)
    (g : Fin n → Fin n → ℝ) :
    symExpect (fun a : Equiv.Perm (Fin n) ↦ g (a u) (a v)) =
      (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, g i₁ i₂) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hpt : ∀ a : Equiv.Perm (Fin n),
      g (a u) (a v) = ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        g i₁ i₂ * (permCoord u i₁ a * permCoord v i₂ a) := fun a ↦ by
    rw [Finset.sum_eq_single (a u) (fun i₁ _ hi₁ ↦ by
        refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
        rw [permCoord_of_ne hi₁.symm, zero_mul, mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have hauv : a v ∈ Finset.univ.erase (a u) :=
      Finset.mem_erase.mpr ⟨(a.injective.ne huv).symm, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (a v) (fun i₂ _ hi₂ ↦ by
        rw [permCoord_of_ne hi₂.symm, mul_zero, mul_zero])
      (fun hm ↦ absurd hauv hm), permCoord_apply_self, permCoord_apply_self, mul_one, mul_one]
  simp_rw [hpt, symExpect_sum]
  have hterm : ∀ i₁ : Fin n, ∀ i₂ ∈ Finset.univ.erase i₁,
      symExpect (fun a : Equiv.Perm (Fin n) ↦ g i₁ i₂ * (permCoord u i₁ a * permCoord v i₂ a)) =
        g i₁ i₂ / ((n : ℝ) * ((n : ℝ) - 1)) := fun i₁ i₂ hi₂ ↦ by
    rw [symExpect_smul, symExpect_permCoord_mul_of_ne huv (Finset.ne_of_mem_erase hi₂).symm,
      Fintype.card_fin, mul_one_div]
  simp_rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl (hterm i₁), div_eq_mul_inv,
    ← Finset.sum_mul]

/-- Averaging a $4$-index weight over the $\lfloor n / 2 \rfloor$ pair slots of two independent
random permutations $a, b \in S_n$ yields $\lfloor n / 2 \rfloor$ times the average over distinct
$(i_1 \neq i_2, j_1 \neq j_2)$. -/
theorem symExpect_sum_pair_slots {n : ℕ} (hn : 2 ≤ n)
    (w : Fin n → Fin n → Fin n → Fin n → ℝ) :
    symExpect (fun a ↦ symExpect (fun b ↦ ∑ t : Fin (n / 2),
      w (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
        (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩))) =
      ((n / 2 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 *
        ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂ := by
  have hn0 : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ne_of_gt (by nlinarith)
  have hslot : ∀ t : Fin (n / 2),
      symExpect (fun a ↦ symExpect (fun b ↦
        w (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩))) =
        (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) /
            ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := fun t ↦ by
    have huv : (⟨2 * t.1, by omega⟩ : Fin n) ≠ ⟨2 * t.1 + 1, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    have hb : ∀ a : Equiv.Perm (Fin n),
        symExpect (fun b ↦ w (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) =
          (∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
            w (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) j₁ j₂) /
              ((n : ℝ) * ((n : ℝ) - 1)) := fun a ↦
      symExpect_perm_pair hn huv _
    simp_rw [hb, div_eq_inv_mul, symExpect_smul]
    rw [symExpect_perm_pair hn huv (fun i₁ i₂ ↦
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂)]
    field_simp [hn0]
  simp_rw [symExpect_sum]
  simp_rw [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end CubeEmbedding

/-! ### Theorem 2.8 (Ellis–Friedgut–Pilpel) on `Equiv.Perm (Fin n)` -/

section ExactFKN

/-- **Theorem 2.8 (Ellis–Friedgut–Pilpel)**: every $\{0, 1\}$-valued linear function on
`Equiv.Perm (Fin n)` ($n \ge 1$) is a permutation dictator. -/
theorem thm_efp {n : ℕ} [NeZero n] {f : Equiv.Perm (Fin n) → ℝ}
    (hb : IsBooleanValued f) (hl : IsPermLinear f) : IsPermDictator f := by
  have : Nonempty (Fin n) := ⟨0⟩
  exact ellis_friedgut_pilpel hb hl

end ExactFKN

end Papers.arxiv_2107_07833
