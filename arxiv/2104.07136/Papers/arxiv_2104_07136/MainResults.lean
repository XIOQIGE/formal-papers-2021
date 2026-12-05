module

/- Source paper attribution (adapted work):
   Adapted from: Alirio Gómez Gómez and Pedro L. Kaufmann,
   "On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$",
   arXiv:2104.07136 (2021-04-14), https://arxiv.org/abs/2104.07136.
   Copyright (c) 2021 Alirio Gómez Gómez and Pedro L. Kaufmann, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2104_07136.TheoremA
public import Papers.arxiv_2104_07136.TheoremB

/-!
# Main Theorem and Final Remarks for $\ell_\infty^d$ Balls

Formalization of the Main Theorem ($\mathrm{VC}(\mathcal{C}_d) = \lfloor (3d+1)/2 \rfloor$ for
every $d \ge 1$), the comparison chain relating $\mathrm{VC}(\mathcal{D}_d^0)$,
$\mathrm{VC}(\mathcal{D}_d)$, and $\mathrm{VC}(\mathcal{C}_d)$, the parity cases for
$\mathrm{VC}(\mathcal{D}_d)$, and an explicit non-degenerate intended-domain witness in
$\ell_\infty^3$ for Alirio Gómez Gómez and Pedro L. Kaufmann,
*On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$*
(`arxiv.tex`, arXiv:2104.07136).

## Main declarations

- `Papers.arxiv_2104_07136.vcDim_linftyBallClass_eq`: the Main Theorem,
  $\mathrm{VC}(\mathcal{C}_d) = \lfloor (3d + 1) / 2 \rfloor$ for all $d \ge 1$.
- `Papers.arxiv_2104_07136.section3_comparison_chain`: the chain
  $\lfloor 3d / 2 \rfloor = \mathrm{VC}(\mathcal{D}_d^0) \le \mathrm{VC}(\mathcal{D}_d) \le
  \mathrm{VC}(\mathcal{C}_d) = \lfloor (3d + 1) / 2 \rfloor$ for all $d \ge 1$.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_even_bounds`: the valid two-sided
  even-dimension bounds $3d / 2 \le \mathrm{VC}(\mathcal{D}_d) \le 3d / 2 + 1$ for even $d \ge 1$.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_even_eq`: exact evaluation
  $\mathrm{VC}(\mathcal{D}_d) = 3d / 2$ for even $d \ge 1$.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_odd_bounds`: the valid two-sided
  odd-dimension bounds $(3d - 1) / 2 \le \mathrm{VC}(\mathcal{D}_d) \le (3d + 1) / 2$ for odd
  $d \ge 1$.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_odd_eq`: sharp odd-dimension evaluation,
  $\mathrm{VC}(\mathcal{D}_1) = 2$ and $\mathrm{VC}(\mathcal{D}_d) = (3d - 1) / 2$ for all
  odd $d \ge 3$.
- `Papers.arxiv_2104_07136.exists_intended_domain_witness`: concrete non-degenerate witness in
  $\ell_\infty^3$ jointly instantiating Theorem A, Theorem B, and the Main Theorem.

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 1 (Main Theorem, lines 158–160): `vcDim_linftyBallClass_eq`.
- Section 3 (`Final remarks`, display ``): `section3_comparison_chain`.
- Section 3 (`Final remarks`, unlabelled proposition):
  `vcDim_degenerateBallClass_even_bounds`, `vcDim_degenerateBallClass_even_eq`,
  `vcDim_degenerateBallClass_odd_bounds`, `vcDim_degenerateBallClass_odd_eq`.
- Joint intended-domain witness across Theorem A, Theorem B, and the Main Theorem:
  `exists_intended_domain_witness`.

## Formalization Notes

Two statement discrepancies appear in Section 3 (`Final remarks`) of
`arxiv.tex`:
- In display ``, the right-hand expression is written as $\lfloor 3(d+1)/2 \rfloor$
  rather than $\lfloor (3d+1)/2 \rfloor$ (the intended formula from the Main Theorem and the
  immediately following prose); `section3_comparison_chain` records the exact value
  $\lfloor (3d+1)/2 \rfloor$.
- The unlabelled proposition states $\mathrm{VC}\text{-}\mathrm{dim}(\mathcal{D}_d) = (3d+1)/2$
  for all odd $d \ge 1$. While this holds for $d = 1$ ($\mathrm{VC}(\mathcal{D}_1) = 2$), for
  every odd $d \ge 3$ the exact value is $\lfloor 3d/2 \rfloor = (3d-1)/2$
  (`vcDim_degenerateBallClass_odd_eq`), and the comparison chain gives the two-sided bounds
  $(3d-1)/2 \le \mathrm{VC}(\mathcal{D}_d) \le (3d+1)/2$ (`vcDim_degenerateBallClass_odd_bounds`).
  The even-dimension bounds $3d/2 \le \mathrm{VC}(\mathcal{D}_d) \le 3d/2 + 1$ hold as stated
  (`vcDim_degenerateBallClass_even_bounds`) and sharpen to $\mathrm{VC}(\mathcal{D}_d) = 3d/2$
  (`vcDim_degenerateBallClass_even_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. Main Theorem ($\mathrm{VC}(\mathcal{C}_d) = \lfloor (3d+1)/2 \rfloor$) -/

section MainTheorem

/-- For every dimension $d \ge 1$, the VC dimension of the class $\mathcal{C}_d$ of closed balls in
$\ell_\infty^d$ equals $\lfloor (3d + 1) / 2 \rfloor$. -/
theorem vcDim_linftyBallClass_eq {d : ℕ} (hd : 1 ≤ d) :
    vcDim (linftyBallClass d) = (((3 * d + 1) / 2 : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · simpa using vcDim_linftyBallClass_one
  · rw [vcDim_linftyBallClass_eq_vcDim_degenerateBallZeroClass_add_two hd_gt,
      vcDim_degenerateBallZeroClass_eq]
    have hnat : 3 * (d - 1) / 2 + 2 = (3 * d + 1) / 2 := by omega
    exact_mod_cast hnat

end MainTheorem

/-! ### 2. Section 3 Comparison Chain and Parity Cases for $\mathcal{D}_d$ -/

section FinalRemarks

/-- Comparison chain for every dimension $d \ge 1$:
$\lfloor 3d / 2 \rfloor = \mathrm{VC}(\mathcal{D}_d^0) \le \mathrm{VC}(\mathcal{D}_d) \le
\mathrm{VC}(\mathcal{C}_d) = \lfloor (3d + 1) / 2 \rfloor$. -/
theorem section3_comparison_chain {d : ℕ} (hd : 1 ≤ d) :
    ((3 * d / 2 : ℕ) : ℕ∞) = vcDim (degenerateBallZeroClass d) ∧
      vcDim (degenerateBallZeroClass d) ≤ vcDim (degenerateBallClass d) ∧
      vcDim (degenerateBallClass d) ≤ vcDim (linftyBallClass d) ∧
      vcDim (linftyBallClass d) = (((3 * d + 1) / 2 : ℕ) : ℕ∞) :=
  ⟨(vcDim_degenerateBallZeroClass_eq d).symm,
    vcDim_mono (degenerateBallZeroClass_subset d),
    vcDim_degenerateBallClass_le_linftyBallClass d,
    vcDim_linftyBallClass_eq hd⟩

/-- For every even dimension $d \ge 1$, the VC dimension of $\mathcal{D}_d$ satisfies
$3d / 2 \le \mathrm{VC}(\mathcal{D}_d) \le 3d / 2 + 1$. -/
theorem vcDim_degenerateBallClass_even_bounds {d : ℕ} (hd : 1 ≤ d) (hd_even : Even d) :
    ((3 * d / 2 : ℕ) : ℕ∞) ≤ vcDim (degenerateBallClass d) ∧
      vcDim (degenerateBallClass d) ≤ ((3 * d / 2 + 1 : ℕ) : ℕ∞) := by
  obtain ⟨k, rfl⟩ := hd_even
  obtain ⟨h1, h2, h3, h4⟩ := section3_comparison_chain hd
  have hle : (((3 * (k + k) + 1) / 2 : ℕ) : ℕ∞) ≤ ((3 * (k + k) / 2 + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast (by omega : (3 * (k + k) + 1) / 2 ≤ 3 * (k + k) / 2 + 1)
  exact ⟨h1.le.trans h2, (h3.trans h4.le).trans hle⟩

/-- For every even dimension $d \ge 1$, the VC dimension of $\mathcal{D}_d$ equals $3d / 2$. -/
theorem vcDim_degenerateBallClass_even_eq {d : ℕ} (hd : 1 ≤ d) (hd_even : Even d) :
    vcDim (degenerateBallClass d) = ((3 * d / 2 : ℕ) : ℕ∞) := by
  obtain ⟨k, rfl⟩ := hd_even
  exact vcDim_degenerateBallClass_eq_of_two_le (by omega)

/-- For every odd dimension $d \ge 1$, the VC dimension of $\mathcal{D}_d$ satisfies
$(3d - 1) / 2 \le \mathrm{VC}(\mathcal{D}_d) \le (3d + 1) / 2$. -/
theorem vcDim_degenerateBallClass_odd_bounds {d : ℕ} (hd : 1 ≤ d) (hd_odd : Odd d) :
    (((3 * d - 1) / 2 : ℕ) : ℕ∞) ≤ vcDim (degenerateBallClass d) ∧
      vcDim (degenerateBallClass d) ≤ (((3 * d + 1) / 2 : ℕ) : ℕ∞) := by
  obtain ⟨k, rfl⟩ := hd_odd
  obtain ⟨h1, h2, h3, h4⟩ := section3_comparison_chain hd
  have heq : (3 * (2 * k + 1) - 1) / 2 = 3 * (2 * k + 1) / 2 := by omega
  have hlow :
      (((3 * (2 * k + 1) - 1) / 2 : ℕ) : ℕ∞) ≤ vcDim (degenerateBallClass (2 * k + 1)) := by
    rw [heq]
    exact h1.le.trans h2
  exact ⟨hlow, h3.trans h4.le⟩

/-- Sharp evaluation of $\mathrm{VC}(\mathcal{D}_d)$ for odd dimensions $d \ge 1$:
$\mathrm{VC}(\mathcal{D}_1) = 2$, while $\mathrm{VC}(\mathcal{D}_d) = (3d - 1) / 2$ for every
odd $d \ge 3$. -/
theorem vcDim_degenerateBallClass_odd_eq :
    vcDim (degenerateBallClass 1) = 2 ∧
      ∀ {d : ℕ}, 3 ≤ d → Odd d → vcDim (degenerateBallClass d) = (((3 * d - 1) / 2 : ℕ) : ℕ∞) := by
  refine ⟨vcDim_degenerateBallClass_one, fun {d} hd hd_odd ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hd_odd
  rw [vcDim_degenerateBallClass_eq_of_two_le (by omega)]
  exact_mod_cast (by omega : 3 * (2 * k + 1) / 2 = (3 * (2 * k + 1) - 1) / 2)

end FinalRemarks

/-! ### 3. Concrete Intended-Domain Witness in $\ell_\infty^3$ -/

section Witness

/-- Concrete non-degenerate intended-domain witness $F = \{0, (1, 2, -1)\} \subseteq \ell_\infty^3$
jointly instantiating the VC dimensions of $\mathcal{D}_3^F$, $\mathcal{D}_2^0$, and
$\mathcal{C}_3$. -/
theorem exists_intended_domain_witness :
    ∃ F : Set (LinftySpace 3),
      F = {(0 : LinftySpace 3), WithLp.toLp ⊤ ![1, 2, -1]} ∧
      IsClosed F ∧
      Bornology.IsBounded F ∧
      F.Nonempty ∧
      F.Nontrivial ∧
      vcDim (degenerateBallClassContaining 3 F) = 4 ∧
      vcDim (linftyBallClass 3) = vcDim (degenerateBallZeroClass 2) + 2 ∧
      vcDim (linftyBallClass 3) = 5 := by
  let p : LinftySpace 3 := WithLp.toLp ⊤ ![1, 2, -1]
  let F : Set (LinftySpace 3) := {(0 : LinftySpace 3), p}
  have hFne : F.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have h0p : (0 : LinftySpace 3) ≠ p := by
    intro h
    have h0 := congrArg (fun v : LinftySpace 3 ↦ v 0) h
    simp [p] at h0
  have hFnontriv : F.Nontrivial := ⟨0, Set.mem_insert _ _, p, Set.mem_insert_of_mem _ rfl, h0p⟩
  have hFfin : F.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  have hFcl : IsClosed F := hFfin.isClosed
  have hFbdd : Bornology.IsBounded F := hFfin.isBounded
  refine ⟨F, rfl, hFcl, hFbdd, hFne, hFnontriv, ?_, ?_, ?_⟩
  · simpa using vcDim_degenerateBallClassContaining_eq hFne hFbdd
  · simpa using
      vcDim_linftyBallClass_eq_vcDim_degenerateBallZeroClass_add_two (d := 3) (by decide)
  · simpa using vcDim_linftyBallClass_eq (d := 3) (by decide)

end Witness

end Papers.arxiv_2104_07136
