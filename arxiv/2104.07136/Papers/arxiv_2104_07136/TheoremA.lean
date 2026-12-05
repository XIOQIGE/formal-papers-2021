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

public import Papers.arxiv_2104_07136.Reductions

/-!
# Theorem A and Exact VC Dimension of Degenerate $\ell_\infty^d$ Balls

Formalization of Theorem A and the complete exact evaluation of $\mathrm{VC}(\mathcal{D}_d^F)$
and $\mathrm{VC}(\mathcal{D}_d)$ for all dimensions $d \in \mathbb{N}$ for Alirio Gómez Gómez
and Pedro L. Kaufmann, *On the Vapnik-Chervonenkis dimension of products of intervals in
$\mathbb{R}^d$* (`arxiv.tex`, arXiv:2104.07136).

## Main declarations

- `Papers.arxiv_2104_07136.shattersSet_degenerateBallZeroClass_fin_two`: explicit $3$-point
  witness shattered by $\mathcal{D}_2^0$.
- `Papers.arxiv_2104_07136.le_vcDim_degenerateBallZeroClass_add_two`,
  `Papers.arxiv_2104_07136.lt_vcDim_degenerateBallZeroClass_succ`,
  `Papers.arxiv_2104_07136.floor_three_mul_div_two_le_vcDim_degenerateBallZeroClass`: inductive
  lower bounds establishing $\lfloor 3d/2 \rfloor \le \mathrm{VC}(\mathcal{D}_d^0)$ for all
  $d \in \mathbb{N}$.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallZeroClass_zero`,
  `Papers.arxiv_2104_07136.vcDim_degenerateBallZeroClass_one`,
  `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_zero`,
  `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_one`: low-dimensional exact evaluations
  $\mathrm{VC}(\mathcal{D}_0^0) = \mathrm{VC}(\mathcal{D}_0) = 0$,
  $\mathrm{VC}(\mathcal{D}_1^0) = 1$, and $\mathrm{VC}(\mathcal{D}_1) = 2$.
- `Papers.arxiv_2104_07136.card_le_three_mul_div_two_of_shattersSet_degenerateBallClass`,
  `Papers.arxiv_2104_07136.vcDim_degenerateBallClass_eq_of_two_le`: exact upper bound
  $|S| \le \lfloor 3d/2 \rfloor$ for every $\mathcal{D}_d$-shattered finite set when $d \ge 2$,
  yielding $\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d/2 \rfloor$ for all $d \ge 2$.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallZeroClass_eq`,
  `Papers.arxiv_2104_07136.vcDim_degenerateBallClassContaining_eq`: exact evaluation
  $\mathrm{VC}(\mathcal{D}_d^0) = \lfloor 3d/2 \rfloor$ for all $d \in \mathbb{N}$ and Theorem A:
  $\mathrm{VC}(\mathcal{D}_d^F) = \lfloor 3d/2 \rfloor$ for every nonempty bounded subset
  $F \subseteq \ell_\infty^d$.

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 1 (Theorem A): `vcDim_degenerateBallClassContaining_eq`.
- Section 2 (Proof of Theorem A): `shattersSet_degenerateBallZeroClass_fin_two`,
  `le_vcDim_degenerateBallZeroClass_add_two`, `lt_vcDim_degenerateBallZeroClass_succ`,
  `floor_three_mul_div_two_le_vcDim_degenerateBallZeroClass`,
  `card_le_three_mul_div_two_of_shattersSet_degenerateBallClass`,
  `vcDim_degenerateBallZeroClass_eq`.
- Section 3 (Final remarks, exact evaluation of $\mathrm{VC}(\mathcal{D}_d)$):
  `vcDim_degenerateBallClass_zero`, `vcDim_degenerateBallClass_one`,
  `vcDim_degenerateBallClass_eq_of_two_le`.

## Formalization Notes

In Section 3 (Final remarks) of `arxiv.tex`, the comparison
display writes $\lfloor 3(d+1)/2 \rfloor$ in place of $\lfloor (3d+1)/2 \rfloor$, and the
unlabelled proposition asserts $\mathrm{VC}\text{-}\mathrm{dim}(\mathcal{D}_d) = (3d+1)/2$ for
all odd $d \ge 1$ and $3d/2 \le \mathrm{VC}\text{-}\mathrm{dim}(\mathcal{D}_d) \le 3d/2 + 1$
for even $d \ge 1$. As proved in `vcDim_degenerateBallClass_one` and
`vcDim_degenerateBallClass_eq_of_two_le`, $\mathrm{VC}(\mathcal{D}_1) = 2$ while
$\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d/2 \rfloor$ for all $d \ge 2$ (both even and odd); in
particular, for odd $d \ge 3$ (e.g. $d = 3$, where $\mathrm{VC}(\mathcal{D}_3) = 4$), the
value is $(3d-1)/2$ rather than $(3d+1)/2$.
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. Lower Bounds on $\mathrm{VC}(\mathcal{D}_d^0)$ -/

section LowerBounds

private lemma mem_degenerateBallZeroClass_fin_two {I₀ I₁ : Set ℝ}
    (hI₀ : IsClosedUnboundedInterval I₀) (hI₁ : IsClosedUnboundedInterval I₁)
    (h0₀ : (0 : ℝ) ∈ I₀) (h0₁ : (0 : ℝ) ∈ I₁) :
    {x : LinftySpace 2 | x 0 ∈ I₀ ∧ x 1 ∈ I₁} ∈ degenerateBallZeroClass 2 := by
  rw [mem_degenerateBallZeroClass_iff]
  refine ⟨⟨![I₀, I₁], Fin.forall_fin_two.mpr ⟨hI₀, hI₁⟩, ?_⟩, ?_⟩
  · ext x
    simp [Fin.forall_fin_two]
  · simp [h0₀, h0₁]

private lemma inter_triple_eq_of_iff {α : Type*} {p₁ p₂ p₃ : α} {D T : Set α}
    (hT : T ⊆ {p₁, p₂, p₃})
    (h1 : p₁ ∈ D ↔ p₁ ∈ T) (h2 : p₂ ∈ D ↔ p₂ ∈ T) (h3 : p₃ ∈ D ↔ p₃ ∈ T) :
    ({p₁, p₂, p₃} : Set α) ∩ D = T := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hxD⟩
    · exact h1.mp hxD
    · exact h2.mp hxD
    · exact h3.mp hxD
  · intro hxT
    rcases hT hxT with rfl | rfl | rfl
    · exact ⟨Or.inl rfl, h1.mpr hxT⟩
    · exact ⟨Or.inr (Or.inl rfl), h2.mpr hxT⟩
    · exact ⟨Or.inr (Or.inr rfl), h3.mpr hxT⟩

/-- The explicit $3$-point subset $\{(-1, 1), (1, -1), (2, 1)\} \subseteq \ell_\infty^2$ is
shattered by $\mathcal{D}_2^0$. -/
theorem shattersSet_degenerateBallZeroClass_fin_two :
    ShattersSet (degenerateBallZeroClass 2)
      ({WithLp.toLp ⊤ ![-1, 1], WithLp.toLp ⊤ ![1, -1], WithLp.toLp ⊤ ![2, 1]} :
        Set (LinftySpace 2)) := by
  intro T hT
  by_cases hp1 : (WithLp.toLp ⊤ ![-1, 1] : LinftySpace 2) ∈ T <;>
    by_cases hp2 : (WithLp.toLp ⊤ ![1, -1] : LinftySpace 2) ∈ T <;>
    by_cases hp3 : (WithLp.toLp ⊤ ![2, 1] : LinftySpace 2) ∈ T
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two isClosedUnboundedInterval_univ
      isClosedUnboundedInterval_univ (Set.mem_univ _) (Set.mem_univ _),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two (isClosedUnboundedInterval_Iic 1)
      isClosedUnboundedInterval_univ (by norm_num) (Set.mem_univ _),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two isClosedUnboundedInterval_univ
      (isClosedUnboundedInterval_Ici 0) (Set.mem_univ _) (by norm_num),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two (isClosedUnboundedInterval_Iic 0)
      (isClosedUnboundedInterval_Ici 0) (by norm_num) (by norm_num),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two (isClosedUnboundedInterval_Ici 0)
      isClosedUnboundedInterval_univ (by norm_num) (Set.mem_univ _),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two (isClosedUnboundedInterval_Ici 0)
      (isClosedUnboundedInterval_Iic 0) (by norm_num) (by norm_num),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two (isClosedUnboundedInterval_Ici 0)
      (isClosedUnboundedInterval_Ici 0) (by norm_num) (by norm_num),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]
  · refine ⟨_, mem_degenerateBallZeroClass_fin_two (isClosedUnboundedInterval_Iic 0)
      (isClosedUnboundedInterval_Iic 0) (by norm_num) (by norm_num),
      inter_triple_eq_of_iff hT ?_ ?_ ?_⟩ <;> simp [hp1, hp2, hp3]

private lemma vcDim_add_le_of_lift {α β : Type*} {𝒞 : Set (Set α)} {𝒟 : Set (Set β)}
    (h𝒞 : 𝒞.Nonempty) (k : ℕ)
    (hlift : ∀ S : Finset α, ShattersSet 𝒞 (S : Set α) →
      ∃ T : Finset β, T.card = S.card + k ∧ ShattersSet 𝒟 (T : Set β)) :
    vcDim 𝒞 + (k : ℕ∞) ≤ vcDim 𝒟 := by
  cases h : vcDim 𝒞 with
  | top =>
    rw [top_add, top_le_iff, vcDim_eq_top_iff]
    intro n
    obtain ⟨S, _, hS⟩ := vcDim_eq_top_iff.mp h n
    obtain ⟨T, hTcard, hT⟩ := hlift S hS
    obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (by omega : n ≤ T.card)
    exact ⟨T', hT'card, hT.mono_right (Finset.coe_subset.mpr hT'T)⟩
  | coe m =>
    obtain ⟨S, hScard, hS⟩ :=
      (le_vcDim_iff_exists_shattersSet_of_nonempty h𝒞 m).mp h.ge
    obtain ⟨T, hTcard, hT⟩ := hlift S hS
    have hTle : ((m + k : ℕ) : ℕ∞) ≤ vcDim 𝒟 := by
      rw [← hScard, ← hTcard]
      exact card_le_vcDim_of_shattersSet hT
    simpa [Nat.cast_add] using hTle

private noncomputable def inlLinfty (d : ℕ) (x : LinftySpace d) : LinftySpace (d + 2) :=
  WithLp.toLp ⊤ fun k ↦ Sum.elim (fun i ↦ x i) (0 : Fin 2 → ℝ) (finSumFinEquiv.symm k)

private noncomputable def inrLinfty (d : ℕ) (y : LinftySpace 2) : LinftySpace (d + 2) :=
  WithLp.toLp ⊤ fun k ↦ Sum.elim (0 : Fin d → ℝ) (fun j ↦ y j) (finSumFinEquiv.symm k)

private lemma inlLinfty_inl (d : ℕ) (x : LinftySpace d) (i : Fin d) :
    inlLinfty d x (finSumFinEquiv (Sum.inl i)) = x i := by
  rw [inlLinfty, PiLp.toLp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inl]

private lemma inlLinfty_inr (d : ℕ) (x : LinftySpace d) (j : Fin 2) :
    inlLinfty d x (finSumFinEquiv (Sum.inr j)) = 0 := by
  rw [inlLinfty, PiLp.toLp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inr]; rfl

private lemma inrLinfty_inl (d : ℕ) (y : LinftySpace 2) (i : Fin d) :
    inrLinfty d y (finSumFinEquiv (Sum.inl i)) = 0 := by
  rw [inrLinfty, PiLp.toLp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inl]; rfl

private lemma inrLinfty_inr (d : ℕ) (y : LinftySpace 2) (j : Fin 2) :
    inrLinfty d y (finSumFinEquiv (Sum.inr j)) = y j := by
  rw [inrLinfty, PiLp.toLp_apply, finSumFinEquiv.symm_apply_apply, Sum.elim_inr]

private lemma inlLinfty_injective (d : ℕ) : Function.Injective (inlLinfty d) := by
  intro x₁ x₂ h
  ext i
  have hi := congrArg (fun v : LinftySpace (d + 2) ↦ v (finSumFinEquiv (Sum.inl i))) h
  rwa [inlLinfty_inl, inlLinfty_inl] at hi

private lemma inrLinfty_injective (d : ℕ) : Function.Injective (inrLinfty d) := by
  intro y₁ y₂ h
  ext j
  have hj := congrArg (fun v : LinftySpace (d + 2) ↦ v (finSumFinEquiv (Sum.inr j))) h
  rwa [inrLinfty_inr, inrLinfty_inr] at hj

private lemma eq_zero_of_inlLinfty_eq_inrLinfty {d : ℕ} {x : LinftySpace d}
    {y : LinftySpace 2} (h : inlLinfty d x = inrLinfty d y) : x = 0 := by
  ext i
  have hi := congrArg (fun v : LinftySpace (d + 2) ↦ v (finSumFinEquiv (Sum.inl i))) h
  rw [inlLinfty_inl, inrLinfty_inl] at hi
  exact hi

private lemma exists_card_three_shattersSet_fin_two :
    ∃ X : Finset (LinftySpace 2),
      X.card = 3 ∧ ShattersSet (degenerateBallZeroClass 2) (X : Set (LinftySpace 2)) := by
  let p₁ : LinftySpace 2 := WithLp.toLp ⊤ ![-1, 1]
  let p₂ : LinftySpace 2 := WithLp.toLp ⊤ ![1, -1]
  let p₃ : LinftySpace 2 := WithLp.toLp ⊤ ![2, 1]
  have h12 : p₁ ≠ p₂ := by
    intro h
    have h0 := congrArg (fun v : LinftySpace 2 ↦ v 0) h
    simp [p₁, p₂] at h0
    norm_num at h0
  have h13 : p₁ ≠ p₃ := by
    intro h
    have h0 := congrArg (fun v : LinftySpace 2 ↦ v 0) h
    simp [p₁, p₃] at h0
    norm_num at h0
  have h23 : p₂ ≠ p₃ := by
    intro h
    have h0 := congrArg (fun v : LinftySpace 2 ↦ v 0) h
    simp [p₂, p₃] at h0
  refine ⟨{p₁, p₂, p₃}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h23
    · simp [h12, h13]
  · simpa [Finset.coe_insert, Finset.coe_singleton, p₁, p₂, p₃] using
      shattersSet_degenerateBallZeroClass_fin_two

/-- Embedding into the first `d` and last `2` coordinates yields
$\mathrm{VC}(\mathcal{D}_d^0) + 3 \le \mathrm{VC}(\mathcal{D}_{d+2}^0)$ for every
$d \in \mathbb{N}$. -/
theorem le_vcDim_degenerateBallZeroClass_add_two (d : ℕ) :
    vcDim (degenerateBallZeroClass d) + 3 ≤ vcDim (degenerateBallZeroClass (d + 2)) := by
  classical
  refine vcDim_add_le_of_lift (degenerateBallZeroClass_nonempty d) 3 fun S hS ↦ ?_
  obtain ⟨X, hXcard, hX⟩ := exists_card_three_shattersSet_fin_two
  let S' : Finset (LinftySpace (d + 2)) := S.image (inlLinfty d)
  let X' : Finset (LinftySpace (d + 2)) := X.image (inrLinfty d)
  have hdisj : Disjoint S' X' := by
    rw [Finset.disjoint_left]
    intro z hzS hzX
    obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hzS
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp hzX
    have hs0 : s = 0 := eq_zero_of_inlLinfty_eq_inrLinfty hx_eq.symm
    exact zero_notMem_of_shattersSet_degenerateBallZeroClass hS (hs0 ▸ hsS)
  have hcard : (S' ∪ X').card = S.card + 3 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective S (inlLinfty_injective d),
      Finset.card_image_of_injective X (inrLinfty_injective d), hXcard]
  refine ⟨S' ∪ X', hcard, fun T hT ↦ ?_⟩
  let T₁ : Set (LinftySpace d) := (S : Set (LinftySpace d)) ∩ inlLinfty d ⁻¹' T
  let T₂ : Set (LinftySpace 2) := (X : Set (LinftySpace 2)) ∩ inrLinfty d ⁻¹' T
  obtain ⟨D₁, hD₁, hSD₁⟩ := hS (Set.inter_subset_left : T₁ ⊆ (S : Set (LinftySpace d)))
  obtain ⟨D₂, hD₂, hXD₂⟩ := hX (Set.inter_subset_left : T₂ ⊆ (X : Set (LinftySpace 2)))
  obtain ⟨hD₁deg, h0₁⟩ := mem_degenerateBallZeroClass_iff.mp hD₁
  obtain ⟨I₁, hI₁, rfl⟩ := isDegenerateBall_iff.mp hD₁deg
  obtain ⟨hD₂deg, h0₂⟩ := mem_degenerateBallZeroClass_iff.mp hD₂
  obtain ⟨I₂, hI₂, rfl⟩ := isDegenerateBall_iff.mp hD₂deg
  let I : Fin (d + 2) → Set ℝ := fun k ↦ Sum.elim I₁ I₂ (finSumFinEquiv.symm k)
  let D : Set (LinftySpace (d + 2)) := {z | ∀ k, z k ∈ I k}
  have hI : ∀ k, IsClosedUnboundedInterval (I k) := fun k ↦ by
    dsimp [I]
    cases finSumFinEquiv.symm k with
    | inl i => exact hI₁ i
    | inr j => exact hI₂ j
  have h0D : (0 : LinftySpace (d + 2)) ∈ D := fun k ↦ by
    dsimp [D, I]
    cases finSumFinEquiv.symm k with
    | inl i => exact h0₁ i
    | inr j => exact h0₂ j
  refine ⟨D, mem_degenerateBallZeroClass_iff.mpr ⟨isDegenerateBall_pi hI, h0D⟩, ?_⟩
  have hinl_mem : ∀ s : LinftySpace d, inlLinfty d s ∈ D ↔ ∀ i, s i ∈ I₁ i := fun s ↦ by
    refine ⟨fun hs i ↦ ?_, fun hs k ↦ ?_⟩
    · have hk : inlLinfty d s (finSumFinEquiv (Sum.inl i)) ∈
          Sum.elim I₁ I₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) :=
        hs (finSumFinEquiv (Sum.inl i))
      rwa [finSumFinEquiv.symm_apply_apply, Sum.elim_inl, inlLinfty_inl] at hk
    · dsimp [D, I]
      obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective k
      rw [finSumFinEquiv.symm_apply_apply]
      cases e with
      | inl i => rw [Sum.elim_inl, inlLinfty_inl]; exact hs i
      | inr j => rw [Sum.elim_inr, inlLinfty_inr]; exact h0₂ j
  have hinr_mem : ∀ x : LinftySpace 2, inrLinfty d x ∈ D ↔ ∀ j, x j ∈ I₂ j := fun x ↦ by
    refine ⟨fun hx j ↦ ?_, fun hx k ↦ ?_⟩
    · have hk : inrLinfty d x (finSumFinEquiv (Sum.inr j)) ∈
          Sum.elim I₁ I₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) :=
        hx (finSumFinEquiv (Sum.inr j))
      rwa [finSumFinEquiv.symm_apply_apply, Sum.elim_inr, inrLinfty_inr] at hk
    · dsimp [D, I]
      obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective k
      rw [finSumFinEquiv.symm_apply_apply]
      cases e with
      | inl i => rw [Sum.elim_inl, inrLinfty_inl]; exact h0₁ i
      | inr j => rw [Sum.elim_inr, inrLinfty_inr]; exact hx j
  ext z
  simp only [S', X', Set.mem_inter_iff, Finset.coe_union, Finset.coe_image, Set.mem_union,
    Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hzU, hzD⟩
    rcases hzU with ⟨s, hsS, rfl⟩ | ⟨x, hxX, rfl⟩
    · have hsD₁ : s ∈ (S : Set (LinftySpace d)) ∩ {v | ∀ i, v i ∈ I₁ i} :=
        ⟨hsS, (hinl_mem s).mp hzD⟩
      rw [hSD₁] at hsD₁
      exact hsD₁.2
    · have hxD₂ : x ∈ (X : Set (LinftySpace 2)) ∩ {v | ∀ j, v j ∈ I₂ j} :=
        ⟨hxX, (hinr_mem x).mp hzD⟩
      rw [hXD₂] at hxD₂
      exact hxD₂.2
  · intro hzT
    have hzU := hT hzT
    simp only [S', X', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hzU
    rcases hzU with ⟨s, hsS, rfl⟩ | ⟨x, hxX, rfl⟩
    · have hsT₁ : s ∈ (S : Set (LinftySpace d)) ∩ inlLinfty d ⁻¹' T := ⟨hsS, hzT⟩
      rw [← hSD₁] at hsT₁
      exact ⟨Or.inl ⟨s, hsS, rfl⟩, (hinl_mem s).mpr hsT₁.2⟩
    · have hxT₂ : x ∈ (X : Set (LinftySpace 2)) ∩ inrLinfty d ⁻¹' T := ⟨hxX, hzT⟩
      rw [← hXD₂] at hxT₂
      exact ⟨Or.inr ⟨x, hxX, rfl⟩, (hinr_mem x).mpr hxT₂.2⟩

private noncomputable def snocZero (d : ℕ) (x : LinftySpace d) : LinftySpace (d + 1) :=
  WithLp.toLp ⊤ (Fin.snoc (fun i ↦ x i) (0 : ℝ))

private noncomputable def snocLastOne (d : ℕ) : LinftySpace (d + 1) :=
  WithLp.toLp ⊤ (Fin.snoc (0 : Fin d → ℝ) (1 : ℝ))

private lemma snocZero_castSucc (d : ℕ) (x : LinftySpace d) (i : Fin d) :
    snocZero d x i.castSucc = x i := by
  simp [snocZero, PiLp.toLp_apply]

private lemma snocZero_last (d : ℕ) (x : LinftySpace d) :
    snocZero d x (Fin.last d) = 0 := by
  simp [snocZero, PiLp.toLp_apply]

private lemma snocLastOne_castSucc (d : ℕ) (i : Fin d) :
    snocLastOne d i.castSucc = 0 := by
  simp [snocLastOne, PiLp.toLp_apply]

private lemma snocLastOne_last (d : ℕ) :
    snocLastOne d (Fin.last d) = 1 := by
  simp [snocLastOne, PiLp.toLp_apply]

private lemma snocZero_injective (d : ℕ) : Function.Injective (snocZero d) := by
  intro x₁ x₂ h
  ext i
  have hi := congrArg (fun v : LinftySpace (d + 1) ↦ v i.castSucc) h
  simpa [snocZero_castSucc] using hi

/-- Appending $0$ to a $\mathcal{D}_d^0$-shattered set and adjoining $(0, \dots, 0, 1)$ yields
$\mathrm{VC}(\mathcal{D}_d^0) + 1 \le \mathrm{VC}(\mathcal{D}_{d+1}^0)$ for every
$d \in \mathbb{N}$. -/
theorem lt_vcDim_degenerateBallZeroClass_succ (d : ℕ) :
    vcDim (degenerateBallZeroClass d) + 1 ≤ vcDim (degenerateBallZeroClass (d + 1)) := by
  classical
  refine vcDim_add_le_of_lift (degenerateBallZeroClass_nonempty d) 1 fun S hS ↦ ?_
  let S' : Finset (LinftySpace (d + 1)) := insert (snocLastOne d) (S.image (snocZero d))
  have hnot : snocLastOne d ∉ S.image (snocZero d) := by
    intro hmem
    obtain ⟨s, _, hseq⟩ := Finset.mem_image.mp hmem
    have hlast := congrArg (fun v : LinftySpace (d + 1) ↦ v (Fin.last d)) hseq
    rw [snocZero_last, snocLastOne_last] at hlast
    norm_num at hlast
  have hcard : S'.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective S (snocZero_injective d)]
  refine ⟨S', hcard, fun T hT ↦ ?_⟩
  let T₀ : Set (LinftySpace d) := (S : Set (LinftySpace d)) ∩ snocZero d ⁻¹' T
  obtain ⟨D₀, hD₀, hSD₀⟩ := hS (Set.inter_subset_left : T₀ ⊆ (S : Set (LinftySpace d)))
  obtain ⟨hD₀deg, h0₀⟩ := mem_degenerateBallZeroClass_iff.mp hD₀
  obtain ⟨I₀, hI₀, rfl⟩ := isDegenerateBall_iff.mp hD₀deg
  let J : Set ℝ := if snocLastOne d ∈ T then Set.univ else Set.Iic 0
  have hJ : IsClosedUnboundedInterval J := by
    dsimp [J]
    split_ifs
    · exact isClosedUnboundedInterval_univ
    · exact isClosedUnboundedInterval_Iic 0
  have h0J : (0 : ℝ) ∈ J := by
    dsimp [J]
    split_ifs <;> simp
  have h1J : (1 : ℝ) ∈ J ↔ snocLastOne d ∈ T := by
    dsimp [J]
    split_ifs with h
    · simp [h]
    · simp [h]
  let I : Fin (d + 1) → Set ℝ := Fin.snoc I₀ J
  let D : Set (LinftySpace (d + 1)) := {z | ∀ k, z k ∈ I k}
  have hI : ∀ k, IsClosedUnboundedInterval (I k) := by
    refine Fin.lastCases ?_ fun i ↦ ?_
    · simpa [I] using hJ
    · simpa [I] using hI₀ i
  have h0D : (0 : LinftySpace (d + 1)) ∈ D := by
    refine Fin.lastCases ?_ fun i ↦ ?_
    · simpa [D, I] using h0J
    · simpa [D, I] using h0₀ i
  refine ⟨D, mem_degenerateBallZeroClass_iff.mpr ⟨isDegenerateBall_pi hI, h0D⟩, ?_⟩
  have hsnoc_mem : ∀ s : LinftySpace d, snocZero d s ∈ D ↔ ∀ i, s i ∈ I₀ i := fun s ↦ by
    refine ⟨fun hs i ↦ ?_, fun hs ↦ ?_⟩
    · have hi := hs i.castSucc
      simpa [D, I, snocZero_castSucc] using hi
    · exact Fin.lastCases (by simpa [D, I, snocZero_last] using h0J)
        (fun i ↦ by simpa [D, I, snocZero_castSucc] using hs i)
  have hlast_mem : snocLastOne d ∈ D ↔ snocLastOne d ∈ T := by
    rw [← h1J]
    refine ⟨fun h ↦ by simpa [D, I, snocLastOne_last] using h (Fin.last d), fun h ↦ ?_⟩
    exact Fin.lastCases (by simpa [D, I, snocLastOne_last] using h)
      (fun i ↦ by simpa [D, I, snocLastOne_castSucc] using h0₀ i)
  ext z
  simp only [S', Set.mem_inter_iff, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
    Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hzU, hzD⟩
    rcases hzU with rfl | ⟨s, hsS, rfl⟩
    · exact hlast_mem.mp hzD
    · have hsD₀ : s ∈ (S : Set (LinftySpace d)) ∩ {v | ∀ i, v i ∈ I₀ i} :=
        ⟨hsS, (hsnoc_mem s).mp hzD⟩
      rw [hSD₀] at hsD₀
      exact hsD₀.2
  · intro hzT
    have hzU := hT hzT
    simp only [S', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at hzU
    rcases hzU with rfl | ⟨s, hsS, rfl⟩
    · exact ⟨Or.inl rfl, hlast_mem.mpr hzT⟩
    · have hsT₀ : s ∈ (S : Set (LinftySpace d)) ∩ snocZero d ⁻¹' T := ⟨hsS, hzT⟩
      rw [← hSD₀] at hsT₀
      exact ⟨Or.inr ⟨s, hsS, rfl⟩, (hsnoc_mem s).mpr hsT₀.2⟩

/-- Lower bound $\lfloor 3d/2 \rfloor \le \mathrm{VC}(\mathcal{D}_d^0)$ for every dimension
$d \in \mathbb{N}$. -/
theorem floor_three_mul_div_two_le_vcDim_degenerateBallZeroClass (d : ℕ) :
    ((3 * d / 2 : ℕ) : ℕ∞) ≤ vcDim (degenerateBallZeroClass d) := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h0 : (0 : ℕ∞) + 1 ≤ vcDim (degenerateBallZeroClass 0) + 1 :=
      add_le_add bot_le le_rfl
    simpa using h0.trans (lt_vcDim_degenerateBallZeroClass_succ 0)
  | more d ih _ =>
    have hstep : ((3 * d / 2 : ℕ) : ℕ∞) + 3 ≤ vcDim (degenerateBallZeroClass d) + 3 :=
      add_le_add ih le_rfl
    have heq : (3 * (d + 2) / 2 : ℕ) = 3 * d / 2 + 3 := by omega
    rw [heq, Nat.cast_add]
    exact hstep.trans (le_vcDim_degenerateBallZeroClass_add_two d)

end LowerBounds

/-! ### 2. Low-Dimensional Exact Values (`d = 0`, `d = 1`) -/

section LowDimensions

/-- In dimension $d = 0$, the concept class $\mathcal{D}_0$ has VC dimension $0$. -/
theorem vcDim_degenerateBallClass_zero : vcDim (degenerateBallClass 0) = 0 := by
  rw [vcDim_eq_zero_iff]
  intro a hshat
  obtain ⟨D, hD, hSD⟩ := hshat (Set.empty_subset {a})
  obtain ⟨y, hyD⟩ := nonempty_of_mem_degenerateBallClass hD
  have hya : y = a := by
    ext i
    exact Fin.elim0 i
  have ha_empty : a ∈ (∅ : Set (LinftySpace 0)) := hSD ▸ ⟨Set.mem_singleton a, hya ▸ hyD⟩
  exact Set.notMem_empty a ha_empty

/-- In dimension $d = 0$, the concept class $\mathcal{D}_0^0$ has VC dimension $0$. -/
theorem vcDim_degenerateBallZeroClass_zero : vcDim (degenerateBallZeroClass 0) = 0 :=
  le_antisymm
    ((vcDim_mono (degenerateBallZeroClass_subset 0)).trans vcDim_degenerateBallClass_zero.le)
    bot_le

/-- In dimension $d = 1$, the concept class $\mathcal{D}_1^0$ has VC dimension $1$. -/
theorem vcDim_degenerateBallZeroClass_one : vcDim (degenerateBallZeroClass 1) = 1 := by
  refine le_antisymm (vcDim_le_nat_iff.mpr fun S hS ↦ ?_) ?_
  · by_contra! hgt
    obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp hgt
    have ha0 : a 0 ≠ 0 := fun h0 ↦ zero_notMem_of_shattersSet_degenerateBallZeroClass hS (by
      have heq : a = 0 := by ext i; rw [Fin.eq_zero i]; exact h0
      exact heq ▸ haS)
    have hb0 : b 0 ≠ 0 := fun h0 ↦ zero_notMem_of_shattersSet_degenerateBallZeroClass hS (by
      have heq : b = 0 := by ext i; rw [Fin.eq_zero i]; exact h0
      exact heq ▸ hbS)
    have hne0 : a 0 ≠ b 0 := fun h ↦ hab (by ext i; rw [Fin.eq_zero i]; exact h)
    wlog hlt : a 0 < b 0 generalizing a b
    · exact this b hbS a haS hab.symm hb0 ha0 hne0.symm (lt_of_le_of_ne (not_lt.mp hlt) hne0.symm)
    rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · rcases lt_or_gt_of_ne hb0 with hbneg | hbpos
      · obtain ⟨D, hD, hSD⟩ := hS (Set.singleton_subset_iff.mpr haS)
        obtain ⟨hDdeg, h0D⟩ := mem_degenerateBallZeroClass_iff.mp hD
        obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp hDdeg
        have haD : a 0 ∈ I 0 := (hSD.symm ▸ Set.mem_singleton a).2 0
        have h0I : (0 : ℝ) ∈ I 0 := h0D 0
        have hbI : b 0 ∈ I 0 := (hI 0).ordConnected.out haD h0I ⟨hlt.le, hbneg.le⟩
        have hbD : b ∈ {x : LinftySpace 1 | ∀ i, x i ∈ I i} := fun i ↦ by
          rw [Fin.eq_zero i]
          exact hbI
        have hb_mem : b ∈ ({a} : Set (LinftySpace 1)) := hSD ▸ ⟨hbS, hbD⟩
        exact hab (Set.mem_singleton_iff.mp hb_mem).symm
      · obtain ⟨D, hD, hSD⟩ := hS (Set.empty_subset (S : Set (LinftySpace 1)))
        obtain ⟨hDdeg, h0D⟩ := mem_degenerateBallZeroClass_iff.mp hD
        obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp hDdeg
        have h0I : (0 : ℝ) ∈ I 0 := h0D 0
        have haD : a ∉ {x : LinftySpace 1 | ∀ i, x i ∈ I i} := fun hmem ↦
          Set.notMem_empty a (hSD ▸ ⟨haS, hmem⟩)
        have hbD : b ∉ {x : LinftySpace 1 | ∀ i, x i ∈ I i} := fun hmem ↦
          Set.notMem_empty b (hSD ▸ ⟨hbS, hmem⟩)
        have haI : a 0 ∉ I 0 := fun hmem ↦ haD fun i ↦ by rw [Fin.eq_zero i]; exact hmem
        have hbI : b 0 ∉ I 0 := fun hmem ↦ hbD fun i ↦ by rw [Fin.eq_zero i]; exact hmem
        rcases isClosedUnboundedInterval_iff.mp (hI 0) with ⟨c, hci⟩ | ⟨c, hci⟩ | hci
        · rw [hci] at h0I haI
          exact haI (le_trans haneg.le h0I)
        · rw [hci] at h0I hbI
          exact hbI (le_trans h0I hbpos.le)
        · exact haI (hci ▸ Set.mem_univ _)
    · obtain ⟨D, hD, hSD⟩ := hS (Set.singleton_subset_iff.mpr hbS)
      obtain ⟨hDdeg, h0D⟩ := mem_degenerateBallZeroClass_iff.mp hD
      obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp hDdeg
      have hbD : b 0 ∈ I 0 := (hSD.symm ▸ Set.mem_singleton b).2 0
      have h0I : (0 : ℝ) ∈ I 0 := h0D 0
      have haI : a 0 ∈ I 0 := (hI 0).ordConnected.out h0I hbD ⟨hapos.le, hlt.le⟩
      have haD : a ∈ {x : LinftySpace 1 | ∀ i, x i ∈ I i} := fun i ↦ by
        rw [Fin.eq_zero i]
        exact haI
      have ha_mem : a ∈ ({b} : Set (LinftySpace 1)) := hSD ▸ ⟨haS, haD⟩
      exact hab (Set.mem_singleton_iff.mp ha_mem)
  · simpa using floor_three_mul_div_two_le_vcDim_degenerateBallZeroClass 1

/-- In dimension $d = 1$, the concept class $\mathcal{D}_1$ has VC dimension $2$. -/
theorem vcDim_degenerateBallClass_one : vcDim (degenerateBallClass 1) = 2 := by
  refine le_antisymm (vcDim_le_nat_iff.mpr fun S hS ↦ ?_) ?_
  · by_contra! hgt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨l, hlS, hlmin⟩ := S.exists_min_image (fun s : LinftySpace 1 ↦ s 0) hSne
    obtain ⟨u, huS, humax⟩ := S.exists_max_image (fun s : LinftySpace 1 ↦ s 0) hSne
    have hlune : l ≠ u := by
      rintro rfl
      have hall : ∀ s ∈ S, s = l := fun s hs ↦ by
        ext i
        rw [Fin.eq_zero i]
        exact le_antisymm (humax s hs) (hlmin s hs)
      have hcard1 : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        rw [hall x hx, hall y hy]
      omega
    have hrest : ((S.erase l).erase u).Nonempty := by
      rw [← Finset.card_pos]
      have hcard_e1 : (S.erase l).card = S.card - 1 := Finset.card_erase_of_mem hlS
      have hcard_e2 : ((S.erase l).erase u).card = (S.erase l).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlune.symm, huS⟩)
      omega
    obtain ⟨m, hm⟩ := hrest
    have hm_ne_u : m ≠ u := (Finset.mem_erase.mp hm).1
    have hm_e1 := Finset.mem_erase.mp (Finset.mem_erase.mp hm).2
    have hm_ne_l : m ≠ l := hm_e1.1
    have hmS : m ∈ S := hm_e1.2
    have hlu_sub : ({l, u} : Set (LinftySpace 1)) ⊆ (S : Set (LinftySpace 1)) := by
      intro x hx
      rcases hx with rfl | rfl <;> simpa using ‹_›
    obtain ⟨D, hD, hSD⟩ := hS hlu_sub
    obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp (mem_degenerateBallClass_iff.mp hD)
    have hlI : l 0 ∈ I 0 := (hSD.symm ▸ Set.mem_insert l {u}).2 0
    have huI : u 0 ∈ I 0 := (hSD.symm ▸ Set.mem_insert_of_mem l (Set.mem_singleton u)).2 0
    have hmI : m 0 ∈ I 0 :=
      (hI 0).convex.ordConnected.out hlI huI ⟨hlmin m hmS, humax m hmS⟩
    have hmD : m ∈ {x : LinftySpace 1 | ∀ i, x i ∈ I i} := fun i ↦ by
      rw [Fin.eq_zero i]
      exact hmI
    have hm_lu : m ∈ ({l, u} : Set (LinftySpace 1)) := hSD ▸ ⟨hmS, hmD⟩
    rcases hm_lu with rfl | rfl
    · exact hm_ne_l rfl
    · exact hm_ne_u rfl
  · let p₀ : LinftySpace 1 := WithLp.toLp ⊤ ![0]
    let p₁ : LinftySpace 1 := WithLp.toLp ⊤ ![1]
    have h01 : p₀ ≠ p₁ := by
      intro h
      have h0 := congrArg (fun v : LinftySpace 1 ↦ v 0) h
      simp [p₀, p₁] at h0
    let S : Finset (LinftySpace 1) := {p₀, p₁}
    have hScard : S.card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using h01), Finset.card_singleton]
    have hSshat : ShattersSet (degenerateBallClass 1) (S : Set (LinftySpace 1)) := by
      intro T hT
      have hmem : ∀ {J : Set ℝ}, IsClosedUnboundedInterval J →
          {x : LinftySpace 1 | x 0 ∈ J} ∈ degenerateBallClass 1 := fun {J} hJ ↦ by
        rw [mem_degenerateBallClass_iff]
        refine ⟨fun _ ↦ J, fun _ ↦ hJ, ?_⟩
        ext x
        exact ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ h 0⟩
      have hinter : ∀ {D T' : Set (LinftySpace 1)},
          T' ⊆ ({p₀, p₁} : Set (LinftySpace 1)) →
          (p₀ ∈ D ↔ p₀ ∈ T') → (p₁ ∈ D ↔ p₁ ∈ T') →
          ({p₀, p₁} : Set (LinftySpace 1)) ∩ D = T' := by
        intro D T' hT' h0 h1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hxD⟩
          · exact h0.mp hxD
          · exact h1.mp hxD
        · intro hxT'
          rcases hT' hxT' with rfl | rfl
          · exact ⟨Or.inl rfl, h0.mpr hxT'⟩
          · exact ⟨Or.inr rfl, h1.mpr hxT'⟩
      have hT' : T ⊆ ({p₀, p₁} : Set (LinftySpace 1)) := by simpa [S] using hT
      rw [show (S : Set (LinftySpace 1)) = {p₀, p₁} by simp [S]]
      by_cases hp0 : p₀ ∈ T <;> by_cases hp1 : p₁ ∈ T
      · refine ⟨{x | x 0 ∈ Set.univ}, hmem isClosedUnboundedInterval_univ,
          hinter hT' ?_ ?_⟩ <;> simp [hp0, hp1]
      · refine ⟨{x | x 0 ∈ Set.Iic 0}, hmem (isClosedUnboundedInterval_Iic 0),
          hinter hT' ?_ ?_⟩ <;> simp [hp0, hp1, p₀, p₁]
      · refine ⟨{x | x 0 ∈ Set.Ici 1}, hmem (isClosedUnboundedInterval_Ici 1),
          hinter hT' ?_ ?_⟩ <;> simp [hp0, hp1, p₀, p₁]
      · refine ⟨{x | x 0 ∈ Set.Iic (-1)}, hmem (isClosedUnboundedInterval_Iic (-1)),
          hinter hT' ?_ ?_⟩ <;> simp [hp0, hp1, p₀, p₁]
    simpa [hScard] using card_le_vcDim_of_shattersSet hSshat

end LowDimensions

/-! ### 3. Upper Bound for $d \ge 2$ and Main Evaluations (Theorem A and $\mathcal{D}_d$) -/

section UpperBoundAndMain

private lemma slotsOf_nonempty_of_shattersSet_degenerateBallClass {d : ℕ}
    {S : Finset (LinftySpace d)} (hlarge : 3 ≤ S.card)
    (hS : ShattersSet (degenerateBallClass d) (S : Set (LinftySpace d)))
    {l u : Fin d → LinftySpace d} (hlS : ∀ i, l i ∈ S)
    (hlmin : ∀ i, ∀ s ∈ S, l i i ≤ s i) (huS : ∀ i, u i ∈ S)
    (humax : ∀ i, ∀ s ∈ S, s i ≤ u i i) :
    ∀ s ∈ S, (Finset.univ.filter fun e : Fin d ⊕ Fin d ↦ Sum.elim l u e = s).Nonempty := by
  classical
  intro s hsS
  let slotsOf : LinftySpace d → Finset (Fin d ⊕ Fin d) :=
    fun t ↦ Finset.univ.filter fun e ↦ Sum.elim l u e = t
  change (slotsOf s).Nonempty
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hnot_l : ∀ i : Fin d, l i ≠ s := fun i hli ↦ by
    have hmem : Sum.inl i ∈ slotsOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have hnot_u : ∀ i : Fin d, u i ≠ s := fun i hui ↦ by
    have hmem : Sum.inr i ∈ slotsOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have hErase_ne : (S.erase s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hsS]
    omega
  have hxHull : s ∈ rectHull ((S : Set (LinftySpace d)) \ {s}) := by
    rw [← Finset.coe_erase, rectHull_finset_eq_pi_Icc hErase_ne]
    intro i
    let Ai : Set ℝ := (fun x : LinftySpace d ↦ x i) '' ((S.erase s : Finset (LinftySpace d)) :
      Set (LinftySpace d))
    have hAi_fin : Ai.Finite := (S.erase s).finite_toSet.image _
    have hli_mem : l i ∈ S.erase s := Finset.mem_erase.mpr ⟨hnot_l i, hlS i⟩
    have hui_mem : u i ∈ S.erase s := Finset.mem_erase.mpr ⟨hnot_u i, huS i⟩
    refine ⟨?_, ?_⟩
    · exact (csInf_le hAi_fin.bddBelow ⟨l i, Finset.mem_coe.mpr hli_mem, rfl⟩).trans
        (hlmin i s hsS)
    · exact (humax i s hsS).trans
        (le_csSup hAi_fin.bddAbove ⟨u i, Finset.mem_coe.mpr hui_mem, rfl⟩)
  exact not_shattersSet_degenerateBallClass_of_mem_rectHull_sdiff hsS hxHull hS

private lemma card_uniqueSlots_le_of_shattersSet_degenerateBallClass {d : ℕ}
    {S : Finset (LinftySpace d)} (hlarge : 3 ≤ S.card)
    (hS : ShattersSet (degenerateBallClass d) (S : Set (LinftySpace d)))
    {l u : Fin d → LinftySpace d} (hlS : ∀ i, l i ∈ S)
    (hlmin : ∀ i, ∀ s ∈ S, l i i ≤ s i) (huS : ∀ i, u i ∈ S)
    (humax : ∀ i, ∀ s ∈ S, s i ≤ u i i) :
    (S.filter fun s ↦
      (Finset.univ.filter fun e : Fin d ⊕ Fin d ↦ Sum.elim l u e = s).card = 1).card ≤ d := by
  classical
  let slot : Fin d ⊕ Fin d → LinftySpace d := Sum.elim l u
  let slotsOf : LinftySpace d → Finset (Fin d ⊕ Fin d) :=
    fun s ↦ Finset.univ.filter fun e ↦ slot e = s
  let K : Finset (LinftySpace d) := S.filter fun s ↦ (slotsOf s).card = 1
  change K.card ≤ d
  by_contra! hgt
  have hchoose_slot : ∀ s : K, ∃ e : Fin d ⊕ Fin d, slotsOf s.1 = {e} := fun s ↦
    Finset.card_eq_one.mp (Finset.mem_filter.mp s.2).2
  choose slotOf hslotOf using hchoose_slot
  let coordOf : K → Fin d := fun s ↦ Sum.elim id id (slotOf s)
  have hcard_lt : Fintype.card (Fin d) < Fintype.card K := by
    simpa [Fintype.card_coe] using hgt
  obtain ⟨s₁, s₂, hsne, hcoord_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt coordOf hcard_lt
  let i₀ : Fin d := coordOf s₁
  have hslot_val : ∀ s : K, slot (slotOf s) = s.1 := fun s ↦ by
    have hmem : slotOf s ∈ slotsOf s.1 := by rw [hslotOf s]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).2
  have hcoord_cases : ∀ s : K, coordOf s = i₀ →
      (slotOf s = Sum.inl i₀ ∧ l i₀ = s.1) ∨ (slotOf s = Sum.inr i₀ ∧ u i₀ = s.1) := by
    intro s hs
    have hval := hslot_val s
    cases he : slotOf s with
    | inl i =>
      have hi : i = i₀ := by simpa [coordOf, he] using hs
      subst hi
      exact Or.inl ⟨rfl, by simpa [slot, he] using hval⟩
    | inr i =>
      have hi : i = i₀ := by simpa [coordOf, he] using hs
      subst hi
      exact Or.inr ⟨rfl, by simpa [slot, he] using hval⟩
  have hs1_case := hcoord_cases s₁ rfl
  have hs2_case := hcoord_cases s₂ hcoord_eq.symm
  have hs12_ne : s₁.1 ≠ s₂.1 := fun heq ↦ hsne (Subtype.ext heq)
  have hl_mem_K : l i₀ ∈ K := by
    rcases hs1_case with ⟨_, hl1⟩ | ⟨_, hu1⟩
    · exact hl1 ▸ s₁.2
    · rcases hs2_case with ⟨_, hl2⟩ | ⟨_, hu2⟩
      · exact hl2 ▸ s₂.2
      · exact absurd (hu1.symm ▸ hu2) hs12_ne
  have hu_mem_K : u i₀ ∈ K := by
    rcases hs1_case with ⟨_, hl1⟩ | ⟨_, hu1⟩
    · rcases hs2_case with ⟨_, hl2⟩ | ⟨_, hu2⟩
      · exact absurd (hl1.symm ▸ hl2) hs12_ne
      · exact hu2 ▸ s₂.2
    · exact hu1 ▸ s₁.2
  have hlu_ne : l i₀ ≠ u i₀ := by
    rcases hs1_case with ⟨_, hl1⟩ | ⟨_, hu1⟩
    · rcases hs2_case with ⟨_, hl2⟩ | ⟨_, hu2⟩
      · exact absurd (hl1.symm ▸ hl2) hs12_ne
      · exact hl1.symm ▸ hu2.symm ▸ hs12_ne
    · rcases hs2_case with ⟨_, hl2⟩ | ⟨_, hu2⟩
      · exact hl2.symm ▸ hu1.symm ▸ hs12_ne.symm
      · exact absurd (hu1.symm ▸ hu2) hs12_ne
  have hslots_l : slotsOf (l i₀) = {Sum.inl i₀} := by
    have hcard1 : (slotsOf (l i₀)).card = 1 := (Finset.mem_filter.mp hl_mem_K).2
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
    have hin : Sum.inl i₀ ∈ slotsOf (l i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [he, Finset.mem_singleton] at hin
    rw [he, hin]
  have hslots_u : slotsOf (u i₀) = {Sum.inr i₀} := by
    have hcard1 : (slotsOf (u i₀)).card = 1 := (Finset.mem_filter.mp hu_mem_K).2
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
    have hin : Sum.inr i₀ ∈ slotsOf (u i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [he, Finset.mem_singleton] at hin
    rw [he, hin]
  have huniq_l : ∀ j : Fin d, j ≠ i₀ → l j ≠ l i₀ ∧ u j ≠ l i₀ := fun j hj ↦ by
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hmem : Sum.inl j ∈ slotsOf (l i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hslots_l, Finset.mem_singleton] at hmem
      exact hj (Sum.inl.inj hmem)
    · have hmem : Sum.inr j ∈ slotsOf (l i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hslots_l, Finset.mem_singleton] at hmem
      simp at hmem
  have huniq_u : ∀ j : Fin d, j ≠ i₀ → l j ≠ u i₀ ∧ u j ≠ u i₀ := fun j hj ↦ by
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hmem : Sum.inl j ∈ slotsOf (u i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hslots_u, Finset.mem_singleton] at hmem
      simp at hmem
    · have hmem : Sum.inr j ∈ slotsOf (u i₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hslots_u, Finset.mem_singleton] at hmem
      exact hj (Sum.inr.inj hmem)
  let S' : Finset (LinftySpace d) := (S.erase (l i₀)).erase (u i₀)
  have hS'_ne : S'.Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (S.erase (l i₀)).card = S.card - 1 := Finset.card_erase_of_mem (hlS i₀)
    have h2 : S'.card = (S.erase (l i₀)).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlu_ne.symm, huS i₀⟩)
    omega
  obtain ⟨s₀, hs₀S'⟩ := hS'_ne
  have hs₀S : s₀ ∈ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _) hs₀S'
  have hS'_sub : (S' : Set (LinftySpace d)) ⊆ (S : Set (LinftySpace d)) :=
    Finset.coe_subset.mpr ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  obtain ⟨D, hD, hSD⟩ := hS hS'_sub
  obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp (mem_degenerateBallClass_iff.mp hD)
  have hs₀I : s₀ i₀ ∈ I i₀ := (hSD.symm ▸ Finset.mem_coe.mpr hs₀S').2 i₀
  have hlj_in : ∀ j : Fin d, j ≠ i₀ → l j ∈ S' := fun j hj ↦
    Finset.mem_erase.mpr ⟨(huniq_u j hj).1, Finset.mem_erase.mpr ⟨(huniq_l j hj).1, hlS j⟩⟩
  have huj_in : ∀ j : Fin d, j ≠ i₀ → u j ∈ S' := fun j hj ↦
    Finset.mem_erase.mpr ⟨(huniq_u j hj).2, Finset.mem_erase.mpr ⟨(huniq_l j hj).2, huS j⟩⟩
  have hl_other : ∀ j : Fin d, j ≠ i₀ → l i₀ j ∈ I j := fun j hj ↦ by
    have hljD : l j ∈ {x : LinftySpace d | ∀ i, x i ∈ I i} :=
      (hSD.symm ▸ Finset.mem_coe.mpr (hlj_in j hj)).2
    have hujD : u j ∈ {x : LinftySpace d | ∀ i, x i ∈ I i} :=
      (hSD.symm ▸ Finset.mem_coe.mpr (huj_in j hj)).2
    exact (hI j).ordConnected.out (hljD j) (hujD j)
      ⟨hlmin j (l i₀) (hlS i₀), humax j (l i₀) (hlS i₀)⟩
  have hu_other : ∀ j : Fin d, j ≠ i₀ → u i₀ j ∈ I j := fun j hj ↦ by
    have hljD : l j ∈ {x : LinftySpace d | ∀ i, x i ∈ I i} :=
      (hSD.symm ▸ Finset.mem_coe.mpr (hlj_in j hj)).2
    have hujD : u j ∈ {x : LinftySpace d | ∀ i, x i ∈ I i} :=
      (hSD.symm ▸ Finset.mem_coe.mpr (huj_in j hj)).2
    exact (hI j).ordConnected.out (hljD j) (hujD j)
      ⟨hlmin j (u i₀) (huS i₀), humax j (u i₀) (huS i₀)⟩
  have hl_not : l i₀ i₀ ∉ I i₀ := fun hlI ↦ by
    have hlD : l i₀ ∈ {x : LinftySpace d | ∀ i, x i ∈ I i} := fun j ↦ by
      by_cases hj : j = i₀
      · exact hj ▸ hlI
      · exact hl_other j hj
    have hlS' : l i₀ ∈ S' := Finset.mem_coe.mp (hSD ▸ ⟨Finset.mem_coe.mpr (hlS i₀), hlD⟩)
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hlS').2).1 rfl
  have hu_not : u i₀ i₀ ∉ I i₀ := fun huI ↦ by
    have huD : u i₀ ∈ {x : LinftySpace d | ∀ i, x i ∈ I i} := fun j ↦ by
      by_cases hj : j = i₀
      · exact hj ▸ huI
      · exact hu_other j hj
    have huS' : u i₀ ∈ S' := Finset.mem_coe.mp (hSD ▸ ⟨Finset.mem_coe.mpr (huS i₀), huD⟩)
    exact (Finset.mem_erase.mp huS').1 rfl
  have hl_le_s₀ : l i₀ i₀ ≤ s₀ i₀ := hlmin i₀ s₀ hs₀S
  have hs₀_le_u : s₀ i₀ ≤ u i₀ i₀ := humax i₀ s₀ hs₀S
  rcases isClosedUnboundedInterval_iff.mp (hI i₀) with ⟨c, hci⟩ | ⟨c, hci⟩ | hci
  · rw [hci] at hs₀I hl_not
    exact hl_not (hl_le_s₀.trans hs₀I)
  · rw [hci] at hs₀I hu_not
    exact hu_not (hs₀I.trans hs₀_le_u)
  · exact hl_not (hci ▸ Set.mem_univ _)

/-- For every dimension $d \ge 2$, any finite subset $S \subseteq \ell_\infty^d$ shattered by
$\mathcal{D}_d$ satisfies $|S| \le \lfloor 3d/2 \rfloor$. -/
theorem card_le_three_mul_div_two_of_shattersSet_degenerateBallClass {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (LinftySpace d)}
    (hS : ShattersSet (degenerateBallClass d) (S : Set (LinftySpace d))) :
    S.card ≤ 3 * d / 2 := by
  classical
  by_cases hsmall : S.card < 3
  · omega
  have hlarge : 3 ≤ S.card := not_lt.mp hsmall
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hl : ∀ i : Fin d, ∃ l ∈ S, ∀ s ∈ S, l i ≤ s i :=
    fun i ↦ S.exists_min_image (fun s : LinftySpace d ↦ s i) hSne
  choose l hlS hlmin using hl
  have hu : ∀ i : Fin d, ∃ u ∈ S, ∀ s ∈ S, s i ≤ u i :=
    fun i ↦ S.exists_max_image (fun s : LinftySpace d ↦ s i) hSne
  choose u huS humax using hu
  let slot : Fin d ⊕ Fin d → LinftySpace d := Sum.elim l u
  let slotsOf : LinftySpace d → Finset (Fin d ⊕ Fin d) :=
    fun s ↦ Finset.univ.filter fun e ↦ slot e = s
  have hslot_nonempty : ∀ s ∈ S, (slotsOf s).Nonempty :=
    slotsOf_nonempty_of_shattersSet_degenerateBallClass hlarge hS hlS hlmin huS humax
  let K : Finset (LinftySpace d) := S.filter fun s ↦ (slotsOf s).card = 1
  have hsum_slots : ∑ s ∈ S, (slotsOf s).card = 2 * d := by
    have huniv : (Finset.univ : Finset (Fin d ⊕ Fin d)) = S.biUnion slotsOf := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_biUnion, slotsOf, Finset.mem_filter, true_and,
        true_iff]
      refine ⟨slot e, ?_, rfl⟩
      cases e with
      | inl i => exact hlS i
      | inr i => exact huS i
    have hdisj : (S : Set (LinftySpace d)).PairwiseDisjoint slotsOf := by
      intro s₁ _ s₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hs₁ := (Finset.mem_filter.mp he₁).2
      have hs₂ := (Finset.mem_filter.mp he₂).2
      exact hne (hs₁.symm.trans hs₂)
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Finset.card_biUnion hdisj] at hcard
    omega
  have hK_le_d : K.card ≤ d :=
    card_uniqueSlots_le_of_shattersSet_degenerateBallClass hlarge hS hlS hlmin huS humax
  have hK_sub : K ⊆ S := Finset.filter_subset _ S
  have hS_split : ∑ s ∈ S, (slotsOf s).card =
      ∑ s ∈ K, (slotsOf s).card + ∑ s ∈ S \ K, (slotsOf s).card := by
    rw [← Finset.sum_sdiff hK_sub, add_comm]
  have hK_sum : ∑ s ∈ K, (slotsOf s).card = K.card := by
    rw [Finset.sum_congr rfl fun s hs ↦ (Finset.mem_filter.mp hs).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hSK_sum : 2 * (S \ K).card ≤ ∑ s ∈ S \ K, (slotsOf s).card := by
    have hge2 : ∀ s ∈ S \ K, 2 ≤ (slotsOf s).card := fun s hs ↦ by
      have hsS : s ∈ S := (Finset.mem_sdiff.mp hs).1
      have hsK : s ∉ K := (Finset.mem_sdiff.mp hs).2
      have hpos : 1 ≤ (slotsOf s).card := Finset.card_pos.mpr (hslot_nonempty s hsS)
      have hne1 : (slotsOf s).card ≠ 1 := fun h1 ↦ hsK (Finset.mem_filter.mpr ⟨hsS, h1⟩)
      omega
    calc 2 * (S \ K).card = ∑ _ ∈ S \ K, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ s ∈ S \ K, (slotsOf s).card := Finset.sum_le_sum hge2
  have hcard_split : K.card + (S \ K).card = S.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hK_sub
  omega

/-- For every dimension $d \ge 2$, the VC dimension of $\mathcal{D}_d$ equals
$\lfloor 3d/2 \rfloor$. -/
theorem vcDim_degenerateBallClass_eq_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    vcDim (degenerateBallClass d) = ((3 * d / 2 : ℕ) : ℕ∞) :=
  le_antisymm
    (vcDim_le_nat_iff.mpr fun _ hS ↦
      card_le_three_mul_div_two_of_shattersSet_degenerateBallClass hd hS)
    ((floor_three_mul_div_two_le_vcDim_degenerateBallZeroClass d).trans
      (vcDim_mono (degenerateBallZeroClass_subset d)))

/-- Exact evaluation $\mathrm{VC}(\mathcal{D}_d^0) = \lfloor 3d/2 \rfloor$ for every dimension
$d \in \mathbb{N}$. -/
theorem vcDim_degenerateBallZeroClass_eq (d : ℕ) :
    vcDim (degenerateBallZeroClass d) = ((3 * d / 2 : ℕ) : ℕ∞) := by
  match d with
  | 0 => simpa using vcDim_degenerateBallZeroClass_zero
  | 1 => simpa using vcDim_degenerateBallZeroClass_one
  | d + 2 =>
    exact le_antisymm
      ((vcDim_mono (degenerateBallZeroClass_subset (d + 2))).trans
        (vcDim_degenerateBallClass_eq_of_two_le (by omega)).le)
      (floor_three_mul_div_two_le_vcDim_degenerateBallZeroClass (d + 2))

/-- For every dimension $d \in \mathbb{N}$ and every nonempty bounded subset
$F \subseteq \ell_\infty^d$, $\mathrm{VC}(\mathcal{D}_d^F) = \lfloor 3d/2 \rfloor$. -/
theorem vcDim_degenerateBallClassContaining_eq {d : ℕ} {F : Set (LinftySpace d)}
    (hFne : F.Nonempty) (hFbdd : Bornology.IsBounded F) :
    vcDim (degenerateBallClassContaining d F) = ((3 * d / 2 : ℕ) : ℕ∞) := by
  rw [vcDim_degenerateBallClassContaining_eq_zero_of_isBounded hFne hFbdd,
    vcDim_degenerateBallZeroClass_eq]

end UpperBoundAndMain

end Papers.arxiv_2104_07136
