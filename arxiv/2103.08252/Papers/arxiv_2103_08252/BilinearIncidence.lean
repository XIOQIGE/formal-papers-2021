module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Sophie Stevens, "Attaining
   the Exponent 5/4 for the Sum-Product Problem in Finite Fields", arXiv:2103.08252,
   https://arxiv.org/abs/2103.08252, DOI: https://doi.org/10.1093/imrn/rnab338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DotProductIncidence
public import PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence

/-!
# Bilinear Incidence Bounds (`arxiv-2103.08252`, Lemma 7 and Multiplicative–Additive Dual)

This module formalizes Lemma 7 (``, the Rudnev–Shakan–Shkredov bilinear
`c = a * b + d` incidence bound) of Ali Mohammadi and Sophie Stevens, *"Attaining the exponent
`5/4` for the sum-product problem in finite fields"* (`arXiv:2103.08252`), together with its
arbitrary-characteristic small-regime/characteristic-zero forms and the multiplicative-additive
dual `d * u = s + b` required for Lemma 9 (``):

1. **Bilinear solution sets and counts**: `bilinearAddMulFinset` and
   `bilinearAddMulCount` for `c = a * b + d` on `(A ×ˢ B) ×ˢ (C ×ˢ D)`, and
   `bilinearMulEqAddFinset` and `bilinearMulEqAddCount` for `d * u = s + b` on
   `(D ×ˢ B) ×ˢ (S ×ˢ U)`, with membership, monotonicity, empty-set lemmas, and `c = a * b - d`
   negation reindexing (`card_filter_eq_mul_sub_eq_bilinearAddMulCount_neg`).
2. **Nonzero-slope Stevens–de Zeeuw incidence engine**: field-agnostic line pruning at threshold
   `⌈(#X * #Y * #S) ^ (1 / 3)⌉` lifted via Cauchy–Schwarz to
   `Projectivization.affinePlaneIncidences` without any `#X ≤ #Y` ordering hypothesis when slopes
   are nonzero.
3. **Lemma 7 (`c = a * b + d`) and its dual (`d * u = s + b`)**: proved over `ZMod p` under the
   `p ^ 4` cap (combining Rudnev's point–plane bound with `Finset.abs_dotProdIncidenceCard_sub_le`),
   over arbitrary `[Field F] [CharP F p]` under `p ≠ 0 → M₃ ≤ C₀ * p ^ 2`, and unconditionally in
   characteristic zero, accompanied by concrete witnesses on `ZMod 5` and `ℚ`.

## Main declarations

* `bilinearAddMulFinset`, `bilinearAddMulCount`,
  `card_filter_eq_mul_sub_eq_bilinearAddMulCount_neg`.
* `bilinearMulEqAddFinset`, `bilinearMulEqAddCount`.
* `exists_const_bilinearAddMulCount_le_zmod`,
  `exists_const_bilinearAddMulCount_le_charP`,
  `exists_const_bilinearAddMulCount_le_charZero`.
* `exists_const_bilinearMulEqAddCount_le_zmod`,
  `exists_const_bilinearMulEqAddCount_le_charP`,
  `exists_const_bilinearMulEqAddCount_le_charZero`.
* `witness_bilinear_zmod5`, `witness_bilinear_rat`.

## Source correspondence

`main.tex`:
* Lemma 7 (``, lines 268–273): `bilinearAddMulFinset`,
  `bilinearAddMulCount`, `exists_const_bilinearAddMulCount_le_zmod`,
  `exists_const_bilinearAddMulCount_le_charP`,
  `exists_const_bilinearAddMulCount_le_charZero`.
* Line 291 (`d = s * b - u` reduction in Lemma 8, ``):
  `card_filter_eq_mul_sub_eq_bilinearAddMulCount_neg`.
* Lines 319–325 (multiplicative-additive swap for Lemma 9, ``):
  `bilinearMulEqAddFinset`, `bilinearMulEqAddCount`,
  `exists_const_bilinearMulEqAddCount_le_zmod`,
  `exists_const_bilinearMulEqAddCount_le_charP`,
  `exists_const_bilinearMulEqAddCount_le_charZero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_08252

open Finset Real
open scoped BigOperators Pointwise

/-! ### 1. Solution sets and basic combinatorics -/

section Defs

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Solution finset of pairs `((a, b), (c, d)) ∈ (A ×ˢ B) ×ˢ (C ×ˢ D)` satisfying
`c = a * b + d` over a commutative ring `R`. -/
def bilinearAddMulFinset (A B C D : Finset R) : Finset ((R × R) × (R × R)) :=
  ((A ×ˢ B) ×ˢ (C ×ˢ D)).filter fun t ↦ t.2.1 = t.1.1 * t.1.2 + t.2.2

/-- Unfolding identity for `Finset.bilinearAddMulFinset`. -/
lemma bilinearAddMulFinset_def (A B C D : Finset R) :
    bilinearAddMulFinset A B C D =
      ((A ×ˢ B) ×ˢ (C ×ˢ D)).filter fun t ↦ t.2.1 = t.1.1 * t.1.2 + t.2.2 := rfl

/-- Membership characterization for `Finset.bilinearAddMulFinset`. -/
@[simp]
lemma mem_bilinearAddMulFinset {A B C D : Finset R} {t : (R × R) × (R × R)} :
    t ∈ bilinearAddMulFinset A B C D ↔
      t.1.1 ∈ A ∧ t.1.2 ∈ B ∧ t.2.1 ∈ C ∧ t.2.2 ∈ D ∧ t.2.1 = t.1.1 * t.1.2 + t.2.2 := by
  simp [bilinearAddMulFinset_def, and_assoc]

/-- Number of solutions `((a, b), (c, d)) ∈ (A ×ˢ B) ×ˢ (C ×ˢ D)` to `c = a * b + d`. -/
def bilinearAddMulCount (A B C D : Finset R) : ℕ := #(bilinearAddMulFinset A B C D)

/-- Unfolding identity for `Finset.bilinearAddMulCount`. -/
lemma bilinearAddMulCount_def (A B C D : Finset R) :
    bilinearAddMulCount A B C D = #(bilinearAddMulFinset A B C D) := rfl

@[simp] lemma bilinearAddMulCount_empty_1 (B C D : Finset R) : bilinearAddMulCount ∅ B C D = 0 := by
  simp [bilinearAddMulCount_def, bilinearAddMulFinset_def]
@[simp] lemma bilinearAddMulCount_empty_2 (A C D : Finset R) : bilinearAddMulCount A ∅ C D = 0 := by
  simp [bilinearAddMulCount_def, bilinearAddMulFinset_def]
@[simp] lemma bilinearAddMulCount_empty_3 (A B D : Finset R) : bilinearAddMulCount A B ∅ D = 0 := by
  simp [bilinearAddMulCount_def, bilinearAddMulFinset_def]
@[simp] lemma bilinearAddMulCount_empty_4 (A B C : Finset R) : bilinearAddMulCount A B C ∅ = 0 := by
  simp [bilinearAddMulCount_def, bilinearAddMulFinset_def]

/-- Monotonicity of `bilinearAddMulCount` in all four arguments. -/
@[gcongr]
lemma bilinearAddMulCount_mono {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : Finset R}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) (hD : D₁ ⊆ D₂) :
    bilinearAddMulCount A₁ B₁ C₁ D₁ ≤ bilinearAddMulCount A₂ B₂ C₂ D₂ := by
  rw [bilinearAddMulCount_def, bilinearAddMulCount_def,
    bilinearAddMulFinset_def, bilinearAddMulFinset_def]
  exact card_le_card (filter_subset_filter _
    (product_subset_product (product_subset_product hA hB) (product_subset_product hC hD)))

/-- Reindexing `d ↦ -d` identifies the count of solutions to `c = a * b - d` on
`(A ×ˢ B) ×ˢ (C ×ˢ D)` with `bilinearAddMulCount A B C (-D)`. -/
lemma card_filter_eq_mul_sub_eq_bilinearAddMulCount_neg (A B C D : Finset R) :
    #(((A ×ˢ B) ×ˢ (C ×ˢ D)).filter fun t ↦ t.2.1 = t.1.1 * t.1.2 - t.2.2) =
      bilinearAddMulCount A B C (-D) := by
  rw [bilinearAddMulCount_def]
  refine card_bij (fun t _ ↦ (t.1, (t.2.1, -t.2.2)))
    (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht ↦ ?_)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ ?_)
    (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht ↦ ?_)
  · simp only [mem_filter, mem_product, mem_bilinearAddMulFinset, mem_neg] at ht ⊢
    exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2.1, by simpa using ht.1.2.2,
      by rw [← sub_eq_add_neg]; exact ht.2⟩
  · simp only [Prod.mk.injEq, neg_inj] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  · rw [mem_bilinearAddMulFinset] at ht
    refine ⟨((a, b), (c, -d)), ?_, by simp⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨⟨ht.1, ht.2.1⟩, ⟨ht.2.2.1, by simpa using ht.2.2.2.1⟩⟩, by
      rw [sub_neg_eq_add]; exact ht.2.2.2.2⟩

/-- Solution finset of pairs `((d, b), (s, u)) ∈ (D ×ˢ B) ×ˢ (S ×ˢ U)` satisfying the dual
bilinear equation `d * u = s + b` over a commutative ring `R`. -/
def bilinearMulEqAddFinset (D B S U : Finset R) : Finset ((R × R) × (R × R)) :=
  ((D ×ˢ B) ×ˢ (S ×ˢ U)).filter fun t ↦ t.1.1 * t.2.2 = t.2.1 + t.1.2

/-- Unfolding identity for `Finset.bilinearMulEqAddFinset`. -/
lemma bilinearMulEqAddFinset_def (D B S U : Finset R) :
    bilinearMulEqAddFinset D B S U =
      ((D ×ˢ B) ×ˢ (S ×ˢ U)).filter fun t ↦ t.1.1 * t.2.2 = t.2.1 + t.1.2 := rfl

/-- Membership characterization for `Finset.bilinearMulEqAddFinset`. -/
@[simp]
lemma mem_bilinearMulEqAddFinset {D B S U : Finset R} {t : (R × R) × (R × R)} :
    t ∈ bilinearMulEqAddFinset D B S U ↔
      t.1.1 ∈ D ∧ t.1.2 ∈ B ∧ t.2.1 ∈ S ∧ t.2.2 ∈ U ∧ t.1.1 * t.2.2 = t.2.1 + t.1.2 := by
  simp [bilinearMulEqAddFinset_def, and_assoc]

/-- Number of solutions `((d, b), (s, u)) ∈ (D ×ˢ B) ×ˢ (S ×ˢ U)` to `d * u = s + b`. -/
def bilinearMulEqAddCount (D B S U : Finset R) : ℕ := #(bilinearMulEqAddFinset D B S U)

/-- Unfolding identity for `Finset.bilinearMulEqAddCount`. -/
lemma bilinearMulEqAddCount_def (D B S U : Finset R) :
    bilinearMulEqAddCount D B S U = #(bilinearMulEqAddFinset D B S U) := rfl

@[simp] lemma bilinearMulEqAddCount_empty_1 (B S U : Finset R) :
    bilinearMulEqAddCount ∅ B S U = 0 := by
  simp [bilinearMulEqAddCount_def, bilinearMulEqAddFinset_def]
@[simp] lemma bilinearMulEqAddCount_empty_2 (D S U : Finset R) :
    bilinearMulEqAddCount D ∅ S U = 0 := by
  simp [bilinearMulEqAddCount_def, bilinearMulEqAddFinset_def]
@[simp] lemma bilinearMulEqAddCount_empty_3 (D B U : Finset R) :
    bilinearMulEqAddCount D B ∅ U = 0 := by
  simp [bilinearMulEqAddCount_def, bilinearMulEqAddFinset_def]
@[simp] lemma bilinearMulEqAddCount_empty_4 (D B S : Finset R) :
    bilinearMulEqAddCount D B S ∅ = 0 := by
  simp [bilinearMulEqAddCount_def, bilinearMulEqAddFinset_def]

/-- Monotonicity of `bilinearMulEqAddCount` in all four arguments. -/
@[gcongr]
lemma bilinearMulEqAddCount_mono {D₁ D₂ B₁ B₂ S₁ S₂ U₁ U₂ : Finset R}
    (hD : D₁ ⊆ D₂) (hB : B₁ ⊆ B₂) (hS : S₁ ⊆ S₂) (hU : U₁ ⊆ U₂) :
    bilinearMulEqAddCount D₁ B₁ S₁ U₁ ≤ bilinearMulEqAddCount D₂ B₂ S₂ U₂ := by
  rw [bilinearMulEqAddCount_def, bilinearMulEqAddCount_def,
    bilinearMulEqAddFinset_def, bilinearMulEqAddFinset_def]
  exact card_le_card (filter_subset_filter _
    (product_subset_product (product_subset_product hD hB) (product_subset_product hS hU)))

/-- Rewriting `d * u = s + b` as `s = d * u + (-b)` identifies `bilinearMulEqAddCount D B S U`
with `bilinearAddMulCount D U S (-B)` (note the swapped roles of `U` and `-B`). -/
private lemma bilinearMulEqAddCount_eq_bilinearAddMulCount (D B S U : Finset R) :
    bilinearMulEqAddCount D B S U = bilinearAddMulCount D U S (-B) := by
  rw [bilinearMulEqAddCount_def, bilinearAddMulCount_def]
  refine card_bij (fun t _ ↦ ((t.1.1, t.2.2), (t.2.1, -t.1.2)))
    (fun ⟨⟨d, b⟩, ⟨s, u⟩⟩ ht ↦ ?_)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ ?_)
    (fun ⟨⟨d, u⟩, ⟨s, nb⟩⟩ ht ↦ ?_)
  · simp only [mem_bilinearMulEqAddFinset, mem_bilinearAddMulFinset, mem_neg] at ht ⊢
    exact ⟨ht.1, ht.2.2.2.1, ht.2.2.1, by simpa using ht.2.1, by linear_combination -ht.2.2.2.2⟩
  · simp only [Prod.mk.injEq, neg_inj] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  · simp only [mem_bilinearAddMulFinset] at ht
    refine ⟨((d, -nb), (s, u)), mem_bilinearMulEqAddFinset.mpr
      ⟨ht.1, by simpa using ht.2.2.2.1, ht.2.2.1, ht.2.1, ?_⟩, by simp⟩
    linear_combination -ht.2.2.2.2

end Defs

/-! ### 2. Real exponent and finset partition helpers -/

section RealHelpers

private lemma rpow_mul_rpow_eq {x : ℝ} (hx : 0 < x) {a b : ℝ} (c : ℝ) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← rpow_add hx, h]

private lemma rpow_mul_pow_eq {x : ℝ} (hx : 0 < x) {a : ℝ} {n : ℕ} (c : ℝ)
    (h : a + (n : ℝ) = c) : x ^ a * x ^ n = x ^ c := by
  rw [← rpow_natCast, ← rpow_add hx, h]

private lemma pow_mul_rpow_eq {x : ℝ} (hx : 0 < x) {n : ℕ} {b : ℝ} (c : ℝ)
    (h : (n : ℝ) + b = c) : x ^ n * x ^ b = x ^ c := by
  rw [← rpow_natCast, ← rpow_add hx, h]

private lemma pow_rpow_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {b : ℝ} (c : ℝ)
    (h : (n : ℝ) * b = c) : (x ^ n) ^ b = x ^ c := by
  rw [← rpow_natCast, ← rpow_mul hx, h]

private lemma rpow_three_quarters_mul_half_mono {m₁ m₂ y : ℝ}
    (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂) (hy : 0 ≤ y) :
    m₁ ^ (3 / 4 : ℝ) * y ^ (1 / 2 : ℝ) ≤ m₂ ^ (3 / 4 : ℝ) * y ^ (1 / 2 : ℝ) :=
  mul_le_mul_of_nonneg_right (rpow_le_rpow hm₁ hm (by norm_num)) (by positivity)

private lemma card_le_card_filter_not_add {α : Type*} (E : Finset α)
    (p : α → Prop) [DecidablePred p] {k : ℕ} (h0 : #(E.filter p) ≤ k) :
    #E ≤ #(E.filter fun x ↦ ¬ p x) + k := by
  have hsplit := card_filter_add_card_filter_not (s := E) (p := p)
  omega

end RealHelpers

/-! ### 3. Nonzero-slope Cartesian point–line engine -/

section NonZeroSlopeEngine

variable {F : Type*} [Field F] [DecidableEq F]

/-- Incidences `y = m * x + t` between `(x, y) ∈ X ×ˢ Y` and `(m, t) ∈ S`. -/
private def slopeInterceptIncidences (X Y : Finset F) (S : Finset (F × F)) : ℕ :=
  #(((X ×ˢ Y) ×ˢ S).filter fun p ↦ p.1.2 = p.2.1 * p.1.1 + p.2.2)

private lemma slopeInterceptIncidences_union_right_le (X Y : Finset F) (S₁ S₂ : Finset (F × F)) :
    slopeInterceptIncidences X Y (S₁ ∪ S₂) ≤
      slopeInterceptIncidences X Y S₁ + slopeInterceptIncidences X Y S₂ := by
  simp only [slopeInterceptIncidences]
  refine (card_le_card fun p hp ↦ ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_product, mem_union] at hp ⊢
  exact hp.1.2.elim (fun h1 ↦ Or.inl ⟨⟨hp.1.1, h1⟩, hp.2⟩) (fun h2 ↦ Or.inr ⟨⟨hp.1.1, h2⟩, hp.2⟩)

private lemma slopeInterceptIncidences_le_mul_left (X Y : Finset F) (S : Finset (F × F)) :
    slopeInterceptIncidences X Y S ≤ #X * #S := by
  rw [slopeInterceptIncidences, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ (p.1.1, p.2))
    (fun p hp ↦ mem_product.mpr ⟨(mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1).1,
      (mem_product.mp (mem_filter.mp hp).1).2⟩)
    (fun p₁ h₁ p₂ h₂ heq ↦ by
      rcases Prod.mk.inj heq with ⟨hx, hs⟩
      exact Prod.ext
        (Prod.ext hx (by rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2, hx, hs])) hs)

/-- When every `(m, t) ∈ S` has `m ≠ 0`, fixing `(y, (m, t)) ∈ Y ×ˢ S` uniquely determines `x`. -/
private lemma slopeInterceptIncidences_le_card_mul_of_ne_zero (X Y : Finset F)
    {S : Finset (F × F)} (hS : ∀ st ∈ S, st.1 ≠ 0) :
    slopeInterceptIncidences X Y S ≤ #Y * #S := by
  rw [slopeInterceptIncidences, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ (p.1.2, p.2))
    (fun p hp ↦ mem_product.mpr ⟨(mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
      (mem_product.mp (mem_filter.mp hp).1).2⟩)
    (fun ⟨⟨x₁, y₁⟩, ⟨m₁, t₁⟩⟩ h₁ ⟨⟨x₂, y₂⟩, ⟨m₂, t₂⟩⟩ h₂ heq ↦ by
      rcases Prod.mk.inj heq with ⟨hy, hmt⟩
      rcases Prod.mk.inj hmt with ⟨rfl, rfl⟩; subst hy
      simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
      exact Prod.ext (Prod.ext (mul_left_cancel₀ (hS _ h₁.1.2)
        (add_right_cancel (h₁.2.symm.trans h₂.2))) rfl) rfl)

private lemma slopeInterceptIncidences_vertical_collinear_le (X Y : Finset F) {S : Finset (F × F)}
    (s₀ : F) (hS : ∀ st ∈ S, st.1 = s₀) :
    slopeInterceptIncidences X Y S ≤ #X * #Y + #S := by
  refine le_trans ?_ (Nat.le_add_right (#X * #Y) #S)
  rw [slopeInterceptIncidences, ← card_product]
  refine card_le_card_of_injOn Prod.fst
    (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
    (fun ⟨⟨x₁, y₁⟩, ⟨m₁, t₁⟩⟩ h₁ ⟨⟨x₂, y₂⟩, ⟨m₂, t₂⟩⟩ h₂ hxy ↦ by
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
      have hm₁ := hS _ h₁.1.2; have hm₂ := hS _ h₂.1.2; subst hm₁; subst hm₂
      exact Prod.ext rfl (Prod.ext rfl (add_left_cancel (h₁.2.symm.trans h₂.2))))

private lemma slopeInterceptIncidences_nonVertical_collinear_le (X Y : Finset F)
    {S : Finset (F × F)} (c d : F) (hS : ∀ st ∈ S, st.2 = c * st.1 + d) :
    slopeInterceptIncidences X Y S ≤ #X * #Y + #S := by
  rw [slopeInterceptIncidences]
  set E := ((X ×ˢ Y) ×ˢ S).filter fun p ↦ p.1.2 = p.2.1 * p.1.1 + p.2.2
  have hE₁ : #(E.filter fun p ↦ p.1 = (-c, d)) ≤ #S :=
    card_le_card_of_injOn Prod.snd
      (fun _ hp ↦ (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
      (fun _ h₁ _ h₂ h ↦ Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
  have hE₂ : #(E.filter fun p ↦ ¬ p.1 = (-c, d)) ≤ #X * #Y := by
    rw [← card_product]
    refine card_le_card_of_injOn Prod.fst
      (fun _ hp ↦ (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)
      (fun ⟨⟨x₁, y₁⟩, ⟨s₁, t₁⟩⟩ h₁ ⟨⟨x₂, y₂⟩, ⟨s₂, t₂⟩⟩ h₂ hxy ↦ ?_)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    simp only [mem_coe, mem_filter, mem_product, E] at h₁ h₂
    have ht₁ : t₁ = c * s₁ + d := hS _ h₁.1.1.2
    have ht₂ : t₂ = c * s₂ + d := hS _ h₂.1.1.2
    have hxc : x₁ + c ≠ 0 := fun h0 ↦ h₁.2 (Prod.ext (eq_neg_of_add_eq_zero_left h0)
      (by rw [h₁.1.2, ht₁, eq_neg_of_add_eq_zero_left h0]; ring))
    have hs : s₁ = s₂ := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination h₂.1.2 - h₁.1.2 - ht₁ + ht₂ :
        (s₁ - s₂) * (x₁ + c) = 0)).resolve_right hxc)
    exact Prod.ext rfl (Prod.ext hs (by rw [ht₁, ht₂, hs]))
  exact (card_le_card_filter_not_add E (fun p ↦ p.1 = (-c, d)) hE₁).trans
    (Nat.add_le_add_right hE₂ #S)

private lemma pruned_slopeIntercept_step (X Y : Finset F) {M : ℕ} (hM : 0 < M)
    {S S₁ S' : Finset (F × F)} (hS₁sub : S₁ ⊆ S) (hS₁gt : M < #S₁) (hS'sub : S' ⊆ S \ S₁)
    (hcol : slopeInterceptIncidences X Y S₁ ≤ #X * #Y + #S₁)
    (hinc : (slopeInterceptIncidences X Y (S \ S₁) : ℝ) ≤
      (slopeInterceptIncidences X Y S' : ℝ) +
        (((#(S \ S₁) - #S' : ℕ) : ℝ) / (M : ℝ)) * ((#X : ℝ) * (#Y : ℝ)) +
        ((#(S \ S₁) - #S' : ℕ) : ℝ)) :
    (slopeInterceptIncidences X Y S : ℝ) ≤
      (slopeInterceptIncidences X Y S' : ℝ) +
        (((#S - #S' : ℕ) : ℝ) / (M : ℝ)) * ((#X : ℝ) * (#Y : ℝ)) +
        ((#S - #S' : ℕ) : ℝ) := by
  have hcard_split : ((#S - #S' : ℕ) : ℝ) = (#S₁ : ℝ) + ((#(S \ S₁) - #S' : ℕ) : ℝ) := by
    have := card_sdiff_of_subset hS₁sub
    have := card_le_card hS'sub; have := card_le_card hS₁sub
    exact_mod_cast (by omega : #S - #S' = #S₁ + (#(S \ S₁) - #S'))
  have hinc_split : (slopeInterceptIncidences X Y S : ℝ) ≤
      (slopeInterceptIncidences X Y S₁ : ℝ) + (slopeInterceptIncidences X Y (S \ S₁) : ℝ) := by
    have h0 := slopeInterceptIncidences_union_right_le X Y S₁ (S \ S₁)
    rw [union_sdiff_of_subset hS₁sub] at h0
    exact_mod_cast h0
  have hcolR : (slopeInterceptIncidences X Y S₁ : ℝ) ≤ (#X : ℝ) * (#Y : ℝ) + (#S₁ : ℝ) := by
    exact_mod_cast hcol
  have hmul : (#X : ℝ) * (#Y : ℝ) ≤ ((#S₁ : ℝ) / (M : ℝ)) * ((#X : ℝ) * (#Y : ℝ)) :=
    (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
      ((one_le_div (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hS₁gt.le)) (by positivity))
  rw [hcard_split, add_div, add_mul]; linarith

/-- Field-agnostic pruning of `S ⊆ F × F` removing lines with `> M` points of `S`. -/
private lemma exists_pruned_slopeIntercept_subset (X Y : Finset F) {M : ℕ} (hM : 0 < M) :
    ∀ n : ℕ, ∀ S : Finset (F × F), #S ≤ n →
      ∃ S' ⊆ S,
        (∀ s₀ : F, #(S'.filter fun p ↦ p.1 = s₀) ≤ M) ∧
        (∀ c d : F, #(S'.filter fun p ↦ p.2 = c * p.1 + d) ≤ M) ∧
        (slopeInterceptIncidences X Y S : ℝ) ≤
          (slopeInterceptIncidences X Y S' : ℝ) +
            (((#S - #S' : ℕ) : ℝ) / (M : ℝ)) * ((#X : ℝ) * (#Y : ℝ)) +
            ((#S - #S' : ℕ) : ℝ)
  | 0, S, hS => by
    obtain rfl : S = ∅ := card_eq_zero.mp (Nat.le_zero.mp hS)
    exact ⟨∅, Subset.rfl, fun _ ↦ by simp, fun _ _ ↦ by simp, by simp⟩
  | n + 1, S, hS => by
    by_cases hv : ∃ s₀ : F, M < #(S.filter fun p ↦ p.1 = s₀)
    · obtain ⟨s₀, hs₀⟩ := hv
      let S₁ := S.filter fun p ↦ p.1 = s₀
      have hS₁sub : S₁ ⊆ S := filter_subset _ _
      have hS₁pos : 0 < #S₁ := lt_trans hM hs₀
      have hS₂le : #(S \ S₁) ≤ n := by
        have := card_sdiff_of_subset hS₁sub; omega
      obtain ⟨S', hS'sub, hv', hnv', hinc⟩ :=
        exists_pruned_slopeIntercept_subset X Y hM n (S \ S₁) hS₂le
      exact ⟨S', hS'sub.trans sdiff_subset, hv', hnv',
        pruned_slopeIntercept_step X Y hM hS₁sub hs₀ hS'sub
          (slopeInterceptIncidences_vertical_collinear_le X Y s₀ fun _ hp ↦ (mem_filter.mp hp).2)
          hinc⟩
    · push Not at hv
      by_cases hnv : ∃ c d : F, M < #(S.filter fun p ↦ p.2 = c * p.1 + d)
      · obtain ⟨c, d, hcd⟩ := hnv
        let S₁ := S.filter fun p ↦ p.2 = c * p.1 + d
        have hS₁sub : S₁ ⊆ S := filter_subset _ _
        have hS₁pos : 0 < #S₁ := lt_trans hM hcd
        have hS₂le : #(S \ S₁) ≤ n := by
          have := card_sdiff_of_subset hS₁sub; omega
        obtain ⟨S', hS'sub, hv', hnv', hinc⟩ :=
          exists_pruned_slopeIntercept_subset X Y hM n (S \ S₁) hS₂le
        exact ⟨S', hS'sub.trans sdiff_subset, hv', hnv',
          pruned_slopeIntercept_step X Y hM hS₁sub hcd hS'sub
            (slopeInterceptIncidences_nonVertical_collinear_le X Y c d
              fun _ hp ↦ (mem_filter.mp hp).2) hinc⟩
      · push Not at hnv
        exact ⟨S, Subset.rfl, hv, hnv, by simp⟩

private lemma affineMaxCollinear_prod_le_of_pruned (X : Finset F) (S' : Finset (F × F)) {M : ℕ}
    (hv : ∀ s₀ : F, #(S'.filter fun p ↦ p.1 = s₀) ≤ M)
    (hnv : ∀ c d : F, #(S'.filter fun p ↦ p.2 = c * p.1 + d) ≤ M) :
    Projectivization.affineMaxCollinear (X ×ˢ S') ≤ max #X M := by
  rw [Projectivization.affineMaxCollinear_le_iff]
  intro K hKsub hKcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hKcol
  obtain ⟨p₀, v, hv_mem⟩ := hKcol
  by_cases hv2 : v.2 = (0 : F × F)
  · refine (card_le_card_of_injOn Prod.fst (fun p hp ↦ (mem_product.mp (hKsub hp)).1)
      fun p hp q hq hfst ↦ ?_).trans (le_max_left _ _)
    obtain ⟨_, rfl⟩ := hv_mem p hp; obtain ⟨_, rfl⟩ := hv_mem q hq
    exact Prod.ext hfst (by simp [vadd_eq_add, hv2])
  · have hinj_snd : Set.InjOn Prod.snd (K : Set (F × (F × F))) := fun p hp q hq hsnd ↦ by
      obtain ⟨r₁, rfl⟩ := hv_mem p hp; obtain ⟨r₂, rfl⟩ := hv_mem q hq
      have h0 : (r₁ - r₂) • v.2 = 0 := by
        simpa [vadd_eq_add, sub_smul] using sub_eq_zero.mpr hsnd
      rw [sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv2)]
    by_cases hv21 : v.2.1 = 0
    · refine ((card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) hinj_snd).trans
          (hv p₀.2.1)).trans (le_max_right _ _)
      obtain ⟨r, rfl⟩ := hv_mem p hp
      exact mem_filter.mpr ⟨(mem_product.mp (hKsub hp)).2, by simp [vadd_eq_add, hv21]⟩
    · let c : F := v.2.2 / v.2.1
      let d : F := p₀.2.2 - c * p₀.2.1
      refine ((card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) hinj_snd).trans
          (hnv c d)).trans (le_max_right _ _)
      refine mem_filter.mpr ⟨(mem_product.mp (hKsub hp)).2, ?_⟩
      obtain ⟨r, rfl⟩ := hv_mem p hp
      simp only [c, d, vadd_eq_add, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      field_simp [hv21]; ring

private lemma sq_slopeInterceptIncidences_le_affinePlaneIncidences (X Y : Finset F)
    (S' : Finset (F × F)) :
    let P : Finset (F × F × F) := X ×ˢ S'
    let Q : Finset (F × F × F) := (S' ×ˢ X).image fun x ↦ (x.1.1, -x.2, x.1.2)
    (slopeInterceptIncidences X Y S' : ℝ) ^ 2 ≤
      (#Y : ℝ) * (Projectivization.affinePlaneIncidences P Q : ℝ) := by
  intro P Q
  let f : F → Finset (F × F × F) := fun y ↦ (X ×ˢ S').filter fun x ↦ y = x.2.1 * x.1 + x.2.2
  have hcs : (slopeInterceptIncidences X Y S' : ℝ) ^ 2 ≤
      (#Y : ℝ) * ∑ y ∈ Y, (#(f y) : ℝ) ^ 2 := by
    have hsum_eq : slopeInterceptIncidences X Y S' = ∑ y ∈ Y, #(f y) := by
      rw [slopeInterceptIncidences, card_filter, sum_product, sum_product_right]
      exact sum_congr rfl fun _ _ ↦ by rw [card_filter, sum_product]
    rw [hsum_eq, Nat.cast_sum]
    simpa [sum_const, nsmul_eq_mul] using
      sum_mul_sq_le_sq_mul_sq Y (fun _ ↦ (1 : ℝ)) (fun y ↦ (#(f y) : ℝ))
  have hsq_nat : ∑ y ∈ Y, #(f y) ^ 2 ≤ Projectivization.affinePlaneIncidences P Q := by
    rw [Projectivization.affinePlaneIncidences_eq_card_filter,
      show ∑ y ∈ Y, #(f y) ^ 2 = #(Y.biUnion fun y ↦ f y ×ˢ f y) by
        rw [card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ hne
          ((mem_filter.mp (mem_product.mp h₁).1).2.trans
            (mem_filter.mp (mem_product.mp h₂).1).2.symm)]
        exact sum_congr rfl fun _ _ ↦ by rw [card_product, sq]]
    refine card_le_card_of_injOn
      (fun z ↦ ((z.1.1, z.2.2.1, z.2.2.2), (z.1.2.1, -z.2.1, z.1.2.2))) (fun z hz ↦ ?_)
      fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ _ heq ↦ by
        simp only [Prod.mk.injEq, neg_inj] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl
    simp only [mem_coe, mem_biUnion, mem_product, mem_filter, mem_image, f, P, Q] at hz ⊢
    rcases hz with ⟨_, _, ⟨h1, h1eq⟩, ⟨h2, h2eq⟩⟩
    exact ⟨⟨⟨h1.1, h2.2⟩, ⟨(z.1.2, z.2.1), ⟨h1.2, h2.1⟩, rfl⟩⟩, by
      linear_combination h2eq.symm.trans h1eq⟩
  exact hcs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsq_nat) (Nat.cast_nonneg #Y))

private lemma two_thirds_le_sdz_main {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hbn : b ^ 2 ≤ a * n) :
    (a * b * n) ^ (2 / 3 : ℝ) ≤ a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ) := by
  have hbn_pow : b ^ (1 / 6 : ℝ) ≤ (a * n) ^ (1 / 12 : ℝ) := by
    rw [← pow_rpow_eq hb.le (n := 2) (b := 1 / 12) (1 / 6) (by norm_num)]
    exact rpow_le_rpow (by positivity) hbn (by norm_num)
  rw [mul_rpow (by positivity) hn.le, mul_rpow ha.le hb.le,
    ← rpow_mul_rpow_eq hb (a := 1 / 2) (b := 1 / 6) (2 / 3) (by norm_num)]
  have h := mul_le_mul_of_nonneg_left hbn_pow
    (by positivity : 0 ≤ a ^ (2 / 3 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (2 / 3 : ℝ))
  rw [mul_rpow ha.le hn.le] at h
  rw [← rpow_mul_rpow_eq ha (a := 2 / 3) (b := 1 / 12) (3 / 4) (by norm_num),
    ← rpow_mul_rpow_eq hn (a := 2 / 3) (b := 1 / 12) (3 / 4) (by norm_num)]
  linarith

private lemma sdz_rudnev_algebra {a b n M K_rud : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hK : 0 < K_rud) (hbn : b ^ 2 < a * n) (hM_up : M ≤ 2 * (a * b * n) ^ (1 / 3 : ℝ)) :
    b * (K_rud * ((a * n) * sqrt (a * n) + M * (a * n))) ≤
      3 * K_rud * (a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ)) ^ 2 := by
  set mainTerm : ℝ := a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ)
  have hmain_sq : mainTerm ^ 2 = a * n * sqrt (a * n) * b := by
    rw [sqrt_eq_rpow, mul_rpow ha.le hn.le]
    have hsq34 : ∀ {x : ℝ}, 0 < x → (x ^ (3 / 4 : ℝ)) ^ 2 = x * x ^ (1 / 2 : ℝ) := fun {x} hx ↦ by
      rw [← rpow_natCast (x ^ _), ← rpow_mul hx.le,
        ← pow_mul_rpow_eq hx (n := 1) (b := 1 / 2) ((3 / 4 : ℝ) * (2 : ℕ)) (by norm_num), pow_one]
    rw [show mainTerm ^ 2 = (a ^ (3 / 4 : ℝ)) ^ 2 * (b ^ (1 / 2 : ℝ)) ^ 2 *
      (n ^ (3 / 4 : ℝ)) ^ 2 by dsimp [mainTerm]; ring, hsq34 ha, hsq34 hn,
      show (b ^ (1 / 2 : ℝ)) ^ 2 = b by rw [← rpow_natCast (b ^ _), ← rpow_mul hb.le]; norm_num]
    ring
  have h1 : (a * b * n) ^ (4 / 3 : ℝ) ≤ mainTerm ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) (two_thirds_le_sdz_main ha hb hn hbn.le) 2
    rwa [← rpow_natCast ((a * b * n) ^ _), ← rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (2 : ℕ) = (4 / 3 : ℝ) by norm_num] at hsq
  have hM_term : b * (M * (a * n)) ≤ 2 * mainTerm ^ 2 := by
    have h43 := rpow_mul_pow_eq (by positivity : 0 < a * b * n) (a := 1 / 3) (n := 1) (4 / 3)
      (by norm_num)
    rw [pow_one] at h43
    calc
      b * (M * (a * n)) = M * (a * b * n) := by ring
      _ ≤ (2 * (a * b * n) ^ (1 / 3 : ℝ)) * (a * b * n) :=
        mul_le_mul_of_nonneg_right hM_up (by positivity)
      _ = 2 * ((a * b * n) ^ (1 / 3 : ℝ) * (a * b * n)) := by ring
      _ = 2 * (a * b * n) ^ (4 / 3 : ℝ) := by rw [h43]
      _ ≤ 2 * mainTerm ^ 2 := mul_le_mul_of_nonneg_left h1 zero_le_two
  calc
    b * (K_rud * ((a * n) * sqrt (a * n) + M * (a * n)))
        = K_rud * (a * n * sqrt (a * n) * b + b * (M * (a * n))) := by ring
    _ ≤ K_rud * (mainTerm ^ 2 + 2 * mainTerm ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hK.le
    _ = 3 * K_rud * mainTerm ^ 2 := by ring

/-- Nonzero-slope Stevens–de Zeeuw incidence bound without `#X ≤ #Y`: whenever every line in `S`
has nonzero slope (`∀ st ∈ S, st.1 ≠ 0`), `#X ^ 2 > #Y * #S` falls into the fiber bound
`≤ #Y * #S ≤ (#X * #S) ^ (3 / 4) * #Y ^ (1 / 2) + #X * #Y`, while `#X ^ 2 ≤ #Y * #S` gives
`#X ≤ ⌈(#X * #Y * #S) ^ (1 / 3)⌉` directly. -/
private lemma slopeInterceptIncidences_le_of_ne_zero (X Y : Finset F) {S : Finset (F × F)}
    (hS : ∀ st ∈ S, st.1 ≠ 0) {K_rud : ℝ} (hKpos : 0 < K_rud)
    (hplane : ∀ P Q : Finset (F × F × F), #P = #Q → #P ≤ #X * #S →
      (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
        K_rud * ((#P : ℝ) * √(#P : ℝ) + (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ))) :
    (slopeInterceptIncidences X Y S : ℝ) ≤
      (√(3 * K_rud) + 1) * (((#X : ℝ) * (#S : ℝ)) ^ (3 / 4 : ℝ) * (#Y : ℝ) ^ (1 / 2 : ℝ) +
        (#X : ℝ) * (#Y : ℝ) + (#S : ℝ)) := by
  set a : ℝ := (#X : ℝ); set b : ℝ := (#Y : ℝ); set n : ℝ := (#S : ℝ)
  set mainTerm : ℝ := (a * n) ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ)
  set R_term : ℝ := mainTerm + a * b + n
  have hmain_eq : mainTerm = a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ) := by
    dsimp only [mainTerm]; rw [mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
  have h1_le_K : 1 ≤ √(3 * K_rud) + 1 := by linarith [sqrt_nonneg (3 * K_rud)]
  by_cases hzero : #X = 0 ∨ #Y = 0 ∨ #S = 0
  · have h0 : slopeInterceptIncidences X Y S = 0 := by
      rcases hzero with h | h | h <;> simp [slopeInterceptIncidences, card_eq_zero.mp h]
    rw [h0, Nat.cast_zero]; positivity
  push Not at hzero; rcases hzero with ⟨hX0, hY0, hS0⟩
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
  have hb : 0 < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY0)
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hmain_nonneg : 0 ≤ mainTerm := by positivity
  by_cases hbigA : b * n < a ^ 2
  · have htriv : (slopeInterceptIncidences X Y S : ℝ) ≤ b * n := by
      dsimp only [b, n]
      exact_mod_cast slopeInterceptIncidences_le_card_mul_of_ne_zero X Y hS
    have hbn_le_R : b * n ≤ R_term := by
      by_cases hnb : n < b
      · have hna : n < a := by
          by_contra! han
          have h1 : a * a ≤ n * n := mul_le_mul han han ha.le hn.le
          have h2 : n * n < b * n := mul_lt_mul_of_pos_right hnb hn
          linarith [show a ^ 2 = a * a by ring]
        have hbn_le_ab : b * n ≤ a * b := by
          rw [mul_comm b n]; exact mul_le_mul_of_nonneg_right hna.le hb.le
        dsimp only [R_term]; linarith
      · push Not at hnb
        have hbn_le_main : b * n ≤ mainTerm := by
          have h8 : (b * n) ^ 8 ≤ mainTerm ^ 8 := by
            have hmain8 : mainTerm ^ 8 = a ^ 6 * b ^ 4 * n ^ 6 := by
              rw [hmain_eq, show (a ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) * n ^ (3 / 4 : ℝ)) ^ 8 =
                (a ^ (3 / 4 : ℝ)) ^ 8 * (b ^ (1 / 2 : ℝ)) ^ 8 * (n ^ (3 / 4 : ℝ)) ^ 8 by ring,
                ← rpow_natCast (a ^ _), ← rpow_mul ha.le,
                show (3 / 4 : ℝ) * (8 : ℕ) = (6 : ℕ) by norm_num, rpow_natCast,
                ← rpow_natCast (b ^ _), ← rpow_mul hb.le,
                show (1 / 2 : ℝ) * (8 : ℕ) = (4 : ℕ) by norm_num, rpow_natCast,
                ← rpow_natCast (n ^ _), ← rpow_mul hn.le,
                show (3 / 4 : ℝ) * (8 : ℕ) = (6 : ℕ) by norm_num, rpow_natCast]
            rw [hmain8]
            have ha6 : (b * n) ^ 3 ≤ a ^ 6 := by
              simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) hbigA.le 3
            have hb5 : b ^ 5 * n ^ 5 ≤ b ^ 4 * n ^ 6 := by
              simpa [show (b ^ 4 * n ^ 5) * b = b ^ 5 * n ^ 5 by ring,
                show (b ^ 4 * n ^ 5) * n = b ^ 4 * n ^ 6 by ring] using
                mul_le_mul_of_nonneg_left hnb (by positivity : 0 ≤ b ^ 4 * n ^ 5)
            calc
              (b * n) ^ 8 = (b ^ 5 * n ^ 5) * (b * n) ^ 3 := by ring
              _ ≤ (b ^ 4 * n ^ 6) * a ^ 6 :=
                mul_le_mul hb5 ha6 (by positivity) (by positivity)
              _ = a ^ 6 * b ^ 4 * n ^ 6 := by ring
          have hr := rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rwa [pow_rpow_eq (by positivity) 1 (by norm_num), rpow_one,
            pow_rpow_eq (by positivity) 1 (by norm_num), rpow_one] at hr
        dsimp only [R_term]; linarith [mul_nonneg ha.le hb.le]
    exact (htriv.trans hbn_le_R).trans ((one_mul R_term).symm.trans_le
      (mul_le_mul_of_nonneg_right h1_le_K (by positivity)))
  push Not at hbigA
  by_cases hbigB : a * n ≤ b ^ 2
  · have htriv : (slopeInterceptIncidences X Y S : ℝ) ≤ a * n := by
      dsimp only [a, n]
      exact_mod_cast slopeInterceptIncidences_le_mul_left X Y S
    have hpow : (a * n) ^ (1 / 4 : ℝ) ≤ b ^ (1 / 2 : ℝ) := by
      rw [← pow_rpow_eq hb.le (n := 2) (b := 1 / 4) (1 / 2) (by norm_num)]
      exact rpow_le_rpow (by positivity) hbigB (by norm_num)
    have hle : a * n ≤ mainTerm := by
      calc
        a * n = (a * n) ^ (3 / 4 : ℝ) * (a * n) ^ (1 / 4 : ℝ) := by
          rw [rpow_mul_rpow_eq (by positivity) 1 (by norm_num), rpow_one]
        _ ≤ (a * n) ^ (3 / 4 : ℝ) * b ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    have hR : mainTerm ≤ R_term := by dsimp only [R_term]; linarith [mul_nonneg ha.le hb.le]
    exact (htriv.trans (hle.trans hR)).trans
      ((one_mul R_term).symm.trans_le (mul_le_mul_of_nonneg_right h1_le_K (by positivity)))
  push Not at hbigB
  have hge1 : (1 : ℝ) ≤ a * b * n := by
    dsimp only [a, b, n]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hX0) (Nat.pos_of_ne_zero hY0))
      (Nat.pos_of_ne_zero hS0)
  let M : ℕ := Nat.ceil ((a * b * n) ^ (1 / 3 : ℝ))
  have hM_low : (a * b * n) ^ (1 / 3 : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M :=
    Nat.cast_pos.mp (lt_of_lt_of_le one_pos ((one_le_rpow hge1 (by norm_num)).trans hM_low))
  have hM_up : (M : ℝ) ≤ 2 * (a * b * n) ^ (1 / 3 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (a * b * n) ^ (1 / 3 : ℝ)),
      one_le_rpow hge1 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have ha_le_M : #X ≤ M := by
    have ha3 : a ^ 3 ≤ a * b * n := by
      simpa [pow_succ, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hbigA ha.le
    have h := rpow_le_rpow (by positivity) ha3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [pow_rpow_eq ha.le 1 (by norm_num), rpow_one] at h
    exact Nat.cast_le.mp (h.trans hM_low)
  obtain ⟨S', hS'sub, hv', hnv', hS'inc⟩ :=
    exists_pruned_slopeIntercept_subset X Y hM_pos #S S le_rfl
  have hrem_le : (((#S - #S' : ℕ) : ℝ) / (M : ℝ)) * (a * b) + ((#S - #S' : ℕ) : ℝ) ≤
      mainTerm + n := by
    have hdiff_le : ((#S - #S' : ℕ) : ℝ) ≤ n := by
      dsimp only [n]; exact_mod_cast Nat.sub_le #S #S'
    have hdiv : (((#S - #S' : ℕ) : ℝ) / (M : ℝ)) * (a * b) ≤ (a * b * n) ^ (2 / 3 : ℝ) :=
      calc
        _ ≤ (a * b * n) / (M : ℝ) := by
          rw [show (a * b * n) / (M : ℝ) = (n / (M : ℝ)) * (a * b) by ring]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hdiff_le (Nat.cast_nonneg M)) (by positivity)
        _ ≤ (a * b * n) / (a * b * n) ^ (1 / 3 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hM_low
        _ = (a * b * n) ^ (2 / 3 : ℝ) := by
          rw [div_eq_iff (by positivity : (a * b * n) ^ (1 / 3 : ℝ) ≠ 0),
            rpow_mul_rpow_eq (by positivity) 1 (by norm_num), rpow_one]
    rw [hmain_eq]
    linarith [two_thirds_le_sdz_main ha hb hn hbigB.le]
  let P : Finset (F × F × F) := X ×ˢ S'
  let Q : Finset (F × F × F) := (S' ×ˢ X).image fun x ↦ (x.1.1, -x.2, x.1.2)
  have hQP_eq : #P = #Q := by
    rw [card_image_of_injective _ (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [Prod.mk.injEq, neg_inj] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl),
      card_product, card_product, Nat.mul_comm]
  have hP_le_XS : #P ≤ #X * #S :=
    (card_product X S').trans_le (Nat.mul_le_mul_left #X (card_le_card hS'sub))
  have hPle : (#P : ℝ) ≤ a * n := by dsimp only [a, n]; exact_mod_cast hP_le_XS
  have hcoll : (Projectivization.affineMaxCollinear P : ℝ) ≤ (M : ℝ) := by
    have h1 := affineMaxCollinear_prod_le_of_pruned X S' hv' hnv'
    rw [max_eq_right ha_le_M] at h1; exact_mod_cast h1
  have hRud_bound : (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
      K_rud * ((a * n) * √(a * n) + (M : ℝ) * (a * n)) := by
    refine (hplane P Q hQP_eq hP_le_XS).trans (mul_le_mul_of_nonneg_left ?_ hKpos.le)
    linarith [mul_le_mul hPle (sqrt_le_sqrt hPle) (sqrt_nonneg _) (by positivity),
      mul_le_mul hcoll hPle (by positivity) (Nat.cast_nonneg M)]
  have hS'lin : (slopeInterceptIncidences X Y S' : ℝ) ≤ √(3 * K_rud) * mainTerm := by
    rw [← sqrt_sq (Nat.cast_nonneg _), hmain_eq]
    exact (sqrt_le_sqrt ((sq_slopeInterceptIncidences_le_affinePlaneIncidences X Y S').trans
      ((mul_le_mul_of_nonneg_left hRud_bound hb.le).trans
        (sdz_rudnev_algebra ha hb hn hKpos hbigB hM_up)))).trans_eq
      (by rw [sqrt_mul (by positivity), sqrt_sq (by positivity)])
  have hextra : 0 ≤ √(3 * K_rud) * (a * b + n) + a * b :=
    add_nonneg (mul_nonneg (sqrt_nonneg _) (by positivity)) (mul_nonneg ha.le hb.le)
  have hexpand : (√(3 * K_rud) + 1) * R_term =
      √(3 * K_rud) * mainTerm + mainTerm + n + (√(3 * K_rud) * (a * b + n) + a * b) := by
    dsimp only [R_term]; ring
  rw [hexpand]; linarith

/-- Unified affine 3D point–plane bound on equal-size sets `#P = #Q` across all fields `F` of
characteristic `p` (`CharP F p`) under `p ≠ 0 → (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2`. -/
private lemma exists_const_affinePlaneIncidences_eq_card_le_charP.{u} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K_rud : ℝ, 0 < K_rud ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p] (P Q : Finset (F × F × F)),
        #P = #Q → (p ≠ 0 → (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2) →
          (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
            K_rud * ((#P : ℝ) * √(#P : ℝ) +
              (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)) := by
  obtain ⟨C_z, hCz_pos, hCz⟩ := Projectivization.exists_const_affinePlaneIncidences_le_charZero.{u}
  obtain ⟨C_p, hUp⟩ := Projectivization.rudnevPointPlaneMegatheorem.{u}
  let K_rud : ℝ := max C_z (2 * Projectivization.rudnevPartitionConst C_p C₀)
  refine ⟨K_rud, lt_of_lt_of_le hCz_pos (le_max_left _ _), fun F _ p _ P Q hPQ hp_cap ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have : CharZero F := CharP.charP_to_charZero F
    have h1 := hCz F P Q hPQ.le
    rw [show (#Q : ℝ) = (#P : ℝ) by rw [hPQ]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h1 := Projectivization.affinePlaneIncidences_le_of_rudnevPointPlaneBound_of_card_le_mul_sq
      (hUp.rudnevPointPlaneBound F p hp0) hC₀ (hp_cap hp0) (Q := Q)
    rw [show (#Q : ℝ) = (#P : ℝ) by rw [hPQ], show
      Projectivization.rudnevPartitionConst C_p C₀ *
          ((#P : ℝ) * √(#P : ℝ) + (#P : ℝ) * √(#P : ℝ) +
            (Projectivization.affineMaxCollinear P : ℝ) * ((#P : ℝ) + (#P : ℝ))) =
        (2 * Projectivization.rudnevPartitionConst C_p C₀) *
          ((#P : ℝ) * √(#P : ℝ) + (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)) by
      ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end NonZeroSlopeEngine

/-! ### 4. Large-regime `ZMod p` helpers via `Finset.abs_dotProdIncidenceCard_sub_le` -/

section LargeRegimeHelpers

private lemma dotProdIncidenceCard_one_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (E G : Finset (Fin 2 → F)) :
    (dotProdIncidenceCard E G 1 : ℝ) ≤
      ((#E : ℝ) * (#G : ℝ)) / (Fintype.card F : ℝ) +
        √((#E : ℝ) * (#G : ℝ)) * √(Fintype.card F : ℝ) := by
  have hdisc := abs_dotProdIncidenceCard_sub_le E G (one_ne_zero : (1 : F) ≠ 0)
  have hup : (dotProdIncidenceCard E G 1 : ℝ) ≤
      (#E : ℝ) * (#G : ℝ) / (Fintype.card F : ℝ) +
        √((#E : ℝ) * (#G : ℝ)) * (Fintype.card F : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) := by
    linarith [(abs_le.mp hdisc).2]
  exact hup.trans_eq (by rw [show (((2 : ℕ) - 1 : ℝ) / 2) = (1 / 2 : ℝ) by norm_num,
    ← sqrt_eq_rpow])

/-- Algebraic conversion in the `M₃ > p ^ 2` regime: when `p ^ 2 < M₃` and
`M₃ * Y ^ 2 ≤ C₀ * p ^ 4`,
`(M₃ * Y) / p + √(M₃ * Y) * √p ≤ (C₀ ^ (1 / 4) + 1) * M₃ ^ (3 / 4) * Y ^ (1 / 2)`. -/
private lemma vinh_large_regime_algebra {M₃ Y pr C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hM₃ : 0 < M₃) (hY : 0 ≤ Y) (hp : 0 < pr)
    (hgt : pr ^ 2 < M₃) (hcap : M₃ * Y ^ 2 ≤ C₀ * pr ^ 4) :
    M₃ * Y / pr + √(M₃ * Y) * √pr ≤
      (C₀ ^ (1 / 4 : ℝ) + 1) * (M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le hY with rfl | hYpos
  · simp
  have hterm1 : M₃ * Y / pr ≤ C₀ ^ (1 / 4 : ℝ) * (M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
    have h4 := rpow_le_rpow (by positivity) hcap (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [mul_rpow hM₃.le (by positivity), pow_rpow_eq hYpos.le (1 / 2) (by norm_num),
      mul_rpow hC₀ (by positivity), pow_rpow_eq hp.le 1 (by norm_num), rpow_one] at h4
    rw [div_le_iff₀ hp]
    calc
      M₃ * Y = (M₃ ^ (3 / 4 : ℝ) * M₃ ^ (1 / 4 : ℝ)) *
          (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
        rw [rpow_mul_rpow_eq hM₃ 1 (by norm_num), rpow_one,
          rpow_mul_rpow_eq hYpos 1 (by norm_num), rpow_one]
      _ = (M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 2 : ℝ)) *
          (M₃ ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 4 + 1 / 4 : ℝ)) * (C₀ ^ (1 / 4 : ℝ) * pr) := by
        norm_num; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = C₀ ^ (1 / 4 : ℝ) * (M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 2 : ℝ)) * pr := by norm_num; ring
  have hterm2 : √(M₃ * Y) * √pr ≤ M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) := by
    have hp_le : pr ^ (1 / 2 : ℝ) ≤ M₃ ^ (1 / 4 : ℝ) := by
      have h4 := rpow_le_rpow (by positivity) hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [pow_rpow_eq hp.le (1 / 2) (by norm_num)] at h4
    rw [sqrt_eq_rpow, sqrt_eq_rpow, mul_rpow hM₃.le hYpos.le]
    calc
      M₃ ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) * pr ^ (1 / 2 : ℝ) ≤
          M₃ ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) * M₃ ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hp_le (by positivity)
      _ = (M₃ ^ (1 / 2 : ℝ) * M₃ ^ (1 / 4 : ℝ)) * Y ^ (1 / 2 : ℝ) := by ring
      _ = M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) := by
        rw [rpow_mul_rpow_eq hM₃ (3 / 4) (by norm_num)]
  linarith

private lemma vinh_zmod_bound {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {p : ℕ} [Fact p.Prime]
    {N M₃' M₃ Y : ℝ} (hY : 0 ≤ Y) (hgt : (p : ℝ) ^ 2 < M₃')
    (hM₃_le : M₃' ≤ M₃) (hcap : M₃ * Y ^ 2 ≤ C₀ * (p : ℝ) ^ 4)
    (hvinh : N ≤ (M₃' * Y) / (p : ℝ) + √(M₃' * Y) * √(p : ℝ)) :
    N ≤ (C₀ ^ (1 / 4 : ℝ) + 1) * (M₃ ^ (3 / 4 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hM₃'_pos : 0 < M₃' := lt_trans (by positivity) hgt
  have hcap' : M₃' * Y ^ 2 ≤ C₀ * (p : ℝ) ^ 4 :=
    (mul_le_mul_of_nonneg_right hM₃_le (by positivity)).trans hcap
  exact (hvinh.trans (vinh_large_regime_algebra hC₀ hM₃'_pos hY hp_pos hgt hcap')).trans
    (mul_le_mul_of_nonneg_left (rpow_three_quarters_mul_half_mono hM₃'_pos.le hM₃_le hY)
      (by positivity))

end LargeRegimeHelpers

/-! ### 5. Proof of Lemma 7 (``, `c = a * b + d`) -/

section SdZCP

variable {F : Type*} [Field F] [DecidableEq F]

private lemma bilinearAddMulFinset_filter_le {A B C D : Finset F}
    (p : (F × F) × (F × F) → Prop) [DecidablePred p]
    {X Y : Finset F} (proj : (F × F) × (F × F) → F × F)
    (hmaps : ∀ t ∈ (bilinearAddMulFinset A B C D).filter p, proj t ∈ X ×ˢ Y)
    (hinj : Set.InjOn proj ↑((bilinearAddMulFinset A B C D).filter p)) :
    #(bilinearAddMulFinset A B C D) ≤
      #((bilinearAddMulFinset A B C D).filter fun t ↦ ¬ p t) + #X * #Y :=
  card_le_card_filter_not_add _ p ((card_product X Y) ▸ card_le_card_of_injOn proj hmaps hinj)

private lemma bilinearAddMulCount_le_erase_zero_first (A B C D : Finset F) :
    bilinearAddMulCount A B C D ≤ bilinearAddMulCount (A.erase 0) B C D + #B * #C := by
  rw [bilinearAddMulCount_def, bilinearAddMulCount_def,
    show bilinearAddMulFinset (A.erase 0) B C D =
      (bilinearAddMulFinset A B C D).filter (fun t ↦ ¬ t.1.1 = 0) by
      ext t; simp [mem_bilinearAddMulFinset, mem_erase, and_comm, and_left_comm, and_assoc]]
  refine bilinearAddMulFinset_filter_le (fun t ↦ t.1.1 = 0) (fun t ↦ (t.1.2, t.2.1))
    (fun t ht ↦ mem_product.mpr ⟨(mem_bilinearAddMulFinset.mp (mem_filter.mp ht).1).2.1,
      (mem_bilinearAddMulFinset.mp (mem_filter.mp ht).1).2.2.1⟩)
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₂ heq ↦ ?_
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  rcases mem_filter.mp h₁ with ⟨hm₁, rfl⟩; rcases mem_filter.mp h₂ with ⟨hm₂, rfl⟩
  have hd₁ := (mem_bilinearAddMulFinset.mp hm₁).2.2.2.2
  have hd₂ := (mem_bilinearAddMulFinset.mp hm₂).2.2.2.2
  simp only [zero_mul, zero_add] at hd₁ hd₂
  exact Prod.ext rfl (Prod.ext rfl (hd₁.symm.trans hd₂))

private lemma bilinearAddMulCount_le_erase_zero_second (A B C D : Finset F) :
    bilinearAddMulCount A B C D ≤ bilinearAddMulCount A (B.erase 0) C D + #A * #D := by
  rw [bilinearAddMulCount_def, bilinearAddMulCount_def,
    show bilinearAddMulFinset A (B.erase 0) C D =
      (bilinearAddMulFinset A B C D).filter (fun t ↦ ¬ t.1.2 = 0) by
      ext t; simp [mem_bilinearAddMulFinset, mem_erase, and_comm, and_left_comm, and_assoc]]
  refine bilinearAddMulFinset_filter_le (fun t ↦ t.1.2 = 0) (fun t ↦ (t.1.1, t.2.2))
    (fun t ht ↦ mem_product.mpr ⟨(mem_bilinearAddMulFinset.mp (mem_filter.mp ht).1).1,
      (mem_bilinearAddMulFinset.mp (mem_filter.mp ht).1).2.2.2.1⟩)
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₂ heq ↦ ?_
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  rcases mem_filter.mp h₁ with ⟨hm₁, rfl⟩; rcases mem_filter.mp h₂ with ⟨hm₂, rfl⟩
  have hc₁ := (mem_bilinearAddMulFinset.mp hm₁).2.2.2.2
  have hc₂ := (mem_bilinearAddMulFinset.mp hm₂).2.2.2.2
  simp only [mul_zero, zero_add] at hc₁ hc₂
  exact Prod.ext rfl (Prod.ext (hc₁.trans hc₂.symm) rfl)

private lemma bilinearAddMulCount_le_erase_zero_third {A : Finset F} (hA0 : (0 : F) ∉ A)
    (B C D : Finset F) :
    bilinearAddMulCount A B C D ≤ bilinearAddMulCount A B (C.erase 0) D + #A * #D := by
  rw [bilinearAddMulCount_def, bilinearAddMulCount_def,
    show bilinearAddMulFinset A B (C.erase 0) D =
      (bilinearAddMulFinset A B C D).filter (fun t ↦ ¬ t.2.1 = 0) by
      ext t; simp [mem_bilinearAddMulFinset, mem_erase, and_comm, and_left_comm, and_assoc]]
  refine bilinearAddMulFinset_filter_le (fun t ↦ t.2.1 = 0) (fun t ↦ (t.1.1, t.2.2))
    (fun t ht ↦ mem_product.mpr ⟨(mem_bilinearAddMulFinset.mp (mem_filter.mp ht).1).1,
      (mem_bilinearAddMulFinset.mp (mem_filter.mp ht).1).2.2.2.1⟩)
    fun ⟨⟨a₁, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₂ heq ↦ ?_
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  rcases mem_filter.mp h₁ with ⟨hm₁, rfl⟩; rcases mem_filter.mp h₂ with ⟨hm₂, rfl⟩
  have ha₁ : a₁ ≠ 0 := fun h0 ↦ hA0 (h0 ▸ (mem_bilinearAddMulFinset.mp hm₁).1)
  have hb₁ := (mem_bilinearAddMulFinset.mp hm₁).2.2.2.2
  have hb₂ := (mem_bilinearAddMulFinset.mp hm₂).2.2.2.2
  exact Prod.ext (Prod.ext rfl (mul_left_cancel₀ ha₁ (add_right_cancel (hb₁.symm.trans hb₂)))) rfl

/-- Zero-removal inequalities for `bilinearAddMulCount`: peeling `0` out of `A`, `B`, `C` costs
at most `#B * #C + 2 * (#A * #D)`. -/
private lemma bilinearAddMulCount_le_erase_zero (A B C D : Finset F) :
    bilinearAddMulCount A B C D ≤
      bilinearAddMulCount (A.erase 0) (B.erase 0) (C.erase 0) D + #B * #C + 2 * (#A * #D) := by
  have h1 := bilinearAddMulCount_le_erase_zero_first A B C D
  have h2 := bilinearAddMulCount_le_erase_zero_second (A.erase 0) B C D
  have h3 := bilinearAddMulCount_le_erase_zero_third (notMem_erase 0 A) (B.erase 0) C D
  have hAD : #(A.erase 0) * #D ≤ #A * #D := Nat.mul_le_mul_right #D (card_erase_le (a := 0))
  omega

/-- Identification of `bilinearAddMulCount A B C D` with `slopeInterceptIncidences A D S` via
`(b, c) ↦ (-b, c)`. -/
private lemma bilinearAddMulCount_eq_slopeInterceptIncidences (A B C D : Finset F) :
    let S := (B ×ˢ C).image fun bc ↦ (-bc.1, bc.2)
    #S = #B * #C ∧
      ((0 : F) ∉ B → ∀ st ∈ S, st.1 ≠ 0) ∧
      bilinearAddMulCount A B C D = slopeInterceptIncidences A D S := by
  intro S
  let φ : F × F → F × F := fun bc ↦ (-bc.1, bc.2)
  have hinj : Function.Injective φ :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2
  refine ⟨by rw [card_image_of_injective _ hinj, card_product], fun hB0 st hst ↦ ?_, ?_⟩
  · obtain ⟨⟨b, _⟩, hbc, rfl⟩ := mem_image.mp hst
    exact neg_ne_zero.mpr fun hb0 ↦ hB0 (hb0 ▸ (mem_product.mp hbc).1)
  · rw [bilinearAddMulCount_def, slopeInterceptIncidences]
    refine card_bij (fun t _ ↦ ((t.1.1, t.2.2), φ (t.1.2, t.2.1)))
      (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht ↦ ?_)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ ?_)
      (fun ⟨⟨a, d⟩, ⟨m, c⟩⟩ h ↦ ?_)
    · rw [mem_bilinearAddMulFinset] at ht
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ht.1, ht.2.2.2.1⟩,
        mem_image_of_mem φ (mem_product.mpr ⟨ht.2.1, ht.2.2.1⟩)⟩, ?_⟩
      dsimp only [φ]; linear_combination -ht.2.2.2.2
    · simp only [φ, Prod.mk.injEq, neg_inj] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · rcases mem_filter.mp h with ⟨hmem, heq⟩
      rcases mem_product.mp hmem with ⟨had, hmc⟩; rcases mem_product.mp had with ⟨ha, hd⟩
      obtain ⟨⟨b, c'⟩, hbc, hpair⟩ := mem_image.mp hmc; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases mem_product.mp hbc with ⟨hb, hc⟩
      refine ⟨((a, b), (c', d)), mem_bilinearAddMulFinset.mpr ⟨ha, hb, hc, hd, ?_⟩, rfl⟩
      dsimp only at heq; linear_combination -heq

private lemma bilinearAddMulCount_le_of_planeBound (A B C D : Finset F) {K_rud : ℝ} (hK : 0 < K_rud)
    (hplane : ∀ P Q : Finset (F × F × F), #P = #Q →
      #P ≤ #(A.erase 0) * (#(B.erase 0) * #(C.erase 0)) →
        (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
          K_rud * ((#P : ℝ) * √(#P : ℝ) +
            (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ))) :
    (bilinearAddMulCount A B C D : ℝ) ≤
      (√(3 * K_rud) + 3) *
        ((((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ^ (3 / 4 : ℝ) * (#D : ℝ) ^ (1 / 2 : ℝ)) +
          (#A : ℝ) * (#D : ℝ) + (#B : ℝ) * (#C : ℝ)) := by
  let A' := A.erase 0; let B' := B.erase 0; let C' := C.erase 0
  set M_term : ℝ := (((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ^ (3 / 4 : ℝ) * (#D : ℝ) ^ (1 / 2 : ℝ))
  set R_term : ℝ := M_term + (#A : ℝ) * (#D : ℝ) + (#B : ℝ) * (#C : ℝ)
  have hpeel : (bilinearAddMulCount A B C D : ℝ) ≤
      (bilinearAddMulCount A' B' C' D : ℝ) + (#B : ℝ) * (#C : ℝ) + 2 * ((#A : ℝ) * (#D : ℝ)) := by
    exact_mod_cast bilinearAddMulCount_le_erase_zero A B C D
  have hA' : (#A' : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr card_erase_le
  have hB' : (#B' : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr card_erase_le
  have hC' : (#C' : ℝ) ≤ (#C : ℝ) := Nat.cast_le.mpr card_erase_le
  have hM₃_le : (#A' : ℝ) * (#B' : ℝ) * (#C' : ℝ) ≤ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) :=
    mul_le_mul (mul_le_mul hA' hB' (by positivity) (by positivity)) hC'
      (by positivity) (by positivity)
  have hmain_mono := rpow_three_quarters_mul_half_mono (by positivity) hM₃_le (Nat.cast_nonneg #D)
  obtain ⟨hScard, hSne, hSeq⟩ := bilinearAddMulCount_eq_slopeInterceptIncidences A' B' C' D
  rw [hSeq] at hpeel
  have hsdz := slopeInterceptIncidences_le_of_ne_zero A' D
    (hSne (notMem_erase 0 B)) hK fun P Q hPQ hP_le ↦ hplane P Q hPQ (hScard ▸ hP_le)
  rw [hScard, show (#A' : ℝ) * ((#B' * #C' : ℕ) : ℝ) = (#A' : ℝ) * (#B' : ℝ) * (#C' : ℝ) by
    push_cast; ring] at hsdz
  have hAD_le : (#A' : ℝ) * (#D : ℝ) ≤ (#A : ℝ) * (#D : ℝ) :=
    mul_le_mul_of_nonneg_right hA' (by positivity)
  have hBC_le : ((#B' * #C' : ℕ) : ℝ) ≤ (#B : ℝ) * (#C : ℝ) := by
    push_cast; exact mul_le_mul hB' hC' (by positivity) (by positivity)
  have hsdz' := hsdz.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ R_term by dsimp only [R_term, M_term]; linarith) (by positivity))
  have hM_nonneg : 0 ≤ M_term := by positivity
  have hBC_nonneg : 0 ≤ (#B : ℝ) * (#C : ℝ) := by positivity
  rw [show (√(3 * K_rud) + 3) * R_term = (√(3 * K_rud) + 1) * R_term + 2 * R_term by ring]
  dsimp only [R_term] at hsdz' ⊢; linarith

/-- Dot-product discrepancy bound for `c = a * b + d` over a finite field when `0 ∉ C`:
injects `(a, c) ↦ ![a / c, c⁻¹]` and `(b, d) ↦ ![b, d]` into `Finset.dotProdIncidenceCard`. -/
private lemma bilinearAddMulCount_le_vinh [Fintype F] {A B C D : Finset F} (hC0 : (0 : F) ∉ C) :
    (bilinearAddMulCount A B C D : ℝ) ≤
      ((#A : ℝ) * (#B : ℝ) * (#C : ℝ) * (#D : ℝ)) / (Fintype.card F : ℝ) +
        √((#A : ℝ) * (#B : ℝ) * (#C : ℝ) * (#D : ℝ)) * √(Fintype.card F : ℝ) := by
  let f : F × F → (Fin 2 → F) := fun ac ↦ ![ac.1 / ac.2, ac.2⁻¹]
  let g : F × F → (Fin 2 → F) := fun bd ↦ ![bd.1, bd.2]
  have hf_inj : Set.InjOn f ((A ×ˢ C : Finset (F × F)) : Set (F × F)) := by
    rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ _ heq
    have hc₁ : c₁ ≠ 0 := fun h0 ↦ hC0 (h0 ▸ (mem_product.mp (mem_coe.mp h₁)).2)
    have h1 := congrFun heq 1; simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    obtain rfl := inv_injective h1
    have h0 := congrFun heq 0; simp only [f, Matrix.cons_val_zero] at h0
    exact Prod.ext ((div_left_inj₀ hc₁).mp h0) rfl
  have hg_inj : Function.Injective g := fun ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ heq ↦
    Prod.ext (by simpa [g] using congrFun heq 0) (by simpa [g] using congrFun heq 1)
  let E := (A ×ˢ C).image f; let G := (B ×ˢ D).image g
  have hEcard : #E = #A * #C := by rw [card_image_of_injOn hf_inj, card_product]
  have hGcard : #G = #B * #D := by rw [card_image_of_injective _ hg_inj, card_product]
  have hcount : bilinearAddMulCount A B C D = dotProdIncidenceCard E G 1 := by
    rw [bilinearAddMulCount_def, dotProdIncidenceCard_def]
    refine card_bij (fun t _ ↦ (f (t.1.1, t.2.1), g (t.1.2, t.2.2)))
      (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht ↦ ?_)
      (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ h₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h₂ heq ↦ ?_)
      (fun ⟨u, v⟩ huv ↦ ?_)
    · simp only [mem_bilinearAddMulFinset] at ht
      have hc0 : c ≠ 0 := fun h0 ↦ hC0 (h0 ▸ ht.2.2.1)
      rw [mem_dotProdIncidenceFinset_iff]
      refine ⟨mem_image_of_mem f (mem_product.mpr ⟨ht.1, ht.2.2.1⟩),
        mem_image_of_mem g (mem_product.mpr ⟨ht.2.1, ht.2.2.2.1⟩), ?_⟩
      simp only [f, g, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hc0]; linear_combination -ht.2.2.2.2
    · simp only [mem_bilinearAddMulFinset] at h₁ h₂
      dsimp only at heq
      have hac := hf_inj (mem_coe.mpr (mem_product.mpr ⟨h₁.1, h₁.2.2.1⟩))
        (mem_coe.mpr (mem_product.mpr ⟨h₂.1, h₂.2.2.1⟩)) (Prod.mk.inj heq).1
      have hbd := hg_inj (Prod.mk.inj heq).2
      rcases Prod.mk.inj hac with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hbd with ⟨rfl, rfl⟩; rfl
    · rw [mem_dotProdIncidenceFinset_iff] at huv
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := mem_image.mp huv.1
      obtain ⟨⟨b, d⟩, hbd, rfl⟩ := mem_image.mp huv.2.1
      rcases mem_product.mp hac with ⟨ha, hc⟩; rcases mem_product.mp hbd with ⟨hb, hd⟩
      have hc0 : c ≠ 0 := fun h0 ↦ hC0 (h0 ▸ hc)
      refine ⟨((a, b), (c, d)), mem_bilinearAddMulFinset.mpr ⟨ha, hb, hc, hd, ?_⟩, rfl⟩
      have hdot := huv.2.2
      simp only [f, g, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hdot
      field_simp [hc0] at hdot; linear_combination -hdot
  rw [hcount]
  refine (dotProdIncidenceCard_one_le E G).trans_eq ?_
  rw [show (#E : ℝ) * (#G : ℝ) = (#A : ℝ) * (#B : ℝ) * (#C : ℝ) * (#D : ℝ) by
    rw [hEcard, hGcard]; push_cast; ring]

/-- **Rudnev–Shakan–Shkredov bilinear `c = a * b + d` bound over `ZMod p`**: for every `C₀ ≥ 0`,
there exists `K > 0` such that for every prime `p` and `A, B, C, D : Finset (ZMod p)` satisfying
`(#A : ℝ) * (#B : ℝ) * (#C : ℝ) * (#D : ℝ) ^ 2 ≤ C₀ * (p : ℝ) ^ 4`, the solution count
`bilinearAddMulCount A B C D` is at most
`K * (((#A * #B * #C) ^ (3 / 4) * (#D) ^ (1 / 2)) + #A * #D + #B * #C)`. -/
theorem exists_const_bilinearAddMulCount_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C D : Finset (ZMod p)),
        (#A : ℝ) * (#B : ℝ) * (#C : ℝ) * (#D : ℝ) ^ 2 ≤ C₀ * (p : ℝ) ^ 4 →
          (bilinearAddMulCount A B C D : ℝ) ≤
            K * ((((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ^ (3 / 4 : ℝ) * (#D : ℝ) ^ (1 / 2 : ℝ)) +
              (#A : ℝ) * (#D : ℝ) + (#B : ℝ) * (#C : ℝ)) := by
  obtain ⟨C_rud, hC_rud_pos, hRud⟩ := Projectivization.exists_const_affinePlaneIncidences_le_zmod
  let K : ℝ := max (√(3 * C_rud) + 3) (C₀ ^ (1 / 4 : ℝ) + 3)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun p _ A B C D hcap ↦ ?_⟩
  let A' := A.erase 0; let B' := B.erase 0; let C' := C.erase 0
  set M_term : ℝ := (((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ^ (3 / 4 : ℝ) * (#D : ℝ) ^ (1 / 2 : ℝ))
  set R_term : ℝ := M_term + (#A : ℝ) * (#D : ℝ) + (#B : ℝ) * (#C : ℝ)
  have hR_nonneg : 0 ≤ R_term := by positivity
  by_cases hregime : (#A' : ℝ) * (#B' : ℝ) * (#C' : ℝ) ≤ (p : ℝ) ^ 2
  · have hsmall := bilinearAddMulCount_le_of_planeBound A B C D hC_rud_pos fun P Q hPQ hP_le ↦ by
      have h1 : (#P : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) * (#C' : ℝ) :=
        (Nat.cast_le.mpr hP_le).trans_eq (by push_cast; ring)
      simpa [hPQ] using hRud p P Q hPQ.le (by exact_mod_cast h1.trans hregime)
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nonneg)
  · push Not at hregime
    have hpeel : (bilinearAddMulCount A B C D : ℝ) ≤
        (bilinearAddMulCount A' B' C' D : ℝ) + (#B : ℝ) * (#C : ℝ) +
          2 * ((#A : ℝ) * (#D : ℝ)) := by
      exact_mod_cast bilinearAddMulCount_le_erase_zero A B C D
    have hM₃_le : (#A' : ℝ) * (#B' : ℝ) * (#C' : ℝ) ≤ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) :=
      mul_le_mul (mul_le_mul (Nat.cast_le.mpr card_erase_le) (Nat.cast_le.mpr card_erase_le)
        (by positivity) (by positivity)) (Nat.cast_le.mpr card_erase_le)
        (by positivity) (by positivity)
    have hvinh := bilinearAddMulCount_le_vinh (A := A') (B := B') (D := D) (notMem_erase 0 C)
    rw [ZMod.card p] at hvinh
    have hinner : (bilinearAddMulCount A' B' C' D : ℝ) ≤ (C₀ ^ (1 / 4 : ℝ) + 1) * M_term :=
      vinh_zmod_bound hC₀ (Nat.cast_nonneg #D) hregime hM₃_le hcap
        (by simpa [mul_assoc] using hvinh)
    have hstep : (bilinearAddMulCount A B C D : ℝ) ≤ (C₀ ^ (1 / 4 : ℝ) + 3) * R_term := by
      set E_rem : ℝ := 2 * M_term +
        C₀ ^ (1 / 4 : ℝ) * ((#A : ℝ) * (#D : ℝ) + (#B : ℝ) * (#C : ℝ)) +
        ((#A : ℝ) * (#D : ℝ) + 2 * ((#B : ℝ) * (#C : ℝ)))
      have hextra : 0 ≤ E_rem := by positivity
      have hexpand : (C₀ ^ (1 / 4 : ℝ) + 3) * R_term =
          (C₀ ^ (1 / 4 : ℝ) + 1) * M_term + (#B : ℝ) * (#C : ℝ) +
            2 * ((#A : ℝ) * (#D : ℝ)) + E_rem := by
        dsimp only [R_term, E_rem]; ring
      rw [hexpand]; linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nonneg)

/-- **Bilinear `c = a * b + d` bound over arbitrary fields of characteristic `p`**: for every
`C₀ ≥ 0`, there exists `K > 0` such that over any field `F` of characteristic `p` (`CharP F p`)
and any `A, B, C, D : Finset F` satisfying
`p ≠ 0 → (#A : ℝ) * (#B : ℝ) * (#C : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, the solution count
`bilinearAddMulCount A B C D` is at most
`K * (((#A * #B * #C) ^ (3 / 4) * (#D) ^ (1 / 2)) + #A * #D + #B * #C)`. -/
theorem exists_const_bilinearAddMulCount_le_charP.{u} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (A B C D : Finset F),
        (p ≠ 0 → (#A : ℝ) * (#B : ℝ) * (#C : ℝ) ≤ C₀ * (p : ℝ) ^ 2) →
          (bilinearAddMulCount A B C D : ℝ) ≤
            K * ((((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ^ (3 / 4 : ℝ) * (#D : ℝ) ^ (1 / 2 : ℝ)) +
              (#A : ℝ) * (#D : ℝ) + (#B : ℝ) * (#C : ℝ)) := by
  obtain ⟨K_rud, hK_pos, hK⟩ := exists_const_affinePlaneIncidences_eq_card_le_charP.{u} hC₀
  refine ⟨√(3 * K_rud) + 3, by positivity, fun F _ _ p _ A B C D hp_cap ↦ ?_⟩
  refine bilinearAddMulCount_le_of_planeBound A B C D hK_pos fun P Q hPQ hP_le ↦ ?_
  refine hK F p P Q hPQ fun hp0 ↦ ?_
  have hP_ABC : #P ≤ #A * (#B * #C) :=
    hP_le.trans (Nat.mul_le_mul card_erase_le (Nat.mul_le_mul card_erase_le card_erase_le))
  exact ((Nat.cast_le.mpr hP_ABC).trans_eq (by push_cast; ring)).trans (hp_cap hp0)

/-- **Bilinear `c = a * b + d` bound in characteristic zero**, holding unconditionally with no
cardinality cap. -/
theorem exists_const_bilinearAddMulCount_le_charZero.{u} :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (A B C D : Finset F),
        (bilinearAddMulCount A B C D : ℝ) ≤
          K * ((((#A : ℝ) * (#B : ℝ) * (#C : ℝ)) ^ (3 / 4 : ℝ) * (#D : ℝ) ^ (1 / 2 : ℝ)) +
            (#A : ℝ) * (#D : ℝ) + (#B : ℝ) * (#C : ℝ)) := by
  obtain ⟨K, hKpos, hK⟩ := exists_const_bilinearAddMulCount_le_charP.{u} (C₀ := 0) le_rfl
  refine ⟨K, hKpos, fun F _ _ _ A B C D ↦ ?_⟩
  have : CharP F 0 := CharP.ofCharZero F
  exact hK F 0 A B C D fun h ↦ (h rfl).elim

end SdZCP

/-! ### 6. Multiplicative–additive dual `d * u = s + b` (for Lemma 9, ``) -/

section DualMulEqAdd

variable {F : Type*} [Field F] [DecidableEq F]

/-- Combined zero-removal inequality peeling `0` from `D` and `S` at cost `#S * #U + #B * #D`. -/
private lemma bilinearMulEqAddCount_le_erase_zero (D B S U : Finset F) :
    bilinearMulEqAddCount D B S U ≤
      bilinearMulEqAddCount (D.erase 0) B (S.erase 0) U + #S * #U + #B * #D := by
  rw [bilinearMulEqAddCount_eq_bilinearAddMulCount, bilinearMulEqAddCount_eq_bilinearAddMulCount]
  have h1 := bilinearAddMulCount_le_erase_zero_first D U S (-B)
  have h2 := bilinearAddMulCount_le_erase_zero_third (notMem_erase 0 D) U S (-B)
  rw [Nat.mul_comm #U #S] at h1; rw [card_neg] at h2
  have h3 : #(D.erase 0) * #B ≤ #B * #D :=
    (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left #B (card_erase_le (a := 0)))
  omega

/-- Identification of `bilinearMulEqAddCount D B S U` (`0 ∉ D`) with
`slopeInterceptIncidences S U L` via `(d, b) ↦ (d⁻¹, d⁻¹ * b)`. -/
private lemma bilinearMulEqAddCount_eq_slopeInterceptIncidences {D : Finset F} (hD0 : (0 : F) ∉ D)
    (B S U : Finset F) :
    let L := (D ×ˢ B).image fun db ↦ (db.1⁻¹, db.1⁻¹ * db.2)
    #L = #D * #B ∧
      (∀ st ∈ L, st.1 ≠ 0) ∧
      bilinearMulEqAddCount D B S U = slopeInterceptIncidences S U L := by
  intro L
  let ψ : F × F → F × F := fun db ↦ (db.1⁻¹, db.1⁻¹ * db.2)
  have hinj : Set.InjOn ψ ((D ×ˢ B : Finset (F × F)) : Set (F × F)) := by
    rintro ⟨d₁, b₁⟩ h₁ ⟨d₂, b₂⟩ _ heq
    have hd₁ : d₁ ≠ 0 := fun h0 ↦ hD0 (h0 ▸ (mem_product.mp (mem_coe.mp h₁)).1)
    obtain rfl := inv_injective (Prod.mk.inj heq).1
    exact Prod.ext rfl (mul_left_cancel₀ (inv_ne_zero hd₁) (Prod.mk.inj heq).2)
  refine ⟨by rw [card_image_of_injOn hinj, card_product], fun st hst ↦ ?_, ?_⟩
  · obtain ⟨⟨d, _⟩, hdb, rfl⟩ := mem_image.mp hst
    exact inv_ne_zero fun hd ↦ hD0 (hd ▸ (mem_product.mp hdb).1)
  · rw [bilinearMulEqAddCount_def, slopeInterceptIncidences]
    refine card_bij (fun t _ ↦ ((t.2.1, t.2.2), ψ (t.1.1, t.1.2)))
      (fun ⟨⟨d, b⟩, ⟨s, u⟩⟩ ht ↦ ?_)
      (fun ⟨⟨d₁, b₁⟩, ⟨s₁, u₁⟩⟩ h₁ ⟨⟨d₂, b₂⟩, ⟨s₂, u₂⟩⟩ h₂ heq ↦ ?_)
      (fun ⟨⟨s, u⟩, ⟨m, t₀⟩⟩ h ↦ ?_)
    · rw [mem_bilinearMulEqAddFinset] at ht
      have hd : d ≠ 0 := fun h0 ↦ hD0 (h0 ▸ ht.1)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ht.2.2.1, ht.2.2.2.1⟩,
        mem_image_of_mem ψ (mem_product.mpr ⟨ht.1, ht.2.1⟩)⟩, ?_⟩
      dsimp only [ψ]; field_simp [hd]; linear_combination ht.2.2.2.2
    · simp only [mem_bilinearMulEqAddFinset] at h₁ h₂
      dsimp only at heq
      rcases Prod.mk.inj (Prod.mk.inj heq).1 with ⟨rfl, rfl⟩
      have hdb := hinj (mem_coe.mpr (mem_product.mpr ⟨h₁.1, h₁.2.1⟩))
        (mem_coe.mpr (mem_product.mpr ⟨h₂.1, h₂.2.1⟩)) (Prod.mk.inj heq).2
      rcases Prod.mk.inj hdb with ⟨rfl, rfl⟩; rfl
    · rcases mem_filter.mp h with ⟨hmem, heq⟩
      rcases mem_product.mp hmem with ⟨hsu, hmt⟩; rcases mem_product.mp hsu with ⟨hs, hu⟩
      obtain ⟨⟨d, b⟩, hdb, hpair⟩ := mem_image.mp hmt; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases mem_product.mp hdb with ⟨hd, hb⟩
      have hd0 : d ≠ 0 := fun h0 ↦ hD0 (h0 ▸ hd)
      refine ⟨((d, b), (s, u)), mem_bilinearMulEqAddFinset.mpr ⟨hd, hb, hs, hu, ?_⟩, rfl⟩
      dsimp only at heq; field_simp [hd0] at heq; linear_combination heq

private lemma bilinearMulEqAddCount_le_of_planeBound (D B S U : Finset F) {K_rud : ℝ}
    (hK : 0 < K_rud) (hplane : ∀ P Q : Finset (F × F × F), #P = #Q →
      #P ≤ #(S.erase 0) * (#(D.erase 0) * #B) →
        (Projectivization.affinePlaneIncidences P Q : ℝ) ≤
          K_rud * ((#P : ℝ) * √(#P : ℝ) +
            (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ))) :
    (bilinearMulEqAddCount D B S U : ℝ) ≤
      (√(3 * K_rud) + 2) *
        ((((#D : ℝ) * (#B : ℝ) * (#S : ℝ)) ^ (3 / 4 : ℝ) * (#U : ℝ) ^ (1 / 2 : ℝ)) +
          (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ)) := by
  let D' := D.erase 0; let S' := S.erase 0
  set M_term : ℝ := (((#D : ℝ) * (#B : ℝ) * (#S : ℝ)) ^ (3 / 4 : ℝ) * (#U : ℝ) ^ (1 / 2 : ℝ))
  set R_term : ℝ := M_term + (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ)
  have hpeel : (bilinearMulEqAddCount D B S U : ℝ) ≤
      (bilinearMulEqAddCount D' B S' U : ℝ) + (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ) := by
    exact_mod_cast bilinearMulEqAddCount_le_erase_zero D B S U
  have hD' : (#D' : ℝ) ≤ (#D : ℝ) := Nat.cast_le.mpr card_erase_le
  have hS' : (#S' : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr card_erase_le
  have hM₃_le : (#D' : ℝ) * (#B : ℝ) * (#S' : ℝ) ≤ (#D : ℝ) * (#B : ℝ) * (#S : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hD' (by positivity)) hS'
      (by positivity) (by positivity)
  have hmain_mono := rpow_three_quarters_mul_half_mono (by positivity) hM₃_le (Nat.cast_nonneg #U)
  obtain ⟨hLcard, hLne, hLeq⟩ :=
    bilinearMulEqAddCount_eq_slopeInterceptIncidences (notMem_erase 0 D) B S' U
  rw [hLeq] at hpeel
  have hsdz := slopeInterceptIncidences_le_of_ne_zero S' U hLne hK fun P Q hPQ hP_le ↦
    hplane P Q hPQ (hLcard ▸ hP_le)
  rw [hLcard, show (#S' : ℝ) * ((#D' * #B : ℕ) : ℝ) = (#D' : ℝ) * (#B : ℝ) * (#S' : ℝ) by
    push_cast; ring] at hsdz
  have hSU' : (#S' : ℝ) * (#U : ℝ) ≤ (#S : ℝ) * (#U : ℝ) :=
    mul_le_mul_of_nonneg_right hS' (by positivity)
  have hDB_le : ((#D' * #B : ℕ) : ℝ) ≤ (#B : ℝ) * (#D : ℝ) := by
    push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hD' (by positivity)
  have hsdz' := hsdz.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ R_term by dsimp only [R_term, M_term]; linarith) (by positivity))
  have hM_nonneg : 0 ≤ M_term := by positivity
  rw [show (√(3 * K_rud) + 2) * R_term = (√(3 * K_rud) + 1) * R_term + R_term by ring]
  dsimp only [R_term] at hsdz' ⊢; linarith

/-- Dot-product discrepancy bound for `d * u = s + b` over a finite field when `0 ∉ S`,
deduced from `bilinearAddMulCount_le_vinh` via `bilinearMulEqAddCount_eq_bilinearAddMulCount`. -/
private lemma bilinearMulEqAddCount_le_vinh [Fintype F] {D B S U : Finset F} (hS0 : (0 : F) ∉ S) :
    (bilinearMulEqAddCount D B S U : ℝ) ≤
      ((#D : ℝ) * (#B : ℝ) * (#S : ℝ) * (#U : ℝ)) / (Fintype.card F : ℝ) +
        √((#D : ℝ) * (#B : ℝ) * (#S : ℝ) * (#U : ℝ)) * √(Fintype.card F : ℝ) := by
  rw [bilinearMulEqAddCount_eq_bilinearAddMulCount]
  refine (bilinearAddMulCount_le_vinh (A := D) (B := U) (D := -B) hS0).trans_eq ?_
  rw [card_neg, show (#D : ℝ) * (#U : ℝ) * (#S : ℝ) * (#B : ℝ) =
    (#D : ℝ) * (#B : ℝ) * (#S : ℝ) * (#U : ℝ) by ring]

/-- **Dual bilinear `d * u = s + b` bound over `ZMod p`**: for every `C₀ ≥ 0`, there exists `C > 0`
such that for every prime `p` and `D, B, S, U : Finset (ZMod p)` satisfying
`(#D : ℝ) * (#B : ℝ) * (#S : ℝ) * (#U : ℝ) ^ 2 ≤ C₀ * (p : ℝ) ^ 4`, the solution count
`bilinearMulEqAddCount D B S U` is at most
`C * (((#D * #B * #S) ^ (3 / 4) * (#U) ^ (1 / 2)) + #S * #U + #B * #D)`. -/
theorem exists_const_bilinearMulEqAddCount_le_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (D B S U : Finset (ZMod p)),
        (#D : ℝ) * (#B : ℝ) * (#S : ℝ) * (#U : ℝ) ^ 2 ≤ C₀ * (p : ℝ) ^ 4 →
          (bilinearMulEqAddCount D B S U : ℝ) ≤
            C * ((((#D : ℝ) * (#B : ℝ) * (#S : ℝ)) ^ (3 / 4 : ℝ) * (#U : ℝ) ^ (1 / 2 : ℝ)) +
              (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ)) := by
  obtain ⟨C_rud, hC_rud_pos, hRud⟩ := Projectivization.exists_const_affinePlaneIncidences_le_zmod
  let K : ℝ := max (√(3 * C_rud) + 2) (C₀ ^ (1 / 4 : ℝ) + 2)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun p _ D B S U hcap ↦ ?_⟩
  let D' := D.erase 0; let S' := S.erase 0
  set M_term : ℝ := (((#D : ℝ) * (#B : ℝ) * (#S : ℝ)) ^ (3 / 4 : ℝ) * (#U : ℝ) ^ (1 / 2 : ℝ))
  set R_term : ℝ := M_term + (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ)
  have hR_nonneg : 0 ≤ R_term := by positivity
  by_cases hregime : (#D' : ℝ) * (#B : ℝ) * (#S' : ℝ) ≤ (p : ℝ) ^ 2
  · have hsmall := bilinearMulEqAddCount_le_of_planeBound D B S U hC_rud_pos fun P Q hPQ hP_le ↦ by
      have h1 : (#P : ℝ) ≤ (#D' : ℝ) * (#B : ℝ) * (#S' : ℝ) :=
        (Nat.cast_le.mpr hP_le).trans_eq (by push_cast; ring)
      simpa [hPQ] using hRud p P Q hPQ.le (by exact_mod_cast h1.trans hregime)
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nonneg)
  · push Not at hregime
    have hpeel : (bilinearMulEqAddCount D B S U : ℝ) ≤
        (bilinearMulEqAddCount D' B S' U : ℝ) + (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ) := by
      exact_mod_cast bilinearMulEqAddCount_le_erase_zero D B S U
    have hM₃_le : (#D' : ℝ) * (#B : ℝ) * (#S' : ℝ) ≤ (#D : ℝ) * (#B : ℝ) * (#S : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (by positivity))
        (Nat.cast_le.mpr card_erase_le) (by positivity) (by positivity)
    have hvinh := bilinearMulEqAddCount_le_vinh (D := D') (B := B) (U := U) (notMem_erase 0 S)
    rw [ZMod.card p] at hvinh
    have hinner : (bilinearMulEqAddCount D' B S' U : ℝ) ≤ (C₀ ^ (1 / 4 : ℝ) + 1) * M_term :=
      vinh_zmod_bound hC₀ (Nat.cast_nonneg #U) hregime hM₃_le hcap
        (by simpa [mul_assoc] using hvinh)
    have hstep : (bilinearMulEqAddCount D B S U : ℝ) ≤ (C₀ ^ (1 / 4 : ℝ) + 2) * R_term := by
      set E_rem : ℝ := M_term +
        C₀ ^ (1 / 4 : ℝ) * ((#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ)) +
        ((#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ))
      have hextra : 0 ≤ E_rem := by positivity
      have hexpand : (C₀ ^ (1 / 4 : ℝ) + 2) * R_term =
          (C₀ ^ (1 / 4 : ℝ) + 1) * M_term + (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ) +
            E_rem := by
        dsimp only [R_term, E_rem]; ring
      rw [hexpand]; linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nonneg)

/-- **Dual bilinear `d * u = s + b` bound over arbitrary fields of characteristic `p`**: for every
`C₀ ≥ 0`, there exists `C > 0` such that over any field `F` of characteristic `p` (`CharP F p`)
and any `D, B, S, U : Finset F` satisfying
`p ≠ 0 → (#D : ℝ) * (#B : ℝ) * (#S : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, the solution count
`bilinearMulEqAddCount D B S U` is at most
`C * (((#D * #B * #S) ^ (3 / 4) * (#U) ^ (1 / 2)) + #S * #U + #B * #D)`. -/
theorem exists_const_bilinearMulEqAddCount_le_charP.{u} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [DecidableEq F] (p : ℕ) [CharP F p] (D B S U : Finset F),
        (p ≠ 0 → (#D : ℝ) * (#B : ℝ) * (#S : ℝ) ≤ C₀ * (p : ℝ) ^ 2) →
          (bilinearMulEqAddCount D B S U : ℝ) ≤
            C * ((((#D : ℝ) * (#B : ℝ) * (#S : ℝ)) ^ (3 / 4 : ℝ) * (#U : ℝ) ^ (1 / 2 : ℝ)) +
              (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ)) := by
  obtain ⟨K_rud, hK_pos, hK⟩ := exists_const_affinePlaneIncidences_eq_card_le_charP.{u} hC₀
  refine ⟨√(3 * K_rud) + 2, by positivity, fun F _ _ p _ D B S U hp_cap ↦ ?_⟩
  refine bilinearMulEqAddCount_le_of_planeBound D B S U hK_pos fun P Q hPQ hP_le ↦ ?_
  refine hK F p P Q hPQ fun hp0 ↦ ?_
  have hP_DBS : #P ≤ #S * (#D * #B) :=
    hP_le.trans (Nat.mul_le_mul card_erase_le (Nat.mul_le_mul_right #B card_erase_le))
  exact ((Nat.cast_le.mpr hP_DBS).trans_eq (by push_cast; ring)).trans (hp_cap hp0)

/-- **Dual bilinear `d * u = s + b` bound in characteristic zero**, holding unconditionally with no
cardinality cap. -/
theorem exists_const_bilinearMulEqAddCount_le_charZero.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [CharZero F] [DecidableEq F] (D B S U : Finset F),
        (bilinearMulEqAddCount D B S U : ℝ) ≤
          C * ((((#D : ℝ) * (#B : ℝ) * (#S : ℝ)) ^ (3 / 4 : ℝ) * (#U : ℝ) ^ (1 / 2 : ℝ)) +
            (#S : ℝ) * (#U : ℝ) + (#B : ℝ) * (#D : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_bilinearMulEqAddCount_le_charP.{u} (C₀ := 0) le_rfl
  refine ⟨C, hCpos, fun F _ _ _ D B S U ↦ ?_⟩
  have : CharP F 0 := CharP.ofCharZero F
  exact hC F 0 D B S U fun h ↦ (h rfl).elim

end DualMulEqAdd

/-! ### 7. Concrete non-vacuity witnesses on `ZMod 5` and `ℚ` -/

section Witnesses

/-- Concrete non-vacuity witness on `ZMod 5` certifying `Nat.Prime 5`, both small-regime and
large-regime cardinality caps (`C₀ = 1`), and strictly positive solution counts for both
`bilinearAddMulCount` and `bilinearMulEqAddCount`. -/
theorem witness_bilinear_zmod5 :
    let A : Finset (ZMod 5) := {1, 2}; let B : Finset (ZMod 5) := {0, 1}
    let C : Finset (ZMod 5) := {1, 2}; let D : Finset (ZMod 5) := {0, 1}
    Nat.Prime 5 ∧ (#A : ℝ) * (#B : ℝ) * (#C : ℝ) ≤ 1 * (5 : ℝ) ^ 2 ∧
      (#A : ℝ) * (#B : ℝ) * (#C : ℝ) * (#D : ℝ) ^ 2 ≤ 1 * (5 : ℝ) ^ 4 ∧
      0 < bilinearAddMulCount A B C D ∧ 0 < bilinearMulEqAddCount A B C D := by
  intro A B C D
  have h12 : #({1, 2} : Finset (ZMod 5)) = 2 := by decide
  have h01 : #({0, 1} : Finset (ZMod 5)) = 2 := by decide
  refine ⟨by decide, by dsimp only [A, B, C]; rw [h12, h01]; norm_num,
    by dsimp only [A, B, C, D]; rw [h12, h01]; norm_num, ?_, ?_⟩
  · rw [bilinearAddMulCount_def]
    exact card_pos.mpr ⟨((1, 1), (1, 0)), mem_bilinearAddMulFinset.mpr (by decide)⟩
  · rw [bilinearMulEqAddCount_def]
    exact card_pos.mpr ⟨((1, 0), (1, 1)), mem_bilinearMulEqAddFinset.mpr (by decide)⟩

/-- Concrete characteristic-zero non-vacuity witness on `ℚ` certifying strictly positive solution
counts for `bilinearAddMulCount` and `bilinearMulEqAddCount`. -/
theorem witness_bilinear_rat :
    let A : Finset ℚ := {1, 2}; let B : Finset ℚ := {0, 1}
    let C : Finset ℚ := {1, 2}; let D : Finset ℚ := {0, 1}
    0 < bilinearAddMulCount A B C D ∧ 0 < bilinearMulEqAddCount A B C D := by
  intro A B C D
  refine ⟨?_, ?_⟩
  · rw [bilinearAddMulCount_def]
    refine card_pos.mpr ⟨((1, 1), (1, 0)), mem_bilinearAddMulFinset.mpr ?_⟩
    simp only [A, B, C, D, mem_insert, mem_singleton]; norm_num
  · rw [bilinearMulEqAddCount_def]
    refine card_pos.mpr ⟨((1, 0), (1, 1)), mem_bilinearMulEqAddFinset.mpr ?_⟩
    simp only [A, B, C, D, mem_insert, mem_singleton]; norm_num

end Witnesses

end Papers.arxiv_2103_08252
