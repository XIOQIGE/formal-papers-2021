module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.P1ProdP1Setup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type-Two Wall and Poset Variations on $\mathbb{P}^1 \times \mathbb{P}^1$ (§§6.4–6.5)

Formalization under standard Lean axioms of the unique type-two wall, the two semi-chambers,
the explicit instability strata, the Hasse poset orderings, and the complete type-two variation
classification for $\mathbb{P}^1_{\mathbb{C}} \times \mathbb{P}^1_{\mathbb{C}}$ from Sections
6.4–6.5 (`main.tex` lines 2057–2100 and figures `P1_2_0.png`, `P1_2_1.png`, `P1_2_2.png`) of
Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Type-two wall & semi-chambers (§6.4)**: `p1ProdP1Wall`, `p1ProdP1_wallQuadraticForm_gen`,
  `p1ProdP1_wallQuadraticForm`, `isTypeTwoWall_p1ProdP1Fan_iff`, `p1ProdP1ChamberPos`,
  `p1ProdP1ChamberNeg`, `isSemiChamber_p1ProdP1ChamberPos`, `isSemiChamber_p1ProdP1ChamberNeg`,
  `isSemiChamber_p1ProdP1Fan_iff`, `p1ProdP1_ampleCone_partition`.
- **Stratification posets & type-two variations (§6.5)**: `p1ProdP1_strata_eq`,
  `p1ProdP1_norm_orders`, `p1ProdP1_poset_orders_at_samples`,
  `p1ProdP1_regions_classification`, `p1ProdP1_sample_classification`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`), §§6.4–6.5 (lines
2057–2100).

## Formalization notes

None.
-/

public section

open AlgebraicGeometry Set Topology TauCeti TauCeti.Toric
open scoped Matrix Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

section P1ProdP1Example

/-- The unique type-two wall `a₀ = a₂ > 0` in `ampleCone p1ProdP1Fan` (`main.tex` line 2068). -/
noncomputable def p1ProdP1Wall : Set (PicardReal p1ProdP1Fan) :=
  {D | ∃ a₀ a₂ : ℝ, D = p1ProdP1Divisor a₀ a₂ ∧ 0 < a₀ ∧ 0 < a₂ ∧ a₀ = a₂}

/-- Generic ray-coordinate wall quadratic form
`-1/2*a₀² - a₀*a₁ - 1/2*a₁² + 1/2*a₂² + a₂*a₃ + 1/2*a₃²` (`main.tex` lines 2067–2068). -/
theorem p1ProdP1_wallQuadraticForm_gen (a₀ a₁ a₂ a₃ : ℝ) {Z₁ Z₂ : Finset p1ProdP1Fan.Ray}
    (hZ₁ : Z₁ = {p1ProdP1Ray 0} ∨ Z₁ = {p1ProdP1Ray 1} ∨ Z₁ = {p1ProdP1Ray 0, p1ProdP1Ray 1})
    (hZ₂ : Z₂ = {p1ProdP1Ray 2} ∨ Z₂ = {p1ProdP1Ray 3} ∨ Z₂ = {p1ProdP1Ray 2, p1ProdP1Ray 3}) :
    wallQuadraticForm p1ProdP1Fan Z₁ Z₂ (p1ProdP1GenDivisor a₀ a₁ a₂ a₃) =
      -1 / 2 * a₀ ^ 2 - a₀ * a₁ - 1 / 2 * a₁ ^ 2 +
        1 / 2 * a₂ ^ 2 + a₂ * a₃ + 1 / 2 * a₃ ^ 2 := by
  rw [wallQuadraticForm_apply, ← norm_neg (orthProj (toricStateSubspace p1ProdP1Fan Z₁) _),
    ← norm_neg (orthProj (toricStateSubspace p1ProdP1Fan Z₂) _),
    p1ProdP1Gen_proj_01 a₀ a₁ a₂ a₃ hZ₁, p1ProdP1Gen_proj_23 a₀ a₁ a₂ a₃ hZ₂,
    p1ProdP1Vec01_norm_sq, p1ProdP1Vec23_norm_sq]
  ring

/-- Specialized wall quadratic form `-1/2*a₀² + 1/2*a₂²` on `p1ProdP1Divisor a₀ a₂`. -/
theorem p1ProdP1_wallQuadraticForm (a₀ a₂ : ℝ) {Z₁ Z₂ : Finset p1ProdP1Fan.Ray}
    (hZ₁ : Z₁ = {p1ProdP1Ray 0} ∨ Z₁ = {p1ProdP1Ray 1} ∨ Z₁ = {p1ProdP1Ray 0, p1ProdP1Ray 1})
    (hZ₂ : Z₂ = {p1ProdP1Ray 2} ∨ Z₂ = {p1ProdP1Ray 3} ∨ Z₂ = {p1ProdP1Ray 2, p1ProdP1Ray 3}) :
    wallQuadraticForm p1ProdP1Fan Z₁ Z₂ (p1ProdP1Divisor a₀ a₂) =
      (-1 / 2) * a₀ ^ 2 + (1 / 2) * a₂ ^ 2 := by
  simpa [p1ProdP1GenDivisor_def] using p1ProdP1_wallQuadraticForm_gen a₀ 0 a₂ 0 hZ₁ hZ₂

private theorem p1ProdP1_normLocus_01_23 {Z₁ Z₂ : Finset p1ProdP1Fan.Ray}
    (hZ₁ : Z₁ = {p1ProdP1Ray 0} ∨ Z₁ = {p1ProdP1Ray 1} ∨ Z₁ = {p1ProdP1Ray 0, p1ProdP1Ray 1})
    (hZ₂ : Z₂ = {p1ProdP1Ray 2} ∨ Z₂ = {p1ProdP1Ray 3} ∨ Z₂ = {p1ProdP1Ray 2, p1ProdP1Ray 3}) :
    toricProjNormEqualLocus p1ProdP1Fan Z₁ Z₂ = p1ProdP1Wall := by
  ext D; rw [mem_toricProjNormEqualLocus_iff]
  obtain ⟨⟨a₀, a₂⟩, heq⟩ := (exists_unique_p1ProdP1Divisor D).exists
  dsimp only at heq; subst heq
  rw [mem_ampleCone_p1ProdP1Divisor_iff,
    ← norm_neg (orthProj (toricStateSubspace p1ProdP1Fan Z₁) _),
    ← norm_neg (orthProj (toricStateSubspace p1ProdP1Fan Z₂) _),
    p1ProdP1_proj_01 a₀ a₂ hZ₁, p1ProdP1_proj_23 a₀ a₂ hZ₂]
  constructor
  · rintro ⟨⟨ha0, ha2⟩, hnorm⟩
    have hn := congrArg (· ^ 2) hnorm
    rw [p1ProdP1Vec01_norm_sq, p1ProdP1Vec23_norm_sq] at hn
    exact ⟨a₀, a₂, rfl, ha0, ha2, by nlinarith⟩
  · rintro ⟨b₀, b₂, heqD, hb0, hb2, hbeq⟩
    obtain ⟨h0, h2⟩ := p1ProdP1Divisor_inj heqD
    subst h0; subst h2
    refine ⟨⟨hb0, hb2⟩, ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), p1ProdP1Vec01_norm_sq,
      p1ProdP1Vec23_norm_sq, hbeq]

private theorem p1ProdP1_incomp_subspaces_cases {Z₁ Z₂ : Finset p1ProdP1Fan.Ray}
    (hZ₁ : Z₁ ∈ unstableStateFinset p1ProdP1Fan) (hZ₂ : Z₂ ∈ unstableStateFinset p1ProdP1Fan)
    (h12 : ¬ toricStateSubspace p1ProdP1Fan Z₁ ≤ toricStateSubspace p1ProdP1Fan Z₂)
    (h21 : ¬ toricStateSubspace p1ProdP1Fan Z₂ ≤ toricStateSubspace p1ProdP1Fan Z₁) :
    ((Z₁ = {p1ProdP1Ray 0} ∨ Z₁ = {p1ProdP1Ray 1} ∨ Z₁ = {p1ProdP1Ray 0, p1ProdP1Ray 1}) ∧
     (Z₂ = {p1ProdP1Ray 2} ∨ Z₂ = {p1ProdP1Ray 3} ∨ Z₂ = {p1ProdP1Ray 2, p1ProdP1Ray 3})) ∨
    ((Z₂ = {p1ProdP1Ray 0} ∨ Z₂ = {p1ProdP1Ray 1} ∨ Z₂ = {p1ProdP1Ray 0, p1ProdP1Ray 1}) ∧
     (Z₁ = {p1ProdP1Ray 2} ∨ Z₁ = {p1ProdP1Ray 3} ∨ Z₁ = {p1ProdP1Ray 2, p1ProdP1Ray 3})) := by
  have h0_top : toricStateSubspace p1ProdP1Fan ∅ = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ mem_toricStateSubspace_iff.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim
  have hcase {S : Finset p1ProdP1Fan.Ray} (hS : S ∈ unstableStateFinset p1ProdP1Fan)
      (hnt : toricStateSubspace p1ProdP1Fan S ≠ ⊤) :
      (S = {p1ProdP1Ray 0} ∨ S = {p1ProdP1Ray 1} ∨ S = {p1ProdP1Ray 0, p1ProdP1Ray 1}) ∨
      (S = {p1ProdP1Ray 2} ∨ S = {p1ProdP1Ray 3} ∨ S = {p1ProdP1Ray 2, p1ProdP1Ray 3}) := by
    rcases (p1ProdP1_unstableStateFinset_iff S).mp hS with rfl | h | h | h | h | h | h
    · exact (hnt h0_top).elim
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hcase hZ₁ (fun h ↦ h21 (h ▸ le_top)) with hA₁ | hB₁ <;>
    rcases hcase hZ₂ (fun h ↦ h12 (h ▸ le_top)) with hA₂ | hB₂
  · exact (h12 (by rw [(p1ProdP1_toricStateSubspace_01_eq hA₁).1,
      (p1ProdP1_toricStateSubspace_01_eq hA₂).1])).elim
  · exact Or.inl ⟨hA₁, hB₂⟩
  · exact Or.inr ⟨hA₂, hB₁⟩
  · exact (h12 (by rw [(p1ProdP1_toricStateSubspace_23_eq hB₁).1,
      (p1ProdP1_toricStateSubspace_23_eq hB₂).1])).elim

private theorem p1ProdP1_pair_01_23_typeTwo :
    IsTypeTwoWallPair p1ProdP1Fan {p1ProdP1Ray 0} {p1ProdP1Ray 2} := by
  rw [isTypeTwoWallPair_iff]
  refine ⟨(p1ProdP1_unstableStateFinset_iff _).mpr (Or.inr (Or.inl rfl)),
    (p1ProdP1_unstableStateFinset_iff _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    fun h ↦ ?_, fun h ↦ ?_, ⟨p1ProdP1Divisor 1 1, ?_⟩,
    ssubset_iff_subset_ne.mpr ⟨?_, fun hamp ↦ ?_⟩⟩
  · have hv := mem_toricStateSubspace_iff.mp (h (by simp : p1ProdP1OneParamVec 0 1 ∈
      toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 0})) (p1ProdP1Ray 2) (Finset.mem_singleton_self _)
    simp only [p1ProdP1OneParamVec_two] at hv; exact one_ne_zero hv
  · have hv := mem_toricStateSubspace_iff.mp (h (by simp : p1ProdP1OneParamVec 1 0 ∈
      toricStateSubspace p1ProdP1Fan {p1ProdP1Ray 2})) (p1ProdP1Ray 0) (Finset.mem_singleton_self _)
    simp only [p1ProdP1OneParamVec_zero] at hv; exact one_ne_zero hv
  · rw [p1ProdP1_normLocus_01_23 (Or.inl rfl) (Or.inl rfl)]
    exact ⟨1, 1, rfl, one_pos, one_pos, rfl⟩
  · exact toricProjNormEqualLocus_subset_ampleCone _ _ _
  · have h21 : p1ProdP1Divisor 2 1 ∈ ampleCone p1ProdP1Fan :=
      (mem_ampleCone_p1ProdP1Divisor_iff 2 1).mpr ⟨by norm_num, one_pos⟩
    rw [← hamp, p1ProdP1_normLocus_01_23 (Or.inl rfl) (Or.inl rfl)] at h21
    obtain ⟨a₀, a₂, heqD, _, _, heq⟩ := h21
    obtain ⟨h0, h2⟩ := p1ProdP1Divisor_inj heqD
    linarith

/-- **`ℙ¹ × ℙ¹` has the unique type-two wall `a₀ = a₂` (`main.tex` §6.4, line 2068)**. -/
theorem isTypeTwoWall_p1ProdP1Fan_iff (H : Set (PicardReal p1ProdP1Fan)) :
    IsTypeTwoWall p1ProdP1Fan H ↔ H = p1ProdP1Wall := by
  have hsymm (Z₁ Z₂ : Finset p1ProdP1Fan.Ray) :
      toricProjNormEqualLocus p1ProdP1Fan Z₁ Z₂ = toricProjNormEqualLocus p1ProdP1Fan Z₂ Z₁ := by
    ext D; simp only [mem_toricProjNormEqualLocus_iff]; rw [eq_comm]
  rw [isTypeTwoWall_def]; constructor
  · rintro ⟨_, _, Z₁, Z₂, hZ₁, hZ₂, h12, h21, rfl⟩
    rcases p1ProdP1_incomp_subspaces_cases hZ₁ hZ₂ h12 h21 with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact p1ProdP1_normLocus_01_23 hA hB
    · rw [hsymm]; exact p1ProdP1_normLocus_01_23 hA hB
  · rintro rfl; have hp := isTypeTwoWallPair_iff.mp p1ProdP1_pair_01_23_typeTwo
    have hl := (p1ProdP1_normLocus_01_23 (Or.inl rfl) (Or.inl rfl)).symm
    exact ⟨hl ▸ hp.2.2.2.2.1, hl ▸ hp.2.2.2.2.2, {p1ProdP1Ray 0}, {p1ProdP1Ray 2},
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hl⟩

/-- Positive semi-chamber `0 < a₂ < a₀` of `ampleCone p1ProdP1Fan` (§6.4–6.5). -/
noncomputable def p1ProdP1ChamberPos : Set (PicardReal p1ProdP1Fan) :=
  {D | ∃ a₀ a₂ : ℝ, D = p1ProdP1Divisor a₀ a₂ ∧ 0 < a₂ ∧ a₂ < a₀}

/-- Negative semi-chamber `0 < a₀ < a₂` of `ampleCone p1ProdP1Fan` (§6.4–6.5). -/
noncomputable def p1ProdP1ChamberNeg : Set (PicardReal p1ProdP1Fan) :=
  {D | ∃ a₀ a₂ : ℝ, D = p1ProdP1Divisor a₀ a₂ ∧ 0 < a₀ ∧ a₀ < a₂}

private theorem isWall_p1ProdP1Fan_iff (H : Set (PicardReal p1ProdP1Fan)) :
    IsWall p1ProdP1Fan H ↔ H = p1ProdP1Wall := by
  rw [isWall_def]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ (not_isTypeOneWall_p1ProdP1Fan H h1).elim)
      (isTypeTwoWall_p1ProdP1Fan_iff H).mp,
    fun e ↦ Or.inr ((isTypeTwoWall_p1ProdP1Fan_iff H).mpr e)⟩

private theorem p1ProdP1_semiChamber_trichotomy {S : Set (PicardReal p1ProdP1Fan)}
    (hS : IsSemiChamber p1ProdP1Fan S) :
    S ⊆ p1ProdP1ChamberPos ∨ S ⊆ p1ProdP1ChamberNeg := by
  have hnotWall {D : PicardReal p1ProdP1Fan} (hD : D ∈ S) : D ∉ p1ProdP1Wall :=
    Set.disjoint_left.mp (hS.disjoint_isWall ((isWall_p1ProdP1Fan_iff _).mpr rfl)) hD
  have hsplit {D : PicardReal p1ProdP1Fan} (hD : D ∈ S) :
      D ∈ p1ProdP1ChamberPos ∨ D ∈ p1ProdP1ChamberNeg := by
    obtain ⟨⟨a₀, a₂⟩, heq⟩ := (exists_unique_p1ProdP1Divisor D).exists
    dsimp only at heq; subst heq
    obtain ⟨ha0, ha2⟩ := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mp (hS.subset_ampleCone hD)
    rcases lt_trichotomy a₂ a₀ with hlt | heq | hgt
    · exact Or.inl ⟨a₀, a₂, rfl, ha2, hlt⟩
    · exact (hnotWall hD ⟨a₀, a₂, rfl, ha0, ha2, heq.symm⟩).elim
    · exact Or.inr ⟨a₀, a₂, rfl, ha0, hgt⟩
  obtain ⟨D₀, hD₀⟩ := hS.nonempty
  rcases hsplit hD₀ with ⟨a₀, a₂, heq₀, ha2, hlt₀⟩ | ⟨a₀, a₂, heq₀, ha0, hgt₀⟩
  · left; intro D hD
    rcases hsplit hD with hpos | ⟨b₀, b₂, heq, hb0, hgt⟩
    · exact hpos
    · exfalso
      have hs := hS.same_sign_typeTwo p1ProdP1_pair_01_23_typeTwo hD₀ hD
      rw [heq₀, heq, p1ProdP1_wallQuadraticForm a₀ a₂ (Or.inl rfl) (Or.inl rfl),
        p1ProdP1_wallQuadraticForm b₀ b₂ (Or.inl rfl) (Or.inl rfl)] at hs
      rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> nlinarith
  · right; intro D hD
    rcases hsplit hD with ⟨b₀, b₂, heq, hb2, hlt⟩ | hneg
    · exfalso
      have hs := hS.same_sign_typeTwo p1ProdP1_pair_01_23_typeTwo hD₀ hD
      rw [heq₀, heq, p1ProdP1_wallQuadraticForm a₀ a₂ (Or.inl rfl) (Or.inl rfl),
        p1ProdP1_wallQuadraticForm b₀ b₂ (Or.inl rfl) (Or.inl rfl)] at hs
      rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> nlinarith
    · exact hneg

private theorem isSemiChamber_of_isPreconnected_p1ProdP1
    {K : Set (PicardReal p1ProdP1Fan)} (hK : IsPreconnected K)
    (hK_sub : K ⊆ ampleCone p1ProdP1Fan) (hK_disj : ∀ D ∈ K, D ∉ p1ProdP1Wall)
    {D₀ : PicardReal p1ProdP1Fan} (hD₀ : D₀ ∈ K)
    (h_back : ∀ S, IsSemiChamber p1ProdP1Fan S → D₀ ∈ S → S ⊆ K) :
    IsSemiChamber p1ProdP1Fan K := by
  have hcov : ∀ D ∈ K, ∃ S, IsSemiChamber p1ProdP1Fan S ∧ D ∈ S := fun D hD ↦ by
    have hmem := (ampleCone_eq_sUnion_walls_union_semiChambers p1ProdP1Fan).subset (hK_sub hD)
    rcases hmem with ⟨H, hH, hDH⟩ | ⟨S, hS, hDS⟩
    · exact (hK_disj D hD ((isWall_p1ProdP1Fan_iff H).mp hH ▸ hDH)).elim
    · exact ⟨S, hS, hDS⟩
  obtain ⟨S₀, hS₀, hD₀S₀⟩ := hcov D₀ hD₀
  let T : Set (PicardReal p1ProdP1Fan) :=
    ⋃₀ {S : Set (PicardReal p1ProdP1Fan) | IsSemiChamber p1ProdP1Fan S ∧ S ≠ S₀}
  have hT_open : IsOpen T := isOpen_sUnion fun _ h ↦ h.1.isOpen
  have hdisj : Disjoint S₀ T := Set.disjoint_sUnion_right.mpr fun S hS ↦
    pairwise_disjoint_isSemiChamber p1ProdP1Fan hS₀ hS.1 hS.2.symm
  have hsub : K ⊆ S₀ ∪ T := fun D hD ↦ by
    obtain ⟨S, hS, hDS⟩ := hcov D hD
    by_cases heq : S = S₀
    · exact Or.inl (heq ▸ hDS)
    · exact Or.inr ⟨S, ⟨hS, heq⟩, hDS⟩
  have hKS₀ : K ⊆ S₀ :=
    hK.subset_left_of_subset_union hS₀.isOpen hT_open hdisj hsub ⟨D₀, hD₀, hD₀S₀⟩
  exact (Set.Subset.antisymm hKS₀ (h_back S₀ hS₀ hD₀S₀)) ▸ hS₀

private theorem isPreconnected_p1ProdP1_of_convex {P : ℝ × ℝ → Prop}
    (hP : Convex ℝ {p | P p}) {K : Set (PicardReal p1ProdP1Fan)}
    (hK : K = (fun p : ℝ × ℝ ↦ p1ProdP1Divisor p.1 p.2) '' {p | P p}) :
    IsPreconnected K := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal p1ProdP1Fan)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal p1ProdP1Fan)
  have hfun : (fun p : ℝ × ℝ ↦ p1ProdP1Divisor p.1 p.2) = fun p : ℝ × ℝ ↦
      p.1 • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 0)) +
      p.2 • picardToReal p1ProdP1Fan
          (picardPrimeDivisorOfIsRegular isRegular_p1ProdP1Fan (p1ProdP1Ray 2)) :=
    funext fun p ↦ p1ProdP1Divisor_def p.1 p.2
  have hc : Continuous (fun p : ℝ × ℝ ↦ p1ProdP1Divisor p.1 p.2) := by
    rw [hfun]; fun_prop
  exact hK ▸ hP.isPreconnected.image _ hc.continuousOn

/-- `p1ProdP1ChamberPos = {D | a₀ > a₂ > 0}` is a semi-chamber of `p1ProdP1Fan` (§6.4). -/
theorem isSemiChamber_p1ProdP1ChamberPos : IsSemiChamber p1ProdP1Fan p1ProdP1ChamberPos := by
  refine isSemiChamber_of_isPreconnected_p1ProdP1 (isPreconnected_p1ProdP1_of_convex
      (P := fun p ↦ 0 < p.2 ∧ p.2 < p.1) (fun x hx y hy a b ha hb hab ↦ ?_) ?_)
      (fun _ ⟨a₀, a₂, heq, ha2, hlt⟩ ↦
        heq ▸ (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨by linarith, ha2⟩)
      (fun _ ⟨a₀, a₂, heq, _, hlt⟩ ⟨b₀, b₂, heq', _, _, heq2⟩ ↦ by
        obtain ⟨h0, h2⟩ := p1ProdP1Divisor_inj (heq.symm.trans heq'); linarith)
      ⟨2, 1, rfl, one_pos, by norm_num⟩ fun S hS h21 ↦ ?_
  · change 0 < x.2 ∧ x.2 < x.1 at hx
    change 0 < y.2 ∧ y.2 < y.1 at hy
    change 0 < a * x.2 + b * y.2 ∧ a * x.2 + b * y.2 < a * x.1 + b * y.1
    rcases eq_or_lt_of_le ha with rfl | ha' <;>
      [exact ⟨by nlinarith [hy.1, hab], by nlinarith [hy.2, hab]⟩;
       exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩]
  · ext D; exact ⟨fun ⟨a₀, a₂, heq, ha2, hlt⟩ ↦ ⟨(a₀, a₂), ⟨ha2, hlt⟩, heq.symm⟩,
      fun ⟨⟨a₀, a₂⟩, ⟨ha2, hlt⟩, heq⟩ ↦ ⟨a₀, a₂, heq.symm, ha2, hlt⟩⟩
  · rcases p1ProdP1_semiChamber_trichotomy hS with hpos | hneg
    · exact hpos
    · obtain ⟨b₀, b₂, heq, hb0, hlt⟩ := hneg h21
      obtain ⟨h0, h2⟩ := p1ProdP1Divisor_inj heq; linarith

/-- `p1ProdP1ChamberNeg = {D | 0 < a₀ < a₂}` is a semi-chamber of `p1ProdP1Fan` (§6.4). -/
theorem isSemiChamber_p1ProdP1ChamberNeg : IsSemiChamber p1ProdP1Fan p1ProdP1ChamberNeg := by
  refine isSemiChamber_of_isPreconnected_p1ProdP1 (isPreconnected_p1ProdP1_of_convex
      (P := fun p ↦ 0 < p.1 ∧ p.1 < p.2) (fun x hx y hy a b ha hb hab ↦ ?_) ?_)
      (fun _ ⟨a₀, a₂, heq, ha0, hlt⟩ ↦
        heq ▸ (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, by linarith⟩)
      (fun _ ⟨a₀, a₂, heq, _, hlt⟩ ⟨b₀, b₂, heq', _, _, heq2⟩ ↦ by
        obtain ⟨h0, h2⟩ := p1ProdP1Divisor_inj (heq.symm.trans heq'); linarith)
      ⟨1, 2, rfl, one_pos, by norm_num⟩ fun S hS h12 ↦ ?_
  · change 0 < x.1 ∧ x.1 < x.2 at hx
    change 0 < y.1 ∧ y.1 < y.2 at hy
    change 0 < a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases eq_or_lt_of_le ha with rfl | ha' <;>
      [exact ⟨by nlinarith [hy.1, hab], by nlinarith [hy.2, hab]⟩;
       exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩]
  · ext D; exact ⟨fun ⟨a₀, a₂, heq, ha0, hlt⟩ ↦ ⟨(a₀, a₂), ⟨ha0, hlt⟩, heq.symm⟩,
      fun ⟨⟨a₀, a₂⟩, ⟨ha0, hlt⟩, heq⟩ ↦ ⟨a₀, a₂, heq.symm, ha0, hlt⟩⟩
  · rcases p1ProdP1_semiChamber_trichotomy hS with hpos | hneg
    · obtain ⟨b₀, b₂, heq, hb2, hlt⟩ := hpos h12
      obtain ⟨h0, h2⟩ := p1ProdP1Divisor_inj heq; linarith
    · exact hneg

/-- Exact semi-chamber classification of `ℙ¹ × ℙ¹`: there are precisely two semi-chambers,
`p1ProdP1ChamberPos` (`0 < a₂ < a₀`) and `p1ProdP1ChamberNeg` (`0 < a₀ < a₂`) (§6.4). -/
theorem isSemiChamber_p1ProdP1Fan_iff (S : Set (PicardReal p1ProdP1Fan)) :
    IsSemiChamber p1ProdP1Fan S ↔ S = p1ProdP1ChamberPos ∨ S = p1ProdP1ChamberNeg := by
  refine ⟨fun hS ↦ ?_, fun h ↦
    h.elim (fun e ↦ e ▸ isSemiChamber_p1ProdP1ChamberPos)
      (fun e ↦ e ▸ isSemiChamber_p1ProdP1ChamberNeg)⟩
  obtain ⟨D, hDS⟩ := hS.nonempty
  rcases p1ProdP1_semiChamber_trichotomy hS with hpos | hneg
  · left; by_contra hne
    exact Set.disjoint_left.mp
      (pairwise_disjoint_isSemiChamber p1ProdP1Fan hS isSemiChamber_p1ProdP1ChamberPos hne)
      hDS (hpos hDS)
  · right; by_contra hne
    exact Set.disjoint_left.mp
      (pairwise_disjoint_isSemiChamber p1ProdP1Fan hS isSemiChamber_p1ProdP1ChamberNeg hne)
      hDS (hneg hDS)

/-- Decomposition of `ampleCone p1ProdP1Fan` into the two semi-chambers `p1ProdP1ChamberPos` and
`p1ProdP1ChamberNeg` and the type-two wall `p1ProdP1Wall` (§6.4–6.5). -/
theorem p1ProdP1_ampleCone_partition (D : PicardReal p1ProdP1Fan) :
    D ∈ ampleCone p1ProdP1Fan ↔
      D ∈ p1ProdP1ChamberPos ∨ D ∈ p1ProdP1Wall ∨ D ∈ p1ProdP1ChamberNeg := by
  obtain ⟨⟨a₀, a₂⟩, heq⟩ := (exists_unique_p1ProdP1Divisor D).exists
  dsimp only at heq; subst heq
  rw [mem_ampleCone_p1ProdP1Divisor_iff]
  constructor
  · rintro ⟨ha0, ha2⟩
    rcases lt_trichotomy a₂ a₀ with hlt | heq | hgt
    · exact Or.inl ⟨a₀, a₂, rfl, ha2, hlt⟩
    · exact Or.inr (Or.inl ⟨a₀, a₂, rfl, ha0, ha2, heq.symm⟩)
    · exact Or.inr (Or.inr ⟨a₀, a₂, rfl, ha0, hgt⟩)
  · rintro (⟨b₀, b₂, heq, hb2, hb⟩ | ⟨b₀, b₂, heq, hb0, hb2, _⟩ | ⟨b₀, b₂, heq, hb0, hb⟩) <;>
      obtain ⟨h0, h2⟩ := p1ProdP1Divisor_inj heq <;> subst h0 <;> subst h2
    · exact ⟨by linarith, hb2⟩
    · exact ⟨hb0, hb2⟩
    · exact ⟨hb0, by linarith⟩


/-! ### 5. Stratification Posets and Type-Two Variations (§6.5, `P1_2_0..P1_2_2.png`) -/

private theorem p1ProdP1_worstVec_distinct {a₀ a₂ : ℝ} (ha0 : 0 < a₀) (ha2 : 0 < a₂) :
    p1ProdP1VecEmpty a₀ a₂ ≠ p1ProdP1Vec01 a₂ ∧
    p1ProdP1VecEmpty a₀ a₂ ≠ p1ProdP1Vec23 a₀ ∧
    p1ProdP1Vec01 a₂ ≠ p1ProdP1Vec23 a₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 0)) h
    simp only [p1ProdP1VecEmpty_zero, p1ProdP1Vec01_zero] at h0; linarith
  · have h2 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 2)) h
    simp only [p1ProdP1VecEmpty_two, p1ProdP1Vec23_two] at h2; linarith
  · have h0 := congrArg (fun v : OneParamEuclidean p1ProdP1Fan ↦ v.1.ofLp (p1ProdP1Ray 0)) h
    simp only [p1ProdP1Vec01_zero, p1ProdP1Vec23_zero] at h0; linarith

/-- Exact `rAmpleFinset` and locally closed strata of `ℙ¹ × ℙ¹` for every ample divisor
`p1ProdP1Divisor a₀ a₂` (`0 < a₀, 0 < a₂`), expressed both via `coordZeroLocus` and via
`stateStratum` unions (`main.tex` §6.5, lines 2092–2096). -/
theorem p1ProdP1_strata_eq {a₀ a₂ : ℝ} (ha0 : 0 < a₀) (ha2 : 0 < a₂) :
    let hD := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha2⟩
    rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD =
      {p1ProdP1VecEmpty a₀ a₂, p1ProdP1Vec01 a₂, p1ProdP1Vec23 a₀} ∧
    rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
        (p1ProdP1VecEmpty a₀ a₂) = coordZeroLocus Finset.univ ∧
    rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
        (p1ProdP1Vec01 a₂) =
      coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} \
        coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} ∧
    rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
        (p1ProdP1Vec23 a₀) =
      coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} \
        coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} ∧
    coordZeroLocus (Finset.univ : Finset p1ProdP1Fan.Ray) = stateStratum ∅ ∧
    coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} \
        coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} =
      stateStratum {p1ProdP1Ray 0} ∪ stateStratum {p1ProdP1Ray 1} ∪
        stateStratum {p1ProdP1Ray 0, p1ProdP1Ray 1} ∧
    coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} \
        coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} =
      stateStratum {p1ProdP1Ray 2} ∪ stateStratum {p1ProdP1Ray 3} ∪
        stateStratum {p1ProdP1Ray 2, p1ProdP1Ray 3} := by
  let _ := Fintype.ofFinite p1ProdP1Fan.Ray
  let hD := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha2⟩
  have hdis := p1ProdP1_worstVec_distinct ha0 ha2
  let e : Fin 4 ≃ p1ProdP1Fan.Ray := planarCyclicFanRayEquiv isCyclicPlanarFanRays_p1ProdP1
  have he0 : e 0 = p1ProdP1Ray 0 := rfl
  have he2 : e 2 = p1ProdP1Ray 1 := rfl
  have he1 : e 1 = p1ProdP1Ray 2 := rfl
  have he3 : e 3 = p1ProdP1Ray 3 := rfl
  have hunst : ∀ S, S ∈ unstableStateFinset p1ProdP1Fan ↔
      S = ∅ ∨ S = {e 0} ∨ S = {e 2} ∨ S = {e 0, e 2} ∨
        S = {e 1} ∨ S = {e 3} ∨ S = {e 1, e 3} := by
    intro S; rw [p1ProdP1_unstableStateFinset_iff, he0, he1, he2, he3]
  have hwA : ∀ S (hS : S ∈ unstableStateFinset p1ProdP1Fan),
      S = {e 0} ∨ S = {e 2} ∨ S = {e 0, e 2} →
      rAmpleStateWorstCochar p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor a₀ a₂) hD hS = p1ProdP1Vec01 a₂ := fun _ hS hSA ↦
    p1ProdP1_worstCochar_01 hD (by simpa only [he0, he2] using hSA) hS
  have hw1 : ∀ (hS : ({e 1} : Finset p1ProdP1Fan.Ray) ∈ unstableStateFinset p1ProdP1Fan),
      rAmpleStateWorstCochar p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor a₀ a₂) hD hS = p1ProdP1Vec23 a₀ := fun hS ↦
    p1ProdP1_worstCochar_23 hD (Or.inl (by rw [he1])) hS
  have hw3 : ∀ S (hS : S ∈ unstableStateFinset p1ProdP1Fan), S = {e 3} ∨ S = {e 1, e 3} →
      rAmpleStateWorstCochar p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor a₀ a₂) hD hS = p1ProdP1Vec23 a₀ := fun _ hS hS23 ↦
    p1ProdP1_worstCochar_23 hD (Or.inr (by simpa only [he1, he3] using hS23)) hS
  have hfin : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD =
      {p1ProdP1VecEmpty a₀ a₂, p1ProdP1Vec01 a₂, p1ProdP1Vec23 a₀} := by
    rw [rAmpleFinset_fin4_eq isProjectiveToricFan_p1ProdP1 hD e hunst
      (fun hS ↦ p1ProdP1_worstCochar_empty hD hS) hwA hw1 hw3]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmem := mem_rAmpleStratum_fin4_iff isProjectiveToricFan_p1ProdP1 hD e hunst
    (fun hS ↦ p1ProdP1_worstCochar_empty hD hS) hwA hw1 hw3
  have hstrE : rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
      (p1ProdP1VecEmpty a₀ a₂) = coordZeroLocus Finset.univ := by
    ext x; rw [hmem, mem_coordZeroLocus_iff]
    simp only [hdis.1.symm, hdis.2.1.symm, and_false, or_false, Finset.mem_univ, forall_true_left,
      he0, he1, he2, he3]
    exact ⟨fun ⟨h0, h1, h3, h2, _⟩ ρ ↦ by
        obtain ⟨k, rfl⟩ := p1ProdP1Ray.surjective ρ; fin_cases k <;> assumption,
      fun h ↦ ⟨h _, h _, h _, h _, trivial⟩⟩
  have hstr01 : rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
      (p1ProdP1Vec01 a₂) =
      coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} \
        coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} := by
    ext x; rw [hmem, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    simp only [hdis.1, hdis.2.2.symm, and_false, or_false, false_or, he0, he1, he2, he3,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h2, h3, h01, _⟩ ↦
        ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> assumption,
         fun h ↦ h01.elim (· (h _ (Or.inl rfl))) (· (h _ (Or.inr rfl)))⟩,
      fun ⟨h23, h01⟩ ↦ ⟨h23 _ (Or.inl rfl), h23 _ (Or.inr rfl), ?_, trivial⟩⟩
    by_contra hnone; push Not at hnone
    exact h01 fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> [exact hnone.1; exact hnone.2]
  have hstr23 : rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hD
      (p1ProdP1Vec23 a₀) =
      coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} \
        coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} := by
    ext x; rw [hmem, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    simp only [hdis.2.1, hdis.2.2, and_false, false_or, he0, he1, he2, he3,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun ⟨h01, h23⟩ ↦ ?_⟩
    · rintro (⟨h0, h1, h3, h2, _⟩ | ⟨h0, h1, h3, _⟩)
      · exact ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> assumption,
          fun h ↦ h2 (h _ (Or.inl rfl))⟩
      · exact ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> assumption,
          fun h ↦ h3 (h _ (Or.inr rfl))⟩
    · by_cases h3 : x (p1ProdP1Ray 3) = 0
      · left
        have h2 : x (p1ProdP1Ray 2) ≠ 0 := fun h2' ↦ h23 fun ρ hρ ↦ by
          rcases hρ with rfl | rfl <;> assumption
        exact ⟨h01 _ (Or.inl rfl), h01 _ (Or.inr rfl), h3, h2, trivial⟩
      · right; exact ⟨h01 _ (Or.inl rfl), h01 _ (Or.inr rfl), h3, trivial⟩
  have hstE : coordZeroLocus (Finset.univ : Finset p1ProdP1Fan.Ray) = stateStratum ∅ := by
    ext x; simp only [mem_coordZeroLocus_iff, Finset.mem_univ, forall_true_left,
      mem_stateStratum_iff, Finset.ext_iff, mem_pointState_iff, Finset.notMem_empty, iff_false,
      not_not]
  have hof {x : p1ProdP1Fan.Ray → ℂ} {S A B : Finset p1ProdP1Fan.Ray} (hp : x ∈ stateStratum S)
      (hB : ∀ ρ ∈ B, ρ ∉ S) {ρ₀ : p1ProdP1Fan.Ray} (hρ₀ : ρ₀ ∈ S) (hρA : ρ₀ ∈ A) :
      x ∈ coordZeroLocus B \ coordZeroLocus A := by
    have hp' : pointState x = S := mem_stateStratum_iff.mp hp
    have hm (ρ) : ρ ∈ S ↔ x ρ ≠ 0 := hp' ▸ mem_pointState_iff
    exact ⟨mem_coordZeroLocus_iff.mpr fun ρ hρ ↦ not_not.mp ((hm ρ).not.mp (hB ρ hρ)),
      fun hz ↦ (hm ρ₀).mp hρ₀ (mem_coordZeroLocus_iff.mp hz ρ₀ hρA)⟩
  have hst01 : coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} \
      coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} =
      stateStratum {p1ProdP1Ray 0} ∪ stateStratum {p1ProdP1Ray 1} ∪
        stateStratum {p1ProdP1Ray 0, p1ProdP1Ray 1} := by
    ext x; constructor
    · rintro ⟨h23, h01⟩
      rw [mem_coordZeroLocus_iff] at h23 h01
      have hz2 := h23 _ (Finset.mem_insert_self _ _)
      have hz3 := h23 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Set.mem_union, mem_stateStratum_iff, fin4_pointState_eq_iff p1ProdP1Ray]
      by_cases h0 : x (p1ProdP1Ray 0) = 0 <;> by_cases h1 : x (p1ProdP1Ray 1) = 0
      · exfalso; apply h01; intro ρ hρ
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · exact h0
        · rw [Finset.mem_singleton.mp hρ']; exact h1
      · exact Or.inl (Or.inr fun k ↦ by fin_cases k <;> simp [h0, h1, hz2, hz3,
          p1ProdP1Ray.injective.eq_iff])
      · exact Or.inl (Or.inl fun k ↦ by fin_cases k <;> simp [h0, h1, hz2, hz3,
          p1ProdP1Ray.injective.eq_iff])
      · exact Or.inr fun k ↦ by fin_cases k <;> simp [h0, h1, hz2, hz3,
          p1ProdP1Ray.injective.eq_iff]
    · rintro ((h | h) | h)
      · exact hof h (fun ρ hρ hS ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hρ hS
            rcases hρ with rfl | rfl <;> simp [p1ProdP1Ray.injective.eq_iff] at hS)
          (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _)
      · exact hof h (fun ρ hρ hS ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hρ hS
            rcases hρ with rfl | rfl <;> simp [p1ProdP1Ray.injective.eq_iff] at hS)
          (Finset.mem_singleton_self _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hof h (fun ρ hρ hS ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hρ hS
            rcases hρ with rfl | rfl <;> simp [p1ProdP1Ray.injective.eq_iff] at hS)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hst23 : coordZeroLocus {p1ProdP1Ray 0, p1ProdP1Ray 1} \
      coordZeroLocus {p1ProdP1Ray 2, p1ProdP1Ray 3} =
      stateStratum {p1ProdP1Ray 2} ∪ stateStratum {p1ProdP1Ray 3} ∪
        stateStratum {p1ProdP1Ray 2, p1ProdP1Ray 3} := by
    ext x; constructor
    · rintro ⟨h01, h23⟩
      rw [mem_coordZeroLocus_iff] at h01 h23
      have hz0 := h01 _ (Finset.mem_insert_self _ _)
      have hz1 := h01 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Set.mem_union, mem_stateStratum_iff, fin4_pointState_eq_iff p1ProdP1Ray]
      by_cases h2 : x (p1ProdP1Ray 2) = 0 <;> by_cases h3 : x (p1ProdP1Ray 3) = 0
      · exfalso; apply h23; intro ρ hρ
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · exact h2
        · rw [Finset.mem_singleton.mp hρ']; exact h3
      · exact Or.inl (Or.inr fun k ↦ by fin_cases k <;> simp [hz0, hz1, h2, h3,
          p1ProdP1Ray.injective.eq_iff])
      · exact Or.inl (Or.inl fun k ↦ by fin_cases k <;> simp [hz0, hz1, h2, h3,
          p1ProdP1Ray.injective.eq_iff])
      · exact Or.inr fun k ↦ by fin_cases k <;> simp [hz0, hz1, h2, h3,
          p1ProdP1Ray.injective.eq_iff]
    · rintro ((h | h) | h)
      · exact hof h (fun ρ hρ hS ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hρ hS
            rcases hρ with rfl | rfl <;> simp [p1ProdP1Ray.injective.eq_iff] at hS)
          (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _)
      · exact hof h (fun ρ hρ hS ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hρ hS
            rcases hρ with rfl | rfl <;> simp [p1ProdP1Ray.injective.eq_iff] at hS)
          (Finset.mem_singleton_self _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hof h (fun ρ hρ hS ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hρ hS
            rcases hρ with rfl | rfl <;> simp [p1ProdP1Ray.injective.eq_iff] at hS)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  exact ⟨hfin, hstrE, hstr01, hstr23, hstE, hst01, hst23⟩

/-- Exact norm orderings across the three regions of `ampleCone p1ProdP1Fan` (`main.tex` §6.5,
`P1_2_0.png`, `P1_2_1.png`, `P1_2_2.png`):
1. On `0 < a₂ < a₀`: `‖Vec01 a₂‖ < ‖Vec23 a₀‖ < ‖VecEmpty a₀ a₂‖` (`P1_2_0.png`).
2. On `a₀ = a₂ > 0`: `‖Vec01 a₂‖ = ‖Vec23 a₀‖ < ‖VecEmpty a₀ a₂‖` (`P1_2_1.png`, diamond poset).
3. On `0 < a₀ < a₂`: `‖Vec23 a₀‖ < ‖Vec01 a₂‖ < ‖VecEmpty a₀ a₂‖` (`P1_2_2.png`). -/
theorem p1ProdP1_norm_orders (a₀ a₂ : ℝ) :
    (0 < a₀ → 0 < a₂ →
      ‖p1ProdP1Vec01 a₂‖ < ‖p1ProdP1VecEmpty a₀ a₂‖ ∧
      ‖p1ProdP1Vec23 a₀‖ < ‖p1ProdP1VecEmpty a₀ a₂‖) ∧
    (0 < a₂ → a₂ < a₀ →
      ‖p1ProdP1Vec01 a₂‖ < ‖p1ProdP1Vec23 a₀‖ ∧
      ‖p1ProdP1Vec23 a₀‖ < ‖p1ProdP1VecEmpty a₀ a₂‖) ∧
    (0 < a₀ → a₀ = a₂ →
      ‖p1ProdP1Vec01 a₂‖ = ‖p1ProdP1Vec23 a₀‖ ∧
      p1ProdP1Vec01 a₂ ≠ p1ProdP1Vec23 a₀ ∧
      ‖p1ProdP1Vec01 a₂‖ < ‖p1ProdP1VecEmpty a₀ a₂‖) ∧
    (0 < a₀ → a₀ < a₂ →
      ‖p1ProdP1Vec23 a₀‖ < ‖p1ProdP1Vec01 a₂‖ ∧
      ‖p1ProdP1Vec01 a₂‖ < ‖p1ProdP1VecEmpty a₀ a₂‖) := by
  refine ⟨fun ha0 ha2 ↦ ⟨?_, ?_⟩, fun ha2 hlt ↦ ⟨?_, ?_⟩, fun ha0 heq ↦ ⟨?_, ?_, ?_⟩,
      fun ha0 hlt ↦ ⟨?_, ?_⟩⟩ <;>
    try rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  · rw [p1ProdP1Vec01_norm_sq, p1ProdP1VecEmpty_norm_sq]; nlinarith [sq_pos_of_pos ha0]
  · rw [p1ProdP1Vec23_norm_sq, p1ProdP1VecEmpty_norm_sq]; nlinarith [sq_pos_of_pos ha2]
  · rw [p1ProdP1Vec01_norm_sq, p1ProdP1Vec23_norm_sq]; nlinarith
  · rw [p1ProdP1Vec23_norm_sq, p1ProdP1VecEmpty_norm_sq]; nlinarith [sq_pos_of_pos ha2]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), p1ProdP1Vec01_norm_sq,
      p1ProdP1Vec23_norm_sq, heq]
  · exact (p1ProdP1_worstVec_distinct ha0 (heq ▸ ha0)).2.2
  · rw [p1ProdP1Vec01_norm_sq, p1ProdP1VecEmpty_norm_sq]; nlinarith [sq_pos_of_pos ha0]
  · rw [p1ProdP1Vec23_norm_sq, p1ProdP1Vec01_norm_sq]; nlinarith
  · rw [p1ProdP1Vec01_norm_sq, p1ProdP1VecEmpty_norm_sq]; nlinarith [sq_pos_of_pos ha0]

private noncomputable def p1ProdP1_finVec (a₀ a₂ : ℝ) : Fin 3 → OneParamEuclidean p1ProdP1Fan
  | ⟨0, _⟩ => p1ProdP1VecEmpty a₀ a₂
  | ⟨1, _⟩ => p1ProdP1Vec01 a₂
  | ⟨2, _⟩ => p1ProdP1Vec23 a₀

private theorem p1ProdP1_finVec_equiv {a₀ a₂ : ℝ} (ha0 : 0 < a₀) (ha2 : 0 < a₂) :
    let hD := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha2⟩
    ∃ e : Fin 3 ≃ rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor a₀ a₂) hD,
      ∀ k, (e k : OneParamEuclidean p1ProdP1Fan) = p1ProdP1_finVec a₀ a₂ k := by
  let hD := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha2⟩
  have hdis := p1ProdP1_worstVec_distinct ha0 ha2
  have hinj : Function.Injective (p1ProdP1_finVec a₀ a₂) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [p1ProdP1_finVec] at hij <;> try rfl
    · exact (hdis.1 hij).elim
    · exact (hdis.2.1 hij).elim
    · exact (hdis.1 hij.symm).elim
    · exact (hdis.2.2 hij).elim
    · exact (hdis.2.1 hij.symm).elim
    · exact (hdis.2.2 hij.symm).elim
  have hfin := (p1ProdP1_strata_eq ha0 ha2).1
  refine ⟨rAmpleFinsetEquivFin isProjectiveToricFan_p1ProdP1 hD (p1ProdP1_finVec a₀ a₂) hinj
    (fun k ↦ by rw [hfin]; fin_cases k <;> simp [p1ProdP1_finVec])
    (fun v hv ↦ by
      rw [hfin] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        [exact ⟨⟨0, by decide⟩, rfl⟩; exact ⟨⟨1, by decide⟩, rfl⟩; exact ⟨⟨2, by decide⟩, rfl⟩]),
    fun _ ↦ coe_rAmpleFinsetEquivFin _ _ _ _ _ _ _⟩

private theorem p1ProdP1_same_strata {a₀ a₂ b₀ b₂ : ℝ} (ha0 : 0 < a₀) (ha2 : 0 < a₂)
    (hb0 : 0 < b₀) (hb2 : 0 < b₂) :
    let hDa := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha2⟩
    let hDb := (mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, hb2⟩
    ∀ k : Fin 3,
      rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor a₀ a₂) hDa
          (p1ProdP1_finVec a₀ a₂ k) =
        rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor b₀ b₂) hDb
          (p1ProdP1_finVec b₀ b₂ k) := by
  have ha := p1ProdP1_strata_eq ha0 ha2; have hb := p1ProdP1_strata_eq hb0 hb2
  intro hDa hDb k; fin_cases k <;> simp [p1ProdP1_finVec, ha.2.1, ha.2.2.1, ha.2.2.2.1,
    hb.2.1, hb.2.2.1, hb.2.2.2.1]

private theorem p1ProdP1_equiv_of_order {a₀ a₂ b₀ b₂ : ℝ} (ha0 : 0 < a₀) (ha2 : 0 < a₂)
    (hb0 : 0 < b₀) (hb2 : 0 < b₂)
    (hord : ∀ j k : Fin 3,
      ‖p1ProdP1_finVec b₀ b₂ j‖ < ‖p1ProdP1_finVec b₀ b₂ k‖ ↔
        ‖p1ProdP1_finVec a₀ a₂ j‖ < ‖p1ProdP1_finVec a₀ a₂ k‖) :
    AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1
      ((mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha2⟩)
      ((mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, hb2⟩) := by
  obtain ⟨ea, hea⟩ := p1ProdP1_finVec_equiv ha0 ha2
  obtain ⟨eb, heb⟩ := p1ProdP1_finVec_equiv hb0 hb2
  exact areRampleSITEquivalent_of_fin isProjectiveToricFan_p1ProdP1 _ _
    (p1ProdP1_finVec a₀ a₂) (p1ProdP1_finVec b₀ b₂) ea eb hea heb
    (p1ProdP1_same_strata ha0 ha2 hb0 hb2) hord

private theorem p1ProdP1_var_of_diff {a₀ a₂ b₀ b₂ : ℝ} (ha0 : 0 < a₀) (ha2 : 0 < a₂)
    (hb0 : 0 < b₀) (hb2 : 0 < b₂)
    (hdiff : ∃ j k : Fin 3,
      ¬ (‖p1ProdP1_finVec b₀ b₂ j‖ < ‖p1ProdP1_finVec b₀ b₂ k‖ ↔
        ‖p1ProdP1_finVec a₀ a₂ j‖ < ‖p1ProdP1_finVec a₀ a₂ k‖)) :
    let hDa := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha2⟩
    let hDb := (mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, hb2⟩
    @Stratification.HasTypeTwoVariation (p1ProdP1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
      (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor a₀ a₂) hDa)
      (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor b₀ b₂) hDb) ∧
    ¬ @Stratification.HasTypeOneVariation (p1ProdP1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
      (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor a₀ a₂) hDa)
      (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor b₀ b₂) hDb) ∧
    ¬ AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1 hDa hDb := by
  intro hDa hDb
  obtain ⟨ea, hea⟩ := p1ProdP1_finVec_equiv ha0 ha2
  obtain ⟨eb, heb⟩ := p1ProdP1_finVec_equiv hb0 hb2
  have hst := p1ProdP1_strata_eq ha0 ha2
  have hne_ss : ((coxIrrelevantLocus p1ProdP1Fan)ᶜ).Nonempty := by
    let e : Fin 4 ≃ p1ProdP1Fan.Ray := planarCyclicFanRayEquiv isCyclicPlanarFanRays_p1ProdP1
    exact fin4_compl_coxIrrelevantLocus_nonempty e fun S ↦ by
      rw [p1ProdP1_unstableStateFinset_iff]; rfl
  have hne_un : ∀ k : Fin 3, (rAmpleStratum p1ProdP1Fan isProjectiveToricFan_p1ProdP1
      (p1ProdP1Divisor a₀ a₂) hDa (p1ProdP1_finVec a₀ a₂ k)).Nonempty := fun k ↦ by
    fin_cases k
    · exact ⟨0, by
        change (0 : p1ProdP1Fan.Ray → ℂ) ∈ rAmpleStratum _ _ _ hDa (p1ProdP1VecEmpty a₀ a₂)
        rw [hst.2.1, mem_coordZeroLocus_iff]; intro _ _; rfl⟩
    · change (rAmpleStratum _ _ _ hDa (p1ProdP1Vec01 a₂)).Nonempty
      rw [hst.2.2.1]
      exact fin4_coordZeroLocus_sdiff_nonempty _ _ (Finset.mem_insert_self _ _)
        (by simp [p1ProdP1Ray.injective.eq_iff])
    · change (rAmpleStratum _ _ _ hDa (p1ProdP1Vec23 a₀)).Nonempty
      rw [hst.2.2.2.1]
      exact fin4_coordZeroLocus_sdiff_nonempty _ _ (Finset.mem_insert_self _ _)
        (by simp [p1ProdP1Ray.injective.eq_iff])
  have ht2 := hasTypeTwoVariation_of_fin isProjectiveToricFan_p1ProdP1 _ _
    (p1ProdP1_finVec a₀ a₂) (p1ProdP1_finVec b₀ b₂) ea eb hea heb
    (p1ProdP1_same_strata ha0 ha2 hb0 hb2) hne_ss hne_un hdiff
  exact ⟨ht2,
    fun ht1 ↦ @Stratification.not_hasTypeTwoVariation_of_hasTypeOneVariation
      (p1ProdP1Fan.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray)
      _ _ _ _ ht1 ht2,
    fun heq ↦ @Stratification.not_hasTypeTwoVariation_of_equivalent
      (p1ProdP1Fan.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray)
      _ _ _ _ (areRampleSITEquivalent_iff.mp heq) ht2⟩

/-- Explicit Hasse diagram partial-order relations of `rAmpleHesselinkStratification` at the
three sample divisors `(2, 1)`, `(1, 1)`, and `(1, 2)` (`P1_2_0.png`, `P1_2_1.png`,
`P1_2_2.png`, `main.tex` lines 2092–2097). -/
theorem p1ProdP1_poset_orders_at_samples :
    let h21 := (mem_ampleCone_p1ProdP1Divisor_iff 2 1).mpr ⟨by norm_num, one_pos⟩
    let h11 := (mem_ampleCone_p1ProdP1Divisor_iff 1 1).mpr ⟨one_pos, one_pos⟩
    let h12 := (mem_ampleCone_p1ProdP1Divisor_iff 1 2).mpr ⟨one_pos, by norm_num⟩
    let S21 := rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
      (p1ProdP1Divisor 2 1) h21
    let S11 := rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
      (p1ProdP1Divisor 1 1) h11
    let S12 := rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
      (p1ProdP1Divisor 1 2) h12
    have hm21 := (p1ProdP1_strata_eq (by norm_num : (0 : ℝ) < 2) one_pos).1
    have hm11 := (p1ProdP1_strata_eq one_pos one_pos).1
    have hm12 := (p1ProdP1_strata_eq one_pos (by norm_num : (0 : ℝ) < 2)).1
    let vE21 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor 2 1) h21 :=
      ⟨p1ProdP1VecEmpty 2 1, hm21 ▸ Finset.mem_insert_self _ _⟩
    let v01_21 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor 2 1) h21 :=
      ⟨p1ProdP1Vec01 1, hm21 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let v23_21 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor 2 1) h21 :=
      ⟨p1ProdP1Vec23 2, hm21 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))⟩
    let vE11 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor 1 1) h11 :=
      ⟨p1ProdP1VecEmpty 1 1, hm11 ▸ Finset.mem_insert_self _ _⟩
    let v01_11 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor 1 1) h11 :=
      ⟨p1ProdP1Vec01 1, hm11 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let v23_11 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor 1 1) h11 :=
      ⟨p1ProdP1Vec23 1, hm11 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))⟩
    let vE12 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1 (p1ProdP1Divisor 1 2) h12 :=
      ⟨p1ProdP1VecEmpty 1 2, hm12 ▸ Finset.mem_insert_self _ _⟩
    let v01_12 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor 1 2) h12 :=
      ⟨p1ProdP1Vec01 2, hm12 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    let v23_12 : rAmpleFinset p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (p1ProdP1Divisor 1 2) h12 :=
      ⟨p1ProdP1Vec23 1, hm12 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))⟩
    let lt21 := @Stratification.lt (p1ProdP1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ S21
    let lt11 := @Stratification.lt (p1ProdP1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ S11
    let lt12 := @Stratification.lt (p1ProdP1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ S12
    (lt21 none (some v01_21) ∧ lt21 (some v01_21) (some v23_21) ∧
      lt21 (some v23_21) (some vE21)) ∧
    (lt11 none (some v01_11) ∧ lt11 none (some v23_11) ∧
      lt11 (some v01_11) (some vE11) ∧ lt11 (some v23_11) (some vE11) ∧
      ¬ lt11 (some v01_11) (some v23_11) ∧ ¬ lt11 (some v23_11) (some v01_11)) ∧
    (lt12 none (some v23_12) ∧ lt12 (some v23_12) (some v01_12) ∧
      lt12 (some v01_12) (some vE12)) := by
  intro h21 h11 h12 S21 S11 S12 hm21 hm11 hm12 vE21 v01_21 v23_21 vE11 v01_11 v23_11
    vE12 v01_12 v23_12 lt21 lt11 lt12
  have o21 := (p1ProdP1_norm_orders 2 1).2.1 one_pos (by norm_num)
  have o11 := (p1ProdP1_norm_orders 1 1).2.2.1 one_pos rfl
  have o12 := (p1ProdP1_norm_orders 1 2).2.2.2 one_pos (by norm_num)
  dsimp only [lt21, lt11, lt12, S21, S11, S12]
  simp only [rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_none_some,
    rAmpleStrataLt_some_some]
  refine ⟨⟨trivial, o21.1, o21.2⟩, ⟨trivial, trivial, o11.2.2, ?_, ?_, ?_⟩,
    ⟨trivial, o12.1, o12.2⟩⟩
  · change ‖p1ProdP1Vec23 1‖ < ‖p1ProdP1VecEmpty 1 1‖; rw [← o11.1]; exact o11.2.2
  · change ¬ ‖p1ProdP1Vec01 1‖ < ‖p1ProdP1Vec23 1‖; rw [o11.1]; exact lt_irrefl _
  · change ¬ ‖p1ProdP1Vec23 1‖ < ‖p1ProdP1Vec01 1‖; rw [o11.1]; exact lt_irrefl _

/-- Complete 3-region VSIT classification of `ℙ¹ × ℙ¹` (§6.4–6.5):
1. Intra-region SIT equivalence within each of `p1ProdP1ChamberPos` (`0 < a₂ < a₀`),
   `p1ProdP1Wall` (`0 < a₀, a₀ = a₂`), and `p1ProdP1ChamberNeg` (`0 < a₀ < a₂`).
2. Inter-region type-two variation (`HasTypeTwoVariation`), no type-one variation
   (`¬ HasTypeOneVariation`), and non-equivalence (`¬ AreRampleSITEquivalent`) for every pair
   of ample divisors from distinct regions. -/
theorem p1ProdP1_regions_classification :
    (∀ a₀ a₂ b₀ b₂ (ha2 : 0 < a₂) (ha : a₂ < a₀) (hb2 : 0 < b₂) (hb : b₂ < b₀),
      AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        ((mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨by linarith, ha2⟩)
        ((mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨by linarith, hb2⟩)) ∧
    (∀ a₀ a₂ b₀ b₂ (ha0 : 0 < a₀) (ha : a₀ = a₂) (hb0 : 0 < b₀) (hb : b₀ = b₂),
      AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        ((mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha ▸ ha0⟩)
        ((mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, hb ▸ hb0⟩)) ∧
    (∀ a₀ a₂ b₀ b₂ (ha0 : 0 < a₀) (ha : a₀ < a₂) (hb0 : 0 < b₀) (hb : b₀ < b₂),
      AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        ((mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, by linarith⟩)
        ((mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, by linarith⟩)) ∧
    (∀ a₀ a₂ b₀ b₂ (ha2 : 0 < a₂) (ha : a₂ < a₀) (hb0 : 0 < b₀) (hb : b₀ = b₂),
      let hDa := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨by linarith, ha2⟩
      let hDb := (mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, hb ▸ hb0⟩
      @Stratification.HasTypeTwoVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor a₀ a₂) hDa)
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor b₀ b₂) hDb) ∧
      ¬ @Stratification.HasTypeOneVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor a₀ a₂) hDa)
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor b₀ b₂) hDb) ∧
      ¬ AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1 hDa hDb) ∧
    (∀ a₀ a₂ b₀ b₂ (ha2 : 0 < a₂) (ha : a₂ < a₀) (hb0 : 0 < b₀) (hb : b₀ < b₂),
      let hDa := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨by linarith, ha2⟩
      let hDb := (mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, by linarith⟩
      @Stratification.HasTypeTwoVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor a₀ a₂) hDa)
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor b₀ b₂) hDb) ∧
      ¬ @Stratification.HasTypeOneVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor a₀ a₂) hDa)
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor b₀ b₂) hDb) ∧
      ¬ AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1 hDa hDb) ∧
    (∀ a₀ a₂ b₀ b₂ (ha0 : 0 < a₀) (ha : a₀ = a₂) (hb0 : 0 < b₀) (hb : b₀ < b₂),
      let hDa := (mem_ampleCone_p1ProdP1Divisor_iff a₀ a₂).mpr ⟨ha0, ha ▸ ha0⟩
      let hDb := (mem_ampleCone_p1ProdP1Divisor_iff b₀ b₂).mpr ⟨hb0, by linarith⟩
      @Stratification.HasTypeTwoVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor a₀ a₂) hDa)
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor b₀ b₂) hDb) ∧
      ¬ @Stratification.HasTypeOneVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor a₀ a₂) hDa)
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor b₀ b₂) hDb) ∧
      ¬ AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1 hDa hDb) := by
  refine ⟨fun a₀ a₂ b₀ b₂ ha2 ha hb2 hb ↦ ?_,
      fun a₀ a₂ b₀ b₂ ha0 ha hb0 hb ↦ ?_,
      fun a₀ a₂ b₀ b₂ ha0 ha hb0 hb ↦ ?_,
      fun a₀ a₂ b₀ b₂ ha2 ha hb0 hb ↦ ?_,
      fun a₀ a₂ b₀ b₂ ha2 ha hb0 hb ↦ ?_,
      fun a₀ a₂ b₀ b₂ ha0 ha hb0 hb ↦ ?_⟩
  · have oa' := (p1ProdP1_norm_orders a₀ a₂).1 (by linarith) ha2
    have oa'' := (p1ProdP1_norm_orders a₀ a₂).2.1 ha2 ha
    have ob' := (p1ProdP1_norm_orders b₀ b₂).1 (by linarith) hb2
    have ob'' := (p1ProdP1_norm_orders b₀ b₂).2.1 hb2 hb
    refine p1ProdP1_equiv_of_order (by linarith) ha2 (by linarith) hb2 fun j k ↦ ?_
    fin_cases j <;> fin_cases k <;> dsimp only [p1ProdP1_finVec] <;> constructor <;> intro <;>
      linarith
  · have oa' := (p1ProdP1_norm_orders a₀ a₂).1 ha0 (ha ▸ ha0)
    have oa'' := (p1ProdP1_norm_orders a₀ a₂).2.2.1 ha0 ha
    have ob' := (p1ProdP1_norm_orders b₀ b₂).1 hb0 (hb ▸ hb0)
    have ob'' := (p1ProdP1_norm_orders b₀ b₂).2.2.1 hb0 hb
    refine p1ProdP1_equiv_of_order ha0 (ha ▸ ha0) hb0 (hb ▸ hb0) fun j k ↦ ?_
    fin_cases j <;> fin_cases k <;> dsimp only [p1ProdP1_finVec] <;> constructor <;> intro <;>
      linarith
  · have oa' := (p1ProdP1_norm_orders a₀ a₂).1 ha0 (by linarith)
    have oa'' := (p1ProdP1_norm_orders a₀ a₂).2.2.2 ha0 ha
    have ob' := (p1ProdP1_norm_orders b₀ b₂).1 hb0 (by linarith)
    have ob'' := (p1ProdP1_norm_orders b₀ b₂).2.2.2 hb0 hb
    refine p1ProdP1_equiv_of_order ha0 (by linarith) hb0 (by linarith) fun j k ↦ ?_
    fin_cases j <;> fin_cases k <;> dsimp only [p1ProdP1_finVec] <;> constructor <;> intro <;>
      linarith
  · have oa := (p1ProdP1_norm_orders a₀ a₂).2.1 ha2 ha
    have ob := (p1ProdP1_norm_orders b₀ b₂).2.2.1 hb0 hb
    refine p1ProdP1_var_of_diff (by linarith) ha2 hb0 (hb ▸ hb0) ⟨1, 2, fun h ↦ ?_⟩
    change (‖p1ProdP1Vec01 b₂‖ < ‖p1ProdP1Vec23 b₀‖ ↔
      ‖p1ProdP1Vec01 a₂‖ < ‖p1ProdP1Vec23 a₀‖) at h
    have hlt := h.mpr oa.1; rw [ob.1] at hlt; exact lt_irrefl _ hlt
  · have oa := (p1ProdP1_norm_orders a₀ a₂).2.1 ha2 ha
    have ob := (p1ProdP1_norm_orders b₀ b₂).2.2.2 hb0 hb
    refine p1ProdP1_var_of_diff (by linarith) ha2 hb0 (by linarith) ⟨1, 2, fun h ↦ ?_⟩
    change (‖p1ProdP1Vec01 b₂‖ < ‖p1ProdP1Vec23 b₀‖ ↔
      ‖p1ProdP1Vec01 a₂‖ < ‖p1ProdP1Vec23 a₀‖) at h
    exact lt_trans (h.mpr oa.1) ob.1 |>.false
  · have oa := (p1ProdP1_norm_orders a₀ a₂).2.2.1 ha0 ha
    have ob := (p1ProdP1_norm_orders b₀ b₂).2.2.2 hb0 hb
    refine p1ProdP1_var_of_diff ha0 (ha ▸ ha0) hb0 (by linarith) ⟨2, 1, fun h ↦ ?_⟩
    change (‖p1ProdP1Vec23 b₀‖ < ‖p1ProdP1Vec01 b₂‖ ↔
      ‖p1ProdP1Vec23 a₀‖ < ‖p1ProdP1Vec01 a₂‖) at h
    have hlt := h.mp ob.1; rw [oa.1] at hlt; exact lt_irrefl _ hlt

/-- At the three explicit sample divisors `(2, 1)`, `(1, 1)`, `(1, 2)` (`main.tex` §6.5, lines
2092–2097, `P1_2_0.png`, `P1_2_1.png`, `P1_2_2.png`), every distinct pair `(i, j)` undergoes a
type-two variation (`HasTypeTwoVariation`), no type-one variation (`¬ HasTypeOneVariation`), and
is not SIT-equivalent (`¬ AreRampleSITEquivalent`). -/
theorem p1ProdP1_sample_classification :
    let reps : Fin 3 → ℝ × ℝ := ![(2, 1), (1, 1), (1, 2)]
    have hrep_amp : ∀ i : Fin 3,
        p1ProdP1Divisor (reps i).1 (reps i).2 ∈ ampleCone p1ProdP1Fan := by
      intro i; fin_cases i
      · exact (mem_ampleCone_p1ProdP1Divisor_iff 2 1).mpr ⟨by norm_num, one_pos⟩
      · exact (mem_ampleCone_p1ProdP1Divisor_iff 1 1).mpr ⟨one_pos, one_pos⟩
      · exact (mem_ampleCone_p1ProdP1Divisor_iff 1 2).mpr ⟨one_pos, by norm_num⟩
    ∀ i j : Fin 3, i ≠ j →
      @Stratification.HasTypeTwoVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps i).1 (reps i).2) (hrep_amp i))
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps j).1 (reps j).2) (hrep_amp j)) ∧
      ¬ @Stratification.HasTypeOneVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps i).1 (reps i).2) (hrep_amp i))
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps j).1 (reps j).2) (hrep_amp j)) ∧
      ¬ AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (hrep_amp i) (hrep_amp j) := by
  intro reps hrep_amp i j hij
  have hreg := p1ProdP1_regions_classification
  have h01 := hreg.2.2.2.1 2 1 1 1 one_pos (by norm_num) one_pos rfl
  have h02 := hreg.2.2.2.2.1 2 1 1 2 one_pos (by norm_num) one_pos (by norm_num)
  have h12 := hreg.2.2.2.2.2 1 1 1 2 one_pos rfl one_pos (by norm_num)
  have sym {a b : Fin 3} (h :
      @Stratification.HasTypeTwoVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps a).1 (reps a).2) (hrep_amp a))
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps b).1 (reps b).2) (hrep_amp b))) :
      @Stratification.HasTypeTwoVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps b).1 (reps b).2) (hrep_amp b))
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps a).1 (reps a).2) (hrep_amp a)) ∧
      ¬ @Stratification.HasTypeOneVariation (p1ProdP1Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps b).1 (reps b).2) (hrep_amp b))
        (rAmpleHesselinkStratification p1ProdP1Fan isProjectiveToricFan_p1ProdP1
          (p1ProdP1Divisor (reps a).1 (reps a).2) (hrep_amp a)) ∧
      ¬ AreRampleSITEquivalent p1ProdP1Fan isProjectiveToricFan_p1ProdP1
        (hrep_amp b) (hrep_amp a) := by
    have ht2 := @Stratification.HasTypeTwoVariation.symm (p1ProdP1Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray) _ _ _ _ h
    exact ⟨ht2,
      fun ht1 ↦ @Stratification.not_hasTypeTwoVariation_of_hasTypeOneVariation
        (p1ProdP1Fan.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray)
        _ _ _ _ ht1 ht2,
      fun heq ↦ @Stratification.not_hasTypeTwoVariation_of_equivalent
        (p1ProdP1Fan.Ray → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ p1ProdP1Fan.Ray)
        _ _ _ _ (areRampleSITEquivalent_iff.mp heq) ht2⟩
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  exacts [h01, h02, sym h01.1, h12, sym h02.1, sym h12.1]

end P1ProdP1Example

end Papers.arxiv_2102_02686
