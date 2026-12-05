module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.ComparisonEngine

/-!
# $\beta$-Comparison for Simple Unital $\mathrm{ATA}\mathcal{P}$ $C^*$-Algebras (Theorem 3.1)

Formalization of Theorem 3.1 (`\label{thm:3.1}`) of `arXiv:2101.09881v1`
(`HasBetaComparison.of_inATAClass`), proving that if $\mathcal{P}$ is any class of stably finite
unital $C^*$-algebras with Kirchberg--Rørdam $\beta$-comparison ($1 \le \beta$), then every simple
unital $C^*$-algebra $A \in \mathrm{ATA}\mathcal{P}$ has $\beta$-comparison, proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».HasBetaComparison.of_inATAClass`: Theorem 3.1 (`\label{thm:3.1}`) of
  `arXiv:2101.09881v1` — enlarges $\mathcal{P}$ to the Morita-saturated class $\mathcal{P}'$ of
  stably finite unital $C^*$-algebras with $\beta$-comparison (using Lemma 2.5 and stable
  finiteness permanence) and applies `cuntzSemigroup_le_sum_of_inATAClass` at $r = 1$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`
(`main.tex`).
- Section 3, Theorem 3.1 (`\label{thm:3.1}`, lines 188--591): `HasBetaComparison.of_inATAClass`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

universe u

namespace Papers.arxiv_2101_09881

/-- Inheritance of Kirchberg--Rørdam $\beta$-comparison: if $\mathcal{P}$ is a class of stably
finite unital $C^*$-algebras with $\beta$-comparison for some $1 \le \beta < \infty$, then every
simple unital $C^*$-algebra $A \in \mathrm{ATA}\mathcal{P}$ has $\beta$-comparison. -/
theorem HasBetaComparison.of_inATAClass
    {P : CStarProperty.{u}} {β : ℝ} (hβ : 1 ≤ β)
    (hP_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → StarProjection.IsStablyFinite B)
    (hP_beta : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → HasBetaComparison B β)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) :
    HasBetaComparison A β := by
  let P' : CStarProperty.{u} := fun B _ _ _ ↦
    StarProjection.IsStablyFinite B ∧ HasBetaComparison B β
  have hA' : InATAClass P' A :=
    hA.mono fun B _ _ _ hPB ↦ ⟨hP_sf B hPB, hP_beta B hPB⟩
  have hP'_mat : ∀ (m : ℕ) (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      1 ≤ m → P' B → P' (CStarMatrix (Fin m) (Fin m) B) :=
    fun m B _ _ _ _ ⟨hsf, hbeta⟩ ↦ ⟨isStablyFinite_cstarMatrix hsf m, hbeta.cstarMatrix m⟩
  have hP'_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P' B → P' D :=
    fun _ _ _ _ _ _ _ _ _ ι hinj hher ⟨hsf, hbeta⟩ ↦
      ⟨isStablyFinite_of_injective_nonUnitalStarAlgHom hsf ι hinj,
        hbeta.of_isHereditary_embedding ι hinj hher⟩
  have hP'_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P' B → StarProjection.IsStablyFinite B :=
    fun _ _ _ _ h ↦ h.1
  rw [hasBetaComparison_def]
  intro x y k l hk hl hkl hle
  have hlk : l < k := by
    have h1 : (l : ℝ) ≤ β * (l : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg l)
    exact_mod_cast h1.trans_lt hkl
  have hsum : x ≤ ∑ _ : Fin 1, y :=
    cuntzSemigroup_le_sum_of_inATAClass hP'_mat hP'_her hP'_sf (le_rfl : 1 ≤ 1) hlk
      (fun B _ _ _ ⟨_, hbeta⟩ x₀ y₀ h₀ ↦ by
        simpa [Fin.sum_univ_one] using hbeta x₀ (y₀ 0) k l hk hl hkl (h₀ 0))
      hA' x (fun _ ↦ y) (fun _ ↦ hle)
  simpa [Fin.sum_univ_one] using hsum

end Papers.arxiv_2101_09881
