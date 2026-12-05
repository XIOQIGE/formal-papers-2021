module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Papers.arxiv_2107_08340.TruncatedPolyDual
public import Papers.arxiv_2107_08340.QCycleBraidEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solutions for the Dual of the Truncated Polynomial Algebra

Formalizes Section 2 (`arXiv:2107.08340v1`, lines 466–595) on regular $q$-cycle coalgebra
structures on $C = (K[y]/\langle y^n\rangle)^*$: the structure-constant formulation of the
three $q$-cycle equations, the inductive reduction to $m = 1$, the dichotomy
$\mathfrak{d}_{10}^1 = \mathfrak{p}_{10}^1 = 1$ or $\mathfrak{d}_{11}^1 = \mathfrak{p}_{11}^1 = 0$,
the equality $\mathfrak{p}_{11}^1 = \mathfrak{d}_{11}^1$, the diagonal-action identities, and
the scaling equivalences $f_\lambda(x_i) = \lambda^i x_i$.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 2, lines 466–595):
  * `\eqref{primera}`, `\eqref{segunda}`, `\eqref{tercera}`:
    `ternarySumLHS`, `ternarySumRHS`, `repr_sweedlerTernaryLHS`, `repr_sweedlerTernaryRHS`,
    `satisfiesQCycleEqs_iff_ternarySum`
  * `` (Proposition 2.1):
    `ternarySumLHS_add`, `ternarySum_eq_of_eq_one`, `isQCycleCoalgebra_iff_structCoeff_one`,
    `isCycleCoalgebra_iff_structCoeff_one`
  * `` (Proposition 2.2):
    `structCoeff_one_zero_eq_one_or_one_one_eq_zero`
  * `` (Proposition 2.3): `structCoeff_one_one_one_eq`
  * `\eqref{desarrollo para p0jk}` (Remark 2.4):
    `sum_structCoeff_zero_mul_diag_left`, `sum_structCoeff_zero_mul_diag_right`
  * `` (Remark 2.5):
    `scaleCoalgEquiv`, `scaleStructCoeff`, `scaleCoalgHom`, `structCoeff_scaleCoalgHom`,
    `scaleQCycleIso`, `isRegularQMagmaCoalgebra_scale`, `isQCycleCoalgebra_scale`,
    `isCycleCoalgebra_scale`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_08340

open scoped TensorProduct Coalgebra

/-! ### 1. Ternary Structure-Constant Sums and Equations (1)–(3) -/

section TernarySums

variable {K : Type*} [Field K] {n : ℕ}

/-- Left-hand ternary structure-constant sum
$\sum_{a+b=j}\sum_{h=0}^i\sum_{l=0}^k (c_1)_{ia}^h (c_2)_{kb}^l (c_3)_{hl}^m$. -/
def ternarySumLHS (c₁ c₂ c₃ : ℕ → ℕ → ℕ → K) (i j k m : ℕ) : K :=
  ∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
    c₁ i ab.1 h * c₂ k ab.2 l * c₃ h l m

theorem ternarySumLHS_def (c₁ c₂ c₃ : ℕ → ℕ → ℕ → K) (i j k m : ℕ) :
    ternarySumLHS c₁ c₂ c₃ i j k m =
      ∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
        c₁ i ab.1 h * c₂ k ab.2 l * c₃ h l m := by rfl

/-- Right-hand ternary structure-constant sum
$\sum_{c+d=k}\sum_{h=0}^i\sum_{l=0}^j (c_1)_{ic}^h (c_2)_{jd}^l (c_3)_{hl}^m$. -/
def ternarySumRHS (c₁ c₂ c₃ : ℕ → ℕ → ℕ → K) (i j k m : ℕ) : K :=
  ∑ cd ∈ Finset.antidiagonal k, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
    c₁ i cd.1 h * c₂ j cd.2 l * c₃ h l m

theorem ternarySumRHS_def (c₁ c₂ c₃ : ℕ → ℕ → ℕ → K) (i j k m : ℕ) :
    ternarySumRHS c₁ c₂ c₃ i j k m =
      ∑ cd ∈ Finset.antidiagonal k, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        c₁ i cd.1 h * c₂ j cd.2 l * c₃ h l m := by rfl

theorem ternarySumRHS_eq_ternarySumLHS (c₁ c₂ c₃ : ℕ → ℕ → ℕ → K) (i j k m : ℕ) :
    ternarySumRHS c₁ c₂ c₃ i j k m = ternarySumLHS c₁ c₂ c₃ i k j m := by rfl

private lemma repr_sum_apply_dual {α : Type*} (s : Finset α)
    (f : α → TruncPolyDual K n) (m : Fin n) :
    (truncPolyDualBasis K n).repr (∑ x ∈ s, f x) m =
      ∑ x ∈ s, (truncPolyDualBasis K n).repr (f x) m :=
  map_sum ((truncPolyDualBasis K n).coord m) f s

private lemma repr_map_tmul_dual
    (m₁ m₂ m₃ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    (hm₁ : ∀ u v w, u < w → structCoeff m₁ u v w = 0)
    (hm₃ : ∀ u v w, u < w → structCoeff m₃ u v w = 0)
    {i a k b m : ℕ} (hi : i < n) (hk : k < n) (hm : m < n) :
    (truncPolyDualBasis K n).repr
        (m₂ (m₁ (dualElem n i ⊗ₜ[K] dualElem n a) ⊗ₜ[K]
          m₃ (dualElem n k ⊗ₜ[K] dualElem n b))) ⟨m, hm⟩ =
      ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
        structCoeff m₁ i a h * structCoeff m₃ k b l * structCoeff m₂ h l m := by
  change (truncPolyDualBasis K n).coord ⟨m, hm⟩ _ = _
  rw [apply_dualElem_tmul m₁ i a, apply_dualElem_tmul m₃ k b]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    ← structCoeff_eq_repr m₂ hm, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ n))]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n))]
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · intro l _ hnot
      rw [hm₃ k b l (by simp only [Finset.mem_range] at hnot; omega), zero_mul]
  · intro h _ hnot
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [hm₁ i a h (by simp only [Finset.mem_range] at hnot; omega), zero_mul, mul_zero]

/-- Coordinate evaluation of `sweedlerTernaryLHS` on dual basis vectors. -/
theorem repr_sweedlerTernaryLHS
    (m₁ m₂ m₃ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    (hm₁ : ∀ u v w, u < w → structCoeff m₁ u v w = 0)
    (hm₃ : ∀ u v w, u < w → structCoeff m₃ u v w = 0)
    {i j k m : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hm : m < n) :
    (truncPolyDualBasis K n).repr
        (sweedlerTernaryLHS m₁ m₂ m₃
          ((dualElem n i ⊗ₜ[K] dualElem n j) ⊗ₜ[K] dualElem n k)) ⟨m, hm⟩ =
      ternarySumLHS (structCoeff m₁) (structCoeff m₃) (structCoeff m₂) i j k m := by
  rw [sweedlerTernaryLHS_tmul_repr m₁ m₂ m₃ _ _ (dualElemRepr hj), repr_sum_apply_dual,
    ternarySumLHS_def]
  simp only [dualElemRepr_index, dualElemRepr_left, dualElemRepr_right]
  exact Finset.sum_congr rfl fun _ _ ↦ repr_map_tmul_dual m₁ m₂ m₃ hm₁ hm₃ hi hk hm

/-- Coordinate evaluation of `sweedlerTernaryRHS` on dual basis vectors. -/
theorem repr_sweedlerTernaryRHS
    (m₁ m₂ m₃ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    (hm₁ : ∀ u v w, u < w → structCoeff m₁ u v w = 0)
    (hm₃ : ∀ u v w, u < w → structCoeff m₃ u v w = 0)
    {i j k m : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hm : m < n) :
    (truncPolyDualBasis K n).repr
        (sweedlerTernaryRHS m₁ m₂ m₃
          ((dualElem n i ⊗ₜ[K] dualElem n j) ⊗ₜ[K] dualElem n k)) ⟨m, hm⟩ =
      ternarySumRHS (structCoeff m₁) (structCoeff m₃) (structCoeff m₂) i j k m := by
  rw [sweedlerTernaryRHS_tmul_repr m₁ m₂ m₃ _ _ (dualElemRepr hk), repr_sum_apply_dual,
    ternarySumRHS_def]
  simp only [dualElemRepr_index, dualElemRepr_left, dualElemRepr_right]
  refine Finset.sum_bij (fun cd _ ↦ (cd.2, cd.1)) ?_ ?_ ?_ ?_
  · intro cd hcd; simp only [Finset.mem_antidiagonal] at hcd ⊢; omega
  · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro cd hcd
    exact ⟨(cd.2, cd.1), Finset.mem_antidiagonal.mpr (by
      have := Finset.mem_antidiagonal.mp hcd; omega), rfl⟩
  · intro _ _; exact repr_map_tmul_dual m₁ m₂ m₃ hm₁ hm₃ hi hj hm

private lemma sweedlerTernary_eq_iff_ternarySum
    (m₁ m₂ m₃ m₁' m₂' m₃' : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    (hm₁ : ∀ u v w, u < w → structCoeff m₁ u v w = 0)
    (hm₃ : ∀ u v w, u < w → structCoeff m₃ u v w = 0)
    (hm₁' : ∀ u v w, u < w → structCoeff m₁' u v w = 0)
    (hm₃' : ∀ u v w, u < w → structCoeff m₃' u v w = 0) :
    sweedlerTernaryLHS m₁ m₂ m₃ = sweedlerTernaryRHS m₁' m₂' m₃' ↔
      ∀ i < n, ∀ j < n, ∀ k < n, ∀ m < n,
        ternarySumLHS (structCoeff m₁) (structCoeff m₃) (structCoeff m₂) i j k m =
          ternarySumRHS (structCoeff m₁') (structCoeff m₃') (structCoeff m₂') i j k m := by
  let b := truncPolyDualBasis K n; let b₃ := (b.tensorProduct b).tensorProduct b
  constructor
  · intro heq i hi j hj k hk m hm
    rw [← repr_sweedlerTernaryLHS m₁ m₂ m₃ hm₁ hm₃ hi hj hk hm,
      ← repr_sweedlerTernaryRHS m₁' m₂' m₃' hm₁' hm₃' hi hj hk hm, heq]
  · intro hall; apply b₃.ext; rintro ⟨⟨i, j⟩, k⟩; apply b.repr.injective; ext m
    have hbasis : b₃ ((i, j), k) = (dualElem n i.1 ⊗ₜ[K] dualElem n j.1) ⊗ₜ[K] dualElem n k.1 := by
      simp [b₃, b, Module.Basis.tensorProduct_apply]
    rw [hbasis, repr_sweedlerTernaryLHS m₁ m₂ m₃ hm₁ hm₃ i.2 j.2 k.2 m.2,
      repr_sweedlerTernaryRHS m₁' m₂' m₃' hm₁' hm₃' i.2 j.2 k.2 m.2]
    exact hall i.1 i.2 j.1 j.2 k.1 k.2 m.1 m.2

/-- Structure-constant formulation of the three $q$-cycle equations (1)–(3) for a regular
$q$-magma coalgebra on `TruncPolyDual K n`. -/
theorem satisfiesQCycleEqs_iff_ternarySum [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hreg : IsRegularQMagmaCoalgebra p d) :
    SatisfiesQCycleEqs p d ↔
      (∀ i < n, ∀ j < n, ∀ k < n, ∀ m < n,
        ternarySumLHS (structCoeff p.toLinearMap) (structCoeff d.toLinearMap)
            (structCoeff p.toLinearMap) i j k m =
          ternarySumRHS (structCoeff p.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff p.toLinearMap) i j k m) ∧
      (∀ i < n, ∀ j < n, ∀ k < n, ∀ m < n,
        ternarySumLHS (structCoeff p.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff d.toLinearMap) i j k m =
          ternarySumRHS (structCoeff d.toLinearMap) (structCoeff d.toLinearMap)
            (structCoeff p.toLinearMap) i j k m) ∧
      (∀ i < n, ∀ j < n, ∀ k < n, ∀ m < n,
        ternarySumLHS (structCoeff d.toLinearMap) (structCoeff d.toLinearMap)
            (structCoeff d.toLinearMap) i j k m =
          ternarySumRHS (structCoeff d.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff d.toLinearMap) i j k m) := by
  have hp : ∀ u v w, u < w → structCoeff p.toLinearMap u v w = 0 :=
    fun _ _ _ h ↦ structCoeff_eq_zero_of_lt_left hn hreg h
  have hd : ∀ u v w, u < w → structCoeff d.toLinearMap u v w = 0 :=
    fun _ _ _ h ↦ structCoeff_eq_zero_of_lt_right hn hreg h
  rw [satisfiesQCycleEqs_iff,
    sweedlerTernary_eq_iff_ternarySum _ _ _ _ _ _ hp hd hp hp,
    sweedlerTernary_eq_iff_ternarySum _ _ _ _ _ _ hp hp hd hd,
    sweedlerTernary_eq_iff_ternarySum _ _ _ _ _ _ hd hd hd hp]

end TernarySums

/-! ### 2. Reduction to `m = 1` (Proposition 2.1) -/

section ReductionToOne

variable {K : Type*} [Field K] {n : ℕ}

private lemma sum_range_antidiagonal_eq_prod {α : Type*} [AddCommMonoid α]
    {i i₁ i₂ : ℕ} (hi : i₁ + i₂ = i) (f : ℕ → ℕ → α)
    (hf : ∀ h₁ h₂, i₁ < h₁ ∨ i₂ < h₂ → f h₁ h₂ = 0) :
    ∑ h ∈ Finset.range (i + 1), ∑ hh ∈ Finset.antidiagonal h, f hh.1 hh.2 =
      ∑ h₁ ∈ Finset.range (i₁ + 1), ∑ h₂ ∈ Finset.range (i₂ + 1), f h₁ h₂ := by
  let S := (Finset.range (i + 1) ×ˢ Finset.range (i + 1)).filter fun p ↦ p.1 + p.2 ≤ i
  have h1 : ∑ h ∈ Finset.range (i + 1), ∑ hh ∈ Finset.antidiagonal h, f hh.1 hh.2 =
      ∑ p ∈ S, f p.1 p.2 := by
    rw [Finset.sum_sigma']; refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
      have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
      exact Sigma.ext (by omega) (heq_of_eq hxy)
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · intro _ _; rfl
  rw [h1, ← Finset.sum_product']; symm; refine Finset.sum_subset ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro p _ hnot
    simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hnot
    by_cases hlt : p.1 < i₁ + 1
    · exact hf p.1 p.2 (Or.inr (by have := hnot hlt; omega))
    · exact hf p.1 p.2 (Or.inl (by omega))

private lemma sum_antidiagonal_four_swap {α : Type*} [AddCommMonoid α] (j : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → α) :
    ∑ ab ∈ Finset.antidiagonal j, ∑ aa ∈ Finset.antidiagonal ab.1,
        ∑ bb ∈ Finset.antidiagonal ab.2, f aa.1 aa.2 bb.1 bb.2 =
      ∑ jj ∈ Finset.antidiagonal j, ∑ ab₁ ∈ Finset.antidiagonal jj.1,
        ∑ ab₂ ∈ Finset.antidiagonal jj.2, f ab₁.1 ab₂.1 ab₁.2 ab₂.2 := by
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun ⟨_, aa, bb⟩ _ ↦ ⟨(aa.1 + bb.1, aa.2 + bb.2), (aa.1, bb.1), (aa.2, bb.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨ab, aa, bb⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial, trivial⟩
  · rintro ⟨ab, aa, bb⟩ hx ⟨ab', aa', bb'⟩ hy hxy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
    rcases hx with ⟨_, ha1, ha2⟩; rcases hy with ⟨_, hb1, hb2⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hxy
    rcases hxy with ⟨_, ⟨h1, h2⟩, h3, h4⟩
    have hab : ab = ab' := Prod.ext (by omega) (by omega)
    exact Sigma.ext hab
      (heq_of_eq (Sigma.ext (Prod.ext h1 h3) (heq_of_eq (Prod.ext h2 h4))))
  · rintro ⟨jj, ab₁, ab₂⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    refine ⟨⟨(ab₁.1 + ab₂.1, ab₁.2 + ab₂.2), (ab₁.1, ab₂.1), (ab₁.2, ab₂.2)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]; exact ⟨by omega, trivial, trivial⟩
    · exact Sigma.ext (Prod.ext hy.2.1 hy.2.2) (heq_of_eq rfl)
  · rintro ⟨_, _, _⟩ _; rfl

private lemma sum_comm_3_1 {α β γ δ M : Type*} [AddCommMonoid M]
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (t : Finset δ) (g : α → β → γ → δ → M) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ t, g a b c d) =
      ∑ d ∈ t, ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, g a b c d := by
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma sum_comm_3_2 {α β γ δ ε M : Type*} [AddCommMonoid M]
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (t₁ : Finset δ) (t₂ : Finset ε)
    (f : α → β → γ → δ → ε → M) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ t₁, ∑ e ∈ t₂, f a b c d e) =
      ∑ d ∈ t₁, ∑ e ∈ t₂, ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, f a b c d e := by
  rw [sum_comm_3_1]; exact Finset.sum_congr rfl fun _ _ ↦ sum_comm_3_1 s₁ s₂ s₃ t₂ _

/-- Comultiplicative factorization of `ternarySumLHS` in the output degree `r + s`. -/
theorem ternarySumLHS_add
    (m₁ m₂ m₃ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hm₁ : ∀ u v w, u < w → structCoeff m₁.toLinearMap u v w = 0)
    (hm₃ : ∀ u v w, u < w → structCoeff m₃.toLinearMap u v w = 0)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (r s : ℕ) :
    ternarySumLHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
        (structCoeff m₂.toLinearMap) i j k (r + s) =
      ∑ ii ∈ Finset.antidiagonal i, ∑ jj ∈ Finset.antidiagonal j, ∑ kk ∈ Finset.antidiagonal k,
        ternarySumLHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
          (structCoeff m₂.toLinearMap) ii.1 jj.1 kk.1 r *
        ternarySumLHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
          (structCoeff m₂.toLinearMap) ii.2 jj.2 kk.2 s := by
  set A := structCoeff m₁.toLinearMap; set B := structCoeff m₃.toLinearMap
  set C := structCoeff m₂.toLinearMap; rw [ternarySumLHS_def]
  let F (i₁ a₁ k₁ b₁ h₁ l₁ i₂ a₂ k₂ b₂ h₂ l₂ : ℕ) : K :=
    (A i₁ a₁ h₁ * B k₁ b₁ l₁ * C h₁ l₁ r) * (A i₂ a₂ h₂ * B k₂ b₂ l₂ * C h₂ l₂ s)
  have h1 : ∀ ab ∈ Finset.antidiagonal j, ∀ h ∈ Finset.range (i + 1), ∀ l ∈ Finset.range (k + 1),
      A i ab.1 h * B k ab.2 l * C h l (r + s) =
        ∑ ii ∈ Finset.antidiagonal i, ∑ kk ∈ Finset.antidiagonal k,
          ∑ hh ∈ Finset.antidiagonal h, ∑ ll ∈ Finset.antidiagonal l,
            ∑ aa ∈ Finset.antidiagonal ab.1, ∑ bb ∈ Finset.antidiagonal ab.2,
              F ii.1 aa.1 kk.1 bb.1 hh.1 ll.1 ii.2 aa.2 kk.2 bb.2 hh.2 ll.2 := by
    intro ab hab h hhmem l hlmem
    have hab' := Finset.mem_antidiagonal.mp hab
    have hhlt : h < n := by have := Finset.mem_range.mp hhmem; omega
    have hllt : l < n := by have := Finset.mem_range.mp hlmem; omega
    rw [show C h l (r + s) = ∑ hh ∈ Finset.antidiagonal h, ∑ ll ∈ Finset.antidiagonal l,
        C hh.1 ll.1 r * C hh.2 ll.2 s from structCoeff_add_eq m₂ hhlt hllt r s]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ hh ∈ Finset.antidiagonal h, ∀ ll ∈ Finset.antidiagonal l,
        A i ab.1 h * B k ab.2 l * (C hh.1 ll.1 r * C hh.2 ll.2 s) =
          ∑ ii ∈ Finset.antidiagonal i, ∑ kk ∈ Finset.antidiagonal k,
            ∑ aa ∈ Finset.antidiagonal ab.1, ∑ bb ∈ Finset.antidiagonal ab.2,
              F ii.1 aa.1 kk.1 bb.1 hh.1 ll.1 ii.2 aa.2 kk.2 bb.2 hh.2 ll.2 := by
      intro hh hhh ll hll
      have hA : A i ab.1 h = ∑ ii ∈ Finset.antidiagonal i, ∑ aa ∈ Finset.antidiagonal ab.1,
          A ii.1 aa.1 hh.1 * A ii.2 aa.2 hh.2 := by
        rw [← Finset.mem_antidiagonal.mp hhh]; exact structCoeff_add_eq m₁ hi (by omega) hh.1 hh.2
      have hB : B k ab.2 l = ∑ kk ∈ Finset.antidiagonal k, ∑ bb ∈ Finset.antidiagonal ab.2,
          B kk.1 bb.1 ll.1 * B kk.2 bb.2 ll.2 := by
        rw [← Finset.mem_antidiagonal.mp hll]; exact structCoeff_add_eq m₃ hk (by omega) ll.1 ll.2
      rw [hA, hB]; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by dsimp only [F]; ring
    rw [Finset.sum_congr rfl fun hh hhh ↦ Finset.sum_congr rfl fun ll hll ↦ hterm hh hhh ll hll]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext ll; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext ll; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun h hh ↦
    Finset.sum_congr rfl fun l hl ↦ h1 ab hab h hh l hl, sum_comm_3_2]
  conv_rhs => arg 2; ext ii; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ii hii ↦ Finset.sum_congr rfl fun kk hkk ↦ ?_
  have hii' := Finset.mem_antidiagonal.mp hii; have hkk' := Finset.mem_antidiagonal.mp hkk
  have hinner : ∀ ab ∈ Finset.antidiagonal j,
      (∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
        ∑ hh ∈ Finset.antidiagonal h, ∑ ll ∈ Finset.antidiagonal l,
          ∑ aa ∈ Finset.antidiagonal ab.1, ∑ bb ∈ Finset.antidiagonal ab.2,
            F ii.1 aa.1 kk.1 bb.1 hh.1 ll.1 ii.2 aa.2 kk.2 bb.2 hh.2 ll.2) =
      ∑ aa ∈ Finset.antidiagonal ab.1, ∑ bb ∈ Finset.antidiagonal ab.2,
        (∑ h₁ ∈ Finset.range (ii.1 + 1), ∑ l₁ ∈ Finset.range (kk.1 + 1),
          A ii.1 aa.1 h₁ * B kk.1 bb.1 l₁ * C h₁ l₁ r) *
        (∑ h₂ ∈ Finset.range (ii.2 + 1), ∑ l₂ ∈ Finset.range (kk.2 + 1),
          A ii.2 aa.2 h₂ * B kk.2 bb.2 l₂ * C h₂ l₂ s) := by
    intro ab _; conv_lhs => arg 2; ext h; rw [Finset.sum_comm]
    rw [sum_range_antidiagonal_eq_prod hii' (fun h₁ h₂ ↦
      ∑ l ∈ Finset.range (k + 1), ∑ ll ∈ Finset.antidiagonal l,
        ∑ aa ∈ Finset.antidiagonal ab.1, ∑ bb ∈ Finset.antidiagonal ab.2,
          F ii.1 aa.1 kk.1 bb.1 h₁ ll.1 ii.2 aa.2 kk.2 bb.2 h₂ ll.2)]
    · refine (Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦
        sum_range_antidiagonal_eq_prod hkk' (fun l₁ l₂ ↦
          ∑ aa ∈ Finset.antidiagonal ab.1, ∑ bb ∈ Finset.antidiagonal ab.2,
            F ii.1 aa.1 kk.1 bb.1 h₁ l₁ ii.2 aa.2 kk.2 bb.2 h₂ l₂) ?_).trans ?_
      · intro l₁ l₂ hl; refine Finset.sum_eq_zero fun aa _ ↦ Finset.sum_eq_zero fun bb _ ↦ ?_
        rcases hl with hl | hl
        · simp only [F, hm₃ kk.1 bb.1 l₁ hl, mul_zero, zero_mul]
        · simp only [F, hm₃ kk.2 bb.2 l₂ hl, mul_zero, zero_mul]
      · conv_lhs => arg 2; ext h₁; rw [sum_comm_3_2]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun aa _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun bb _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · intro h₁ h₂ hh
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun ll _ ↦
        Finset.sum_eq_zero fun aa _ ↦ Finset.sum_eq_zero fun bb _ ↦ ?_
      rcases hh with hh | hh
      · simp only [F, hm₁ ii.1 aa.1 h₁ hh, zero_mul]
      · simp only [F, hm₁ ii.2 aa.2 h₂ hh, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner,
    sum_antidiagonal_four_swap j fun a₁ a₂ b₁ b₂ ↦
      (∑ h₁ ∈ Finset.range (ii.1 + 1), ∑ l₁ ∈ Finset.range (kk.1 + 1),
        A ii.1 a₁ h₁ * B kk.1 b₁ l₁ * C h₁ l₁ r) *
      (∑ h₂ ∈ Finset.range (ii.2 + 1), ∑ l₂ ∈ Finset.range (kk.2 + 1),
        A ii.2 a₂ h₂ * B kk.2 b₂ l₂ * C h₂ l₂ s)]
  refine Finset.sum_congr rfl fun jj _ ↦ ?_
  rw [ternarySumLHS_def, ternarySumLHS_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Comultiplicative factorization of `ternarySumRHS` in the output degree `r + s`. -/
theorem ternarySumRHS_add
    (m₁ m₂ m₃ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hm₁ : ∀ u v w, u < w → structCoeff m₁.toLinearMap u v w = 0)
    (hm₃ : ∀ u v w, u < w → structCoeff m₃.toLinearMap u v w = 0)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (r s : ℕ) :
    ternarySumRHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
        (structCoeff m₂.toLinearMap) i j k (r + s) =
      ∑ ii ∈ Finset.antidiagonal i, ∑ jj ∈ Finset.antidiagonal j, ∑ kk ∈ Finset.antidiagonal k,
        ternarySumRHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
          (structCoeff m₂.toLinearMap) ii.1 jj.1 kk.1 r *
        ternarySumRHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
          (structCoeff m₂.toLinearMap) ii.2 jj.2 kk.2 s := by
  simp_rw [ternarySumRHS_eq_ternarySumLHS]
  rw [ternarySumLHS_add m₁ m₂ m₃ hm₁ hm₃ hi hk hj r s]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- At output degree `m = 0`, `ternarySumLHS` equals `δ_{0, i+j+k}` for any coalgebra morphisms. -/
theorem ternarySumLHS_zero
    (m₁ m₂ m₃ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 1 ≤ n) (i j k : ℕ) :
    ternarySumLHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
        (structCoeff m₂.toLinearMap) i j k 0 = if i + j + k = 0 then 1 else 0 := by
  rw [ternarySumLHS_def]
  have hterm : ∀ ab ∈ Finset.antidiagonal j,
      (∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
        structCoeff m₁.toLinearMap i ab.1 h * structCoeff m₃.toLinearMap k ab.2 l *
          structCoeff m₂.toLinearMap h l 0) = if i + ab.1 = 0 ∧ k + ab.2 = 0 then 1 else 0 := by
    intro ab _; rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · rw [structCoeff_zero_eq_of_pos m₁ hn, structCoeff_zero_eq_of_pos m₃ hn,
          structCoeff_zero_eq_of_pos m₂ hn]; split_ifs <;> simp_all
      · intro l _ hl; rw [structCoeff_zero_eq_of_pos m₂ hn,
          ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hl, mul_zero]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hm
    · intro h _ hh; exact Finset.sum_eq_zero fun l _ ↦ by
        rw [structCoeff_zero_eq_of_pos m₂ hn,
          ite_eq_right_iff.mpr fun h' ↦ absurd (by omega) hh, mul_zero]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) hm
  rw [Finset.sum_congr rfl hterm]
  by_cases h0 : i + j + k = 0
  · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have := Finset.mem_antidiagonal.mp hab
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) h0

/-- At output degree `m = 0`, `ternarySumRHS` equals `δ_{0, i+j+k}` for any coalgebra morphisms. -/
theorem ternarySumRHS_zero
    (m₁ m₂ m₃ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 1 ≤ n) (i j k : ℕ) :
    ternarySumRHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
        (structCoeff m₂.toLinearMap) i j k 0 = if i + j + k = 0 then 1 else 0 := by
  rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_zero m₁ m₂ m₃ hn i k j,
    show i + k + j = i + j + k by omega]

/-- General inductive reduction from arbitrary output degree `m` to `m = 1` (Proposition 2.1). -/
theorem ternarySum_eq_of_eq_one
    (m₁ m₂ m₃ m₁' m₂' m₃' : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 1 ≤ n)
    (hm₁ : ∀ u v w, u < w → structCoeff m₁.toLinearMap u v w = 0)
    (hm₃ : ∀ u v w, u < w → structCoeff m₃.toLinearMap u v w = 0)
    (hm₁' : ∀ u v w, u < w → structCoeff m₁'.toLinearMap u v w = 0)
    (hm₃' : ∀ u v w, u < w → structCoeff m₃'.toLinearMap u v w = 0)
    (h1 : ∀ i < n, ∀ j < n, ∀ k < n,
      ternarySumLHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
          (structCoeff m₂.toLinearMap) i j k 1 =
        ternarySumRHS (structCoeff m₁'.toLinearMap) (structCoeff m₃'.toLinearMap)
          (structCoeff m₂'.toLinearMap) i j k 1) :
    ∀ m, ∀ i < n, ∀ j < n, ∀ k < n,
      ternarySumLHS (structCoeff m₁.toLinearMap) (structCoeff m₃.toLinearMap)
          (structCoeff m₂.toLinearMap) i j k m =
        ternarySumRHS (structCoeff m₁'.toLinearMap) (structCoeff m₃'.toLinearMap)
          (structCoeff m₂'.toLinearMap) i j k m := by
  intro m; induction m with
  | zero =>
    intro i _ j _ k _
    rw [ternarySumLHS_zero m₁ m₂ m₃ hn, ternarySumRHS_zero m₁' m₂' m₃' hn]
  | succ m ihm =>
    intro i hi j hj k hk
    rw [ternarySumLHS_add m₁ m₂ m₃ hm₁ hm₃ hi hj hk m 1,
      ternarySumRHS_add m₁' m₂' m₃' hm₁' hm₃' hi hj hk m 1]
    refine Finset.sum_congr rfl fun ii hii ↦ Finset.sum_congr rfl fun jj hjj ↦
      Finset.sum_congr rfl fun kk hkk ↦ ?_
    have := Finset.mem_antidiagonal.mp hii; have := Finset.mem_antidiagonal.mp hjj
    have := Finset.mem_antidiagonal.mp hkk
    rw [ihm ii.1 (by omega) jj.1 (by omega) kk.1 (by omega),
      h1 ii.2 (by omega) jj.2 (by omega) kk.2 (by omega)]

/-- Proposition 2.1 (``): a regular $q$-magma coalgebra
$(C, \mathfrak{p}, \mathfrak{d})$ is a $q$-cycle coalgebra iff the three $m = 1$
structure-constant identities (4)–(6) hold for all $i, j, k < n$. -/
theorem isQCycleCoalgebra_iff_structCoeff_one [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hreg : IsRegularQMagmaCoalgebra p d) :
    IsQCycleCoalgebra p d ↔
      (∀ i < n, ∀ j < n, ∀ k < n,
        ternarySumLHS (structCoeff p.toLinearMap) (structCoeff d.toLinearMap)
            (structCoeff p.toLinearMap) i j k 1 =
          ternarySumRHS (structCoeff p.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff p.toLinearMap) i j k 1) ∧
      (∀ i < n, ∀ j < n, ∀ k < n,
        ternarySumLHS (structCoeff p.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff d.toLinearMap) i j k 1 =
          ternarySumRHS (structCoeff d.toLinearMap) (structCoeff d.toLinearMap)
            (structCoeff p.toLinearMap) i j k 1) ∧
      (∀ i < n, ∀ j < n, ∀ k < n,
        ternarySumLHS (structCoeff d.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff d.toLinearMap) i j k 1 =
          ternarySumRHS (structCoeff d.toLinearMap) (structCoeff d.toLinearMap)
            (structCoeff d.toLinearMap) i j k 1) := by
  have hp : ∀ u v w, u < w → structCoeff p.toLinearMap u v w = 0 :=
    fun _ _ _ h ↦ structCoeff_eq_zero_of_lt_left hn hreg h
  have hd : ∀ u v w, u < w → structCoeff d.toLinearMap u v w = 0 :=
    fun _ _ _ h ↦ structCoeff_eq_zero_of_lt_right hn hreg h
  rw [isQCycleCoalgebra_iff, and_iff_right hreg, satisfiesQCycleEqs_iff_ternarySum hn hreg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi j hj k hk ↦ h1 i hi j hj k hk 1 (by omega),
      fun i hi j hj k hk ↦ h2 i hi j hj k hk 1 (by omega), fun i hi j hj k hk ↦ ?_⟩
    simpa only [ternarySumRHS_eq_ternarySumLHS] using (h3 i hi k hk j hj 1 (by omega)).symm
  · rintro ⟨h1, h2, h3⟩
    have h3' : ∀ i < n, ∀ j < n, ∀ k < n,
        ternarySumLHS (structCoeff d.toLinearMap) (structCoeff d.toLinearMap)
            (structCoeff d.toLinearMap) i j k 1 =
          ternarySumRHS (structCoeff d.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff d.toLinearMap) i j k 1 := fun i hi j hj k hk ↦ by
      simpa only [ternarySumRHS_eq_ternarySumLHS] using (h3 i hi k hk j hj).symm
    exact ⟨fun i hi j hj k hk m _ ↦
        ternarySum_eq_of_eq_one p p d p p p (by omega) hp hd hp hp h1 m i hi j hj k hk,
      fun i hi j hj k hk m _ ↦
        ternarySum_eq_of_eq_one p d p d p d (by omega) hp hp hd hd h2 m i hi j hj k hk,
      fun i hi j hj k hk m _ ↦
        ternarySum_eq_of_eq_one d d d d d p (by omega) hd hd hd hp h3' m i hi j hj k hk⟩

/-- Specialization of Proposition 2.1 to cycle coalgebras ($\mathfrak{p} = \mathfrak{d}$):
for $\mathfrak{p}_{10}^1 \ne 0$, $(C, \mathfrak{p})$ is a cycle coalgebra iff the single $m = 1$
equation holds for all $i, j, k < n$. -/
theorem isCycleCoalgebra_iff_structCoeff_one [CharZero K]
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hp : structCoeff p.toLinearMap 1 0 1 ≠ 0) :
    IsCycleCoalgebra p ↔
      ∀ i < n, ∀ j < n, ∀ k < n,
        ternarySumLHS (structCoeff p.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff p.toLinearMap) i j k 1 =
          ternarySumRHS (structCoeff p.toLinearMap) (structCoeff p.toLinearMap)
            (structCoeff p.toLinearMap) i j k 1 := by
  have hreg : IsRegularQMagmaCoalgebra p p :=
    (isRegularQMagmaCoalgebra_iff_structCoeff p p hn).mpr ⟨hp, hp⟩
  rw [isCycleCoalgebra_iff_isQCycleCoalgebra, isQCycleCoalgebra_iff_structCoeff_one hn hreg]
  tauto

end ReductionToOne

/-! ### 3. Low-Degree Consequences (Propositions 2.2, 2.3 and Remark 2.4) -/

section LowDegreeResults

variable {K : Type*} [Field K] {n : ℕ}

private lemma ternarySumLHS_one_one_zero {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h20 : ∀ u v, c₂ u v 0 = if u + v = 0 then 1 else 0)
    (h3lt : ∀ u v w, u < w → c₃ u v w = 0) :
    ternarySumLHS c₁ c₂ c₃ 1 1 0 1 = c₁ 1 1 1 * c₃ 1 0 1 := by
  rw [ternarySumLHS_def, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h20 0 1, h20 0 0, h3lt 0 0 1 Nat.zero_lt_one]; simp

private lemma ternarySumLHS_one_zero_one {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h10 : ∀ u v, c₁ u v 0 = if u + v = 0 then 1 else 0)
    (h20 : ∀ u v, c₂ u v 0 = if u + v = 0 then 1 else 0) :
    ternarySumLHS c₁ c₂ c₃ 1 0 1 1 = c₁ 1 0 1 * c₂ 1 0 1 * c₃ 1 1 1 := by
  rw [ternarySumLHS_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h10 1 0, h20 1 0]; simp

private lemma ternarySumLHS_one_one_one {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h10 : ∀ u v, c₁ u v 0 = if u + v = 0 then 1 else 0)
    (h20 : ∀ u v, c₂ u v 0 = if u + v = 0 then 1 else 0) :
    ternarySumLHS c₁ c₂ c₃ 1 1 1 1 =
      (c₁ 1 0 1 * c₂ 1 1 1 + c₁ 1 1 1 * c₂ 1 0 1) * c₃ 1 1 1 := by
  rw [ternarySumLHS_def, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h10 1 0, h10 1 1, h20 1 1, h20 1 0]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, zero_mul, mul_zero,
    zero_add, add_zero]
  ring

/-- Proposition 2.2 (``): every regular $q$-cycle coalgebra on
`TruncPolyDual K n` ($n \ge 2$, $\mathrm{char}\,K = 0$) satisfies either
$\mathfrak{d}_{10}^1 = \mathfrak{p}_{10}^1 = 1$ or
$\mathfrak{d}_{11}^1 = \mathfrak{p}_{11}^1 = 0$. -/
theorem structCoeff_one_zero_eq_one_or_one_one_eq_zero [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) :
    (structCoeff d.toLinearMap 1 0 1 = 1 ∧ structCoeff p.toLinearMap 1 0 1 = 1) ∨
      (structCoeff d.toLinearMap 1 1 1 = 0 ∧ structCoeff p.toLinearMap 1 1 1 = 0) := by
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, hd0, hp10, hd10, _, _, hplt, hdlt⟩ := regularQMagma_summary hn hreg
  obtain ⟨heq1, _, heq3⟩ := (isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq
  have h1 : structCoeff p.toLinearMap 1 1 1 =
      structCoeff p.toLinearMap 1 0 1 * structCoeff p.toLinearMap 1 1 1 := by
    have h := heq1 1 (by omega) 1 (by omega) 0 (by omega)
    rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_one_one_zero hd0 hplt,
      ternarySumLHS_one_zero_one hp0 hp0] at h
    exact mul_right_cancel₀ hp10 (by linear_combination h)
  have h2 : structCoeff d.toLinearMap 1 1 1 =
      structCoeff d.toLinearMap 1 0 1 * structCoeff d.toLinearMap 1 1 1 := by
    have h := heq3 1 (by omega) 1 (by omega) 0 (by omega)
    rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_one_one_zero hp0 hdlt,
      ternarySumLHS_one_zero_one hd0 hd0] at h
    exact mul_right_cancel₀ hd10 (by linear_combination h)
  have h3 : structCoeff p.toLinearMap 1 1 1 =
      structCoeff d.toLinearMap 1 0 1 * structCoeff p.toLinearMap 1 1 1 := by
    have h := heq1 1 (by omega) 0 (by omega) 1 (by omega)
    rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_one_zero_one hp0 hd0,
      ternarySumLHS_one_one_zero hp0 hplt] at h
    exact mul_right_cancel₀ hp10 (by linear_combination -h)
  have h4 : structCoeff d.toLinearMap 1 1 1 =
      structCoeff p.toLinearMap 1 0 1 * structCoeff d.toLinearMap 1 1 1 := by
    have h := heq3 1 (by omega) 0 (by omega) 1 (by omega)
    rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_one_zero_one hd0 hp0,
      ternarySumLHS_one_one_zero hd0 hdlt] at h
    exact mul_right_cancel₀ hd10 (by linear_combination -h)
  by_cases hp11 : structCoeff p.toLinearMap 1 1 1 = 0
  · by_cases hd11 : structCoeff d.toLinearMap 1 1 1 = 0
    · exact Or.inr ⟨hd11, hp11⟩
    · exact Or.inl ⟨mul_right_cancel₀ hd11 (by rw [one_mul]; exact h2.symm),
        mul_right_cancel₀ hd11 (by rw [one_mul]; exact h4.symm)⟩
  · exact Or.inl ⟨mul_right_cancel₀ hp11 (by rw [one_mul]; exact h3.symm),
      mul_right_cancel₀ hp11 (by rw [one_mul]; exact h1.symm)⟩

/-- Proposition 2.3 (``): every regular $q$-cycle coalgebra on
`TruncPolyDual K n` ($n \ge 2$, $\mathrm{char}\,K = 0$) satisfies
$\mathfrak{p}_{11}^1 = \mathfrak{d}_{11}^1$. -/
theorem structCoeff_one_one_one_eq [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) :
    structCoeff p.toLinearMap 1 1 1 = structCoeff d.toLinearMap 1 1 1 := by
  rcases structCoeff_one_zero_eq_one_or_one_one_eq_zero hn hq with ⟨hd10, hp10⟩ | ⟨hd11, hp11⟩
  · obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
    obtain ⟨hp0, hd0, _, _, _, _, _, _⟩ := regularQMagma_summary hn hreg
    obtain ⟨heq1, _, heq3⟩ := (isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq
    have h1 := heq1 1 (by omega) 1 (by omega) 1 (by omega)
    rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_one_one_one hp0 hd0,
      ternarySumLHS_one_one_one hp0 hp0, hp10, hd10] at h1
    have h3 := heq3 1 (by omega) 1 (by omega) 1 (by omega)
    rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_one_one_one hd0 hp0,
      ternarySumLHS_one_one_one hd0 hd0, hp10, hd10] at h3
    have hsq : (structCoeff p.toLinearMap 1 1 1 - structCoeff d.toLinearMap 1 1 1) ^ 2 = 0 := by
      linear_combination -h1 - h3
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rw [hp11, hd11]

private lemma ternarySumLHS_diag_zero_right {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h20 : ∀ u v, c₂ u v 0 = if u + v = 0 then 1 else 0)
    (h3lt : ∀ u v w, u < w → c₃ u v w = 0) (i j : ℕ) :
    ternarySumLHS c₁ c₂ c₃ i j 0 i = c₁ i j i * c₃ i 0 i := by
  rw [ternarySumLHS_def, Finset.sum_eq_single (j, 0)]
  · rw [Finset.sum_eq_single i]
    · simp [h20 0 0]
    · intro h hh _; simp [h3lt h 0 i (by have := Finset.mem_range.mp hh; omega)]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hm
  · intro ab hab hne
    have := Finset.mem_antidiagonal.mp hab
    have hb0 : ab.2 ≠ 0 := fun h ↦ hne (Prod.ext (by omega) h)
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    rw [h20 0 ab.2, ite_eq_right_iff.mpr fun h0 ↦ absurd (by omega) hb0, mul_zero, zero_mul]
  · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (add_zero j)) hm

private lemma ternarySumLHS_diag_zero_mid {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h3lt : ∀ u v w, u < w → c₃ u v w = 0) (i j : ℕ) :
    ternarySumLHS c₁ c₂ c₃ i 0 j i =
      c₁ i 0 i * ∑ l ∈ Finset.range (j + 1), c₂ j 0 l * c₃ i l i := by
  rw [ternarySumLHS_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Finset.sum_eq_single i, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro h hh _
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [h3lt h l i (by have := Finset.mem_range.mp hh; omega), mul_zero]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hm

/-- Remark 2.4 (`\eqref{desarrollo para p0jk}`, left operation):
$\sum_{l=0}^j \mathfrak{p}_{j0}^l \mathfrak{p}_{il}^i = \mathfrak{p}_{ij}^i$ for $i, j < n$. -/
theorem sum_structCoeff_zero_mul_diag_left [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ l ∈ Finset.range (j + 1),
        structCoeff p.toLinearMap j 0 l * structCoeff p.toLinearMap i l i =
      structCoeff p.toLinearMap i j i := by
  obtain ⟨hreg, hcyc⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨_, hd0, hp10, _, hpdiag, _, hplt, _⟩ := regularQMagma_summary hn hreg
  have h1 := ((satisfiesQCycleEqs_iff_ternarySum hn hreg).mp hcyc).1 i hi j hj 0 (by omega) i hi
  rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_diag_zero_right hd0 hplt i j,
    ternarySumLHS_diag_zero_mid hplt i j] at h1
  have hne : structCoeff p.toLinearMap i 0 i ≠ 0 := by rw [hpdiag i hi]; exact pow_ne_zero i hp10
  exact mul_left_cancel₀ hne (by linear_combination -h1)

/-- Remark 2.4 (`\eqref{desarrollo para p0jk}`, right operation):
$\sum_{l=0}^j \mathfrak{d}_{j0}^l \mathfrak{d}_{il}^i = \mathfrak{d}_{ij}^i$ for $i, j < n$. -/
theorem sum_structCoeff_zero_mul_diag_right [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ l ∈ Finset.range (j + 1),
        structCoeff d.toLinearMap j 0 l * structCoeff d.toLinearMap i l i =
      structCoeff d.toLinearMap i j i := by
  obtain ⟨hreg, hcyc⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, _, _, hd10, _, hddiag, _, hdlt⟩ := regularQMagma_summary hn hreg
  have h3 := ((satisfiesQCycleEqs_iff_ternarySum hn hreg).mp hcyc).2.2 i hi 0 (by omega) j hj i hi
  rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_diag_zero_mid hdlt i j,
    ternarySumLHS_diag_zero_right hp0 hdlt i j] at h3
  have hne : structCoeff d.toLinearMap i 0 i ≠ 0 := by rw [hddiag i hi]; exact pow_ne_zero i hd10
  exact mul_left_cancel₀ hne (by linear_combination h3)

end LowDegreeResults

/-! ### 4. Scaling Coalgebra Automorphisms and Equivalences (Remark 2.5) -/

section ScalingEquivalences

variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def scaleLinearMap (n : ℕ) (u : Kˣ) :
    TruncPolyDual K n →ₗ[K] TruncPolyDual K n :=
  (truncPolyDualBasis K n).constr K fun i ↦ (u : K) ^ i.1 • dualElem n i.1

private lemma scaleLinearMap_dualElem (n : ℕ) (u : Kˣ) (i : ℕ) :
    scaleLinearMap n u (dualElem n i) = (u : K) ^ i • dualElem n i := by
  by_cases hi : i < n
  · rw [dualElem_of_lt hi, scaleLinearMap, Module.Basis.constr_basis, dualElem_of_lt hi]
  · rw [dualElem_of_ge (Nat.le_of_not_lt hi), map_zero, smul_zero]

private lemma scaleLinearMap_comp_inv (n : ℕ) (u : Kˣ) :
    scaleLinearMap n u ∘ₗ scaleLinearMap n u⁻¹ = LinearMap.id := by
  apply (truncPolyDualBasis K n).ext; intro i
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← dualElem_of_lt i.2, scaleLinearMap_dualElem,
    map_smul, scaleLinearMap_dualElem, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

private noncomputable def scaleLinearEquiv (n : ℕ) (u : Kˣ) :
    TruncPolyDual K n ≃ₗ[K] TruncPolyDual K n :=
  LinearEquiv.ofLinearMap (scaleLinearMap n u) (scaleLinearMap n u⁻¹)
    (scaleLinearMap_comp_inv n u)
    (by simpa only [inv_inv] using scaleLinearMap_comp_inv n u⁻¹)

/-- Remark 2.5: the coalgebra automorphism $f_\lambda(x_i) = \lambda^i x_i$ on
`TruncPolyDual K n` for $\lambda \in K^\times$. -/
noncomputable def scaleCoalgEquiv (n : ℕ) (u : Kˣ) :
    TruncPolyDual K n ≃ₗc[K] TruncPolyDual K n :=
  { scaleLinearEquiv n u with
    counit_comp := by
      apply (truncPolyDualBasis K n).ext; intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, scaleLinearEquiv,
        LinearEquiv.coe_ofLinearMap, ← dualElem_of_lt i.2, scaleLinearMap_dualElem, map_smul,
        counit_dualElem i.2, smul_eq_mul]
      split_ifs with h0 <;> simp [h0]
    map_comp_comul := by
      apply (truncPolyDualBasis K n).ext; intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, scaleLinearEquiv,
        LinearEquiv.coe_ofLinearMap, ← dualElem_of_lt i.2, scaleLinearMap_dualElem, map_smul,
        comul_dualElem i.2, map_sum, TensorProduct.map_tmul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm, ← pow_add,
        Finset.mem_antidiagonal.mp hab] }

@[simp, grind =] theorem scaleCoalgEquiv_dualElem (n : ℕ) (u : Kˣ) (i : ℕ) :
    scaleCoalgEquiv n u (dualElem n i) = (u : K) ^ i • dualElem n i :=
  scaleLinearMap_dualElem n u i

@[simp] theorem scaleCoalgEquiv_symm (n : ℕ) (u : Kˣ) :
    (scaleCoalgEquiv n u).symm = scaleCoalgEquiv n u⁻¹ := by ext a; rfl

theorem repr_scaleCoalgEquiv (n : ℕ) (u : Kˣ) (a : TruncPolyDual K n) (k : Fin n) :
    (truncPolyDualBasis K n).repr (scaleCoalgEquiv n u a) k =
      (u : K) ^ k.1 * (truncPolyDualBasis K n).repr a k := by
  let b := truncPolyDualBasis K n; conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, repr_sum_apply_dual, Finset.sum_eq_single k]
  · rw [map_smul, ← dualElem_of_lt k.2, scaleCoalgEquiv_dualElem, map_smul, map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, repr_dualElem]
    simp [b, smul_eq_mul, mul_comm]
  · intro j _ hj
    rw [map_smul, ← dualElem_of_lt j.2, scaleCoalgEquiv_dualElem, map_smul, map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, repr_dualElem]
    simp [show k.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
  · intro hm; exact absurd (Finset.mem_univ k) hm

/-- Rescaled structure constants $\bar c_{ij}^k = \lambda^{k-i-j} c_{ij}^k$ for
$\lambda \in K^\times$. -/
def scaleStructCoeff (u : Kˣ) (c : ℕ → ℕ → ℕ → K) (i j k : ℕ) : K :=
  (u : K) ^ ((k : ℤ) - i - j) * c i j k

theorem scaleStructCoeff_def (u : Kˣ) (c : ℕ → ℕ → ℕ → K) (i j k : ℕ) :
    scaleStructCoeff u c i j k = (u : K) ^ ((k : ℤ) - i - j) * c i j k := by rfl

/-- Conjugated coalgebra morphism $\bar m = f_\lambda \circ m \circ (f_\lambda^{-1} \otimes
f_\lambda^{-1})$. -/
noncomputable def scaleCoalgHom (u : Kˣ)
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n :=
  (scaleCoalgEquiv n u).toCoalgHom.comp
    (m.comp (Coalgebra.TensorProduct.map
      (scaleCoalgEquiv n u).symm.toCoalgHom (scaleCoalgEquiv n u).symm.toCoalgHom))

theorem scaleCoalgHom_def (u : Kˣ)
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    scaleCoalgHom u m =
      (scaleCoalgEquiv n u).toCoalgHom.comp
        (m.comp (Coalgebra.TensorProduct.map
          (scaleCoalgEquiv n u).symm.toCoalgHom (scaleCoalgEquiv n u).symm.toCoalgHom)) := by rfl

@[grind =] theorem structCoeff_scaleCoalgHom (u : Kˣ)
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) (i j k : ℕ) :
    structCoeff (scaleCoalgHom u m).toLinearMap i j k =
      scaleStructCoeff u (structCoeff m.toLinearMap) i j k := by
  by_cases hk : k < n
  · rw [structCoeff_eq_repr _ hk, scaleStructCoeff_def]
    change (truncPolyDualBasis K n).repr
      (scaleCoalgEquiv n u (m ((scaleCoalgEquiv n u).symm (dualElem n i) ⊗ₜ[K]
        (scaleCoalgEquiv n u).symm (dualElem n j)))) ⟨k, hk⟩ = _
    rw [scaleCoalgEquiv_symm, scaleCoalgEquiv_dualElem, scaleCoalgEquiv_dualElem,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    simp only [map_smul, Finsupp.smul_apply, repr_scaleCoalgEquiv, smul_eq_mul]
    have hexp : (u : K) ^ ((k : ℤ) - i - j) =
        ((u⁻¹ : Kˣ) : K) ^ j * (((u⁻¹ : Kˣ) : K) ^ i * (u : K) ^ k) := by
      rw [zpow_sub₀ u.ne_zero, zpow_sub₀ u.ne_zero, zpow_natCast, zpow_natCast, zpow_natCast,
        Units.val_inv_eq_inv_val, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hexp, mul_assoc, mul_assoc, structCoeff_eq_repr m.toLinearMap hk]; rfl
  · rw [structCoeff_of_ge _ (Nat.le_of_not_lt hk), scaleStructCoeff_def,
      structCoeff_of_ge _ (Nat.le_of_not_lt hk), mul_zero]

private lemma scaleCoalgEquiv_comp_eq (u : Kˣ)
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    (scaleCoalgEquiv n u).toCoalgHom.comp m =
      (scaleCoalgHom u m).comp (Coalgebra.TensorProduct.map
        (scaleCoalgEquiv n u).toCoalgHom (scaleCoalgEquiv n u).toCoalgHom) := by
  apply CoalgHom.linearMapOfClass_injective; apply TensorProduct.ext'; intro a b
  change scaleCoalgEquiv n u (m (a ⊗ₜ[K] b)) =
    scaleCoalgEquiv n u (m ((scaleCoalgEquiv n u).symm (scaleCoalgEquiv n u a) ⊗ₜ[K]
      (scaleCoalgEquiv n u).symm (scaleCoalgEquiv n u b)))
  simp only [CoalgEquiv.symm_apply_apply]

/-- Remark 2.5: $f_\lambda$ is a $q$-magma coalgebra isomorphism from $(C, \mathfrak{p},
\mathfrak{d})$ to $(C, \bar{\mathfrak{p}}, \bar{\mathfrak{d}})$. -/
noncomputable def scaleQCycleIso (u : Kˣ)
    (p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    QCycleIso p d (scaleCoalgHom u p) (scaleCoalgHom u d) where
  equiv := scaleCoalgEquiv n u
  map_p := scaleCoalgEquiv_comp_eq u p
  map_d := scaleCoalgEquiv_comp_eq u d

theorem isRegularQMagmaCoalgebra_scale (u : Kˣ)
    (p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    IsRegularQMagmaCoalgebra (scaleCoalgHom u p) (scaleCoalgHom u d) ↔
      IsRegularQMagmaCoalgebra p d :=
  (scaleQCycleIso u p d).isRegularQMagmaCoalgebra_iff.symm

theorem isQCycleCoalgebra_scale (u : Kˣ)
    (p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    IsQCycleCoalgebra (scaleCoalgHom u p) (scaleCoalgHom u d) ↔ IsQCycleCoalgebra p d :=
  (scaleQCycleIso u p d).isQCycleCoalgebra_iff.symm

theorem isCycleCoalgebra_scale (u : Kˣ)
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    IsCycleCoalgebra (scaleCoalgHom u p) ↔ IsCycleCoalgebra p :=
  (scaleQCycleIso u p p).isCycleCoalgebra_iff.symm

end ScalingEquivalences

end Papers.arxiv_2107_08340
