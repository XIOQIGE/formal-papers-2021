module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "C-MinHash:
   Practically Reducing Two Permutations to Just One", arXiv:2109.04595,
   https://arxiv.org/abs/2109.04595. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04595.MinHash
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Permutation C-MinHash-$(\sigma,\pi)$ (Section 2, Algorithm 2 & Theorem 2.1)

This module proves the unbiasedness and strict variance superiority of two-permutation
C-MinHash-$(\sigma,\pi)$ over classical MinHash (Algorithm 2, Eq. `\ref{est:2-perm}`,
and Theorem 2.1 ``) from Xiaoyun Li and Ping Li,
*C-MinHash: Practically Reducing Two Permutations to Just One* (`arXiv:2109.04595`).

For two distinct shifts `k₁ ≠ k₂` with `K ≤ D`, the probability that both shifted permutations
select the same element of `S = \sigma(\mathrm{support}\ v \cup \mathrm{support}\ w)` as their
argmin admits the exact closed form
`\mathbb{E}_S[2 r(S) / (f (f + r(S)))]`, where `r(S) = |S \setminus (S - d)| \le f`, with
strict inequality `< 1 / f` because some `f`-subset intersects its shift (`f \ge 2`). This yields
strictly negative pairwise covariance and therefore `\mathrm{Var}[\hat J_{\sigma,\pi}] <
\mathrm{Var}[\hat J_{MH}]` whenever `2 \le K \le D` and `J \in (0, 1)`. We also record the
boundary counterexample at `K = 1`, where equality holds.

## Main results

* `Papers.arxiv_2109_04595.cMinHashTwoPerm_collisionProb`:
  each C-MinHash-$(\sigma,\pi)$ hash collides with probability `jaccardVec v w`.
* `Papers.arxiv_2109_04595.cMinHashTwoPermEstimator_expect`:
  unbiasedness `\mathbb{E}[\hat J_{\sigma,\pi}] = J`.
* `Papers.arxiv_2109_04595.cMinHashTwoPerm_variance_lt_minHash`:
  repaired Theorem 2.1 (``):
  `\mathrm{Var}[\hat J_{\sigma,\pi}] < \mathrm{Var}[\hat J_{MH}]` for `2 \le K \le D` and
  `J \in (0, 1)`.
* `Papers.arxiv_2109_04595.cMinHashTwoPerm_variance_le_minHash`:
  non-strict bound `\mathrm{Var}[\hat J_{\sigma,\pi}] \le \mathrm{Var}[\hat J_{MH}]` for all
  `1 \le K \le D`.
* `Papers.arxiv_2109_04595.theorem_two_perm_strict_fails_at_K_one`:
  counterexample showing strict `<` in literal Theorem 2.1 fails when `K = 1`.
-/

public section

namespace Papers.arxiv_2109_04595

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

section PermArgmin

variable {α : Type*} [LinearOrder α]

/-- Predicate asserting that `m` is the unique element of `S` minimizing `τ`. -/
@[expose] def IsPermMin (τ : Equiv.Perm α) (S : Finset α) (m : α) : Prop :=
  m ∈ S ∧ ∀ s ∈ S, τ m ≤ τ s

/-- Decidability of `IsPermMin`. -/
instance instDecidableIsPermMin (τ : Equiv.Perm α) (S : Finset α) (m : α) :
    Decidable (IsPermMin τ S m) :=
  inferInstanceAs (Decidable (m ∈ S ∧ ∀ s ∈ S, τ m ≤ τ s))

/-- Every nonempty `S` has an element satisfying `IsPermMin τ S`. -/
theorem exists_isPermMin (τ : Equiv.Perm α) {S : Finset α} (hS : S.Nonempty) :
    ∃ m, IsPermMin τ S m := by
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image τ hS
  exact ⟨m, hm, hmin⟩

/-- Uniqueness of the element satisfying `IsPermMin τ S`. -/
theorem isPermMin_unique {τ : Equiv.Perm α} {S : Finset α} {m₁ m₂ : α}
    (h₁ : IsPermMin τ S m₁) (h₂ : IsPermMin τ S m₂) : m₁ = m₂ :=
  τ.injective (le_antisymm (h₁.2 m₂ h₂.1) (h₂.2 m₁ h₁.1))

/-- If `m` minimizes `τ` on `A ∪ B`, then `minHash τ A = minHash τ B ↔ m ∈ A ∩ B`. -/
theorem minHash_eq_iff_mem_inter_of_isPermMin [DecidableEq α]
    {τ : Equiv.Perm α} {A B : Finset α} {m : α}
    (hm : IsPermMin τ (A ∪ B) m) :
    Cslib.Probability.minHash τ A = Cslib.Probability.minHash τ B ↔ m ∈ A ∩ B := by
  have hA : m ∈ A → Cslib.Probability.minHash τ A = (τ m : WithTop α) := fun h ↦
    Cslib.Probability.minHash_eq_of_isMin h fun a ha ↦ hm.2 a (Finset.mem_union_left B ha)
  have hB : m ∈ B → Cslib.Probability.minHash τ B = (τ m : WithTop α) := fun h ↦
    Cslib.Probability.minHash_eq_of_isMin h fun b hb ↦ hm.2 b (Finset.mem_union_right A hb)
  have hmem_of_eq : ∀ {C : Finset α}, Cslib.Probability.minHash τ C = (τ m : WithTop α) →
      m ∈ C := by
    intro C hC
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      WithTop.top_ne_coe ((h0 ▸ Cslib.Probability.minHash_empty τ).symm.trans hC)
    obtain ⟨t, ht, hct⟩ := Finset.exists_mem_eq_inf C hCne fun c ↦ (τ c : WithTop α)
    have hval : τ t = τ m := WithTop.coe_injective (hct.symm.trans hC)
    rwa [← τ.injective hval]
  constructor
  · intro heq
    rcases Finset.mem_union.mp hm.1 with hmA | hmB
    · exact Finset.mem_inter.mpr ⟨hmA, hmem_of_eq (heq.symm.trans (hA hmA))⟩
    · exact Finset.mem_inter.mpr ⟨hmem_of_eq (heq.trans (hB hmB)), hmB⟩
  · intro hAB
    rw [hA (Finset.mem_inter.mp hAB).1, hB (Finset.mem_inter.mp hAB).2]

/-- Transporting `IsPermMin` under `shiftPerm k π`. -/
theorem isPermMin_shiftPerm_iff {D : ℕ} (k : ℕ) (π : Equiv.Perm (Fin D))
    (S : Finset (Fin D)) (m : Fin D) :
    IsPermMin (shiftPerm k π) S m ↔
      IsPermMin π (S.map (circShift D k).symm.toEmbedding) ((circShift D k).symm m) := by
  constructor
  · rintro ⟨hm, hmin⟩
    refine ⟨Finset.mem_map.mpr ⟨m, hm, rfl⟩, ?_⟩
    rintro _ hmem
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hmem
    simpa only [shiftPerm_apply, Equiv.toEmbedding_apply] using hmin s hs
  · rintro ⟨hm, hmin⟩
    obtain ⟨m', hm', heq⟩ := Finset.mem_map.mp hm
    have hm_eq : m' = m := (circShift D k).symm.injective heq
    subst hm_eq
    refine ⟨hm', fun s hs ↦ ?_⟩
    simpa only [shiftPerm_apply, Equiv.toEmbedding_apply] using
      hmin _ (Finset.mem_map.mpr ⟨s, hs, rfl⟩)

end PermArgmin

section TwoPermUnbiased

variable {D : ℕ}

/-- Every single hash `k` of C-MinHash-$(\sigma,\pi)$ collides with probability `jaccardVec v w`. -/
theorem cMinHashTwoPerm_collisionProb (k : ℕ) (v w : Fin D → Bool) :
    ∫ p, collisionInd (cMinHashTwoPermVal k p.1 p.2 v) (cMinHashTwoPermVal k p.1 p.2 w)
        ∂(twoPermMeasure D) = jaccardVec v w := by
  rw [twoPermMeasure_eq_discreteUniform, integral_discreteUniform, Fintype.sum_prod_type]
  have hinner : ∀ π : Equiv.Perm (Fin D),
      ∑ σ : Equiv.Perm (Fin D),
        collisionInd (cMinHashTwoPermVal k σ π v) (cMinHashTwoPermVal k σ π w) =
      ∑ τ : Equiv.Perm (Fin D), collisionInd (minHashVal τ v) (minHashVal τ w) := by
    intro π
    let e : Equiv.Perm (Fin D) ≃ Equiv.Perm (Fin D) :=
      Equiv.mulLeft (shiftPerm k π)
    refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
    simp only [cMinHashTwoPermVal_eq_minHash, minHashVal_eq_minHash]
    rfl
  rw [Finset.sum_comm]
  have hswap :
      ∑ p : Equiv.Perm (Fin D), ∑ σ : Equiv.Perm (Fin D),
        collisionInd (cMinHashTwoPermVal k σ p v) (cMinHashTwoPermVal k σ p w) =
      (Fintype.card (Equiv.Perm (Fin D)) : ℝ) *
        ∑ τ : Equiv.Perm (Fin D), collisionInd (minHashVal τ v) (minHashVal τ w) := by
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hswap, Fintype.card_prod]
  have hsingle : (Fintype.card (Equiv.Perm (Fin D)) : ℝ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin D), collisionInd (minHashVal τ v) (minHashVal τ w) =
      jaccardVec v w := by
    simpa [onePermMeasure_eq_discreteUniform, integral_discreteUniform] using
      minHash_collisionProb v w
  have hne : (Fintype.card (Equiv.Perm (Fin D)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  calc
    ((Fintype.card (Equiv.Perm (Fin D)) : ℝ) * (Fintype.card (Equiv.Perm (Fin D)) : ℝ))⁻¹ *
        ((Fintype.card (Equiv.Perm (Fin D)) : ℝ) *
          ∑ τ : Equiv.Perm (Fin D), collisionInd (minHashVal τ v) (minHashVal τ w))
      = (Fintype.card (Equiv.Perm (Fin D)) : ℝ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin D), collisionInd (minHashVal τ v) (minHashVal τ w) := by
        field_simp [hne]
    _ = jaccardVec v w := hsingle

/-- Unbiasedness of C-MinHash-$(\sigma,\pi)$: `\mathbb{E}[\hat J_{\sigma,\pi}] = J`
(Section 2, Eq. `\ref{est:2-perm}`). -/
theorem cMinHashTwoPermEstimator_expect {K : ℕ} (hK : 0 < K) (v w : Fin D → Bool) :
    ∫ p, cMinHashTwoPermEstimator K v w p ∂(twoPermMeasure D) = jaccardVec v w := by
  rw [twoPermMeasure_eq_discreteUniform, integral_discreteUniform]
  simp_rw [cMinHashTwoPermEstimator_apply]
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm _ (1 / (K : ℝ)), mul_assoc,
    Finset.mul_sum]
  have hk : ∀ k : Fin K,
      (Fintype.card (Equiv.Perm (Fin D) × Equiv.Perm (Fin D)) : ℝ)⁻¹ *
          ∑ p : Equiv.Perm (Fin D) × Equiv.Perm (Fin D),
            collisionInd (cMinHashTwoPermVal (k.val + 1) p.1 p.2 v)
              (cMinHashTwoPermVal (k.val + 1) p.1 p.2 w) =
        jaccardVec v w := by
    intro k
    simpa [twoPermMeasure_eq_discreteUniform, integral_discreteUniform] using
      cMinHashTwoPerm_collisionProb (k.val + 1) v w
  simp_rw [hk]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKR]

end TwoPermUnbiased

section CombinatorialCounting

variable {D : ℕ}

/-- Permutations mapping `u` to the minimum of `U` all have the same cardinality `D! / |U|`. -/
private theorem card_isPermMin_eq_of_mem {U : Finset (Fin D)} {u₁ u₂ : Fin D}
    (h₁ : u₁ ∈ U) (h₂ : u₂ ∈ U) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ IsPermMin π U u₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ IsPermMin π U u₂).card := by
  have step : ∀ {x y : Fin D}, x ∈ U → y ∈ U →
      ∀ {π : Equiv.Perm (Fin D)}, IsPermMin π U x → IsPermMin (π * Equiv.swap x y) U y := by
    intro x y hx hy π hπ
    refine ⟨hy, fun s hs ↦ ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rcases eq_or_ne s x with rfl | hsx
    · rw [Equiv.swap_apply_left]; exact hπ.2 y hy
    · rcases eq_or_ne s y with rfl | hsy
      · rw [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hsx hsy]; exact hπ.2 s hs
  refine Finset.card_bij'
    (fun π _ ↦ π * Equiv.swap u₁ u₂) (fun π _ ↦ π * Equiv.swap u₁ u₂) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact step h₁ h₂ hπ
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    simpa [Equiv.swap_comm] using step h₂ h₁ hπ
  · intro π _; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro π _; rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Exact cardinality identity `|U| * |{π | IsPermMin π U u}| = |Perm (Fin D)|`. -/
private theorem card_mul_card_isPermMin {U : Finset (Fin D)} {u : Fin D} (hu : u ∈ U) :
    U.card * (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ IsPermMin π U u).card =
      Fintype.card (Equiv.Perm (Fin D)) := by
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin D))) =
      U.biUnion fun x ↦ Finset.univ.filter fun π ↦ IsPermMin π U x := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    obtain ⟨m, hm⟩ := exists_isPermMin π ⟨u, hu⟩
    exact ⟨m, hm.1, hm⟩
  have hdisj : Set.PairwiseDisjoint (U : Set (Fin D))
      (fun x ↦ Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ IsPermMin π U x) := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hxy (isPermMin_unique hx hy)
  conv_rhs =>
    rw [← Finset.card_univ, hcover, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun x hx ↦ card_isPermMin_eq_of_mem hx hu,
      Finset.sum_const, smul_eq_mul]

/-- Exact count of permutations minimizing `U ∪ V` at `u` and `V` at `v` when `u ∉ V`. -/
private theorem card_isPermMin_union_and_right {U V : Finset (Fin D)} {u v : Fin D}
    (huU : u ∈ U) (huV : u ∉ V) (hvV : v ∈ V) :
    (U ∪ V).card * V.card *
        (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
          IsPermMin π (U ∪ V) u ∧ IsPermMin π V v).card =
      Fintype.card (Equiv.Perm (Fin D)) := by
  let A := Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ IsPermMin π (U ∪ V) u
  have hstep : ∀ {x y : Fin D}, x ∈ V → y ∈ V →
      (A.filter fun π ↦ IsPermMin π V x).card = (A.filter fun π ↦ IsPermMin π V y).card := by
    intro x y hx hy
    have hux : u ≠ x := fun h ↦ huV (h ▸ hx)
    have huy : u ≠ y := fun h ↦ huV (h ▸ hy)
    have map_mem : ∀ {a b : Fin D}, a ∈ V → b ∈ V → u ≠ a → u ≠ b →
        ∀ {π : Equiv.Perm (Fin D)}, π ∈ A → IsPermMin π V a →
          π * Equiv.swap a b ∈ A ∧ IsPermMin (π * Equiv.swap a b) V b := by
      intro a b ha hb hua hub π hπA hπV
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hπA ⊢
      constructor
      · refine ⟨Finset.mem_union_left V huU, fun s hs ↦ ?_⟩
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hua hub]
        have hs' : Equiv.swap a b s ∈ U ∪ V := by
          rcases eq_or_ne s a with rfl | hsa
          · rw [Equiv.swap_apply_left]; exact Finset.mem_union_right U hb
          · rcases eq_or_ne s b with rfl | hsb
            · rw [Equiv.swap_apply_right]; exact Finset.mem_union_right U ha
            · rw [Equiv.swap_apply_of_ne_of_ne hsa hsb]; exact hs
        exact hπA.2 _ hs'
      · refine ⟨hb, fun s hs ↦ ?_⟩
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        rcases eq_or_ne s a with rfl | hsa
        · rw [Equiv.swap_apply_left]; exact hπV.2 b hb
        · rcases eq_or_ne s b with rfl | hsb
          · rw [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hsa hsb]; exact hπV.2 s hs
    refine Finset.card_bij'
      (fun π _ ↦ π * Equiv.swap x y) (fun π _ ↦ π * Equiv.swap x y) ?_ ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact map_mem hx hy hux huy hπ.1 hπ.2
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      simpa [Equiv.swap_comm] using map_mem hy hx huy hux hπ.1 hπ.2
    · intro π _; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro π _; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hcover : A = V.biUnion fun x ↦ A.filter fun π ↦ IsPermMin π V x := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hπ
      obtain ⟨m, hm⟩ := exists_isPermMin π ⟨v, hvV⟩
      exact ⟨m, hm.1, hπ, hm⟩
    · rintro ⟨_, _, hπ, _⟩
      exact hπ
  have hdisj : Set.PairwiseDisjoint (V : Set (Fin D))
      (fun x ↦ A.filter fun π ↦ IsPermMin π V x) := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π hx hy
    rw [Finset.mem_filter] at hx hy
    exact hxy (isPermMin_unique hx.2 hy.2)
  have hAcard : A.card = V.card * (A.filter fun π ↦ IsPermMin π V v).card := by
    conv_lhs => rw [hcover]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun x hx ↦ hstep hx hvV,
      Finset.sum_const, smul_eq_mul]
  have hfilt : A.filter (fun π ↦ IsPermMin π V v) =
      Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
        IsPermMin π (U ∪ V) u ∧ IsPermMin π V v := by
    ext π
    simp [A]
  rw [← hfilt, mul_assoc, ← hAcard]
  exact card_mul_card_isPermMin (Finset.mem_union_left V huU)

/-- Exact closed form for the probability that a uniform permutation `π` simultaneously
minimizes `U` at `u` and `V` at `v` (where `|U| = |V| = f`, `u ∈ U`, `v ∈ V`, `u ≠ v`). -/
private theorem prob_isPermMin_and_isPermMin {U V : Finset (Fin D)} {f : ℕ}
    (hU : U.card = f) (hV : V.card = f) {u v : Fin D}
    (huU : u ∈ U) (hvV : v ∈ V) (huv : u ≠ v) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
        IsPermMin π U u ∧ IsPermMin π V v).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin D)) : ℝ) =
      ((if u ∉ V then (1 : ℝ) else 0) + (if v ∉ U then (1 : ℝ) else 0)) /
        ((f : ℝ) * ((U ∪ V).card : ℝ)) := by
  let E := Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
    IsPermMin π U u ∧ IsPermMin π V v
  let E₁ := E.filter fun π ↦ π u < π v
  let E₂ := E.filter fun π ↦ π v < π u
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact lt_asymm h₁.2 h₂.2
  have hunion : E = E₁ ∪ E₂ := by
    ext π
    simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hπ
      rcases lt_or_gt_of_ne (π.injective.ne huv) with h | h
      · exact Or.inl ⟨hπ, h⟩
      · exact Or.inr ⟨hπ, h⟩
    · rintro (⟨hπ, _⟩ | ⟨hπ, _⟩) <;> exact hπ
  have hcardE : E.card = E₁.card + E₂.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hPne : (Fintype.card (Equiv.Perm (Fin D)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfpos : 0 < f := hU ▸ Finset.card_pos.mpr ⟨u, huU⟩
  have hfne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfpos.ne'
  have hUVpos : 0 < (U ∪ V).card := Finset.card_pos.mpr ⟨u, Finset.mem_union_left V huU⟩
  have hUVne : ((U ∪ V).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hUVpos.ne'
  have hE₁ : (E₁.card : ℝ) / (Fintype.card (Equiv.Perm (Fin D)) : ℝ) =
      (if u ∉ V then (1 : ℝ) else 0) / ((f : ℝ) * ((U ∪ V).card : ℝ)) := by
    by_cases huV : u ∈ V
    · simp only [huV, not_true_eq_false, ↓reduceIte, zero_div]
      have hemp : E₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        simp only [E₁, E, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        exact not_le_of_gt hπ.2 (hπ.1.2.2 u huV)
      simp [hemp]
    · simp only [huV, not_false_eq_true, ↓reduceIte]
      have heq : E₁ = Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
          IsPermMin π (U ∪ V) u ∧ IsPermMin π V v := by
        ext π
        simp only [E₁, E, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hminU, hminV⟩, hlt⟩
          refine ⟨⟨Finset.mem_union_left V huU, fun s hs ↦ ?_⟩, hminV⟩
          rcases Finset.mem_union.mp hs with hsU | hsV
          · exact hminU.2 s hsU
          · exact (le_of_lt hlt).trans (hminV.2 s hsV)
        · rintro ⟨hminUV, hminV⟩
          refine ⟨⟨⟨huU, fun s hs ↦ hminUV.2 s (Finset.mem_union_left V hs)⟩, hminV⟩, ?_⟩
          exact lt_of_le_of_ne (hminUV.2 v (Finset.mem_union_right U hvV)) (π.injective.ne huv)
      rw [heq]
      have hmul := card_isPermMin_union_and_right huU huV hvV
      rw [hV] at hmul
      have hmulR : ((U ∪ V).card : ℝ) * (f : ℝ) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
            IsPermMin π (U ∪ V) u ∧ IsPermMin π V v).card : ℝ) =
          (Fintype.card (Equiv.Perm (Fin D)) : ℝ) := by
        exact_mod_cast hmul
      rw [div_eq_div_iff hPne (mul_ne_zero hfne hUVne)]
      linarith
  have hE₂ : (E₂.card : ℝ) / (Fintype.card (Equiv.Perm (Fin D)) : ℝ) =
      (if v ∉ U then (1 : ℝ) else 0) / ((f : ℝ) * ((U ∪ V).card : ℝ)) := by
    by_cases hvU : v ∈ U
    · simp only [hvU, not_true_eq_false, ↓reduceIte, zero_div]
      have hemp : E₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        simp only [E₂, E, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
        exact not_le_of_gt hπ.2 (hπ.1.1.2 v hvU)
      simp [hemp]
    · simp only [hvU, not_false_eq_true, ↓reduceIte]
      have heq : E₂ = Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
          IsPermMin π (V ∪ U) v ∧ IsPermMin π U u := by
        ext π
        simp only [E₂, E, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hminU, hminV⟩, hlt⟩
          refine ⟨⟨Finset.mem_union_left U hvV, fun s hs ↦ ?_⟩, hminU⟩
          rcases Finset.mem_union.mp hs with hsV | hsU
          · exact hminV.2 s hsV
          · exact (le_of_lt hlt).trans (hminU.2 s hsU)
        · rintro ⟨hminVU, hminU⟩
          refine ⟨⟨hminU, ⟨hvV, fun s hs ↦ hminVU.2 s (Finset.mem_union_left U hs)⟩⟩, ?_⟩
          exact lt_of_le_of_ne (hminVU.2 u (Finset.mem_union_right V huU))
            (π.injective.ne huv.symm)
      rw [heq]
      have hmul := card_isPermMin_union_and_right hvV hvU huU
      rw [hU] at hmul
      have hcomm : V ∪ U = U ∪ V := Finset.union_comm V U
      have hmulR : ((U ∪ V).card : ℝ) * (f : ℝ) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
            IsPermMin π (V ∪ U) v ∧ IsPermMin π U u).card : ℝ) =
          (Fintype.card (Equiv.Perm (Fin D)) : ℝ) := by
        rw [← hcomm]
        exact_mod_cast hmul
      rw [div_eq_div_iff hPne (mul_ne_zero hfne hUVne)]
      linarith
  change (E.card : ℝ) / (Fintype.card (Equiv.Perm (Fin D)) : ℝ) = _
  rw [hcardE, Nat.cast_add, add_div, hE₁, hE₂, ← add_div]

/-- Distinct shifts in `{1, ..., K}` with `K ≤ D` send every index `m` to distinct indices. -/
private theorem circShift_symm_ne_of_ne_fin {K : ℕ} (hKD : K ≤ D)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) (m : Fin D) :
    (circShift D (k₁.val + 1)).symm m ≠ (circShift D (k₂.val + 1)).symm m := by
  intro heq
  have h1 : (circShift D (k₂.val + 1)) ((circShift D (k₁.val + 1)).symm m) = m := by
    rw [heq, Equiv.apply_symm_apply]
  have h2 : (circShift D (k₁.val + 1)) ((circShift D (k₂.val + 1)).symm m) = m := by
    rw [← heq, Equiv.apply_symm_apply]
  have hne_val : k₁.val ≠ k₂.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hndvd : ¬ D ∣ (k₂.val - k₁.val) := by
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      have hk2 : k₂.val < D := lt_of_lt_of_le k₂.isLt hKD
      omega
    have hadd : (k₂.val - k₁.val) + (k₁.val + 1) = k₂.val + 1 := by omega
    have hcomm : circShift D (k₁.val + 1) * circShift D (k₂.val - k₁.val) =
        circShift D (k₂.val + 1) := by
      rw [← circShift_add, hadd]
    have hfix : circShift D (k₂.val - k₁.val) ((circShift D (k₁.val + 1)).symm m) =
        (circShift D (k₁.val + 1)).symm m := by
      apply (circShift D (k₁.val + 1)).injective
      change (circShift D (k₁.val + 1) * circShift D (k₂.val - k₁.val))
        ((circShift D (k₁.val + 1)).symm m) = _
      rw [hcomm, h1, Equiv.apply_symm_apply]
    exact circShift_ne_self hndvd _ hfix
  · have hndvd : ¬ D ∣ (k₁.val - k₂.val) := by
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
      have hk1 : k₁.val < D := lt_of_lt_of_le k₁.isLt hKD
      omega
    have hadd : (k₁.val - k₂.val) + (k₂.val + 1) = k₁.val + 1 := by omega
    have hcomm : circShift D (k₂.val + 1) * circShift D (k₁.val - k₂.val) =
        circShift D (k₁.val + 1) := by
      rw [← circShift_add, hadd]
    have hfix : circShift D (k₁.val - k₂.val) ((circShift D (k₂.val + 1)).symm m) =
        (circShift D (k₂.val + 1)).symm m := by
      apply (circShift D (k₂.val + 1)).injective
      change (circShift D (k₂.val + 1) * circShift D (k₁.val - k₂.val))
        ((circShift D (k₂.val + 1)).symm m) = _
      rw [hcomm, h2, Equiv.apply_symm_apply]
    exact circShift_ne_self hndvd _ hfix

/-- For a fixed `f`-subset `S` and two shifts `k₁, k₂` with `k₁ ≠ k₂` and `K ≤ D`, the probability
over uniform `π` that `shiftPerm (k₁+1) π` and `shiftPerm (k₂+1) π` share their argmin on `S`
equals `2 r / (f (f + r))`, where `r = |U \ V|`. -/
private theorem prob_same_argmin_given_set {K f : ℕ} (hKD : K ≤ D)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) {S : Finset (Fin D)} (hS : S.card = f) (hf : 0 < f) :
    let U := S.map (circShift D (k₁.val + 1)).symm.toEmbedding
    let V := S.map (circShift D (k₂.val + 1)).symm.toEmbedding
    ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
        ∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
          IsPermMin (shiftPerm (k₂.val + 1) π) S m).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin D)) : ℝ) =
      (2 * ((U \ V).card : ℝ)) / ((f : ℝ) * ((f : ℝ) + ((U \ V).card : ℝ))) := by
  intro U V
  have hshift_ne : ∀ m : Fin D,
      (circShift D (k₁.val + 1)).symm m ≠ (circShift D (k₂.val + 1)).symm m :=
    circShift_symm_ne_of_ne_fin hKD hne
  let F : Fin D → Finset (Equiv.Perm (Fin D)) := fun m ↦
    Finset.univ.filter fun π ↦
      IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧ IsPermMin (shiftPerm (k₂.val + 1) π) S m
  have hcover : (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
      ∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
        IsPermMin (shiftPerm (k₂.val + 1) π) S m) = S.biUnion F := by
    ext π
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, h₁, h₂⟩; exact ⟨m, h₁.1, h₁, h₂⟩
    · rintro ⟨m, _, h₁, h₂⟩; exact ⟨m, h₁, h₂⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin D)) F := by
    intro m₁ _ m₂ _ hm
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hm (isPermMin_unique h₁.1 h₂.1)
  rw [hcover, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  have hUcard : U.card = f := by simp [U, hS]
  have hVcard : V.card = f := by simp [V, hS]
  have hterm : ∀ m ∈ S,
      ((F m).card : ℝ) / (Fintype.card (Equiv.Perm (Fin D)) : ℝ) =
        ((if (circShift D (k₁.val + 1)).symm m ∉ V then (1 : ℝ) else 0) +
          (if (circShift D (k₂.val + 1)).symm m ∉ U then (1 : ℝ) else 0)) /
          ((f : ℝ) * ((U ∪ V).card : ℝ)) := by
    intro m hm
    have hFm : F m = Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
        IsPermMin π U ((circShift D (k₁.val + 1)).symm m) ∧
        IsPermMin π V ((circShift D (k₂.val + 1)).symm m) := by
      ext π
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, isPermMin_shiftPerm_iff, U, V]
    rw [hFm]
    exact prob_isPermMin_and_isPermMin hUcard hVcard
      (Finset.mem_map.mpr ⟨m, hm, rfl⟩) (Finset.mem_map.mpr ⟨m, hm, rfl⟩) (hshift_ne m)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  have hsum1 : ∑ m ∈ S, (if (circShift D (k₁.val + 1)).symm m ∉ V then (1 : ℝ) else 0) =
      ((U \ V).card : ℝ) := by
    have hbij : (S.filter fun m ↦ (circShift D (k₁.val + 1)).symm m ∉ V).card = (U \ V).card := by
      refine Finset.card_bij (fun m _ ↦ (circShift D (k₁.val + 1)).symm m) ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨m, hm.1, rfl⟩, hm.2⟩
      · intro _ _ _ _ heq; exact (circShift D (k₁.val + 1)).symm.injective heq
      · intro u hu
        rw [Finset.mem_sdiff] at hu
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hu.1
        exact ⟨m, Finset.mem_filter.mpr ⟨hm, hu.2⟩, rfl⟩
    rw [Finset.sum_boole, hbij]
  have hsum2 : ∑ m ∈ S, (if (circShift D (k₂.val + 1)).symm m ∉ U then (1 : ℝ) else 0) =
      ((V \ U).card : ℝ) := by
    have hbij : (S.filter fun m ↦ (circShift D (k₂.val + 1)).symm m ∉ U).card = (V \ U).card := by
      refine Finset.card_bij (fun m _ ↦ (circShift D (k₂.val + 1)).symm m) ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨m, hm.1, rfl⟩, hm.2⟩
      · intro _ _ _ _ heq; exact (circShift D (k₂.val + 1)).symm.injective heq
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hv.1
        exact ⟨m, Finset.mem_filter.mpr ⟨hm, hv.2⟩, rfl⟩
    rw [Finset.sum_boole, hbij]
  have hUVsdiff : (V \ U).card = (U \ V).card := by
    have h1 := Finset.card_sdiff_add_card_inter U V
    have h2 := Finset.card_sdiff_add_card_inter V U
    rw [Finset.inter_comm] at h2
    omega
  have hUVcard : (U ∪ V).card = f + (U \ V).card := by
    have h1 : (U ∪ V).card = (U \ V).card + V.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
    omega
  rw [hsum1, hsum2, hUVsdiff, hUVcard]
  push_cast
  have hfne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  ring

/-- Existence of an `f`-subset `S ⊆ Fin D` intersecting its shifted copy (`2 ≤ f ≤ D`). -/
private theorem exists_subset_card_eq_sdiff_lt {K f : ℕ} (hKD : K ≤ D)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) (hf2 : 2 ≤ f) (hfD : f ≤ D) :
    ∃ S : Finset (Fin D), S.card = f ∧
      (S.map (circShift D (k₁.val + 1)).symm.toEmbedding \
        S.map (circShift D (k₂.val + 1)).symm.toEmbedding).card < f := by
  have hD : 0 < D := lt_of_lt_of_le (by omega) hfD
  let m₀ : Fin D := ⟨0, hD⟩
  let m₁ : Fin D := (circShift D (k₂.val + 1)) ((circShift D (k₁.val + 1)).symm m₀)
  have hm01 : m₀ ≠ m₁ := by
    intro heq
    have h1 : (circShift D (k₁.val + 1)).symm m₀ = (circShift D (k₂.val + 1)).symm m₀ := by
      have := congrArg (circShift D (k₂.val + 1)).symm heq
      simpa [m₁] using this.symm
    exact circShift_symm_ne_of_ne_fin hKD hne m₀ h1
  let pair : Finset (Fin D) := {m₀, m₁}
  have hpair_card : pair.card = 2 := Finset.card_pair hm01
  have hrem_card : (Finset.univ \ pair).card = D - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ pair), Finset.card_univ,
      Fintype.card_fin, hpair_card]
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ \ pair) (n := f - 2) (by omega)
  refine ⟨pair ∪ T, ?_, ?_⟩
  · have hdisj : Disjoint pair T :=
      Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff
    rw [Finset.card_union_of_disjoint hdisj, hpair_card, hTcard]
    omega
  · let S := pair ∪ T
    have hm0S : m₀ ∈ S := Finset.mem_union_left T (by simp [pair])
    have hm1S : m₁ ∈ S := Finset.mem_union_left T (by simp [pair])
    let u₀ := (circShift D (k₁.val + 1)).symm m₀
    have hu0U : u₀ ∈ S.map (circShift D (k₁.val + 1)).symm.toEmbedding :=
      Finset.mem_map.mpr ⟨m₀, hm0S, rfl⟩
    have hu0V : u₀ ∈ S.map (circShift D (k₂.val + 1)).symm.toEmbedding :=
      Finset.mem_map.mpr ⟨m₁, hm1S, by simp [m₁, u₀]⟩
    have hne_inter : (S.map (circShift D (k₁.val + 1)).symm.toEmbedding ∩
        S.map (circShift D (k₂.val + 1)).symm.toEmbedding).Nonempty :=
      ⟨u₀, Finset.mem_inter.mpr ⟨hu0U, hu0V⟩⟩
    have hcard_inter : 0 < (S.map (circShift D (k₁.val + 1)).symm.toEmbedding ∩
        S.map (circShift D (k₂.val + 1)).symm.toEmbedding).card :=
      Finset.card_pos.mpr hne_inter
    have hScard : S.card = f := by
      have hdisj : Disjoint pair T :=
        Finset.disjoint_of_subset_right hTsub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hpair_card, hTcard]
      omega
    have hadd := Finset.card_sdiff_add_card_inter
      (S.map (circShift D (k₁.val + 1)).symm.toEmbedding)
      (S.map (circShift D (k₂.val + 1)).symm.toEmbedding)
    rw [Finset.card_map, hScard] at hadd
    change (S.map (circShift D (k₁.val + 1)).symm.toEmbedding \
      S.map (circShift D (k₂.val + 1)).symm.toEmbedding).card < f
    omega

/-- Counting permutations `σ` sending `S₀` onto `S` and `σ⁻¹ m₁, σ⁻¹ m₂` into `A₀` (same point). -/
private theorem card_fiber_mem_same {S₀ A₀ S : Finset (Fin D)} (hAS : A₀ ⊆ S₀)
    (hcard : S.card = S₀.card) {m : Fin D} (hm : m ∈ S) :
    let fib := Finset.univ.filter fun σ : Equiv.Perm (Fin D) ↦ S₀.map σ.toEmbedding = S
    S₀.card * (fib.filter fun σ ↦ σ.symm m ∈ A₀).card = A₀.card * fib.card := by
  intro fib
  have hfib_eq : ∀ {x y : Fin D}, x ∈ S₀ → y ∈ S₀ →
      (fib.filter fun σ ↦ σ.symm m = x).card = (fib.filter fun σ ↦ σ.symm m = y).card := by
    intro x y hx hy
    have hmap : ∀ {a b : Fin D}, a ∈ S₀ → b ∈ S₀ → ∀ {σ : Equiv.Perm (Fin D)},
        σ ∈ fib → σ.symm m = a →
          σ * Equiv.swap a b ∈ fib ∧ (σ * Equiv.swap a b).symm m = b := by
      intro a b ha hb σ hσ hσm
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      constructor
      · rw [← hσ]
        ext z
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨Equiv.swap a b t, ?_, rfl⟩
          rcases eq_or_ne t a with rfl | hta
          · rw [Equiv.swap_apply_left]; exact hb
          · rcases eq_or_ne t b with rfl | htb
            · rw [Equiv.swap_apply_right]; exact ha
            · rw [Equiv.swap_apply_of_ne_of_ne hta htb]; exact ht
        · rintro ⟨t, ht, rfl⟩
          refine ⟨Equiv.swap a b t, ?_, by simp⟩
          rcases eq_or_ne t a with rfl | hta
          · rw [Equiv.swap_apply_left]; exact hb
          · rcases eq_or_ne t b with rfl | htb
            · rw [Equiv.swap_apply_right]; exact ha
            · rw [Equiv.swap_apply_of_ne_of_ne hta htb]; exact ht
      · simp [Equiv.Perm.mul_def, hσm]
    refine Finset.card_bij'
      (fun σ _ ↦ σ * Equiv.swap x y) (fun σ _ ↦ σ * Equiv.swap x y) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact hmap hx hy hσ.1 hσ.2
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      simpa [Equiv.swap_comm] using hmap hy hx hσ.1 hσ.2
    · intro σ _; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro σ _; rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  by_cases hS0 : S₀.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS0
    have hdisj : Set.PairwiseDisjoint (S₀ : Set (Fin D))
        (fun x ↦ fib.filter fun σ ↦ σ.symm m = x) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ hx hy
      rw [Finset.mem_filter] at hx hy
      exact hxy (hx.2.symm.trans hy.2)
    have hcover_all : fib = S₀.biUnion fun x ↦ fib.filter fun σ ↦ σ.symm m = x := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hσ
        have hmem : m ∈ S₀.map σ.toEmbedding := by
          have hσ' : S₀.map σ.toEmbedding = S := (Finset.mem_filter.mp hσ).2
          rwa [hσ']
        obtain ⟨x, hx, hxm⟩ := Finset.mem_map.mp hmem
        refine ⟨x, hx, hσ, ?_⟩
        simpa [Equiv.toEmbedding_apply] using (congrArg σ.symm hxm).symm
      · rintro ⟨_, _, hσ, _⟩; exact hσ
    have hcover_A : (fib.filter fun σ ↦ σ.symm m ∈ A₀) =
        A₀.biUnion fun x ↦ fib.filter fun σ ↦ σ.symm m = x := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ⟨hσ, hA⟩; exact ⟨σ.symm m, hA, hσ, rfl⟩
      · rintro ⟨x, hx, hσ, rfl⟩; exact ⟨hσ, hx⟩
    have htot : fib.card = S₀.card * (fib.filter fun σ ↦ σ.symm m = x₀).card := by
      conv_lhs => rw [hcover_all]
      rw [Finset.card_biUnion hdisj,
        Finset.sum_congr rfl fun x hx ↦ hfib_eq hx hx₀, Finset.sum_const, smul_eq_mul]
    have hA : (fib.filter fun σ ↦ σ.symm m ∈ A₀).card =
        A₀.card * (fib.filter fun σ ↦ σ.symm m = x₀).card := by
      rw [hcover_A, Finset.card_biUnion (hdisj.subset hAS),
        Finset.sum_congr rfl fun x hx ↦ hfib_eq (hAS hx) hx₀, Finset.sum_const, smul_eq_mul]
    rw [htot, hA]
    ring
  · have hS0e : S₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by rw [hcard, hS0e, Finset.card_empty])
    simp [hSe] at hm

/-- Counting permutations `σ` sending `S₀` onto `S` and `σ⁻¹ m₁, σ⁻¹ m₂` into `A₀`
for distinct `m₁ ≠ m₂ ∈ S`. -/
private theorem card_fiber_mem_diff {S₀ A₀ S : Finset (Fin D)} (hAS : A₀ ⊆ S₀)
    (hcard : S.card = S₀.card) {m₁ m₂ : Fin D} (hm₁ : m₁ ∈ S) (hm₂ : m₂ ∈ S) (hm : m₁ ≠ m₂) :
    let fib := Finset.univ.filter fun σ : Equiv.Perm (Fin D) ↦ S₀.map σ.toEmbedding = S
    S₀.card * (S₀.card - 1) * (fib.filter fun σ ↦ σ.symm m₁ ∈ A₀ ∧ σ.symm m₂ ∈ A₀).card =
      A₀.card * (A₀.card - 1) * fib.card := by
  intro fib
  let offDiagS₀ := S₀.offDiag
  let offDiagA₀ := A₀.offDiag
  have hfib_eq : ∀ p q : Fin D × Fin D, p ∈ offDiagS₀ → q ∈ offDiagS₀ →
      (fib.filter fun σ ↦ σ.symm m₁ = p.1 ∧ σ.symm m₂ = p.2).card =
        (fib.filter fun σ ↦ σ.symm m₁ = q.1 ∧ σ.symm m₂ = q.2).card := by
    intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hx hy
    simp only [offDiagS₀, Finset.mem_offDiag] at hx hy
    have hstep1 : ∀ {a₁ a₂ b₁ b₂ : Fin D}, a₁ ∈ S₀ → a₂ ∈ S₀ → b₁ ∈ S₀ → b₂ ∈ S₀ →
        a₁ ≠ a₂ → b₁ ≠ b₂ →
        ∃ τ : Equiv.Perm (Fin D),
          (∀ t, τ t ∈ S₀ ↔ t ∈ S₀) ∧ τ a₁ = b₁ ∧ τ a₂ = b₂ := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha hb
      let τ₁ := Equiv.swap a₁ b₁
      let c := τ₁ a₂
      have hc : c ∈ S₀ := by
        dsimp [c, τ₁]
        rcases eq_or_ne a₂ a₁ with rfl | h1
        · exact absurd rfl ha
        · rcases eq_or_ne a₂ b₁ with rfl | h2
          · rw [Equiv.swap_apply_right]; exact ha₁
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ha₂
      have hcb1 : c ≠ b₁ := by
        intro h
        have := τ₁.injective (h.trans (Equiv.swap_apply_left a₁ b₁).symm)
        exact ha this.symm
      let τ := τ₁.trans (Equiv.swap c b₂)
      refine ⟨τ, ?_, ?_, ?_⟩
      · intro t
        have hτ₁ : ∀ z, τ₁ z ∈ S₀ ↔ z ∈ S₀ := by
          intro z
          dsimp [τ₁]
          rcases eq_or_ne z a₁ with rfl | h1
          · rw [Equiv.swap_apply_left]; exact ⟨fun _ ↦ ha₁, fun _ ↦ hb₁⟩
          · rcases eq_or_ne z b₁ with rfl | h2
            · rw [Equiv.swap_apply_right]; exact ⟨fun _ ↦ hb₁, fun _ ↦ ha₁⟩
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hτ₂ : ∀ z, Equiv.swap c b₂ z ∈ S₀ ↔ z ∈ S₀ := by
          intro z
          rcases eq_or_ne z c with rfl | h1
          · rw [Equiv.swap_apply_left]; exact ⟨fun _ ↦ hc, fun _ ↦ hb₂⟩
          · rcases eq_or_ne z b₂ with rfl | h2
            · rw [Equiv.swap_apply_right]; exact ⟨fun _ ↦ hb₂, fun _ ↦ hc⟩
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact (hτ₂ (τ₁ t)).trans (hτ₁ t)
      · simp only [τ, Equiv.trans_apply, τ₁, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hcb1.symm hb
      · simp [τ, c]
    obtain ⟨τ, hτS, hτ1, hτ2⟩ := hstep1 hx.1 hx.2.1 hy.1 hy.2.1 hx.2.2 hy.2.2
    have hτS_symm : ∀ t, τ.symm t ∈ S₀ ↔ t ∈ S₀ := by
      intro t
      simpa using (hτS (τ.symm t)).symm
    have hmap : ∀ {σ : Equiv.Perm (Fin D)}, σ ∈ fib → σ.symm m₁ = x₁ ∧ σ.symm m₂ = x₂ →
        σ * τ.symm ∈ fib ∧ (σ * τ.symm).symm m₁ = y₁ ∧ (σ * τ.symm).symm m₂ = y₂ := by
      intro σ hσ ⟨h1, h2⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [← hσ]
        ext z
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨τ.symm t, (hτS_symm t).mpr ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨τ t, (hτS t).mpr ht, by simp⟩
      · simp [Equiv.Perm.mul_def, h1, hτ1]
      · simp [Equiv.Perm.mul_def, h2, hτ2]
    have hinv : ∀ {σ : Equiv.Perm (Fin D)}, σ ∈ fib → σ.symm m₁ = y₁ ∧ σ.symm m₂ = y₂ →
        σ * τ ∈ fib ∧ (σ * τ).symm m₁ = x₁ ∧ (σ * τ).symm m₂ = x₂ := by
      intro σ hσ ⟨h1, h2⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [← hσ]
        ext z
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨τ t, (hτS t).mpr ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨τ.symm t, (hτS_symm t).mpr ht, by simp⟩
      · simp [Equiv.Perm.mul_def, h1, ← hτ1]
      · simp [Equiv.Perm.mul_def, h2, ← hτ2]
    refine Finset.card_bij' (fun σ _ ↦ σ * τ.symm) (fun σ _ ↦ σ * τ) ?_ ?_ ?_ ?_
    · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢; exact hmap hσ.1 hσ.2
    · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢; exact hinv hσ.1 hσ.2
    · intro σ _; ext x; simp
    · intro σ _; ext x; simp
  have hS_ge2 : 2 ≤ S₀.card := by
    have hsub : ({m₁, m₂} : Finset (Fin D)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hm, hcard] at this
    exact this
  have hoff_ne : offDiagS₀.Nonempty := by
    have hcard_off : offDiagS₀.card = S₀.card * S₀.card - S₀.card := Finset.offDiag_card S₀
    have hpos : 0 < offDiagS₀.card := by
      rw [hcard_off]
      have : S₀.card < S₀.card * S₀.card := lt_mul_self (by omega)
      omega
    exact Finset.card_pos.mp hpos
  obtain ⟨p₀, hp₀⟩ := hoff_ne
  have hdisj : Set.PairwiseDisjoint (offDiagS₀ : Set (Fin D × Fin D))
      (fun p ↦ fib.filter fun σ ↦ σ.symm m₁ = p.1 ∧ σ.symm m₂ = p.2) := by
    intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hp hq
    rw [Finset.mem_filter] at hp hq
    exact hpq (Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.symm.trans hq.2.2))
  have hcover_all : fib =
      offDiagS₀.biUnion fun p ↦ fib.filter fun σ ↦ σ.symm m₁ = p.1 ∧ σ.symm m₂ = p.2 := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_filter, offDiagS₀, Finset.mem_offDiag]
    constructor
    · intro hσ
      have hσ' : S₀.map σ.toEmbedding = S := (Finset.mem_filter.mp hσ).2
      have hm1' : σ.symm m₁ ∈ S₀ := by
        obtain ⟨x, hx, hxm⟩ := Finset.mem_map.mp (hσ'.symm ▸ hm₁)
        have : σ.symm m₁ = x := by simpa [Equiv.toEmbedding_apply] using congrArg σ.symm hxm.symm
        rwa [this]
      have hm2' : σ.symm m₂ ∈ S₀ := by
        obtain ⟨x, hx, hxm⟩ := Finset.mem_map.mp (hσ'.symm ▸ hm₂)
        have : σ.symm m₂ = x := by simpa [Equiv.toEmbedding_apply] using congrArg σ.symm hxm.symm
        rwa [this]
      exact ⟨(σ.symm m₁, σ.symm m₂), ⟨hm1', hm2', σ.symm.injective.ne hm⟩, hσ, rfl, rfl⟩
    · rintro ⟨_, _, hσ, _, _⟩; exact hσ
  have hcover_A : (fib.filter fun σ ↦ σ.symm m₁ ∈ A₀ ∧ σ.symm m₂ ∈ A₀) =
      offDiagA₀.biUnion fun p ↦ fib.filter fun σ ↦ σ.symm m₁ = p.1 ∧ σ.symm m₂ = p.2 := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_filter, offDiagA₀, Finset.mem_offDiag]
    constructor
    · intro ⟨hσ, h1, h2⟩
      exact ⟨(σ.symm m₁, σ.symm m₂), ⟨h1, h2, σ.symm.injective.ne hm⟩, hσ, rfl, rfl⟩
    · rintro ⟨p, ⟨h1, h2, _⟩, hσ, heq1, heq2⟩
      exact ⟨hσ, heq1 ▸ h1, heq2 ▸ h2⟩
  have hsub_off : offDiagA₀ ⊆ offDiagS₀ := Finset.offDiag_mono hAS
  have htot : fib.card =
      offDiagS₀.card * (fib.filter fun σ ↦ σ.symm m₁ = p₀.1 ∧ σ.symm m₂ = p₀.2).card := by
    conv_lhs => rw [hcover_all]
    rw [Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun p hp ↦ hfib_eq p p₀ hp hp₀, Finset.sum_const, smul_eq_mul]
  have hA : (fib.filter fun σ ↦ σ.symm m₁ ∈ A₀ ∧ σ.symm m₂ ∈ A₀).card =
      offDiagA₀.card * (fib.filter fun σ ↦ σ.symm m₁ = p₀.1 ∧ σ.symm m₂ = p₀.2).card := by
    rw [hcover_A, Finset.card_biUnion (hdisj.subset hsub_off),
      Finset.sum_congr rfl fun p hp ↦ hfib_eq p p₀ (hsub_off hp) hp₀, Finset.sum_const,
      smul_eq_mul]
  have hoffS_eq : offDiagS₀.card = S₀.card * (S₀.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hoffA_eq : offDiagA₀.card = A₀.card * (A₀.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [htot, hA, hoffS_eq, hoffA_eq]
  ring

/-- All fibers `{σ | S₀.map σ = S}` of equal cardinality `S.card = S₀.card` have the same size. -/
private theorem card_fiber_eq {S₀ S₁ S₂ : Finset (Fin D)}
    (h₁ : S₁.card = S₀.card) (h₂ : S₂.card = S₀.card) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin D) ↦ S₀.map σ.toEmbedding = S₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin D) ↦ S₀.map σ.toEmbedding = S₂).card := by
  have hc12 : S₁.card = S₂.card := h₁.trans h₂.symm
  have hc12c : S₁ᶜ.card = S₂ᶜ.card := by
    simp only [Finset.card_compl, hc12]
  let e₁ : {x : Fin D // x ∈ S₁} ≃ {x : Fin D // x ∈ S₂} :=
    Fintype.equivOfCardEq (by simp [hc12])
  let e₂ : {x : Fin D // x ∉ S₁} ≃ {x : Fin D // x ∉ S₂} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hc12])
  let τ : Equiv.Perm (Fin D) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  have hτmem : ∀ x, τ x ∈ S₂ ↔ x ∈ S₁ := by
    intro x
    by_cases hx : x ∈ S₁
    · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact ⟨fun _ ↦ hx, fun _ ↦ (e₁ ⟨x, hx⟩).2⟩
    · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      exact ⟨fun h ↦ absurd h (e₂ ⟨x, hx⟩).2, fun h ↦ absurd h hx⟩
  have hτmap : S₁.map τ.toEmbedding = S₂ := by
    ext y
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hτmem x).mpr hx
    · intro hy; exact ⟨τ.symm y, (hτmem (τ.symm y)).mp (by simpa using hy), by simp⟩
  have hτinvmap : S₂.map τ.symm.toEmbedding = S₁ := by
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hτmem (τ.symm y)).mp (by simpa using hy)
    · intro hx; exact ⟨τ x, (hτmem x).mpr hx, by simp⟩
  refine Finset.card_bij' (fun σ _ ↦ σ.trans τ) (fun σ _ ↦ σ.trans τ.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [← hτmap, ← hσ, Finset.map_map]
    rfl
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [← hτinvmap, ← hσ, Finset.map_map]
    rfl
  · intro σ _; ext x; simp
  · intro σ _; ext x; simp

end CombinatorialCounting

section TwoPermVariance

variable {D : ℕ}

/-- Exact negative covariance of two distinct shifts `k₁ ≠ k₂` in C-MinHash-$(\sigma,\pi)$
when `K ≤ D` and `0 < J < 1`. -/
theorem cMinHashTwoPerm_cov_lt_zero {K : ℕ} (hKD : K ≤ D)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) {v w : Fin D → Bool}
    (hJ0 : 0 < jaccardVec v w) (hJ1 : jaccardVec v w < 1) :
    covariance (mΩ := ⊤)
      (fun p ↦ collisionInd (cMinHashTwoPermVal (k₁.val + 1) p.1 p.2 v)
        (cMinHashTwoPermVal (k₁.val + 1) p.1 p.2 w))
      (fun p ↦ collisionInd (cMinHashTwoPermVal (k₂.val + 1) p.1 p.2 v)
        (cMinHashTwoPermVal (k₂.val + 1) p.1 p.2 w))
      (twoPermMeasure D) < 0 := by
  obtain ⟨ha_pos, ha_lt⟩ := commonCard_pos_and_lt_of_jaccardVec_mem_Ioo hJ0 hJ1
  let S₀ := support v ∪ support w
  let A₀ := support v ∩ support w
  let f := unionCard v w
  let a := commonCard v w
  have hf2 : 2 ≤ f := by omega
  have hf_pos : 0 < f := by omega
  have hfD : f ≤ D := unionCard_le_dim v w
  have hAS : A₀ ⊆ S₀ := Finset.inter_subset_union
  have hS₀card : S₀.card = f := (unionCard_eq v w).symm
  have hA₀card : A₀.card = a := (commonCard_eq v w).symm
  let X₁ : Equiv.Perm (Fin D) × Equiv.Perm (Fin D) → ℝ := fun p ↦
    collisionInd (cMinHashTwoPermVal (k₁.val + 1) p.1 p.2 v)
      (cMinHashTwoPermVal (k₁.val + 1) p.1 p.2 w)
  let X₂ : Equiv.Perm (Fin D) × Equiv.Perm (Fin D) → ℝ := fun p ↦
    collisionInd (cMinHashTwoPermVal (k₂.val + 1) p.1 p.2 v)
      (cMinHashTwoPermVal (k₂.val + 1) p.1 p.2 w)
  rw [twoPermMeasure_eq_discreteUniform, covariance_discreteUniform]
  have hm1 : ∫ p, X₁ p ∂(discreteUniform _) = (a : ℝ) / (f : ℝ) := by
    rw [← twoPermMeasure_eq_discreteUniform, cMinHashTwoPerm_collisionProb,
      jaccardVec_eq_div hf_pos]
  have hm2 : ∫ p, X₂ p ∂(discreteUniform _) = (a : ℝ) / (f : ℝ) := by
    rw [← twoPermMeasure_eq_discreteUniform, cMinHashTwoPerm_collisionProb,
      jaccardVec_eq_div hf_pos]
  rw [hm1, hm2]
  -- Compute E[X₁ * X₂] by conditioning on S = S₀.map σ and π
  let sets := (Finset.univ : Finset (Fin D)).powersetCard f
  let fib : Finset (Fin D) → Finset (Equiv.Perm (Fin D)) := fun S ↦
    Finset.univ.filter fun σ ↦ S₀.map σ.toEmbedding = S
  have hsets_ne : sets.Nonempty := by
    refine ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀card⟩⟩
  have hfib_all_eq : ∀ S ∈ sets, (fib S).card = (fib S₀).card := fun S hS ↦
    card_fiber_eq ((Finset.mem_powersetCard.mp hS).2.trans hS₀card.symm) rfl
  have hcover_σ : (Finset.univ : Finset (Equiv.Perm (Fin D))) = sets.biUnion fib := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, sets, Finset.mem_powersetCard, fib,
      Finset.mem_filter, true_and, true_iff]
    exact ⟨S₀.map σ.toEmbedding, ⟨Finset.subset_univ _, by simp [hS₀card]⟩, rfl⟩
  have hdisj_σ : Set.PairwiseDisjoint (sets : Set (Finset (Fin D))) fib := by
    intro S₁ _ S₂ _ hneS
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hneS (h₁.symm.trans h₂)
  have hcard_perm : Fintype.card (Equiv.Perm (Fin D)) = sets.card * (fib S₀).card := by
    rw [← Finset.card_univ, hcover_σ, Finset.card_biUnion hdisj_σ,
      Finset.sum_congr rfl fun S hS ↦ hfib_all_eq S hS, Finset.sum_const, smul_eq_mul]
  have hfibS₀_pos : 0 < (fib S₀).card := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    simp [Equiv.Perm.one_def]
  -- Express ∑ σ, ∑ π, X₁ (σ, π) * X₂ (σ, π) via fibers S ∈ sets
  have hsum_prod :
      ∑ p : Equiv.Perm (Fin D) × Equiv.Perm (Fin D), X₁ p * X₂ p =
        ∑ S ∈ sets, ∑ π : Equiv.Perm (Fin D), ∑ σ ∈ fib S, X₁ (σ, π) * X₂ (σ, π) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ σ : Equiv.Perm (Fin D), ∑ π : Equiv.Perm (Fin D), X₁ (σ, π) * X₂ (σ, π) =
        ∑ σ ∈ sets.biUnion fib, ∑ π : Equiv.Perm (Fin D), X₁ (σ, π) * X₂ (σ, π) := by
      rw [← hcover_σ]
    rw [h1, Finset.sum_biUnion hdisj_σ]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
  -- For fixed S ∈ sets and π, evaluate ∑ σ ∈ fib S, X₁ (σ, π) * X₂ (σ, π)
  have hfR_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  have hf1R_ne : ((f - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfixed_Sπ : ∀ S ∈ sets, ∀ π : Equiv.Perm (Fin D),
      ∑ σ ∈ fib S, X₁ (σ, π) * X₂ (σ, π) =
        ((fib S).card : ℝ) *
          (if ∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
              IsPermMin (shiftPerm (k₂.val + 1) π) S m
            then (a : ℝ) / (f : ℝ)
            else ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ))) := by
    intro S hS π
    have hScard : S.card = f := (Finset.mem_powersetCard.mp hS).2
    have hSne : S.Nonempty := Finset.card_pos.mp (hScard.symm ▸ hf_pos)
    obtain ⟨m₁, hm₁⟩ := exists_isPermMin (shiftPerm (k₁.val + 1) π) hSne
    obtain ⟨m₂, hm₂⟩ := exists_isPermMin (shiftPerm (k₂.val + 1) π) hSne
    have hchar : ∀ σ ∈ fib S,
        X₁ (σ, π) * X₂ (σ, π) = if σ.symm m₁ ∈ A₀ ∧ σ.symm m₂ ∈ A₀ then 1 else 0 := by
      intro σ hσ
      have hσS : S₀.map σ.toEmbedding = S := (Finset.mem_filter.mp hσ).2
      have hU : (support v).map σ.toEmbedding ∪ (support w).map σ.toEmbedding = S := by
        rw [← Finset.map_union, hσS]
      have hI : (support v).map σ.toEmbedding ∩ (support w).map σ.toEmbedding =
          A₀.map σ.toEmbedding := by
        rw [← Finset.map_inter]
      have h1 : cMinHashTwoPermVal (k₁.val + 1) σ π v = cMinHashTwoPermVal (k₁.val + 1) σ π w ↔
          σ.symm m₁ ∈ A₀ := by
        have := minHash_eq_iff_mem_inter_of_isPermMin
          (A := (support v).map σ.toEmbedding) (B := (support w).map σ.toEmbedding)
          (hU.symm ▸ hm₁)
        rw [hI] at this
        rw [cMinHashTwoPermVal_eq, cMinHashTwoPermVal_eq]
        simpa [Finset.mem_map, Equiv.toEmbedding_apply, ← Equiv.eq_symm_apply] using this
      have h2 : cMinHashTwoPermVal (k₂.val + 1) σ π v = cMinHashTwoPermVal (k₂.val + 1) σ π w ↔
          σ.symm m₂ ∈ A₀ := by
        have := minHash_eq_iff_mem_inter_of_isPermMin
          (A := (support v).map σ.toEmbedding) (B := (support w).map σ.toEmbedding)
          (hU.symm ▸ hm₂)
        rw [hI] at this
        rw [cMinHashTwoPermVal_eq, cMinHashTwoPermVal_eq]
        simpa [Finset.mem_map, Equiv.toEmbedding_apply, ← Equiv.eq_symm_apply] using this
      simp only [X₁, X₂, collisionInd_eq_ite, h1, h2]
      by_cases ha1 : σ.symm m₁ ∈ A₀ <;> by_cases ha2 : σ.symm m₂ ∈ A₀ <;> simp [ha1, ha2]
    rw [Finset.sum_congr rfl hchar, Finset.sum_boole]
    by_cases hsame : ∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
        IsPermMin (shiftPerm (k₂.val + 1) π) S m
    · simp only [hsame, ↓reduceIte]
      obtain ⟨m, hm1', hm2'⟩ := hsame
      have h1eq : m₁ = m := isPermMin_unique hm₁ hm1'
      have h2eq : m₂ = m := isPermMin_unique hm₂ hm2'
      rw [h1eq, h2eq]
      have hfilt : (fib S).filter (fun σ ↦ σ.symm m ∈ A₀ ∧ σ.symm m ∈ A₀) =
          (fib S).filter (fun σ ↦ σ.symm m ∈ A₀) := by
        ext σ; simp
      rw [hfilt]
      have hcnt := card_fiber_mem_same hAS (hScard.trans hS₀card.symm) hm1'.1
      rw [hS₀card, hA₀card] at hcnt
      have hcntR : (f : ℝ) * (((fib S).filter fun σ ↦ σ.symm m ∈ A₀).card : ℝ) =
          (a : ℝ) * ((fib S).card : ℝ) := by exact_mod_cast hcnt
      rw [mul_div_assoc', eq_div_iff hfR_ne]
      linarith
    · simp only [hsame, ↓reduceIte]
      have hm12 : m₁ ≠ m₂ := fun heq ↦ hsame ⟨m₁, hm₁, heq ▸ hm₂⟩
      have hcnt := card_fiber_mem_diff hAS (hScard.trans hS₀card.symm) hm₁.1 hm₂.1 hm12
      rw [hS₀card, hA₀card] at hcnt
      have hcntR : (f : ℝ) * ((f - 1 : ℕ) : ℝ) *
          (((fib S).filter fun σ ↦ σ.symm m₁ ∈ A₀ ∧ σ.symm m₂ ∈ A₀).card : ℝ) =
          (a : ℝ) * ((a - 1 : ℕ) : ℝ) * ((fib S).card : ℝ) := by exact_mod_cast hcnt
      rw [mul_div_assoc', eq_div_iff (mul_ne_zero hfR_ne hf1R_ne)]
      linarith
  -- Compute E[X₁ * X₂] in terms of p_same = avg_{S ∈ sets} (2r / (f(f+r)))
  let pS : Finset (Fin D) → ℝ := fun S ↦
    ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
        ∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
          IsPermMin (shiftPerm (k₂.val + 1) π) S m).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin D)) : ℝ)
  have hPne : (Fintype.card (Equiv.Perm (Fin D)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsets_ne_R : (sets.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hsets_ne).ne'
  have hfibS₀_ne_R : ((fib S₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfibS₀_pos.ne'
  have hEX1X2 : ∫ p, X₁ p * X₂ p ∂(discreteUniform _) =
      (sets.card : ℝ)⁻¹ * ∑ S ∈ sets,
        (pS S * ((a : ℝ) / (f : ℝ)) +
          (1 - pS S) * (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ)))) := by
    rw [integral_discreteUniform, hsum_prod, Fintype.card_prod]
    have hinner_S : ∀ S ∈ sets,
        ∑ π : Equiv.Perm (Fin D), ∑ σ ∈ fib S, X₁ (σ, π) * X₂ (σ, π) =
          ((fib S₀).card : ℝ) * (Fintype.card (Equiv.Perm (Fin D)) : ℝ) *
            (pS S * ((a : ℝ) / (f : ℝ)) +
              (1 - pS S) * (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ)))) := by
      intro S hS
      rw [Finset.sum_congr rfl fun π _ ↦ hfixed_Sπ S hS π, ← Finset.mul_sum, hfib_all_eq S hS]
      let P := Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
        ∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
          IsPermMin (shiftPerm (k₂.val + 1) π) S m
      have hsplit :
          ∑ π : Equiv.Perm (Fin D),
            (if ∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
                IsPermMin (shiftPerm (k₂.val + 1) π) S m
              then (a : ℝ) / (f : ℝ)
              else ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ))) =
          (P.card : ℝ) * ((a : ℝ) / (f : ℝ)) +
            ((Fintype.card (Equiv.Perm (Fin D)) : ℝ) - (P.card : ℝ)) *
              (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ))) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hcompl : (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
            ¬∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
              IsPermMin (shiftPerm (k₂.val + 1) π) S m).card + P.card =
            Fintype.card (Equiv.Perm (Fin D)) := by
          have hdisjP : Disjoint
              (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
                ¬∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
                  IsPermMin (shiftPerm (k₂.val + 1) π) S m) P := by
            rw [Finset.disjoint_left]
            intro π h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hunionP :
              (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
                ¬∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
                  IsPermMin (shiftPerm (k₂.val + 1) π) S m) ∪ P = Finset.univ := by
            ext π
            simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (em _).symm
          rw [← Finset.card_union_of_disjoint hdisjP, hunionP, Finset.card_univ]
        have hcomplR : ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
            ¬∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
              IsPermMin (shiftPerm (k₂.val + 1) π) S m).card : ℝ) =
            (Fintype.card (Equiv.Perm (Fin D)) : ℝ) - (P.card : ℝ) := by
          have : ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
              ¬∃ m, IsPermMin (shiftPerm (k₁.val + 1) π) S m ∧
                IsPermMin (shiftPerm (k₂.val + 1) π) S m).card : ℝ) + (P.card : ℝ) =
              (Fintype.card (Equiv.Perm (Fin D)) : ℝ) := by exact_mod_cast hcompl
          linarith
        rw [hcomplR]
      rw [hsplit]
      dsimp only [pS]
      field_simp [hPne]
      ring
    rw [Finset.sum_congr rfl hinner_S, ← Finset.mul_sum, hcard_perm]
    push_cast
    rw [← mul_assoc]
    congr 1
    field_simp [hsets_ne_R, hfibS₀_ne_R]
  rw [hEX1X2]
  -- Show each pS S ≤ 1/f and at least one S has pS S < 1/f
  have hpS_le : ∀ S ∈ sets, pS S ≤ 1 / (f : ℝ) := by
    intro S hS
    have hScard : S.card = f := (Finset.mem_powersetCard.mp hS).2
    rw [show pS S = _ from prob_same_argmin_given_set hKD hne hScard hf_pos]
    set r := (S.map (circShift D (k₁.val + 1)).symm.toEmbedding \
      S.map (circShift D (k₂.val + 1)).symm.toEmbedding).card
    have hr_le : r ≤ f := by
      have := Finset.card_le_card
        (Finset.sdiff_subset (s := S.map (circShift D (k₁.val + 1)).symm.toEmbedding)
          (t := S.map (circShift D (k₂.val + 1)).symm.toEmbedding))
      simpa [Finset.card_map, hScard] using this
    have hfR_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
    have hfr_pos : (0 : ℝ) < (f : ℝ) + (r : ℝ) :=
      add_pos_of_pos_of_nonneg hfR_pos (Nat.cast_nonneg r)
    rw [div_le_div_iff₀ (mul_pos hfR_pos hfr_pos) hfR_pos]
    have hrR : (r : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr hr_le
    nlinarith
  obtain ⟨S_wit, hSwit_card, hSwit_lt⟩ := exists_subset_card_eq_sdiff_lt hKD hne hf2 hfD
  have hSwit_mem : S_wit ∈ sets :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSwit_card⟩
  have hpS_wit_lt : pS S_wit < 1 / (f : ℝ) := by
    rw [show pS S_wit = _ from prob_same_argmin_given_set hKD hne hSwit_card hf_pos]
    set r := (S_wit.map (circShift D (k₁.val + 1)).symm.toEmbedding \
      S_wit.map (circShift D (k₂.val + 1)).symm.toEmbedding).card
    have hfR_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
    have hfr_pos : (0 : ℝ) < (f : ℝ) + (r : ℝ) :=
      add_pos_of_pos_of_nonneg hfR_pos (Nat.cast_nonneg r)
    rw [div_lt_div_iff₀ (mul_pos hfR_pos hfr_pos) hfR_pos]
    have hrR : (r : ℝ) < (f : ℝ) := Nat.cast_lt.mpr hSwit_lt
    nlinarith
  have hp_avg_lt : (sets.card : ℝ)⁻¹ * ∑ S ∈ sets, pS S < 1 / (f : ℝ) := by
    have hsum_lt : ∑ S ∈ sets, pS S < ∑ _S ∈ sets, (1 / (f : ℝ)) :=
      Finset.sum_lt_sum hpS_le ⟨S_wit, hSwit_mem, hpS_wit_lt⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hpos : (0 : ℝ) < (sets.card : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hsets_ne))
    have := mul_lt_mul_of_pos_left hsum_lt hpos
    simpa [hsets_ne_R] using this
  -- Rewrite covariance cleanly in terms of p_avg - 1/f
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ a)
  have hf1 : ((f - 1 : ℕ) : ℝ) = (f : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ f)
  have halg : ∀ x : ℝ,
      x * ((a : ℝ) / (f : ℝ)) +
        (1 - x) * (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ))) -
        ((a : ℝ) / (f : ℝ)) * ((a : ℝ) / (f : ℝ)) =
      ((a : ℝ) * ((f : ℝ) - (a : ℝ))) / ((f : ℝ) * ((f : ℝ) - 1)) * (x - 1 / (f : ℝ)) := by
    intro x
    rw [ha1, hf1]
    have hf1ne : (f : ℝ) - 1 ≠ 0 := by rw [← hf1]; exact hf1R_ne
    field_simp [hfR_ne, hf1ne]
    ring
  have hcov_eq :
      (sets.card : ℝ)⁻¹ * ∑ S ∈ sets,
        (pS S * ((a : ℝ) / (f : ℝ)) +
          (1 - pS S) * (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ)))) -
        ((a : ℝ) / (f : ℝ)) * ((a : ℝ) / (f : ℝ)) =
      ((a : ℝ) * ((f : ℝ) - (a : ℝ))) / ((f : ℝ) * ((f : ℝ) - 1)) *
        (((sets.card : ℝ)⁻¹ * ∑ S ∈ sets, pS S) - 1 / (f : ℝ)) := by
    have hsum_alg :
        ∑ S ∈ sets,
          (pS S * ((a : ℝ) / (f : ℝ)) +
            (1 - pS S) * (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ))) -
            ((a : ℝ) / (f : ℝ)) * ((a : ℝ) / (f : ℝ))) =
        ((a : ℝ) * ((f : ℝ) - (a : ℝ))) / ((f : ℝ) * ((f : ℝ) - 1)) *
          ∑ S ∈ sets, (pS S - 1 / (f : ℝ)) := by
      simp_rw [halg, ← Finset.mul_sum]
    have h1 :
        (sets.card : ℝ)⁻¹ * ∑ S ∈ sets,
          (pS S * ((a : ℝ) / (f : ℝ)) +
            (1 - pS S) * (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ))) -
            ((a : ℝ) / (f : ℝ)) * ((a : ℝ) / (f : ℝ))) =
        (sets.card : ℝ)⁻¹ * ∑ S ∈ sets,
          (pS S * ((a : ℝ) / (f : ℝ)) +
            (1 - pS S) * (((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((f : ℝ) * ((f - 1 : ℕ) : ℝ)))) -
          ((a : ℝ) / (f : ℝ)) * ((a : ℝ) / (f : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hsets_ne_R, one_mul]
    have h2 :
        (sets.card : ℝ)⁻¹ * ∑ S ∈ sets, (pS S - 1 / (f : ℝ)) =
          ((sets.card : ℝ)⁻¹ * ∑ S ∈ sets, pS S) - 1 / (f : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hsets_ne_R, one_mul]
    rw [← h1, hsum_alg, ← mul_assoc, mul_comm ((sets.card : ℝ)⁻¹), mul_assoc, h2]
  rw [hcov_eq]
  have hcoef_pos : 0 < ((a : ℝ) * ((f : ℝ) - (a : ℝ))) / ((f : ℝ) * ((f : ℝ) - 1)) := by
    have haR_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
    have hfaR_pos : (0 : ℝ) < (f : ℝ) - (a : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr ha_lt)
    have hfR_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
    have hf1_pos : (0 : ℝ) < (f : ℝ) - 1 := by
      have : (1 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 1 < f)
      linarith
    exact div_pos (mul_pos haR_pos hfaR_pos) (mul_pos hfR_pos hf1_pos)
  exact mul_neg_of_pos_of_neg hcoef_pos (sub_neg.mpr hp_avg_lt)

/-- **Theorem 2.1 (``, sharp repaired form)**:
For all binary vectors `\bm v, \bm w \in \{0,1\}^D` with `J(\bm v, \bm w) \in (0, 1)` and
`2 \le K \le D`, the two-permutation C-MinHash-$(\sigma,\pi)$ estimator has strictly smaller
variance than classical MinHash. -/
theorem cMinHashTwoPerm_variance_lt_minHash {K : ℕ} (hK2 : 2 ≤ K) (hKD : K ≤ D)
    {v w : Fin D → Bool} (hJ0 : 0 < jaccardVec v w) (hJ1 : jaccardVec v w < 1) :
    variance (mΩ := ⊤) (cMinHashTwoPermEstimator K v w) (twoPermMeasure D) <
      variance (mΩ := ⊤) (minHashEstimator K v w) (minHashMeasure D K) := by
  have hK : 0 < K := by omega
  rw [minHashEstimator_variance hK v w]
  let _ : MeasurableSpace (Equiv.Perm (Fin D) × Equiv.Perm (Fin D)) := ⊤
  rw [twoPermMeasure_eq_discreteUniform]
  have _ : IsProbabilityMeasure (discreteUniform (Equiv.Perm (Fin D) × Equiv.Perm (Fin D))) :=
    isProbabilityMeasure_discreteUniform _
  let X : Fin K → Equiv.Perm (Fin D) × Equiv.Perm (Fin D) → ℝ := fun k p ↦
    collisionInd (cMinHashTwoPermVal (k.val + 1) p.1 p.2 v)
      (cMinHashTwoPermVal (k.val + 1) p.1 p.2 w)
  have hfun : cMinHashTwoPermEstimator K v w =
      fun p ↦ (1 / (K : ℝ)) * ∑ k : Fin K, X k p := by
    funext p; exact cMinHashTwoPermEstimator_apply K v w p
  rw [hfun, variance_const_mul, variance_fun_sum (fun k ↦ memLp_discreteUniform (X k))]
  have hdiag : ∀ k : Fin K,
      covariance (mΩ := ⊤) (X k) (X k) (discreteUniform _) =
        jaccardVec v w * (1 - jaccardVec v w) := by
    intro k
    rw [covariance_discreteUniform]
    have hsq : (fun p ↦ X k p * X k p) = X k := by
      funext p
      simpa [sq] using collisionInd_sq (cMinHashTwoPermVal (k.val + 1) p.1 p.2 v)
        (cMinHashTwoPermVal (k.val + 1) p.1 p.2 w)
    have hmean : ∫ p, X k p ∂(discreteUniform _) = jaccardVec v w := by
      rw [← twoPermMeasure_eq_discreteUniform]
      exact cMinHashTwoPerm_collisionProb (k.val + 1) v w
    rw [hsq, hmean]
    ring
  have hoff : ∀ k₁ k₂ : Fin K,
      covariance (mΩ := ⊤) (X k₁) (X k₂) (discreteUniform _) ≤
        if k₁ = k₂ then jaccardVec v w * (1 - jaccardVec v w) else 0 := by
    intro k₁ k₂
    by_cases h : k₁ = k₂
    · subst h; simp [hdiag]
    · simp only [h, ↓reduceIte]
      rw [← twoPermMeasure_eq_discreteUniform]
      exact le_of_lt (cMinHashTwoPerm_cov_lt_zero hKD h hJ0 hJ1)
  have h01 : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := by simp
  have hsum_lt :
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, covariance (mΩ := ⊤) (X k₁) (X k₂) (discreteUniform _) <
        ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          if k₁ = k₂ then jaccardVec v w * (1 - jaccardVec v w) else 0 := by
    refine Finset.sum_lt_sum (fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ hoff k₁ k₂) ?_
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.sum_lt_sum (fun k₂ _ ↦ hoff _ k₂) ?_⟩
    refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [h01, ↓reduceIte]
    rw [← twoPermMeasure_eq_discreteUniform]
    exact cMinHashTwoPerm_cov_lt_zero hKD h01 hJ0 hJ1
  have hrhs :
      (1 / (K : ℝ)) ^ 2 *
          (∑ k₁ : Fin K, ∑ k₂ : Fin K,
            if k₁ = k₂ then jaccardVec v w * (1 - jaccardVec v w) else 0) =
        jaccardVec v w * (1 - jaccardVec v w) / (K : ℝ) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp [hKR]
  rw [← hrhs]
  have hsq_pos : 0 < (1 / (K : ℝ)) ^ 2 := by positivity
  exact mul_lt_mul_of_pos_left hsum_lt hsq_pos

/-- When `K = 1`, two-permutation C-MinHash-$(\sigma,\pi)$ and classical MinHash have equal
variance for all binary vectors `\bm v, \bm w`. -/
theorem cMinHashTwoPerm_variance_eq_minHash_of_K_eq_one (v w : Fin D → Bool) :
    variance (mΩ := ⊤) (cMinHashTwoPermEstimator 1 v w) (twoPermMeasure D) =
      variance (mΩ := ⊤) (minHashEstimator 1 v w) (minHashMeasure D 1) := by
  rw [minHashEstimator_variance (by omega : 0 < 1) v w]
  rw [twoPermMeasure_eq_discreteUniform, variance_discreteUniform]
  have hfun : cMinHashTwoPermEstimator 1 v w = fun p ↦
      collisionInd (cMinHashTwoPermVal 1 p.1 p.2 v) (cMinHashTwoPermVal 1 p.1 p.2 w) := by
    funext p
    simp [cMinHashTwoPermEstimator_apply]
  rw [hfun]
  have hmean : ∫ p : Equiv.Perm (Fin D) × Equiv.Perm (Fin D),
      collisionInd (cMinHashTwoPermVal 1 p.1 p.2 v) (cMinHashTwoPermVal 1 p.1 p.2 w)
        ∂(discreteUniform _) = jaccardVec v w := by
    rw [← twoPermMeasure_eq_discreteUniform]
    exact cMinHashTwoPerm_collisionProb 1 v w
  have hsq' : ∫ p : Equiv.Perm (Fin D) × Equiv.Perm (Fin D),
      (collisionInd (cMinHashTwoPermVal 1 p.1 p.2 v) (cMinHashTwoPermVal 1 p.1 p.2 w)) ^ 2
        ∂(discreteUniform _) =
      ∫ p : Equiv.Perm (Fin D) × Equiv.Perm (Fin D),
        collisionInd (cMinHashTwoPermVal 1 p.1 p.2 v) (cMinHashTwoPermVal 1 p.1 p.2 w)
          ∂(discreteUniform _) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    exact collisionInd_sq _ _
  rw [hsq', hmean]
  norm_num
  ring

/-- Non-strict variance dominance of C-MinHash-$(\sigma,\pi)$ over classical MinHash for all
`1 \le K \le D` and all binary vectors `\bm v, \bm w`. -/
theorem cMinHashTwoPerm_variance_le_minHash {K : ℕ} (hK : 1 ≤ K) (hKD : K ≤ D)
    (v w : Fin D → Bool) :
    variance (mΩ := ⊤) (cMinHashTwoPermEstimator K v w) (twoPermMeasure D) ≤
      variance (mΩ := ⊤) (minHashEstimator K v w) (minHashMeasure D K) := by
  by_cases hK1 : K = 1
  · subst hK1
    exact le_of_eq (cMinHashTwoPerm_variance_eq_minHash_of_K_eq_one v w)
  · have hK2 : 2 ≤ K := by omega
    by_cases hJ0 : jaccardVec v w = 0
    · rw [minHashEstimator_variance (by omega) v w, hJ0]
      simp only [zero_mul, zero_div]
      have ha0 : commonCard v w = 0 := by
        by_contra h
        have hpos : 0 < commonCard v w := Nat.pos_of_ne_zero h
        have hfpos : 0 < unionCard v w := lt_of_lt_of_le hpos (commonCard_le_unionCard v w)
        rw [jaccardVec_eq_div hfpos] at hJ0
        have := div_pos (Nat.cast_pos.mpr hpos : (0 : ℝ) < commonCard v w)
          (Nat.cast_pos.mpr hfpos : (0 : ℝ) < unionCard v w)
        linarith
      have hdisj : Disjoint (support v) (support w) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (commonCard_eq v w ▸ ha0))
      have hconst : cMinHashTwoPermEstimator K v w = 0 := by
        funext ⟨σ, π⟩
        rw [cMinHashTwoPermEstimator_apply]
        have hzero : ∀ k : Fin K,
            collisionInd (cMinHashTwoPermVal (k.val + 1) σ π v)
              (cMinHashTwoPermVal (k.val + 1) σ π w) = 0 := by
          intro k
          rw [collisionInd_eq_ite]
          refine ite_eq_right fun heq ↦ ?_
          have hfne : (support v ∪ support w).Nonempty := by
            by_contra hemp
            have h0 : support v ∪ support w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
            have hvw := Finset.union_eq_empty.mp h0
            have : jaccardVec v w = 1 := by
              rw [jaccardVec_eq_ratCast, hvw.1, hvw.2]; simp
            linarith
          obtain ⟨m, hm⟩ := exists_isPermMin (σ.trans (shiftPerm (k.val + 1) π)) hfne
          rw [cMinHashTwoPermVal_eq_minHash, cMinHashTwoPermVal_eq_minHash,
            minHash_eq_iff_mem_inter_of_isPermMin hm] at heq
          exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp heq).1
            (Finset.mem_inter.mp heq).2
        simp [hzero]
      rw [hconst, variance_zero]
    · by_cases hJ1 : jaccardVec v w = 1
      · rw [minHashEstimator_variance (by omega) v w, hJ1]
        simp only [sub_self, mul_zero, zero_div]
        have hsup : support v = support w := by
          have hjq : Cslib.Probability.jaccard (support v) (support w) = 1 := by
            rw [jaccardVec_eq_ratCast] at hJ1
            exact_mod_cast hJ1
          exact Cslib.Probability.jaccard_eq_one_iff.mp hjq
        have hconst : cMinHashTwoPermEstimator K v w = fun _ ↦ 1 := by
          funext ⟨σ, π⟩
          rw [cMinHashTwoPermEstimator_apply]
          have hone : ∀ k : Fin K,
              collisionInd (cMinHashTwoPermVal (k.val + 1) σ π v)
                (cMinHashTwoPermVal (k.val + 1) σ π w) = 1 := by
            intro k
            rw [collisionInd_eq_ite, cMinHashTwoPermVal_eq, cMinHashTwoPermVal_eq, hsup]
            simp
          simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
          have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hKR]
        rw [twoPermMeasure_eq_discreteUniform, variance_discreteUniform, hconst]
        simp only [one_pow, integral_discreteUniform, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
        have hPne : (Fintype.card (Equiv.Perm (Fin D) × Equiv.Perm (Fin D)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [inv_mul_cancel₀ hPne, one_pow, sub_self]
      · have h0 : 0 < jaccardVec v w := lt_of_le_of_ne (jaccardVec_nonneg v w) (Ne.symm hJ0)
        have h1 : jaccardVec v w < 1 := lt_of_le_of_ne (jaccardVec_le_one v w) hJ1
        exact le_of_lt (cMinHashTwoPerm_variance_lt_minHash hK2 hKD h0 h1)

/-- Counterexample to the literal statement of Theorem 2.1 (``,
`main.tex:215-217`) when `K = 1` is not excluded: for `D = 2`, `K = 1`, `v = (1, 1)`, `w = (1, 0)`,
we have `K \le D` and `J(v, w) = 1/2 \in (0, 1)`, yet
`\mathrm{Var}[\hat J_{\sigma,\pi}] = \mathrm{Var}[\hat J_{MH}]` (strict `<` fails). -/
theorem theorem_two_perm_strict_fails_at_K_one :
    ∃ (D K : ℕ) (v w : Fin D → Bool),
      1 ≤ K ∧ K ≤ D ∧ 0 < jaccardVec v w ∧ jaccardVec v w < 1 ∧
      variance (mΩ := ⊤) (cMinHashTwoPermEstimator K v w) (twoPermMeasure D) =
        variance (mΩ := ⊤) (minHashEstimator K v w) (minHashMeasure D K) := by
  let v : Fin 2 → Bool := fun _ ↦ true
  let w : Fin 2 → Bool := fun i ↦ decide (i.val = 0)
  have hf : unionCard v w = 2 := by
    rw [unionCard_eq, support_eq_filter, support_eq_filter]
    decide
  have ha : commonCard v w = 1 := by
    rw [commonCard_eq, support_eq_filter, support_eq_filter]
    decide
  have hJ : jaccardVec v w = 1 / 2 := by
    rw [jaccardVec_eq_div (by omega : 0 < unionCard v w), ha, hf]
    norm_num
  refine ⟨2, 1, v, w, le_rfl, by omega, by linarith, by linarith,
    cMinHashTwoPerm_variance_eq_minHash_of_K_eq_one v w⟩

end TwoPermVariance

end Papers.arxiv_2109_04595
