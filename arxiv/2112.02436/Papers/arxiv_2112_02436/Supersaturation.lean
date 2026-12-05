module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "On the
   number of high-dimensional partitions", arXiv:2112.02436v2 (updated 2024-01-21),
   https://arxiv.org/abs/2112.02436v2, DOI: https://doi.org/10.1112/plms.12586. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Order.Chain.PosetContainer
public import Papers.arxiv_2112_02436.LayerMatchings

import Mathlib.Tactic.Positivity

/-!
# Comparable-Pair Supersaturation in Finite Box Posets $[n]^D$

Formalizes the chain decomposition and comparable-pair supersaturation results of Section 2.1 of
Pohoata–Zakharov (`arXiv:2112.02436v2`), building on `Papers.arxiv_2112_02436.LayerMatchings` and
`PaperLib.Order.Chain.PosetContainer`:

1. **Chain decomposition forest and chain-count bound
   (`ReachesAlong`, `IsChainRoot`, `chainRoots`, `chainOfRoot`, `existsUnique_chainRoot`,
   `card_chainRoots_eq`, `card_chainRoots_eq_middle_split`, `card_chainRoots_le_middleLayer`)**:
   Constructs the directed path-forest induced by any `IsLayerMatchingFamily D n M`, proves
   unique chain-root decomposition of `Fin D → Fin n`, establishes the exact chain-root count and
   middle-layer split formula, and proves the chain-count upper bound
   $\#(\mathrm{chainRoots}\; M) \le (1 + 3n/D) N_{n, D}$.
2. **Saturated-path marginal bound, pigeonhole, and comparable-pair supersaturation
   (`card_rankGapComparablePairs_ge`, `card_comparablePairs_ge_of_card_ge`,
   `not_card_comparablePairs_ge_at_zero`, `exists_nontrivial_supersaturation_witness`,
   `exists_nontrivial_reachesAlong_isChainRoot_separation`)**:
   Establishes the conditional prefix-cut / product-marginal upper bound $a! (n/D)^a$ for
   reachability across rank gap $\ge a$, and deduces for all $1 \le n$, $1 \le D$, and
   $b \in \mathbb{R}$ both the weak-order rank-gap supersaturation bound (for all
   $a \in \mathbb{N}$) and strict comparable-pair supersaturation on `Order.comparablePairs X`
   (for all $1 \le a$), together with non-vacuity witnesses and a sharpness witness showing that
   the positivity hypothesis $a \ge 1$ of Theorem 2.1 cannot be dropped for strict comparable
   pairs.

## Main declarations

- `Papers.arxiv_2112_02436.ReachesAlong`, `Papers.arxiv_2112_02436.IsChainRoot`,
  `Papers.arxiv_2112_02436.chainRoots`, `Papers.arxiv_2112_02436.chainOfRoot`,
  `Papers.arxiv_2112_02436.existsUnique_chainRoot`, `Papers.arxiv_2112_02436.card_chainRoots_eq`,
  `Papers.arxiv_2112_02436.card_chainRoots_eq_middle_split`,
  `Papers.arxiv_2112_02436.card_chainRoots_le_middleLayer`
- `Papers.arxiv_2112_02436.card_rankGapComparablePairs_ge`,
  `Papers.arxiv_2112_02436.card_comparablePairs_ge_of_card_ge`
- `Papers.arxiv_2112_02436.not_card_comparablePairs_ge_at_zero`,
  `Papers.arxiv_2112_02436.exists_nontrivial_supersaturation_witness`,
  `Papers.arxiv_2112_02436.exists_nontrivial_reachesAlong_isChainRoot_separation`

## Source correspondence

Source file: `main.tex`:

- `main.tex:289–298` (Equation (2.8), chain decomposition from layer matchings and chain-count
  bound): `Papers.arxiv_2112_02436.ReachesAlong`, `Papers.arxiv_2112_02436.IsChainRoot`,
  `Papers.arxiv_2112_02436.chainRoots`, `Papers.arxiv_2112_02436.chainOfRoot`,
  `Papers.arxiv_2112_02436.existsUnique_chainRoot`, `Papers.arxiv_2112_02436.card_chainRoots_eq`,
  `Papers.arxiv_2112_02436.card_chainRoots_eq_middle_split`,
  `Papers.arxiv_2112_02436.card_chainRoots_le_middleLayer`.
- `main.tex:158–160, 299–330` (Theorem 2.1, pigeonhole lower bound, saturated-path marginal bound
  `main.tex:301–308`, and weak rank-gap inequality `main.tex:327`):
  `Papers.arxiv_2112_02436.card_rankGapComparablePairs_ge`,
  `Papers.arxiv_2112_02436.card_comparablePairs_ge_of_card_ge`,
  `Papers.arxiv_2112_02436.not_card_comparablePairs_ge_at_zero`.
-/

@[expose] public section

open scoped BigOperators Finset Nat

namespace Papers.arxiv_2112_02436

/-! ### 1. Chain decomposition forest, chain-root count, and deterministic pigeonhole -/

/-- Directed reachability `x →* y` along a layer matching family `M`: `x ≤ y` and there exists a
sequence `z` from `x` to `y` following edges `(z t, z (t + 1)) ∈ M (boxRank x + t)`. -/
def ReachesAlong {D n : ℕ} (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (x y : Fin D → Fin n) : Prop :=
  x ≤ y ∧ ∃ z : ℕ → (Fin D → Fin n),
    z 0 = x ∧ z (boxRank y - boxRank x) = y ∧
    ∀ t < boxRank y - boxRank x, (z t, z (t + 1)) ∈ M (boxRank x + t)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.ReachesAlong`. -/
theorem reachesAlong_def {D n : ℕ} (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (x y : Fin D → Fin n) :
    ReachesAlong M x y =
      (x ≤ y ∧ ∃ z : ℕ → (Fin D → Fin n),
        z 0 = x ∧ z (boxRank y - boxRank x) = y ∧
        ∀ t < boxRank y - boxRank x, (z t, z (t + 1)) ∈ M (boxRank x + t)) := rfl

@[grind =]
theorem reachesAlong_iff {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {x y : Fin D → Fin n} :
    ReachesAlong M x y ↔
      x ≤ y ∧ ∃ z : ℕ → (Fin D → Fin n),
        z 0 = x ∧ z (boxRank y - boxRank x) = y ∧
        ∀ t < boxRank y - boxRank x, (z t, z (t + 1)) ∈ M (boxRank x + t) := Iff.rfl

/-- `ReachesAlong M` is reflexive. -/
@[simp]
theorem reachesAlong_refl {D n : ℕ} (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (x : Fin D → Fin n) : ReachesAlong M x x :=
  ⟨le_rfl, fun _ ↦ x, rfl, rfl, fun _ ht ↦ by omega⟩

/-- Every `ReachesAlong M x y` pair satisfies `x ≤ y`. -/
theorem ReachesAlong.le {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {x y : Fin D → Fin n} (h : ReachesAlong M x y) : x ≤ y := h.1

/-- `ReachesAlong M` is antisymmetric. -/
theorem reachesAlong_antisymm {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {x y : Fin D → Fin n} (hxy : ReachesAlong M x y) (hyx : ReachesAlong M y x) : x = y :=
  le_antisymm hxy.le hyx.le

/-- Equal-rank elements related by `ReachesAlong M` coincide. -/
theorem ReachesAlong.eq_of_boxRank_eq {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))} {x y : Fin D → Fin n}
    (h : ReachesAlong M x y) (hr : boxRank x = boxRank y) : x = y := by
  obtain ⟨-, z, hz0, hzs, -⟩ := h
  rw [hr, Nat.sub_self, hz0] at hzs
  exact hzs

/-- `ReachesAlong M` is transitive. -/
theorem ReachesAlong.trans {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {x y w : Fin D → Fin n} (hxy : ReachesAlong M x y) (hyw : ReachesAlong M y w) :
    ReachesAlong M x w := by
  obtain ⟨hle₁, z₁, hz₁0, hz₁s, hz₁e⟩ := hxy
  obtain ⟨hle₂, z₂, hz₂0, hz₂s, hz₂e⟩ := reachesAlong_iff.mp hyw
  have hr₁ : boxRank x ≤ boxRank y := boxRank_mono hle₁
  have hr₂ : boxRank y ≤ boxRank w := boxRank_mono hle₂
  set s₁ := boxRank y - boxRank x
  set s₂ := boxRank w - boxRank y
  have hs_sum : boxRank w - boxRank x = s₁ + s₂ := by omega
  let z : ℕ → (Fin D → Fin n) := fun t ↦ if t ≤ s₁ then z₁ t else z₂ (t - s₁)
  refine ⟨hle₁.trans hle₂, z, by simp [z, hz₁0], ?_, fun t ht ↦ ?_⟩
  · rw [hs_sum]
    by_cases hs₂0 : s₂ = 0
    · simp only [z, hs₂0, Nat.add_zero, le_rfl, ↓reduceIte, hz₁s]
      exact ReachesAlong.eq_of_boxRank_eq hyw (by omega)
    · simp [z, show ¬ s₁ + s₂ ≤ s₁ by omega, hz₂s]
  · rw [hs_sum] at ht
    by_cases hlt : t < s₁
    · simpa only [z, hlt.le, show t + 1 ≤ s₁ from hlt, ↓reduceIte] using hz₁e t hlt
    · have hnot' : ¬ t + 1 ≤ s₁ := by omega
      have hidx : boxRank x + t = boxRank y + (t - s₁) := by omega
      by_cases heq : t = s₁
      · subst heq
        have hstep := hz₂e 0 (by omega)
        rw [hz₂0, Nat.zero_add, Nat.add_zero] at hstep
        simpa only [z, le_rfl, ↓reduceIte, hz₁s, hnot', Nat.add_sub_cancel_left] using
          (show (y, z₂ 1) ∈ M (boxRank x + s₁) by rwa [show boxRank x + s₁ = boxRank y by omega])
      · simpa only [z, show ¬ t ≤ s₁ by omega, hnot', ↓reduceIte,
          show t + 1 - s₁ = t - s₁ + 1 by omega, hidx] using hz₂e (t - s₁) (by omega)

private lemma path_le_of_edges {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M) {z : ℕ → (Fin D → Fin n)} {r₀ s : ℕ}
    (he : ∀ t < s, (z t, z (t + 1)) ∈ M (r₀ + t)) {a b : ℕ} (hab : a ≤ b) (hbs : b ≤ s) :
    z a ≤ z b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hstep := (mem_boxCoverEdges_iff.mp ((hM (r₀ + (a + d))).1 (he (a + d) (by omega)))).2.2.le
    exact (ih (Nat.le_add_right a d) (by omega)).trans hstep

private lemma ReachesAlong.forward_comparable {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M) {r x y : Fin D → Fin n}
    (hrx : ReachesAlong M r x) (hry : ReachesAlong M r y) (hrank : boxRank x ≤ boxRank y) :
    ReachesAlong M x y := by
  obtain ⟨hrx_le, z₁, hz₁0, hz₁s, hz₁e⟩ := hrx
  obtain ⟨-, z₂, hz₂0, hz₂s, hz₂e⟩ := hry
  have hrr : boxRank r ≤ boxRank x := boxRank_mono hrx_le
  set s₁ := boxRank x - boxRank r
  set s₂ := boxRank y - boxRank r
  have hs₁₂ : s₁ ≤ s₂ := by omega
  have hagree : ∀ t ≤ s₁, z₁ t = z₂ t := by
    intro t
    induction t with
    | zero => intro _; exact hz₁0.trans hz₂0.symm
    | succ t ih =>
      intro ht
      exact congrArg Prod.snd ((hM (boxRank r + t)).2.1 (hz₁e t (Nat.lt_of_succ_le ht))
        (hz₂e t (lt_of_lt_of_le (Nat.lt_of_succ_le ht) hs₁₂)) (ih (Nat.le_of_succ_le ht)))
  have hz₂_s₁ : z₂ s₁ = x := (hagree s₁ le_rfl).symm.trans hz₁s
  have hxy_le : x ≤ y := by
    rw [← hz₂_s₁, ← hz₂s]
    exact path_le_of_edges hM hz₂e hs₁₂ le_rfl
  refine ⟨hxy_le, fun t ↦ z₂ (s₁ + t), by simp [hz₂_s₁], ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [show s₁ + (boxRank y - boxRank x) = s₂ by omega, hz₂s]
  · rw [show boxRank x + t = boxRank r + (s₁ + t) by omega]
    simpa only [Nat.add_assoc] using hz₂e (s₁ + t) (by omega)

private lemma ReachesAlong.backward_comparable {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M) {a b x : Fin D → Fin n}
    (hax : ReachesAlong M a x) (hbx : ReachesAlong M b x) (hrank : boxRank a ≤ boxRank b) :
    ReachesAlong M a b := by
  obtain ⟨-, z₁, hz₁0, hz₁s, hz₁e⟩ := hax
  obtain ⟨hbx_le, z₂, hz₂0, hz₂s, hz₂e⟩ := hbx
  have hrb : boxRank b ≤ boxRank x := boxRank_mono hbx_le
  set s₁ := boxRank x - boxRank a
  set s₂ := boxRank x - boxRank b
  have hs₂₁ : s₂ ≤ s₁ := by omega
  have hagree : ∀ k ≤ s₂, z₁ (s₁ - k) = z₂ (s₂ - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hz₁s.trans hz₂s.symm
    | succ k ih =>
      intro hk
      have he₁ := hz₁e (s₁ - (k + 1)) (by omega)
      have he₂ := hz₂e (s₂ - (k + 1)) (by omega)
      rw [show s₁ - (k + 1) + 1 = s₁ - k by omega,
        show boxRank a + (s₁ - (k + 1)) = boxRank b + (s₂ - (k + 1)) by omega] at he₁
      rw [show s₂ - (k + 1) + 1 = s₂ - k by omega] at he₂
      exact congrArg Prod.fst ((hM (boxRank b + (s₂ - (k + 1)))).2.2 he₁ he₂
        (ih (Nat.le_of_succ_le hk)))
  have hz₁_diff : z₁ (s₁ - s₂) = b := by simpa [Nat.sub_self, hz₂0] using hagree s₂ le_rfl
  have hab_le : a ≤ b := by
    rw [← hz₁0, ← hz₁_diff]
    exact path_le_of_edges hM hz₁e (Nat.zero_le _) (Nat.sub_le s₁ s₂)
  exact ⟨hab_le, z₁, hz₁0, (show boxRank b - boxRank a = s₁ - s₂ by omega) ▸ hz₁_diff,
    fun t ht ↦ hz₁e t (by omega)⟩

/-- A vertex `r : Fin D → Fin n` is a chain root for `M` if it has no incoming edge in any layer
`M i`. -/
def IsChainRoot {D n : ℕ} (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (r : Fin D → Fin n) : Prop :=
  ∀ i : ℕ, ∀ v : Fin D → Fin n, (v, r) ∉ M i

/-- Definitional unfolding of `Papers.arxiv_2112_02436.IsChainRoot`. -/
theorem isChainRoot_def {D n : ℕ} (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (r : Fin D → Fin n) :
    IsChainRoot M r = ∀ i : ℕ, ∀ v : Fin D → Fin n, (v, r) ∉ M i := rfl

@[simp, grind =]
theorem isChainRoot_iff {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {r : Fin D → Fin n} :
    IsChainRoot M r ↔ ∀ i : ℕ, ∀ v : Fin D → Fin n, (v, r) ∉ M i := Iff.rfl

/-- Finset of all chain roots of a layer matching family `M`. -/
noncomputable def chainRoots {D n : ℕ}
    (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))) : Finset (Fin D → Fin n) := by
  classical
  exact Finset.univ.filter (IsChainRoot M)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.chainRoots`. -/
theorem chainRoots_def {D n : ℕ} (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))) :
    chainRoots M = by
      classical
      exact Finset.univ.filter (IsChainRoot M) := rfl

@[simp, grind =]
theorem mem_chainRoots_iff {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {r : Fin D → Fin n} :
    r ∈ chainRoots M ↔ IsChainRoot M r := by
  classical
  rw [chainRoots_def, Finset.mem_filter]
  simp

/-- The chain of vertices reached from `r` along `M`. -/
noncomputable def chainOfRoot {D n : ℕ}
    (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (r : Fin D → Fin n) : Finset (Fin D → Fin n) := by
  classical
  exact Finset.univ.filter (ReachesAlong M r)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.chainOfRoot`. -/
theorem chainOfRoot_def {D n : ℕ} (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (r : Fin D → Fin n) :
    chainOfRoot M r = by
      classical
      exact Finset.univ.filter (ReachesAlong M r) := rfl

@[simp, grind =]
theorem mem_chainOfRoot_iff {D n : ℕ} {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {r x : Fin D → Fin n} :
    x ∈ chainOfRoot M r ↔ ReachesAlong M r x := by
  classical
  rw [chainOfRoot_def, Finset.mem_filter]
  simp

/-- Every vertex `x : Fin D → Fin n` has a unique chain root `r` satisfying
`IsChainRoot M r ∧ ReachesAlong M r x`. -/
theorem existsUnique_chainRoot {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M) (x : Fin D → Fin n) :
    ∃! r : Fin D → Fin n, IsChainRoot M r ∧ ReachesAlong M r x := by
  have hex : ∀ k : ℕ, ∀ y : Fin D → Fin n, boxRank y = k →
      ∃ r : Fin D → Fin n, IsChainRoot M r ∧ ReachesAlong M r y := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y hy
      by_cases hroot : IsChainRoot M y
      · exact ⟨y, hroot, reachesAlong_refl M y⟩
      · rw [isChainRoot_iff] at hroot
        push Not at hroot
        obtain ⟨i, v, hmem⟩ := hroot
        obtain ⟨hv, hy_lay, hvy⟩ := mem_boxCoverEdges_iff.mp ((hM i).1 hmem)
        have hrv : boxRank v = i := mem_boxLayer_iff.mp hv
        have hry : boxRank y = i + 1 := mem_boxLayer_iff.mp hy_lay
        obtain ⟨r, hr_root, hrv_reach⟩ := ih i (by omega) v hrv
        have hstep : ReachesAlong M v y := by
          refine ⟨hvy.le, fun t ↦ if t = 0 then v else y, rfl, ?_, fun t ht ↦ ?_⟩
          · dsimp only
            rw [ite_eq_right (by omega : boxRank y - boxRank v ≠ 0)]
          · have ht0 : t = 0 := by omega
            subst ht0
            dsimp only
            rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0), hrv, Nat.add_zero]
            exact hmem
        exact ⟨r, hr_root, hrv_reach.trans hstep⟩
  obtain ⟨r, hr⟩ := hex (boxRank x) x rfl
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  have hno_step : ∀ {a b : Fin D → Fin n}, IsChainRoot M b → ReachesAlong M a b → a = b := by
    intro a b hb hab
    by_contra hne
    have hlt : boxRank a < boxRank b := boxRank_strictMono (lt_of_le_of_ne hab.le hne)
    obtain ⟨-, z, -, hzs, hze⟩ := hab
    set s := boxRank b - boxRank a
    have hedge := hze (s - 1) (by omega)
    rw [show s - 1 + 1 = s by omega, hzs] at hedge
    exact hb (boxRank a + (s - 1)) (z (s - 1)) hedge
  rcases le_total (boxRank r') (boxRank r) with hle | hle
  · exact hno_step hr.1 (ReachesAlong.backward_comparable hM hr'.2 hr.2 hle)
  · exact (hno_step hr'.1 (ReachesAlong.backward_comparable hM hr.2 hr'.2 hle)).symm

private lemma pairwiseDisjoint_chainOfRoot {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M) :
    (chainRoots M : Set (Fin D → Fin n)).PairwiseDisjoint (chainOfRoot M) := by
  intro r₁ hr₁ r₂ hr₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((existsUnique_chainRoot hM x).unique
    ⟨mem_chainRoots_iff.mp (Finset.mem_coe.mp hr₁), mem_chainOfRoot_iff.mp hx₁⟩
    ⟨mem_chainRoots_iff.mp (Finset.mem_coe.mp hr₂), mem_chainOfRoot_iff.mp hx₂⟩)

/-- Exact chain-root count `#(chainRoots M) = |V_0| + ∑_{i=0}^{(n-1)D - 1} (|V_{i+1}| - |M_i|)`. -/
theorem card_chainRoots_eq {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M) :
    #(chainRoots M) =
      #(boxLayer D n 0) +
        ∑ i ∈ Finset.range ((n - 1) * D), (#(boxLayer D n (i + 1)) - #(M i)) := by
  classical
  have hpart : chainRoots M =
      (Finset.range ((n - 1) * D + 1)).biUnion
        (fun j ↦ (boxLayer D n j).filter (IsChainRoot M)) := by
    ext u
    simp only [mem_chainRoots_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      mem_boxLayer_iff]
    exact ⟨fun hu ↦ ⟨boxRank u, Nat.lt_succ_of_le (boxRank_le_mul u), rfl, hu⟩,
      fun ⟨_, _, _, hu⟩ ↦ hu⟩
  have hdisj : (Finset.range ((n - 1) * D + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (boxLayer D n j).filter (IsChainRoot M)) := fun _ _ _ _ hne ↦
    (disjoint_boxLayer D n hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_range_succ', add_comm]
  congr 1
  · congr 1
    ext u
    simp only [Finset.mem_filter, mem_boxLayer_iff, isChainRoot_iff, and_iff_left_iff_imp]
    intro hru i v hmem
    have hru' := mem_boxLayer_iff.mp (mem_boxCoverEdges_iff.mp ((hM i).1 hmem)).2.1
    exact Nat.succ_ne_zero i (hru'.symm.trans hru)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have himg_sub : (M i).image Prod.snd ⊆ boxLayer D n (i + 1) := fun u hu ↦ by
      obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hu
      exact (mem_boxCoverEdges_iff.mp ((hM i).1 heM)).2.1
    have hfilt_eq :
        (boxLayer D n (i + 1)).filter (IsChainRoot M) =
          boxLayer D n (i + 1) \ (M i).image Prod.snd := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, isChainRoot_iff]
      refine ⟨fun ⟨hu, hroot⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hnot⟩ ↦ ⟨hu, fun j v hv ↦ hnot ?_⟩⟩
      · rintro ⟨⟨v, u'⟩, heM, rfl⟩
        exact hroot i v heM
      · have hrj := mem_boxLayer_iff.mp (mem_boxCoverEdges_iff.mp ((hM j).1 hv)).2.1
        have hji : j = i := Nat.succ.inj (hrj.symm.trans (mem_boxLayer_iff.mp hu))
        exact ⟨(v, u), hji ▸ hv, rfl⟩
    rw [hfilt_eq, Finset.card_sdiff_of_subset himg_sub, Finset.card_image_of_injOn (hM i).2.2]

/-- Middle-layer split formula for `#(chainRoots M)` around `k = ((n - 1) * D) / 2`. -/
theorem card_chainRoots_eq_middle_split {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M) :
    #(chainRoots M) =
      #(boxLayer D n (((n - 1) * D) / 2)) +
        ∑ i ∈ Finset.range (((n - 1) * D) / 2), (#(boxLayer D n i) - #(M i)) +
        ∑ i ∈ Finset.Ico (((n - 1) * D) / 2) ((n - 1) * D),
          (#(boxLayer D n (i + 1)) - #(M i)) := by
  set K := (n - 1) * D
  set k := K / 2
  have hkK : k ≤ K := Nat.div_le_self K 2
  rw [card_chainRoots_eq hM]
  apply Int.ofNat.inj
  have hL :
      ((#(boxLayer D n 0) + ∑ i ∈ Finset.range K, (#(boxLayer D n (i + 1)) - #(M i)) : ℕ) : ℤ) =
        (∑ j ∈ Finset.range (K + 1), (#(boxLayer D n j) : ℤ)) -
          ∑ i ∈ Finset.range K, (#(M i) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sum,
      Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (hM i).card_le_right,
      Finset.sum_sub_distrib, Finset.sum_range_succ' (fun j ↦ (#(boxLayer D n j) : ℤ))]
    ring
  have hR :
      ((#(boxLayer D n k) + ∑ i ∈ Finset.range k, (#(boxLayer D n i) - #(M i)) +
          ∑ i ∈ Finset.Ico k K, (#(boxLayer D n (i + 1)) - #(M i)) : ℕ) : ℤ) =
        (∑ j ∈ Finset.range (K + 1), (#(boxLayer D n j) : ℤ)) -
          ∑ i ∈ Finset.range K, (#(M i) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (hM i).card_le_left,
      Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (hM i).card_le_right,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hsplit_M := Finset.sum_range_add_sum_Ico (fun i ↦ (#(M i) : ℤ)) hkK
    have hIco_shift :
        ∑ i ∈ Finset.Ico k K, (#(boxLayer D n (i + 1)) : ℤ) =
          ∑ j ∈ Finset.Ico (k + 1) (K + 1), (#(boxLayer D n j) : ℤ) := by
      simpa [Nat.add_comm] using Finset.sum_Ico_add (fun j ↦ (#(boxLayer D n j) : ℤ)) k K 1
    have hsplit_V1 := Finset.sum_range_add_sum_Ico (fun j ↦ (#(boxLayer D n j) : ℤ))
      (Nat.le_succ_of_le hkK)
    have hsplit_V2 := Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hkK)
      (fun j ↦ (#(boxLayer D n j) : ℤ))
    linarith
  exact hL.trans hR.symm

/-- **Chain decomposition size bound**: for `2 ≤ n` and `1 ≤ D`, any layer matching family `M`
satisfying the size bounds of `exists_layerMatching_distribution_all` decomposes `Fin D → Fin n`
into at most `(1 + 3 * n / D) * boxMiddleLayerCard n D` chains. -/
theorem card_chainRoots_le_middleLayer {D n : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    (hM : IsLayerMatchingFamily D n M)
    (hlow : ∀ i < (n - 1) * D, 2 * i ≤ (n - 1) * D →
      (1 - 3 / (D : ℝ)) * (#(boxLayer D n i) : ℝ) ≤ (#(M i) : ℝ) ∧
      (2 * i + (n - 1) ≤ (n - 1) * D → #(M i) = #(boxLayer D n i)))
    (hhigh : ∀ i < (n - 1) * D, (n - 1) * D < 2 * i →
      (1 - 3 / (D : ℝ)) * (#(boxLayer D n (i + 1)) : ℝ) ≤ (#(M i) : ℝ) ∧
      (2 * ((n - 1) * D - 1 - i) + (n - 1) ≤ (n - 1) * D →
        #(M i) = #(boxLayer D n (i + 1)))) :
    (#(chainRoots M) : ℝ) ≤
      (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) := by
  set K := (n - 1) * D
  set k := K / 2
  set N := (boxMiddleLayerCard n D : ℝ)
  let slack : ℕ → ℝ := fun i ↦
    if i < k then ((#(boxLayer D n i) - #(M i) : ℕ) : ℝ)
    else ((#(boxLayer D n (i + 1)) - #(M i) : ℕ) : ℝ)
  have hroots_eq : (#(chainRoots M) : ℝ) = N + ∑ i ∈ Finset.range K, slack i := by
    rw [card_chainRoots_eq_middle_split hM, ← boxMiddleLayerCard_def]
    rw [← Finset.sum_range_add_sum_Ico slack (Nat.div_le_self K 2), Nat.cast_add, Nat.cast_add,
      Nat.cast_sum, Nat.cast_sum]
    have h1 : ∑ i ∈ Finset.range k, (((#(boxLayer D n i) - #(M i) : ℕ)) : ℝ) =
        ∑ i ∈ Finset.range k, slack i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [slack, Finset.mem_range.mp hi]
    have h2 : ∑ i ∈ Finset.Ico k K, (((#(boxLayer D n (i + 1)) - #(M i) : ℕ)) : ℝ) =
        ∑ i ∈ Finset.Ico k K, slack i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [slack, not_lt.mpr (Finset.mem_Ico.mp hi).1]
    linarith
  let B := (Finset.range K).filter fun i ↦
    (2 * i ≤ K ∧ K < 2 * i + (n - 1)) ∨ (K < 2 * i ∧ K < 2 * (K - 1 - i) + (n - 1))
  have hcard_B : #B ≤ n := by
    rcases B.eq_empty_or_nonempty with hB0 | hBne
    · simp [hB0]
    · let m₀ := B.min' hBne
      have hbounds : ∀ i ∈ B, K + 2 ≤ 2 * i + n ∧ 2 * i ≤ K + n - 2 := fun i hi ↦ by
        obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hi
        have hK_ge : n - 1 ≤ K := Nat.le_mul_of_pos_right (n - 1) hD
        rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hsub_Ico : B ⊆ Finset.Ico m₀ (m₀ + n) := fun i hi ↦ by
        have hmin : m₀ ≤ i := B.min'_le i hi
        have hb0 := hbounds m₀ (B.min'_mem hBne)
        have hbi := hbounds i hi
        exact Finset.mem_Ico.mpr ⟨hmin, by omega⟩
      exact (Finset.card_le_card hsub_Ico).trans (by simp)
  have hslack_zero : ∀ i ∈ Finset.range K, i ∉ B → slack i = 0 := by
    intro i hiK hiB
    have hi_lt : i < K := Finset.mem_range.mp hiK
    have hnot_B : ¬ ((2 * i ≤ K ∧ K < 2 * i + (n - 1)) ∨
        (K < 2 * i ∧ K < 2 * (K - 1 - i) + (n - 1))) :=
      fun hc ↦ hiB (Finset.mem_filter.mpr ⟨hiK, hc⟩)
    by_cases h2i : 2 * i ≤ K
    · have heq := (hlow i hi_lt h2i).2 (by omega)
      by_cases hik : i < k
      · simp [slack, hik, heq]
      · have hik_eq : i = k := by omega
        subst hik_eq
        have hsymm := card_boxLayer_symm (D := D) (n := n) (by omega : k + 1 ≤ K)
        rw [show K - (k + 1) = k by omega] at hsymm
        dsimp only [slack]
        rw [ite_eq_right hik, heq, ← hsymm, Nat.sub_self, Nat.cast_zero]
    · have heq := (hhigh i hi_lt (by omega)).2 (by omega)
      simp [slack, show ¬ i < k by omega, heq]
  have hslack_le : ∀ i ∈ B, slack i ≤ (3 / (D : ℝ)) * N := by
    intro i hiB
    have hi_lt : i < K := Finset.mem_range.mp (Finset.mem_filter.mp hiB).1
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    by_cases h2i : 2 * i ≤ K
    · have hm_ge := (hlow i hi_lt h2i).1
      have hVi_le : (#(boxLayer D n i) : ℝ) ≤ N := by
        dsimp only [N]
        exact_mod_cast card_boxLayer_le_boxMiddleLayerCard D n i
      by_cases hik : i < k
      · simp only [slack, hik, ↓reduceIte, Nat.cast_sub (hM i).card_le_left]
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD_pos.le]
      · have hik_eq : i = k := by omega
        subst hik_eq
        have hVk_eq : (#(boxLayer D n k) : ℝ) = N := by
          dsimp only [N, k, K]
          rw [boxMiddleLayerCard_def]
        have hVk1_le : (#(boxLayer D n (k + 1)) : ℝ) ≤ N := by
          dsimp only [N]
          exact_mod_cast card_boxLayer_le_boxMiddleLayerCard D n (k + 1)
        dsimp only [slack]
        rw [ite_eq_right hik, Nat.cast_sub (hM k).card_le_right]
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD_pos.le]
    · have hm_ge := (hhigh i hi_lt (by omega)).1
      have hVi1_le : (#(boxLayer D n (i + 1)) : ℝ) ≤ N := by
        dsimp only [N]
        exact_mod_cast card_boxLayer_le_boxMiddleLayerCard D n (i + 1)
      simp only [slack, show ¬ i < k by omega, ↓reduceIte, Nat.cast_sub (hM i).card_le_right]
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD_pos.le]
  rw [hroots_eq, ← Finset.sum_subset (Finset.filter_subset _ _) hslack_zero]
  have hsum_le : ∑ i ∈ B, slack i ≤ (#B : ℝ) * ((3 / (D : ℝ)) * N) :=
    (Finset.sum_le_sum hslack_le).trans_eq (by simp)
  have hBn : (#B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_B
  have h3D : 0 ≤ (3 / (D : ℝ)) * N := by positivity
  calc
    N + ∑ i ∈ B, slack i ≤ N + (#B : ℝ) * ((3 / (D : ℝ)) * N) := by linarith
    _ ≤ N + (n : ℝ) * ((3 / (D : ℝ)) * N) := by nlinarith
    _ = (1 + 3 * (n : ℝ) / (D : ℝ)) * N := by ring

private lemma orderEmbOfFin_add_le {m : ℕ} (e : Fin m ↪o ℕ) :
    ∀ u v : Fin m, (u : ℕ) ≤ (v : ℕ) → e u + ((v : ℕ) - (u : ℕ)) ≤ e v := by
  intro u v huv
  obtain ⟨d, hd⟩ : ∃ d, (v : ℕ) = (u : ℕ) + d := ⟨(v : ℕ) - (u : ℕ), by omega⟩
  rw [show (v : ℕ) - (u : ℕ) = d by omega]
  revert v
  induction d with
  | zero =>
    intro v _ hd
    have heq : u = v := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    intro v _ hd
    let v₀ : Fin m := ⟨(u : ℕ) + d, by omega⟩
    have hlt : e v₀ < e v := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hle := ih v₀ (by change (u : ℕ) ≤ (u : ℕ) + d; omega) rfl
    omega

private lemma card_chainSlice_rankGap_ge {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))} [DecidableRel (ReachesAlong M)]
    (hM : IsLayerMatchingFamily D n M) (a : ℕ) (r : Fin D → Fin n) (X : Finset (Fin D → Fin n)) :
    #(X ∩ chainOfRoot M r) - a ≤
      #(((X ∩ chainOfRoot M r) ×ˢ (X ∩ chainOfRoot M r)).filter
        fun p ↦ ReachesAlong M p.1 p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) := by
  set C := X ∩ chainOfRoot M r
  have hinj : (C : Set (Fin D → Fin n)).InjOn boxRank := fun x hx y hy hr ↦
    (ReachesAlong.forward_comparable hM
      (mem_chainOfRoot_iff.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).2)
      (mem_chainOfRoot_iff.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).2)
      hr.le).eq_of_boxRank_eq hr
  let S : Finset ℕ := C.image boxRank
  have hcardS : #S = #C := Finset.card_image_of_injOn hinj
  let e : Fin #C ↪o ℕ := S.orderEmbOfFin hcardS
  have he_mem : ∀ j : Fin #C, ∃ c ∈ C, boxRank c = e j := fun j ↦
    Finset.mem_image.mp (S.orderEmbOfFin_mem hcardS j)
  let c : Fin #C → (Fin D → Fin n) := fun j ↦ (he_mem j).choose
  have hc_mem : ∀ j : Fin #C, c j ∈ C := fun j ↦ (he_mem j).choose_spec.1
  have hc_rank : ∀ j : Fin #C, boxRank (c j) = e j := fun j ↦ (he_mem j).choose_spec.2
  have he_step := orderEmbOfFin_add_le e
  let I := (Finset.univ : Finset (Fin #C)).filter fun j : Fin #C ↦ a ≤ (j : ℕ)
  let pairMap : Fin #C → (Fin D → Fin n) × (Fin D → Fin n) :=
    fun j ↦ (c ⟨(j : ℕ) - a, by omega⟩, c j)
  have hpairMap_inj : (I : Set (Fin #C)).InjOn pairMap := fun j₁ _ j₂ _ heq ↦ by
    have hr1 : boxRank (c j₁) = boxRank (c j₂) := congrArg (fun p ↦ boxRank p.2) heq
    rw [hc_rank, hc_rank] at hr1
    exact e.injective hr1
  have hpairMap_map : I.image pairMap ⊆
      ((C ×ˢ C).filter fun p ↦ ReachesAlong M p.1 p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) := by
    intro p hp
    obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hp
    have hja : a ≤ (j : ℕ) := (Finset.mem_filter.mp hjI).2
    set j₀ : Fin #C := ⟨(j : ℕ) - a, by omega⟩
    have hrank_gap : e j₀ + a ≤ e j := by
      simpa [show (j : ℕ) - (j₀ : ℕ) = a by dsimp [j₀]; omega] using he_step j₀ j (Nat.sub_le _ _)
    have hrx₀ := mem_chainOfRoot_iff.mp (Finset.mem_inter.mp (hc_mem j₀)).2
    have hrx₁ := mem_chainOfRoot_iff.mp (Finset.mem_inter.mp (hc_mem j)).2
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hc_mem j₀, hc_mem j⟩, ReachesAlong.forward_comparable hM hrx₀ hrx₁ ?_, ?_⟩
    · rw [hc_rank, hc_rank]; exact e.monotone (Nat.sub_le _ _)
    · rw [hc_rank j, hc_rank j₀]; omega
  have hcard_I : #C - a ≤ #I := by
    have hcomp : Finset.univ \ I ⊆ Finset.univ.filter fun j : Fin #C ↦ (j : ℕ) < a := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, I] at hj ⊢
      omega
    have hsub_fin : (Finset.univ.filter fun j : Fin #C ↦ (j : ℕ) < a).card ≤ a := by
      have hψ : ((Finset.univ.filter fun j : Fin #C ↦ (j : ℕ) < a) : Set (Fin #C)).InjOn
          Fin.val := fun _ _ _ _ h ↦ Fin.ext h
      rw [← Finset.card_image_of_injOn hψ]
      refine (Finset.card_le_card (t := Finset.range a) fun k hk ↦ ?_).trans
        (Finset.card_range a).le
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin #C)) I
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsdiff
    have hle_sdiff : #(Finset.univ \ I) ≤ a := (Finset.card_le_card hcomp).trans hsub_fin
    omega
  exact hcard_I.trans
    ((Finset.card_image_of_injOn hpairMap_inj).symm ▸ Finset.card_le_card hpairMap_map)

private lemma card_reachesAlong_rankGap_ge_pigeonhole {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))} [DecidableRel (ReachesAlong M)]
    (hM : IsLayerMatchingFamily D n M) (a : ℕ) (X : Finset (Fin D → Fin n)) :
    (#X : ℝ) - (a : ℝ) * (#(chainRoots M) : ℝ) ≤
      (#((X ×ˢ X).filter fun p ↦ ReachesAlong M p.1 p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) : ℝ) := by
  let R := chainRoots M
  have hpartX : R.biUnion (fun r ↦ X ∩ chainOfRoot M r) = X := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, mem_chainOfRoot_iff]
    refine ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨r, hr, -⟩ := existsUnique_chainRoot hM x
    exact ⟨r, mem_chainRoots_iff.mpr hr.1, hx, hr.2⟩
  have hdisjX : (R : Set (Fin D → Fin n)).PairwiseDisjoint (fun r ↦ X ∩ chainOfRoot M r) :=
    fun _ hr₁ _ hr₂ hne ↦ (pairwiseDisjoint_chainOfRoot hM hr₁ hr₂ hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hsumX : ∑ r ∈ R, #(X ∩ chainOfRoot M r) = #X := by
    rw [← Finset.card_biUnion hdisjX, hpartX]
  let P (r : Fin D → Fin n) :=
    ((X ∩ chainOfRoot M r) ×ˢ (X ∩ chainOfRoot M r)).filter
      fun p ↦ ReachesAlong M p.1 p.2 ∧ a ≤ boxRank p.2 - boxRank p.1
  have hdisjP : (R : Set (Fin D → Fin n)).PairwiseDisjoint P := fun r₁ hr₁ r₂ hr₂ hne ↦ by
    change Disjoint (P r₁) (P r₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp (hdisjX hr₁ hr₂ hne)
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
  have hsubP : R.biUnion P ⊆
      ((X ×ˢ X).filter fun p ↦ ReachesAlong M p.1 p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) := by
    intro p hp
    obtain ⟨r, -, hrp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hprod, hcond⟩ := Finset.mem_filter.mp hrp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hp1).1, (Finset.mem_inter.mp hp2).1⟩, hcond⟩
  have hnat_sum : ∑ r ∈ R, (#(X ∩ chainOfRoot M r) - a) ≤
      #((X ×ˢ X).filter fun p ↦ ReachesAlong M p.1 p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) :=
    (Finset.sum_le_sum fun r _ ↦ card_chainSlice_rankGap_ge hM a r X).trans
      ((Finset.card_biUnion hdisjP).symm ▸ Finset.card_le_card hsubP)
  have hreal_sum :
      (#X : ℝ) - (a : ℝ) * (#R : ℝ) ≤ ∑ r ∈ R, ((#(X ∩ chainOfRoot M r) - a : ℕ) : ℝ) := by
    calc
      (#X : ℝ) - (a : ℝ) * (#R : ℝ)
          = ∑ r ∈ R, ((#(X ∩ chainOfRoot M r) : ℝ) - (a : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hsumX]
            ring
      _ ≤ ∑ r ∈ R, ((#(X ∩ chainOfRoot M r) - a : ℕ) : ℝ) := Finset.sum_le_sum fun r _ ↦ by
            by_cases hle : a ≤ #(X ∩ chainOfRoot M r)
            · rw [Nat.cast_sub hle]
            · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
              have hlt : (#(X ∩ chainOfRoot M r) : ℝ) ≤ (a : ℝ) :=
                by exact_mod_cast le_of_not_ge hle
              linarith
  exact hreal_sum.trans (by exact_mod_cast hnat_sum)

/-! ### 2. Saturated-path marginal upper bound and comparable-pair supersaturation -/

private noncomputable def boxProductMeasure {D n K : ℕ}
    (μ : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ)
    (M : (i : Fin K) → Finset ((Fin D → Fin n) × (Fin D → Fin n))) : ℝ :=
  ∏ i : Fin K, μ i.1 (M i)

private lemma boxProductMeasure_nonneg {D n K : ℕ}
    (μ : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ) (hμ0 : ∀ i M, 0 ≤ μ i M)
    (M : (i : Fin K) → Finset ((Fin D → Fin n) × (Fin D → Fin n))) :
    0 ≤ boxProductMeasure μ M :=
  Finset.prod_nonneg fun i _ ↦ hμ0 i.1 (M i)

private lemma sum_boxProductMeasure_eq_one {D n K : ℕ}
    (𝒮 : ℕ → Finset (Finset ((Fin D → Fin n) × (Fin D → Fin n))))
    (μ : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ)
    (hμ1 : ∀ i < K, ∑ M ∈ 𝒮 i, μ i M = 1) :
    ∑ M ∈ Fintype.piFinset (fun i : Fin K ↦ 𝒮 i.1), boxProductMeasure μ M = 1 := by
  dsimp only [boxProductMeasure]
  rw [← Finset.prod_univ_sum (t := fun i : Fin K ↦ 𝒮 i.1) (f := fun i M ↦ μ i.1 M)]
  exact Finset.prod_eq_one fun i _ ↦ hμ1 i.1 i.isLt

private lemma card_saturatedPaths_le_factorial {D n k : ℕ} {u v : Fin D → Fin n}
    (huv : u ≤ v) (hk : boxRank v - boxRank u = k) :
    #(Finset.univ.filter fun z : Fin (k + 1) → (Fin D → Fin n) ↦
        z 0 = u ∧ z ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ t : Fin k, (z t.castSucc, z t.succ) ∈ boxCoverEdges D n (boxRank u + (t : ℕ))) ≤
      k ! := by
  induction k generalizing u with
  | zero =>
    have hru : boxRank u = boxRank v := by have := boxRank_mono huv; omega
    have huv_eq : u = v := by
      by_contra hne
      have := boxRank_strictMono (lt_of_le_of_ne huv hne)
      omega
    subst huv_eq
    have hsub : (Finset.univ.filter fun z : Fin 1 → (Fin D → Fin n) ↦
          z 0 = u ∧ z ⟨0, Nat.lt_succ_self 0⟩ = u ∧
          ∀ t : Fin 0, (z t.castSucc, z t.succ) ∈ boxCoverEdges D n (boxRank u + (t : ℕ))) ⊆
        {fun _ ↦ u} := fun z hz ↦ Finset.mem_singleton.mpr
      (funext fun t ↦ Subsingleton.elim t 0 ▸ (Finset.mem_filter.mp hz).2.1)
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    let N : Finset (Fin D → Fin n) := Finset.univ.filter fun w : Fin D → Fin n ↦
      (u, w) ∈ boxCoverEdges D n (boxRank u) ∧ w ≤ v
    let P (w : Fin D → Fin n) : Finset (Fin (k + 1) → (Fin D → Fin n)) :=
      Finset.univ.filter fun z' : Fin (k + 1) → (Fin D → Fin n) ↦
        z' 0 = w ∧ z' ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ t : Fin k, (z' t.castSucc, z' t.succ) ∈ boxCoverEdges D n (boxRank w + (t : ℕ))
    let Z : Finset (Fin (k + 2) → (Fin D → Fin n)) :=
      Finset.univ.filter fun z : Fin (k + 2) → (Fin D → Fin n) ↦
        z 0 = u ∧ z ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = v ∧
        ∀ t : Fin (k + 1), (z t.castSucc, z t.succ) ∈ boxCoverEdges D n (boxRank u + (t : ℕ))
    have hN_card : #N ≤ k + 1 := by
      let J : Finset (Fin D) := Finset.univ.filter fun s : Fin D ↦ (u s : ℕ) < (v s : ℕ)
      let stepCoord : Fin D → (Fin D → Fin n) := fun s ↦
        if hs : (u s : ℕ) + 1 < n then Function.update u s ⟨(u s : ℕ) + 1, hs⟩ else u
      have hN_sub : N ⊆ J.image stepCoord := by
        intro w hw
        obtain ⟨hew, hwv⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨hu_lay, hw_lay, huw⟩ := mem_boxCoverEdges_iff.mp hew
        dsimp only at hu_lay hw_lay huw
        obtain ⟨t, ht_eq, hother⟩ := (lt_and_mem_boxLayer_succ_iff hu_lay hw_lay).mp huw
        have hlt_n : (u t : ℕ) + 1 < n := ht_eq ▸ (w t).isLt
        have htv : (u t : ℕ) < (v t : ℕ) := by have : (w t : ℕ) ≤ (v t : ℕ) := hwv t; omega
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htv⟩, ?_⟩
        dsimp only [stepCoord]
        rw [dite_eq_left hlt_n]
        funext s
        by_cases hst : s = t
        · subst hst; exact Fin.ext (by simp [ht_eq])
        · rw [Function.update_of_ne hst, hother s hst]
      have hJ_card : #J ≤ k + 1 := by
        have hsum_J : #J ≤ ∑ s ∈ J, ((v s : ℕ) - (u s : ℕ)) := by
          calc #J = ∑ _s ∈ J, 1 := by simp
            _ ≤ ∑ s ∈ J, ((v s : ℕ) - (u s : ℕ)) := Finset.sum_le_sum fun s hs ↦ by
                have := (Finset.mem_filter.mp hs).2; omega
        have hsum_le := Finset.sum_le_sum_of_subset (f := fun s : Fin D ↦ (v s : ℕ) - (u s : ℕ))
          (Finset.subset_univ J)
        have hsum_eq : ∑ s : Fin D, ((v s : ℕ) - (u s : ℕ)) = boxRank v - boxRank u := by
          apply Int.ofNat.inj
          change (↑(∑ s : Fin D, ((v s : ℕ) - (u s : ℕ))) : ℤ) = ↑(boxRank v - boxRank u)
          rw [Nat.cast_sub (boxRank_mono huv), boxRank_apply, boxRank_apply, Nat.cast_sum,
            Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ Nat.cast_sub (huv s)
        omega
      exact (Finset.card_le_card hN_sub).trans (Finset.card_image_le.trans hJ_card)
    let lift (z' : Fin (k + 1) → (Fin D → Fin n)) : Fin (k + 2) → (Fin D → Fin n) := Fin.cons u z'
    have hZ_sub : Z ⊆ N.biUnion (fun w ↦ (P w).image lift) := by
      intro z hz
      obtain ⟨hz0, hzv, hze⟩ := (Finset.mem_filter.mp hz).2
      let w : Fin D → Fin n := z 1
      have hw_edge : (u, w) ∈ boxCoverEdges D n (boxRank u) := by simpa [hz0, w] using hze 0
      have hw_lay : w ∈ boxLayer D n (boxRank u + 1) := (mem_boxCoverEdges_iff.mp hw_edge).2.1
      have hstep_le : ∀ (a b : ℕ) (_ : a ≤ b) (_ : b ≤ k + 1),
          z ⟨a, by omega⟩ ≤ z ⟨b, by omega⟩ := by
        intro a b hab hb
        obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
        induction d with
        | zero => exact le_rfl
        | succ d ih_step =>
          exact (ih_step (Nat.le_add_right a d) (by omega)).trans
            (mem_boxCoverEdges_iff.mp (hze ⟨a + d, by omega⟩)).2.2.le
      have hwv : w ≤ v := by simpa [w, hzv] using hstep_le 1 (k + 1) (by omega) le_rfl
      have hz'P : Fin.tail z ∈ P w := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, rfl, by simpa [Fin.tail] using hzv, fun t ↦ ?_⟩
        have hrw : boxRank w = boxRank u + 1 := mem_boxLayer_iff.mp hw_lay
        have he := hze t.succ
        rw [show boxRank u + (t.succ : ℕ) = boxRank w + (t : ℕ) by
          rw [hrw]; change boxRank u + ((t : ℕ) + 1) = boxRank u + 1 + (t : ℕ); omega] at he
        simpa [Fin.tail] using he
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_edge, hwv⟩,
        Finset.mem_image.mpr ⟨Fin.tail z, hz'P, ?_⟩⟩
      dsimp only [lift]
      rw [← hz0, Fin.cons_self_tail]
    have hP_card : ∀ w ∈ N, #(P w) ≤ k ! := fun w hw ↦ by
      obtain ⟨hew, hwv⟩ := (Finset.mem_filter.mp hw).2
      have hrw : boxRank w = boxRank u + 1 :=
        mem_boxLayer_iff.mp (mem_boxCoverEdges_iff.mp hew).2.1
      exact ih hwv (by omega)
    calc
      #Z ≤ #(N.biUnion (fun w ↦ (P w).image lift)) := Finset.card_le_card hZ_sub
      _ ≤ ∑ w ∈ N, #((P w).image lift) := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ N, #(P w) := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _w ∈ N, k ! := Finset.sum_le_sum hP_card
      _ = #N * k ! := by simp
      _ ≤ (k + 1) * k ! := Nat.mul_le_mul_right _ hN_card
      _ = (k + 1)! := (Nat.factorial_succ k).symm

private lemma reachesAlong_prefix_of_rank_between {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))} (hM : IsLayerMatchingFamily D n M)
    {x y : Fin D → Fin n} (hreach : ReachesAlong M x y) {s₀ : ℕ}
    (hx : boxRank x ≤ s₀) (hy : s₀ ≤ boxRank y) :
    ∃ w ∈ boxLayer D n s₀, ReachesAlong M x w ∧ ReachesAlong M w y := by
  obtain ⟨-, z, hz0, -, hze⟩ := reachesAlong_iff.mp hreach
  have hrank : ∀ k ≤ boxRank y - boxRank x, boxRank (z k) = boxRank x + k := by
    intro k
    induction k with
    | zero => intro _; rw [hz0, Nat.add_zero]
    | succ k _ =>
      intro hk
      exact mem_boxLayer_iff.mp
        (mem_boxCoverEdges_iff.mp ((hM (boxRank x + k)).1 (hze k hk))).2.1
  let t₀ := s₀ - boxRank x
  have ht₀_le : t₀ ≤ boxRank y - boxRank x := by omega
  have hrw : boxRank (z t₀) = s₀ := by rw [hrank t₀ ht₀_le]; omega
  have hxw_le : x ≤ z t₀ := hz0 ▸ path_le_of_edges hM hze (Nat.zero_le _) ht₀_le
  have hxw : ReachesAlong M x (z t₀) :=
    ⟨hxw_le, z, hz0, by rw [show boxRank (z t₀) - boxRank x = t₀ by omega],
      fun t ht ↦ hze t (by omega)⟩
  exact ⟨z t₀, mem_boxLayer_iff.mpr hrw, hxw,
    ReachesAlong.forward_comparable hM hxw hreach (hrw ▸ hy)⟩

private def mkSuffIdx {K s₀ r a : ℕ} (hr : r ≤ K) (ha : s₀ + a = r) (t : Fin a) :
    {i : Fin K // s₀ ≤ i.1 ∧ i.1 < r} :=
  ⟨⟨s₀ + (t : ℕ), by omega⟩, by dsimp; omega⟩

private lemma sum_piSuff_path_edges_le {D n K s₀ r a : ℕ} (hr : r ≤ K) (ha_sum : s₀ + a = r)
    {𝒮 : ℕ → Finset (Finset ((Fin D → Fin n) × (Fin D → Fin n)))}
    {μ : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ}
    (hμ0 : ∀ i M, 0 ≤ μ i M)
    (hmarg : ∀ i < K, ∀ e ∈ boxCoverEdges D n i,
      (∑ M ∈ 𝒮 i, if e ∈ M then μ i M else 0) ≤ (n : ℝ) / (D : ℝ))
    {z₁ : Fin (a + 1) → (Fin D → Fin n)}
    (hz₁_cover : ∀ t : Fin a, (z₁ t.castSucc, z₁ t.succ) ∈ boxCoverEdges D n (s₀ + (t : ℕ))) :
    (∑ Ms ∈ Fintype.piFinset (fun i : {i : Fin K // s₀ ≤ i.1 ∧ i.1 < r} ↦ 𝒮 i.1.1),
      if ∀ t : Fin a, (z₁ t.castSucc, z₁ t.succ) ∈ Ms (mkSuffIdx hr ha_sum t)
      then ∏ i : {i : Fin K // s₀ ≤ i.1 ∧ i.1 < r}, μ i.1.1 (Ms i) else 0) ≤
      ((n : ℝ) / (D : ℝ)) ^ a := by
  classical
  let SuffIdx := {i : Fin K // s₀ ≤ i.1 ∧ i.1 < r}
  let idxEquiv : Fin a ≃ SuffIdx :=
    { toFun := mkSuffIdx hr ha_sum
      invFun := fun i ↦ ⟨i.1.1 - s₀, by have := i.2; omega⟩
      left_inv := fun t ↦ Fin.ext (by simp [mkSuffIdx])
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; dsimp [mkSuffIdx]; omega)) }
  let wfn : SuffIdx → Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ := fun i M ↦
    if (z₁ (idxEquiv.symm i).castSucc, z₁ (idxEquiv.symm i).succ) ∈ M then μ i.1.1 M else 0
  have hprod_eq : ∀ Ms : SuffIdx → Finset ((Fin D → Fin n) × (Fin D → Fin n)),
      (if ∀ t : Fin a, (z₁ t.castSucc, z₁ t.succ) ∈ Ms (mkSuffIdx hr ha_sum t)
       then ∏ i : SuffIdx, μ i.1.1 (Ms i) else 0) = ∏ i : SuffIdx, wfn i (Ms i) := by
    intro Ms
    by_cases hall : ∀ t : Fin a, (z₁ t.castSucc, z₁ t.succ) ∈ Ms (mkSuffIdx hr ha_sum t)
    · rw [ite_eq_left hall]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_mem : (z₁ (idxEquiv.symm i).castSucc, z₁ (idxEquiv.symm i).succ) ∈
          Ms (idxEquiv (idxEquiv.symm i)) := hall (idxEquiv.symm i)
      rw [idxEquiv.apply_symm_apply] at hi_mem
      simp [wfn, hi_mem]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨t, ht⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ (idxEquiv t))
        (by simp [wfn, idxEquiv.symm_apply_apply, show (z₁ t.castSucc, z₁ t.succ) ∉ Ms (idxEquiv t)
          from ht])).symm
  rw [Finset.sum_congr rfl fun Ms _ ↦ hprod_eq Ms,
    ← Finset.prod_univ_sum (t := fun i : SuffIdx ↦ 𝒮 i.1.1) (f := fun i M ↦ wfn i M)]
  have hcard_suff : Fintype.card SuffIdx = a :=
    (Fintype.card_congr idxEquiv).symm.trans (Fintype.card_fin a)
  have hnonneg_i : ∀ i : SuffIdx, 0 ≤ ∑ M ∈ 𝒮 i.1.1, wfn i M := fun i ↦
    Finset.sum_nonneg fun M _ ↦ by dsimp only [wfn]; split_ifs <;> [exact hμ0 i.1.1 M; exact le_rfl]
  have hle_i : ∀ i : SuffIdx, ∑ M ∈ 𝒮 i.1.1, wfn i M ≤ (n : ℝ) / (D : ℝ) := fun i ↦ by
    have hidx : s₀ + ((idxEquiv.symm i : Fin a) : ℕ) = i.1.1 := by
      have := i.2; dsimp [idxEquiv]; omega
    exact hmarg i.1.1 i.1.isLt _ (hidx ▸ hz₁_cover (idxEquiv.symm i))
  calc
    ∏ i : SuffIdx, ∑ M ∈ 𝒮 i.1.1, wfn i M ≤ ∏ _i : SuffIdx, ((n : ℝ) / (D : ℝ)) := by
      gcongr with i
      · exact fun i _ ↦ hnonneg_i i
      · exact hle_i i
    _ = ((n : ℝ) / (D : ℝ)) ^ a := by rw [Finset.prod_const, Finset.card_univ, hcard_suff]

private lemma sum_piSuff_reachesAlong_le {D n K : ℕ}
    {𝒮 : ℕ → Finset (Finset ((Fin D → Fin n) × (Fin D → Fin n)))}
    {μ : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ}
    (hμ0 : ∀ i M, 0 ≤ μ i M)
    (h𝒮 : ∀ i < K, ∀ M ∈ 𝒮 i, IsLayerMatching D n i M)
    (hmarg : ∀ i < K, ∀ e ∈ boxCoverEdges D n i,
      (∑ M ∈ 𝒮 i, if e ∈ M then μ i M else 0) ≤ (n : ℝ) / (D : ℝ))
    {x y : Fin D → Fin n} (hxy : x ≤ y) {a : ℕ} (ha : a ≤ boxRank y - boxRank x)
    (hry : boxRank y ≤ K)
    (Mp : {i : Fin K // ¬ (boxRank y - a ≤ i.1 ∧ i.1 < boxRank y)} →
      Finset ((Fin D → Fin n) × (Fin D → Fin n)))
    (hMp : Mp ∈ Fintype.piFinset
      (fun i : {i : Fin K // ¬ (boxRank y - a ≤ i.1 ∧ i.1 < boxRank y)} ↦ 𝒮 i.1.1)) :
    (∑ Ms ∈ Fintype.piFinset
        (fun i : {i : Fin K // boxRank y - a ≤ i.1 ∧ i.1 < boxRank y} ↦ 𝒮 i.1.1),
      @ite ℝ (ReachesAlong (fun i ↦ if hi : i < K then
          (if hs : boxRank y - a ≤ i ∧ i < boxRank y then Ms ⟨⟨i, hi⟩, hs⟩ else Mp ⟨⟨i, hi⟩, hs⟩)
          else ∅) x y) (Classical.propDecidable _)
        (∏ i : {i : Fin K // boxRank y - a ≤ i.1 ∧ i.1 < boxRank y}, μ i.1.1 (Ms i))
        0) ≤ (a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a := by
  classical
  let s₀ := boxRank y - a
  have hs₀_eq : s₀ + a = boxRank y := Nat.sub_add_cancel (ha.trans (Nat.sub_le _ _))
  have hrx_le_s₀ : boxRank x ≤ s₀ := by have := boxRank_mono hxy; omega
  let SuffIdx := {i : Fin K // s₀ ≤ i.1 ∧ i.1 < boxRank y}
  let piSuff := Fintype.piFinset (fun i : SuffIdx ↦ 𝒮 i.1.1)
  let Mfam (Ms : ∀ i : SuffIdx, Finset ((Fin D → Fin n) × (Fin D → Fin n))) :
      ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)) :=
    fun i ↦ if hi : i < K then
      (if hs : s₀ ≤ i ∧ i < boxRank y then Ms ⟨⟨i, hi⟩, hs⟩ else Mp ⟨⟨i, hi⟩, hs⟩) else ∅
  have hMfam_is : ∀ Ms ∈ piSuff, IsLayerMatchingFamily D n (Mfam Ms) := fun Ms hMs i ↦ by
    by_cases hi : i < K
    · simp only [Mfam, hi, ↓reduceDIte]
      split_ifs with hs
      · exact h𝒮 i hi _ (Fintype.mem_piFinset.mp hMs ⟨⟨i, hi⟩, hs⟩)
      · exact h𝒮 i hi _ (Fintype.mem_piFinset.mp hMp ⟨⟨i, hi⟩, hs⟩)
    · simp only [Mfam, hi, ↓reduceDIte]
      exact ⟨Finset.empty_subset _, BipartiteMatching.isMatching_empty _ _⟩
  let Mdummy : ∀ _ : SuffIdx, Finset ((Fin D → Fin n) × (Fin D → Fin n)) := fun _ ↦ ∅
  have hpref_agree : ∀ Ms (i : ℕ), i < s₀ → Mfam Ms i = Mfam Mdummy i := fun Ms i his ↦ by
    dsimp only [Mfam]
    split_ifs with hi hs
    · omega
    · rfl
    · rfl
  have hreach_pref_iff : ∀ Ms (w : Fin D → Fin n), boxRank w = s₀ →
      (ReachesAlong (Mfam Ms) x w ↔ ReachesAlong (Mfam Mdummy) x w) := fun Ms w hrw ↦
    ⟨fun ⟨hle, z, hz0, hzs, hze⟩ ↦ ⟨hle, z, hz0, hzs, fun t ht ↦
        hpref_agree Ms (boxRank x + t) (by omega) ▸ hze t ht⟩,
      fun ⟨hle, z, hz0, hzs, hze⟩ ↦ ⟨hle, z, hz0, hzs, fun t ht ↦
        (hpref_agree Ms (boxRank x + t) (by omega)).symm ▸ hze t ht⟩⟩
  let Wcand := (boxLayer D n s₀).filter (ReachesAlong (Mfam Mdummy) x)
  have hcongr_ite :
      (∑ Ms ∈ piSuff,
        @ite ℝ (ReachesAlong (Mfam Ms) x y) (Classical.propDecidable _)
          (∏ i : SuffIdx, μ i.1.1 (Ms i)) 0) =
      ∑ Ms ∈ piSuff,
        if ReachesAlong (Mfam Ms) x y then ∏ i : SuffIdx, μ i.1.1 (Ms i) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hcongr_ite]
  rcases Wcand.eq_empty_or_nonempty with hW0 | ⟨w, hw_mem⟩
  · have hzero : ∀ Ms ∈ piSuff, ¬ ReachesAlong (Mfam Ms) x y := fun Ms hMs hreach ↦ by
      obtain ⟨w, hw_lay, hxw, -⟩ :=
        reachesAlong_prefix_of_rank_between (hMfam_is Ms hMs) hreach hrx_le_s₀ (Nat.sub_le _ _)
      have hw_in : w ∈ Wcand := Finset.mem_filter.mpr
        ⟨hw_lay, (hreach_pref_iff Ms w (mem_boxLayer_iff.mp hw_lay)).mp hxw⟩
      rw [hW0] at hw_in
      exact Finset.notMem_empty w hw_in
    rw [Finset.sum_eq_zero fun Ms hMs ↦ ite_eq_right (hzero Ms hMs)]
    positivity
  · have hrw : boxRank w = s₀ := mem_boxLayer_iff.mp (Finset.mem_filter.mp hw_mem).1
    have ha_diff : boxRank y - boxRank w = a := by omega
    have hw_only : ∀ Ms ∈ piSuff, ReachesAlong (Mfam Ms) x y →
        ReachesAlong (Mfam Ms) w y ∧ w ≤ y := fun Ms hMs hreach ↦ by
      have hxw := (hreach_pref_iff Ms w hrw).mpr (Finset.mem_filter.mp hw_mem).2
      have hwy := ReachesAlong.forward_comparable (hMfam_is Ms hMs) hxw hreach (by omega)
      exact ⟨hwy, hwy.le⟩
    by_cases hwy : w ≤ y
    · let SuffPaths := Finset.univ.filter fun z₁ : Fin (a + 1) → (Fin D → Fin n) ↦
        z₁ 0 = w ∧ z₁ ⟨a, Nat.lt_succ_self a⟩ = y ∧
        ∀ t : Fin a, (z₁ t.castSucc, z₁ t.succ) ∈ boxCoverEdges D n (boxRank w + (t : ℕ))
      have hSuffPaths_card : #SuffPaths ≤ a ! := card_saturatedPaths_le_factorial hwy ha_diff
      have hMs_le : ∀ Ms ∈ piSuff,
          (if ReachesAlong (Mfam Ms) x y then ∏ i : SuffIdx, μ i.1.1 (Ms i) else 0) ≤
          ∑ z₁ ∈ SuffPaths,
            if ∀ t : Fin a, (z₁ t.castSucc, z₁ t.succ) ∈ Ms (mkSuffIdx hry hs₀_eq t)
            then ∏ i : SuffIdx, μ i.1.1 (Ms i) else 0 := fun Ms hMs ↦ by
        have hprod0 : 0 ≤ ∏ i : SuffIdx, μ i.1.1 (Ms i) :=
          Finset.prod_nonneg fun i _ ↦ hμ0 i.1.1 (Ms i)
        by_cases hreach : ReachesAlong (Mfam Ms) x y
        · rw [ite_eq_left hreach]
          obtain ⟨-, z₁, hz₁0, hz₁a, hz₁e⟩ := (hw_only Ms hMs hreach).1
          let z₁' : Fin (a + 1) → (Fin D → Fin n) := fun t ↦ z₁ (t : ℕ)
          have hz₁'_edges : ∀ t : Fin a,
              (z₁' t.castSucc, z₁' t.succ) ∈ Ms (mkSuffIdx hry hs₀_eq t) := fun t ↦ by
            have he := hz₁e (t : ℕ) (by omega)
            have hi_lt : s₀ + (t : ℕ) < K := by omega
            have hin : s₀ ≤ s₀ + (t : ℕ) ∧ s₀ + (t : ℕ) < boxRank y := ⟨by omega, by omega⟩
            rw [hrw] at he
            dsimp only [Mfam] at he
            rw [dite_eq_left hi_lt, dite_eq_left hin] at he
            exact he
          have hz₁'_mem : z₁' ∈ SuffPaths := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₁0, ?_, fun t ↦ ?_⟩
            · dsimp only [z₁']; rwa [← ha_diff]
            · rw [hrw]
              exact (h𝒮 (s₀ + (t : ℕ)) (by omega) _
                (Fintype.mem_piFinset.mp hMs (mkSuffIdx hry hs₀_eq t))).1 (hz₁'_edges t)
          have hsingle := Finset.single_le_sum
            (f := fun z₁'' ↦
              if ∀ t : Fin a, (z₁'' t.castSucc, z₁'' t.succ) ∈ Ms (mkSuffIdx hry hs₀_eq t)
              then ∏ i : SuffIdx, μ i.1.1 (Ms i) else 0)
            (fun _ _ ↦ by split_ifs <;> [exact hprod0; exact le_rfl]) hz₁'_mem
          rwa [ite_eq_left hz₁'_edges] at hsingle
        · rw [ite_eq_right hreach]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hprod0; exact le_rfl]
      calc
        (∑ Ms ∈ piSuff,
            if ReachesAlong (Mfam Ms) x y then ∏ i : SuffIdx, μ i.1.1 (Ms i) else 0)
            ≤ ∑ z₁ ∈ SuffPaths, ∑ Ms ∈ piSuff,
                if ∀ t : Fin a, (z₁ t.castSucc, z₁ t.succ) ∈ Ms (mkSuffIdx hry hs₀_eq t)
                then ∏ i : SuffIdx, μ i.1.1 (Ms i) else 0 :=
              (Finset.sum_le_sum hMs_le).trans_eq Finset.sum_comm
        _ ≤ ∑ _z₁ ∈ SuffPaths, ((n : ℝ) / (D : ℝ)) ^ a := Finset.sum_le_sum fun z₁ hz₁ ↦ by
              have hcov : ∀ t : Fin a,
                  (z₁ t.castSucc, z₁ t.succ) ∈ boxCoverEdges D n (s₀ + (t : ℕ)) := fun t ↦ by
                rw [← hrw]; exact (Finset.mem_filter.mp hz₁).2.2.2 t
              exact sum_piSuff_path_edges_le hry hs₀_eq hμ0 hmarg hcov
        _ = (#SuffPaths : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a := by simp
        _ ≤ (a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hSuffPaths_card) (by positivity)
    · rw [Finset.sum_eq_zero fun Ms hMs ↦
        ite_eq_right fun hreach ↦ hwy (hw_only Ms hMs hreach).2]
      positivity

private lemma sum_boxProductMeasure_split_reachesAlong_le {D n K : ℕ}
    {𝒮 : ℕ → Finset (Finset ((Fin D → Fin n) × (Fin D → Fin n)))}
    {μ : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ}
    (hμ0 : ∀ i M, 0 ≤ μ i M)
    (hμ1 : ∀ i < K, ∑ M ∈ 𝒮 i, μ i M = 1)
    (h𝒮 : ∀ i < K, ∀ M ∈ 𝒮 i, IsLayerMatching D n i M)
    (hmarg : ∀ i < K, ∀ e ∈ boxCoverEdges D n i,
      (∑ M ∈ 𝒮 i, if e ∈ M then μ i M else 0) ≤ (n : ℝ) / (D : ℝ))
    {x y : Fin D → Fin n} (hxy : x ≤ y) {a : ℕ} (ha : a ≤ boxRank y - boxRank x)
    (hry : boxRank y ≤ K) :
    (∑ M ∈ Fintype.piFinset (fun i : Fin K ↦ 𝒮 i.1),
      @ite ℝ (ReachesAlong (fun i ↦ if hi : i < K then M ⟨i, hi⟩ else ∅) x y)
        (Classical.propDecidable _) (boxProductMeasure μ M) 0) ≤
      (a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a := by
  classical
  let inSuff : Fin K → Prop := fun i ↦ boxRank y - a ≤ i.1 ∧ i.1 < boxRank y
  let SuffIdx := {i : Fin K // inSuff i}
  let PrefIdx := {i : Fin K // ¬ inSuff i}
  let piAll := Fintype.piFinset (fun i : Fin K ↦ 𝒮 i.1)
  let piPref := Fintype.piFinset (fun i : PrefIdx ↦ 𝒮 i.1.1)
  let piSuff := Fintype.piFinset (fun i : SuffIdx ↦ 𝒮 i.1.1)
  let joinM (Mp : ∀ i : PrefIdx, Finset ((Fin D → Fin n) × (Fin D → Fin n)))
      (Ms : ∀ i : SuffIdx, Finset ((Fin D → Fin n) × (Fin D → Fin n))) (i : Fin K) :=
    if hi : inSuff i then Ms ⟨i, hi⟩ else Mp ⟨i, hi⟩
  let splitEquiv : (∀ i : Fin K, Finset ((Fin D → Fin n) × (Fin D → Fin n))) ≃
      ((∀ i : PrefIdx, Finset ((Fin D → Fin n) × (Fin D → Fin n))) ×
       (∀ i : SuffIdx, Finset ((Fin D → Fin n) × (Fin D → Fin n)))) :=
    { toFun := fun M ↦ (fun i ↦ M i.1, fun i ↦ M i.1)
      invFun := fun p ↦ joinM p.1 p.2
      left_inv := fun M ↦ funext fun i ↦ by dsimp only [joinM]; split_ifs <;> rfl
      right_inv := fun p ↦ by ext i <;> simp [joinM, i.2] }
  let term (M : ∀ i : Fin K, Finset ((Fin D → Fin n) × (Fin D → Fin n))) : ℝ :=
    if ReachesAlong (fun i ↦ if hi : i < K then M ⟨i, hi⟩ else ∅) x y
    then boxProductMeasure μ M else 0
  have hbij : ∑ M ∈ piAll, term M = ∑ p ∈ piPref ×ˢ piSuff, term (joinM p.1 p.2) := by
    refine Finset.sum_bij (fun M _ ↦ splitEquiv M) ?_ (fun _ _ _ _ h ↦ splitEquiv.injective h)
      ?_ (fun M _ ↦ congrArg term (splitEquiv.left_inv M).symm)
    · intro M hM
      have hM' := Fintype.mem_piFinset.mp hM
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ hM' i.1, Fintype.mem_piFinset.mpr fun i ↦ hM' i.1⟩
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      refine ⟨joinM p.1 p.2, Fintype.mem_piFinset.mpr fun i ↦ ?_, splitEquiv.right_inv p⟩
      dsimp only [joinM]
      split_ifs with hi
      · exact Fintype.mem_piFinset.mp hp2 ⟨i, hi⟩
      · exact Fintype.mem_piFinset.mp hp1 ⟨i, hi⟩
  have hsplit_bij : ∑ M ∈ piAll, term M =
      ∑ Mp ∈ piPref, (∏ i : PrefIdx, μ i.1.1 (Mp i)) *
        ∑ Ms ∈ piSuff,
          @ite ℝ (ReachesAlong (fun i ↦ if hi : i < K then joinM Mp Ms ⟨i, hi⟩ else ∅) x y)
            (Classical.propDecidable _) (∏ i : SuffIdx, μ i.1.1 (Ms i)) 0 := by
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun Mp _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Ms _ ↦ ?_
    dsimp only [term]
    split_ifs
    · dsimp only [boxProductMeasure]
      rw [← Fintype.prod_subtype_mul_prod_subtype inSuff (fun i : Fin K ↦ μ i.1 (joinM Mp Ms i)),
        mul_comm]
      congr 1 <;> exact Finset.prod_congr rfl fun i _ ↦ by simp [joinM, i.2]
    · ring
  have hpref_sum1 : ∑ Mp ∈ piPref, ∏ i : PrefIdx, μ i.1.1 (Mp i) = 1 := by
    rw [← Finset.prod_univ_sum (t := fun i : PrefIdx ↦ 𝒮 i.1.1) (f := fun i M ↦ μ i.1.1 M)]
    exact Finset.prod_eq_one fun i _ ↦ hμ1 i.1.1 i.1.isLt
  calc
    (∑ M ∈ piAll,
        @ite ℝ (ReachesAlong (fun i ↦ if hi : i < K then M ⟨i, hi⟩ else ∅) x y)
          (Classical.propDecidable _) (boxProductMeasure μ M) 0)
        = ∑ M ∈ piAll, term M := rfl
    _ = ∑ Mp ∈ piPref, (∏ i : PrefIdx, μ i.1.1 (Mp i)) *
          ∑ Ms ∈ piSuff,
            @ite ℝ (ReachesAlong (fun i ↦ if hi : i < K then joinM Mp Ms ⟨i, hi⟩ else ∅) x y)
              (Classical.propDecidable _) (∏ i : SuffIdx, μ i.1.1 (Ms i)) 0 := hsplit_bij
    _ ≤ ∑ Mp ∈ piPref, (∏ i : PrefIdx, μ i.1.1 (Mp i)) *
          ((a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a) :=
          Finset.sum_le_sum fun Mp hMp ↦ mul_le_mul_of_nonneg_left
            (sum_piSuff_reachesAlong_le hμ0 h𝒮 hmarg hxy ha hry Mp hMp)
            (Finset.prod_nonneg fun i _ ↦ hμ0 i.1.1 (Mp i))
    _ = (a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a := by rw [← Finset.sum_mul, hpref_sum1, one_mul]

/-- **Weak-order rank-gap supersaturation** (`main.tex:327`): for `1 ≤ n`, `1 ≤ D`, `a : ℕ`,
`b : ℝ`, and any `X : Finset (Fin D → Fin n)` with
`(a : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) + b ≤ (#X : ℝ)`,
the number of ordered pairs `(x, y) ∈ X ×ˢ X` satisfying `x ≤ y` and `a ≤ boxRank y - boxRank x`
is at least `b / ((a ! : ℝ) * (n : ℝ) ^ a) * (D : ℝ) ^ a`. Holds for all `a : ℕ` (including
`a = 0`, where diagonal pairs `(x, x)` contribute `#X ≥ b`). -/
theorem card_rankGapComparablePairs_ge {D n a : ℕ} {b : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    {X : Finset (Fin D → Fin n)}
    (hX : (a : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) + b ≤
      (#X : ℝ)) :
    b / ((a ! : ℝ) * (n : ℝ) ^ a) * (D : ℝ) ^ a ≤
      (#((X ×ˢ X).filter fun p ↦ p.1 ≤ p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) : ℝ) := by
  classical
  let Q := (X ×ˢ X).filter fun p ↦ p.1 ≤ p.2 ∧ a ≤ boxRank p.2 - boxRank p.1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rcases le_or_gt b 0 with hb0 | hb_pos
    · refine le_trans ?_ (Nat.cast_nonneg #Q)
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hb0 (by positivity)) (by positivity)
    · have hcardX : #X ≤ 1 := (Finset.card_le_univ X).trans (by simp)
      have hX1 : (#X : ℝ) ≤ 1 := by exact_mod_cast hcardX
      rcases eq_or_ne a 0 with rfl | ha_ne
      · have hdiag : #X ≤ #Q := by
          let diag : (Fin D → Fin 1) ↪ (Fin D → Fin 1) × (Fin D → Fin 1) :=
            ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩
          rw [← Finset.card_map diag]
          refine Finset.card_le_card fun p hp ↦ ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, le_rfl, Nat.zero_le _⟩
        have hbX : b ≤ (#X : ℝ) := by simpa using hX
        have hLHS_eq : b / (((0 : ℕ)! : ℝ) * ((1 : ℕ) : ℝ) ^ 0) * (D : ℝ) ^ 0 = b := by simp
        rw [hLHS_eq]
        exact hbX.trans (Nat.cast_le.mpr hdiag)
      · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha_ne
        have hN1 : (1 : ℝ) ≤ (boxMiddleLayerCard 1 D : ℝ) := by
          exact_mod_cast boxMiddleLayerCard_pos le_rfl D
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
        push_cast at hX
        have hfac1 : 1 ≤ 1 + 3 * (1 : ℝ) / (D : ℝ) := by
          linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD_pos.le]
        have hprod1 :
            1 ≤ (a : ℝ) * (1 + 3 * (1 : ℝ) / (D : ℝ)) * (boxMiddleLayerCard 1 D : ℝ) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha1 hfac1) hN1
        linarith
  · set K := (n - 1) * D
    have hdist : ∀ i : ℕ, ∃ (𝒮ᵢ : Finset (Finset ((Fin D → Fin n) × (Fin D → Fin n))))
        (μᵢ : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ),
        (∀ M, 0 ≤ μᵢ M) ∧
        (i < K → ∑ M ∈ 𝒮ᵢ, μᵢ M = 1) ∧
        (i < K → ∀ M ∈ 𝒮ᵢ, IsLayerMatching D n i M) ∧
        (i < K → 2 * i ≤ K → ∀ M ∈ 𝒮ᵢ,
          (1 - 3 / (D : ℝ)) * (#(boxLayer D n i) : ℝ) ≤ (#M : ℝ) ∧
          (2 * i + (n - 1) ≤ K → #M = #(boxLayer D n i))) ∧
        (i < K → K < 2 * i → ∀ M ∈ 𝒮ᵢ,
          (1 - 3 / (D : ℝ)) * (#(boxLayer D n (i + 1)) : ℝ) ≤ (#M : ℝ) ∧
          (2 * (K - 1 - i) + (n - 1) ≤ K → #M = #(boxLayer D n (i + 1)))) ∧
        (i < K → ∀ e ∈ boxCoverEdges D n i,
          (∑ M ∈ 𝒮ᵢ, if e ∈ M then μᵢ M else 0) ≤ (n : ℝ) / (D : ℝ)) := fun i ↦ by
      by_cases hi : i < K
      · obtain ⟨𝒮ᵢ, μᵢ, h0, h1, hM, hl, hh, hm⟩ := exists_layerMatching_distribution_all hn2 hD hi
        exact ⟨𝒮ᵢ, μᵢ, h0, fun _ ↦ h1, fun _ ↦ hM, fun _ ↦ hl, fun _ ↦ hh, fun _ ↦ hm⟩
      · exact ⟨{∅}, fun _ ↦ 0, fun _ ↦ le_rfl, fun hc ↦ False.elim (hi hc),
          fun hc ↦ False.elim (hi hc), fun hc ↦ False.elim (hi hc),
          fun hc ↦ False.elim (hi hc), fun hc ↦ False.elim (hi hc)⟩
    let 𝒮 (i : ℕ) := (hdist i).choose
    let μ (i : ℕ) := (hdist i).choose_spec.choose
    have hμ0 : ∀ i M, 0 ≤ μ i M := fun i ↦ (hdist i).choose_spec.choose_spec.1
    have hμ1 : ∀ i < K, ∑ M ∈ 𝒮 i, μ i M = 1 := fun i ↦ (hdist i).choose_spec.choose_spec.2.1
    have h𝒮 : ∀ i < K, ∀ M ∈ 𝒮 i, IsLayerMatching D n i M :=
      fun i ↦ (hdist i).choose_spec.choose_spec.2.2.1
    have hlow := fun i ↦ (hdist i).choose_spec.choose_spec.2.2.2.1
    have hhigh := fun i ↦ (hdist i).choose_spec.choose_spec.2.2.2.2.1
    have hmarg := fun i ↦ (hdist i).choose_spec.choose_spec.2.2.2.2.2
    let piAll := Fintype.piFinset (fun i : Fin K ↦ 𝒮 i.1)
    let fam (M : (i : Fin K) → Finset ((Fin D → Fin n) × (Fin D → Fin n))) (i : ℕ) :=
      if hi : i < K then M ⟨i, hi⟩ else ∅
    have hfam_is : ∀ M ∈ piAll, IsLayerMatchingFamily D n (fam M) := fun M hM i ↦ by
      by_cases hi : i < K
      · simpa only [fam, hi, ↓reduceDIte] using h𝒮 i hi _ (Fintype.mem_piFinset.mp hM ⟨i, hi⟩)
      · simp only [fam, hi, ↓reduceDIte]
        exact ⟨Finset.empty_subset _, BipartiteMatching.isMatching_empty _ _⟩
    have hdet_lb : ∀ M ∈ piAll, b ≤ (#(Q.filter fun p ↦ ReachesAlong (fam M) p.1 p.2) : ℝ) := by
      intro M hM
      have hM_fam := hfam_is M hM
      have hroots : (#(chainRoots (fam M)) : ℝ) ≤
          (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) := by
        refine card_chainRoots_le_middleLayer hn2 hD hM_fam (fun i hi h2i ↦ ?_) (fun i hi hgt ↦ ?_)
        · dsimp only [fam]
          rw [dite_eq_left hi]
          exact hlow i hi h2i _ (Fintype.mem_piFinset.mp hM ⟨i, hi⟩)
        · dsimp only [fam]
          rw [dite_eq_left hi]
          exact hhigh i hi hgt _ (Fintype.mem_piFinset.mp hM ⟨i, hi⟩)
      have hpig := card_reachesAlong_rankGap_ge_pigeonhole hM_fam a X
      have hfilt_eq : Q.filter (fun p ↦ ReachesAlong (fam M) p.1 p.2) =
          (X ×ˢ X).filter
            (fun p ↦ ReachesAlong (fam M) p.1 p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) := by
        ext p
        simp only [Q, Finset.mem_filter]
        exact ⟨fun ⟨⟨hpX, _, hgap⟩, hreach⟩ ↦ ⟨hpX, hreach, hgap⟩,
          fun ⟨hpX, hreach, hgap⟩ ↦ ⟨⟨hpX, hreach.le, hgap⟩, hreach⟩⟩
      rw [hfilt_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have hLHS : b ≤ ∑ M ∈ piAll,
        boxProductMeasure μ M * (#(Q.filter fun p ↦ ReachesAlong (fam M) p.1 p.2) : ℝ) := by
      calc
        b = ∑ M ∈ piAll, boxProductMeasure μ M * b := by
              rw [← Finset.sum_mul, sum_boxProductMeasure_eq_one 𝒮 μ hμ1, one_mul]
        _ ≤ ∑ M ∈ piAll,
              boxProductMeasure μ M * (#(Q.filter fun p ↦ ReachesAlong (fam M) p.1 p.2) : ℝ) :=
              Finset.sum_le_sum fun M hM ↦
                mul_le_mul_of_nonneg_left (hdet_lb M hM) (boxProductMeasure_nonneg μ hμ0 M)
    have hswap :
        (∑ M ∈ piAll,
            boxProductMeasure μ M * (#(Q.filter fun p ↦ ReachesAlong (fam M) p.1 p.2) : ℝ)) =
          ∑ p ∈ Q, ∑ M ∈ piAll,
            if ReachesAlong (fam M) p.1 p.2 then boxProductMeasure μ M else 0 := by
      rw [← Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hRHS :
        (∑ p ∈ Q, ∑ M ∈ piAll,
            if ReachesAlong (fam M) p.1 p.2 then boxProductMeasure μ M else 0) ≤
          (#Q : ℝ) * ((a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a) := by
      calc
        (∑ p ∈ Q, ∑ M ∈ piAll,
            if ReachesAlong (fam M) p.1 p.2 then boxProductMeasure μ M else 0)
            ≤ ∑ _p ∈ Q, ((a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a) := Finset.sum_le_sum fun p hp ↦ by
              obtain ⟨hp_le, hp_gap⟩ := (Finset.mem_filter.mp hp).2
              simpa only using sum_boxProductMeasure_split_reachesAlong_le hμ0 hμ1 h𝒮 hmarg hp_le
                hp_gap (boxRank_le_mul p.2)
        _ = (#Q : ℝ) * ((a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a) := by simp
    have hmain : b ≤ (#Q : ℝ) * ((a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a) :=
      hLHS.trans (hswap ▸ hRHS)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfac_pos : (0 : ℝ) < (a ! : ℝ) := by exact_mod_cast Nat.factorial_pos a
    have hcoeff_pos : (0 : ℝ) < (a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a := by positivity
    calc
      b / ((a ! : ℝ) * (n : ℝ) ^ a) * (D : ℝ) ^ a
          = b / ((a ! : ℝ) * ((n : ℝ) / (D : ℝ)) ^ a) := by rw [div_pow]; field_simp
      _ ≤ (#Q : ℝ) := (div_le_iff₀ hcoeff_pos).mpr hmain

/-- **Comparable-pair supersaturation in $[n]^D$** (Theorem 2.1, `main.tex:158–160`): for
`1 ≤ n`, `1 ≤ D`, `1 ≤ a`, `b : ℝ`, and any `X : Finset (Fin D → Fin n)` with
`(a : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) + b ≤ (#X : ℝ)`,
`X` contains at least `b / ((a ! : ℝ) * (n : ℝ) ^ a) * (D : ℝ) ^ a` strict comparable pairs in
`Order.comparablePairs X`. -/
theorem card_comparablePairs_ge_of_card_ge {D n a : ℕ} {b : ℝ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (ha : 1 ≤ a)
    {X : Finset (Fin D → Fin n)}
    (hX : (a : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) + b ≤
      (#X : ℝ)) :
    b / ((a ! : ℝ) * (n : ℝ) ^ a) * (D : ℝ) ^ a ≤
      (#(Order.comparablePairs X) : ℝ) := by
  rw [Order.comparablePairs_eq_filter]
  have hsub :
      ((X ×ˢ X).filter fun p ↦ p.1 ≤ p.2 ∧ a ≤ boxRank p.2 - boxRank p.1) ⊆
        ((X ×ˢ X).filter fun p ↦ p.1 < p.2) := fun p hp ↦ by
    obtain ⟨hpX, hle, hgap⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpX, lt_of_le_of_ne hle fun heq ↦ ?_⟩
    rw [heq, Nat.sub_self] at hgap
    omega
  exact (card_rankGapComparablePairs_ge hn hD hX).trans (by exact_mod_cast Finset.card_le_card hsub)

/-! ### 3. Non-vacuity and sharpness witnesses -/

/-- **Sharpness witness for `1 ≤ a` at `a = 0`**: strict comparable-pair supersaturation fails
when the positivity hypothesis `1 ≤ a` of Theorem 2.1 (`main.tex:159`, "Let `a` and `b` be
positive integers") is dropped. In `[2]^2`, the middle layer `X = boxLayer 2 2 1` satisfies
`0 * (1 + 3 * 2 / 2) * N_{2,2} + 2 ≤ #X`, yet `X` is an antichain with
`#(Order.comparablePairs X) = 0` while `2 / (0! * 2^0) * 2^0 = 2`. -/
theorem not_card_comparablePairs_ge_at_zero :
    ∃ (D n : ℕ) (b : ℝ) (X : Finset (Fin D → Fin n)),
      2 ≤ n ∧ 1 ≤ D ∧ 0 < b ∧
      ((0 : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) + b ≤
        (#X : ℝ)) ∧
      ¬ (b / (((0 : ℕ)! : ℝ) * (n : ℝ) ^ 0) * (D : ℝ) ^ 0 ≤
        (#(Order.comparablePairs X) : ℝ)) := by
  refine ⟨2, 2, 2, boxLayer 2 2 1, le_rfl, by omega, by norm_num, ?_, ?_⟩
  · have hcard : #(boxLayer 2 2 1) = 2 := by rw [card_boxLayer_two_right 2 1]; decide
    rw [hcard]; norm_num
  · rw [Order.card_comparablePairs_eq_zero_iff_isAntichain.mpr (isAntichain_boxLayer 2 2 1)]
    norm_num

/-- **Nontrivial positive witness for comparable-pair supersaturation**: in `[2]^6` (`D = 6, n = 2`)
with `a = 1`, `b = 1`, `X = Finset.univ` satisfies
`1 * (1 + 3 * 2 / 6) * N_{2,6} + 1 = 41 ≤ 64 = #X`, yielding at least `1 / (1! * 2^1) * 6^1 = 3`
strict comparable pairs in `Order.comparablePairs X`. -/
theorem exists_nontrivial_supersaturation_witness :
    ∃ (D n a : ℕ) (b : ℝ) (X : Finset (Fin D → Fin n)),
      2 ≤ n ∧ 1 ≤ D ∧ 1 ≤ a ∧ 0 < b ∧
      ((a : ℝ) * (1 + 3 * (n : ℝ) / (D : ℝ)) * (boxMiddleLayerCard n D : ℝ) + b ≤
        (#X : ℝ)) ∧
      b / ((a ! : ℝ) * (n : ℝ) ^ a) * (D : ℝ) ^ a ≤
        (#(Order.comparablePairs X) : ℝ) := by
  have hN : boxMiddleLayerCard 2 6 = 20 := by rw [boxMiddleLayerCard_two_left]; decide
  have hX : (#(Finset.univ : Finset (Fin 6 → Fin 2)) : ℝ) = 64 := by
    norm_num [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
  have hbound :
      ((1 : ℕ) : ℝ) * (1 + 3 * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) *
        (boxMiddleLayerCard 2 6 : ℝ) + 1 ≤
      (#(Finset.univ : Finset (Fin 6 → Fin 2)) : ℝ) := by
    rw [hN, hX]
    norm_num
  exact ⟨6, 2, 1, 1, Finset.univ, le_rfl, by omega, le_rfl, by norm_num, hbound,
    card_comparablePairs_ge_of_card_ge (by omega) (by omega) le_rfl hbound⟩

/-- Positive and negative witnesses separating `IsChainRoot` and `ReachesAlong` on the
`[Nontrivial]` carrier `Fin 2 → Fin 2` for a valid `IsLayerMatchingFamily 2 2`. -/
theorem exists_nontrivial_reachesAlong_isChainRoot_separation :
    Nontrivial (Fin 2 → Fin 2) ∧
      ∃ (M : ℕ → Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))) (r u : Fin 2 → Fin 2),
        r ≠ u ∧
        IsLayerMatchingFamily 2 2 M ∧
        IsChainRoot M r ∧
        ¬ IsChainRoot M u ∧
        ReachesAlong M r u ∧
        ¬ ReachesAlong M u r := by
  have hnt : Nontrivial (Fin 2 → Fin 2) :=
    ⟨⟨![0, 0], ![1, 0], fun h ↦ by
      have h0 := congrArg (fun x : Fin 2 → Fin 2 ↦ (x 0 : ℕ)) h; simp at h0⟩⟩
  let r : Fin 2 → Fin 2 := ![0, 0]
  let u : Fin 2 → Fin 2 := ![1, 0]
  have hne : r ≠ u := fun h ↦ by
    have h0 := congrArg (fun x : Fin 2 → Fin 2 ↦ (x 0 : ℕ)) h; simp [r, u] at h0
  have he₀ : (r, u) ∈ boxCoverEdges 2 2 0 := by
    rw [mem_boxCoverEdges_iff]
    refine ⟨?_, ?_, lt_of_le_of_ne (fun s ↦ by fin_cases s <;> decide) hne⟩
    · rw [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two]; rfl
    · rw [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two]; rfl
  let M : ℕ → Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) := fun i ↦ if i = 0 then {(r, u)} else ∅
  refine ⟨hnt, M, r, u, hne, fun i ↦ ?_, fun i v hmem ↦ ?_, ?_, ?_, fun hur ↦ ?_⟩
  · dsimp only [M]
    split_ifs with hi
    · subst hi
      exact ⟨Finset.singleton_subset_iff.mpr he₀, BipartiteMatching.isMatching_singleton _ _ _⟩
    · exact ⟨Finset.empty_subset _, BipartiteMatching.isMatching_empty _ _⟩
  · dsimp only [M] at hmem
    split_ifs at hmem with hi
    · exact hne (Prod.mk.inj (Finset.mem_singleton.mp hmem)).2
    · exact Finset.notMem_empty _ hmem
  · rw [isChainRoot_iff]
    push Not
    exact ⟨0, r, by simp [M]⟩
  · have hrr : boxRank r = 0 := by rw [boxRank_apply, Fin.sum_univ_two]; rfl
    have hru : boxRank u = 1 := by rw [boxRank_apply, Fin.sum_univ_two]; rfl
    refine ⟨fun s ↦ by fin_cases s <;> decide, fun t ↦ if t = 0 then r else u, rfl, ?_,
      fun t ht ↦ ?_⟩
    · dsimp only
      rw [hrr, hru, ite_eq_right (by decide : (1 - 0 : ℕ) ≠ 0)]
    · have ht0 : t = 0 := by omega
      subst ht0
      dsimp only [M]
      rw [hrr, Nat.add_zero, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      exact Finset.mem_singleton_self (r, u)
  · have hle : (u 0 : ℕ) ≤ (r 0 : ℕ) := hur.le 0
    simp [r, u] at hle

end Papers.arxiv_2112_02436
