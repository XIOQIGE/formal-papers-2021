module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kaya, Melis Bolat, Serkan Onar, Bayram
   Ali Ersoy, Kostaq Hila, "$\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings",
   arXiv:2111.02501 (v2), https://arxiv.org/abs/2111.02501. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_02501.Defs
public import Mathlib.Tactic.TFAE

import Mathlib.Data.Nat.Find

/-!
# $\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings

This module formalizes Section 4 ("$\phi$-$\delta$-primary Hyperideals in Krasner Hyperrings")
of `arXiv:2111.02501v2`, developing the general theory of $\phi$-$\delta$-primary hyperideals
over canonical `Hyperideal`, `HyperidealReduction`, `HyperidealExpansion`, `KrasnerHom`,
`KrasnerLocalization`, and `KrasnerProd` carriers:

1. **Monotonicity and $w$-$\delta$-primary hierarchy (`isPhiDeltaPrimary_of_le_left` through
   `isAlmostDeltaPrimary_of_isNAlmostDeltaPrimary`)**: order-monotonicity in both the reduction
   and expansion arguments, specializations from $\phi$-prime and $\delta$-primary hyperideals,
   and the implication chain from weakly $\delta$-primary through $w$-$\delta$-primary and
   $n$-almost $\delta$-primary to almost $\delta$-primary hyperideals.
2. **Directed suprema (`isPhiDeltaPrimary_iSup_of_directed`)**: closure of $\phi$-$\delta$-primary
   hyperideals under nonempty directed joins `⨆ i, M i` in unital Krasner hyperrings.
3. **Five-way characterization (`isPhiDeltaPrimary_tfae`)**: equivalence among elementwise
   $\phi$-$\delta$-primality, element colon unions $(N : a) = N \cup (\phi(N) : a)$, element
   colon dichotomy $(N : a) = N$ or $(\phi(N) : a)$, hyperideal-product primality
   $K \cdot L \subseteq N$ with $K \cdot L \nsubseteq \phi(N)$, and hyperideal-colon
   dichotomy $(N : M) = N$ or $(\phi(N) : M)$ for $M \nsubseteq \delta(N)$.
4. **Element-colon preservation, radical collapse, and $\delta$-primality criterion
   (`isPhiDeltaPrimary_colonElem`, `expansion_eq_deltaOne_of_isPhiDeltaPrimary`,
   `isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le`): stability under $(T : a)$ for
   $a \notin T$, collapse $\delta(T) = \sqrt{T}$ when $\sqrt{\phi(T)} \subseteq \delta(T)$, and
   reduction to $\delta$-primality when $\delta(T) \cdot T \nsubseteq \phi(T)$.
5. **Global expansions and reductions, morphisms, quotients, and localizations
   (`IsGlobalExpansion`, `IsGlobalCommExpansion`, `IsGlobalReduction`, `IsGlobalCommReduction`,
   `isPhiDeltaPrimary_comap`, `isPhiDeltaPrimary_iff_map_of_surjective`,
   `isPhiDeltaPrimary_subtype_comap`, `isPhiDeltaPrimary_iff_quotient`,
   `isPhiDeltaPrimary_iff_weakly_quotient`, `isPhiDeltaPrimary_localize`)**: pullback and
   surjective pushforward along good Krasner homomorphisms, subhyperring and quotient corollaries,
   reduction to weakly $\delta$-primary in $R \⧸ \phi(N)$, and localization transfer.
6. **Cartesian product constructions and classification (`isPhiDeltaPrimary_prod_of_eq` through
   `isPhiDeltaPrimary_prod_iff`)**: sufficient conditions and complete classification of
   $(\varphi_1 \times \varphi_2)$-$(\gamma_1 \times \gamma_2)$-primary hyperideals in
   $R_1 \times R_2$.

## Main declarations
- `isPhiDeltaPrimary_of_le_left`, `isPhiDeltaPrimary_of_le_right`,
  `isPhiDeltaPrimary_of_isPhiPrime`, `isPhiDeltaPrimary_of_isDeltaPrimary`,
  `isOmegaDeltaPrimary_of_isWeaklyDeltaPrimary`, `isNAlmostDeltaPrimary_of_isOmegaDeltaPrimary`,
  `isNAlmostDeltaPrimary_of_succ`, `isAlmostDeltaPrimary_of_isNAlmostDeltaPrimary`:
  monotonicity and $w$-$\delta$-primary specialization hierarchy.
- `isPhiDeltaPrimary_iSup_of_directed`: closure under nonempty directed joins.
- `isPhiDeltaPrimary_tfae`: five-way equivalence characterizing $\phi$-$\delta$-primary proper
  hyperideals.
- `isPhiDeltaPrimary_colonElem`, `expansion_eq_deltaOne_of_isPhiDeltaPrimary`,
  `isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le`: colon stability, radical equality, and
  $\delta$-primality criterion.
- `IsGlobalExpansion`, `IsGlobalCommExpansion`, `IsGlobalReduction`, `IsGlobalCommReduction`,
  `isGlobalExpansion_deltaZero`, `isGlobalCommExpansion_deltaOne`, `isGlobalReduction_phiEmpty`,
  `isGlobalReduction_phiZero`, `isGlobalReduction_phiOne`: global expansion and reduction
  predicates and standard instances.
- `isPhiDeltaPrimary_comap`, `isPhiDeltaPrimary_iff_map_of_surjective`,
  `isPhiDeltaPrimary_subtype_comap`, `isPhiDeltaPrimary_iff_quotient`,
  `isPhiDeltaPrimary_iff_weakly_quotient`, `isPhiDeltaPrimary_localize`: functorial, quotient,
  and localization transfer theorems.
- `isPhiDeltaPrimary_prod_of_eq`, `isPhiDeltaPrimary_prod_top_of_isDeltaPrimary`,
  `isPhiDeltaPrimary_top_prod_of_isDeltaPrimary`, `isPhiDeltaPrimary_prod_top_of_top_eq`,
  `isPhiDeltaPrimary_top_prod_of_top_eq`, `isPhiDeltaPrimary_prod_iff`: Cartesian product
  constructions and classification.

## Source correspondence
- Compiled source: `main.tex` (`arXiv:2111.02501v2`), Section 4:
  - Proposition `\label{p1}` (lines 1019–1038): `isPhiDeltaPrimary_of_le_left` through
    `isAlmostDeltaPrimary_of_isNAlmostDeltaPrimary`.
  - Proposition (lines 1053–1062): `isPhiDeltaPrimary_iSup_of_directed`.
  - Theorem `\label{tm1}` (lines 1099–1114): `isPhiDeltaPrimary_tfae`.
  - Theorem (lines 1156–1164): `isPhiDeltaPrimary_colonElem`,
    `expansion_eq_deltaOne_of_isPhiDeltaPrimary`.
  - Theorem (lines 1196–1200): `isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le`.
  - Definition & Examples (lines 1220–1231): `IsGlobalExpansion`, `IsGlobalCommExpansion`,
    `IsGlobalReduction`, `IsGlobalCommReduction`, and standard examples.
  - Theorem `\label{thom}` (lines 1233–1248): `isPhiDeltaPrimary_comap`,
    `isPhiDeltaPrimary_iff_map_of_surjective`.
  - Corollary `\label{cfac}` (lines 1284–1294): `isPhiDeltaPrimary_subtype_comap`,
    `isPhiDeltaPrimary_iff_quotient`.
  - Theorem `\label{tweak}` (lines 1296–1300): `isPhiDeltaPrimary_iff_weakly_quotient`.
  - Proposition `\label{ploc}` (lines 1321–1329): `isPhiDeltaPrimary_localize`.
  - Proposition `\label{propcart}` (lines 1354–1373): `isPhiDeltaPrimary_prod_of_eq` through
    `isPhiDeltaPrimary_top_prod_of_top_eq`.
  - Theorem `\label{thcart}` (lines 1399–1412): `isPhiDeltaPrimary_prod_iff`.

## Formalization notes
- In Theorem (lines 1156–1160), properness of `(T : a)` requires `a ∉ T` (if `a ∈ T`, then
  `(T : a) = ⊤`).
- In Theorem (lines 1196–1200), the inductive sum step `(a + b) * (m + m') ⊆ T - ϕ(T)` with
  `b ∈ δ(T)` and `m' ∈ T` requires `b * m ∈ T` (and `b * m ∈ ϕ(T)` when `a * m ∈ ϕ(T)`), which
  is stated explicitly in `isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le`.
- At line 1230, $\phi_0$ is global on `μ : KrasnerHom R S` if and only if `Hyperideal.ker μ = ⊥`,
  since `μ⁻¹({0}) = Hyperideal.ker μ`; `isGlobalReduction_phiZero` includes `Hyperideal.ker μ = ⊥`
  and `not_isGlobalReduction_phiZero` witnesses the general failure.
- In Theorem `\label{tweak}` (lines 1296–1300), forming `R ⧸ ϕ(N)` requires `ϕ(N) = some I`
  (`ϕ(N) ≠ ∅`).
- In Theorem `\label{thcart}` (lines 1399–1412), deducing `N_i = R_i` from `1 ∈ γ_i(N_i)` at
  line 1428 requires that each `γ_i` preserves properness (`I ≠ ⊤ → γ_i I ≠ ⊤`).
-/

@[expose] public section

namespace Papers.arxiv_2111_02501

/-! ### Private Helpers -/

private lemma isPhiDeltaPrimary_of_leReductionVal {R : Type*} [NonUnitalKrasnerHyperring R]
    {ϕ σ : Hyperideal R → Option (Hyperideal R)} {δ : HyperidealExpansion R} {N : Hyperideal R}
    (hϕ : leReductionVal (ϕ N) (σ N)) (hN : IsPhiDeltaPrimary ϕ δ N) :
    IsPhiDeltaPrimary σ δ N :=
  ⟨hN.1, fun a b hab hnot ↦ hN.2 a b hab fun hmem ↦ hnot (hϕ hmem)⟩

private lemma exists_index_of_directed_list {R : Type*} [NonUnitalKrasnerHyperring R]
    {ι : Type*} [Nonempty ι] {M : ι → Hyperideal R} (hdir : Directed (· ≤ ·) M) :
    ∀ l : List R, (∀ y ∈ l, ∃ i, y ∈ M i) → ∃ i₀ : ι, ∀ y ∈ l, y ∈ M i₀
  | [], _ => ⟨Classical.arbitrary ι, fun _ hy ↦ by simp at hy⟩
  | y :: ys, hl => by
    obtain ⟨i₁, hy⟩ := hl y List.mem_cons_self
    obtain ⟨i₂, hys⟩ := exists_index_of_directed_list hdir ys
      (fun z hz ↦ hl z (List.mem_cons_of_mem y hz))
    obtain ⟨i₀, hi₁, hi₂⟩ := hdir i₁ i₂
    refine ⟨i₀, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hi₁ hy
    · exact hi₂ (hys z hz)

/-! ### Monotonicity and the $w$-$\delta$-Primary Hierarchy (Proposition `\ref{p1}`) -/

section MonotonicityAndHierarchy

/-- Proposition `\ref{p1}` (i): if `ϕ ≤ σ` pointwise and `N` is `ϕ`-`δ`-primary, then `N` is
`σ`-`δ`-primary. -/
theorem isPhiDeltaPrimary_of_le_left {R : Type*} [NonUnitalKrasnerHyperring R]
    {ϕ σ : HyperidealReduction R} {δ : HyperidealExpansion R} {N : Hyperideal R}
    (hϕ : HyperidealReduction.Le ϕ σ) (hN : IsPhiDeltaPrimary ϕ δ N) :
    IsPhiDeltaPrimary σ δ N :=
  isPhiDeltaPrimary_of_leReductionVal (hϕ N) hN

/-- Proposition `\ref{p1}` (ii): if `δ ≤ γ` pointwise and `N` is `ϕ`-`δ`-primary, then `N` is
`ϕ`-`γ`-primary. -/
theorem isPhiDeltaPrimary_of_le_right {R : Type*} [NonUnitalKrasnerHyperring R]
    {ϕ : HyperidealReduction R} {δ γ : HyperidealExpansion R} {N : Hyperideal R}
    (hδ : HyperidealExpansion.Le δ γ) (hN : IsPhiDeltaPrimary ϕ δ N) :
    IsPhiDeltaPrimary ϕ γ N :=
  ⟨hN.1, fun a b hab hnot ↦ (hN.2 a b hab hnot).imp id fun hb ↦ hδ N hb⟩

/-- Proposition `\ref{p1}` (iii): every `ϕ`-prime hyperideal is `ϕ`-`δ`-primary. -/
theorem isPhiDeltaPrimary_of_isPhiPrime {R : Type*} [NonUnitalKrasnerHyperring R]
    {ϕ : HyperidealReduction R} {δ : HyperidealExpansion R} {N : Hyperideal R}
    (hN : IsPhiPrime ϕ N) : IsPhiDeltaPrimary ϕ δ N :=
  isPhiDeltaPrimary_of_le_right (deltaZero_le δ)
    ((isPhiPrime_iff_isPhiDeltaPrimary_deltaZero ϕ N).mp hN)

/-- Proposition `\ref{p1}` (iv): every `δ`-primary hyperideal is `ϕ`-`δ`-primary. -/
theorem isPhiDeltaPrimary_of_isDeltaPrimary {R : Type*} [NonUnitalKrasnerHyperring R]
    {ϕ : HyperidealReduction R} {δ : HyperidealExpansion R} {N : Hyperideal R}
    (hN : IsDeltaPrimary δ N) : IsPhiDeltaPrimary ϕ δ N :=
  isPhiDeltaPrimary_of_le_left (fun _ ↦ leReductionVal_none _)
    ((isDeltaPrimary_iff_isPhiDeltaPrimary_phiEmpty δ N).mp hN)

/-- Proposition `\ref{p1}` (v), first step: every weakly `δ`-primary hyperideal is
`w`-`δ`-primary. -/
theorem isOmegaDeltaPrimary_of_isWeaklyDeltaPrimary {R : Type*} [KrasnerHyperring R]
    {δ : HyperidealExpansion R} {N : Hyperideal R} (hN : IsWeaklyDeltaPrimary δ N) :
    IsOmegaDeltaPrimary δ N :=
  isPhiDeltaPrimary_of_le_left (phiZero_le_phiOmega R) hN

/-- Proposition `\ref{p1}` (v), second step: every `w`-`δ`-primary hyperideal is
`n`-almost `δ`-primary for all `1 ≤ n`. -/
theorem isNAlmostDeltaPrimary_of_isOmegaDeltaPrimary {R : Type*} [KrasnerHyperring R]
    {δ : HyperidealExpansion R} {N : Hyperideal R} (hN : IsOmegaDeltaPrimary δ N)
    (n : ℕ) (hn : 1 ≤ n) : IsNAlmostDeltaPrimary n hn δ N :=
  isPhiDeltaPrimary_of_le_left (phiOmega_le_phiPow R n hn) hN

/-- Descending chain for `n`-almost `δ`-primary hyperideals (`1 ≤ n`). -/
theorem isNAlmostDeltaPrimary_of_succ {R : Type*} [KrasnerHyperring R]
    {δ : HyperidealExpansion R} {N : Hyperideal R} {n : ℕ} (hn : 1 ≤ n)
    (hN : IsNAlmostDeltaPrimary (n + 1) (Nat.le_succ_of_le hn) δ N) :
    IsNAlmostDeltaPrimary n hn δ N :=
  isPhiDeltaPrimary_of_le_left (phiPow_succ_le_phiPow R n hn) hN

/-- Proposition `\ref{p1}` (v), third step: every `n`-almost `δ`-primary hyperideal (`2 ≤ n`) is
almost `δ`-primary. -/
theorem isAlmostDeltaPrimary_of_isNAlmostDeltaPrimary {R : Type*} [KrasnerHyperring R]
    {δ : HyperidealExpansion R} {N : Hyperideal R} {n : ℕ} (hn : 2 ≤ n)
    (hN : IsNAlmostDeltaPrimary n (le_trans (by decide) hn) δ N) :
    IsAlmostDeltaPrimary δ N :=
  isPhiDeltaPrimary_of_le_left (phiPow_le_phiTwo R hn) hN

end MonotonicityAndHierarchy

/-! ### Directed Suprema of $\phi$-$\delta$-Primary Hyperideals -/

section DirectedSupremum

/-- The supremum `⨆ i, M i` of a nonempty directed family of `ϕ`-`δ`-primary hyperideals in a
unital Krasner hyperring is `ϕ`-`δ`-primary. -/
theorem isPhiDeltaPrimary_iSup_of_directed {R : Type*} [KrasnerHyperring R]
    {ι : Type*} [Nonempty ι] {ϕ : HyperidealReduction R} {δ : HyperidealExpansion R}
    {M : ι → Hyperideal R} (hdir : Directed (· ≤ ·) M)
    (hM : ∀ i : ι, IsPhiDeltaPrimary ϕ δ (M i)) :
    IsPhiDeltaPrimary ϕ δ (⨆ i, M i) := by
  refine ⟨fun htop ↦ ?_, fun a b hab hnot ↦ ?_⟩
  · have h1 : (1 : R) ∈ ⨆ i, M i := htop ▸ trivial
    rcases Hyperideal.mem_iSup_iff.mp h1 with ⟨l, hl, h1l⟩
    obtain ⟨i₀, hi₀⟩ := exists_index_of_directed_list hdir l hl
    exact (hM i₀).1 (Hyperideal.eq_top_iff_one_mem.mpr ((M i₀).haddList_subset hi₀ h1l))
  · rcases Hyperideal.mem_iSup_iff.mp hab with ⟨l, hl, habl⟩
    obtain ⟨i₀, hi₀⟩ := exists_index_of_directed_list hdir l hl
    have hab₀ : a * b ∈ M i₀ := (M i₀).haddList_subset hi₀ habl
    have hnot₀ : a * b ∉ reductionSet (ϕ (M i₀)) := fun hmem ↦
      hnot (ϕ.mono (le_iSup M i₀) hmem)
    exact (hM i₀).2 a b hab₀ hnot₀ |>.imp
      (fun ha ↦ le_iSup M i₀ ha)
      (fun hb ↦ δ.mono (le_iSup M i₀) hb)

end DirectedSupremum

/-! ### Five-Way Characterization (Theorem `\ref{tm1}`) -/

section Characterization

/-- Theorem `\ref{tm1}`: five-way equivalence characterizing `ϕ`-`δ`-primary proper hyperideals
`N ≠ ⊤` in a commutative Krasner hyperring. -/
theorem isPhiDeltaPrimary_tfae {R : Type*} [CommKrasnerHyperring R]
    (ϕ : HyperidealReduction R) (δ : HyperidealExpansion R) {N : Hyperideal R} (hN : N ≠ ⊤) :
    List.TFAE
      [IsPhiDeltaPrimary ϕ δ N,
       ∀ a : R, a ∉ δ N → (N.colonElem a : Set R) = (N : Set R) ∪ colonOptionElem (ϕ N) a,
       ∀ a : R, a ∉ δ N →
         (N.colonElem a : Set R) = (N : Set R) ∨
         (N.colonElem a : Set R) = colonOptionElem (ϕ N) a,
       ∀ K L : Hyperideal R, K * L ≤ N → ¬ leReductionVal (some (K * L)) (ϕ N) →
         K ≤ N ∨ L ≤ δ N,
       ∀ M : Hyperideal R, ¬ (M ≤ δ N) →
         (N.colon M : Set R) = (N : Set R) ∨ (N.colon M : Set R) = colonOption (ϕ N) M] := by
  tfae_have 1 → 2 := by
    intro hphi a haδ
    refine Set.Subset.antisymm (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · have hma : m * a ∈ N := hm
      by_cases hred : m * a ∈ reductionSet (ϕ N)
      · exact .inr hred
      · exact .inl ((hphi.2 m a hma hred).resolve_right haδ)
    · rcases hm with hmN | hmcol
      · exact Hyperideal.le_colonElem hmN
      · exact ϕ.apply_le N hmcol
  tfae_have 2 → 3 := by
    intro h2 a haδ
    have heq := h2 a haδ
    cases hϕN : ϕ N with
    | none =>
      left
      simpa [hϕN] using heq
    | some I =>
      rw [hϕN, colonOptionElem_some] at heq
      rw [colonOptionElem_some]
      rcases Hyperideal.eq_or_eq_of_eq_union heq with hcol | hcol
      · exact .inl (congrArg SetLike.coe hcol)
      · exact .inr (congrArg SetLike.coe hcol)
  tfae_have 3 → 4 := by
    intro h3 K L hKL hnot
    by_cases hLδ : L ≤ δ N
    · exact .inr hLδ
    · left
      have hexL : ∃ m ∈ L, m ∉ δ N := by
        by_contra hall
        push Not at hall
        exact hLδ hall
      obtain ⟨m₀, hm₀L, hm₀δ⟩ := hexL
      have hsub_col : ∀ y ∈ L, K ≤ N.colonElem y := fun y hy x hx ↦
        hKL (Hyperideal.mul_mem_mul hx hy)
      rcases h3 m₀ hm₀δ with heq | heq
      · intro x hxK
        have hx : x ∈ (N.colonElem m₀ : Set R) := hsub_col m₀ hm₀L hxK
        rwa [heq] at hx
      · cases hϕN : ϕ N with
        | none =>
          have h0 : (0 : R) ∈ (N.colonElem m₀ : Set R) := (N.colonElem m₀).zero_mem
          rw [heq, hϕN, colonOptionElem_none] at h0
          exact False.elim h0
        | some I =>
          rw [hϕN, colonOptionElem_some] at heq
          rw [hϕN, leReductionVal_some_iff, Hyperideal.mul_le] at hnot
          push Not at hnot
          obtain ⟨x₀, hx₀K, y₀, hy₀L, hx₀y₀I⟩ := hnot
          have hm₀I : ∀ x ∈ K, x * m₀ ∈ I := fun x hxK ↦ by
            have hx : x ∈ (N.colonElem m₀ : Set R) := hsub_col m₀ hm₀L hxK
            rw [heq, SetLike.mem_coe, Hyperideal.mem_colonElem_iff] at hx
            exact hx
          by_cases hy₀δ : y₀ ∈ δ N
          · obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty y₀ m₀
            have hzL : z ∈ L := L.hadd_subset hy₀L hm₀L hz
            have hzδ : z ∉ δ N := fun hm ↦
              hm₀δ ((δ N).hadd_subset ((δ N).neg_mem hy₀δ) hm (Polygroup.mem_hadd_rev hz).2)
            rcases h3 z hzδ with hze | hze
            · intro x hxK
              have hx : x ∈ (N.colonElem z : Set R) := hsub_col z hzL hxK
              rwa [hze] at hx
            · exfalso
              have hx₀z : x₀ * z ∈ I := by
                have hx : x₀ ∈ (N.colonElem z : Set R) := hsub_col z hzL hx₀K
                rwa [hze, hϕN, colonOptionElem_some, SetLike.mem_coe,
                  Hyperideal.mem_colonElem_iff] at hx
              have hmem : x₀ * z ∈ HyperAdd.hadd (x₀ * y₀) (x₀ * m₀) :=
                NonUnitalKrasnerHyperring.mul_hadd x₀ y₀ m₀ ▸ ⟨z, hz, rfl⟩
              exact hx₀y₀I (I.hadd_subset hx₀z (I.neg_mem (hm₀I x₀ hx₀K))
                (Polygroup.mem_hadd_rev hmem).1)
          · rcases h3 y₀ hy₀δ with hye | hye
            · intro x hxK
              have hx : x ∈ (N.colonElem y₀ : Set R) := hsub_col y₀ hy₀L hxK
              rwa [hye] at hx
            · exfalso
              have hx₀y₀ : x₀ * y₀ ∈ I := by
                have hx : x₀ ∈ (N.colonElem y₀ : Set R) := hsub_col y₀ hy₀L hx₀K
                rwa [hye, hϕN, colonOptionElem_some, SetLike.mem_coe,
                  Hyperideal.mem_colonElem_iff] at hx
              exact hx₀y₀I hx₀y₀
  tfae_have 4 → 5 := by
    intro h4 M hMδ
    let K := N.colon M
    have hKM : K * M ≤ N := Hyperideal.colon_mul_le
    by_cases hnot : leReductionVal (some (K * M)) (ϕ N)
    · right
      refine Set.Subset.antisymm (fun r hr x hxM ↦ ?_) (fun r hr x hxM ↦ ?_)
      · exact hnot (Hyperideal.mul_mem_mul hr hxM)
      · exact ϕ.apply_le N (hr x hxM)
    · left
      have hKN : K ≤ N := (h4 K M hKM hnot).resolve_right hMδ
      exact SetLike.coe_set_eq.mpr (le_antisymm hKN Hyperideal.le_colon)
  tfae_have 5 → 1 := by
    intro h5
    refine ⟨hN, fun a b hab hnot ↦ ?_⟩
    by_cases hbδ : b ∈ δ N
    · exact .inr hbδ
    · left
      let M := Hyperideal.span ({b} : Set R)
      have hMδ : ¬ (M ≤ δ N) := fun hle ↦
        hbδ (hle (Hyperideal.subset_span (Set.mem_singleton b)))
      have haM : a ∈ N.colon M := by
        rw [← Hyperideal.colonElem_eq_colon_span]
        exact hab
      rcases h5 M hMδ with heq | heq
      · exact SetLike.mem_coe.mp (heq ▸ (show a ∈ (N.colon M : Set R) from haM))
      · exfalso
        have ha_opt : a ∈ colonOption (ϕ N) M := by
          rw [← heq]
          exact haM
        exact hnot (ha_opt b (Hyperideal.subset_span (Set.mem_singleton b)))
  tfae_finish

end Characterization

/-! ### Element-Colon Stability, Radical Collapse, and $\delta$-Primality Criterion -/

section ColonRadicalAndReduction

/-- Theorem (i) (lines 1156–1160): if `T` is `ϕ`-`δ`-primary, `a ∉ T`, and
`colonOptionElem (ϕ T) a = reductionSet (ϕ (T.colonElem a))`, then `T.colonElem a` is
`ϕ`-`δ`-primary. -/
theorem isPhiDeltaPrimary_colonElem {R : Type*} [CommKrasnerHyperring R]
    {ϕ : HyperidealReduction R} {δ : HyperidealExpansion R} {T : Hyperideal R}
    (hT : IsPhiDeltaPrimary ϕ δ T) {a : R} (ha : a ∉ T)
    (hcomm : colonOptionElem (ϕ T) a = reductionSet (ϕ (T.colonElem a))) :
    IsPhiDeltaPrimary ϕ δ (T.colonElem a) := by
  refine ⟨mt Hyperideal.colonElem_eq_top_iff.mp ha, fun x m hxm hnot ↦ ?_⟩
  have hxam : (x * a) * m ∈ T := by
    change (x * m) * a ∈ T at hxm
    rwa [mul_assoc, mul_comm m a, ← mul_assoc] at hxm
  have hxam_not : (x * a) * m ∉ reductionSet (ϕ T) := by
    rw [mul_assoc, mul_comm a m, ← mul_assoc]
    change x * m ∉ colonOptionElem (ϕ T) a
    rwa [hcomm]
  exact (hT.2 (x * a) m hxam hxam_not).imp id
    (fun hmδ ↦ δ.mono Hyperideal.le_colonElem hmδ)

/-- Theorem (ii) (lines 1161–1164): if `δ ≤ δ_1`, `T` is `ϕ`-`δ`-primary, and
`√(ϕ T) ⊆ δ T`, then `δ T = δ_1 T`. -/
theorem expansion_eq_deltaOne_of_isPhiDeltaPrimary {R : Type*} [CommKrasnerHyperring R]
    {ϕ : HyperidealReduction R} {δ : HyperidealExpansion R}
    (hδ : HyperidealExpansion.Le δ (deltaOne R)) {T : Hyperideal R}
    (hT : IsPhiDeltaPrimary ϕ δ T)
    (hrad : ∀ x : R, (∃ k : ℕ, 0 < k ∧ x ^ k ∈ reductionSet (ϕ T)) → x ∈ δ T) :
    δ T = deltaOne R T := by
  refine le_antisymm (hδ T) fun x hx ↦ ?_
  have hex : ∃ k : ℕ, 0 < k ∧ x ^ k ∈ T := (Hyperideal.mem_radical_iff_of_ne_top hT.1).mp hx
  classical
  let k := Nat.find hex
  have hk : 0 < k ∧ x ^ k ∈ T := Nat.find_spec hex
  by_cases hk1 : k = 1
  · rw [hk1, pow_one] at hk
    exact δ.le_apply T hk.2
  · by_cases hx_red : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ reductionSet (ϕ T)
    · exact hrad x hx_red
    · have hxk_not : x ^ k ∉ reductionSet (ϕ T) := fun hmem ↦ hx_red ⟨k, hk.1, hmem⟩
      have hkm1 : x ^ (k - 1) ∉ T := fun hmem ↦
        Nat.find_min hex (Nat.sub_lt hk.1 Nat.one_pos) ⟨by omega, hmem⟩
      have hpow : x ^ (k - 1) * x = x ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact (hT.2 (x ^ (k - 1)) x (hpow.symm ▸ hk.2) (hpow.symm ▸ hxk_not)).resolve_left hkm1

/-- Theorem (lines 1196–1200): if `T` is `ϕ`-`δ`-primary, `¬ (δ T * T ≤ ϕ T)`, and
`b ∈ δ T` preserves membership in `T` and `ϕ T` on products `a * m ∈ T`, then `T` is
`δ`-primary. -/
theorem isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le {R : Type*} [CommKrasnerHyperring R]
    {ϕ : HyperidealReduction R} {δ : HyperidealExpansion R} {T : Hyperideal R}
    (hT : IsPhiDeltaPrimary ϕ δ T) (hnot : ¬ leReductionVal (some (δ T * T)) (ϕ T))
    (hbm : ∀ a m : R, a * m ∈ T → ∀ b ∈ δ T,
      b * m ∈ T ∧ (a * m ∈ reductionSet (ϕ T) → b * m ∈ reductionSet (ϕ T))) :
    IsDeltaPrimary δ T := by
  refine ⟨hT.1, fun x y hxy ↦ ?_⟩
  by_cases hxy_red : x * y ∈ reductionSet (ϕ T)
  · cases hϕ : ϕ T with
    | none => rw [hϕ] at hxy_red; exact False.elim hxy_red
    | some I =>
      rw [hϕ, reductionSet_some, SetLike.mem_coe] at hxy_red
      rw [hϕ, leReductionVal_some_iff, Hyperideal.mul_le] at hnot
      push Not at hnot
      obtain ⟨b, hbδ, m', hm'T, hbm'I⟩ := hnot
      by_cases hxT : ∃ n ∈ T, x * n ∉ I
      · obtain ⟨n, hnT, hxnI⟩ := hxT
        obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty y n
        have hxz_mem : x * z ∈ HyperAdd.hadd (x * y) (x * n) :=
          NonUnitalKrasnerHyperring.mul_hadd x y n ▸ ⟨z, hz, rfl⟩
        have hxz_red : x * z ∉ reductionSet (ϕ T) := by
          rw [hϕ, reductionSet_some, SetLike.mem_coe]; intro hm
          exact hxnI (I.hadd_subset (I.neg_mem hxy_red) hm (Polygroup.mem_hadd_rev hxz_mem).2)
        refine (hT.2 x z (T.hadd_subset hxy (T.mul_left_mem x hnT) hxz_mem) hxz_red).imp id
          fun hzδ ↦ (δ T).hadd_subset hzδ ((δ T).neg_mem (δ.le_apply T hnT))
            (Polygroup.mem_hadd_rev hz).1
      · push Not at hxT
        by_cases hyT : ∃ c ∈ T, c * y ∉ I
        · obtain ⟨c, hcT, hcyI⟩ := hyT
          obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty x c
          have hwy_mem : w * y ∈ HyperAdd.hadd (x * y) (c * y) :=
            NonUnitalKrasnerHyperring.hadd_mul x c y ▸ ⟨w, hw, rfl⟩
          have hwy_red : w * y ∉ reductionSet (ϕ T) := by
            rw [hϕ, reductionSet_some, SetLike.mem_coe]; intro hm
            exact hcyI (I.hadd_subset (I.neg_mem hxy_red) hm (Polygroup.mem_hadd_rev hwy_mem).2)
          refine (hT.2 w y (T.hadd_subset hxy (T.mul_right_mem y hcT) hwy_mem) hwy_red).imp
            (fun hwT ↦ T.hadd_subset hwT (T.neg_mem hcT) (Polygroup.mem_hadd_rev hw).1) id
        · push Not at hyT
          have hyx : y * x ∈ T := mul_comm x y ▸ hxy
          have hyx_red : y * x ∈ reductionSet (ϕ T) := by
            rw [hϕ, reductionSet_some, SetLike.mem_coe, mul_comm]; exact hxy_red
          obtain ⟨hbxT, hbx_red⟩ := hbm y x hyx b hbδ
          have hbxI : b * x ∈ I := by
            have hb := hbx_red hyx_red; rwa [hϕ, reductionSet_some, SetLike.mem_coe] at hb
          obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty y b
          obtain ⟨v, hv⟩ := Polygroup.hadd_nonempty x m'
          have hw₀ : u * v ∈ HyperAdd.hadd (u * x) (u * m') :=
            NonUnitalKrasnerHyperring.mul_hadd u x m' ▸ ⟨v, hv, rfl⟩
          have hux_mem : u * x ∈ HyperAdd.hadd (y * x) (b * x) :=
            NonUnitalKrasnerHyperring.hadd_mul y b x ▸ ⟨u, hu, rfl⟩
          have hum'_mem : u * m' ∈ HyperAdd.hadd (y * m') (b * m') :=
            NonUnitalKrasnerHyperring.hadd_mul y b m' ▸ ⟨u, hu, rfl⟩
          have huxT : u * x ∈ T := T.hadd_subset hyx hbxT hux_mem
          have hum'T : u * m' ∈ T :=
            T.hadd_subset (T.mul_left_mem y hm'T) (T.mul_left_mem b hm'T) hum'_mem
          have huxI : u * x ∈ I :=
            I.hadd_subset (by rw [mul_comm]; exact hxy_red) hbxI hux_mem
          have hum'I : u * m' ∉ I := fun hm ↦ hbm'I (I.hadd_subset
            (I.neg_mem (mul_comm y m' ▸ hyT m' hm'T)) hm (Polygroup.mem_hadd_rev hum'_mem).2)
          have huv_red : u * v ∉ reductionSet (ϕ T) := by
            rw [hϕ, reductionSet_some, SetLike.mem_coe]; intro hm
            exact hum'I (I.hadd_subset (I.neg_mem huxI) hm (Polygroup.mem_hadd_rev hw₀).2)
          rcases hT.2 v u (mul_comm v u ▸ T.hadd_subset huxT hum'T hw₀)
            (mul_comm v u ▸ huv_red) with hvT | huδ
          · exact .inl (T.hadd_subset hvT (T.neg_mem hm'T) (Polygroup.mem_hadd_rev hv).1)
          · exact .inr ((δ T).hadd_subset huδ ((δ T).neg_mem hbδ) (Polygroup.mem_hadd_rev hu).1)
  · exact hT.2 x y hxy hxy_red

end ColonRadicalAndReduction

/-! ### Global Expansions and Reductions (Definition & Examples, lines 1220–1231) -/

section GlobalOperators

/-- A family of hyperideal expansions `δ` across non-unital Krasner hyperrings is global if
`δ R (M.comap μ) = (δ S M).comap μ` for every good homomorphism `μ : KrasnerHom R S`. -/
def IsGlobalExpansion.{u}
    (δ : ∀ (R : Type u) [NonUnitalKrasnerHyperring R], HyperidealExpansion R) : Prop :=
  ∀ (R S : Type u) [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]
    (μ : KrasnerHom R S) (M : Hyperideal S),
    δ R (M.comap μ) = (δ S M).comap μ

/-- A family of hyperideal expansions `δ` across commutative Krasner hyperrings is global if
`δ R (M.comap μ) = (δ S M).comap μ` for every good homomorphism `μ : KrasnerHom R S`. -/
def IsGlobalCommExpansion.{u}
    (δ : ∀ (R : Type u) [CommKrasnerHyperring R], HyperidealExpansion R) : Prop :=
  ∀ (R S : Type u) [CommKrasnerHyperring R] [CommKrasnerHyperring S]
    (μ : KrasnerHom R S) (M : Hyperideal S),
    δ R (M.comap μ) = (δ S M).comap μ

/-- Restrict a global non-unital hyperideal expansion to commutative Krasner hyperrings. -/
theorem IsGlobalExpansion.toComm.{u}
    {δ : ∀ (R : Type u) [NonUnitalKrasnerHyperring R], HyperidealExpansion R}
    (hδ : IsGlobalExpansion.{u} δ) :
    IsGlobalCommExpansion.{u} (fun R _ ↦ δ R) :=
  fun R S _ _ μ M ↦ hδ R S μ M

/-- A family of hyperideal reductions `ϕ` across non-unital Krasner hyperrings is global if
`ϕ R (M.comap μ) = (ϕ S M).map (Hyperideal.comap μ)` for every good homomorphism `μ`. -/
def IsGlobalReduction.{u}
    (ϕ : ∀ (R : Type u) [NonUnitalKrasnerHyperring R], HyperidealReduction R) : Prop :=
  ∀ (R S : Type u) [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]
    (μ : KrasnerHom R S) (M : Hyperideal S),
    ϕ R (M.comap μ) = (ϕ S M).map (Hyperideal.comap μ)

/-- A family of hyperideal reductions `ϕ` across commutative Krasner hyperrings is global if
`ϕ R (M.comap μ) = (ϕ S M).map (Hyperideal.comap μ)` for every good homomorphism `μ`. -/
def IsGlobalCommReduction.{u}
    (ϕ : ∀ (R : Type u) [CommKrasnerHyperring R], HyperidealReduction R) : Prop :=
  ∀ (R S : Type u) [CommKrasnerHyperring R] [CommKrasnerHyperring S]
    (μ : KrasnerHom R S) (M : Hyperideal S),
    ϕ R (M.comap μ) = (ϕ S M).map (Hyperideal.comap μ)

/-- Restrict a global non-unital hyperideal reduction to commutative Krasner hyperrings. -/
theorem IsGlobalReduction.toComm.{u}
    {ϕ : ∀ (R : Type u) [NonUnitalKrasnerHyperring R], HyperidealReduction R}
    (hϕ : IsGlobalReduction.{u} ϕ) :
    IsGlobalCommReduction.{u} (fun R _ ↦ ϕ R) :=
  fun R S _ _ μ M ↦ hϕ R S μ M

/-- The identity expansion `δ_0` is global. -/
theorem isGlobalExpansion_deltaZero.{u} :
    IsGlobalExpansion.{u} (fun R _ ↦ deltaZero R) :=
  fun _ _ _ _ _ _ ↦ rfl

/-- The radical expansion `δ_1` is global on commutative Krasner hyperrings. -/
theorem isGlobalCommExpansion_deltaOne.{u} :
    IsGlobalCommExpansion.{u} (fun R _ ↦ deltaOne R) :=
  fun _ _ _ _ μ M ↦ Hyperideal.radical_comap μ M

/-- The empty reduction `ϕ_∅` is global. -/
theorem isGlobalReduction_phiEmpty.{u} :
    IsGlobalReduction.{u} (fun R _ ↦ phiEmpty R) :=
  fun _ _ _ _ _ _ ↦ rfl

/-- The identity reduction `ϕ_1` is global. -/
theorem isGlobalReduction_phiOne.{u} :
    IsGlobalReduction.{u} (fun R _ ↦ phiOne R) :=
  fun _ _ _ _ _ _ ↦ rfl

/-- The zero reduction `ϕ_0` commutes with preimage along `μ : KrasnerHom R S` if and only if
`Hyperideal.ker μ = ⊥`. -/
theorem isGlobalReduction_phiZero {R S : Type*} [NonUnitalKrasnerHyperring R]
    [NonUnitalKrasnerHyperring S] (μ : KrasnerHom R S) (M : Hyperideal S)
    (hker : Hyperideal.ker μ = ⊥) :
    phiZero R (M.comap μ) = (phiZero S M).map (Hyperideal.comap μ) := by
  simp only [phiZero_apply, Option.map_some]
  congr 1
  exact hker.symm

/-- Counterexample showing `phiZero` is not globally compatible with arbitrary non-injective
good homomorphisms. -/
theorem not_isGlobalReduction_phiZero :
    ¬ IsGlobalReduction.{0} (fun R _ ↦ phiZero R) := by
  intro h
  have heq := h (DiscreteHyper ℤ) (DiscreteHyper ℤ ⧸ (⊤ : Hyperideal (DiscreteHyper ℤ)))
    (Hyperideal.mkQ ⊤) ⊤
  simp only [phiZero_apply, Option.map_some, Option.some.injEq] at heq
  have h1 : (1 : DiscreteHyper ℤ) ∈ Hyperideal.comap
      (Hyperideal.mkQ (⊤ : Hyperideal (DiscreteHyper ℤ))) ⊥ := by
    rw [Hyperideal.mem_comap, Hyperideal.mem_bot, Hyperideal.mkQ_eq_zero_iff]
    trivial
  rw [← heq, Hyperideal.mem_bot] at h1
  exact absurd (congrArg DiscreteHyper.val h1) (by decide)

end GlobalOperators

/-! ### Morphism, Quotient, and Localization Stability -/

section MorphismsQuotientsLocalization

/-- Canonical good Krasner inclusion homomorphism `M → R` from a two-sided hyperideal `M` into
`R`. -/
def hyperidealSubtypeVal {R : Type*} [NonUnitalKrasnerHyperring R] (M : Hyperideal R) :
    KrasnerHom M R where
  toFun x := x.1
  map_zero' := rfl
  image_hadd' x y := by
    ext z
    simp only [Set.mem_image]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hz ↦ ⟨⟨z, M.hadd_subset x.2 y.2 hz⟩, hz, rfl⟩⟩
  map_mul' _ _ := rfl

/-- Theorem `\ref{thom}` (i): preimage of a `ϕ`-`δ`-primary hyperideal under a good homomorphism
`μ : KrasnerHom R S` for global `ϕ, δ` is either `⊤` or `ϕ`-`δ`-primary. -/
theorem isPhiDeltaPrimary_comap.{u} {R S : Type u} [NonUnitalKrasnerHyperring R]
    [NonUnitalKrasnerHyperring S] (μ : KrasnerHom R S)
    {ϕ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealReduction T}
    {δ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealExpansion T}
    (hϕ : IsGlobalReduction.{u} ϕ) (hδ : IsGlobalExpansion.{u} δ)
    {M : Hyperideal S} (hM : IsPhiDeltaPrimary (ϕ S) (δ S) M) :
    M.comap μ = ⊤ ∨ IsPhiDeltaPrimary (ϕ R) (δ R) (M.comap μ) := by
  by_cases htop : M.comap μ = ⊤
  · exact .inl htop
  · right
    refine ⟨htop, fun a b hab hnot ↦ ?_⟩
    have hnotS : μ a * μ b ∉ reductionSet (ϕ S M) := by
      rw [← μ.map_mul]
      intro hmem
      apply hnot
      rw [hϕ R S μ M]
      cases hϕM : ϕ S M with
      | none => rw [hϕM] at hmem; exact False.elim hmem
      | some J => rw [hϕM] at hmem; exact hmem
    rcases hM.2 (μ a) (μ b) (μ.map_mul a b ▸ hab) hnotS with haS | hbS
    · exact .inl haS
    · right; rw [hδ R S μ M]; exact hbS

/-- Theorem `\ref{thom}` (ii): for a surjective good homomorphism `μ : KrasnerHom R S` and a
hyperideal `N` containing `Hyperideal.ker μ`, `N` is `ϕ`-`δ`-primary if and only if `N.map μ`
is `ϕ`-`δ`-primary (for global `ϕ, δ`). -/
theorem isPhiDeltaPrimary_iff_map_of_surjective.{u} {R S : Type u} [NonUnitalKrasnerHyperring R]
    [NonUnitalKrasnerHyperring S] (μ : KrasnerHom R S) (hμ : Function.Surjective μ)
    {N : Hyperideal R} (hker : Hyperideal.ker μ ≤ N)
    {ϕ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealReduction T}
    {δ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealExpansion T}
    (hϕ : IsGlobalReduction.{u} ϕ) (hδ : IsGlobalExpansion.{u} δ) :
    IsPhiDeltaPrimary (ϕ R) (δ R) N ↔ IsPhiDeltaPrimary (ϕ S) (δ S) (N.map μ) := by
  have hcomap : (N.map μ).comap μ = N := Hyperideal.comap_map_of_ker_le hμ hker
  constructor
  · intro hN
    refine ⟨fun htop ↦ hN.1 (by rw [← hcomap, htop]; ext; simp), fun a' b' hab' hnot' ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hμ a'
    obtain ⟨b, rfl⟩ := hμ b'
    have habN : a * b ∈ N := by
      rw [← hcomap, Hyperideal.mem_comap, μ.map_mul]; exact hab'
    have hnotN : a * b ∉ reductionSet (ϕ R N) := by
      intro hmem
      apply hnot'
      rw [← hcomap, hϕ R S μ (N.map μ)] at hmem
      cases hϕM : ϕ S (N.map μ) with
      | none => rw [hϕM] at hmem; exact False.elim hmem
      | some J => rw [hϕM] at hmem; rw [← μ.map_mul]; exact hmem
    rcases hN.2 a b habN hnotN with haN | hbδ
    · exact .inl ((Hyperideal.mem_map_of_surjective hμ).mpr ⟨a, haN, rfl⟩)
    · right; rw [← hcomap, hδ R S μ (N.map μ)] at hbδ; exact hbδ
  · intro hM
    rcases isPhiDeltaPrimary_comap μ hϕ hδ hM with htop | hN
    · rw [hcomap] at htop
      exfalso; apply hM.1; rw [htop]
      refine SetLike.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := hμ y
      exact (Hyperideal.mem_map_of_surjective hμ).mpr ⟨x, trivial, rfl⟩
    · rwa [hcomap] at hN

/-- Corollary `\ref{cfac}` (i): if `N` is `ϕ`-`δ`-primary and `¬ (M ≤ N)` for global `ϕ, δ`,
then `N.comap (hyperidealSubtypeVal M)` is `ϕ`-`δ`-primary in `M`. -/
theorem isPhiDeltaPrimary_subtype_comap.{u} {R : Type u} [NonUnitalKrasnerHyperring R]
    {ϕ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealReduction T}
    {δ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealExpansion T}
    (hϕ : IsGlobalReduction.{u} ϕ) (hδ : IsGlobalExpansion.{u} δ)
    {N M : Hyperideal R} (hN : IsPhiDeltaPrimary (ϕ R) (δ R) N) (hMN : ¬ (M ≤ N)) :
    IsPhiDeltaPrimary (ϕ M) (δ M) (N.comap (hyperidealSubtypeVal M)) := by
  rcases isPhiDeltaPrimary_comap (hyperidealSubtypeVal M) hϕ hδ hN with htop | hsub
  · exfalso; apply hMN; intro x hxM
    exact (htop ▸ trivial : (⟨x, hxM⟩ : M) ∈ N.comap (hyperidealSubtypeVal M))
  · exact hsub

/-- Corollary `\ref{cfac}` (ii): for `M ≤ N` and global `ϕ, δ`, `N` is `ϕ`-`δ`-primary in `R`
if and only if `N.map (Hyperideal.mkQ M)` is `ϕ`-`δ`-primary in `R ⧸ M`. -/
theorem isPhiDeltaPrimary_iff_quotient.{u} {R : Type u} [NonUnitalKrasnerHyperring R]
    {ϕ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealReduction T}
    {δ : ∀ (T : Type u) [NonUnitalKrasnerHyperring T], HyperidealExpansion T}
    (hϕ : IsGlobalReduction.{u} ϕ) (hδ : IsGlobalExpansion.{u} δ)
    {M N : Hyperideal R} (hMN : M ≤ N) :
    IsPhiDeltaPrimary (ϕ R) (δ R) N ↔
      IsPhiDeltaPrimary (ϕ (R ⧸ M)) (δ (R ⧸ M)) (N.map (Hyperideal.mkQ M)) :=
  isPhiDeltaPrimary_iff_map_of_surjective (Hyperideal.mkQ M) (Hyperideal.mkQ_surjective M)
    (by rwa [Hyperideal.ker_mkQ]) hϕ hδ

/-- Theorem `\ref{tweak}`: when `ϕ N = some I` and `δQ (N / I) = (δ N) / I`, `N` is
`ϕ`-`δ`-primary in `R` if and only if `N / I` is weakly `δQ`-primary in `R ⧸ I`. -/
theorem isPhiDeltaPrimary_iff_weakly_quotient {R : Type*} [NonUnitalKrasnerHyperring R]
    (ϕ : HyperidealReduction R) (δ : HyperidealExpansion R)
    (N I : Hyperideal R) (hϕN : ϕ N = some I)
    (δQ : HyperidealExpansion (R ⧸ I))
    (hδQ : δQ (N.map (Hyperideal.mkQ I)) = (δ N).map (Hyperideal.mkQ I)) :
    IsPhiDeltaPrimary ϕ δ N ↔ IsWeaklyDeltaPrimary δQ (N.map (Hyperideal.mkQ I)) := by
  have hIN : I ≤ N := leReductionVal_some_iff.mp (hϕN ▸ ϕ.apply_le N)
  have hcomapN : (N.map (Hyperideal.mkQ I)).comap (Hyperideal.mkQ I) = N :=
    Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective I) (by rwa [Hyperideal.ker_mkQ])
  have hcomapδ : ((δ N).map (Hyperideal.mkQ I)).comap (Hyperideal.mkQ I) = δ N :=
    Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective I)
      (by rw [Hyperideal.ker_mkQ]; exact hIN.trans (δ.le_apply N))
  constructor
  · intro hN
    refine ⟨fun htop ↦ hN.1 (by rw [← hcomapN, htop]; ext; simp), fun a' m' ham' hnot' ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Hyperideal.mkQ_surjective I a'
    obtain ⟨m, rfl⟩ := Hyperideal.mkQ_surjective I m'
    have hamN : a * m ∈ N := by
      rw [← hcomapN, Hyperideal.mem_comap, (Hyperideal.mkQ I).map_mul]; exact ham'
    have ham_not : a * m ∉ reductionSet (ϕ N) := by
      rw [hϕN, reductionSet_some, SetLike.mem_coe, ← Hyperideal.mkQ_eq_zero_iff,
        (Hyperideal.mkQ I).map_mul]; exact hnot'
    rcases hN.2 a m hamN ham_not with haN | hmδ
    · exact .inl ((Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective I)).mpr
        ⟨a, haN, rfl⟩)
    · right; rw [hδQ]
      exact (Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective I)).mpr ⟨m, hmδ, rfl⟩
  · intro hQ
    refine ⟨fun htop ↦ hQ.1 ?_, fun a m ham hnot ↦ ?_⟩
    · refine SetLike.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Hyperideal.mkQ_surjective I y
      exact (Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective I)).mpr
        ⟨x, htop ▸ trivial, rfl⟩
    · have ham' : Hyperideal.mkQ I a * Hyperideal.mkQ I m ∈ N.map (Hyperideal.mkQ I) := by
        rw [← (Hyperideal.mkQ I).map_mul]
        exact (Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective I)).mpr ⟨a * m, ham, rfl⟩
      have hnot' : Hyperideal.mkQ I a * Hyperideal.mkQ I m ∉
          reductionSet (phiZero (R ⧸ I) (N.map (Hyperideal.mkQ I))) := by
        rw [phiZero_apply, reductionSet_some, SetLike.mem_coe, Hyperideal.mem_bot,
          ← (Hyperideal.mkQ I).map_mul, Hyperideal.mkQ_eq_zero_iff]
        rwa [hϕN, reductionSet_some, SetLike.mem_coe] at hnot
      rcases hQ.2 (Hyperideal.mkQ I a) (Hyperideal.mkQ I m) ham' hnot' with ha' | hm'
      · left; rw [← hcomapN]; exact ha'
      · right; rw [hδQ] at hm'; rw [← hcomapδ]; exact hm'

/-- Proposition `\label{ploc}`: localization stability of `ϕ`-`δ`-primary hyperideals. -/
theorem isPhiDeltaPrimary_localize {R : Type*} [CommKrasnerHyperring R]
    (S : Submonoid R) (ϕ : HyperidealReduction R) (δ : HyperidealExpansion R)
    (ϕS : HyperidealReduction (KrasnerLocalization S))
    (δS : HyperidealExpansion (KrasnerLocalization S))
    (hδS : ∀ N : Hyperideal R,
      δS (KrasnerLocalization.mapIdeal S N) = KrasnerLocalization.mapIdeal S (δ N))
    {T : Hyperideal R} (hT : IsPhiDeltaPrimary ϕ δ T)
    (hdisj : Disjoint (T : Set R) S)
    (hsub : leReductionVal (localizeOpt S (ϕ T)) (ϕS (KrasnerLocalization.mapIdeal S T))) :
    IsPhiDeltaPrimary ϕS δS (KrasnerLocalization.mapIdeal S T) := by
  refine ⟨(KrasnerLocalization.mapIdeal_eq_top_iff S T).not.mpr (not_not.mpr hdisj),
    fun q₁ q₂ hq hnot ↦ ?_⟩
  have ⟨a, s, hq₁⟩ : ∃ (a : R) (s : S), KrasnerLocalization.mk S a s = q₁ :=
    KrasnerLocalization.ind (fun a s ↦ ⟨a, s, rfl⟩) q₁
  have ⟨m, t, hq₂⟩ : ∃ (m : R) (t : S), KrasnerLocalization.mk S m t = q₂ :=
    KrasnerLocalization.ind (fun m t ↦ ⟨m, t, rfl⟩) q₂
  subst hq₁ hq₂
  rw [KrasnerLocalization.mk_mul, KrasnerLocalization.mk_mem_mapIdeal_iff] at hq
  obtain ⟨p, hpam⟩ := hq
  have hpam_eq : ((p : R) * a) * m = (a * m) * (p : R) := by ac_rfl
  have hpam_not : ((p : R) * a) * m ∉ reductionSet (ϕ T) := fun hmem ↦ hnot <| hsub <| by
    rw [KrasnerLocalization.mk_mul,
      ← KrasnerLocalization.mk_mul_cancel S (a * m) (s * t) p, ← hpam_eq]
    exact mk_mem_localizeOpt hmem ((s * t) * p)
  rcases hT.2 ((p : R) * a) m (by rwa [mul_assoc]) hpam_not with hpaT | hmδ
  · exact .inl (KrasnerLocalization.mk_mem_mapIdeal_iff.mpr ⟨p, hpaT⟩)
  · right; rw [hδS T]; exact KrasnerLocalization.mk_mem_mapIdeal hmδ t

end MorphismsQuotientsLocalization

/-! ### Cartesian Product Constructions and Classification -/

section ProductClassification

/-- Proposition `\label{propcart}` (i): if `N₁ ≠ ⊤` and `φᵢ(Nᵢ) = Nᵢ`, then
`Hyperideal.prod N₁ N₂` is `(φ₁ × φ₂)`-`(γ₁ × γ₂)`-primary. -/
theorem isPhiDeltaPrimary_prod_of_eq {R₁ R₂ : Type*} [KrasnerHyperring R₁] [KrasnerHyperring R₂]
    (φ₁ : HyperidealReduction R₁) (φ₂ : HyperidealReduction R₂)
    (γ₁ : HyperidealExpansion R₁) (γ₂ : HyperidealExpansion R₂)
    {N₁ : Hyperideal R₁} {N₂ : Hyperideal R₂} (h1 : N₁ ≠ ⊤)
    (heq₁ : reductionSet (φ₁ N₁) = (N₁ : Set R₁))
    (heq₂ : reductionSet (φ₂ N₂) = (N₂ : Set R₂)) :
    IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₂) (prodHyperidealExpansion γ₁ γ₂)
      (Hyperideal.prod N₁ N₂) := by
  refine ⟨fun htop ↦ h1 (Hyperideal.prod_eq_top_iff.mp htop).1,
    fun a b hab hnot ↦ False.elim <| hnot ?_⟩
  change a * b ∈ reductionSet (prodReduction φ₁ φ₂ (Hyperideal.prod N₁ N₂))
  rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod,
    heq₁, heq₂]
  exact hab

/-- Proposition `\label{propcart}` (ii): if `N₁` is `γ₁`-primary, then `Hyperideal.prod N₁ ⊤` is
`(φ₁ × φ₂)`-`(γ₁ × γ₂)`-primary. -/
theorem isPhiDeltaPrimary_prod_top_of_isDeltaPrimary {R₁ R₂ : Type*}
    [KrasnerHyperring R₁] [KrasnerHyperring R₂]
    (φ₁ : HyperidealReduction R₁) (φ₂ : HyperidealReduction R₂)
    (γ₁ : HyperidealExpansion R₁) (γ₂ : HyperidealExpansion R₂)
    {N₁ : Hyperideal R₁} (hN₁ : IsDeltaPrimary γ₁ N₁) :
    IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₂) (prodHyperidealExpansion γ₁ γ₂)
      (Hyperideal.prod N₁ ⊤) := by
  refine isPhiDeltaPrimary_of_isDeltaPrimary
    ⟨fun htop ↦ hN₁.1 (Hyperideal.prod_eq_top_iff.mp htop).1, fun a b hab ↦ ?_⟩
  refine (hN₁.2 a.fst b.fst hab.1).imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ?_)
  change b ∈ Hyperideal.prod (γ₁ (Hyperideal.prodFst _)) (γ₂ (Hyperideal.prodSnd _))
  rw [Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod]; exact ⟨hb, γ₂.le_apply ⊤ trivial⟩

/-- Proposition `\label{propcart}` (iii): if `N₂` is `γ₂`-primary, then `Hyperideal.prod ⊤ N₂` is
`(φ₁ × φ₂)`-`(γ₁ × γ₂)`-primary. -/
theorem isPhiDeltaPrimary_top_prod_of_isDeltaPrimary {R₁ R₂ : Type*}
    [KrasnerHyperring R₁] [KrasnerHyperring R₂]
    (φ₁ : HyperidealReduction R₁) (φ₂ : HyperidealReduction R₂)
    (γ₁ : HyperidealExpansion R₁) (γ₂ : HyperidealExpansion R₂)
    {N₂ : Hyperideal R₂} (hN₂ : IsDeltaPrimary γ₂ N₂) :
    IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₂) (prodHyperidealExpansion γ₁ γ₂)
      (Hyperideal.prod ⊤ N₂) := by
  refine isPhiDeltaPrimary_of_isDeltaPrimary
    ⟨fun htop ↦ hN₂.1 (Hyperideal.prod_eq_top_iff.mp htop).2, fun a b hab ↦ ?_⟩
  refine (hN₂.2 a.snd b.snd hab.2).imp (fun ha ↦ ⟨trivial, ha⟩) (fun hb ↦ ?_)
  change b ∈ Hyperideal.prod (γ₁ (Hyperideal.prodFst _)) (γ₂ (Hyperideal.prodSnd _))
  rw [Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod]; exact ⟨γ₁.le_apply ⊤ trivial, hb⟩

/-- Proposition `\label{propcart}` (iv): if `N₁` is `φ₁`-`γ₁`-primary and `φ₂ ⊤ = ⊤`, then
`Hyperideal.prod N₁ ⊤` is `(φ₁ × φ₂)`-`(γ₁ × γ₂)`-primary. -/
theorem isPhiDeltaPrimary_prod_top_of_top_eq {R₁ R₂ : Type*}
    [KrasnerHyperring R₁] [KrasnerHyperring R₂]
    (φ₁ : HyperidealReduction R₁) (φ₂ : HyperidealReduction R₂)
    (γ₁ : HyperidealExpansion R₁) (γ₂ : HyperidealExpansion R₂)
    {N₁ : Hyperideal R₁} (hN₁ : IsPhiDeltaPrimary φ₁ γ₁ N₁)
    (htop₂ : reductionSet (φ₂ ⊤) = (⊤ : Set R₂)) :
    IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₂) (prodHyperidealExpansion γ₁ γ₂)
      (Hyperideal.prod N₁ ⊤) := by
  refine ⟨fun htop ↦ hN₁.1 (Hyperideal.prod_eq_top_iff.mp htop).1, fun a b hab hnot ↦ ?_⟩
  change a * b ∉ reductionSet (prodReduction φ₁ φ₂ (Hyperideal.prod N₁ ⊤)) at hnot
  rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod] at hnot
  have hnot₁ : a.fst * b.fst ∉ reductionSet (φ₁ N₁) := fun h ↦ hnot ⟨h, htop₂.symm ▸ trivial⟩
  refine (hN₁.2 a.fst b.fst hab.1 hnot₁).imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ?_)
  change b ∈ Hyperideal.prod (γ₁ (Hyperideal.prodFst _)) (γ₂ (Hyperideal.prodSnd _))
  rw [Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod]; exact ⟨hb, γ₂.le_apply ⊤ trivial⟩

/-- Proposition `\label{propcart}` (v): if `N₂` is `φ₂`-`γ₂`-primary and `φ₁ ⊤ = ⊤`, then
`Hyperideal.prod ⊤ N₂` is `(φ₁ × φ₂)`-`(γ₁ × γ₂)`-primary. -/
theorem isPhiDeltaPrimary_top_prod_of_top_eq {R₁ R₂ : Type*}
    [KrasnerHyperring R₁] [KrasnerHyperring R₂]
    (φ₁ : HyperidealReduction R₁) (φ₂ : HyperidealReduction R₂)
    (γ₁ : HyperidealExpansion R₁) (γ₂ : HyperidealExpansion R₂)
    {N₂ : Hyperideal R₂} (hN₂ : IsPhiDeltaPrimary φ₂ γ₂ N₂)
    (htop₁ : reductionSet (φ₁ ⊤) = (⊤ : Set R₁)) :
    IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₂) (prodHyperidealExpansion γ₁ γ₂)
      (Hyperideal.prod ⊤ N₂) := by
  refine ⟨fun htop ↦ hN₂.1 (Hyperideal.prod_eq_top_iff.mp htop).2, fun a b hab hnot ↦ ?_⟩
  change a * b ∉ reductionSet (prodReduction φ₁ φ₂ (Hyperideal.prod ⊤ N₂)) at hnot
  rw [mem_reductionSet_prodReduction, Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod] at hnot
  have hnot₂ : a.snd * b.snd ∉ reductionSet (φ₂ N₂) := fun h ↦ hnot ⟨htop₁.symm ▸ trivial, h⟩
  refine (hN₂.2 a.snd b.snd hab.2 hnot₂).imp (fun ha ↦ ⟨trivial, ha⟩) (fun hb ↦ ?_)
  change b ∈ Hyperideal.prod (γ₁ (Hyperideal.prodFst _)) (γ₂ (Hyperideal.prodSnd _))
  rw [Hyperideal.prodFst_prod, Hyperideal.prodSnd_prod]; exact ⟨γ₁.le_apply ⊤ trivial, hb⟩

/-- Theorem `\label{thcart}`: classification of `(φ₁ × φ₂)`-`(γ₁ × γ₂)`-primary proper hyperideals
`N` in `KrasnerProd R₁ R₂` when `φ₁(N₁) ≠ N₁` and `γ₂` preserves properness. -/
theorem isPhiDeltaPrimary_prod_iff {R₁ R₂ : Type*} [KrasnerHyperring R₁] [KrasnerHyperring R₂]
    (φ₁ : HyperidealReduction R₁) (φ₂ : HyperidealReduction R₂)
    (γ₁ : HyperidealExpansion R₁) (γ₂ : HyperidealExpansion R₂)
    (hγ₂ : ∀ J : Hyperideal R₂, J ≠ ⊤ → γ₂ J ≠ ⊤)
    (N : Hyperideal (KrasnerProd R₁ R₂))
    (hne₁ : reductionSet (φ₁ (Hyperideal.prodFst N)) ≠ (Hyperideal.prodFst N : Set R₁)) :
    IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₂) (prodHyperidealExpansion γ₁ γ₂) N ↔
      (∃ N₁ : Hyperideal R₁, IsPhiDeltaPrimary φ₁ γ₁ N₁ ∧
        (reductionSet (φ₂ ⊤) ≠ (⊤ : Set R₂) → IsDeltaPrimary γ₁ N₁) ∧
        N = Hyperideal.prod N₁ ⊤) ∨
      (∃ N₂ : Hyperideal R₂, IsPhiDeltaPrimary φ₂ γ₂ N₂ ∧
        (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R₁) → IsDeltaPrimary γ₂ N₂) ∧
        N = Hyperideal.prod ⊤ N₂) := by
  constructor
  · intro hphi
    set N₁ := Hyperideal.prodFst N; set N₂ := Hyperideal.prodSnd N
    have hNeq : N = Hyperideal.prod N₁ N₂ := Hyperideal.eq_prod N
    have h12 : N₁ = ⊤ ∨ N₂ = ⊤ := by
      by_contra hboth; rw [not_or] at hboth; obtain ⟨h1, h2⟩ := hboth
      have hex₁ : ∃ m₁ ∈ N₁, m₁ ∉ reductionSet (φ₁ N₁) := by
        by_contra hall; push Not at hall; exact hne₁ (Set.Subset.antisymm (φ₁.apply_le N₁) hall)
      obtain ⟨m₁, hm₁N₁, hm₁_not⟩ := hex₁
      have hmem : (⟨1, 0⟩ : KrasnerProd R₁ R₂) * ⟨m₁, 1⟩ ∈ N := by
        rw [hNeq, Hyperideal.mem_prod_iff]
        exact ⟨by rw [KrasnerProd.fst_mul, one_mul]; exact hm₁N₁, by simp⟩
      have hnot_prod : (⟨1, 0⟩ : KrasnerProd R₁ R₂) * ⟨m₁, 1⟩ ∉
          reductionSet (prodReduction φ₁ φ₂ N) := by
        rw [mem_reductionSet_prodReduction, KrasnerProd.fst_mul, one_mul]; exact fun h ↦ hm₁_not h.1
      rcases hphi.2 ⟨1, 0⟩ ⟨m₁, 1⟩ hmem hnot_prod with h10 | hm1
      · rw [hNeq, Hyperideal.mem_prod_iff] at h10
        exact h1 (Hyperideal.eq_top_iff_one_mem.mpr h10.1)
      · exact hγ₂ N₂ h2 (Hyperideal.eq_top_iff_one_mem.mpr hm1.2)
    rcases h12 with h1 | h2
    · right
      have h2 : N₂ ≠ ⊤ := fun h2 ↦ hphi.1 (by rw [hNeq, h1, h2, Hyperideal.prod_top_top])
      refine ⟨N₂, ⟨h2, fun a b hab hnot ↦ ?_⟩, ?_, by rw [hNeq, h1]⟩
      · have hmem : (⟨0, a⟩ : KrasnerProd R₁ R₂) * ⟨0, b⟩ ∈ N := by
          rw [hNeq, Hyperideal.mem_prod_iff]; exact ⟨by simp, hab⟩
        have hnot_prod : (⟨0, a⟩ : KrasnerProd R₁ R₂) * ⟨0, b⟩ ∉
            reductionSet (prodReduction φ₁ φ₂ N) := by
          rw [mem_reductionSet_prodReduction]; exact fun h ↦ hnot h.2
        rcases hphi.2 ⟨0, a⟩ ⟨0, b⟩ hmem hnot_prod with ha | hb
        · rw [hNeq, Hyperideal.mem_prod_iff] at ha; exact .inl ha.2
        · exact .inr hb.2
      · intro hne_top₁
        refine ⟨h2, fun a b hab ↦ ?_⟩
        have hex : ∃ m : R₁, m ∉ reductionSet (φ₁ ⊤) := by
          by_contra hall; push Not at hall; exact hne_top₁ (Set.eq_univ_iff_forall.mpr hall)
        obtain ⟨m, hm⟩ := hex
        have hmem : (⟨1, a⟩ : KrasnerProd R₁ R₂) * ⟨m, b⟩ ∈ N := by
          rw [hNeq, h1, Hyperideal.mem_prod_iff]; exact ⟨trivial, hab⟩
        have hnot_prod : (⟨1, a⟩ : KrasnerProd R₁ R₂) * ⟨m, b⟩ ∉
            reductionSet (prodReduction φ₁ φ₂ N) := by
          rw [mem_reductionSet_prodReduction, KrasnerProd.fst_mul, one_mul]
          change ¬ (m ∈ reductionSet (φ₁ N₁) ∧ _); rw [h1]; exact fun h ↦ hm h.1
        rcases hphi.2 ⟨1, a⟩ ⟨m, b⟩ hmem hnot_prod with ha | hb
        · rw [hNeq, Hyperideal.mem_prod_iff] at ha; exact .inl ha.2
        · exact .inr hb.2
    · left
      have h1 : N₁ ≠ ⊤ := fun h1 ↦ hphi.1 (by rw [hNeq, h1, h2, Hyperideal.prod_top_top])
      refine ⟨N₁, ⟨h1, fun a b hab hnot ↦ ?_⟩, ?_, by rw [hNeq, h2]⟩
      · have hmem : (⟨a, 0⟩ : KrasnerProd R₁ R₂) * ⟨b, 0⟩ ∈ N := by
          rw [hNeq, Hyperideal.mem_prod_iff]; exact ⟨hab, by simp⟩
        have hnot_prod : (⟨a, 0⟩ : KrasnerProd R₁ R₂) * ⟨b, 0⟩ ∉
            reductionSet (prodReduction φ₁ φ₂ N) := by
          rw [mem_reductionSet_prodReduction]; exact fun h ↦ hnot h.1
        rcases hphi.2 ⟨a, 0⟩ ⟨b, 0⟩ hmem hnot_prod with ha | hb
        · rw [hNeq, Hyperideal.mem_prod_iff] at ha; exact .inl ha.1
        · exact .inr hb.1
      · intro hne_top₂
        refine ⟨h1, fun a b hab ↦ ?_⟩
        have hex : ∃ m : R₂, m ∉ reductionSet (φ₂ ⊤) := by
          by_contra hall; push Not at hall; exact hne_top₂ (Set.eq_univ_iff_forall.mpr hall)
        obtain ⟨m, hm⟩ := hex
        have hmem : (⟨a, 1⟩ : KrasnerProd R₁ R₂) * ⟨b, m⟩ ∈ N := by
          rw [hNeq, h2, Hyperideal.mem_prod_iff]; exact ⟨hab, trivial⟩
        have hnot_prod : (⟨a, 1⟩ : KrasnerProd R₁ R₂) * ⟨b, m⟩ ∉
            reductionSet (prodReduction φ₁ φ₂ N) := by
          rw [mem_reductionSet_prodReduction, KrasnerProd.snd_mul, one_mul]
          change ¬ (_ ∧ m ∈ reductionSet (φ₂ N₂)); rw [h2]; exact fun h ↦ hm h.2
        rcases hphi.2 ⟨a, 1⟩ ⟨b, m⟩ hmem hnot_prod with ha | hb
        · rw [hNeq, Hyperideal.mem_prod_iff] at ha; exact .inl ha.1
        · exact .inr hb.1
  · rintro (⟨N₁, hN₁, hdelta, rfl⟩ | ⟨N₂, hN₂, hdelta, rfl⟩)
    · by_cases htop₂ : reductionSet (φ₂ ⊤) = (⊤ : Set R₂)
      · exact isPhiDeltaPrimary_prod_top_of_top_eq φ₁ φ₂ γ₁ γ₂ hN₁ htop₂
      · exact isPhiDeltaPrimary_prod_top_of_isDeltaPrimary φ₁ φ₂ γ₁ γ₂ (hdelta htop₂)
    · by_cases htop₁ : reductionSet (φ₁ ⊤) = (⊤ : Set R₁)
      · exact isPhiDeltaPrimary_top_prod_of_top_eq φ₁ φ₂ γ₁ γ₂ hN₂ htop₁
      · exact isPhiDeltaPrimary_top_prod_of_isDeltaPrimary φ₁ φ₂ γ₁ γ₂ (hdelta htop₁)

end ProductClassification

end Papers.arxiv_2111_02501

end
