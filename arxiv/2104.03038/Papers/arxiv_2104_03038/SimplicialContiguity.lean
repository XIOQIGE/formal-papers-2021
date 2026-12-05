module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03038.OrderedComplex

/-!
# Simplicial Contiguity, Symmetric Homotopy, and Equivariant Simplicial Approximation

This module formalizes Subsection 3.5 of Amit Kumar Paul and Debasis Sen, *Simplicial and
combinatorial versions of higher symmetric topological complexity* (`arXiv:2104.03038`, v1),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03038.CContiguous`: $c$-contiguity of simplicial maps ($c > 0$).
- `Papers.arxiv_2104_03038.sameContiguityClass_iff_exists_cContiguous` and
  `Papers.arxiv_2104_03038.exists_cContiguous_of_pairwise_sameContiguityClass`: equivalence with
  `SameContiguityClass` and common-length chains for finite families.
- `Papers.arxiv_2104_03038.contiguityChainHomotopy`: explicit piecewise-linear realization
  homotopy induced by a $c$-contiguity chain.
- `Papers.arxiv_2104_03038.homotopicFamily_realizationMap_of_sameContiguityClass` and
  `Papers.arxiv_2104_03038.symmetricallyHomotopic_realizationMap_of_symmetricallyContiguous`:
  realizations of (symmetrically) contiguous simplicial maps are (symmetrically) homotopic
  (Lemma 3.9).
- `Papers.arxiv_2104_03038.exists_iterSubdiv_symmetricallyContiguous_of_symmetricallyHomotopic`
  and `Papers.arxiv_2104_03038.exists_iterSubdiv_sameContiguityClass_of_homotopicFamily`:
  equivariant and ordinary simplicial approximation of homotopic families after iterated
  barycentric subdivision (Proposition 3.10 for finite complexes).
- `Papers.arxiv_2104_03038.not_prop_homotopy_to_contiguity_infinite`: counterexample showing
  Proposition 3.10 fails for infinite complexes.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2104.03038v1`), lines 355 and 397–457:
  - Paragraph on $c$-contiguity (`main.tex` line 355): `CContiguous` and its API.
  - Lemma 3.9 (`main.tex` lines 397–411):
    `contiguityChainHomotopy`, `homotopicFamily_realizationMap_of_sameContiguityClass`,
    `symmetricallyHomotopic_realizationMap_of_symmetricallyContiguous`.
  - Proposition 3.10 (`main.tex` lines 415–457):
    `exists_iterSubdiv_symmetricallyContiguous_of_symmetricallyHomotopic`,
    `exists_iterSubdiv_sameContiguityClass_of_homotopicFamily`.
- Formalization notes:
  - `main.tex` lines 427–453: under the standard left permutation action, the generator set $S$
    and coset identity in Step II–III are written in right-action order; the proof here uses the
    stabilizer subgroup $G_0 = \{\sigma \in \Sigma_n \mid \sigma(0) = 0\}$ and conjugates
    $((0, g(j))\, g\, (0, j))$ directly.
  - `main.tex` lines 415–419: Proposition 3.10 omits finiteness of $K$, which is required for
    uniform subdivision (`not_prop_homotopy_to_contiguity_infinite`).
-/

public section

open Finset Topology Filter TauCeti
open AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace Papers.arxiv_2104_03038

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "sd(" K ")" => TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

/-! ### 1. $c$-Contiguity API -/

section CContiguous

variable {V W U T : Type*} [DecidableEq W]

/-- Two simplicial maps $\phi, \psi : K \to L$ are **$c$-contiguous** ($c > 0$) if there is a
sequence $\phi = \phi^0, \phi^1, \dots, \phi^c = \psi$ of simplicial maps with consecutive terms
$1$-contiguous. -/
def CContiguous {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (c : ℕ) (φ ψ : K →ₛ L) : Prop :=
  0 < c ∧ ∃ chain : Fin (c + 1) → (K →ₛ L),
    chain 0 = φ ∧ chain (Fin.last c) = ψ ∧
    ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ)

theorem cContiguous_def {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (c : ℕ) (φ ψ : K →ₛ L) :
    CContiguous c φ ψ ↔
      0 < c ∧ ∃ chain : Fin (c + 1) → (K →ₛ L),
        chain 0 = φ ∧ chain (Fin.last c) = ψ ∧
        ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ) :=
  Iff.rfl

theorem CContiguous.pos {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} {φ ψ : K →ₛ L} (h : CContiguous c φ ψ) : 0 < c :=
  h.1

/-- Every $1$-contiguous pair is $1$-contiguous in the sense of `CContiguous 1`. -/
theorem CContiguous.of_areContiguous {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} {φ ψ : K →ₛ L} (h : AreContiguous φ ψ) :
    CContiguous 1 φ ψ := by
  refine ⟨Nat.zero_lt_one, fun i ↦ if i = 0 then φ else ψ, rfl, rfl, fun l ↦ ?_⟩
  rw [Fin.eq_zero l]
  exact h

/-- Every simplicial map is $1$-contiguous to itself. -/
theorem CContiguous.refl {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (φ : K →ₛ L) : CContiguous 1 φ φ :=
  .of_areContiguous (.refl φ)

/-- Symmetry of $c$-contiguity, obtained by reversing the chain. -/
theorem CContiguous.symm {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} {φ ψ : K →ₛ L} (h : CContiguous c φ ψ) : CContiguous c ψ φ := by
  rcases h with ⟨hc, chain, h0, hlast, hstep⟩
  refine ⟨hc, fun i ↦ chain i.rev, ?_, ?_, fun l ↦ ?_⟩
  · simpa using hlast
  · simpa using h0
  · dsimp only
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact (hstep l.rev).symm

/-- Transitivity of $c$-contiguity, concatenating chains of lengths $c_1$ and $c_2$. -/
theorem CContiguous.trans {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c₁ c₂ : ℕ} {φ ψ θ : K →ₛ L}
    (h₁ : CContiguous c₁ φ ψ) (h₂ : CContiguous c₂ ψ θ) :
    CContiguous (c₁ + c₂) φ θ := by
  rcases h₁ with ⟨hc₁, ch₁, h₁0, h₁last, h₁step⟩
  rcases h₂ with ⟨hc₂, ch₂, h₂0, h₂last, h₂step⟩
  let ch : Fin (c₁ + c₂ + 1) → (K →ₛ L) := fun i ↦
    if h : i.val ≤ c₁ then ch₁ ⟨i.val, by omega⟩ else ch₂ ⟨i.val - c₁, by omega⟩
  refine ⟨Nat.add_pos_left hc₁ c₂, ch, ?_, ?_, fun l ↦ ?_⟩
  · simp [ch, h₁0]
  · have hnot : ¬ c₁ + c₂ ≤ c₁ := by omega
    simp [ch, hnot, ← h₂last]
    rfl
  · dsimp [ch]
    by_cases hlt : l.val + 1 ≤ c₁
    · have hl : l.val ≤ c₁ := by omega
      simp only [hl, ↓reduceDIte, hlt]
      exact h₁step ⟨l.val, by omega⟩
    · by_cases heq : l.val = c₁
      · have hl : l.val ≤ c₁ := heq.le
        simp only [hl, ↓reduceDIte, hlt]
        have heq1 : (⟨l.val, by omega⟩ : Fin (c₁ + 1)) = Fin.last c₁ := Fin.ext heq
        have heq2 : (⟨l.val + 1 - c₁, by omega⟩ : Fin (c₂ + 1)) =
            (⟨0, hc₂⟩ : Fin c₂).succ := by
          ext
          simp [heq]
        rw [heq1, h₁last, ← h₂0, heq2]
        exact h₂step ⟨0, hc₂⟩
      · have hl1 : ¬ l.val ≤ c₁ := by omega
        simp only [hl1, ↓reduceDIte, hlt]
        have heq1 : (⟨l.val - c₁, by omega⟩ : Fin (c₂ + 1)) =
            (⟨l.val - c₁, by omega⟩ : Fin c₂).castSucc := rfl
        have heq2 : (⟨l.val + 1 - c₁, by omega⟩ : Fin (c₂ + 1)) =
            (⟨l.val - c₁, by omega⟩ : Fin c₂).succ := by
          ext
          simp only [Fin.val_succ]
          omega
        rw [heq1, heq2]
        exact h₂step ⟨l.val - c₁, by omega⟩

/-- Post-composition preserves $c$-contiguity. -/
theorem CContiguous.comp_left [DecidableEq U] {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} {M : AbstractSimplicialComplex U}
    {c : ℕ} (θ : L →ₛ M) {φ ψ : K →ₛ L} (h : CContiguous c φ ψ) :
    CContiguous c (θ.comp φ) (θ.comp ψ) := by
  rcases h with ⟨hc, ch, h0, hlast, hstep⟩
  exact ⟨hc, fun i ↦ θ.comp (ch i), by simp [h0], by simp [hlast],
    fun l ↦ (hstep l).comp_left θ⟩

/-- Pre-composition preserves $c$-contiguity. -/
theorem CContiguous.comp_right [DecidableEq V] {J : AbstractSimplicialComplex U}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} {φ ψ : K →ₛ L} (h : CContiguous c φ ψ) (χ : J →ₛ K) :
    CContiguous c (φ.comp χ) (ψ.comp χ) := by
  rcases h with ⟨hc, ch, h0, hlast, hstep⟩
  exact ⟨hc, fun i ↦ (ch i).comp χ, by simp [h0], by simp [hlast],
    fun l ↦ (hstep l).comp_right χ⟩

/-- Composition of $c_1$-contiguous and $c_2$-contiguous simplicial maps is
$(c_2 + c_1)$-contiguous. -/
theorem CContiguous.comp [DecidableEq U] {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} {M : AbstractSimplicialComplex U}
    {c₁ c₂ : ℕ} {g₁ g₂ : L →ₛ M} {f₁ f₂ : K →ₛ L}
    (hg : CContiguous c₁ g₁ g₂) (hf : CContiguous c₂ f₁ f₂) :
    CContiguous (c₂ + c₁) (g₁.comp f₁) (g₂.comp f₂) :=
  (hf.comp_left g₁).trans (hg.comp_right f₂)

/-- Two-sided whiskering $\theta \circ \phi \circ \chi$ preserves $c$-contiguity. -/
theorem CContiguous.comp_whisker [DecidableEq V] [DecidableEq T]
    {J : AbstractSimplicialComplex U} {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} {M : AbstractSimplicialComplex T} {c : ℕ}
    (θ : L →ₛ M) {φ ψ : K →ₛ L} (h : CContiguous c φ ψ) (χ : J →ₛ K) :
    CContiguous c (θ.comp (φ.comp χ)) (θ.comp (ψ.comp χ)) :=
  (h.comp_right χ).comp_left θ

/-- Padding a $c$-contiguity chain to any length $c' \ge c$ by repeating the endpoint map. -/
theorem CContiguous.pad {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c c' : ℕ} {φ ψ : K →ₛ L} (h : CContiguous c φ ψ) (hc' : c ≤ c') :
    CContiguous c' φ ψ := by
  rcases h with ⟨hc, ch, h0, hlast, hstep⟩
  let ch' : Fin (c' + 1) → (K →ₛ L) := fun i ↦
    if h : i.val ≤ c then ch ⟨i.val, by omega⟩ else ψ
  refine ⟨lt_of_lt_of_le hc hc', ch', ?_, ?_, fun l ↦ ?_⟩
  · simp [ch', h0]
  · dsimp [ch']
    split_ifs with hcc
    · have heq : c' = c := le_antisymm hcc hc'
      subst heq
      exact hlast
    · rfl
  · dsimp [ch']
    by_cases hlt : l.val + 1 ≤ c
    · have hl : l.val ≤ c := by omega
      simp only [hl, ↓reduceDIte, hlt]
      exact hstep ⟨l.val, by omega⟩
    · by_cases heq : l.val = c
      · have hl : l.val ≤ c := heq.le
        simp only [hl, ↓reduceDIte, hlt]
        have hlast' : (⟨l.val, by omega⟩ : Fin (c + 1)) = Fin.last c := Fin.ext heq
        rw [hlast', hlast]
        exact .refl ψ
      · have hl1 : ¬ l.val ≤ c := by omega
        simp only [hl1, ↓reduceDIte, hlt]
        exact .refl ψ

/-- Two simplicial maps belong to the same contiguity class iff they are $c$-contiguous for some
$c > 0$. -/
theorem sameContiguityClass_iff_exists_cContiguous
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {φ ψ : K →ₛ L} :
    SameContiguityClass φ ψ ↔ ∃ c : ℕ, CContiguous c φ ψ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨1, .refl φ⟩
    | tail _ hbc ih =>
      rcases ih with ⟨c, hc⟩
      exact ⟨c + 1, hc.trans (.of_areContiguous hbc)⟩
  · rintro ⟨c, hc, ch, rfl, rfl, hstep⟩
    have hreach : ∀ (k : ℕ) (hk : k ≤ c),
        SameContiguityClass (ch 0) (ch ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero => exact fun _ ↦ .refl _
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans
          (.of_areContiguous (hstep ⟨k, by omega⟩))
    exact hreach c le_rfl

/-- Any nonempty finite family of simplicial maps in the same contiguity class admits a common
length $c > 0$, basepoint map $\phi_*$, and chains connecting $\phi_*$ to each $\phi_j$. -/
theorem exists_cContiguous_of_pairwise_sameContiguityClass
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {n : ℕ} (hn : 0 < n) (φ : Fin n → (K →ₛ L))
    (hφ : ∀ i j : Fin n, SameContiguityClass (φ i) (φ j)) :
    ∃ (c : ℕ), 0 < c ∧ ∃ (φ_star : K →ₛ L) (chain : Fin (c + 1) → Fin n → (K →ₛ L)),
      (∀ j : Fin n, chain 0 j = φ_star) ∧
      (∀ j : Fin n, chain (Fin.last c) j = φ j) ∧
      (∀ (l : Fin c) (j : Fin n), AreContiguous (chain l.castSucc j) (chain l.succ j)) := by
  let j₀ : Fin n := ⟨0, hn⟩
  let φ_star : K →ₛ L := φ j₀
  have hcc : ∀ j : Fin n, ∃ c_j : ℕ, CContiguous c_j φ_star (φ j) := fun j ↦
    sameContiguityClass_iff_exists_cContiguous.mp (hφ j₀ j)
  choose cMap hcMap using hcc
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, mem_univ j₀⟩
  let c : ℕ := Finset.univ.sup' hne cMap
  have hpad : ∀ j : Fin n, CContiguous c φ_star (φ j) := fun j ↦
    (hcMap j).pad (Finset.le_sup' cMap (mem_univ j))
  have hc : 0 < c := (hpad j₀).pos
  choose ch hch0 hchlast hchstep using fun j ↦ (hpad j).2
  exact ⟨c, hc, φ_star, fun l j ↦ ch j l, hch0, hchlast, fun l j ↦ hchstep j l⟩

end CContiguous

/-! ### 2. Piecewise-Linear Contiguity Homotopy (Lemma 3.9) -/

section Lemma37

private def clampUnitInterval (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private theorem continuous_clampUnitInterval : Continuous clampUnitInterval :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private lemma clampUnitInterval_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (clampUnitInterval t : ℝ) = t := by
  dsimp [clampUnitInterval]
  rw [min_eq_right ht1, max_eq_right ht0]

private lemma clampUnitInterval_zero : clampUnitInterval 0 = 0 :=
  Subtype.ext (by simp [clampUnitInterval])

private lemma clampUnitInterval_one : clampUnitInterval 1 = 1 :=
  Subtype.ext (by simp [clampUnitInterval])

private lemma exists_subinterval {c : ℕ} (hc : 0 < c) (t : unitInterval) :
    ∃ l : Fin c, (l : ℝ) / c ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((l : ℕ) + 1 : ℝ) / c := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  by_cases ht1 : (t : ℝ) = 1
  · refine ⟨⟨c - 1, Nat.sub_lt hc Nat.zero_lt_one⟩, ?_, ?_⟩
    · rw [ht1, div_le_one hc_pos]
      exact_mod_cast Nat.sub_le c 1
    · rw [ht1, le_div_iff₀ hc_pos, one_mul]
      have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel hc
      exact_mod_cast hc1.ge
  · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    have hct_nn : 0 ≤ (c : ℝ) * (t : ℝ) := mul_nonneg hc_pos.le t.2.1
    have hct_lt : (c : ℝ) * (t : ℝ) < c := by
      simpa using mul_lt_mul_of_pos_left ht_lt hc_pos
    have hl_lt : ⌊(c : ℝ) * (t : ℝ)⌋₊ < c :=
      (Nat.floor_lt hct_nn).mpr (by exact_mod_cast hct_lt)
    refine ⟨⟨⌊(c : ℝ) * (t : ℝ)⌋₊, hl_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hc_pos]
      exact (Nat.floor_le hct_nn).trans_eq (mul_comm _ _)
    · rw [le_div_iff₀ hc_pos]
      exact (mul_comm _ _).trans_le (Nat.lt_floor_add_one ((c : ℝ) * (t : ℝ))).le

private noncomputable def segIdx {c : ℕ} (hc : 0 < c) (t : unitInterval) : Fin c :=
  (exists_subinterval hc t).choose

private lemma mem_subinterval_segIdx {c : ℕ} (hc : 0 < c) (t : unitInterval) :
    ((segIdx hc t : ℕ) : ℝ) / c ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (((segIdx hc t : ℕ) : ℝ) + 1) / c :=
  (exists_subinterval hc t).choose_spec

private def rescaleSubinterval (c : ℕ) (l : Fin c) (t : unitInterval) : unitInterval :=
  clampUnitInterval ((c : ℝ) * (t : ℝ) - (l : ℝ))

private theorem continuous_rescaleSubinterval (c : ℕ) (l : Fin c) :
    Continuous (rescaleSubinterval c l) :=
  continuous_clampUnitInterval.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private lemma rescaleSubinterval_val {c : ℕ} (hc : 0 < c) {l : Fin c} {t : unitInterval}
    (hl : (l : ℝ) / c ≤ (t : ℝ)) (hr : (t : ℝ) ≤ ((l : ℕ) + 1 : ℝ) / c) :
    (rescaleSubinterval c l t : ℝ) = (c : ℝ) * (t : ℝ) - (l : ℝ) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  rw [le_div_iff₀ hc_pos] at hr
  rw [div_le_iff₀ hc_pos] at hl
  exact clampUnitInterval_eq_self (by linarith) (by linarith)

private lemma rescaleSubinterval_left {c : ℕ} (hc : 0 < c) (l : Fin c) {t : unitInterval}
    (ht : (t : ℝ) = (l : ℝ) / c) : rescaleSubinterval c l t = 0 := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  dsimp [rescaleSubinterval]
  rw [ht, mul_div_cancel₀ _ hc_ne, sub_self]
  exact clampUnitInterval_zero

private lemma rescaleSubinterval_right {c : ℕ} (hc : 0 < c) (l : Fin c) {t : unitInterval}
    (ht : (t : ℝ) = ((l : ℕ) + 1 : ℝ) / c) : rescaleSubinterval c l t = 1 := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  dsimp [rescaleSubinterval]
  rw [ht, mul_div_cancel₀ _ hc_ne, add_sub_cancel_left]
  exact clampUnitInterval_one

private lemma lineMap_mapDomain_mem_union {V W : Type*} [DecidableEq W] {τ : Finset V}
    (f g : V → W) (x : StandardSimplex τ) (t : unitInterval) :
    AffineMap.lineMap (Finsupp.mapDomain f x.1) (Finsupp.mapDomain g x.1) (t : ℝ) ∈
      convexHull ℝ
        ((τ.image f ∪ τ.image g).image (fun b ↦ Finsupp.single b (1 : ℝ)) : Set _) := by
  have hmem (h : V → W) (hsub : τ.image h ⊆ τ.image f ∪ τ.image g) : Finsupp.mapDomain h x.1 ∈
      convexHull ℝ
        ((τ.image f ∪ τ.image g).image (fun b ↦ Finsupp.single b (1 : ℝ)) : Set _) := by
    rw [← StandardSimplex.map_val x h]
    simpa only [Finset.coe_image] using
      convexHull_mono (Finset.coe_subset.mpr (Finset.image_mono _ hsub))
        (by simpa only [Finset.coe_image] using (StandardSimplex.map x h).2)
  exact (convex_convexHull ℝ _).lineMap_mem (hmem f Finset.subset_union_left)
    (hmem g Finset.subset_union_right) t.2

private lemma continuous_standardSimplex_map_apply {V W : Type*} [DecidableEq W]
    {τ : Finset V} (f : V → W) (b : W) :
    Continuous (fun p : unitInterval × StandardSimplex τ ↦ (StandardSimplex.map p.2 f).1 b) :=
  ((continuous_apply b).comp
    ((continuous_induced_dom
      (f := fun z : StandardSimplex (τ.image f) ↦ (z.1 : W → ℝ))).comp
      (StandardSimplex.continuous_map f))).comp continuous_snd

private noncomputable def stepRealizationHomotopy {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {φ ψ : K →ₛ L} (hfg : AreContiguous φ ψ) :
    φ.realizationMap.Homotopy ψ.realizationMap :=
  homotopyOfFaces K (fun τ ↦
    { toFun := fun p ↦ faceInclusion L ⟨τ.1.image φ ∪ τ.1.image ψ, hfg τ.2⟩
        ⟨AffineMap.lineMap (Finsupp.mapDomain φ p.2.1) (Finsupp.mapDomain ψ p.2.1) (p.1 : ℝ),
          by simpa only [Finset.coe_image] using lineMap_mapDomain_mem_union φ ψ p.2 p.1⟩
      continuous_toFun :=
        (continuous_faceInclusion L ⟨τ.1.image φ ∪ τ.1.image ψ, hfg τ.2⟩).comp <|
          continuous_induced_rng.mpr (continuous_pi fun b ↦ by
            have ht : Continuous (fun p : unitInterval × StandardSimplex τ.1 ↦ (p.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            exact (((continuous_const (y := (1 : ℝ))).sub ht).mul
              (continuous_standardSimplex_map_apply φ b)).add
              (ht.mul (continuous_standardSimplex_map_apply ψ b)) |>.congr fun p ↦ by
                simp [Function.comp_apply, AffineMap.lineMap_apply_module, Finsupp.add_apply,
                  Finsupp.smul_apply, smul_eq_mul])
      map_zero_left := fun x ↦ Subtype.ext <| by simp [SimplicialMap.realizationMap_val]
      map_one_left := fun x ↦ Subtype.ext <| by simp [SimplicialMap.realizationMap_val] })
    (fun _ _ x y hxy t ↦ Subtype.ext <| by
      have hval : x.1 = y.1 := by simpa only [faceInclusion_val] using congrArg Subtype.val hxy
      change (faceInclusion L _ _ : W →₀ ℝ) = (faceInclusion L _ _ : W →₀ ℝ)
      simp only [faceInclusion_val]
      exact congrArg
        (fun z ↦ AffineMap.lineMap (Finsupp.mapDomain φ z) (Finsupp.mapDomain ψ z) (t : ℝ))
        hval)

private lemma stepRealizationHomotopy_val {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {φ ψ : K →ₛ L} (h : AreContiguous φ ψ) (s : unitInterval) (x : K.Realization) :
    ((stepRealizationHomotopy h (s, x) : L.Realization) : W →₀ ℝ) =
      AffineMap.lineMap (Finsupp.mapDomain φ x.1) (Finsupp.mapDomain ψ x.1) (s : ℝ) := by
  let τ := K.carrier x
  let x₀ : StandardSimplex τ.1 := ⟨x.1, K.mem_convexHull_carrier x⟩
  have hx : faceInclusion K τ x₀ = x := Subtype.ext (faceInclusion_val K τ x₀)
  rw [← hx, stepRealizationHomotopy, homotopyOfFaces_apply_faceInclusion]
  change ((L.faceInclusion _ _ : L.Realization) : W →₀ ℝ) = _
  simp only [faceInclusion_val]

private noncomputable def chainPiece {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ))
    (l : Fin c) (p : K.Realization × unitInterval) : L.Realization :=
  stepRealizationHomotopy (hcont l) (rescaleSubinterval c l p.2, p.1)

private lemma continuous_chainPiece {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ)) (l : Fin c) :
    Continuous (chainPiece chain hcont l) :=
  (stepRealizationHomotopy (hcont l)).continuous.comp
    (((continuous_rescaleSubinterval c l).comp continuous_snd).prodMk continuous_fst)

private lemma chainPiece_eq_of_mem_subinterval {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (hc : 0 < c) (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ))
    {l₁ l₂ : Fin c} {x : K.Realization} {t : unitInterval}
    (hl₁ : (l₁ : ℝ) / c ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((l₁ : ℕ) + 1 : ℝ) / c)
    (hl₂ : (l₂ : ℝ) / c ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((l₂ : ℕ) + 1 : ℝ) / c) :
    chainPiece chain hcont l₁ (x, t) = chainPiece chain hcont l₂ (x, t) := by
  have hordered : ∀ {a b : Fin c}, (a : ℕ) ≤ b →
      (a : ℝ) / c ≤ (t : ℝ) → (t : ℝ) ≤ ((a : ℕ) + 1 : ℝ) / c →
      (b : ℝ) / c ≤ (t : ℝ) → (t : ℝ) ≤ ((b : ℕ) + 1 : ℝ) / c →
      chainPiece chain hcont a (x, t) = chainPiece chain hcont b (x, t) := by
    intro a b hab ha1 ha2 hb1 hb2
    rcases eq_or_lt_of_le hab with heq | hlt
    · obtain rfl : a = b := Fin.ext heq
      rfl
    · have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
      have hmid : ((a : ℕ) + 1 : ℝ) / c ≤ (b : ℝ) / c :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hc_pos.le
      have ht_eq : (t : ℝ) = ((a : ℕ) + 1 : ℝ) / c := le_antisymm ha2 (hmid.trans hb1)
      have hb_val : (b : ℕ) = (a : ℕ) + 1 := by
        have hba : ((b : ℕ) : ℝ) ≤ (a : ℕ) + 1 := by
          rw [← div_le_div_iff_of_pos_right hc_pos]
          linarith
        have hba' : (b : ℕ) ≤ (a : ℕ) + 1 := by exact_mod_cast hba
        omega
      have ht_eq' : (t : ℝ) = (b : ℝ) / c := by rw [ht_eq, hb_val]; push_cast; rfl
      dsimp [chainPiece]
      rw [rescaleSubinterval_right hc a ht_eq, rescaleSubinterval_left hc b ht_eq',
        ContinuousMap.Homotopy.apply_one, ContinuousMap.Homotopy.apply_zero]
      have hidx : a.succ = b.castSucc := Fin.ext hb_val.symm
      rw [hidx]
  rcases le_total (l₁ : ℕ) (l₂ : ℕ) with h | h
  · exact hordered h hl₁.1 hl₁.2 hl₂.1 hl₂.2
  · exact (hordered h hl₂.1 hl₂.2 hl₁.1 hl₁.2).symm

/-- Explicit piecewise-linear homotopy on `K.Realization × unitInterval` induced by a
$c$-contiguity chain `chain` ($0 < c$), interpolating linearly on each $[l/c, (l+1)/c]$. -/
noncomputable def contiguityChainHomotopy {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (hc : 0 < c) (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ)) :
    C(K.Realization × unitInterval, L.Realization) where
  toFun p := chainPiece chain hcont (segIdx hc p.2) p
  continuous_toFun := by
    let S : Fin c → Set (K.Realization × unitInterval) := fun l ↦
      {p | (l : ℝ) / c ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((l : ℕ) + 1 : ℝ) / c}
    have hS_closed : ∀ l, IsClosed (S l) := fun l ↦
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hS_cov : (⋃ l, S l) = Set.univ := Set.eq_univ_of_forall fun p ↦ by
      obtain ⟨l, hl⟩ := exists_subinterval hc p.2
      exact Set.mem_iUnion.mpr ⟨l, hl⟩
    have hF_on : ∀ l, ContinuousOn (fun p ↦ chainPiece chain hcont (segIdx hc p.2) p) (S l) :=
      fun l ↦ (continuous_chainPiece chain hcont l).continuousOn.congr fun p hp ↦
        chainPiece_eq_of_mem_subinterval hc chain hcont (mem_subinterval_segIdx hc p.2) hp
    rw [← continuousOn_univ, ← hS_cov]
    exact (locallyFinite_of_finite S).continuousOn_iUnion hS_closed hF_on

private lemma contiguityChainHomotopy_apply_of_mem_subinterval {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (hc : 0 < c) (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ))
    (l : Fin c) (x : K.Realization) {t : unitInterval}
    (hl : (l : ℝ) / c ≤ (t : ℝ)) (hr : (t : ℝ) ≤ ((l : ℕ) + 1 : ℝ) / c) :
    contiguityChainHomotopy hc chain hcont (x, t) =
      stepRealizationHomotopy (hcont l) (rescaleSubinterval c l t, x) :=
  chainPiece_eq_of_mem_subinterval hc chain hcont (mem_subinterval_segIdx hc t) ⟨hl, hr⟩

/-- On each subinterval $[l/c, (l+1)/c]$, `contiguityChainHomotopy` coincides with the convex
combination $c\bigl(\frac{l+1}{c} - t\bigr) |\phi^l|(x) + c\bigl(t - \frac{l}{c}\bigr)
|\phi^{l+1}|(x)$. -/
theorem contiguityChainHomotopy_val_of_mem_subinterval {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (hc : 0 < c) (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ))
    (l : Fin c) (x : K.Realization) {t : unitInterval}
    (hl : (l : ℝ) / c ≤ (t : ℝ)) (hr : (t : ℝ) ≤ ((l : ℕ) + 1 : ℝ) / c) :
    ((contiguityChainHomotopy hc chain hcont (x, t) : L.Realization) : W →₀ ℝ) =
      ((c : ℝ) * (((l : ℕ) + 1 : ℝ) / c - (t : ℝ))) • Finsupp.mapDomain (chain l.castSucc) x.1 +
        ((c : ℝ) * ((t : ℝ) - (l : ℝ) / c)) • Finsupp.mapDomain (chain l.succ) x.1 := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [contiguityChainHomotopy_apply_of_mem_subinterval hc chain hcont l x hl hr,
    stepRealizationHomotopy_val, rescaleSubinterval_val hc hl hr,
    AffineMap.lineMap_apply_module]
  have h1 : 1 - ((c : ℝ) * (t : ℝ) - (l : ℝ)) =
      (c : ℝ) * (((l : ℕ) + 1 : ℝ) / c - (t : ℝ)) := by
    field_simp [hc_ne]
    ring
  have h2 : (c : ℝ) * (t : ℝ) - (l : ℝ) = (c : ℝ) * ((t : ℝ) - (l : ℝ) / c) := by
    field_simp [hc_ne]
  rw [h1, h2]

@[simp]
theorem contiguityChainHomotopy_apply_zero {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (hc : 0 < c) (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ))
    (x : K.Realization) :
    contiguityChainHomotopy hc chain hcont (x, 0) = (chain 0).realizationMap x := by
  let l₀ : Fin c := ⟨0, hc⟩
  rw [contiguityChainHomotopy_apply_of_mem_subinterval hc chain hcont l₀ x
      (by simp) (by positivity),
    rescaleSubinterval_left hc l₀ (by simp), ContinuousMap.Homotopy.apply_zero]
  rfl

@[simp]
theorem contiguityChainHomotopy_apply_one {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {c : ℕ} (hc : 0 < c) (chain : Fin (c + 1) → (K →ₛ L))
    (hcont : ∀ l : Fin c, AreContiguous (chain l.castSucc) (chain l.succ))
    (x : K.Realization) :
    contiguityChainHomotopy hc chain hcont (x, 1) = (chain (Fin.last c)).realizationMap x := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  let l₁ : Fin c := ⟨c - 1, Nat.sub_lt hc Nat.zero_lt_one⟩
  have hl_le : (l₁ : ℝ) / c ≤ 1 := (div_le_one hc_pos).mpr (by exact_mod_cast Nat.sub_le c 1)
  have hr_eq : (1 : ℝ) = ((l₁ : ℕ) + 1 : ℝ) / c := by
    have hc1 : ((c - 1 : ℕ) : ℝ) + 1 = c := by exact_mod_cast Nat.sub_add_cancel hc
    change (1 : ℝ) = (((c - 1 : ℕ) : ℝ) + 1) / c
    rw [hc1, div_self hc_pos.ne']
  rw [contiguityChainHomotopy_apply_of_mem_subinterval hc chain hcont l₁ x hl_le hr_eq.le,
    rescaleSubinterval_right hc l₁ hr_eq, ContinuousMap.Homotopy.apply_one]
  have hlast : l₁.succ = Fin.last c := Fin.ext (Nat.sub_add_cancel hc)
  rw [hlast]

/-- **Lemma 3.9 (non-symmetric)**: simplicial maps $\phi_1, \dots, \phi_n : K \to L$ in the same
contiguity class have homotopic topological realizations, realized explicitly on
$K \times I_n$. -/
theorem homotopicFamily_realizationMap_of_sameContiguityClass {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {n : ℕ}
    {φ : Fin n → (K →ₛ L)} (hφ : ∀ i j : Fin n, SameContiguityClass (φ i) (φ j)) :
    HomotopicFamily (fun j ↦ (φ j).realizationMap) := by
  by_cases hn : n = 0
  · subst hn
    rw [homotopicFamily_iff]
    intro i
    exact Fin.elim0 i
  · obtain ⟨c, hc, φ_star, chain, h0, hlast, hcont⟩ :=
      exists_cContiguous_of_pairwise_sameContiguityClass (Nat.pos_of_ne_zero hn) φ hφ
    let pieces : Fin n → C(K.Realization × unitInterval, L.Realization) := fun j ↦
      contiguityChainHomotopy hc (fun l ↦ chain l j) (fun l ↦ hcont l j)
    refine (homotopicFamily_iff_exists_wedgeHomotopy _).mpr ⟨wedgeParamLift pieces ?_, ?_⟩
    · intro x j₁ j₂
      simp [pieces, h0 j₁, h0 j₂]
    · intro x j
      simp [pieces, hlast j]

/-- **Lemma 3.9 (symmetric)**: symmetrically contiguous simplicial maps
$\phi_1, \dots, \phi_n : K \to L$ induce symmetrically homotopic continuous maps
$|\phi_1|, \dots, |\phi_n| : |K| \to |L|$. -/
theorem symmetricallyHomotopic_realizationMap_of_symmetricallyContiguous
    {V W : Type*} [DecidableEq V] [DecidableEq W] {n : ℕ}
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {act : Equiv.Perm (Fin n) → V → V}
    (hact : IsSimplicialComplexAction (Equiv.Perm (Fin n)) act K)
    {φ : Fin n → (K →ₛ L)} (hφ : SymmetricallyContiguous act φ) :
    SymmetricallyHomotopic
      (fun g x ↦ (actionSimplicialMap hact g).realizationMap x)
      (fun j ↦ (φ j).realizationMap) := by
  rw [symmetricallyContiguous_def] at hφ
  rw [symmetricallyHomotopic_def]
  rcases hφ with ⟨heq, c, hc, φ_star, chain, _, h0, hlast, hcont, hchain_eq⟩
  refine ⟨fun g j x ↦ Subtype.ext ?_, ?_⟩
  · rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
      SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
    congr 1
    ext v
    simpa [actionSimplicialMap_apply] using heq g j v
  · let pieces : Fin n → C(K.Realization × unitInterval, L.Realization) := fun j ↦
      contiguityChainHomotopy hc (fun l ↦ chain l j) (fun l ↦ hcont l j)
    refine ⟨wedgeParamLift pieces (fun x j₁ j₂ ↦ by simp [pieces, h0 j₁, h0 j₂]),
      fun x j ↦ by simp [pieces, hlast j], fun g x w ↦ ?_⟩
    refine Quotient.inductionOn w fun ⟨t, j⟩ ↦ ?_
    change wedgeParamLift pieces _ ((actionSimplicialMap hact g).realizationMap x,
      g • wedgeMk n t j) = wedgeParamLift pieces _ (x, wedgeMk n t j)
    rw [perm_smul_wedgeMk, wedgeParamLift_apply, wedgeParamLift_apply]
    let l := segIdx hc t
    have hl := mem_subinterval_segIdx hc t
    apply Subtype.ext
    dsimp [pieces]
    rw [contiguityChainHomotopy_apply_of_mem_subinterval hc (fun m ↦ chain m (g j))
        (fun m ↦ hcont m (g j)) l _ hl.1 hl.2,
      contiguityChainHomotopy_apply_of_mem_subinterval hc (fun m ↦ chain m j)
        (fun m ↦ hcont m j) l x hl.1 hl.2,
      stepRealizationHomotopy_val, stepRealizationHomotopy_val]
    have hmap : ∀ (m : Fin (c + 1)),
        Finsupp.mapDomain (chain m (g j)) ((actionSimplicialMap hact g).realizationMap x).1 =
          Finsupp.mapDomain (chain m j) x.1 := fun m ↦ by
      rw [SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
      congr 1
      ext v
      simpa [actionSimplicialMap_apply] using hchain_eq m g j v
    rw [hmap l.castSucc, hmap l.succ]

end Lemma37

/-! ### 3. Subdivision and Simplicial Approximation of Homotopies (Proposition 3.10) -/

section Proposition38

private noncomputable def gridPt (c : ℕ) (hc : 0 < c) (k : Fin (c + 1)) : unitInterval :=
  ⟨(k : ℝ) / c, by positivity,
    div_le_one_of_le₀ (by exact_mod_cast Fin.is_le k) (Nat.cast_pos.mpr hc).le⟩

private lemma gridPt_zero {c : ℕ} (hc : 0 < c) : gridPt c hc 0 = 0 :=
  Subtype.ext (by simp [gridPt])

private lemma gridPt_last {c : ℕ} (hc : 0 < c) : gridPt c hc (Fin.last c) = 1 :=
  Subtype.ext (by
    have hne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    simp [gridPt, div_self hne])

private theorem exists_subdiv_grid_approx {V W : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) {m : ℕ}
    (H : Fin m → C(K.Realization × unitInterval, L.Realization)) :
    ∃ (c : ℕ) (hc : 0 < c) (r₀ : ℕ)
      (ψ : Fin c → Fin m → IterSubdivVertex K r₀ → W),
      ∀ (l : Fin c) (j : Fin m),
        IsSimplicialApprox (iterSubdiv K r₀) L
          (fun x ↦ H j (iterSubdivRealizationHomeomorph K r₀ x, gridPt c hc l.castSucc))
          (ψ l j) ∧
        IsSimplicialApprox (iterSubdiv K r₀) L
          (fun x ↦ H j (iterSubdivRealizationHomeomorph K r₀ x, gridPt c hc l.succ))
          (ψ l j) := by
  classical
  have hpt : ∀ (t : unitInterval) (x : K.Realization),
      ∃ (U : Set K.Realization) (V' : Set unitInterval) (w : Fin m → W),
        IsOpen U ∧ IsOpen V' ∧ x ∈ U ∧ t ∈ V' ∧
        ∀ (j : Fin m) (y : K.Realization) (s : unitInterval),
          y ∈ U → s ∈ V' → H j (y, s) ∈ L.openStarRealization (w j) := by
    intro t x
    have hw : ∀ j : Fin m, ∃ w : W, H j (x, t) ∈ L.openStarRealization w := fun j ↦
      L.exists_mem_openStarRealization (H j (x, t))
    choose w hw using hw
    let O : Set (K.Realization × unitInterval) :=
      ⋂ j : Fin m, H j ⁻¹' L.openStarRealization (w j)
    have hO_open : IsOpen O := isOpen_iInter_of_finite fun j ↦
      (L.isOpen_openStarRealization (w j)).preimage (H j).continuous
    have hxt : (x, t) ∈ O := Set.mem_iInter.mpr hw
    obtain ⟨U, V', hU, hV', hxU, htV', hsub⟩ := isOpen_prod_iff.mp hO_open x t hxt
    exact ⟨U, V', w, hU, hV', hxU, htV', fun j y s hy hs ↦
      Set.mem_iInter.mp (hsub (Set.mk_mem_prod hy hs)) j⟩
  have htube : ∀ t : unitInterval, ∃ V' : Set unitInterval, IsOpen V' ∧ t ∈ V' ∧
      ∀ (j : Fin m) (y : K.Realization), ∃ w : W, ∀ s ∈ V',
        H j (y, s) ∈ L.openStarRealization w := by
    intro t
    choose U V' w hU hV' hxU htV' hmem using hpt t
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, hxU x⟩
    refine ⟨⋂ x ∈ s, V' x, isOpen_biInter_finset fun x _ ↦ hV' x,
      Set.mem_iInter₂.mpr fun x _ ↦ htV' x, fun j y ↦ ?_⟩
    obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact ⟨w x j, fun s' hs' ↦ hmem x j y s' hyU (Set.mem_iInter₂.mp hs' x hxs)⟩
  choose Vt hVt_open htVt hVt_star using htube
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (Set.univ : Set unitInterval)) hVt_open
    fun t _ ↦ Set.mem_iUnion.mpr ⟨t, htVt t⟩
  obtain ⟨c₀, hc₀⟩ := exists_nat_one_div_lt hδ
  let c : ℕ := c₀ + 1
  have hc : 0 < c := Nat.succ_pos c₀
  have hstep_dist : ∀ l : Fin c,
      ∃ t₀ : unitInterval,
        gridPt c hc l.castSucc ∈ Vt t₀ ∧ gridPt c hc l.succ ∈ Vt t₀ := by
    intro l
    obtain ⟨t₀, ht₀⟩ := hleb (gridPt c hc l.castSucc) (Set.mem_univ _)
    refine ⟨t₀, ht₀ (Metric.mem_ball_self hδ), ht₀ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hdiff : ((gridPt c hc l.succ : unitInterval) : ℝ) -
        ((gridPt c hc l.castSucc : unitInterval) : ℝ) = 1 / (c : ℝ) := by
      dsimp [gridPt]
      push_cast
      ring
    rw [hdiff, abs_of_pos (by positivity)]
    exact_mod_cast hc₀
  let idx := finProdFinEquiv (m := c) (n := m)
  let fPair : Fin (c * m) → C(K.Realization, L.Realization) := fun k ↦
    let p := idx.symm k
    ⟨fun x ↦ H p.2 (x, gridPt c hc p.1.castSucc),
      (H p.2).continuous.comp (continuous_id.prodMk continuous_const)⟩
  let gPair : Fin (c * m) → C(K.Realization, L.Realization) := fun k ↦
    let p := idx.symm k
    ⟨fun x ↦ H p.2 (x, gridPt c hc p.1.succ),
      (H p.2).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hfg : ∀ (k : Fin (c * m)) (x : K.Realization),
      ∃ w : W, fPair k x ∈ L.openStarRealization w ∧ gPair k x ∈ L.openStarRealization w := by
    intro k x
    obtain ⟨t₀, h1, h2⟩ := hstep_dist (idx.symm k).1
    obtain ⟨w, hw⟩ := hVt_star t₀ (idx.symm k).2 x
    exact ⟨w, hw _ h1, hw _ h2⟩
  obtain ⟨r₀, hjoint⟩ := exists_iterSubdiv_joint_simplicialApprox K L fPair gPair hfg
  choose wRaw hwRaw using hjoint
  refine ⟨c, hc, r₀, fun l j v ↦ wRaw (idx (l, j)) v, fun l j ↦ ?_⟩
  constructor <;> rw [isSimplicialApprox_iff] <;> intro v
  · simpa [fPair] using (hwRaw (idx (l, j)) v).1
  · simpa [gPair] using (hwRaw (idx (l, j)) v).2

private lemma action_openStar_approx_transfer {V W : Type*} [DecidableEq V]
    {n : ℕ} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {act : Equiv.Perm (Fin n) → V → V}
    (hact : IsSimplicialComplexAction (Equiv.Perm (Fin n)) act K)
    {r₀ : ℕ} {H : C(K.Realization × WedgeIntervals n, L.Realization)}
    (hHeq : ∀ (g : Equiv.Perm (Fin n)) (x : K.Realization) (w : WedgeIntervals n),
      H ((actionSimplicialMap hact g).realizationMap x, g • w) = H (x, w))
    {j₁ j₂ : Fin n} {t : unitInterval} {g : Equiv.Perm (Fin n)} (hg : g j₁ = j₂)
    {v u : IterSubdivVertex K r₀}
    (hvu : (iterSubdivAction hact r₀).1 g u = v) {w : W}
    (happrox : (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n t j₁)) ''
        (iterSubdiv K r₀).openStarRealization u ⊆ L.openStarRealization w) :
    (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n t j₂)) ''
        (iterSubdiv K r₀).openStarRealization v ⊆ L.openStarRealization w := by
  rintro _ ⟨x, hx, rfl⟩
  let actR := iterSubdivAction hact r₀
  have hactR := (isSimplicialComplexAction_def _ _ _).mp actR.2
  let y : (iterSubdiv K r₀).Realization := (actionSimplicialMap actR.2 g⁻¹).realizationMap x
  have hy_mem : y ∈ (iterSubdiv K r₀).openStarRealization u := by
    have himg := image_actionSimplicialMap_openStarRealization actR.2 g⁻¹ v
    have hact_inv : actR.1 g⁻¹ v = u := by
      conv_lhs => rw [← hvu]
      rw [← hactR.2.1, inv_mul_cancel, hactR.1]
    rw [hact_inv] at himg
    exact himg ▸ ⟨x, hx, rfl⟩
  have hxy : (actionSimplicialMap actR.2 g).realizationMap y = x := by
    apply Subtype.ext
    rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp,
      show ⇑(actionSimplicialMap actR.2 g) ∘ ⇑(actionSimplicialMap actR.2 g⁻¹) = id from
        funext fun a ↦ by
          simp only [Function.comp_apply, actionSimplicialMap_apply, id_eq]
          rw [← hactR.2.1, mul_inv_cancel, hactR.1],
      Finsupp.mapDomain_id]
  have heq : H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n t j₂) =
      H (iterSubdivRealizationHomeomorph K r₀ y, wedgeMk n t j₁) := by
    rw [← hxy, iterSubdivRealizationHomeomorph_actionSimplicialMap, ← hg, ← perm_smul_wedgeMk]
    exact hHeq g (iterSubdivRealizationHomeomorph K r₀ y) (wedgeMk n t j₁)
  change H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n t j₂) ∈ L.openStarRealization w
  rw [heq]
  exact happrox ⟨y, hy_mem, rfl⟩

/-- **Proposition 3.10 (finite complexes)**: for a finite simplicial $\Sigma_n$-complex $K$
($n > 0$) and symmetrically homotopic maps $f_1, \dots, f_n : |K| \to |L|$, there exist $r_0$ and
symmetrically contiguous simplicial approximations $\phi_1, \dots, \phi_n : \mathrm{sd}^{r_0}(K)
\to L$ of $f_1 \circ |\iota^{r_0}|, \dots, f_n \circ |\iota^{r_0}|$. -/
theorem exists_iterSubdiv_symmetricallyContiguous_of_symmetricallyHomotopic
    {V W : Type*} [Finite V] [DecidableEq V] [DecidableEq W] {n : ℕ} (hn : 0 < n)
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
    {act : Equiv.Perm (Fin n) → V → V}
    (hact : IsSimplicialComplexAction (Equiv.Perm (Fin n)) act K)
    (f : Fin n → C(K.Realization, L.Realization))
    (hf : SymmetricallyHomotopic (fun g x ↦ (actionSimplicialMap hact g).realizationMap x) f) :
    ∃ (r₀ : ℕ) (φ : Fin n → (iterSubdiv K r₀ →ₛ L)),
      (∀ j : Fin n, IsSimplicialApprox (iterSubdiv K r₀) L
        (f j ∘ iterSubdivRealizationHomeomorph K r₀) (φ j)) ∧
      SymmetricallyContiguous (iterSubdivAction hact r₀).1 φ := by
  rw [symmetricallyHomotopic_def] at hf
  obtain ⟨_, H, hH1, hHeq⟩ := hf
  let j₀ : Fin n := ⟨0, hn⟩
  let H₀ : Fin 1 → C(K.Realization × unitInterval, L.Realization) := fun _ ↦
    ⟨fun p ↦ H (p.1, wedgeMk n p.2 j₀),
      H.continuous.comp (continuous_fst.prodMk ((continuous_wedgeMk n j₀).comp continuous_snd))⟩
  obtain ⟨c, hc, r₀, ψ, hψ⟩ := exists_subdiv_grid_approx K L H₀
  let actR := iterSubdivAction hact r₀
  have hactR := (isSimplicialComplexAction_def _ _ _).mp actR.2
  let _ : MulAction (Equiv.Perm (Fin n)) (IterSubdivVertex K r₀) :=
    { smul := actR.1
      one_smul := hactR.1
      mul_smul := hactR.2.1 }
  let G₀ : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {τ | τ j₀ = j₀}
      mul_mem' := fun {a b} ha hb ↦ by
        change a (b j₀) = j₀
        rw [hb, ha]
      one_mem' := rfl
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ j₀ = j₀
        simpa [ha] using congrArg (fun x ↦ a⁻¹ x) ha.symm }
  let rep₀ : IterSubdivVertex K r₀ → IterSubdivVertex K r₀ := fun v ↦
    Quotient.out (Quotient.mk (MulAction.orbitRel G₀ (IterSubdivVertex K r₀)) v)
  have hrep₀_inv : ∀ (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ G₀) (v : IterSubdivVertex K r₀),
      rep₀ (actR.1 τ v) = rep₀ v := fun τ hτ v ↦ by
    dsimp [rep₀]
    congr 1
    exact Quotient.sound ⟨⟨τ, hτ⟩, rfl⟩
  have hrep₀_orbit : ∀ v : IterSubdivVertex K r₀,
      ∃ τ : Equiv.Perm (Fin n), τ j₀ = j₀ ∧ actR.1 τ (rep₀ v) = v := fun v ↦ by
    obtain ⟨⟨τ, hτ⟩, hsv⟩ := MulAction.orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq
        (Quotient.mk (MulAction.orbitRel G₀ (IterSubdivVertex K r₀)) v)))
    have hsv' : actR.1 τ v = rep₀ v := hsv
    exact ⟨τ⁻¹, G₀.inv_mem hτ, by rw [← hsv', ← hactR.2.1, inv_mul_cancel, hactR.1]⟩
  let φ₀ : Fin c → IterSubdivVertex K r₀ → W := fun l v ↦ ψ l 0 (rep₀ v)
  have hφ₀_approx : ∀ (l : Fin c),
      IsSimplicialApprox (iterSubdiv K r₀) L
        (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x,
          wedgeMk n (gridPt c hc l.castSucc) j₀)) (φ₀ l) ∧
      IsSimplicialApprox (iterSubdiv K r₀) L
        (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x,
          wedgeMk n (gridPt c hc l.succ) j₀)) (φ₀ l) := by
    intro l
    constructor <;> rw [isSimplicialApprox_iff] <;> intro v
    · obtain ⟨τ, hτ, hsv⟩ := hrep₀_orbit v
      exact action_openStar_approx_transfer hact hHeq hτ hsv
        ((isSimplicialApprox_iff _ _ _ _).mp (hψ l 0).1 (rep₀ v))
    · obtain ⟨τ, hτ, hsv⟩ := hrep₀_orbit v
      exact action_openStar_approx_transfer hact hHeq hτ hsv
        ((isSimplicialApprox_iff _ _ _ _).mp (hψ l 0).2 (rep₀ v))
  let φStepRaw : Fin c → Fin n → IterSubdivVertex K r₀ → W := fun l j v ↦
    φ₀ l (actR.1 (Equiv.swap j₀ j) v)
  have hφStep_approx : ∀ (l : Fin c) (j : Fin n),
      IsSimplicialApprox (iterSubdiv K r₀) L
        (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x,
          wedgeMk n (gridPt c hc l.castSucc) j)) (φStepRaw l j) ∧
      IsSimplicialApprox (iterSubdiv K r₀) L
        (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x,
          wedgeMk n (gridPt c hc l.succ) j)) (φStepRaw l j) := by
    intro l j
    have hsw : Equiv.swap j₀ j j₀ = j := Equiv.swap_apply_left j₀ j
    constructor <;> rw [isSimplicialApprox_iff] <;> intro v
    · exact action_openStar_approx_transfer hact hHeq hsw
        (by change actR.1 _ (actR.1 _ v) = v; rw [← hactR.2.1, Equiv.swap_mul_self, hactR.1])
        ((isSimplicialApprox_iff _ _ _ _).mp (hφ₀_approx l).1 (actR.1 (Equiv.swap j₀ j) v))
    · exact action_openStar_approx_transfer hact hHeq hsw
        (by change actR.1 _ (actR.1 _ v) = v; rw [← hactR.2.1, Equiv.swap_mul_self, hactR.1])
        ((isSimplicialApprox_iff _ _ _ _).mp (hφ₀_approx l).2 (actR.1 (Equiv.swap j₀ j) v))
  have hφStep_eq : ∀ (l : Fin c) (g : Equiv.Perm (Fin n)) (j : Fin n)
      (v : IterSubdivVertex K r₀),
      φStepRaw l (g j) (actR.1 g v) = φStepRaw l j v := by
    intro l g j v
    let τ : Equiv.Perm (Fin n) := Equiv.swap j₀ (g j) * g * Equiv.swap j₀ j
    have hτ : τ ∈ G₀ := by
      change τ j₀ = j₀
      simp [τ]
    have hcomp : Equiv.swap j₀ (g j) * g = τ * Equiv.swap j₀ j := by
      simp [τ, mul_assoc]
    dsimp [φStepRaw]
    rw [← hactR.2.1, hcomp, hactR.2.1]
    exact congrArg (ψ l 0) (hrep₀_inv τ hτ _)
  let repTop : IterSubdivVertex K r₀ → IterSubdivVertex K r₀ := fun v ↦
    Quotient.out (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (IterSubdivVertex K r₀)) v)
  have hrepTop_inv : ∀ (g : Equiv.Perm (Fin n)) (v : IterSubdivVertex K r₀),
      repTop (actR.1 g v) = repTop v := fun g v ↦ by
    dsimp [repTop]
    congr 1
    exact Quotient.sound ⟨g, rfl⟩
  have hrepTop_orbit : ∀ v : IterSubdivVertex K r₀,
      ∃ g : Equiv.Perm (Fin n), actR.1 g (repTop v) = v := fun v ↦ by
    obtain ⟨g, hgv⟩ := MulAction.orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (IterSubdivVertex K r₀)) v)))
    have hgv' : actR.1 g v = repTop v := hgv
    exact ⟨g⁻¹, by rw [← hgv', ← hactR.2.1, inv_mul_cancel, hactR.1]⟩
  let φStarRaw : IterSubdivVertex K r₀ → W := fun v ↦ ψ ⟨0, hc⟩ 0 (repTop v)
  have hφStar_approx : ∀ j : Fin n,
      IsSimplicialApprox (iterSubdiv K r₀) L
        (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n 0 j)) φStarRaw := by
    intro j
    rw [isSimplicialApprox_iff]
    intro v
    obtain ⟨g, hgv⟩ := hrepTop_orbit v
    have h0j : (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n 0 j)) =
        fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n 0 j₀) := by
      ext1 x
      rw [wedgeMk_zero n j j₀]
    rw [h0j]
    rintro _ ⟨x, hx, rfl⟩
    let y : (iterSubdiv K r₀).Realization := (actionSimplicialMap actR.2 g⁻¹).realizationMap x
    have hy_mem : y ∈ (iterSubdiv K r₀).openStarRealization (repTop v) := by
      have himg := image_actionSimplicialMap_openStarRealization actR.2 g⁻¹ v
      have hact_inv : actR.1 g⁻¹ v = repTop v := by
        conv_lhs => rw [← hgv]
        rw [← hactR.2.1, inv_mul_cancel, hactR.1]
      rw [hact_inv] at himg
      exact himg ▸ ⟨x, hx, rfl⟩
    have hxy : (actionSimplicialMap actR.2 g).realizationMap y = x := by
      apply Subtype.ext
      rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val,
        ← Finsupp.mapDomain_comp,
        show ⇑(actionSimplicialMap actR.2 g) ∘ ⇑(actionSimplicialMap actR.2 g⁻¹) = id from
          funext fun a ↦ by
            simp only [Function.comp_apply, actionSimplicialMap_apply, id_eq]
            rw [← hactR.2.1, mul_inv_cancel, hactR.1],
        Finsupp.mapDomain_id]
    have heq : H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n 0 j₀) =
        H (iterSubdivRealizationHomeomorph K r₀ y, wedgeMk n 0 j₀) := by
      rw [← hxy, iterSubdivRealizationHomeomorph_actionSimplicialMap]
      calc H ((actionSimplicialMap hact g).realizationMap
            (iterSubdivRealizationHomeomorph K r₀ y), wedgeMk n 0 j₀)
          = H ((actionSimplicialMap hact g).realizationMap
              (iterSubdivRealizationHomeomorph K r₀ y), g • wedgeMk n 0 (g⁻¹ j₀)) := by
            rw [perm_smul_wedgeMk]
            simp
        _ = H (iterSubdivRealizationHomeomorph K r₀ y, wedgeMk n 0 (g⁻¹ j₀)) :=
            hHeq g (iterSubdivRealizationHomeomorph K r₀ y) (wedgeMk n 0 (g⁻¹ j₀))
        _ = H (iterSubdivRealizationHomeomorph K r₀ y, wedgeMk n 0 j₀) := by
            rw [wedgeMk_zero n (g⁻¹ j₀) j₀]
    change H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n 0 j₀) ∈
      L.openStarRealization (φStarRaw v)
    rw [heq]
    have h0_approx := (isSimplicialApprox_iff _ _ _ _).mp (hψ ⟨0, hc⟩ 0).1 (repTop v)
    have hcz : (⟨0, hc⟩ : Fin c).castSucc = 0 := rfl
    rw [hcz, gridPt_zero] at h0_approx
    exact h0_approx ⟨y, hy_mem, rfl⟩
  let φStar : iterSubdiv K r₀ →ₛ L := simplicialMapOfApprox (hφStar_approx j₀)
  let φStep : Fin c → Fin n → (iterSubdiv K r₀ →ₛ L) := fun l j ↦
    simplicialMapOfApprox (hφStep_approx l j).2
  let lLast : Fin c := ⟨c - 1, Nat.sub_lt hc Nat.zero_lt_one⟩
  let φ : Fin n → (iterSubdiv K r₀ →ₛ L) := fun j ↦ φStep lLast j
  let chain : Fin (c + 1) → Fin n → (iterSubdiv K r₀ →ₛ L) :=
    Fin.cases (fun _ ↦ φStar) φStep
  refine ⟨r₀, φ, fun j ↦ ?_, ?_⟩
  · have hlast_pt : gridPt c hc lLast.succ = 1 := by
      rw [show lLast.succ = Fin.last c from Fin.ext (Nat.sub_add_cancel hc), gridPt_last hc]
    have hf_eq : (f j ∘ iterSubdivRealizationHomeomorph K r₀) = fun x ↦
        H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n (gridPt c hc lLast.succ) j) := by
      ext1 x
      rw [hlast_pt, Function.comp_apply, hH1]
    rw [hf_eq, isSimplicialApprox_iff]
    intro v
    simpa [φ, φStep] using (isSimplicialApprox_iff _ _ _ _).mp (hφStep_approx lLast j).2 v
  · rw [symmetricallyContiguous_def]
    refine ⟨fun g j v ↦ ?_, c, hc, φStar, chain, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [φ, φStep] using hφStep_eq lLast g j v
    · intro g v
      simpa [φStar] using congrArg (ψ ⟨0, hc⟩ 0) (hrepTop_inv g v)
    · intro j
      rfl
    · intro j
      have hlast : Fin.last c = lLast.succ := Fin.ext (Nat.sub_add_cancel hc).symm
      simp [chain, hlast, φ]
    · intro l j
      by_cases hl0 : l.val = 0
      · obtain rfl : l = ⟨0, hc⟩ := Fin.ext hl0
        have h1 : IsSimplicialApprox (iterSubdiv K r₀) L
            (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n 0 j))
            (chain (⟨0, hc⟩ : Fin c).castSucc j) := by
          rw [isSimplicialApprox_iff]
          intro v
          have hcz : (⟨0, hc⟩ : Fin c).castSucc = 0 := rfl
          simpa [chain, hcz, φStar] using (isSimplicialApprox_iff _ _ _ _).mp (hφStar_approx j) v
        have h2 : IsSimplicialApprox (iterSubdiv K r₀) L
            (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x, wedgeMk n 0 j))
            (chain (⟨0, hc⟩ : Fin c).succ j) := by
          have hstep0 := (hφStep_approx ⟨0, hc⟩ j).1
          have hcz : (⟨0, hc⟩ : Fin c).castSucc = 0 := rfl
          rw [hcz, gridPt_zero] at hstep0
          rw [isSimplicialApprox_iff]
          intro v
          simpa [chain, φStep] using (isSimplicialApprox_iff _ _ _ _).mp hstep0 v
        exact areContiguous_of_isSimplicialApprox h1 h2
      · have hk_lt : l.val - 1 < c := by omega
        let lPrev : Fin c := ⟨l.val - 1, hk_lt⟩
        have hl_cast : l.castSucc = lPrev.succ := Fin.ext (by simp [lPrev]; omega)
        have h1 : IsSimplicialApprox (iterSubdiv K r₀) L
            (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x,
              wedgeMk n (gridPt c hc l.castSucc) j))
            (chain l.castSucc j) := by
          rw [hl_cast, isSimplicialApprox_iff]
          intro v
          simpa [chain, φStep] using
            (isSimplicialApprox_iff _ _ _ _).mp (hφStep_approx lPrev j).2 v
        have h2 : IsSimplicialApprox (iterSubdiv K r₀) L
            (fun x ↦ H (iterSubdivRealizationHomeomorph K r₀ x,
              wedgeMk n (gridPt c hc l.castSucc) j))
            (chain l.succ j) := by
          rw [isSimplicialApprox_iff]
          intro v
          simpa [chain, φStep] using (isSimplicialApprox_iff _ _ _ _).mp (hφStep_approx l j).1 v
        exact areContiguous_of_isSimplicialApprox h1 h2
    · intro l g j v
      refine Fin.cases ?_ ?_ l
      · simpa [chain, φStar] using congrArg (ψ ⟨0, hc⟩ 0) (hrepTop_inv g v)
      · intro k
        simpa [chain, φStep] using hφStep_eq k g j v

/-- **Proposition 3.10 (non-symmetric)**: for a finite complex $K$ and a homotopic family
$f_1, \dots, f_n : |K| \to |L|$, there exist $r_0$ and simplicial approximations
$\phi_1, \dots, \phi_n : \mathrm{sd}^{r_0}(K) \to L$ of $f_1 \circ |\iota^{r_0}|, \dots,
f_n \circ |\iota^{r_0}|$ lying in the same contiguity class. -/
theorem exists_iterSubdiv_sameContiguityClass_of_homotopicFamily
    {V W : Type*} [Finite V] [DecidableEq W]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
    {n : ℕ} (f : Fin n → C(K.Realization, L.Realization))
    (hf : HomotopicFamily f) :
    ∃ (r₀ : ℕ) (φ : Fin n → (iterSubdiv K r₀ →ₛ L)),
      (∀ j : Fin n, IsSimplicialApprox (iterSubdiv K r₀) L
        (f j ∘ iterSubdivRealizationHomeomorph K r₀) (φ j)) ∧
      (∀ i j : Fin n, SameContiguityClass (φ i) (φ j)) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let j₀ : Fin n := ⟨0, hpos⟩
    obtain ⟨H, hH1⟩ := (homotopicFamily_iff_exists_wedgeHomotopy f).mp hf
    let Hn : Fin n → C(K.Realization × unitInterval, L.Realization) := fun j ↦
      ⟨fun p ↦ H (p.1, wedgeMk n p.2 j),
        H.continuous.comp (continuous_fst.prodMk ((continuous_wedgeMk n j).comp continuous_snd))⟩
    obtain ⟨c, hc, r₀, ψ, hψ⟩ := exists_subdiv_grid_approx K L Hn
    let φStep : Fin c → Fin n → (iterSubdiv K r₀ →ₛ L) := fun l j ↦
      simplicialMapOfApprox (hψ l j).2
    let lLast : Fin c := ⟨c - 1, Nat.sub_lt hc Nat.zero_lt_one⟩
    let φ : Fin n → (iterSubdiv K r₀ →ₛ L) := fun j ↦ φStep lLast j
    let φStar : iterSubdiv K r₀ →ₛ L := simplicialMapOfApprox (hψ ⟨0, hc⟩ j₀).1
    have h0_approx : ∀ j : Fin n,
        IsSimplicialApprox (iterSubdiv K r₀) L
          (fun x ↦ Hn j (iterSubdivRealizationHomeomorph K r₀ x, 0)) φStar := by
      intro j
      rw [isSimplicialApprox_iff]
      intro v
      have h0j : (fun x ↦ Hn j (iterSubdivRealizationHomeomorph K r₀ x, 0)) =
          fun x ↦ Hn j₀ (iterSubdivRealizationHomeomorph K r₀ x, gridPt c hc 0) := by
        ext1 x
        simp [Hn, gridPt_zero, wedgeMk_zero n j j₀]
      rw [h0j]
      have hcz : (⟨0, hc⟩ : Fin c).castSucc = 0 := rfl
      have hs := (isSimplicialApprox_iff _ _ _ _).mp (hψ ⟨0, hc⟩ j₀).1 v
      rw [hcz] at hs
      simpa [φStar] using hs
    have hreach : ∀ (k : ℕ) (hk : k < c) (j : Fin n),
        SameContiguityClass φStar (φStep ⟨k, hk⟩ j) := by
      intro k
      induction k with
      | zero =>
        intro hk j
        have hstep0 : IsSimplicialApprox (iterSubdiv K r₀) L
            (fun x ↦ Hn j (iterSubdivRealizationHomeomorph K r₀ x, 0))
            (φStep ⟨0, hk⟩ j) := by
          have hs := (hψ ⟨0, hk⟩ j).1
          have hcz : (⟨0, hk⟩ : Fin c).castSucc = 0 := rfl
          rw [hcz, gridPt_zero] at hs
          rw [isSimplicialApprox_iff]
          intro v
          simpa [φStep] using (isSimplicialApprox_iff _ _ _ _).mp hs v
        exact .of_areContiguous (areContiguous_of_isSimplicialApprox (h0_approx j) hstep0)
      | succ k ih =>
        intro hk j
        have hk' : k < c := Nat.lt_of_succ_lt hk
        have h1 : IsSimplicialApprox (iterSubdiv K r₀) L
            (fun x ↦ Hn j (iterSubdivRealizationHomeomorph K r₀ x,
              gridPt c hc (⟨k + 1, hk⟩ : Fin c).castSucc))
            (φStep ⟨k, hk'⟩ j) := by
          have heq : (⟨k, hk'⟩ : Fin c).succ = (⟨k + 1, hk⟩ : Fin c).castSucc := rfl
          rw [← heq, isSimplicialApprox_iff]
          intro v
          simpa [φStep] using (isSimplicialApprox_iff _ _ _ _).mp (hψ ⟨k, hk'⟩ j).2 v
        have h2 : IsSimplicialApprox (iterSubdiv K r₀) L
            (fun x ↦ Hn j (iterSubdivRealizationHomeomorph K r₀ x,
              gridPt c hc (⟨k + 1, hk⟩ : Fin c).castSucc))
            (φStep ⟨k + 1, hk⟩ j) := by
          rw [isSimplicialApprox_iff]
          intro v
          simpa [φStep] using (isSimplicialApprox_iff _ _ _ _).mp (hψ ⟨k + 1, hk⟩ j).1 v
        exact (ih hk' j).trans (.of_areContiguous (areContiguous_of_isSimplicialApprox h1 h2))
    refine ⟨r₀, φ, fun j ↦ ?_, fun i j ↦
      (hreach (c - 1) (Nat.sub_lt hc Nat.zero_lt_one) i).symm.trans
        (hreach (c - 1) (Nat.sub_lt hc Nat.zero_lt_one) j)⟩
    have hlast_pt : gridPt c hc lLast.succ = 1 := by
      rw [show lLast.succ = Fin.last c from Fin.ext (Nat.sub_add_cancel hc), gridPt_last hc]
    have hf_eq : (f j ∘ iterSubdivRealizationHomeomorph K r₀) =
        fun x ↦ Hn j (iterSubdivRealizationHomeomorph K r₀ x, gridPt c hc lLast.succ) := by
      ext1 x
      rw [hlast_pt, Function.comp_apply]
      exact (hH1 (iterSubdivRealizationHomeomorph K r₀ x) j).symm
    rw [hf_eq, isSimplicialApprox_iff]
    intro v
    simpa [φ, φStep] using (isSimplicialApprox_iff _ _ _ _).mp (hψ lLast j).2 v

private noncomputable def subdivPt {V : Type*} (K : AbstractSimplicialComplex V) :
    (r : ℕ) → V → IterSubdivVertex K r
  | 0, v => v
  | r + 1, v => ⟨{subdivPt K r v}, (iterSubdiv K r).singleton_mem _⟩

private lemma iterSubdivRealizationHomeomorph_vertex_subdivPt {V : Type*}
    (K : AbstractSimplicialComplex V) (r : ℕ) (v : V) :
    iterSubdivRealizationHomeomorph K r ((iterSubdiv K r).vertex (subdivPt K r v)) =
      K.vertex v := by
  induction r with
  | zero => exact iterSubdivRealizationHomeomorph_zero K (K.vertex v)
  | succ r ih =>
    rw [iterSubdivRealizationHomeomorph_succ]
    let x' : sd(iterSubdiv K r).Realization :=
      (iterSubdiv K (r + 1)).vertex (subdivPt K (r + 1) v)
    have hsingle : barycentricSubdivisionRealizationHomeomorph (iterSubdiv K r) x' =
        (iterSubdiv K r).vertex (subdivPt K r v) := by
      classical
      apply Subtype.ext
      rw [barycentricSubdivisionRealizationHomeomorph_apply,
        barycentricSubdivisionRealizationMap_val]
      dsimp only [x']
      rw [vertex_val]
      change (iterSubdiv K r).barycentricSubdivisionLinearMap
          (Finsupp.single (⟨{subdivPt K r v}, (iterSubdiv K r).singleton_mem _⟩ :
            TauCeti.SetLike.Face (iterSubdiv K r)) 1) = _
      rw [barycentricSubdivisionLinearMap_single]
      ext w
      rw [faceBarycenter_apply, vertex_val, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · simp
      · exfalso; exact h2 (Finset.mem_singleton.mp h1).symm
      · exfalso; exact h1 (Finset.mem_singleton.mpr h2.symm)
      · rfl
    change iterSubdivRealizationHomeomorph K r
        (barycentricSubdivisionRealizationHomeomorph (iterSubdiv K r) x') = K.vertex v
    rw [hsingle, ih]

/-- **Erratum counterexample (infinite complexes)**: Proposition 3.10 fails without finiteness
of $K$, even for the $0$-dimensional discrete complex $\bot$ on
$\mathbb{N} \times \mathrm{Fin}\, 2$ and the path complex on $\mathbb{N}$. -/
theorem not_prop_homotopy_to_contiguity_infinite :
    ∃ (V W : Type) (_ : DecidableEq V) (_ : DecidableEq W)
      (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
      (act : Equiv.Perm (Fin 2) → V → V)
      (hact : IsSimplicialComplexAction (Equiv.Perm (Fin 2)) act K)
      (f : Fin 2 → C(K.Realization, L.Realization)),
      SymmetricallyHomotopic (fun g x ↦ (actionSimplicialMap hact g).realizationMap x) f ∧
      ¬ ∃ (r₀ : ℕ) (φ : Fin 2 → (iterSubdiv K r₀ →ₛ L)),
        (∀ j : Fin 2, IsSimplicialApprox (iterSubdiv K r₀) L
          (f j ∘ iterSubdivRealizationHomeomorph K r₀) (φ j)) ∧
        SymmetricallyContiguous (iterSubdivAction hact r₀).1 φ := by
  let V := ℕ × Fin 2
  let K : AbstractSimplicialComplex V := ⊥
  let L : AbstractSimplicialComplex ℕ :=
    { faces := {τ | τ.Nonempty ∧ ∃ m : ℕ, τ ⊆ {m, m + 1}}
      isRelLowerSet_faces := fun _ h ↦
        ⟨h.1, fun _ hτσ hτ ↦ ⟨hτ, let ⟨_, m, hm⟩ := h; ⟨m, hτσ.trans hm⟩⟩⟩
      singleton_mem := fun m ↦ ⟨singleton_nonempty m, m, by simp⟩ }
  let act : Equiv.Perm (Fin 2) → V → V := fun g p ↦ (p.1, g p.2)
  have hact : IsSimplicialComplexAction (Equiv.Perm (Fin 2)) act K := by
    refine (isSimplicialComplexAction_iff_image _ _ _).mpr ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
    intro g τ hτ
    rcases TauCeti.AbstractSimplicialComplex.mem_bot.mp hτ with ⟨v, rfl⟩
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨act g v, by simp⟩
  let vertFun : Fin 2 → V → ℕ := fun j p ↦ if j = p.2 then 0 else 2 * p.1
  let botVert : K.Realization → V := fun x ↦ (vertex_bot_surjective x).choose
  have hbotVert_spec : ∀ x : K.Realization, K.vertex (botVert x) = x :=
    fun x ↦ (vertex_bot_surjective x).choose_spec
  have hbotVert_vertex : ∀ v : V, botVert (K.vertex v) = v :=
    fun v ↦ K.vertex_injective (hbotVert_spec (K.vertex v))
  have hbotVert_act : ∀ (g : Equiv.Perm (Fin 2)) (x : K.Realization),
      botVert ((actionSimplicialMap hact g).realizationMap x) = act g (botVert x) := fun g x ↦ by
    conv_lhs =>
      rw [← hbotVert_spec x, SimplicialMap.realizationMap_vertex, actionSimplicialMap_apply]
    exact hbotVert_vertex (act g (botVert x))
  let f : Fin 2 → C(K.Realization, L.Realization) := fun j ↦
    ⟨fun x ↦ L.vertex (vertFun j (botVert x)), continuous_of_discreteTopology⟩
  let P : AbstractSimplicialComplex Unit := ⊤
  have hex_walk : ∀ m : ℕ,
      ∃ γ : C(unitInterval, L.Realization), γ 0 = L.vertex 0 ∧ γ 1 = L.vertex m := by
    intro m
    let c : ℕ := max 1 m
    have hc : 0 < c := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)
    let ch : Fin (c + 1) → (P →ₛ L) := fun l ↦
      SimplicialMap.const P.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex
        (min l.val m) (L.singleton_mem _)
    have hcont : ∀ l : Fin c, AreContiguous (ch l.castSucc) (ch l.succ) := fun l τ hτ ↦ by
      have hne := (P.isRelLowerSet_faces hτ).1
      dsimp only [ch]
      rw [SimplicialMap.coe_const, SimplicialMap.coe_const, Fin.val_castSucc, Fin.val_succ,
        Finset.image_const hne (min l.val m), Finset.image_const hne (min (l.val + 1) m)]
      refine ⟨⟨min l.val m, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩, ?_⟩
      by_cases hlm : l.val < m
      · refine ⟨l.val, fun z hz ↦ ?_⟩
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;>
          simp [min_eq_left hlm.le, min_eq_left (Nat.succ_le_of_lt hlm)]
      · refine ⟨m, fun z hz ↦ ?_⟩
        have hml : m ≤ l.val := Nat.le_of_not_lt hlm
        rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;>
          simp [min_eq_right hml, min_eq_right (hml.trans (Nat.le_succ _))]
    let chH := contiguityChainHomotopy hc ch hcont
    refine ⟨⟨fun t ↦ chH (P.vertex (), t),
      chH.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_, ?_⟩
    · change contiguityChainHomotopy hc ch hcont (P.vertex (), 0) = L.vertex 0
      rw [contiguityChainHomotopy_apply_zero, SimplicialMap.realizationMap_const]
      simp
    · change contiguityChainHomotopy hc ch hcont (P.vertex (), 1) = L.vertex m
      rw [contiguityChainHomotopy_apply_one, SimplicialMap.realizationMap_const]
      simp [c, le_max_right 1 m]
  choose walkPath hwalkPath_zero hwalkPath_one using hex_walk
  let piece : K.Realization → Fin 2 → C(unitInterval, L.Realization) := fun x j ↦
    if j = (botVert x).2 then ContinuousMap.const unitInterval (L.vertex 0)
    else walkPath (2 * (botVert x).1)
  have hpiece_zero : ∀ (x : K.Realization) (j₁ j₂ : Fin 2), piece x j₁ 0 = piece x j₂ 0 := by
    intro x j₁ j₂
    dsimp [piece]
    split_ifs <;> simp [hwalkPath_zero]
  let H : C(K.Realization × WedgeIntervals 2, L.Realization) :=
    ⟨fun p ↦ wedgeLift (piece p.1) (hpiece_zero p.1) p.2,
      continuous_prod_of_discrete_left.mpr fun x ↦
        (wedgeLift (piece x) (hpiece_zero x)).continuous⟩
  refine ⟨V, ℕ, inferInstance, inferInstance, K, L, act, hact, f, ?_, ?_⟩
  · rw [symmetricallyHomotopic_def]
    refine ⟨?_, H, ?_, ?_⟩
    · intro g j x
      dsimp [f, vertFun]
      rw [hbotVert_act]
      simp [act, g.injective.eq_iff]
    · intro x j
      dsimp [H, f, piece, vertFun]
      rw [wedgeLift_apply]
      split_ifs <;> simp [hwalkPath_one]
    · intro g x w
      refine Quotient.inductionOn w fun ⟨t, j⟩ ↦ ?_
      change H ((actionSimplicialMap hact g).realizationMap x, g • wedgeMk 2 t j) =
        H (x, wedgeMk 2 t j)
      rw [perm_smul_wedgeMk]
      dsimp [H, piece]
      rw [wedgeLift_apply, wedgeLift_apply, hbotVert_act]
      simp [act, g.injective.eq_iff]
  · rintro ⟨r₀, φ, happrox, hsc⟩
    rw [symmetricallyContiguous_def] at hsc
    rcases hsc with ⟨_, c, hc, φ_star, chain, _, h0, hlast, hcont, _⟩
    have hadj_step : ∀ (ψ₁ ψ₂ : iterSubdiv K r₀ →ₛ L) (u : IterSubdivVertex K r₀),
        AreContiguous ψ₁ ψ₂ → ψ₁ u ≤ ψ₂ u + 1 ∧ ψ₂ u ≤ ψ₁ u + 1 := by
      intro ψ₁ ψ₂ u hψ
      have hmem := hψ ((iterSubdiv K r₀).singleton_mem u)
      rw [Finset.image_singleton, Finset.image_singleton] at hmem
      obtain ⟨_, m, hm⟩ := hmem
      have h1 := hm (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      have h2 := hm (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      omega
    have hchain_bound : ∀ (j : Fin 2) (u : IterSubdivVertex K r₀) (k : ℕ) (hk : k ≤ c),
        chain 0 j u ≤ chain ⟨k, by omega⟩ j u + k ∧
          chain ⟨k, by omega⟩ j u ≤ chain 0 j u + k := by
      intro j u k
      induction k with
      | zero => exact fun _ ↦ ⟨le_rfl, le_rfl⟩
      | succ k ih =>
        intro hk
        have hstep := hadj_step (chain (⟨k, by omega⟩ : Fin c).castSucc j)
          (chain (⟨k, by omega⟩ : Fin c).succ j) u (hcont ⟨k, by omega⟩ j)
        have hcs : (⟨k, by omega⟩ : Fin c).castSucc = ⟨k, by omega⟩ := rfl
        have hsc : (⟨k, by omega⟩ : Fin c).succ = ⟨k + 1, by omega⟩ := rfl
        rw [hcs, hsc] at hstep
        have ih' := ih (Nat.le_of_succ_le hk)
        change chain 0 j u ≤ chain ⟨k + 1, by omega⟩ j u + (k + 1) ∧
          chain ⟨k + 1, by omega⟩ j u ≤ chain 0 j u + (k + 1)
        change chain 0 j u ≤ chain ⟨k, by omega⟩ j u + k ∧
          chain ⟨k, by omega⟩ j u ≤ chain 0 j u + k at ih'
        omega
    let k : ℕ := c + 1
    let u : IterSubdivVertex K r₀ := subdivPt K r₀ (k, 0)
    have hvertex_star : ∀ j : Fin 2,
        (iterSubdiv K r₀).vertex u ∈ (iterSubdiv K r₀).openStarRealization u := fun _ ↦ by
      rw [mem_openStarRealization, vertex_val, Finsupp.single_eq_same]
      exact zero_lt_one
    have hφ_eq : ∀ j : Fin 2, φ j u = vertFun j (k, 0) := by
      intro j
      have hmem := (isSimplicialApprox_iff _ _ _ _).mp (happrox j) u
        ⟨(iterSubdiv K r₀).vertex u, hvertex_star j, rfl⟩
      rw [Function.comp_apply, iterSubdivRealizationHomeomorph_vertex_subdivPt] at hmem
      change f j (K.vertex (k, 0)) ∈ L.openStarRealization (φ j u) at hmem
      dsimp [f] at hmem
      rw [hbotVert_vertex, mem_openStarRealization, vertex_val, Finsupp.single_apply] at hmem
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm)] at hmem
      exact (lt_irrefl (0 : ℝ)) hmem
    have h0_val : φ 0 u = 0 := by simpa [vertFun] using hφ_eq 0
    have h1_val : φ 1 u = 2 * k := by simpa [vertFun] using hφ_eq 1
    have hb0 := (hchain_bound 0 u c le_rfl).1
    have hb1 := (hchain_bound 1 u c le_rfl).2
    have hlast_eq : (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1)) = Fin.last c := rfl
    rw [h0 0, hlast_eq, hlast 0, h0_val] at hb0
    rw [h0 1, hlast_eq, hlast 1, h1_val] at hb1
    omega

end Proposition38

end Papers.arxiv_2104_03038
