module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.SpectralBaseline

import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianEigenvector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Deletion Choice and Perron Vector Ordering on $\mathcal{A}_2(n, k, \delta)$

This module establishes the Perron-vector ordering and maximum-attainment structure on the
edge-deleted extremal family $\mathcal{A}_2(n, k, \delta)$ from Zhang, Feng, Liu, and Zhang
("The $Q$-index and connectivity of graphs", `arXiv:2109.07656v1`), re-exporting the baseline
graph and spectral lower bounds from `SpectralBaseline`.

We select an extremal deletion set in $\mathcal{A}_2(n, k, \delta)$ maximizing $q(G)$ and
maximizing the edge count inside $Y$, bound Perron entries on $X$, prove the edge-swap inequality
between $Z_1$ and $Y_2$, establish the closed-neighborhood dominance identity and strict Perron
ordering across $(Z_1, Z_2)$, $(Y_1, Y_2)$, and $(Y_1, Z_1)$, and deduce maximum attainment on
$Z_1$ (when $Y_1 = \emptyset$) and $Y_1$ (when $Y_1 \neq \emptyset$). All results hold under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph
open scoped Matrix

/-! ### Max-one Perron vectors and extremal choice in $\mathcal{A}_2(n, k, \delta)$ -/

section ExtremalChoiceAndPerron

/-- A vector `x : V → ℝ` is a max-one Perron vector of `G` if `x` is strictly positive in every
coordinate, bounded above by `1` with maximum `1` attained, and satisfies
`G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x`. -/
def IsMaxOnePerronVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, x i ≤ 1) ∧ (∃ i, x i = 1) ∧
    G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x

/-- Definitional unfolding of `IsMaxOnePerronVec`. -/
theorem isMaxOnePerronVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    IsMaxOnePerronVec G x ↔
      (∀ i, 0 < x i) ∧ (∀ i, x i ≤ 1) ∧ (∃ i, x i = 1) ∧
        G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := by
  rfl

theorem IsMaxOnePerronVec.pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsMaxOnePerronVec G x) (i : V) : 0 < x i := hx.1 i

theorem IsMaxOnePerronVec.le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsMaxOnePerronVec G x) (i : V) : x i ≤ 1 := hx.2.1 i

theorem IsMaxOnePerronVec.exists_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsMaxOnePerronVec G x) : ∃ i, x i = 1 := hx.2.2.1

theorem IsMaxOnePerronVec.mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsMaxOnePerronVec G x) :
    G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := hx.2.2.2

theorem IsMaxOnePerronVec.ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsMaxOnePerronVec G x) : x ≠ 0 := by
  obtain ⟨i, hi⟩ := hx.exists_eq_one
  intro h0
  have := congrFun h0 i
  simp [hi] at this

/-- Every connected finite simple graph admits a max-one Perron vector for its signless Laplacian
spectral radius. -/
theorem exists_isMaxOnePerronVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ x : V → ℝ, IsMaxOnePerronVec G x := by
  simp only [isMaxOnePerronVec_def]
  exact hG.exists_max_one_pos_eigenvector_signlessLapSpectralRadius

/-- An edge deletion set `E'` is extremal in $\mathcal{A}_2(n, k, \delta)$ if `E' ∈ validEdgesA2`,
it maximizes the signless Laplacian spectral radius of `extGraphA n k δ - E'` over
`validEdgesA2 n k δ`, and among such spectral-radius maximizers it minimizes the number of deleted
edges inside `vertY n k δ` (equivalently, maximizes the edge count of the induced subgraph on
`Y`). -/
def IsMaximalInA2 (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) : Prop :=
  E' ∈ validEdgesA2 n k δ ∧
  (∀ E'' ∈ validEdgesA2 n k δ,
    ((extGraphA n k δ).deleteEdges (E'' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius ≤
      ((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius) ∧
  (∀ E'' ∈ validEdgesA2 n k δ,
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius ≤
      ((extGraphA n k δ).deleteEdges
        (E'' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius →
    (E'.filter fun e ↦ e.toFinset ⊆ vertY n k δ).card ≤
      (E''.filter fun e ↦ e.toFinset ⊆ vertY n k δ).card)

/-- Definitional unfolding of `IsMaximalInA2`. -/
theorem isMaximalInA2_def (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    IsMaximalInA2 n k δ E' ↔
      E' ∈ validEdgesA2 n k δ ∧
      (∀ E'' ∈ validEdgesA2 n k δ,
        ((extGraphA n k δ).deleteEdges
          (E'' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius ≤
          ((extGraphA n k δ).deleteEdges
            (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius) ∧
      (∀ E'' ∈ validEdgesA2 n k δ,
        ((extGraphA n k δ).deleteEdges
          (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius ≤
          ((extGraphA n k δ).deleteEdges
            (E'' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius →
        (E'.filter fun e ↦ e.toFinset ⊆ vertY n k δ).card ≤
          (E''.filter fun e ↦ e.toFinset ⊆ vertY n k δ).card) := by
  rfl

theorem IsMaximalInA2.mem_validEdgesA2 {n k δ : ℕ} {E' : Finset (Sym2 (ExtVert n k δ))}
    (h : IsMaximalInA2 n k δ E') : E' ∈ validEdgesA2 n k δ := h.1

theorem IsMaximalInA2.signlessLapSpectralRadius_le {n k δ : ℕ}
    {E' E'' : Finset (Sym2 (ExtVert n k δ))}
    (h : IsMaximalInA2 n k δ E') (hE'' : E'' ∈ validEdgesA2 n k δ) :
    ((extGraphA n k δ).deleteEdges (E'' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius ≤
      ((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius := h.2.1 E'' hE''

theorem IsMaximalInA2.card_filter_vertY_le {n k δ : ℕ}
    {E' E'' : Finset (Sym2 (ExtVert n k δ))}
    (h : IsMaximalInA2 n k δ E') (hE'' : E'' ∈ validEdgesA2 n k δ)
    (hq : ((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius ≤
      ((extGraphA n k δ).deleteEdges
        (E'' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius) :
    (E'.filter fun e ↦ e.toFinset ⊆ vertY n k δ).card ≤
      (E''.filter fun e ↦ e.toFinset ⊆ vertY n k δ).card := h.2.2 E'' hE'' hq

/-- Existence of an extremal edge deletion set `E'` satisfying `IsMaximalInA2 n k δ E'` whenever
`3 ≤ k ≤ δ` and `thresholdOrder k δ ≤ n`. -/
theorem exists_isMaximalInA2 {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) :
    ∃ E' : Finset (Sym2 (ExtVert n k δ)), IsMaximalInA2 n k δ E' := by
  classical
  let qOf : Finset (Sym2 (ExtVert n k δ)) → ℝ := fun E' ↦
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius
  obtain ⟨E₀, hE₀_mem, hE₀_max⟩ :=
    Finset.exists_max_image (validEdgesA2 n k δ) qOf (validEdgesA2_nonempty hk hkδ hn)
  let M := (validEdgesA2 n k δ).filter fun E' ↦ qOf E₀ ≤ qOf E'
  have hM_ne : M.Nonempty := ⟨E₀, Finset.mem_filter.mpr ⟨hE₀_mem, le_rfl⟩⟩
  let yDel : Finset (Sym2 (ExtVert n k δ)) → ℕ :=
    fun E' ↦ (E'.filter fun e ↦ e.toFinset ⊆ vertY n k δ).card
  obtain ⟨E', hE'_M, hE'_min⟩ := Finset.exists_min_image M yDel hM_ne
  obtain ⟨hE'_mem, hE₀_le⟩ := Finset.mem_filter.mp hE'_M
  refine ⟨E', hE'_mem, fun E'' hE'' ↦ (hE₀_max E'' hE'' ).trans hE₀_le, fun E'' hE'' hq ↦ ?_⟩
  exact hE'_min E'' (Finset.mem_filter.mpr ⟨hE'', hE₀_le.trans hq⟩)

end ExtremalChoiceAndPerron

/-! ### Perron entries on $X$ and swap inequality between $Z_1$ and $Y_2$ -/

section VertXAndSwap

private lemma mem_inFamilyA2_deleteEdges {n k δ : ℕ}
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ) :
    InFamilyA2 n k δ ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) := by
  rw [inFamilyA2_def]
  exact ⟨E', hE', ⟨SimpleGraph.Iso.refl⟩⟩

/-- Positivity of `G.signlessLapSpectralRadius - (2 * δ - k + 1)` for any `E' ∈ validEdgesA2`. -/
theorem signlessLapSpectralRadius_sub_two_mul_pos {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ) :
    0 < ((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius -
      (2 * (δ : ℝ) - k + 1) := by
  have hq := lemma32 hk hkδ hn (mem_inFamilyA2_deleteEdges hE')
  have h25 : (2 : ℝ) * δ + 5 ≤ (n : ℝ) + k := by
    exact_mod_cast two_mul_add_five_le_add_of_thresholdOrder_le hk hkδ hn
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- Any max-one Perron vector `x` of `extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`) is
constant on `vertX n k δ`. -/
theorem eq_on_vertX_of_perron {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ} (hi : i ∈ vertX n k δ) (hj : j ∈ vertX n k δ) :
    x i = x j := by
  by_cases hij : i = j
  · subst hij; rfl
  · let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
    have hsub : E' ⊆ yzEdges n k δ := (mem_validEdgesA2_iff.mp hE').1
    have hdegi : G.degree i = δ := degree_deleteEdges_extGraphA_vertX (by omega) hkδ hsub hi
    have hdegj : G.degree j = δ := degree_deleteEdges_extGraphA_vertX (by omega) hkδ hsub hj
    have hnbi : G.neighborFinset i = (vertX n k δ).erase i ∪ vertY n k δ :=
      neighborFinset_deleteEdges_vertX hsub hi
    have hnbj : G.neighborFinset j = (vertX n k δ).erase j ∪ vertY n k δ :=
      neighborFinset_deleteEdges_vertX hsub hj
    have hsdiff_ij : G.neighborFinset i \ G.neighborFinset j = {j} := by
      rw [hnbi, hnbj]
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hwX⟩ | hwY, hnot⟩
        · by_contra hwj; exact hnot (Or.inl ⟨hwj, hwX⟩)
        · exfalso; exact hnot (Or.inr hwY)
      · intro hw
        subst hw
        have hjY : w ∉ vertY n k δ :=
          Finset.disjoint_right.mp (disjoint_vertY_vertX n k δ) hj
        exact ⟨Or.inl ⟨Ne.symm hij, hj⟩, fun h ↦ h.elim (fun h1 ↦ h1.1 rfl) hjY⟩
    have hsdiff_ji : G.neighborFinset j \ G.neighborFinset i = {i} := by
      rw [hnbj, hnbi]
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hwX⟩ | hwY, hnot⟩
        · by_contra hwi; exact hnot (Or.inl ⟨hwi, hwX⟩)
        · exfalso; exact hnot (Or.inr hwY)
      · intro hw
        subst hw
        have hiY : w ∉ vertY n k δ :=
          Finset.disjoint_right.mp (disjoint_vertY_vertX n k δ) hi
        exact ⟨Or.inl ⟨hij, hi⟩, fun h ↦ h.elim (fun h1 ↦ h1.1 rfl) hiY⟩
    have hdiff := G.signlessLapMatrix_mulVec_eq_smul_diff_apply hx.mulVec_eq i j
    rw [hdegi, hdegj, hsdiff_ij, hsdiff_ji, Finset.sum_singleton, Finset.sum_singleton,
      sub_self, zero_mul, zero_add] at hdiff
    have hpos_denom := signlessLapSpectralRadius_sub_two_mul_pos hk hkδ hn hE'
    have hkδR : (k : ℝ) ≤ δ := by exact_mod_cast hkδ
    have hpos' : 0 < G.signlessLapSpectralRadius - (δ : ℝ) + 1 := by linarith
    have hmul0 : (G.signlessLapSpectralRadius - (δ : ℝ) + 1) * (x i - x j) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h0 | h0
    · linarith
    · linarith

/-- Upper bound `x i ≤ (k - 1) / (q(G) - (2 * δ - k + 1))` on the max-one Perron entries for
vertices `i ∈ vertX n k δ` of `G = extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`). -/
theorem lemma33 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i : ExtVert n k δ} (hi : i ∈ vertX n k δ) :
    x i ≤ ((k - 1 : ℕ) : ℝ) /
      (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius -
        (2 * (δ : ℝ) - k + 1)) := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  have hsub : E' ⊆ yzEdges n k δ := (mem_validEdgesA2_iff.mp hE').1
  have hrow := G.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hx.mulVec_eq i
  rw [degree_deleteEdges_extGraphA_vertX (by omega) hkδ hsub hi,
    neighborFinset_deleteEdges_vertX hsub hi] at hrow
  have hdisj : Disjoint ((vertX n k δ).erase i) (vertY n k δ) :=
    Disjoint.mono_left (Finset.erase_subset i _) (disjoint_vertY_vertX n k δ).symm
  rw [Finset.sum_union hdisj] at hrow
  have hsumX : (∑ u ∈ (vertX n k δ).erase i, x u) = ((δ : ℝ) - k + 1) * x i := by
    have hcongr : ∀ u ∈ (vertX n k δ).erase i, x u = x i := fun u hu ↦
      eq_on_vertX_of_perron hk hkδ hn hE' hx (Finset.mem_of_mem_erase hu) hi
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hi, card_vertX]
    have hcard : ((δ - k + 2 - 1 : ℕ) : ℝ) = (δ : ℝ) - k + 1 := by
      have : δ - k + 2 - 1 = δ - k + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_sub hkδ, Nat.cast_one]
    rw [hcard]
  have hsumY : (∑ u ∈ vertY n k δ, x u) ≤ ((k - 1 : ℕ) : ℝ) := by
    calc ∑ u ∈ vertY n k δ, x u
        ≤ ∑ _u ∈ vertY n k δ, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hx.le_one u
      _ = ((k - 1 : ℕ) : ℝ) := by simp [card_vertY]
  have heq : (G.signlessLapSpectralRadius - (2 * (δ : ℝ) - k + 1)) * x i =
      ∑ u ∈ vertY n k δ, x u := by linarith
  have hpos := signlessLapSpectralRadius_sub_two_mul_pos hk hkδ hn hE'
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

/-- Every vertex `i ∈ vertX n k δ` satisfies `x i < 1` for any max-one Perron vector `x` of
`extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`). -/
theorem lt_one_of_mem_vertX {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i : ExtVert n k δ} (hi : i ∈ vertX n k δ) :
    x i < 1 := by
  have hle := lemma33 hk hkδ hn hE' hx hi
  have hpos := signlessLapSpectralRadius_sub_two_mul_pos hk hkδ hn hE'
  have hq := lemma32 hk hkδ hn (mem_inFamilyA2_deleteEdges hE')
  have h25 : (2 : ℝ) * δ + 5 ≤ (n : ℝ) + k := by
    exact_mod_cast two_mul_add_five_le_add_of_thresholdOrder_le hk hkδ hn
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hlt_denom : ((k - 1 : ℕ) : ℝ) <
      ((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius -
        (2 * (δ : ℝ) - k + 1) := by
    rw [hk1]
    linarith
  exact hle.trans_lt ((div_lt_one hpos).mpr hlt_denom)

/-- For an extremal deletion set `E'` satisfying `IsMaximalInA2 n k δ E'` and a max-one Perron
vector `x` of `extGraphA n k δ - E'`, every `i ∈ partZ1 n k δ E'` and `j ∈ partY2 n k δ E'`
satisfy `x j < x i`. -/
theorem lemma34 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hMax : IsMaximalInA2 n k δ E')
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ} (hi : i ∈ partZ1 n k δ E') (hj : j ∈ partY2 n k δ E') :
    x j < x i := by
  by_contra hle
  push Not at hle
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  obtain ⟨hsub, hcard⟩ := mem_validEdgesA2_iff.mp hMax.mem_validEdgesA2
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  obtain ⟨hjY, hdegj⟩ := mem_partY2_iff.mp hj
  have hdegj_A : (extGraphA n k δ).degree j = n - 1 :=
    degree_extGraphA_vertY hkδ (by omega) hjY
  have hsdiff_pos : 0 < ((extGraphA n k δ).neighborFinset j \ G.neighborFinset j).card := by
    rw [card_sdiff_neighborFinset_deleteEdges_eq E' j, hdegj_A]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hw
  obtain ⟨hwA, hwG⟩ := hw
  have hjw_mem : s(j, w) ∈ E' := by
    by_contra hnot
    exact hwG (deleteEdges_adj.mpr ⟨hwA, hnot⟩)
  have hwYZ : w ∈ vertYZ n k δ :=
    (mem_yzEdges_iff.mp (hsub hjw_mem)).2 w (Sym2.mem_mk_right j w)
  have hiZ : i ∈ vertZ n k δ := partZ1_subset_vertZ n k δ E' hi
  have hij_ne : i ≠ j :=
    fun h ↦ Finset.disjoint_right.mp (disjoint_vertY_vertZ n k δ) hiZ (h ▸ hjY)
  have hij_G : G.Adj i j :=
    adj_deleteEdges_of_mem_partZ1 (by omega) hi (mem_vertYZ_iff.mpr (Or.inl hjY)) hij_ne
  have hiw_ne : i ≠ w := by
    rintro rfl
    exact hwG hij_G.symm
  have hiw_G : G.Adj i w :=
    adj_deleteEdges_of_mem_partZ1 (by omega) hi hwYZ hiw_ne
  obtain ⟨hiw_A, hiw_notMem⟩ := deleteEdges_adj.mp hiw_G
  have hiYZ : i ∈ vertYZ n k δ := mem_vertYZ_iff.mpr (Or.inr hiZ)
  have hiw_yz : s(i, w) ∈ yzEdges n k δ := by
    rw [mem_yzEdges_iff]
    refine ⟨mem_edgeFinset.mpr hiw_A, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  let E'' : Finset (Sym2 (ExtVert n k δ)) := insert s(i, w) (E'.erase s(j, w))
  have hiw_notMem_erase : s(i, w) ∉ E'.erase s(j, w) :=
    fun h ↦ hiw_notMem (Finset.mem_of_mem_erase h)
  have hE''_sub : E'' ⊆ yzEdges n k δ :=
    Finset.insert_subset_iff.mpr ⟨hiw_yz, (Finset.erase_subset _ _).trans hsub⟩
  have hE''_card : E''.card = delThreshold k δ + 1 := by
    rw [Finset.card_insert_of_notMem hiw_notMem_erase, Finset.card_erase_of_mem hjw_mem]
    have hposE : 1 ≤ E'.card := Finset.card_pos.mpr ⟨s(j, w), hjw_mem⟩
    omega
  have hE''_mem : E'' ∈ validEdgesA2 n k δ :=
    mem_validEdgesA2_iff.mpr ⟨hE''_sub, hE''_card⟩
  let G' := (extGraphA n k δ).deleteEdges (E'' : Set (Sym2 (ExtVert n k δ)))
  have hquad_diff :
      x ⬝ᵥ (G'.signlessLapMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) =
        (x j - x i) * (x i + x j + 2 * x w) := by
    have hd1 := dotProduct_signlessLapMatrix_deleteEdges_sub_baseGraphYZ hE''_sub x
    have hd2 := dotProduct_signlessLapMatrix_deleteEdges_sub_baseGraphYZ hsub x
    have hsumE'' : (∑ e ∈ E'', edgeQuadSum x e) =
        (x i + x w) ^ 2 + ∑ e ∈ E'.erase s(j, w), edgeQuadSum x e := by
      rw [Finset.sum_insert hiw_notMem_erase, edgeQuadSum_mk]
    have hsumE' : (∑ e ∈ E', edgeQuadSum x e) =
        (x j + x w) ^ 2 + ∑ e ∈ E'.erase s(j, w), edgeQuadSum x e := by
      rw [← Finset.add_sum_erase E' _ hjw_mem, edgeQuadSum_mk]
    change x ⬝ᵥ (G'.signlessLapMatrix ℝ *ᵥ x) -
        x ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ x) = _ at hd1
    change x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) -
        x ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ x) = _ at hd2
    rw [hsumE''] at hd1
    rw [hsumE'] at hd2
    linarith [show (x j + x w) ^ 2 - (x i + x w) ^ 2 =
      (x j - x i) * (x i + x j + 2 * x w) by ring]
  have hquad_nonneg : 0 ≤ x ⬝ᵥ (G'.signlessLapMatrix ℝ *ᵥ x) -
      x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
    rw [hquad_diff]
    exact mul_nonneg (by linarith) (by linarith [hx.pos i, hx.pos j, hx.pos w])
  have hG_ray : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) =
      G.signlessLapSpectralRadius * (x ⬝ᵥ x) := by
    rw [hx.mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hG_le_G' : G.signlessLapSpectralRadius ≤ G'.signlessLapSpectralRadius :=
    SimpleGraph.le_signlessLapSpectralRadius_of_dotProduct_mulVec hx.ne_zero (by linarith)
  have hq_eq : G'.signlessLapSpectralRadius = G.signlessLapSpectralRadius :=
    le_antisymm (hMax.signlessLapSpectralRadius_le hE''_mem) hG_le_G'
  have hG'_att : x ⬝ᵥ (G'.signlessLapMatrix ℝ *ᵥ x) =
      G'.signlessLapSpectralRadius * (x ⬝ᵥ x) := by
    have hup := G'.signlessLapSpectralRadius_dotProduct_mulVec_le x
    rw [← hq_eq] at hG_ray
    linarith
  have heig_G' : G'.signlessLapMatrix ℝ *ᵥ x = G'.signlessLapSpectralRadius • x :=
    G'.mulVec_eq_signlessLapSpectralRadius_smul_of_dotProduct hG'_att
  have hrow_eq : (G'.signlessLapMatrix ℝ *ᵥ x) i = (G.signlessLapMatrix ℝ *ᵥ x) i := by
    rw [heig_G', hq_eq, hx.mulVec_eq]
  have hnb_G' : G'.neighborFinset i = (G.neighborFinset i).erase w := by
    ext u
    simp only [G', G, E'', mem_neighborFinset, deleteEdges_adj, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
    constructor
    · rintro ⟨hiu_A, hnot⟩
      push Not at hnot
      have huw : u ≠ w := fun h ↦ hnot.1 (by rw [h])
      have hne_jw : s(i, u) ≠ s(j, w) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hij_ne rfl
        · exact hiw_ne rfl
      exact ⟨huw, hiu_A, hnot.2 hne_jw⟩
    · rintro ⟨huw, hiu_A, hiu_notE'⟩
      refine ⟨hiu_A, ?_⟩
      rintro (heq_iw | ⟨_, hmemE'⟩)
      · rw [Sym2.eq_iff] at heq_iw
        rcases heq_iw with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact huw rfl
        · exact hiw_ne rfl
      · exact hiu_notE' hmemE'
  have hw_mem_nbG : w ∈ G.neighborFinset i := (G.mem_neighborFinset i w).mpr hiw_G
  have hdeg_G : (G.degree i : ℝ) = (G'.degree i : ℝ) + 1 := by
    have hnat : G.degree i = G'.degree i + 1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb_G',
        Finset.card_erase_add_one hw_mem_nbG]
    exact_mod_cast hnat
  have hsum_G : (∑ u ∈ G.neighborFinset i, x u) = x w + ∑ u ∈ G'.neighborFinset i, x u := by
    rw [hnb_G', Finset.add_sum_erase _ _ hw_mem_nbG]
  rw [signlessLapMatrix_mulVec_apply, signlessLapMatrix_mulVec_apply, hdeg_G, hsum_G] at hrow_eq
  linarith [hx.pos i, hx.pos w]

end VertXAndSwap

/-! ### Dominance identity, Perron ordering across parts, and maximum attainment -/

section DominanceAndMaxAttainment

/-- Two-vertex eigenvector difference identity for adjacent vertices `G.Adj i j`, isolating the
closed-neighborhood differences `(G.neighborFinset i).erase j \ G.neighborFinset j` and
`(G.neighborFinset j).erase i \ G.neighborFinset i`. -/
theorem adj_eigenvector_diff_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} {x : V → ℝ}
    (hx : G.signlessLapMatrix ℝ *ᵥ x = r • x) {i j : V} (hij : G.Adj i j) :
    (r - (G.degree i : ℝ) + 1) * (x i - x j) =
      ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j +
        (∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w) -
        ∑ l ∈ (G.neighborFinset j).erase i \ G.neighborFinset i, x l := by
  have hdiff := G.signlessLapMatrix_mulVec_eq_smul_diff_apply hx i j
  have hj_mem : j ∈ G.neighborFinset i \ G.neighborFinset j :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset i j).mpr hij, by simp⟩
  have hi_mem : i ∈ G.neighborFinset j \ G.neighborFinset i :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset j i).mpr hij.symm, by simp⟩
  have herase_i : (G.neighborFinset i \ G.neighborFinset j).erase j =
      (G.neighborFinset i).erase j \ G.neighborFinset j := by
    ext w; simp [and_assoc]
  have herase_j : (G.neighborFinset j \ G.neighborFinset i).erase i =
      (G.neighborFinset j).erase i \ G.neighborFinset i := by
    ext w; simp [and_assoc]
  have hs1 : (∑ w ∈ G.neighborFinset i \ G.neighborFinset j, x w) =
      x j + ∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w := by
    rw [← Finset.add_sum_erase _ _ hj_mem, herase_i]
  have hs2 : (∑ l ∈ G.neighborFinset j \ G.neighborFinset i, x l) =
      x i + ∑ l ∈ (G.neighborFinset j).erase i \ G.neighborFinset i, x l := by
    rw [← Finset.add_sum_erase _ _ hi_mem, herase_j]
  rw [hs1, hs2] at hdiff
  linarith

/-- Closed-neighborhood dominance identity for adjacent vertices `G.Adj i j` satisfying
`G.neighborFinset j \ {i} ⊆ G.neighborFinset i \ {j}`. -/
theorem equation4_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℝ} {x : V → ℝ}
    (hx : G.signlessLapMatrix ℝ *ᵥ x = r • x) {i j : V} (hij : G.Adj i j)
    (hsub : G.neighborFinset j \ {i} ⊆ G.neighborFinset i \ {j}) :
    (r - (G.degree i : ℝ) + 1) * (x i - x j) =
      ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j +
        ∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w := by
  rw [adj_eigenvector_diff_identity G hx hij]
  have hempty : (G.neighborFinset j).erase i \ G.neighborFinset i = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro w hw
    rw [Finset.mem_erase] at hw
    have hw' : w ∈ G.neighborFinset j \ {i} :=
      Finset.mem_sdiff.mpr ⟨hw.2, Finset.notMem_singleton.mpr hw.1⟩
    exact (Finset.mem_sdiff.mp (hsub hw')).1
  rw [hempty, Finset.sum_empty, sub_zero]

private lemma lt_of_adj_degree_lt_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} (hx : IsMaxOnePerronVec G x)
    {i j : V} (hij : G.Adj i j) (hdeg : G.degree j < G.degree i)
    (hsub : G.neighborFinset j \ {i} ⊆ G.neighborFinset i \ {j})
    (hq : (G.degree i : ℝ) - 1 < G.signlessLapSpectralRadius) :
    x j < x i := by
  have heq := equation4_identity G hx.mulVec_eq hij hsub
  have hdeg_pos : 0 < (G.degree i : ℝ) - (G.degree j : ℝ) := by
    have : (G.degree j : ℝ) < (G.degree i : ℝ) := by exact_mod_cast hdeg
    linarith
  have hsum_nonneg : 0 ≤ ∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w :=
    Finset.sum_nonneg fun w _ ↦ (hx.pos w).le
  have hrhs_pos : 0 < ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j +
      ∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w :=
    add_pos_of_pos_of_nonneg (mul_pos hdeg_pos (hx.pos j)) hsum_nonneg
  have hcoeff_pos : 0 < G.signlessLapSpectralRadius - (G.degree i : ℝ) + 1 := by linarith
  have hmul_pos : 0 < (G.signlessLapSpectralRadius - (G.degree i : ℝ) + 1) * (x i - x j) := by
    linarith
  have hdiff_pos : 0 < x i - x j := (mul_pos_iff_of_pos_left hcoeff_pos).mp hmul_pos
  linarith

private lemma neighborFinset_sdiff_subset_of_mem_partY1 {n k δ : ℕ}
    (hkδ : k ≤ δ) (hδn : δ + 1 ≤ n)
    {E' : Finset (Sym2 (ExtVert n k δ))}
    {i j : ExtVert n k δ} (hi : i ∈ partY1 n k δ E') :
    (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset j) \ {i} ⊆
      (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset i) \ {j} := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  intro w hw
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
  have hwi : i ≠ w := Ne.symm hw.2
  have hwj : w ≠ j := (G.ne_of_adj ((G.mem_neighborFinset j w).mp hw.1)).symm
  exact Finset.mem_sdiff.mpr
    ⟨(G.mem_neighborFinset i w).mpr (adj_deleteEdges_of_mem_partY1 hkδ hδn hi hwi),
     Finset.notMem_singleton.mpr hwj⟩

private lemma neighborFinset_sdiff_subset_of_mem_partZ1 {n k δ : ℕ}
    (hk : 1 ≤ k) {E' : Finset (Sym2 (ExtVert n k δ))}
    {i j : ExtVert n k δ} (hi : i ∈ partZ1 n k δ E') (hjZ : j ∈ vertZ n k δ) :
    (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset j) \ {i} ⊆
      (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset i) \ {j} := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  intro w hw
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
  have hwYZ : w ∈ vertYZ n k δ :=
    neighborFinset_deleteEdges_subset_vertYZ_of_mem_vertZ hjZ hw.1
  have hwi : i ≠ w := Ne.symm hw.2
  have hwj : w ≠ j := (G.ne_of_adj ((G.mem_neighborFinset j w).mp hw.1)).symm
  exact Finset.mem_sdiff.mpr
    ⟨(G.mem_neighborFinset i w).mpr (adj_deleteEdges_of_mem_partZ1 hk hi hwYZ hwi),
     Finset.notMem_singleton.mpr hwj⟩

private lemma lt_of_mem_validEdgesA2_adj_degree_lt {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ}
    (hij : ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Adj i j)
    (hdeg : ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree j <
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i)
    (hdegi_le : ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i ≤ n)
    (hsub : (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset j) \ {i} ⊆
      (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset i) \ {j}) :
    x j < x i := by
  have hq_n := add_one_lt_signlessLapSpectralRadius_of_inFamilyA2 hk hkδ hn
    (mem_inFamilyA2_deleteEdges hE')
  have hdegi_leR : (((extGraphA n k δ).deleteEdges
      (E' : Set (Sym2 (ExtVert n k δ)))).degree i : ℝ) ≤ n := by
    exact_mod_cast hdegi_le
  exact lt_of_adj_degree_lt_of_subset hx hij hdeg hsub (by linarith)

/-- Any max-one Perron vector `x` of `extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`) satisfies
`x j < x i` whenever `i ∈ partZ1 n k δ E'` and `j ∈ partZ2 n k δ E'`. -/
theorem lemma36_part1 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ} (hi : i ∈ partZ1 n k δ E') (hj : j ∈ partZ2 n k δ E') :
    x j < x i := by
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hij_ne : i ≠ j :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_partZ1_partZ2 (by omega) hδn E') hi (h ▸ hj)
  obtain ⟨_, hdegi⟩ := mem_partZ1_iff.mp hi
  obtain ⟨hjZ, hdegj⟩ := mem_partZ2_iff.mp hj
  exact lt_of_mem_validEdgesA2_adj_degree_lt hk hkδ hn hE' hx
    (adj_deleteEdges_of_mem_partZ1 (by omega) hi (mem_vertYZ_iff.mpr (Or.inr hjZ)) hij_ne)
    (by omega) (by omega) (neighborFinset_sdiff_subset_of_mem_partZ1 (by omega) hi hjZ)

/-- Any max-one Perron vector `x` of `extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`) satisfies
`x j < x i` whenever `i ∈ partY1 n k δ E'` and `j ∈ partY2 n k δ E'`. -/
theorem lemma36_part2 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ} (hi : i ∈ partY1 n k δ E') (hj : j ∈ partY2 n k δ E') :
    x j < x i := by
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hij_ne : i ≠ j :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_partY1_partY2 (by omega) E') hi (h ▸ hj)
  obtain ⟨_, hdegi⟩ := mem_partY1_iff.mp hi
  obtain ⟨_, hdegj⟩ := mem_partY2_iff.mp hj
  exact lt_of_mem_validEdgesA2_adj_degree_lt hk hkδ hn hE' hx
    (adj_deleteEdges_of_mem_partY1 hkδ (by omega) hi hij_ne)
    (by omega) (by omega) (neighborFinset_sdiff_subset_of_mem_partY1 hkδ (by omega) hi)

/-- Any max-one Perron vector `x` of `extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`) satisfies
`x j < x i` whenever `i ∈ partY1 n k δ E'` and `j ∈ partZ1 n k δ E'`. -/
theorem lemma36_part3 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ} (hi : i ∈ partY1 n k δ E') (hj : j ∈ partZ1 n k δ E') :
    x j < x i := by
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  obtain ⟨hiY, hdegi⟩ := mem_partY1_iff.mp hi
  obtain ⟨hjZ, hdegj⟩ := mem_partZ1_iff.mp hj
  have hij_ne : i ≠ j :=
    fun h ↦ Finset.disjoint_left.mp (disjoint_vertY_vertZ n k δ) hiY (h ▸ hjZ)
  exact lt_of_mem_validEdgesA2_adj_degree_lt hk hkδ hn hE' hx
    (adj_deleteEdges_of_mem_partY1 hkδ (by omega) hi hij_ne)
    (by omega) (by omega) (neighborFinset_sdiff_subset_of_mem_partY1 hkδ (by omega) hi)

/-- Combined strict Perron-entry ordering across `(Z₁, Z₂)`, `(Y₁, Y₂)`, and `(Y₁, Z₁)` for
`extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`). -/
theorem lemma36 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x) :
    (∀ i ∈ partZ1 n k δ E', ∀ j ∈ partZ2 n k δ E', x j < x i) ∧
      (∀ i ∈ partY1 n k δ E', ∀ j ∈ partY2 n k δ E', x j < x i) ∧
      (∀ i ∈ partY1 n k δ E', ∀ j ∈ partZ1 n k δ E', x j < x i) :=
  ⟨fun _ hi _ hj ↦ lemma36_part1 hk hkδ hn hE' hx hi hj,
   fun _ hi _ hj ↦ lemma36_part2 hk hkδ hn hE' hx hi hj,
   fun _ hi _ hj ↦ lemma36_part3 hk hkδ hn hE' hx hi hj⟩

private lemma eq_of_adj_degree_eq_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} (hx : IsMaxOnePerronVec G x)
    {i j : V} (hij : G.Adj i j) (hdeg : G.degree i = G.degree j)
    (hsub_ji : G.neighborFinset j \ {i} ⊆ G.neighborFinset i \ {j})
    (hsub_ij : G.neighborFinset i \ {j} ⊆ G.neighborFinset j \ {i})
    (hq : (G.degree i : ℝ) - 1 < G.signlessLapSpectralRadius) :
    x i = x j := by
  have hempty : (G.neighborFinset i).erase j \ G.neighborFinset j = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro w hw
    rw [Finset.mem_erase] at hw
    have hw' : w ∈ G.neighborFinset i \ {j} :=
      Finset.mem_sdiff.mpr ⟨hw.2, Finset.notMem_singleton.mpr hw.1⟩
    exact (Finset.mem_sdiff.mp (hsub_ij hw')).1
  have heq := equation4_identity G hx.mulVec_eq hij hsub_ji
  rw [hdeg, sub_self, zero_mul, zero_add, hempty, Finset.sum_empty] at heq
  have hpos : 0 < G.signlessLapSpectralRadius - (G.degree j : ℝ) + 1 := by
    rw [← hdeg]; linarith
  rcases mul_eq_zero.mp heq with h0 | h0
  · linarith
  · linarith

/-- Any max-one Perron vector `x` of `extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`) is
constant on `partZ1 n k δ E'`. -/
theorem eq_on_partZ1_of_perron {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ} (hi : i ∈ partZ1 n k δ E') (hj : j ∈ partZ1 n k δ E') :
    x i = x j := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
    obtain ⟨hiZ, hdegi⟩ := mem_partZ1_iff.mp hi
    obtain ⟨hjZ, hdegj⟩ := mem_partZ1_iff.mp hj
    have hq_n := add_one_lt_signlessLapSpectralRadius_of_inFamilyA2 hk hkδ hn
      (mem_inFamilyA2_deleteEdges hE')
    have hle : (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).degree i : ℝ) ≤ n := by
      have : ((extGraphA n k δ).deleteEdges (E' : Set _)).degree i ≤ n := by omega
      exact_mod_cast this
    exact eq_of_adj_degree_eq_of_subset hx
      (adj_deleteEdges_of_mem_partZ1 (by omega) hi (mem_vertYZ_iff.mpr (Or.inr hjZ)) hij)
      (hdegi.trans hdegj.symm)
      (neighborFinset_sdiff_subset_of_mem_partZ1 (by omega) hi hjZ)
      (neighborFinset_sdiff_subset_of_mem_partZ1 (by omega) hj hiZ)
      (by linarith)

/-- Any max-one Perron vector `x` of `extGraphA n k δ - E'` (`E' ∈ validEdgesA2 n k δ`) is
constant on `partY1 n k δ E'`. -/
theorem eq_on_partY1_of_perron {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ)
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i j : ExtVert n k δ} (hi : i ∈ partY1 n k δ E') (hj : j ∈ partY1 n k δ E') :
    x i = x j := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
    obtain ⟨_, hdegi⟩ := mem_partY1_iff.mp hi
    obtain ⟨_, hdegj⟩ := mem_partY1_iff.mp hj
    have hq_n := add_one_lt_signlessLapSpectralRadius_of_inFamilyA2 hk hkδ hn
      (mem_inFamilyA2_deleteEdges hE')
    have hle : (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).degree i : ℝ) ≤ n := by
      have : ((extGraphA n k δ).deleteEdges (E' : Set _)).degree i ≤ n := by omega
      exact_mod_cast this
    exact eq_of_adj_degree_eq_of_subset hx
      (adj_deleteEdges_of_mem_partY1 hkδ (by omega) hi hij)
      (hdegi.trans hdegj.symm)
      (neighborFinset_sdiff_subset_of_mem_partY1 hkδ (by omega) hi)
      (neighborFinset_sdiff_subset_of_mem_partY1 hkδ (by omega) hj)
      (by linarith)

/-- When `partY1 n k δ E' = ∅` for an extremal deletion set `E'` satisfying
`IsMaximalInA2 n k δ E'`, any max-one Perron vector `x` attains `x i = 1` at every vertex
`i ∈ partZ1 n k δ E'`. -/
theorem eq_one_of_mem_partZ1_of_partY1_eq_empty {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hMax : IsMaximalInA2 n k δ E')
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    (hY1 : partY1 n k δ E' = ∅)
    {i : ExtVert n k δ} (hi : i ∈ partZ1 n k δ E') :
    x i = 1 := by
  have hE' := hMax.mem_validEdgesA2
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  obtain ⟨m, hm1⟩ := hx.exists_eq_one
  have hm_univ : m ∈ vertY n k δ ∪ vertX n k δ ∪ vertZ n k δ := by
    rw [vertY_union_vertX_union_vertZ]; exact Finset.mem_univ m
  simp only [Finset.mem_union] at hm_univ
  rcases hm_univ with (hmY | hmX) | hmZ
  · rw [← partY1_union_partY2 hkδ (by omega) (by omega) E', hY1, Finset.empty_union] at hmY
    have hlt := lemma34 hk hkδ hn hMax hx hi hmY
    linarith [hx.le_one i]
  · have hlt := lt_one_of_mem_vertX hk hkδ hn hE' hx hmX
    linarith
  · rw [← partZ1_union_partZ2 (by omega) hδn E', Finset.mem_union] at hmZ
    rcases hmZ with hmZ1 | hmZ2
    · rw [eq_on_partZ1_of_perron hk hkδ hn hE' hx hi hmZ1, hm1]
    · have hlt := lemma36_part1 hk hkδ hn hE' hx hi hmZ2
      linarith [hx.le_one i]

/-- For an extremal deletion set `E'` satisfying `IsMaximalInA2 n k δ E'`, any max-one Perron
vector `x` attains `x i = 1` at every vertex `i ∈ partY1 n k δ E'`. -/
theorem eq_one_of_mem_partY1 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hMax : IsMaximalInA2 n k δ E')
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {i : ExtVert n k δ} (hi : i ∈ partY1 n k δ E') :
    x i = 1 := by
  have hE' := hMax.mem_validEdgesA2
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  obtain ⟨m, hm1⟩ := hx.exists_eq_one
  have hm_univ : m ∈ vertY n k δ ∪ vertX n k δ ∪ vertZ n k δ := by
    rw [vertY_union_vertX_union_vertZ]; exact Finset.mem_univ m
  simp only [Finset.mem_union] at hm_univ
  rcases hm_univ with (hmY | hmX) | hmZ
  · rw [← partY1_union_partY2 hkδ (by omega) (by omega) E', Finset.mem_union] at hmY
    rcases hmY with hmY1 | hmY2
    · rw [eq_on_partY1_of_perron hk hkδ hn hE' hx hi hmY1, hm1]
    · have hlt := lemma36_part2 hk hkδ hn hE' hx hi hmY2
      linarith [hx.le_one i]
  · have hlt := lt_one_of_mem_vertX hk hkδ hn hE' hx hmX
    linarith
  · rw [← partZ1_union_partZ2 (by omega) hδn E', Finset.mem_union] at hmZ
    rcases hmZ with hmZ1 | hmZ2
    · have hlt := lemma36_part3 hk hkδ hn hE' hx hi hmZ1
      linarith [hx.le_one i]
    · have hcard : E'.card ≤ delThreshold k δ + 1 := by
        rw [(mem_validEdgesA2_iff.mp hE').2]
      obtain ⟨z₁, hz₁⟩ := partZ1_nonempty hk hkδ hn hcard
      have hlt1 := lemma36_part1 hk hkδ hn hE' hx hz₁ hmZ2
      have hlt2 := lemma36_part3 hk hkδ hn hE' hx hi hz₁
      linarith [hx.le_one i]

end DominanceAndMaxAttainment

end Papers.arxiv_2109_07656
