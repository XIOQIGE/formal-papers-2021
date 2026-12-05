module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import Papers.arxiv_2107_14421.Preliminaries
public import Papers.arxiv_2107_14421.LexiProductExample
import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Counterexamples and Source Discrepancy Witnesses

This module formalizes concrete counterexamples and quantitative witnesses documenting minor
statement discrepancies in Yueheng Zhang's "On the principal eigenvector of a graph"
(`arXiv:2107.14421v1`), all verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Lexicographic product family (`2 * π^2` vs `4 * π^2`, and `r = 3`)**:
   - `lexCycleEmpty_three_two_erratum`: `lexCycleEmpty 3 2` is connected and `4`-regular on `6`
     vertices with `diam = 2 ≠ 3 / 2` and algebraic connectivity `4 ≠ 6` (explaining why `4 ≤ r`
     is required).
   - `lexCycleEmpty_not_tendsto_two_pi_sq`: for `0 < t < 1`, the scaled algebraic connectivity of
     Zhang's `C_r ∘ K̄_s` sequence stays asymptotically above `3 * π^2` (converging to `4 * π^2`)
     and does not converge to `2 * π^2`.
2. **Coverage gaps in `Ring_{r, d}`**:
   - `zhangRing_card_eq`: exact vertex-count identity `(2 * r + 1) * (d - 1) + 2 * (d + 1) + 2 =
     (2 * r + 3) * (d - 1) + 6` for `1 ≤ d`.
   - `zhangRing_d_two_lacks_four_vertices`: `Fin 3` cannot accommodate four distinct vertices.
   - `zhangRing_d_three_not_odd_quotient`: at `d = 3`, `n / (d - 1)` is always even.
   - `zhangRing_d_five_not_dvd`: at `d = 5`, `(d - 1)` never divides `n`.
3. **Zero-th Chebyshev monotonicity**:
   - `chebyshev_zero_not_strictMonoOn_Ioi_one`: neither `T_0` nor `U_0` is strictly increasing on
     `(1, ∞)`.
4. **Characteristic polynomial sign factor for odd vertex counts**:
   - `completeGraph_fin_three_charpoly_sign_mismatch`: on `K₃` (`3` vertices, `2`-regular),
     `(K₃.adjMatrix ℝ).charpoly.eval 0 = -2` whereas `(K₃.lapMatrix ℝ).charpoly.eval (2 - 0) = 2`.
5. **Positive-degree requirement for expander connectivity**:
   - `bot_fin_two_isEpsilonExpander_not_connected`: `(⊥ : SimpleGraph (Fin 2))` satisfies
     `IsEpsilonExpander (⊥ : SimpleGraph (Fin 2)) 0 (1 / 2)` while being disconnected.
-/

public section

namespace Papers.arxiv_2107_14421

open scoped Matrix Polynomial

/-! ### 1. Lexicographic Product Discrepancy (`C_3 ∘ K̄_2` and `4 * π^2` Asymptotics) -/

section LexiProductDiscrepancies

private lemma lexCycleEmpty_three_two_diam :
    (lexCycleEmpty 3 2).diam = 2 := by
  let G := lexCycleEmpty 3 2
  have hUpper : G.ediam ≤ 2 := by
    refine SimpleGraph.ediam_le_of_edist_le fun ⟨a, u⟩ ⟨b, v⟩ ↦ ?_
    by_cases hab : a = b
    · subst hab
      by_cases huv : u = v
      · subst huv; simp
      · have hadjC : (SimpleGraph.cycleGraph 3).Adj a (a + 1) := by
          rw [SimpleGraph.cycleGraph_adj]
          right
          exact add_sub_cancel_left a 1
        have h1 : G.Adj (a, u) (a + 1, u) := lexCycleEmpty_adj.mpr hadjC
        have h2 : G.Adj (a + 1, u) (a, v) := lexCycleEmpty_adj.mpr hadjC.symm
        have hw : (SimpleGraph.Walk.cons h1 h2.toWalk).length = 2 := rfl
        exact (SimpleGraph.edist_le _).trans (by rw [hw]; norm_num)
    · have hadjC : (SimpleGraph.cycleGraph 3).Adj a b := by
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
      have hadjG : G.Adj (a, u) (b, v) := lexCycleEmpty_adj.mpr hadjC
      exact (SimpleGraph.edist_le hadjG.toWalk).trans (by norm_num)
  have hwalk_len : ∀ {u v : Fin 3 × Fin 2} (w : G.Walk u v),
      u ≠ v → ¬ G.Adj u v → 2 ≤ w.length := by
    intro u v w hne hnadj
    cases w with
    | nil => exact False.elim (hne rfl)
    | @cons _ b _ h q =>
      cases q with
      | nil => exact False.elim (hnadj h)
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons]
        omega
  have hLower : (2 : ℕ∞) ≤ G.ediam := by
    let p₀ : Fin 3 × Fin 2 := (0, 0)
    let p₁ : Fin 3 × Fin 2 := (0, 1)
    have hne : p₀ ≠ p₁ := by decide
    have hnadj : ¬ G.Adj p₀ p₁ := by
      simp [G, p₀, p₁]
    have hed : (2 : ℕ∞) ≤ G.edist p₀ p₁ := by
      rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨w, rfl⟩
      exact Nat.cast_le.mpr (hwalk_len w hne hnadj)
    exact hed.trans SimpleGraph.edist_le_ediam
  have hediam : G.ediam = 2 := le_antisymm hUpper hLower
  change G.diam = 2
  rw [SimpleGraph.diam, hediam]
  rfl

private lemma cos_two_pi_div_three_eq :
    Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_four_pi_div_three_eq :
    Real.cos (2 * Real.pi * (2 : ℕ) / 3) = -(1 / 2) := by
  have harg : 2 * Real.pi * (2 : ℕ) / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by
    push_cast; ring
  rw [harg, Real.cos_two_pi_sub, cos_two_pi_div_three_eq]

private lemma lexCycleEmpty_three_two_algConn :
    (lexCycleEmpty 3 2).algebraicConnectivity = 4 := by
  let G := lexCycleEmpty 3 2
  have hreg : G.IsRegularOfDegree 4 := by
    simpa only [show 2 * 2 = 4 from rfl] using
      isRegularOfDegree_lexCycleEmpty (r := 3) (s := 2) (by decide) (by decide)
  have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := card_lexCycleEmpty 3 2
  let i0 : Fin (Fintype.card (Fin 3 × Fin 2)) := ⟨0, by rw [hcard]; decide⟩
  let i1 : Fin (Fintype.card (Fin 3 × Fin 2)) := ⟨1, by rw [hcard]; decide⟩
  let rs : Multiset ℝ := ([4, 0, 0, 0, -2, -2] : List ℝ)
  have hpoly : (G.adjMatrix ℝ).charpoly =
      (rs.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [charpoly_adjMatrix_lexCycleEmpty (by decide : 3 ≤ 3) (by decide : 1 ≤ 2),
      Fin.prod_univ_three]
    push_cast
    have hc0 : 2 * (2 : ℝ) * Real.cos (2 * Real.pi * ((0 : Fin 3) : ℝ) / 3) = 4 := by
      simp; norm_num
    have hc1 : 2 * (2 : ℝ) * Real.cos (2 * Real.pi * ((1 : Fin 3) : ℝ) / 3) = -2 := by
      have h1 : (2 : ℝ) * Real.pi * ((1 : Fin 3) : ℝ) / 3 = 2 * Real.pi / 3 := by
        simp
      rw [h1, cos_two_pi_div_three_eq]; norm_num
    have hc2 : 2 * (2 : ℝ) * Real.cos (2 * Real.pi * ((2 : Fin 3) : ℝ) / 3) = -2 := by
      have h2 : (2 : ℝ) * Real.pi * ((2 : Fin 3) : ℝ) / 3 = 2 * Real.pi * (2 : ℕ) / 3 := by
        simp
      rw [h2, cos_four_pi_div_three_eq]; norm_num
    rw [hc0, hc1, hc2]
    dsimp [rs]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    norm_num
    ring
  have hG_roots : Multiset.map G.adjEigenvalues Finset.univ.val = rs := by
    rw [← G.roots_charpoly_adjMatrix_real, hpoly, Polynomial.roots_multiset_prod_X_sub_C]
  have h0_eq : G.adjEigenvalues i0 = 4 := by
    refine le_antisymm ?_ ?_
    · have hmem : G.adjEigenvalues i0 ∈ rs :=
        hG_roots ▸ Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i0))
      dsimp [rs] at hmem
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h <;> rw [h] <;> norm_num
    · have h4 : (4 : ℝ) ∈ Multiset.map G.adjEigenvalues Finset.univ.val := by
        rw [hG_roots]; simp [rs]
      obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp h4
      exact hk ▸ G.adjEigenvalues_antitone (Fin.zero_le k)
  have hU_erase : (Finset.univ : Finset (Fin (Fintype.card (Fin 3 × Fin 2)))).val =
      i0 ::ₘ (Finset.univ.erase i0).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase i0 Finset.univ),
      Finset.insert_erase (Finset.mem_univ i0)]
  let rs' : Multiset ℝ := ([0, 0, 0, -2, -2] : List ℝ)
  have hrest_eq : (Finset.univ.erase i0).val.map G.adjEigenvalues = rs' := by
    have hsplit := hG_roots
    rw [hU_erase, Multiset.map_cons, h0_eq] at hsplit
    have hrs : rs = 4 ::ₘ rs' := rfl
    rw [hrs] at hsplit
    exact add_left_cancel (by simpa only [← Multiset.singleton_add] using hsplit)
  have hi1_mem : i1 ∈ (Finset.univ.erase i0).val := Finset.mem_val.mpr
    (Finset.mem_erase.mpr ⟨fun h ↦ by simpa [i1, i0] using congrArg Fin.val h, Finset.mem_univ _⟩)
  have hi1_eq : G.adjEigenvalues i1 = 0 := by
    refine le_antisymm ?_ ?_
    · have hmem : G.adjEigenvalues i1 ∈ rs' :=
        hrest_eq ▸ Multiset.mem_map_of_mem _ hi1_mem
      dsimp [rs'] at hmem
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h <;> rw [h] <;> norm_num
    · have h0mem : (0 : ℝ) ∈ (Finset.univ.erase i0).val.map G.adjEigenvalues := by
        rw [hrest_eq]; simp [rs']
      obtain ⟨k, hk_mem, hk_eq⟩ := Multiset.mem_map.mp h0mem
      have hk_ne : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_val.mp hk_mem)).1
      have hi1_le_k : i1 ≤ k := by
        change 1 ≤ k.val
        have hk0 : k.val ≠ 0 := fun h ↦ hk_ne (Fin.ext h)
        omega
      exact hk_eq.symm.trans_le (G.adjEigenvalues_antitone hi1_le_k)
  have : Nontrivial (Fin 3 × Fin 2) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  rw [IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue hreg]
  have heig : G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ = G.adjEigenvalues i1 := rfl
  rw [heig, hi1_eq]
  norm_num

/-- Discrepancy 1a witness: `lexCycleEmpty 3 2` is connected and `4`-regular on `6` vertices with
diameter `2 ≠ 3 / 2` and algebraic connectivity `4`, whereas the general `4 ≤ r` formula
`2 * s * (1 - cos (2π / r))` evaluates to `6`. -/
theorem lexCycleEmpty_three_two_erratum :
    Fintype.card (Fin 3 × Fin 2) = 6 ∧
      (lexCycleEmpty 3 2).Connected ∧
      (lexCycleEmpty 3 2).IsRegularOfDegree 4 ∧
      (lexCycleEmpty 3 2).diam = 2 ∧
      (lexCycleEmpty 3 2).diam ≠ 3 / 2 ∧
      (lexCycleEmpty 3 2).algebraicConnectivity = 4 ∧
      2 * (2 : ℝ) * (1 - Real.cos (2 * Real.pi / 3)) = 6 := by
  refine ⟨card_lexCycleEmpty 3 2,
    connected_lexCycleEmpty (by decide) (by decide),
    by simpa only [show 2 * 2 = 4 from rfl] using
      isRegularOfDegree_lexCycleEmpty (r := 3) (s := 2) (by decide) (by decide),
    lexCycleEmpty_three_two_diam,
    by rw [lexCycleEmpty_three_two_diam]; decide,
    lexCycleEmpty_three_two_algConn,
    ?_⟩
  rw [cos_two_pi_div_three_eq]
  norm_num

/-- Discrepancy 1b witness: for any `0 < t < 1`, Zhang's `C_r ∘ K̄_s` family with
`r k = 2 * (k + 2)` and `s k = ⌈(r k) ^ ((2 + t) / (1 - t))⌉` satisfies
`3 * π^2 * (r k * s k)^t < a(C_r ∘ K̄_s)` cofinally, and `a(C_r ∘ K̄_s) / (r k * s k)^t` does not
converge to `2 * π^2` (since its limit is `4 * π^2`). -/
theorem lexCycleEmpty_not_tendsto_two_pi_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let r : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let s : ℕ → ℕ := fun k ↦ Nat.ceil ((r k : ℝ) ^ ((2 + t) / (1 - t)))
    (∀ N : ℕ, ∃ k ≥ N,
      3 * Real.pi ^ 2 * ((r k * s k : ℕ) : ℝ) ^ t <
        (lexCycleEmpty (r k) (s k)).algebraicConnectivity) ∧
    ¬ Filter.Tendsto
      (fun k ↦ (lexCycleEmpty (r k) (s k)).algebraicConnectivity / ((r k * s k : ℕ) : ℝ) ^ t)
      Filter.atTop (nhds (2 * Real.pi ^ 2)) := by
  intro r s
  obtain ⟨C₁, C₂, _, hC₂_pos, _, _, htend, _, _, hgap⟩ :=
    exists_lexCycleEmpty_family_of_t ht0 ht1
  simp only [card_lexCycleEmpty] at htend hgap
  let f : ℕ → ℝ := fun k ↦
    (lexCycleEmpty (r k) (s k)).algebraicConnectivity / ((r k * s k : ℕ) : ℝ) ^ t
  have hn_pos : ∀ k, (0 : ℝ) < (r k * s k : ℕ) := fun k ↦ by
    have hr_pos : 0 < r k := by dsimp [r]; omega
    have hs_pos : 0 < s k :=
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hr_pos) _)
    exact_mod_cast Nat.mul_pos hr_pos hs_pos
  have hnt_pos : ∀ k, (0 : ℝ) < ((r k * s k : ℕ) : ℝ) ^ t := fun k ↦
    Real.rpow_pos_of_pos (hn_pos k) t
  have hdiff_le : ∀ k,
      |f k - 4 * Real.pi ^ 2| ≤ C₂ * ((r k * s k : ℕ) : ℝ) ^ ((2 * t - 2) / 3) := fun k ↦ by
    have hg := hgap k
    have hpos := hnt_pos k
    have hid :
        f k - 4 * Real.pi ^ 2 =
          ((lexCycleEmpty (r k) (s k)).algebraicConnectivity -
            4 * Real.pi ^ 2 * ((r k * s k : ℕ) : ℝ) ^ t) /
            ((r k * s k : ℕ) : ℝ) ^ t := by
      dsimp [f]
      field_simp [hpos.ne']
    rw [hid, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |(lexCycleEmpty (r k) (s k)).algebraicConnectivity -
            4 * Real.pi ^ 2 * ((r k * s k : ℕ) : ℝ) ^ t|
        ≤ C₂ * ((r k * s k : ℕ) : ℝ) ^ t * ((r k * s k : ℕ) : ℝ) ^ ((2 * t - 2) / 3) := hg
      _ = C₂ * ((r k * s k : ℕ) : ℝ) ^ ((2 * t - 2) / 3) * ((r k * s k : ℕ) : ℝ) ^ t := by
          ring
  have hexp_pos : 0 < (2 - 2 * t) / 3 := by linarith
  have htend_n : Filter.Tendsto (fun k ↦ ((r k * s k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp htend
  have htend_rpow :
      Filter.Tendsto (fun k ↦ ((r k * s k : ℕ) : ℝ) ^ ((2 * t - 2) / 3))
        Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun k ↦ ((r k * s k : ℕ) : ℝ) ^ (-((2 - 2 * t) / 3)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp htend_n
    simpa only [show -((2 - 2 * t) / 3) = (2 * t - 2) / 3 by ring] using hneg
  have htend_bound :
      Filter.Tendsto (fun k ↦ C₂ * ((r k * s k : ℕ) : ℝ) ^ ((2 * t - 2) / 3))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using htend_rpow.const_mul C₂
  have hlim : Filter.Tendsto f Filter.atTop (nhds (4 * Real.pi ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using hdiff_le k) htend_bound
  refine ⟨?_, ?_⟩
  · have hlt : 3 * Real.pi ^ 2 < 4 * Real.pi ^ 2 := by nlinarith [sq_pos_of_pos Real.pi_pos]
    have hev : ∀ᶠ k in Filter.atTop, 3 * Real.pi ^ 2 < f k :=
      hlim.eventually (Ioi_mem_nhds hlt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    intro N
    refine ⟨max N K, le_max_left _ _, ?_⟩
    have hfk := hK (max N K) (le_max_right _ _)
    exact (lt_div_iff₀ (hnt_pos (max N K))).mp hfk
  · intro hlim2
    have heq := tendsto_nhds_unique hlim hlim2
    have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith

end LexiProductDiscrepancies

/-! ### 2. `Ring_{r, d}` Construction Coverage Gaps -/

section RingCoverageGaps

/-- Vertex count identity for Zhang's `Ring_{r, d}` construction when `1 ≤ d`. -/
theorem zhangRing_card_eq (r d : ℕ) (hd : 1 ≤ d) :
    (2 * r + 1) * (d - 1) + 2 * (d + 1) + 2 = (2 * r + 3) * (d - 1) + 6 := by
  rcases d with _ | d
  · omega
  · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    ring

/-- At `d = 2`, the `3`-vertex clique `Fin (2 + 1)` cannot hold four distinct vertices
`{3, 4, u₁, u₂}`. -/
theorem zhangRing_d_two_lacks_four_vertices :
    ¬ ∃ a b c e : Fin (2 + 1),
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e := by
  rintro ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have he := e.isLt
  simp only [ne_eq, Fin.ext_iff] at hab hac hae hbc hbe hce
  omega

/-- At `d = 3`, Zhang's `Ring_{r, 3}` construction always has an even quotient `n / (d - 1)`. -/
theorem zhangRing_d_three_not_odd_quotient (r : ℕ) :
    let n := (2 * r + 1) * (3 - 1) + 2 * (3 + 1) + 2
    ¬ Odd (n / (3 - 1)) := by
  intro n
  refine Nat.not_odd_iff_even.mpr ⟨r + 3, ?_⟩
  dsimp [n]
  omega

/-- At `d = 5`, `d - 1 = 4` never divides the vertex count `n` of `Ring_{r, 5}`. -/
theorem zhangRing_d_five_not_dvd (r : ℕ) :
    let n := (2 * r + 1) * (5 - 1) + 2 * (5 + 1) + 2
    ¬ ((5 - 1) ∣ n) := by
  intro n
  rintro ⟨k, hk⟩
  dsimp [n] at hk
  omega

end RingCoverageGaps

/-! ### 3. Zero-th Chebyshev Polynomial Monotonicity -/

section ChebyshevZero

/-- Discrepancy 3 witness: neither `T_0` nor `U_0` is strictly increasing on `(1, ∞)`. -/
theorem chebyshev_zero_not_strictMonoOn_Ioi_one :
    ¬ StrictMonoOn (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (0 : ℤ)).eval x) (Set.Ioi 1) ∧
      ¬ StrictMonoOn (fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval x) (Set.Ioi 1) := by
  have h2 : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  have h3 : (3 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  have hlt : (2 : ℝ) < 3 := by norm_num
  refine ⟨fun hT ↦ ?_, fun hU ↦ ?_⟩
  · have h := hT h2 h3 hlt
    simp at h
  · have h := hU h2 h3 hlt
    simp at h

end ChebyshevZero

/-! ### 4. Characteristic Polynomial Sign Factor for Odd Vertex Counts -/

section CharpolySignMismatch

/-- Discrepancy 4 witness: for `K₃ := (⊤ : SimpleGraph (Fin 3))` (`2`-regular on `3` vertices),
evaluating `(K₃.adjMatrix ℝ).charpoly` at `0` gives `-2` while evaluating
`(K₃.lapMatrix ℝ).charpoly` at `2 - 0` gives `2` (differing by `(-1) ^ 3 = -1`). -/
theorem completeGraph_fin_three_charpoly_sign_mismatch :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    K₃.IsRegularOfDegree 2 ∧
      (K₃.adjMatrix ℝ).charpoly.eval 0 = -2 ∧
      (K₃.lapMatrix ℝ).charpoly.eval (2 - 0) = 2 ∧
      (K₃.adjMatrix ℝ).charpoly.eval 0 ≠ (K₃.lapMatrix ℝ).charpoly.eval (2 - 0) := by
  intro K₃
  have hreg : K₃.IsRegularOfDegree 2 := by
    intro v
    simp [K₃]
  have hadj : (K₃.adjMatrix ℝ).charpoly.eval 0 = -2 := by
    rw [Matrix.eval_charpoly]
    simp [K₃, Matrix.det_fin_three]
    norm_num
  have hlap : (K₃.lapMatrix ℝ).charpoly.eval (2 - 0) = 2 := by
    have hsub := IsRegularOfDegree.eval_charpoly_lapMatrix_sub hreg 0
    norm_num at hsub
    rw [sub_zero, hsub, hadj]
    norm_num
  refine ⟨hreg, hadj, hlap, ?_⟩
  rw [hadj, hlap]
  norm_num

end CharpolySignMismatch

/-! ### 5. Zero-Degree Expander Connectivity Witness -/

section ZeroDegreeExpander

/-- Discrepancy 5 witness: `(⊥ : SimpleGraph (Fin 2))` is `0`-regular on `2` vertices with
algebraic connectivity `0 ≥ (1 / 2) * 0`, so it satisfies `IsEpsilonExpander _ 0 (1 / 2)` while
being disconnected. -/
theorem bot_fin_two_isEpsilonExpander_not_connected :
    IsEpsilonExpander (⊥ : SimpleGraph (Fin 2)) 0 (1 / 2) ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).Connected := by
  refine ⟨?_, fun hconn ↦ ?_⟩
  · rw [isEpsilonExpander_iff]
    refine ⟨by norm_num, by norm_num, fun v ↦ by simp, ?_⟩
    simpa only [Nat.cast_zero, mul_zero] using
      SimpleGraph.algebraicConnectivity_nonneg (⊥ : SimpleGraph (Fin 2))
  · obtain ⟨w⟩ := hconn 0 1
    cases w with
    | cons hadj _ => simp at hadj

end ZeroDegreeExpander

end Papers.arxiv_2107_14421
