module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.SSPD

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound Refuting the Uniform-in-`ε` SSPD Edge-Count Claim

This module proves unconditionally under standard Lean axioms that on `n` equally spaced points
`{0, …, n - 1}`, every `s`-SSPD and Algorithm 2 (`k = 1`) must have weight and edge count
`Ω(n · min(n, s))`, formally refuting the prose statement (`main.tex` line 833) that the
`O(k n (lg n)²)` edge bound is independent of `ε`.
-/

public section

namespace Papers.arxiv_2103_05931

section UniformEpsCounterexample

/-- On `n` equally spaced integer points `f i = i.val : Fin n → ℝ`, any `s`-SSPD must cover every
close pair `(i, j)` (`i < j` and `j - i < s / 2`) with a pair `(A, B)` whose smaller-radius side
`A` is a singleton (`A.card = 1`). Consequently, for `k = 1`, Algorithm 2 emits a direct edge for
every close pair, so BOTH `sspdWeight 𝒮` and `|E(includeEdgesUsingSSPD 1 w' 𝒮)|` are at least
the number of close pairs `{(i, j) | i < j ∧ (j - i : ℝ) < s / 2}`. -/
theorem sspd_uniform_eps_lower_bound (n : ℕ) {s : ℝ} (hs : 0 < s) (w' : Fin n → ℝ)
    (𝒮 : List (Finset (Fin n) × Finset (Fin n)))
    (hS : IsSSPD (fun i : Fin n ↦ (i.val : ℝ)) Finset.univ s 𝒮)
    [Fintype (includeEdgesUsingSSPD 1 w' 𝒮).edgeSet] :
    let closePairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun ij : Fin n × Fin n ↦ ij.1.val < ij.2.val ∧ ((ij.2.val - ij.1.val : ℕ) : ℝ) < s / 2)
    closePairs.card ≤ (includeEdgesUsingSSPD 1 w' 𝒮).edgeFinset.card ∧
      closePairs.card ≤ 2 * sspdWeight 𝒮 := by
  classical
  intro closePairs
  have hclose_adj : ∀ ij ∈ closePairs,
      (includeEdgesUsingSSPD 1 w' 𝒮).Adj ij.1 ij.2 := by
    intro ⟨i, j⟩ hij
    obtain ⟨_, hlt, hgap⟩ := Finset.mem_filter.mp hij
    have hne : i ≠ j := fun h ↦ lt_irrefl i.val (h ▸ hlt)
    obtain ⟨pair, hmem, hcov⟩ := hS.covers i (Finset.mem_univ i) j (Finset.mem_univ j) hne
    have hrad_lt : realRadius (fun x : Fin n ↦ (x.val : ℝ)) pair.1 < 1 / 2 := by
      have hdist : realIntervalDist (fun x : Fin n ↦ (x.val : ℝ)) pair.1 pair.2 ≤
          |(i.val : ℝ) - (j.val : ℝ)| := by
        rcases hcov with ⟨hi, hj⟩ | ⟨hj, hi⟩
        · exact realIntervalDist_le_abs_sub hi hj
        · rw [abs_sub_comm]; exact realIntervalDist_le_abs_sub hj hi
      have habs : |(i.val : ℝ) - (j.val : ℝ)| = ((j.val - i.val : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((j.val - i.val : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
        rw [abs_sub_comm, ← Nat.cast_sub hlt.le, abs_of_pos hpos]
      have hsep := hS.semi_sep pair hmem
      nlinarith
    have hcard1 : pair.1.card < 2 := by
      by_contra hge2
      push Not at hge2
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < pair.1.card)
      have hdiff1 : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
        have hne_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with h1 | h2
        · have : (1 : ℕ) ≤ b.val - a.val := by omega
          have hcast : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
            rw [← Nat.cast_sub h1.le]; exact_mod_cast this
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : (1 : ℕ) ≤ a.val - b.val := by omega
          have hcast : (1 : ℝ) ≤ (a.val : ℝ) - (b.val : ℝ) := by
            rw [← Nat.cast_sub h2.le]; exact_mod_cast this
          rw [abs_of_nonneg (by linarith)]; linarith
      have h2r := abs_sub_le_two_mul_realRadius (f := fun x : Fin n ↦ (x.val : ℝ)) ha hb
      linarith
    have hle := pairEdgesSSPD_le_includeEdgesUsingSSPD (k := 1) (w' := w') hmem
    apply hle
    rw [pairEdgesSSPD_of_lt hcard1, SimpleGraph.fromRel_adj]
    exact ⟨hne, hcov⟩
  have hinj : Set.InjOn (fun ij : Fin n × Fin n ↦ s(ij.1, ij.2))
      (closePairs : Set (Fin n × Fin n)) := by
    intro a ha b hb heq
    have ha_lt := (Finset.mem_filter.mp ha).2.1
    have hb_lt := (Finset.mem_filter.mp hb).2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at ha_lt; omega
  have hsub : closePairs.image (fun ij : Fin n × Fin n ↦ s(ij.1, ij.2)) ⊆
      (includeEdgesUsingSSPD 1 w' 𝒮).edgeFinset := by
    intro e he
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hclose_adj ij hij
  have hedge : closePairs.card ≤ (includeEdgesUsingSSPD 1 w' 𝒮).edgeFinset.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hwt := card_edgeFinset_includeEdgesUsingSSPD_le 1 w' 𝒮
  exact ⟨hedge, hedge.trans hwt⟩

private lemma cube_lt_two_pow {t : ℕ} (ht : 10 ≤ t) : t ^ 3 < 2 ^ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h1 : (10 + d) ^ 3 < 2 ^ (10 + d) := ih (by omega)
    have h2 : (10 + (d + 1)) ^ 3 ≤ 2 * (10 + d) ^ 3 := by
      have hsq : 3 * (10 + d) ^ 2 + 3 * (10 + d) + 1 ≤ (10 + d) ^ 3 := by nlinarith
      nlinarith
    have h3 : 2 ^ (10 + (d + 1)) = 2 * 2 ^ (10 + d) := by
      rw [show 10 + (d + 1) = (10 + d) + 1 by omega, pow_succ]; ring
    omega

private lemma counterexample_poly_lt_two_pow {C r : ℕ} (hr6 : 6 ≤ r) (hr8 : 8 * C + 8 ≤ r) :
    2 * C * (r + 1) ^ 2 + 1 < 2 ^ r := by
  by_cases hC0 : C = 0
  · subst hC0
    have h64 : 2 ^ 6 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 0 < 2) hr6
    omega
  · have hr10 : 10 ≤ r := by omega
    have hcube : r ^ 3 < 2 ^ r := cube_lt_two_pow hr10
    have h2 : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
    have h3 : 2 * C * (r + 1) ^ 2 ≤ 4 * C * r ^ 2 := by nlinarith
    have h4 : 4 * C * r ^ 2 + 1 ≤ r ^ 3 := by nlinarith
    omega

private lemma strict_card_of_poly_lt {C r n u : ℕ} (hbound : 2 * C * (r + 1) ^ 2 + 1 < n)
    (hcard : 2 * u + n = n * n) (hn : 0 < n) :
    C * 1 * n * (r + 1) ^ 2 < u := by
  have hmul : (2 * C * (r + 1) ^ 2 + 1) * n < n * n :=
    Nat.mul_lt_mul_of_pos_right hbound hn
  nlinarith

/-- **Formal refutation of the uniform-in-`ε` size claim (`main.tex` line 833)**:
for EVERY constant `C : ℕ`, there exist `ε ∈ (0, 1]` and `n ≥ 2` such that for ANY `(4 / ε)`-SSPD
`𝒮` of `{0, …, n - 1}` and ANY weights `w'`, Algorithm 2 with `k = 1` produces STRICTLY MORE than
`C * 1 * n * (Nat.log 2 n + 1) ^ 2` edges. Hence the `O(k n (lg n)²)` edge bound holds only for
fixed `ε > 0`, with explicit dependence `O((1/ε) k n (lg n)²)`. -/
theorem sspd_uniform_eps_counterexample (C : ℕ) :
    ∃ (ε : ℝ) (n : ℕ), 0 < ε ∧ ε ≤ 1 ∧ 2 ≤ n ∧
      ∀ (w' : Fin n → ℝ) (𝒮 : List (Finset (Fin n) × Finset (Fin n))),
        IsSSPD (fun i : Fin n ↦ (i.val : ℝ)) Finset.univ (4 / ε) 𝒮 →
        ∀ [Fintype (includeEdgesUsingSSPD 1 w' 𝒮).edgeSet],
          C * 1 * n * (Nat.log 2 n + 1) ^ 2 <
            (includeEdgesUsingSSPD 1 w' 𝒮).edgeFinset.card := by
  classical
  -- Take `n = 2 ^ r` with `r = max 6 (8 * C + 8)` and `ε = 1 / n`, so `s / 2 = 2 n > n`
  -- and every ordered pair `i < j` is a close pair (`n (n - 1) / 2` pairs total).
  set r : ℕ := max 6 (8 * C + 8)
  set n : ℕ := 2 ^ r
  have hr_ge6 : 6 ≤ r := le_max_left _ _
  have hn_ge2 : 2 ≤ n := by
    have : 2 ^ 6 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num : 0 < 2) hr_ge6
    omega
  set ε : ℝ := 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one hn_pos]
    exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨ε, n, hε_pos, hε_le1, hn_ge2, ?_⟩
  intro w' 𝒮 hS _
  have hs_pos : 0 < 4 / ε := by positivity
  have hlb := (sspd_uniform_eps_lower_bound n hs_pos w' 𝒮 hS).1
  have hs_div2 : (4 / ε) / 2 = 2 * (n : ℝ) := by
    dsimp only [ε]
    field_simp [ne_of_gt hn_pos]
    ring
  let upperTri := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
    (fun ij : Fin n × Fin n ↦ ij.1.val < ij.2.val)
  have hsub_all : upperTri ⊆ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun ij : Fin n × Fin n ↦
        ij.1.val < ij.2.val ∧ ((ij.2.val - ij.1.val : ℕ) : ℝ) < (4 / ε) / 2) := by
    intro ⟨i, j⟩ hij
    obtain ⟨hu, hlt⟩ := Finset.mem_filter.mp hij
    refine Finset.mem_filter.mpr ⟨hu, hlt, ?_⟩
    rw [hs_div2]
    have hlt_n : j.val - i.val < n := by omega
    have hcast : ((j.val - i.val : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hlt_n
    linarith
  have hcard_upper : 2 * upperTri.card + n = n * n := by
    let lowerTri := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun ij : Fin n × Fin n ↦ ij.2.val < ij.1.val)
    let diag := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun ij : Fin n × Fin n ↦ ij.1.val = ij.2.val)
    have hlower_eq : lowerTri.card = upperTri.card := by
      refine Finset.card_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_
      · intro ij hij
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro ij hij
        exact ⟨(ij.2, ij.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩, rfl⟩
    have hdiag_eq : diag.card = n := by
      refine (Finset.card_bij (fun ij _ ↦ ij.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans
        (by simp)
      · intro a ha b hb h
        have hae := Fin.ext (Finset.mem_filter.mp ha).2
        have hbe := Fin.ext (Finset.mem_filter.mp hb).2
        exact Prod.ext h (hae.symm.trans (h.trans hbe))
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hpart : (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ = upperTri ∪ lowerTri ∪ diag := by
      ext ⟨i, j⟩
      simp only [upperTri, lowerTri, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, true_iff]
      omega
    have hd1 : Disjoint upperTri lowerTri := by
      rw [Finset.disjoint_left]; intro ij h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (upperTri ∪ lowerTri) diag := by
      rw [Finset.disjoint_left]; intro ij h1 h2
      have h3 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;>
        have := (Finset.mem_filter.mp h).2 <;> omega
    have htot := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hlower_eq, hdiag_eq] at htot
    omega
  have hlog_n : Nat.log 2 n = r := Nat.log_pow (by norm_num) r
  have hbound : 2 * C * (r + 1) ^ 2 + 1 < n :=
    counterexample_poly_lt_two_pow hr_ge6 (le_max_right _ _)
  have hstrict : C * 1 * n * (Nat.log 2 n + 1) ^ 2 < upperTri.card := by
    rw [hlog_n]
    exact strict_card_of_poly_lt hbound hcard_upper (by omega)
  exact hstrict.trans_le ((Finset.card_le_card hsub_all).trans hlb)

end UniformEpsCounterexample

end Papers.arxiv_2103_05931
