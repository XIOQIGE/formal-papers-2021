module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12061.FibonacciSimplesMaps
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Simple Permutations Avoiding 2413, 3412, and 3421: Enumeration

Bijection closure and Subsection 6.3 Fibonacci enumeration from Section 6 (`\label{chap:fib}`)
of Yap, Wehlau, and Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns*
(`arXiv:2101.12061v1`), developed under standard Lean axioms:

- **Bijection verification and equivalences (`\label{fib:f-A}`--`\label{fib:g-C}`)**: closure
  theorems (`fibMapFA_mem_fibSetA`, `fibMapFB_mem_fibSetB`, `fibMapFC_mem_fibSetC`,
  `fibMapGA_mem_fibSimples`, `fibMapGB_mem_fibSimples`, `fibMapGC_mem_fibSetB`,
  `fibMapGC_mem_fibSimples`) and mutual-inverse equivalences `fibSetAEquiv`, `fibSetBEquiv`,
  and `fibSetCEquiv`.
- **Subsection 6.3 (`\label{thm:fib}`)**: small-length base cases $n = 3, 4, 5$, Fibonacci
  cardinalities of $A_n$, $B_n$, and $C_n$ for $n \ge 6$ (`card_fibSetA`, `card_fibSetB`,
  `card_fibSetC`), Theorem 6.1 (`card_fibSimples`): $|Av_n^S(P)| = F(n - 3)$ for all $n \ge 3$,
  and the concluding Section 8 `2431`-avoidance invariance (`avoids_perm2431_of_mem_fibSimples`,
  `simpleAvoidsFinsetOfSize_insert_perm2431`).
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Subsection 6.2 (continued): Bijection closure and equivalences -/

/-- For $n \ge 6$ and $\pi \in Av_{n-2}^S(P)$, $f_A(\pi)$ belongs to $A_n$ (in particular,
$f_A(\pi)$ is simple and avoids $P$). -/
theorem fibMapFA_mem_fibSetA {n : ℕ} (hn : 6 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSimples (n - 2)) : fibMapFA π ∈ fibSetA n := by
  rcases val_perm_fibMapFA_of_mem_fibSimples hn hπ with ⟨hsz, h0, h1, hsub2, hshift⟩
  rcases mem_fibSimples.mp hπ with ⟨hπsz, hav, hsimp⟩
  have hk_π := fibSimples_valAt_sub_two (by omega) hπ
  have h0_π := fibSimples_valAt_zero (by omega) hπ
  have ⟨hlast_lo, hlast_hi⟩ := valAt_last_bounds_of_mem_fibSimples (by omega) hπ
  rw [show n - 2 - 2 = n - 4 by omega] at hk_π h0_π
  rw [show n - 2 - 1 = n - 3 by omega] at hk_π hlast_lo hlast_hi
  have h0' : permValAt (fibMapFA π) 0 = n - 2 := (permValAt_eq_of_sz hsz (by omega)).trans h0
  have h1' : permValAt (fibMapFA π) 1 = 0 := (permValAt_eq_of_sz hsz (by omega)).trans h1
  have h2 : permValAt (fibMapFA π) 2 = n - 3 := by
    have hsh := hshift 0 (by omega) (by omega)
    rw [permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt]; dsimp; omega
  have hn2' : permValAt (fibMapFA π) (n - 2) = n - 1 := by
    rw [permValAt_eq_of_sz hsz (by omega), hsub2, val_perm_eq_permValAt]; dsimp; omega
  have hn1_bounds :
      2 ≤ permValAt (fibMapFA π) (n - 1) ∧ permValAt (fibMapFA π) (n - 1) ≤ n - 4 := by
    have hsh := hshift (n - 3) (by omega) (by omega)
    have hidx : permValAt (fibMapFA π) (n - 1) = permValAt (fibMapFA π) (n - 3 + 2) :=
      permValAt_congr (by omega)
    rw [hidx, permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt]; dsimp; omega
  have hσ_av : (fibMapFA π).AvoidsFinset fibBasis :=
    avoids_of_embedding_avoid_tail (by omega) hsz (embFA π) hav hn2' fun u ↦ by
      by_cases hu2 : 2 ≤ u.val
      · exact Or.inl ((img_embFA π).symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩)
      · rcases (show u.val = 0 ∨ u.val = 1 by omega) with hu0 | hu1
        · exact Or.inr (Or.inl ⟨hu0, h0'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hu1, h1'⟩))
  have hσ_simp : (fibMapFA π).IsSimplePerm := by
    refine isSimplePerm_of_pin_zero_one hn hsz h0' h1' (by omega) hn2' hn1_bounds
      fun a b hab ha2 hint ↦ ?_
    have hb_n : b.val < n := hsz ▸ b.isLt; have : a.val < b.val := hab
    rcases (isInterval_iff_exists_nat_span (fibMapFA π) a b).mp hint with ⟨_, c, hspan⟩
    by_cases hb_ge : n - 2 ≤ b.val
    · have := span_mem_valAt hspan (n - 2) (hsz ▸ by omega) (by omega) (by omega)
      have hc_le : c ≤ n - 3 := by
        by_cases ha_lt2 : a.val < n - 2
        · have hspa := span_mem_valAt hspan a.val a.isLt le_rfl hab.le
          have := permValAt_ne_of_sz hsz (by omega : a.val < n) (by omega)
            (by omega : a.val ≠ 0)
          have := permValAt_ne_of_sz hsz (by omega : a.val < n) (by omega)
            (by omega : a.val ≠ n - 2)
          have := permValAt_lt_of_sz hsz (by omega : a.val < n); omega
        · have : b.val = n - 1 := by omega
          have := span_mem_valAt hspan (n - 1) (hsz ▸ by omega) (by omega) (by omega); omega
      have := span_idx_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega); omega
    · refine not_nontrivial_interval_of_shift hsimp hab (a.val - 2) (hπsz ▸ by omega) 1
        (fun r hr ↦ ?_) hint (by rw [hπsz]; omega)
      have hsh := hshift (a.val - 2 + r) (by omega) (by omega)
      have hidx : permValAt (fibMapFA π) (a.val + r) =
          permValAt (fibMapFA π) (a.val - 2 + r + 2) := permValAt_congr (by omega)
      rw [hidx, permValAt_eq_of_sz hsz (by omega), hsh, permValAt_eq_of_sz hπsz (by omega)]; omega
  rw [permValAt_eq_of_sz hsz (by omega)] at h0' h1' h2
  exact mem_fibSetA.mpr ⟨mem_fibSimples.mpr ⟨hsz, hσ_av, hσ_simp⟩, by omega,
    by rw [h0', hsz], h1', by rw [h2, hsz]⟩

/-- For $n \ge 6$ and $\pi \in Av_{n-2}^S(P)$, $f_B(\pi)$ belongs to $B_n$ (in particular,
$f_B(\pi)$ is simple and avoids $P$). -/
theorem fibMapFB_mem_fibSetB {n : ℕ} (hn : 6 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSimples (n - 2)) : fibMapFB π ∈ fibSetB n := by
  rcases mem_fibSimples.mp hπ with ⟨hπsz, hav, hsimp⟩
  rcases val_perm_fibMapFB_of_size hn hπsz with ⟨hsz, h0, hmid, hn2, hn1⟩
  have h0_π := fibSimples_valAt_zero (by omega) hπ
  have ⟨hlast_lo, hlast_hi⟩ := valAt_last_bounds_of_mem_fibSimples (by omega) hπ
  rw [show n - 2 - 1 = n - 3 by omega] at hlast_lo hlast_hi
  have h0' : permValAt (fibMapFB π) 0 = n - 2 := (permValAt_eq_of_sz hsz (by omega)).trans h0
  have h1' : permValAt (fibMapFB π) 1 = n - 4 := by
    have hsh := hmid 0 (by omega)
    rw [permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt]; dsimp; omega
  have hn2' : permValAt (fibMapFB π) (n - 2) = n - 1 :=
    (permValAt_eq_of_sz hsz (by omega)).trans hn2
  have hn1_bounds :
      1 ≤ permValAt (fibMapFB π) (n - 1) ∧ permValAt (fibMapFB π) (n - 1) ≤ n - 5 := by
    rw [permValAt_eq_of_sz hsz (by omega), hn1, val_perm_eq_permValAt]; dsimp; omega
  have hσ_av : (fibMapFB π).AvoidsFinset fibBasis :=
    avoids_of_embedding_avoid_tail (by omega) hsz (embFB π) hav hn2' fun u ↦ by
      by_cases hu0 : u.val = 0
      · exact Or.inr (Or.inl ⟨hu0, h0'⟩)
      · by_cases hun2 : u.val = n - 2
        · exact Or.inr (Or.inr (Or.inr hun2))
        · refine Or.inl ((img_embFB π).symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, ?_⟩)
          exact fun h ↦ hun2 (h.trans (congrArg (· - 2) hsz))
  have hσ_simp : (fibMapFB π).IsSimplePerm := by
    rw [isSimplePerm_iff]; intro a b hint
    rcases eq_or_lt_of_le hint.le with rfl | hab; · exact Or.inl rfl
    have hab_lt : a.val < b.val := hab; have hb_n : b.val < n := hsz ▸ b.isLt
    rcases (isInterval_iff_exists_nat_span (fibMapFB π) a b).mp hint with ⟨_, c, hspan⟩
    by_cases hb_ge : n - 2 ≤ b.val
    · by_cases ha0 : a.val = 0
      · have := span_mem_valAt hspan (n - 2) (hsz ▸ by omega) (by omega) (by omega)
        have := span_mem_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega)
        rcases Nat.eq_or_lt_of_le (show b.val ≤ n - 1 by omega) with hb_n1 | hb_lt
        · exact Or.inr ⟨ha0, by rw [hb_n1, hsz]; omega⟩
        · obtain ⟨z, hz_lt, hz_val⟩ := exists_permValAt_eq hsz (by omega : 0 < n)
          have hzn1 : z ≠ n - 1 := fun h ↦ by rw [h] at hz_val; omega
          have := span_mem_valAt hspan z (hsz ▸ hz_lt) (by omega) (by omega); omega
      · have := span_mem_valAt hspan (n - 2) (hsz ▸ by omega) (by omega) (by omega)
        have hc_le : c ≤ n - 3 := by
          by_cases ha_lt2 : a.val < n - 2
          · have hspa := span_mem_valAt hspan a.val a.isLt le_rfl hab.le
            have := permValAt_ne_of_sz hsz (by omega : a.val < n) (by omega)
              (by omega : a.val ≠ 0)
            have := permValAt_ne_of_sz hsz (by omega : a.val < n) (by omega)
              (by omega : a.val ≠ n - 2)
            have := permValAt_lt_of_sz hsz (by omega : a.val < n); omega
          · have : b.val = n - 1 := by omega
            have := span_mem_valAt hspan (n - 1) (hsz ▸ by omega) (by omega) (by omega); omega
        have := span_idx_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega); omega
    · by_cases ha0 : a.val = 0
      · have := span_mem_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega)
        have hnot_n2 : c + (b.val - a.val) < n - 1 := by
          by_contra hge
          have := span_idx_valAt hspan (n - 2) (hsz ▸ by omega) (by omega) (by omega); omega
        have hint' : π.IsInterval ⟨0, hπsz ▸ by omega⟩ ⟨b.val - 1, hπsz ▸ by omega⟩ := by
          refine isInterval_of_nat_bounds (Fin.le_def.mpr (by dsimp; omega)) c fun r _ hrb' ↦ ?_
          have hr_le : r.val ≤ b.val - 1 := hrb'
          have hsp := span_mem_valAt hspan (r.val + 1) (hsz ▸ by omega) (by omega) (by omega)
          have hsh := hmid r.val (by omega)
          have hr_lt := permValAt_lt_of_sz hπsz (show r.val < n - 2 by omega)
          rw [permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt] at hsp
          dsimp at hsp
          change c ≤ (π.perm r).val ∧ (π.perm r).val ≤ c + (b.val - 1 - 0)
          rw [val_perm_eq_permValAt]; omega
        rcases (isSimplePerm_iff π).mp hsimp _ _ hint' with heq0 | hfull
        · have hb1 : b.val = 1 := by have := congrArg Fin.val heq0; dsimp at this; omega
          have := span_mem_valAt hspan 1 (hsz ▸ by omega) (by omega) (by omega); omega
        · dsimp at hfull; omega
      · refine False.elim (not_nontrivial_interval_of_shift hsimp hab (a.val - 1)
          (hπsz ▸ by omega) 0 (fun r hr ↦ ?_) hint (by rw [hπsz]; omega))
        have hsh := hmid (a.val - 1 + r) (by omega)
        have hidx : permValAt (fibMapFB π) (a.val + r) =
            permValAt (fibMapFB π) (a.val - 1 + r + 1) := permValAt_congr (by omega)
        rw [hidx, permValAt_eq_of_sz hsz (by omega), hsh, permValAt_eq_of_sz hπsz (by omega)]; omega
  rw [permValAt_eq_of_sz hsz (by omega)] at h0' h1'
  exact mem_fibSetB.mpr ⟨mem_fibSimples.mpr ⟨hsz, hσ_av, hσ_simp⟩, by omega,
    by rw [h0', hsz], by rw [h1', hsz]⟩

/-- For $n \ge 6$ and $\pi \in B_{n-1}$, $f_C(\pi)$ belongs to $C_n$ (in particular, $f_C(\pi)$ is
simple and avoids $P$). -/
theorem fibMapFC_mem_fibSetC {n : ℕ} (hn : 6 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSetB (n - 1)) : fibMapFC π ∈ fibSetC n := by
  rcases mem_fibSetB.mp hπ with ⟨hπS, _, h0_B, h1_B⟩
  rcases mem_fibSimples.mp hπS with ⟨hπsz, hav, hsimp⟩
  rcases val_perm_fibMapFC_of_size hn hπsz with ⟨hsz, h0_fc, h1, hmid⟩
  have hk_π := fibSimples_valAt_sub_two (by omega) hπS
  have ⟨hlast_lo, _⟩ := valAt_last_bounds_of_mem_fibSimples (by omega) hπS
  have hlast_hi := valAt_last_le_of_mem_fibSetB (by omega) hπ
  rw [val_perm_eq_permValAt] at h0_B h1_B; dsimp at h0_B h1_B; rw [hπsz] at h0_B h1_B
  rw [show n - 1 - 2 = n - 3 by omega] at hk_π
  rw [show n - 1 - 1 = n - 2 by omega] at hlast_lo
  have hn7 : 7 ≤ n := by
    by_contra hlt7; have hn6 : n = 6 := by omega
    subst hn6
    have hn2_B := val_perm_sub_three_of_mem_fibSetB (by decide) hπ
    rw [val_perm_eq_permValAt] at hn2_B; dsimp at hn2_B
    exact not_adj_interval_valAt hπsz hsimp (a := 1) (by omega) (by omega) 1
      (Or.inl (by omega)) (Or.inr (by omega))
  have h0' : permValAt (fibMapFC π) 0 = n - 2 := by
    rw [permValAt_eq_of_sz hsz (by omega), h0_fc, val_perm_eq_permValAt]; dsimp; omega
  have h1' : permValAt (fibMapFC π) 1 = 0 := (permValAt_eq_of_sz hsz (by omega)).trans h1
  have h2' : permValAt (fibMapFC π) 2 = n - 4 := by
    have hsh := hmid 1 le_rfl (by omega)
    rw [permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt]; dsimp; omega
  have hn2' : permValAt (fibMapFC π) (n - 2) = n - 1 := by
    have hsh := hmid (n - 3) (by omega) (by omega)
    have hidx : permValAt (fibMapFC π) (n - 2) = permValAt (fibMapFC π) (n - 3 + 1) :=
      permValAt_congr (by omega)
    rw [hidx, permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt]; dsimp; omega
  have hn1_bounds :
      2 ≤ permValAt (fibMapFC π) (n - 1) ∧ permValAt (fibMapFC π) (n - 1) ≤ n - 4 := by
    have hsh := hmid (n - 2) (by omega) (by omega)
    have hidx : permValAt (fibMapFC π) (n - 1) = permValAt (fibMapFC π) (n - 2 + 1) :=
      permValAt_congr (by omega)
    rw [hidx, permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    have : permValAt π (n - 2) = permValAt π (n - 1 - 1) := permValAt_congr (by omega); omega
  have hσ_av : (fibMapFC π).AvoidsFinset fibBasis :=
    avoids_of_embedding_avoid_tail (by omega) hsz (embFC π) hav hn2' fun u ↦ by
      by_cases hu1 : u.val = 1
      · exact Or.inr (Or.inr (Or.inl ⟨hu1, h1'⟩))
      · exact Or.inl ((img_embFC π).symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩)
  have hσ_simp : (fibMapFC π).IsSimplePerm := by
    refine isSimplePerm_of_pin_zero_one hn hsz h0' h1' (by omega) hn2' hn1_bounds
      fun a b hab ha2 hint ↦ ?_
    have hb_n : b.val < n := hsz ▸ b.isLt; have : a.val < b.val := hab
    refine not_nontrivial_interval_of_shift hsimp hab (a.val - 1) (hπsz ▸ by omega) 1
      (fun r hr ↦ ?_) hint (by rw [hπsz]; omega)
    have hsh := hmid (a.val - 1 + r) (by omega) (by omega)
    have hidx : permValAt (fibMapFC π) (a.val + r) =
        permValAt (fibMapFC π) (a.val - 1 + r + 1) := permValAt_congr (by omega)
    rw [hidx, permValAt_eq_of_sz hsz (by omega), hsh, permValAt_eq_of_sz hπsz (by omega)]; omega
  rw [permValAt_eq_of_sz hsz (by omega)] at h0' h1' h2'
  exact mem_fibSetC.mpr ⟨mem_fibSimples.mpr ⟨hsz, hσ_av, hσ_simp⟩, by omega,
    by rw [h0', hsz], h1', by rw [h2', hsz]⟩

private lemma valAt_last_ge_two_of_zero_at_one {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσS : σ ∈ fibSimples n) (h1 : permValAt σ 1 = 0) : 2 ≤ permValAt σ (n - 1) := by
  have ⟨hlo, _⟩ := valAt_last_bounds_of_mem_fibSimples (by omega) hσS
  have hk := fibSimples_valAt_sub_two (by omega) hσS
  have h0 := fibSimples_valAt_zero (by omega) hσS
  rcases mem_fibSimples.mp hσS with ⟨hsz, _, hsimp⟩; by_contra hlt2
  refine not_nontrivial_interval_nat hsimp (a := 2) (b := n - 3) (by omega) (hsz ▸ by omega)
    (by rw [hsz]; omega) 2 fun i hi1 hi2 ↦ ?_
  have := permValAt_ne_of_sz hsz (by omega : i < n) (by omega) (by omega : i ≠ 0)
  have := permValAt_ne_of_sz hsz (by omega : i < n) (by omega) (by omega : i ≠ 1)
  have := permValAt_ne_of_sz hsz (by omega : i < n) (by omega) (by omega : i ≠ n - 2)
  have := permValAt_ne_of_sz hsz (by omega : i < n) (by omega) (by omega : i ≠ n - 1)
  have := permValAt_lt_of_sz hsz (by omega : i < n); omega

/-- For $n \ge 6$ and $\sigma \in A_n$, $g_A(\sigma)$ belongs to $Av_{n-2}^S(P)$. -/
theorem fibMapGA_mem_fibSimples {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ fibSetA n) : fibMapGA σ ∈ fibSimples (n - 2) := by
  rcases val_perm_fibMapGA_of_mem_fibSetA hn hσ with ⟨hgsz, hshift, hn4_eq⟩
  rcases mem_fibSetA.mp hσ with ⟨hσS, _, h0, h1, h2⟩
  rcases mem_fibSimples.mp hσS with ⟨hsz, hav, hsimp⟩
  have hk := fibSimples_valAt_sub_two (by omega) hσS
  rw [val_perm_eq_permValAt] at h0 h1 h2; dsimp at h0 h1 h2; rw [hsz] at h0 h2
  have hl_ge2 := valAt_last_ge_two_of_zero_at_one hn hσS h1
  have ⟨_, hhi⟩ := valAt_last_bounds_of_mem_fibSimples (by omega) hσS
  have hne_last2 := permValAt_ne_of_sz hsz (by omega : n - 1 < n) (by omega) (by omega : n - 1 ≠ 2)
  have hπ_av : (fibMapGA σ).AvoidsFinset fibBasis := by
    rw [fibMapGA_eq_subperm (by omega)]; exact AvoidsFinset.anti_left (subperm_le _ _ _) hav
  have hπ0 : permValAt (fibMapGA σ) 0 = n - 4 := by
    have hsh := hshift 0 (by omega) (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp; omega
  have hπn4 : permValAt (fibMapGA σ) (n - 4) = n - 3 := by
    rw [permValAt_eq_of_sz hgsz (by omega), hn4_eq, val_perm_eq_permValAt]; dsimp; omega
  have hπn3 :
      1 ≤ permValAt (fibMapGA σ) (n - 3) ∧ permValAt (fibMapGA σ) (n - 3) ≤ n - 5 := by
    have hsh := hshift (n - 3) (by omega) (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    rw [show n - 3 + 2 = n - 1 by omega]; omega
  have hπ_simp : (fibMapGA σ).IsSimplePerm := by
    refine isSimplePerm_of_pin_gAB (by omega) hgsz hπ0 hπn4 hπn3
      (fun a b hab hb_lt hint ↦ ?_) (fun a b hab hb_ge ha0 hbm hint ↦ ?_)
    · have hb_sub : b.val < n - 2 := hgsz ▸ b.isLt; have : a.val < b.val := hab
      refine not_nontrivial_interval_of_shift hsimp hab (a.val + 2) (hsz ▸ by omega) (-1)
        (fun r hr ↦ ?_) hint (by rw [hsz]; omega)
      have hsh := hshift (a.val + r) (by omega) (by omega)
      rw [val_perm_eq_permValAt, val_perm_eq_permValAt] at hsh; dsimp at hsh
      have hidx : permValAt σ (a.val + 2 + r) = permValAt σ (a.val + r + 2) :=
        permValAt_congr (by omega)
      have h1_lt : 1 ≤ permValAt σ (a.val + r + 2) := by
        have := permValAt_ne_of_sz hsz (by omega : a.val + r + 2 < n) (by omega)
          (by omega : a.val + r + 2 ≠ 1)
        omega
      rw [hidx, hsh]; omega
    · rcases (isInterval_iff_exists_nat_span (fibMapGA σ) a b).mp hint with ⟨_, c, hspan⟩
      have := span_mem_valAt hspan (n - 4) (hgsz ▸ by omega) (by omega) (by omega)
      have := span_mem_valAt hspan (n - 3) (hgsz ▸ by omega) (by omega) (by omega)
      have := span_idx_valAt hspan 0 (hgsz ▸ by omega) (by omega) (by omega); omega
  exact mem_fibSimples.mpr ⟨hgsz, hπ_av, hπ_simp⟩

/-- For $n \ge 6$ and $\sigma \in B_n$, $g_B(\sigma)$ belongs to $Av_{n-2}^S(P)$. -/
theorem fibMapGB_mem_fibSimples {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ fibSetB n) : fibMapGB σ ∈ fibSimples (n - 2) := by
  rcases val_perm_fibMapGB_of_mem_fibSetB hn hσ with ⟨hgsz, hshift, hlast_eq⟩
  rcases mem_fibSetB.mp hσ with ⟨hσS, _, h0, h1⟩
  rcases mem_fibSimples.mp hσS with ⟨hsz, hav, hsimp⟩
  have hn3 := val_perm_sub_three_of_mem_fibSetB (by omega) hσ
  have ⟨hl_lo, _⟩ := valAt_last_bounds_of_mem_fibSimples (by omega) hσS
  have hl_hi := valAt_last_le_of_mem_fibSetB (by omega) hσ
  rw [val_perm_eq_permValAt] at h0 h1 hn3; dsimp at h0 h1 hn3; rw [hsz] at h0 h1
  have hπ_av : (fibMapGB σ).AvoidsFinset fibBasis := by
    rw [fibMapGB_eq_subperm (by omega)]; exact AvoidsFinset.anti_left (subperm_le _ _ _) hav
  have hπ0 : permValAt (fibMapGB σ) 0 = n - 4 := by
    have hsh := hshift 0 (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp; omega
  have hπn4 : permValAt (fibMapGB σ) (n - 4) = n - 3 := by
    have hsh := hshift (n - 4) (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    rw [show n - 4 + 1 = n - 3 by omega]; exact hn3
  have hπn3 :
      1 ≤ permValAt (fibMapGB σ) (n - 3) ∧ permValAt (fibMapGB σ) (n - 3) ≤ n - 5 := by
    rw [permValAt_eq_of_sz hgsz (by omega), hlast_eq, val_perm_eq_permValAt]; dsimp; omega
  have hπ_simp : (fibMapGB σ).IsSimplePerm := by
    refine isSimplePerm_of_pin_gAB (by omega) hgsz hπ0 hπn4 hπn3
      (fun a b hab hb_lt hint ↦ ?_) (fun a b hab hb_ge ha0 hbm hint ↦ ?_)
    · have hb_sub : b.val < n - 2 := hgsz ▸ b.isLt; have : a.val < b.val := hab
      refine not_nontrivial_interval_of_shift hsimp hab (a.val + 1) (hsz ▸ by omega) 0
        (fun r hr ↦ ?_) hint (by rw [hsz]; omega)
      have hsh := hshift (a.val + r) (by omega)
      rw [val_perm_eq_permValAt, val_perm_eq_permValAt] at hsh; dsimp at hsh
      have hidx : permValAt σ (a.val + 1 + r) = permValAt σ (a.val + r + 1) :=
        permValAt_congr (by omega)
      rw [hidx, hsh]; omega
    · rcases (isInterval_iff_exists_nat_span (fibMapGB σ) a b).mp hint with ⟨_, c, hspan⟩
      have := span_mem_valAt hspan (n - 4) (hgsz ▸ by omega) (by omega) (by omega)
      have := span_mem_valAt hspan (n - 3) (hgsz ▸ by omega) (by omega) (by omega)
      have := span_idx_valAt hspan 0 (hgsz ▸ by omega) (by omega) (by omega); omega
  exact mem_fibSimples.mpr ⟨hgsz, hπ_av, hπ_simp⟩

/-- For $n \ge 6$ and $\sigma \in C_n$, $g_C(\sigma)$ belongs to $B_{n-1}$ (in particular,
$g_C(\sigma)$ is simple and avoids $P$). -/
theorem fibMapGC_mem_fibSetB {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ fibSetC n) : fibMapGC σ ∈ fibSetB (n - 1) := by
  rcases val_perm_fibMapGC_of_mem_fibSetC hn hσ with ⟨hgsz, h0_gc, hshift⟩
  rcases mem_fibSetC.mp hσ with ⟨hσS, _, h0, h1, h2⟩
  rcases mem_fibSimples.mp hσS with ⟨hsz, hav, hsimp⟩
  have hk := fibSimples_valAt_sub_two (by omega) hσS
  have hn3 := val_perm_sub_three_of_mem_fibSetC (by omega) hσ
  rw [val_perm_eq_permValAt] at h0 h1 h2 hn3; dsimp at h0 h1 h2 hn3; rw [hsz] at h0 h2
  have hn7 : 7 ≤ n := by
    by_contra hlt7; have hn6 : n = 6 := by omega
    subst hn6; exact not_adj_interval_valAt hsz hsimp (a := 2) (by omega) (by omega) 2
      (Or.inl h2) (Or.inr hn3)
  have hlast_bounds : 2 ≤ permValAt σ (n - 1) ∧ permValAt σ (n - 1) ≤ n - 5 := by
    have hl_ge2 := valAt_last_ge_two_of_zero_at_one hn hσS h1
    have hne0 := permValAt_ne_of_sz hsz (by omega : n - 1 < n) (by omega) (by omega : n - 1 ≠ 0)
    have hne2 := permValAt_ne_of_sz hsz (by omega : n - 1 < n) (by omega) (by omega : n - 1 ≠ 2)
    have hne3 := permValAt_ne_of_sz hsz (by omega : n - 1 < n) (by omega) (by omega : n - 1 ≠ n - 3)
    have hne2' :=
      permValAt_ne_of_sz hsz (by omega : n - 1 < n) (by omega) (by omega : n - 1 ≠ n - 2)
    have hlt_last := permValAt_lt_of_sz hsz (by omega : n - 1 < n)
    omega
  have hπ_av : (fibMapGC σ).AvoidsFinset fibBasis := by
    rw [fibMapGC_eq_subperm (by omega)]; exact AvoidsFinset.anti_left (subperm_le _ _ _) hav
  have hπ0 : permValAt (fibMapGC σ) 0 = n - 3 := by
    rw [permValAt_eq_of_sz hgsz (by omega), h0_gc, val_perm_eq_permValAt]; dsimp; rw [h0]; rfl
  have hπ1 : permValAt (fibMapGC σ) 1 = n - 5 := by
    have hsh := hshift 1 le_rfl (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    rw [h2]; rfl
  have hπn4 : permValAt (fibMapGC σ) (n - 4) = n - 4 := by
    have hsh := hshift (n - 4) (by omega) (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    rw [show n - 4 + 1 = n - 3 by omega, hn3]; rfl
  have hπn3 : permValAt (fibMapGC σ) (n - 3) = n - 2 := by
    have hsh := hshift (n - 3) (by omega) (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    rw [show n - 3 + 1 = n - 2 by omega, hk]; exact Nat.sub_sub n 1 1
  have hπn2 :
      1 ≤ permValAt (fibMapGC σ) (n - 2) ∧ permValAt (fibMapGC σ) (n - 2) ≤ n - 6 := by
    have hsh := hshift (n - 2) (by omega) (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    rw [show n - 2 + 1 = n - 1 by omega]
    exact ⟨Nat.le_sub_of_add_le hlast_bounds.1, Nat.sub_le_sub_right hlast_bounds.2 1⟩
  have hπ_simp : (fibMapGC σ).IsSimplePerm := by
    refine isSimplePerm_of_pin_gC hn7 hgsz hπ0 hπ1 hπn4 hπn3 hπn2 fun a b hab ha1 hint ↦ ?_
    have hb_sub : b.val < n - 1 := hgsz ▸ b.isLt; have : a.val < b.val := hab
    refine not_nontrivial_interval_of_shift hsimp hab (a.val + 1) (hsz ▸ by omega) (-1)
      (fun r hr ↦ ?_) hint (by rw [hsz]; omega)
    have hsh := hshift (a.val + r) (by omega) (by omega)
    rw [permValAt_eq_of_sz hgsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
    rw [Nat.add_right_comm a.val 1 r]
    have h1_lt : 1 ≤ permValAt σ (a.val + r + 1) := by
      have hne1 := permValAt_ne_of_sz hsz (by omega : a.val + r + 1 < n) (by omega)
        (by omega : a.val + r + 1 ≠ 1)
      rw [h1] at hne1; exact Nat.pos_of_ne_zero hne1
    rw [Int.ofNat_sub h1_lt]; rfl
  rw [permValAt_eq_of_sz hgsz (by omega)] at hπ0 hπ1
  exact mem_fibSetB.mpr ⟨mem_fibSimples.mpr ⟨hgsz, hπ_av, hπ_simp⟩,
    hgsz ▸ Nat.le_sub_of_add_le (Nat.le_trans (by decide) hn),
    by rw [hπ0, hgsz]; exact (Nat.sub_sub n 1 2).symm,
    by rw [hπ1, hgsz]; exact (Nat.sub_sub n 1 4).symm⟩

/-- Corollary of `fibMapGC_mem_fibSetB`: for $n \ge 6$ and $\sigma \in C_n$, $g_C(\sigma)$ is
simple and avoids $P$. -/
theorem fibMapGC_mem_fibSimples {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ fibSetC n) : fibMapGC σ ∈ fibSimples (n - 1) :=
  fibSetB_subset_fibSimples (n - 1) (fibMapGC_mem_fibSetB hn hσ)

/-- Explicit bijection $Av_{n-2}^S(P) \simeq A_n$ given by $f_A$ and $g_A$ for $n \ge 6$. -/
def fibSetAEquiv {n : ℕ} (hn : 6 ≤ n) : fibSimples (n - 2) ≃ fibSetA n where
  toFun π := ⟨fibMapFA π.1, fibMapFA_mem_fibSetA hn π.2⟩
  invFun σ := ⟨fibMapGA σ.1, fibMapGA_mem_fibSimples hn σ.2⟩
  left_inv π := Subtype.ext (fibMapGA_fibMapFA π.1)
  right_inv σ := Subtype.ext (fibMapFA_fibMapGA hn σ.2)

@[simp, grind =] theorem fibSetAEquiv_apply {n : ℕ} (hn : 6 ≤ n) (π : fibSimples (n - 2)) :
    (fibSetAEquiv hn π).1 = fibMapFA π.1 := by rfl
@[simp, grind =] theorem fibSetAEquiv_symm_apply {n : ℕ} (hn : 6 ≤ n) (σ : fibSetA n) :
    ((fibSetAEquiv hn).symm σ).1 = fibMapGA σ.1 := by rfl

/-- Explicit bijection $Av_{n-2}^S(P) \simeq B_n$ given by $f_B$ and $g_B$ for $n \ge 6$. -/
def fibSetBEquiv {n : ℕ} (hn : 6 ≤ n) : fibSimples (n - 2) ≃ fibSetB n where
  toFun π := ⟨fibMapFB π.1, fibMapFB_mem_fibSetB hn π.2⟩
  invFun σ := ⟨fibMapGB σ.1, fibMapGB_mem_fibSimples hn σ.2⟩
  left_inv π := Subtype.ext (fibMapGB_fibMapFB π.1)
  right_inv σ := Subtype.ext (fibMapFB_fibMapGB hn σ.2)

@[simp, grind =] theorem fibSetBEquiv_apply {n : ℕ} (hn : 6 ≤ n) (π : fibSimples (n - 2)) :
    (fibSetBEquiv hn π).1 = fibMapFB π.1 := by rfl
@[simp, grind =] theorem fibSetBEquiv_symm_apply {n : ℕ} (hn : 6 ≤ n) (σ : fibSetB n) :
    ((fibSetBEquiv hn).symm σ).1 = fibMapGB σ.1 := by rfl

/-- Explicit bijection $B_{n-1} \simeq C_n$ given by $f_C$ and $g_C$ for $n \ge 6$. -/
def fibSetCEquiv {n : ℕ} (hn : 6 ≤ n) : fibSetB (n - 1) ≃ fibSetC n where
  toFun π := ⟨fibMapFC π.1, fibMapFC_mem_fibSetC hn π.2⟩
  invFun σ := ⟨fibMapGC σ.1, fibMapGC_mem_fibSetB hn σ.2⟩
  left_inv π := Subtype.ext (fibMapGC_fibMapFC π.1)
  right_inv σ := Subtype.ext (fibMapFC_fibMapGC hn σ.2)

@[simp, grind =] theorem fibSetCEquiv_apply {n : ℕ} (hn : 6 ≤ n) (π : fibSetB (n - 1)) :
    (fibSetCEquiv hn π).1 = fibMapFC π.1 := by rfl
@[simp, grind =] theorem fibSetCEquiv_symm_apply {n : ℕ} (hn : 6 ≤ n) (σ : fibSetC n) :
    ((fibSetCEquiv hn).symm σ).1 = fibMapGC σ.1 := by rfl

/-- For every $n \ge 6$, $|A_n| = |Av_{n-2}^S(P)|$. -/
theorem card_fibSetA_eq_card_fibSimples {n : ℕ} (hn : 6 ≤ n) :
    (fibSetA n).card = (fibSimples (n - 2)).card := by
  simpa using (Fintype.card_congr (fibSetAEquiv hn)).symm

/-- For every $n \ge 6$, $|B_n| = |Av_{n-2}^S(P)|$. -/
theorem card_fibSetB_eq_card_fibSimples {n : ℕ} (hn : 6 ≤ n) :
    (fibSetB n).card = (fibSimples (n - 2)).card := by
  simpa using (Fintype.card_congr (fibSetBEquiv hn)).symm

/-- For every $n \ge 6$, $|C_n| = |B_{n-1}|$. -/
theorem card_fibSetC_eq_card_fibSetB {n : ℕ} (hn : 6 ≤ n) :
    (fibSetC n).card = (fibSetB (n - 1)).card := by
  simpa using (Fintype.card_congr (fibSetCEquiv hn)).symm

/-! ### Subsection 6.3: Base cases and Fibonacci enumeration -/

/-- There are no simple permutations of size `3` avoiding `fibBasis`. -/
@[simp] theorem fibSimples_three : fibSimples 3 = ∅ := by
  ext π; simp only [mem_fibSimples, Finset.notMem_empty, iff_false, not_and]
  exact fun hsz _ ↦ not_isSimplePerm_of_size_eq_three hsz

/-- The unique simple permutation of size `4` avoiding `fibBasis` is `3142`. -/
theorem fibSimples_four : fibSimples 4 = {perm3142} := by
  ext π; simp only [mem_fibSimples, Finset.mem_singleton]
  refine ⟨fun ⟨hsz, hav, hsimp⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (isSimplePerm_iff_of_size_eq_four hsz).mp hsimp with rfl | rfl
    · exfalso; exact (avoids_iff.mp ((avoidsFinset_fibBasis_iff _).mp hav).1) le_rfl
    · rfl
  · subst h; refine ⟨size_perm3142, ?_, isSimplePerm_perm3142⟩
    rw [avoidsFinset_fibBasis_iff]; exact ⟨by decide, by decide, by decide⟩

@[simp] theorem fibSetA_four : fibSetA 4 = ∅ := by
  ext π; simp only [mem_fibSetA, fibSimples_four, Finset.mem_singleton, Finset.notMem_empty,
    iff_false]
  rintro ⟨rfl, _, _, _, h2⟩
  have hv : (perm3142.perm ⟨2, _⟩).val = 3 := val_perm_perm3142 ⟨2, by decide⟩
  rw [hv, size_perm3142] at h2; omega

theorem fibSetB_four : fibSetB 4 = {perm3142} := by
  ext π; simp only [mem_fibSetB, fibSimples_four, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, by decide, by decide, by decide⟩⟩

@[simp] theorem fibSetC_four : fibSetC 4 = ∅ := by
  ext π; simp only [mem_fibSetC, fibSimples_four, Finset.mem_singleton, Finset.notMem_empty,
    iff_false]
  rintro ⟨rfl, _, _, _, h2⟩
  have hv : (perm3142.perm ⟨2, _⟩).val = 3 := val_perm_perm3142 ⟨2, by decide⟩
  rw [hv, size_perm3142] at h2; omega

/-- The unique simple permutation of size `5` avoiding `fibBasis` is `41352`. -/
theorem fibSimples_five : fibSimples 5 = {perm41352} := by
  ext π; simp only [mem_fibSimples, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hπ : π ∈ fibSimples 5 := mem_fibSimples.mpr h
    have hsz : π.size = 5 := h.1
    have hk := fibSimples_valAt_sub_two (by decide) hπ
    have h0 := fibSimples_valAt_zero (by decide) hπ
    have ⟨hlo, hhi⟩ := valAt_last_bounds_of_mem_fibSimples (by decide) hπ
    have h3 := (fibSimples_three_cases (by decide) hπ).1
    simp only [val_perm_eq_permValAt] at h3; dsimp at h3
    rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, _⟩
    · have h4 : permValAt π 4 = 1 := by
        have hidx : permValAt π 4 = permValAt π (5 - 1) := rfl
        have := permValAt_ne_of_sz hsz (by omega : 4 < 5) (by omega) (by omega : (4 : ℕ) ≠ 2)
        have := permValAt_ne_of_sz hsz (by omega : 4 < 5) (by omega) (by omega : (4 : ℕ) ≠ 1)
        have := permValAt_ne_of_sz hsz (by omega : 4 < 5) (by omega) (by omega : (4 : ℕ) ≠ 0)
        have := permValAt_ne_of_sz hsz (by omega : 4 < 5) (by omega) (by omega : (4 : ℕ) ≠ 3)
        omega
      refine eq_of_permValAt_eq (hsz.trans size_perm41352.symm) fun k hk_lt ↦ ?_
      rw [permValAt_eq_of_sz size_perm41352 (hsz ▸ hk_lt)]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact h0.trans (val_perm_perm41352 ⟨0, by decide⟩).symm
      · exact h1.trans (val_perm_perm41352 ⟨1, by decide⟩).symm
      · exact h2.trans (val_perm_perm41352 ⟨2, by decide⟩).symm
      · exact hk.trans (val_perm_perm41352 ⟨3, by decide⟩).symm
      · exact h4.trans (val_perm_perm41352 ⟨4, by decide⟩).symm
    · exfalso; exact not_adj_interval_valAt hsz h.2.2 (a := 1) (by omega) (by omega) 1
        (Or.inl h1) (Or.inr (by rw [show (1 : ℕ) + 1 = 5 - 3 by omega]; exact h2))
    · exfalso; omega
  · subst h; refine ⟨size_perm41352, ?_, isSimplePerm_perm41352⟩
    rw [avoidsFinset_fibBasis_iff]; exact ⟨by decide, by decide, by decide⟩

theorem fibSetA_five : fibSetA 5 = {perm41352} := by
  ext π; simp only [mem_fibSetA, fibSimples_five, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, by decide, by decide, by decide, by decide⟩⟩

@[simp] theorem fibSetB_five : fibSetB 5 = ∅ := by
  ext π; simp only [mem_fibSetB, fibSimples_five, Finset.mem_singleton, Finset.notMem_empty,
    iff_false]
  rintro ⟨rfl, _, _, h1⟩
  have hv : (perm41352.perm ⟨1, _⟩).val = 0 := val_perm_perm41352 ⟨1, by decide⟩
  rw [hv, size_perm41352] at h1; omega

@[simp] theorem fibSetC_five : fibSetC 5 = ∅ := by
  ext π; simp only [mem_fibSetC, fibSimples_five, Finset.mem_singleton, Finset.notMem_empty,
    iff_false]
  rintro ⟨rfl, _, _, _, h2⟩
  have hv : (perm41352.perm ⟨2, _⟩).val = 2 := val_perm_perm41352 ⟨2, by decide⟩
  rw [hv, size_perm41352] at h2; omega

@[simp] theorem fibSetC_six : fibSetC 6 = ∅ := by
  rw [← Finset.card_eq_zero, card_fibSetC_eq_card_fibSetB (by decide)]; simp

private lemma card_fibSet_triple (m : ℕ) :
    (fibSetA (m + 6)).card = Nat.fib (m + 1) ∧
    (fibSetB (m + 6)).card = Nat.fib (m + 1) ∧
    (fibSetC (m + 6)).card = Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · refine ⟨?_, ?_, by simp⟩ <;>
        [rw [card_fibSetA_eq_card_fibSimples (by omega)];
         rw [card_fibSetB_eq_card_fibSimples (by omega)]] <;>
        · rw [show 6 - 2 = 4 by rfl, fibSimples_four]; rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [card_fibSetA_eq_card_fibSimples (by omega), show 7 - 2 = 5 by rfl, fibSimples_five]; rfl
      · rw [card_fibSetB_eq_card_fibSimples (by omega), show 7 - 2 = 5 by rfl, fibSimples_five]; rfl
      · rw [card_fibSetC_eq_card_fibSetB (by omega), show 7 - 1 = 6 by rfl,
          card_fibSetB_eq_card_fibSimples (by omega), show 6 - 2 = 4 by rfl, fibSimples_four]; rfl
    · obtain ⟨ha2, hb2, hc2⟩ := ih m (by omega)
      obtain ⟨_, hb1, _⟩ := ih (m + 1) (by omega)
      have hsum : (fibSimples (m + 6)).card = Nat.fib (m + 3) := by
        rw [card_fibSimples_eq_add_cards (by omega), ha2, hb2, hc2]
        have hf1 := Nat.fib_add_two (n := m); have hf2 := Nat.fib_add_two (n := m + 1)
        change Nat.fib (m + 1) + Nat.fib (m + 1) + Nat.fib m = Nat.fib (m + 3)
        rw [show m + 3 = m + 1 + 2 by rfl, hf2, show m + 1 + 1 = m + 2 by rfl, hf1]; omega
      exact ⟨by rw [card_fibSetA_eq_card_fibSimples (by omega), show m + 8 - 2 = m + 6 by omega,
                  hsum],
        by rw [card_fibSetB_eq_card_fibSimples (by omega), show m + 8 - 2 = m + 6 by omega, hsum],
        by rw [card_fibSetC_eq_card_fibSetB (by omega), show m + 8 - 1 = m + 7 by omega, hb1]⟩

/-- For every $n \ge 6$, $|A_n| = F(n - 5)$. -/
theorem card_fibSetA {n : ℕ} (hn : 6 ≤ n) : (fibSetA n).card = Nat.fib (n - 5) := by
  simpa [show n - 6 + 6 = n by omega, show n - 6 + 1 = n - 5 by omega] using
    (card_fibSet_triple (n - 6)).1

/-- For every $n \ge 6$, $|B_n| = F(n - 5)$. -/
theorem card_fibSetB {n : ℕ} (hn : 6 ≤ n) : (fibSetB n).card = Nat.fib (n - 5) := by
  simpa [show n - 6 + 6 = n by omega, show n - 6 + 1 = n - 5 by omega] using
    (card_fibSet_triple (n - 6)).2.1

/-- For every $n \ge 6$, $|C_n| = F(n - 6)$. -/
theorem card_fibSetC {n : ℕ} (hn : 6 ≤ n) : (fibSetC n).card = Nat.fib (n - 6) := by
  simpa [show n - 6 + 6 = n by omega] using (card_fibSet_triple (n - 6)).2.2

/-- For every $n \ge 3$, the number of simple permutations of size `n` avoiding
`{2413, 3412, 3421}` equals the shifted Fibonacci number $F(n - 3)$. -/
theorem card_fibSimples {n : ℕ} (hn : 3 ≤ n) : (fibSimples n).card = Nat.fib (n - 3) := by
  by_cases hn6 : 6 ≤ n
  · rw [card_fibSimples_eq_add_cards (by omega), card_fibSetA hn6, card_fibSetB hn6,
      card_fibSetC hn6]
    let m := n - 6
    rw [show n - 5 = m + 1 by omega, show n - 6 = m from rfl, show n - 3 = m + 3 by omega]
    have hf1 := Nat.fib_add_two (n := m); have hf2 := Nat.fib_add_two (n := m + 1)
    rw [show m + 3 = m + 1 + 2 by rfl, hf2, show m + 1 + 1 = m + 2 by rfl, hf1]; omega
  · rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl
    · simp
    · simp [fibSimples_four]
    · simp [fibSimples_five]

/-! ### Concluding remark: `2431`-avoidance of simple permutations avoiding `{2413, 3412, 3421}` -/

private lemma avoids_perm2431_of_embedding_avoid_tail {π σ : PatternPerm} {n : ℕ} (hn : 4 ≤ n)
    (hσsz : σ.size = n) (e : PatternEmbedding π σ) (hav : π.Avoids perm2431)
    (hn2 : permValAt σ (n - 2) = n - 1)
    (h_all_mem : ∀ u : Fin σ.size, u ∈ e.img ∨
      (u.val = 0 ∧ permValAt σ 0 = n - 2) ∨ (u.val = 1 ∧ permValAt σ 1 = 0) ∨
      u.val = n - 2) :
    σ.Avoids perm2431 := by
  rw [avoids_perm2431_iff]; intro i j k l hij hjk hkl ⟨hli, hik, hkj⟩
  have hi_j : i.val < j.val := hij; have hj_k : j.val < k.val := hjk
  have hk_l : k.val < l.val := hkl; have hl_n : l.val < n := hσsz ▸ l.isLt
  have hj_n : j.val < n := hσsz ▸ j.isLt; have hk_n : k.val < n := hσsz ▸ k.isLt
  have hli' : permValAt σ l.val < permValAt σ i.val := by
    simpa only [Fin.lt_def, val_perm_eq_permValAt] using hli
  have hik' : permValAt σ i.val < permValAt σ k.val := by
    simpa only [Fin.lt_def, val_perm_eq_permValAt] using hik
  have hkj' : permValAt σ k.val < permValAt σ j.val := by
    simpa only [Fin.lt_def, val_perm_eq_permValAt] using hkj
  have chk : ∀ u : Fin σ.size, u = i ∨ u = j ∨ u = k ∨ u = l → u ∈ e.img := fun u hu_ijkl ↦ by
    rcases h_all_mem u with hu | ⟨hu0, h0⟩ | ⟨hu1, h1⟩ | hun2
    · exact hu
    · have hu0_v : permValAt σ u.val = permValAt σ 0 := permValAt_congr hu0
      rcases hu_ijkl with rfl | rfl | rfl | rfl
      · have := permValAt_lt_of_sz hσsz hj_n; have := permValAt_lt_of_sz hσsz hk_n; omega
      all_goals omega
    · have hu1_v : permValAt σ u.val = permValAt σ 1 := permValAt_congr hu1
      rcases hu_ijkl with rfl | rfl | rfl | rfl <;> omega
    · have hun2_v : permValAt σ u.val = permValAt σ (n - 2) := permValAt_congr hun2
      rcases hu_ijkl with rfl | rfl | rfl | rfl
      · have := permValAt_lt_of_sz hσsz hk_n; omega
      · omega
      · have := permValAt_lt_of_sz hσsz hj_n; omega
      · have hi_n : i.val < n := hσsz ▸ i.isLt
        have := permValAt_lt_of_sz hσsz hi_n; omega
  rcases PatternEmbedding.mem_img.mp (chk i (Or.inl rfl)) with ⟨i', rfl⟩
  rcases PatternEmbedding.mem_img.mp (chk j (Or.inr (Or.inl rfl))) with ⟨j', rfl⟩
  rcases PatternEmbedding.mem_img.mp (chk k (Or.inr (Or.inr (Or.inl rfl)))) with ⟨k', rfl⟩
  rcases PatternEmbedding.mem_img.mp (chk l (Or.inr (Or.inr (Or.inr rfl)))) with ⟨l', rfl⟩
  exact (avoids_perm2431_iff π).mp hav i' j' k' l'
    (e.strictMono.lt_iff_lt.mp hij) (e.strictMono.lt_iff_lt.mp hjk) (e.strictMono.lt_iff_lt.mp hkl)
    ⟨(e.perm_apply_lt_iff _ _).mp hli, (e.perm_apply_lt_iff _ _).mp hik,
      (e.perm_apply_lt_iff _ _).mp hkj⟩

/-- Every simple permutation avoiding `{2413, 3412, 3421}` also avoids `2431`. -/
theorem avoids_perm2431_of_mem_fibSimples :
    ∀ {n : ℕ} {σ : PatternPerm}, σ ∈ fibSimples n → σ.Avoids perm2431 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hσ
    by_cases hn6 : 6 ≤ n
    · have hpart := fibSimples_eq_union_fibSet (by omega : 4 ≤ n)
      rw [hpart, Finset.mem_union, Finset.mem_union] at hσ
      rcases hσ with (hA | hB) | hC
      · have hπ := fibMapGA_mem_fibSimples hn6 hA
        have hav := ih (n - 2) (by omega) hπ
        rw [← fibMapFA_fibMapGA hn6 hA]
        rcases val_perm_fibMapFA_of_mem_fibSimples hn6 hπ with ⟨hsz, h0, h1, hsub2, _⟩
        have h0' : permValAt (fibMapFA (fibMapGA σ)) 0 = n - 2 :=
          (permValAt_eq_of_sz hsz (by omega)).trans h0
        have h1' : permValAt (fibMapFA (fibMapGA σ)) 1 = 0 :=
          (permValAt_eq_of_sz hsz (by omega)).trans h1
        have hk_π := fibSimples_valAt_sub_two (by omega) hπ
        have hn2' : permValAt (fibMapFA (fibMapGA σ)) (n - 2) = n - 1 := by
          rw [permValAt_eq_of_sz hsz (by omega), hsub2, val_perm_eq_permValAt]; dsimp
          rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega] at hk_π; omega
        exact avoids_perm2431_of_embedding_avoid_tail (by omega) hsz (embFA _) hav hn2' fun u ↦ by
          by_cases hu2 : 2 ≤ u.val
          · exact Or.inl ((img_embFA _).symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩)
          · rcases (show u.val = 0 ∨ u.val = 1 by omega) with hu0 | hu1
            · exact Or.inr (Or.inl ⟨hu0, h0'⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hu1, h1'⟩))
      · have hπ := fibMapGB_mem_fibSimples hn6 hB
        have hav := ih (n - 2) (by omega) hπ
        rw [← fibMapFB_fibMapGB hn6 hB]
        rcases val_perm_fibMapFB_of_size hn6 (mem_fibSimples.mp hπ).1 with ⟨hsz, h0, _, hn2, _⟩
        have h0' : permValAt (fibMapFB (fibMapGB σ)) 0 = n - 2 :=
          (permValAt_eq_of_sz hsz (by omega)).trans h0
        have hn2' : permValAt (fibMapFB (fibMapGB σ)) (n - 2) = n - 1 :=
          (permValAt_eq_of_sz hsz (by omega)).trans hn2
        exact avoids_perm2431_of_embedding_avoid_tail (by omega) hsz (embFB _) hav hn2' fun u ↦ by
          by_cases hu0 : u.val = 0
          · exact Or.inr (Or.inl ⟨hu0, h0'⟩)
          · by_cases hun2 : u.val = n - 2
            · exact Or.inr (Or.inr (Or.inr hun2))
            · refine Or.inl ((img_embFB _).symm ▸
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, ?_⟩)
              exact fun h ↦ hun2 (h.trans (congrArg (· - 2) hsz))
      · have hπB := fibMapGC_mem_fibSetB hn6 hC
        have hπS := (mem_fibSetB.mp hπB).1
        have hav := ih (n - 1) (by omega) hπS
        rw [← fibMapFC_fibMapGC hn6 hC]
        rcases val_perm_fibMapFC_of_size hn6 (mem_fibSimples.mp hπS).1 with ⟨hsz, _, h1, hmid⟩
        have h1' : permValAt (fibMapFC (fibMapGC σ)) 1 = 0 :=
          (permValAt_eq_of_sz hsz (by omega)).trans h1
        have hk_π := fibSimples_valAt_sub_two (by omega) hπS
        have hn2' : permValAt (fibMapFC (fibMapGC σ)) (n - 2) = n - 1 := by
          have hsh := hmid (n - 3) (by omega) (by omega)
          have hidx : permValAt (fibMapFC (fibMapGC σ)) (n - 2) =
              permValAt (fibMapFC (fibMapGC σ)) (n - 3 + 1) := permValAt_congr (by omega)
          rw [hidx, permValAt_eq_of_sz hsz (by omega), hsh, val_perm_eq_permValAt]; dsimp
          rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega] at hk_π; omega
        exact avoids_perm2431_of_embedding_avoid_tail (by omega) hsz (embFC _) hav hn2' fun u ↦ by
          by_cases hu1 : u.val = 1
          · exact Or.inr (Or.inr (Or.inl ⟨hu1, h1'⟩))
          · exact Or.inl ((img_embFC _).symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩)
    · by_cases hn4 : n < 4
      · have hsz := (mem_fibSimples.mp hσ).1
        rw [avoids_perm2431_iff]; intro i j k l hij hjk hkl _
        have : i.val < j.val := hij; have : j.val < k.val := hjk
        have : k.val < l.val := hkl; have : l.val < n := hsz ▸ l.isLt; omega
      · rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
        · rw [fibSimples_four, Finset.mem_singleton] at hσ; subst hσ; decide
        · rw [fibSimples_five, Finset.mem_singleton] at hσ; subst hσ; decide

/-- Adjoining `2431` to `{2413, 3412, 3421}` leaves the set of simple avoiders unchanged for
every length `n`: $Av_n^S(2413, 2431, 3412, 3421) = Av_n^S(2413, 3412, 3421)$. -/
theorem simpleAvoidsFinsetOfSize_insert_perm2431 (n : ℕ) :
    simpleAvoidsFinsetOfSize n (insert perm2431 fibBasis) = fibSimples n := by
  ext σ; simp only [mem_simpleAvoidsFinsetOfSize, mem_fibSimples, avoidsFinset_iff,
    Finset.mem_insert, forall_eq_or_imp]
  exact ⟨fun ⟨hsz, ⟨_, hav⟩, hsimp⟩ ↦ ⟨hsz, hav, hsimp⟩, fun ⟨hsz, hav, hsimp⟩ ↦
    ⟨hsz, ⟨avoids_perm2431_of_mem_fibSimples
      (mem_fibSimples.mpr ⟨hsz, (avoidsFinset_iff _ _).mpr hav, hsimp⟩), hav⟩, hsimp⟩⟩

end Papers.arxiv_2101_12061
