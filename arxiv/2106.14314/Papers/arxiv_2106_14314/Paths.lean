module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.Preliminaries

/-!
# Truncated Metric Dimension of Paths

This module formalizes Theorem 3.1 and Corollary 3.1 of Richard C. Tillquist, Rafael M. Frongillo,
and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`):

1. **Path formula (`Papers.arxiv_2106_14314.pathTruncatedMetricDimFormula`,
   `Papers.arxiv_2106_14314.maxPathLen`,
   `Papers.arxiv_2106_14314.truncatedMetricDim_pathGraph`)**: for all $n, k > 0$, writing
   $m = \lfloor n / (3k + 2) \rfloor$,
   $$\beta_k(P_n) = \begin{cases}
     1, & n = 1, \\
     2m, & n \bmod (3k + 2) \in \{0, 1\}, \\
     2m + 1, & n \bmod (3k + 2) \in \{2, \dots, k + 2\}, \\
     2m + 2, & n \bmod (3k + 2) \in \{k + 3, \dots, 3k + 1\}.
   \end{cases}$$
2. **Characterization of $\beta_k(G) = 1$
   (`Papers.arxiv_2106_14314.truncatedMetricDim_eq_one_iff_nonempty_iso_pathGraph`)**: for
   $k > 0$ and a finite connected graph $G$, $\beta_k(G) = 1$ if and only if $G \cong P_n$ for
   some $n \le k + 2$.

## Main declarations

* `Papers.arxiv_2106_14314.pathTruncatedMetricDimFormula`,
  `Papers.arxiv_2106_14314.maxPathLen`,
  `Papers.arxiv_2106_14314.pathTruncatedMetricDimFormula_le_iff`.
* `Papers.arxiv_2106_14314.truncatedMetricDim_pathGraph`.
* `Papers.arxiv_2106_14314.truncatedMetricDim_eq_one_iff_nonempty_iso_pathGraph`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Theorem 3.1 (``):
    `Papers.arxiv_2106_14314.pathTruncatedMetricDimFormula`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_pathGraph`.
  * Corollary 3.1 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_one_iff_nonempty_iso_pathGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Formula and Maximum Resolvable Path Length -/

/-- The closed-form expression for $\beta_k(P_n)$ from Theorem 3.1: for $m = n / (3k + 2)$ and
$r = n \bmod (3k + 2)$, equal to `1` if $n = 1$, `2 * m` if $r \le 1$, `2 * m + 1` if
$2 \le r \le k + 2$, and `2 * m + 2` otherwise. -/
def pathTruncatedMetricDimFormula (n k : ℕ) : ℕ :=
  if n = 1 then 1
  else
    let m := n / (3 * k + 2)
    let r := n % (3 * k + 2)
    if r ≤ 1 then 2 * m
    else if r ≤ k + 2 then 2 * m + 1
    else 2 * m + 2

/-- Definitional expansion of `Papers.arxiv_2106_14314.pathTruncatedMetricDimFormula`. -/
theorem pathTruncatedMetricDimFormula_def (n k : ℕ) :
    pathTruncatedMetricDimFormula n k =
      if n = 1 then 1
      else
        let m := n / (3 * k + 2)
        let r := n % (3 * k + 2)
        if r ≤ 1 then 2 * m
        else if r ≤ k + 2 then 2 * m + 1
        else 2 * m + 2 := by rfl

/-- The maximum order $n$ of a path $P_n$ admitting a $k$-truncated resolving set of size $s$:
`0` if $s = 0$, $(3k + 2)(s / 2) + 1$ if $s > 0$ is even, and $(3k + 2)(s / 2) + k + 2$ if $s$ is
odd. -/
def maxPathLen (k s : ℕ) : ℕ :=
  if s = 0 then 0
  else if s % 2 = 0 then (3 * k + 2) * (s / 2) + 1
  else (3 * k + 2) * (s / 2) + k + 2

/-- Definitional expansion of `Papers.arxiv_2106_14314.maxPathLen`. -/
theorem maxPathLen_def (k s : ℕ) :
    maxPathLen k s =
      if s = 0 then 0
      else if s % 2 = 0 then (3 * k + 2) * (s / 2) + 1
      else (3 * k + 2) * (s / 2) + k + 2 := by rfl

/-- Exact threshold characterization of `pathTruncatedMetricDimFormula n k = 1` for `n, k > 0`. -/
theorem pathTruncatedMetricDimFormula_eq_one_iff {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    pathTruncatedMetricDimFormula n k = 1 ↔ n ≤ k + 2 := by
  rw [pathTruncatedMetricDimFormula_def]
  set m := n / (3 * k + 2)
  set r := n % (3 * k + 2)
  have hdiv : n = (3 * k + 2) * m + r := (Nat.div_add_mod n (3 * k + 2)).symm
  have hmod : r < 3 * k + 2 := Nat.mod_lt n (by omega)
  by_cases h1 : n = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hnr : n = r := by rw [hdiv, hm0]; simp
      split_ifs <;> omega
    · have hge : 3 * k + 2 ≤ (3 * k + 2) * m := by nlinarith
      split_ifs <;> omega

/-- Equivalence between the path formula and `maxPathLen`: for `k, s > 0` and any `n : ℕ`,
`pathTruncatedMetricDimFormula n k ≤ s ↔ n ≤ maxPathLen k s`. -/
theorem pathTruncatedMetricDimFormula_le_iff {n k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    pathTruncatedMetricDimFormula n k ≤ s ↔ n ≤ maxPathLen k s := by
  rw [pathTruncatedMetricDimFormula_def, maxPathLen_def]
  set m := n / (3 * k + 2)
  set r := n % (3 * k + 2)
  have hdiv : n = (3 * k + 2) * m + r := (Nat.div_add_mod n (3 * k + 2)).symm
  have hmod : r < 3 * k + 2 := Nat.mod_lt n (by omega)
  have hs0 : s ≠ 0 := by omega
  simp only [hs0, ↓reduceIte]
  by_cases h1 : n = 1
  · simp only [h1, ↓reduceIte]
    have hge1 : 1 ≤ maxPathLen k s := by
      rw [maxPathLen_def]; simp only [hs0, ↓reduceIte]
      split_ifs with hse
      · omega
      · omega
    rw [maxPathLen_def] at hge1; simp only [hs0, ↓reduceIte] at hge1
    split_ifs <;> omega
  · simp only [h1, ↓reduceIte]
    have hmul_le : ∀ a b : ℕ, a ≤ b → (3 * k + 2) * a ≤ (3 * k + 2) * b :=
      fun _ _ h ↦ Nat.mul_le_mul_left _ h
    have hmul_lt : ∀ a b : ℕ, a < b → (3 * k + 2) * a + (3 * k + 2) ≤ (3 * k + 2) * b :=
      fun a b h ↦ by nlinarith
    by_cases hr1 : r ≤ 1
    · simp only [hr1, ↓reduceIte]
      split_ifs with hse
      · constructor <;> intro h
        · have := hmul_le m (s / 2) (by omega); omega
        · by_contra hgt; have := hmul_lt (s / 2) m (by omega); omega
      · constructor <;> intro h
        · have := hmul_le m (s / 2) (by omega); omega
        · by_contra hgt; have := hmul_lt (s / 2) m (by omega); omega
    · simp only [hr1, ↓reduceIte]
      by_cases hr2 : r ≤ k + 2
      · simp only [hr2, ↓reduceIte]
        split_ifs with hse
        · constructor <;> intro h
          · have := hmul_lt m (s / 2) (by omega); omega
          · by_contra hgt; have := hmul_le (s / 2) m (by omega); omega
        · constructor <;> intro h
          · have := hmul_le m (s / 2) (by omega); omega
          · by_contra hgt; have := hmul_lt (s / 2) m (by omega); omega
      · simp only [hr2, ↓reduceIte]
        split_ifs with hse
        · constructor <;> intro h
          · have := hmul_lt m (s / 2) (by omega); omega
          · by_contra hgt; have := hmul_le (s / 2) m (by omega); omega
        · constructor <;> intro h
          · have := hmul_lt m (s / 2) (by omega); omega
          · by_contra hgt; have := hmul_le (s / 2) m (by omega); omega

/-! ### Lower Bound via Sorted-Gap Induction -/

private lemma pairwise_lt_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  rw [List.Nodup] at hnd
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

/-- Strong inductive lower bound on any sorted list `L` of `k`-truncated resolving coordinates in
`[0, n)`: `n ≤ maxPathLen k L.length`, and `n + 1 ≤ maxPathLen k L.length` when every vertex in
`[0, n)` lies within distance `k` of some element of `L`. -/
private lemma path_lower_bound_sorted (k : ℕ) (hk : 0 < k) :
    ∀ s : ℕ, ∀ (L : List ℕ) (n : ℕ),
      L.length = s → 0 < s →
      L.Pairwise (· < ·) →
      (∀ r ∈ L, r < n) →
      (∀ x y : ℕ, x < n → y < n →
        (∀ r ∈ L, min ((x - r) + (r - x)) (k + 1) = min ((y - r) + (r - y)) (k + 1)) → x = y) →
      ((∀ x < n, ∃ r ∈ L, (x - r) + (r - x) ≤ k) → n + 1 ≤ maxPathLen k s) ∧
      n ≤ maxPathLen k s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro L n hlen hs hpw hlt hres
    have huncov_uniq : ∀ x y : ℕ, x < n → y < n →
        (∀ r ∈ L, k + 1 ≤ (x - r) + (r - x)) →
        (∀ r ∈ L, k + 1 ≤ (y - r) + (r - y)) → x = y := fun x y hx hy hux huy ↦
      hres x y hx hy fun r hr ↦ by rw [min_eq_right (hux r hr), min_eq_right (huy r hr)]
    have hpair_close : ∀ r ∈ L, 0 < r → r + 1 < n →
        ∃ r' ∈ L, r' ≠ r ∧ (r - r') + (r' - r) ≤ k + 1 := by
      intro r hr hr0 hr1
      by_contra hfar; push Not at hfar
      have hcoll : r - 1 = r + 1 := hres (r - 1) (r + 1) (by omega) hr1 fun r' hr' ↦ by
        by_cases heq : r' = r
        · subst heq; omega
        · have := hfar r' hr' heq; omega
      omega
    match L with
    | [] => simp at hlen; omega
    | [r₀] =>
      simp only [List.length_singleton] at hlen; subst hlen
      have hr0 : r₀ < n := hlt r₀ (by simp)
      have hmax1 : maxPathLen k 1 = k + 2 := by simp [maxPathLen_def]
      rw [hmax1]
      have hbdry : r₀ = 0 ∨ r₀ + 1 = n := by
        by_contra h; push Not at h
        obtain ⟨r', hr', hne, -⟩ := hpair_close r₀ (by simp) (by omega) (by omega)
        exact hne (List.mem_singleton.mp hr')
      constructor
      · intro hcov
        rcases hbdry with rfl | hr_end
        · by_contra hgt; obtain ⟨r', hr', hd⟩ := hcov (k + 1) (by omega)
          have hrr := List.mem_singleton.mp hr'; subst hrr; omega
        · by_contra hgt; obtain ⟨r', hr', hd⟩ := hcov 0 (by omega)
          have hrr := List.mem_singleton.mp hr'; subst hrr; omega
      · rcases hbdry with rfl | hr_end
        · by_contra hgt
          have := huncov_uniq (k + 1) (k + 2) (by omega) (by omega)
            (fun r hr ↦ by have hrr := List.mem_singleton.mp hr; subst hrr; omega)
            (fun r hr ↦ by have hrr := List.mem_singleton.mp hr; subst hrr; omega)
          omega
        · by_contra hgt
          have := huncov_uniq 0 1 (by omega) (by omega)
            (fun r hr ↦ by have hrr := List.mem_singleton.mp hr; subst hrr; omega)
            (fun r hr ↦ by have hrr := List.mem_singleton.mp hr; subst hrr; omega)
          omega
    | [r₀, r₁] =>
      simp only [List.length_cons, List.length_nil] at hlen; subst hlen
      have hr01 : r₀ < r₁ := by simpa using hpw
      have hr1n : r₁ < n := hlt r₁ (by simp)
      have hmax2 : maxPathLen k 2 = 3 * k + 3 := by simp [maxPathLen_def]
      rw [hmax2]
      by_cases hgap : r₁ - r₀ ≤ k + 1
      · constructor
        · intro hcov
          have h0 : r₀ ≤ k := by
            by_contra hgt; obtain ⟨r, hr, hd⟩ := hcov 0 (by omega)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> omega
          have h1 : n ≤ r₁ + k + 1 := by
            by_contra hgt; obtain ⟨r, hr, hd⟩ := hcov (n - 1) (by omega)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> omega
          omega
        · by_contra hgt
          by_cases h0 : k + 2 ≤ r₀
          · have := huncov_uniq 0 1 (by omega) (by omega)
              (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                             rcases hr with rfl | rfl <;> omega)
              (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                             rcases hr with rfl | rfl <;> omega)
            omega
          · by_cases h1 : r₁ + k + 3 ≤ n
            · have := huncov_uniq (n - 2) (n - 1) (by omega) (by omega)
                (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                               rcases hr with rfl | rfl <;> omega)
                (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                               rcases hr with rfl | rfl <;> omega)
              omega
            · have := huncov_uniq 0 (n - 1) (by omega) (by omega)
                (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                               rcases hr with rfl | rfl <;> omega)
                (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                               rcases hr with rfl | rfl <;> omega)
              omega
      · have hr0_zero : r₀ = 0 := by
          by_contra hne
          obtain ⟨r', hr', hne', hd⟩ := hpair_close r₀ (by simp) (by omega) (by omega)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl
          · exact hne' rfl
          · omega
        have hr1_end : r₁ + 1 = n := by
          by_contra hne
          obtain ⟨r', hr', hne', hd⟩ := hpair_close r₁ (by simp) (by omega) (by omega)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl
          · omega
          · exact hne' rfl
        constructor
        · intro hcov; by_contra hgt
          obtain ⟨r, hr, hd⟩ := hcov (k + 1) (by omega)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> omega
        · by_contra hgt
          have := huncov_uniq (k + 1) (k + 2) (by omega) (by omega)
            (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                           rcases hr with rfl | rfl <;> omega)
            (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                           rcases hr with rfl | rfl <;> omega)
          omega
    | r₀ :: r₁ :: r₂ :: rest =>
      have hpw' : (r₂ :: rest).Pairwise (· < ·) :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
      have hr0_lt : ∀ r ∈ r₁ :: r₂ :: rest, r₀ < r := (List.pairwise_cons.mp hpw).1
      have hr1_lt : ∀ r ∈ r₂ :: rest, r₁ < r :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1
      have hr01 : r₀ < r₁ := hr0_lt r₁ (by simp)
      have hr12 : r₁ < r₂ := hr1_lt r₂ (by simp)
      have hr2n : r₂ < n := hlt r₂ (by simp)
      let c : ℕ := min (r₁ + k + 1) r₂
      have hc_le_r2 : c ≤ r₂ := min_le_right _ _
      have hc_le_add : c ≤ r₁ + k + 1 := min_le_left _ _
      have hca_all : ∀ a ∈ r₂ :: rest, c ≤ a := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | hrest
        · exact hc_le_r2
        · exact le_trans hc_le_r2 (le_of_lt ((List.pairwise_cons.mp hpw').1 a hrest))
      let L' : List ℕ := (r₂ :: rest).map (· - c)
      have hL'_len : L'.length = s - 2 := by
        simp only [L', List.length_map, List.length_cons] at hlen ⊢; omega
      have hL'_pw : L'.Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hpw'.imp_of_mem fun {a b} ha _ hab ↦ by have := hca_all a ha; omega
      have hL'_lt : ∀ r ∈ L', r < n - c := by
        intro r hr; rw [List.mem_map] at hr; obtain ⟨a, ha, rfl⟩ := hr
        have := hlt a (by simp [ha]); have := hca_all a ha; omega
      have hL'_res : ∀ x y : ℕ, x < n - c → y < n - c →
          (∀ r ∈ L', min ((x - r) + (r - x)) (k + 1) = min ((y - r) + (r - y)) (k + 1)) →
          x = y := by
        intro x y hx hy heq
        have hEq_shift : ∀ a ∈ r₂ :: rest,
            min (((x + c) - a) + (a - (x + c))) (k + 1) =
              min (((y + c) - a) + (a - (y + c))) (k + 1) := by
          intro a ha
          have hca := hca_all a ha
          have h1 := heq (a - c) (List.mem_map.mpr ⟨a, ha, rfl⟩)
          have hax : (x - (a - c)) + ((a - c) - x) = ((x + c) - a) + (a - (x + c)) := by omega
          have hay : (y - (a - c)) + ((a - c) - y) = ((y + c) - a) + (a - (y + c)) := by omega
          rwa [hax, hay] at h1
        have hxy_add : x + c = y + c := by
          rcases le_total (r₁ + k + 1) r₂ with hle | hle
          · have hc_eq : c = r₁ + k + 1 := min_eq_left hle
            refine hres (x + c) (y + c) (by omega) (by omega) fun a ha ↦ ?_
            rcases List.mem_cons.mp ha with rfl | ha'
            · rw [min_eq_right (by omega), min_eq_right (by omega)]
            · rcases List.mem_cons.mp ha' with rfl | ha''
              · rw [min_eq_right (by omega), min_eq_right (by omega)]
              · exact hEq_shift a ha''
          · have hc_eq : c = r₂ := min_eq_right hle
            have hr2_eq := hEq_shift r₂ (by simp)
            by_cases hxk : x ≤ k
            · omega
            · by_cases hyk : y ≤ k
              · omega
              · refine hres (x + c) (y + c) (by omega) (by omega) fun a ha ↦ ?_
                rcases List.mem_cons.mp ha with rfl | ha'
                · rw [min_eq_right (by omega), min_eq_right (by omega)]
                · rcases List.mem_cons.mp ha' with rfl | ha''
                  · rw [min_eq_right (by omega), min_eq_right (by omega)]
                  · exact hEq_shift a ha''
        omega
      have hs_ge3 : 3 ≤ s := by simp only [List.length_cons] at hlen; omega
      have hIH := ih (s - 2) (by omega) L' (n - c) hL'_len (by omega) hL'_pw hL'_lt hL'_res
      have hstep_max : maxPathLen k s = maxPathLen k (s - 2) + (3 * k + 2) := by
        simp only [maxPathLen_def]
        have hs0 : s ≠ 0 := by omega
        have hs20 : s - 2 ≠ 0 := by omega
        have hmod_eq : (s - 2) % 2 = s % 2 := by omega
        have hs2_div : (s - 2) / 2 + 1 = s / 2 := by omega
        simp only [hs0, hs20, hmod_eq, ↓reduceIte]
        split_ifs <;> nlinarith
      have hcov_of_left_uncov :
          (∃ u < c, ∀ r ∈ r₀ :: r₁ :: r₂ :: rest, k + 1 ≤ (u - r) + (r - u)) →
          ∀ x < n - c, ∃ r ∈ L', (x - r) + (r - x) ≤ k := by
        rintro ⟨u, huc, hu_uncov⟩ x hx
        by_contra hnot; push Not at hnot
        have hx_uncov : ∀ r ∈ r₀ :: r₁ :: r₂ :: rest,
            k + 1 ≤ ((x + c) - r) + (r - (x + c)) := by
          intro r hr
          rcases List.mem_cons.mp hr with hr0 | hr'
          · subst hr0
            rcases le_total (r₁ + k + 1) r₂ with hle | hle
            · have : c = r₁ + k + 1 := min_eq_left hle; omega
            · have hc_eq : c = r₂ := min_eq_right hle
              have := hnot 0 (List.mem_map.mpr ⟨r₂, by simp, by omega⟩); omega
          · rcases List.mem_cons.mp hr' with hr1 | hr''
            · rw [hr1]
              rcases le_total (r₁ + k + 1) r₂ with hle | hle
              · have : c = r₁ + k + 1 := min_eq_left hle; omega
              · have hc_eq : c = r₂ := min_eq_right hle
                have := hnot 0 (List.mem_map.mpr ⟨r₂, by simp, by omega⟩); omega
            · have hca := hca_all r hr''
              have := hnot (r - c) (List.mem_map.mpr ⟨r, hr'', rfl⟩); omega
        have := huncov_uniq u (x + c) (by omega) (by omega) hu_uncov hx_uncov
        omega
      have hcov_shift :
          (∀ x < n, ∃ r ∈ r₀ :: r₁ :: r₂ :: rest, (x - r) + (r - x) ≤ k) →
          ∀ x < n - c, ∃ r ∈ L', (x - r) + (r - x) ≤ k := by
        intro hcov x hx
        obtain ⟨r, hr, hd⟩ := hcov (x + c) (by omega)
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨0, List.mem_map.mpr ⟨r₂, by simp, by omega⟩, by omega⟩
        · rcases List.mem_cons.mp hr' with rfl | hr''
          · exact ⟨0, List.mem_map.mpr ⟨r₂, by simp, by omega⟩, by omega⟩
          · have hca := hca_all r hr''
            exact ⟨r - c, List.mem_map.mpr ⟨r, hr'', rfl⟩, by omega⟩
      by_cases hgap : r₁ - r₀ ≤ k + 1
      · have hr0_le : r₀ ≤ k + 1 := by
          by_contra hgt
          have := huncov_uniq 0 1 (by omega) (by omega)
            (fun r hr ↦ by rcases List.mem_cons.mp hr with rfl | hr'
                           · omega
                           · have := hr0_lt r hr'; omega)
            (fun r hr ↦ by rcases List.mem_cons.mp hr with rfl | hr'
                           · omega
                           · have := hr0_lt r hr'; omega)
          omega
        by_cases hr0_eq : r₀ = k + 1
        · have hu0 : ∃ u < c, ∀ r ∈ r₀ :: r₁ :: r₂ :: rest, k + 1 ≤ (u - r) + (r - u) := by
            refine ⟨0, by omega, fun r hr ↦ ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · omega
            · have := hr0_lt r hr'; omega
          constructor
          · intro hcov; obtain ⟨r, hr, hd⟩ := hcov 0 (by omega)
            rcases List.mem_cons.mp hr with rfl | hr'
            · omega
            · have := hr0_lt r hr'; omega
          · have := hIH.1 (hcov_of_left_uncov hu0); omega
        · constructor
          · intro hcov; have := hIH.1 (hcov_shift hcov); omega
          · have := hIH.2; omega
      · have hr0_zero : r₀ = 0 := by
          by_contra hne
          obtain ⟨r', hr', hne', hd⟩ := hpair_close r₀ (by simp) (by omega) (by omega)
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact hne' rfl
          · rcases List.mem_cons.mp hr'' with rfl | hr'''
            · omega
            · have := hr1_lt r' hr'''; omega
        have hr1_le : r₁ ≤ 2 * k + 2 := by
          by_contra hgt
          have := huncov_uniq (k + 1) (k + 2) (by omega) (by omega)
            (fun r hr ↦ by rcases List.mem_cons.mp hr with rfl | hr'
                           · omega
                           · rcases List.mem_cons.mp hr' with rfl | hr''
                             · omega
                             · have := hr1_lt r hr''; omega)
            (fun r hr ↦ by rcases List.mem_cons.mp hr with rfl | hr'
                           · omega
                           · rcases List.mem_cons.mp hr' with rfl | hr''
                             · omega
                             · have := hr1_lt r hr''; omega)
          omega
        by_cases hr1_eq : r₁ = 2 * k + 2
        · have huk : ∃ u < c, ∀ r ∈ r₀ :: r₁ :: r₂ :: rest, k + 1 ≤ (u - r) + (r - u) := by
            refine ⟨k + 1, by omega, fun r hr ↦ ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · omega
            · rcases List.mem_cons.mp hr' with rfl | hr''
              · omega
              · have := hr1_lt r hr''; omega
          constructor
          · intro hcov; obtain ⟨r, hr, hd⟩ := hcov (k + 1) (by omega)
            rcases List.mem_cons.mp hr with rfl | hr'
            · omega
            · rcases List.mem_cons.mp hr' with rfl | hr''
              · omega
              · have := hr1_lt r hr''; omega
          · have := hIH.1 (hcov_of_left_uncov huk); omega
        · constructor
          · intro hcov; have := hIH.1 (hcov_shift hcov); omega
          · have := hIH.2; omega

private lemma pathTruncatedMetricDimFormula_le_truncatedMetricDim_pathGraph {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) :
    pathTruncatedMetricDimFormula n k ≤ truncatedMetricDim (pathGraph n) k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (pathGraph n).Connected := ⟨preconnected_pathGraph n⟩
  refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
  rw [isTruncatedResolving_iff_dist hconn] at hR
  have hs : 0 < R.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hR.1)
  rw [pathTruncatedMetricDimFormula_le_iff hk hs]
  let S : Finset ℕ := R.image Fin.val
  have hScard : S.card = R.card := Finset.card_image_of_injective R Fin.val_injective
  let L : List ℕ := S.sort (· ≤ ·)
  have hLlen : L.length = R.card := by rw [Finset.length_sort, hScard]
  have hLpw : L.Pairwise (· < ·) := pairwise_lt_sort S
  have hLlt : ∀ r ∈ L, r < n := by
    intro r hr; rw [Finset.mem_sort] at hr
    rcases Finset.mem_image.mp hr with ⟨v, -, rfl⟩; exact v.isLt
  have hLres : ∀ x y : ℕ, x < n → y < n →
      (∀ r ∈ L, min ((x - r) + (r - x)) (k + 1) = min ((y - r) + (r - y)) (k + 1)) → x = y := by
    intro x y hx hy heq
    have hEq : (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ := hR.2 fun r hr ↦ by
      have hrL : r.val ∈ L := by
        rw [Finset.mem_sort]; exact Finset.mem_image.mpr ⟨r, Finset.mem_coe.mp hr, rfl⟩
      simpa only [truncatedDist_def, dist_pathGraph] using heq r.val hrL
    exact congrArg Fin.val hEq
  rw [← hLlen]
  exact (path_lower_bound_sorted k hk L.length L n rfl (by omega) hLpw hLlt hLres).2

/-! ### Explicit Block Construction and Upper Bound -/

/-- The periodic block resolving set $R'$ of size $2m$ ($m = \lfloor n / (3k + 2) \rfloor$)
selecting indices $(3k + 2)b + k$ and $(3k + 2)b + 2k + 1$ in each full block $0 \le b < m$. -/
def pathBlockResolving (n k : ℕ) : Finset (Fin n) :=
  let m := n / (3 * k + 2)
  (Finset.range m).biUnion fun b ↦
    if h : (3 * k + 2) * b + 2 * k + 1 < n then
      {⟨(3 * k + 2) * b + k, by omega⟩, ⟨(3 * k + 2) * b + 2 * k + 1, h⟩}
    else ∅

/-- Definitional expansion of `Papers.arxiv_2106_14314.pathBlockResolving`. -/
theorem pathBlockResolving_def (n k : ℕ) :
    pathBlockResolving n k =
      (Finset.range (n / (3 * k + 2))).biUnion fun b ↦
        if h : (3 * k + 2) * b + 2 * k + 1 < n then
          {⟨(3 * k + 2) * b + k, by omega⟩, ⟨(3 * k + 2) * b + 2 * k + 1, h⟩}
        else ∅ := by rfl

/-- Any block index `b < n / (3 * k + 2)` keeps the right block landmark strictly below `n`. -/
theorem block_idx_lt {n k b : ℕ} (hb : b < n / (3 * k + 2)) :
    (3 * k + 2) * b + 2 * k + 1 < n := by
  have h1 : (3 * k + 2) * (b + 1) ≤ (3 * k + 2) * (n / (3 * k + 2)) :=
    Nat.mul_le_mul_left _ hb
  have h2 : (3 * k + 2) * (n / (3 * k + 2)) ≤ n := Nat.mul_div_le n (3 * k + 2)
  nlinarith

/-- Cardinality of `pathBlockResolving n k` is `2 * (n / (3 * k + 2))`. -/
theorem card_pathBlockResolving {n k : ℕ} (hk : 0 < k) :
    (pathBlockResolving n k).card = 2 * (n / (3 * k + 2)) := by
  rw [pathBlockResolving_def]
  set m := n / (3 * k + 2)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) fun b ↦
      if h : (3 * k + 2) * b + 2 * k + 1 < n then
        ({⟨(3 * k + 2) * b + k, by omega⟩, ⟨(3 * k + 2) * b + 2 * k + 1, h⟩} : Finset (Fin n))
      else ∅ := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
    have h1 := block_idx_lt hb₁
    have h2 := block_idx_lt hb₂
    change Disjoint (if h : _ then _ else _) (if h : _ then _ else _)
    simp only [h1, h2, ↓reduceDIte, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (3 * k + 2) * (b₁ + 1) ≤ (3 * k + 2) * b₂ := Nat.mul_le_mul_left _ hlt
      rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂ <;> nlinarith
    · have : (3 * k + 2) * (b₂ + 1) ≤ (3 * k + 2) * b₁ := Nat.mul_le_mul_left _ hgt
      rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂ <;> nlinarith
  rw [Finset.card_biUnion hdisj]
  have hsum : ∀ b ∈ Finset.range m,
      (if h : (3 * k + 2) * b + 2 * k + 1 < n then
        ({⟨(3 * k + 2) * b + k, by omega⟩, ⟨(3 * k + 2) * b + 2 * k + 1, h⟩} : Finset (Fin n))
      else ∅).card = 2 := by
    intro b hb
    rw [Finset.mem_range] at hb
    simp only [block_idx_lt hb, ↓reduceDIte]
    rw [Finset.card_pair]
    simp only [ne_eq, Fin.ext_iff]; omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- Left landmark `(3 * k + 2) * b + k` of block `b` belongs to `pathBlockResolving n k`. -/
theorem mem_pathBlockResolving_left {n k b : ℕ} (hb : b < n / (3 * k + 2)) :
    (⟨(3 * k + 2) * b + k, by have := block_idx_lt hb; omega⟩ : Fin n) ∈
      pathBlockResolving n k := by
  rw [pathBlockResolving_def, Finset.mem_biUnion]
  exact ⟨b, Finset.mem_range.mpr hb, by simp [block_idx_lt hb]⟩

/-- Right landmark `(3 * k + 2) * b + 2 * k + 1` of block `b` belongs to
`pathBlockResolving n k`. -/
theorem mem_pathBlockResolving_right {n k b : ℕ} (hb : b < n / (3 * k + 2)) :
    (⟨(3 * k + 2) * b + 2 * k + 1, block_idx_lt hb⟩ : Fin n) ∈ pathBlockResolving n k := by
  rw [pathBlockResolving_def, Finset.mem_biUnion]
  exact ⟨b, Finset.mem_range.mpr hb, by simp [block_idx_lt hb]⟩

private lemma block_pair_resolves {n k b : ℕ} (hk : 0 < k) (hb : b < n / (3 * k + 2))
    {u v : Fin n} (hu_lo : (3 * k + 2) * b ≤ u.val) (hu_hi : u.val < (3 * k + 2) * (b + 1))
    (heq : ∀ r ∈ pathBlockResolving n k,
      truncatedDist (pathGraph n) k u r = truncatedDist (pathGraph n) k v r) : u = v := by
  have h1 := block_idx_lt hb
  let rL : Fin n := ⟨(3 * k + 2) * b + k, by omega⟩
  let rR : Fin n := ⟨(3 * k + 2) * b + 2 * k + 1, h1⟩
  have hL := heq rL (mem_pathBlockResolving_left hb)
  have hR := heq rR (mem_pathBlockResolving_right hb)
  simp only [truncatedDist_def, dist_pathGraph, rL, rR] at hL hR
  have hmul : (3 * k + 2) * (b + 1) = (3 * k + 2) * b + (3 * k + 2) := by ring
  rw [hmul] at hu_hi
  exact Fin.ext (by omega)

private lemma truncatedMetricDim_pathGraph_le_formula {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    truncatedMetricDim (pathGraph n) k ≤ pathTruncatedMetricDimFormula n k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (pathGraph n).Connected := ⟨preconnected_pathGraph n⟩
  rw [pathTruncatedMetricDimFormula_def]
  by_cases h1 : n = 1
  · subst h1; simp [truncatedMetricDim_subsingleton]
  simp only [h1, ↓reduceIte]
  set m := n / (3 * k + 2)
  set r := n % (3 * k + 2)
  have hdiv : n = (3 * k + 2) * m + r := (Nat.div_add_mod n (3 * k + 2)).symm
  have hr_lt : r < 3 * k + 2 := Nat.mod_lt n (by omega)
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ↓reduceIte]
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmp
      · simp [hm0] at hdiv; omega
      · exact hmp
    refine (truncatedMetricDim_le_of_isTruncatedResolving (R := pathBlockResolving n k) ?_).trans_eq
      (card_pathBlockResolving hk)
    rw [isTruncatedResolving_iff_dist hconn]
    refine ⟨⟨_, Finset.mem_coe.mpr (mem_pathBlockResolving_left hm_pos)⟩, fun u v heq ↦ ?_⟩
    by_cases hu : u.val < (3 * k + 2) * m
    · exact block_pair_resolves hk (Nat.div_lt_of_lt_mul hu)
        (Nat.mul_div_le u.val (3 * k + 2)) (by
          have := Nat.lt_div_mul_add (a := u.val) (b := 3 * k + 2) (by omega); nlinarith)
        (fun w hw ↦ heq w (Finset.mem_coe.mpr hw))
    · by_cases hv : v.val < (3 * k + 2) * m
      · exact (block_pair_resolves hk (Nat.div_lt_of_lt_mul hv)
          (Nat.mul_div_le v.val (3 * k + 2)) (by
            have := Nat.lt_div_mul_add (a := v.val) (b := 3 * k + 2) (by omega); nlinarith)
          (fun w hw ↦ (heq w (Finset.mem_coe.mpr hw)).symm)).symm
      · exact Fin.ext (by omega)
  · simp only [hr1, ↓reduceIte]
    by_cases hr2 : r ≤ k + 2
    · simp only [hr2, ↓reduceIte]
      let p : Fin n := ⟨n - 1, by omega⟩
      let R : Finset (Fin n) := insert p (pathBlockResolving n k)
      have hcard : R.card ≤ 2 * m + 1 :=
        (Finset.card_insert_le p _).trans (by rw [card_pathBlockResolving hk])
      refine (truncatedMetricDim_le_of_isTruncatedResolving (R := R) ?_).trans hcard
      rw [isTruncatedResolving_iff_dist hconn]
      refine ⟨⟨p, by simp [R]⟩, fun u v heq ↦ ?_⟩
      by_cases hu : u.val < (3 * k + 2) * m
      · exact block_pair_resolves hk (Nat.div_lt_of_lt_mul hu)
          (Nat.mul_div_le u.val (3 * k + 2)) (by
            have := Nat.lt_div_mul_add (a := u.val) (b := 3 * k + 2) (by omega); nlinarith)
          (fun w hw ↦ heq w (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
      · by_cases hv : v.val < (3 * k + 2) * m
        · exact (block_pair_resolves hk (Nat.div_lt_of_lt_mul hv)
            (Nat.mul_div_le v.val (3 * k + 2)) (by
              have := Nat.lt_div_mul_add (a := v.val) (b := 3 * k + 2) (by omega); nlinarith)
            (fun w hw ↦ (heq w (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw))).symm)).symm
        · have hp := heq p (by simp [R])
          simp only [truncatedDist_def, dist_pathGraph, p] at hp
          exact Fin.ext (by omega)
    · simp only [hr2, ↓reduceIte]
      let p₁ : Fin n := ⟨(3 * k + 2) * m + k, by omega⟩
      let p₂ : Fin n := ⟨min (n - 1) ((3 * k + 2) * m + 2 * k + 1), by omega⟩
      let R : Finset (Fin n) := insert p₁ (insert p₂ (pathBlockResolving n k))
      have hcard : R.card ≤ 2 * m + 2 := by
        calc R.card ≤ (insert p₂ (pathBlockResolving n k)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (pathBlockResolving n k).card + 1 + 1 := by
            have := Finset.card_insert_le p₂ (pathBlockResolving n k); omega
          _ = 2 * m + 2 := by rw [card_pathBlockResolving hk]
      refine (truncatedMetricDim_le_of_isTruncatedResolving (R := R) ?_).trans hcard
      rw [isTruncatedResolving_iff_dist hconn]
      refine ⟨⟨p₁, by simp [R]⟩, fun u v heq ↦ ?_⟩
      by_cases hu : u.val < (3 * k + 2) * m
      · exact block_pair_resolves hk (Nat.div_lt_of_lt_mul hu)
          (Nat.mul_div_le u.val (3 * k + 2)) (by
            have := Nat.lt_div_mul_add (a := u.val) (b := 3 * k + 2) (by omega); nlinarith)
          (fun w hw ↦ heq w (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))))
      · by_cases hv : v.val < (3 * k + 2) * m
        · exact (block_pair_resolves hk (Nat.div_lt_of_lt_mul hv)
            (Nat.mul_div_le v.val (3 * k + 2)) (by
              have := Nat.lt_div_mul_add (a := v.val) (b := 3 * k + 2) (by omega); nlinarith)
            (fun w hw ↦ (heq w (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)))).symm)).symm
        · have hp1 := heq p₁ (by simp [R])
          have hp2 := heq p₂ (by simp [R])
          simp only [truncatedDist_def, dist_pathGraph, p₁, p₂] at hp1 hp2
          exact Fin.ext (by omega)

/-- **Theorem 3.1 (``)**: for all $n, k > 0$,
$\beta_k(P_n) = \mathrm{pathTruncatedMetricDimFormula}(n, k)$. -/
theorem truncatedMetricDim_pathGraph {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    truncatedMetricDim (pathGraph n) k = pathTruncatedMetricDimFormula n k :=
  le_antisymm (truncatedMetricDim_pathGraph_le_formula hn hk)
    (pathTruncatedMetricDimFormula_le_truncatedMetricDim_pathGraph hn hk)

/-- **Corollary 3.1 (``)**: for $k > 0$ and a finite connected
graph $G$, $\beta_k(G) = 1$ if and only if $G \cong P_n$ for some $n \le k + 2$. -/
theorem truncatedMetricDim_eq_one_iff_nonempty_iso_pathGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} (hk : 0 < k) :
    truncatedMetricDim G k = 1 ↔
      ∃ n : ℕ, n ≤ k + 2 ∧ Nonempty (G ≃g pathGraph n) := by
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hconn.nonempty
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  constructor
  · intro hdim
    have hle : nonemptyMetricDim G ≤ 1 := hdim ▸ nonemptyMetricDim_le_truncatedMetricDim G k
    have hge : 1 ≤ nonemptyMetricDim G := by
      obtain ⟨R, hcard, hne, -⟩ := exists_finset_card_eq_nonemptyMetricDim G
      exact hcard ▸ Finset.card_pos.mpr (Finset.coe_nonempty.mp hne)
    have h1 : nonemptyMetricDim G = 1 := le_antisymm hle hge
    obtain ⟨f⟩ := (nonemptyMetricDim_eq_one_iff_nonempty_iso_pathGraph hconn).mp h1
    have hp1 : truncatedMetricDim (pathGraph (Fintype.card V)) k = 1 := by
      rw [← iso_truncatedMetricDim_eq f k, hdim]
    rw [truncatedMetricDim_pathGraph hcard_pos hk,
      pathTruncatedMetricDimFormula_eq_one_iff hcard_pos hk] at hp1
    exact ⟨Fintype.card V, hp1, ⟨f⟩⟩
  · rintro ⟨n, hle, ⟨f⟩⟩
    have hn_eq : n = Fintype.card V := by
      have := Fintype.card_congr f.toEquiv
      simpa using this.symm
    have hn_pos : 0 < n := hn_eq ▸ hcard_pos
    rw [iso_truncatedMetricDim_eq f k, truncatedMetricDim_pathGraph hn_pos hk,
      pathTruncatedMetricDimFormula_eq_one_iff hn_pos hk]
    exact hle

end Papers.arxiv_2106_14314
