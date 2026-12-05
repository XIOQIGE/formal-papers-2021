module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02591.BlockTwinsRandom

/-!
# Asymptotic Length of Tight and Block-Tight Twins in Random Permutations

Formalization of Subsection `5.2` (`\ref{bttRandom}`) of Dudek, Grytczuk, and Ruciński (*Tight
multiple twins in permutations*, `arXiv:2105.02591`), establishing the asymptotically almost sure
(a.a.s.) orders of magnitude of the longest tight and block-tight $r$-twins in a uniform random
permutation $\Pi_n \in S_n$ for every fixed integer $r \ge 2$ under standard Lean axioms:

1. **Tight $r$-twins (`ttPerm_aas`, Theorem `5.2` / `\ref{bttRandom}`)**:
   $$tt^{(r)}(\Pi_n) = \left(\frac{1}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}
   \quad \text{a.a.s.}$$
2. **Block-tight $r$-twins (`bttPerm_aas`, `ttPerm_and_bttPerm_aas`, Theorem `5.2` /
   `\ref{bttRandom}`)**:
   $$btt^{(r)}(\Pi_n) = \left(\frac{1}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}
   \quad \text{a.a.s.}$$
   Proved via a union bound over $k \in [k^+, \lfloor n / r \rfloor]$ split at
   $\lfloor \log n \rfloor$ (`ttPerm_lt_kPlus_aas`), the second-moment method on $Z(k^-)$
   (`kMinus_le_bttPerm_aas`), and the deterministic inequality $btt^{(r)}(\pi) \le tt^{(r)}(\pi)$
   (`bttPerm_le_ttPerm`).

## Main declarations

- `ttPerm_aas`, `bttPerm_aas`, `ttPerm_and_bttPerm_aas` (Theorem `5.2` / `\ref{bttRandom}`)

## Source correspondence

- `main.tex` (`arXiv:2105.02591`): Section 5 (``),
  Subsection `5.2` (Theorem `\ref{bttRandom}`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2105_02591

/-- Discrete measurable space on `Equiv.Perm (Fin n)` for finite probability calculations. -/
local instance instMeasurableSpacePermRandomTwins (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-! ### 4. Tight and Block-Tight Twins in Random Permutations (`\ref{bttRandom}`) -/

section TightTwinsRandom

/-- The event that `π ∈ S_n` spans tight `r`-twins of length `k` on `[s, s + r * k)`. -/
private def tightBlockEvent (n r k s : ℕ) (hs : s + r * k ≤ n) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) |
    ∃ (emb : Fin r → (Fin k ↪o Fin n)),
      (∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
      (∀ a b : Fin r, Similar (π ∘ emb a) (π ∘ emb b)) ∧
      (⋃ a : Fin r, Set.range (emb a)) = Set.range (shiftEmb s hs)}

/-- First-moment upper bound on a fixed contiguous block:
`P(tightBlockEvent n r k s hs) ≤ (r * k)! / (k!)^(2 * r - 1)`. -/
private lemma prob_tightBlockEvent_le {n r k s : ℕ} (hr : 2 ≤ r) (hs : s + r * k ≤ n) :
    (Equiv.Perm.uniformMeasure (Fin n)).real (tightBlockEvent n r k s hs) ≤
      ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) := by
  let Part :=
    (Fintype.piFinset fun _ : Fin r ↦ (Finset.univ : Finset (Fin (r * k))).powerset).filter
    fun B ↦
      @Decidable.decide
        ((∀ j : Fin r, #(B j) = k) ∧
         (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
         Finset.univ.biUnion B = (Finset.univ : Finset (Fin (r * k))))
        (Classical.propDecidable _)
  have hpart_card : #Part * (k.factorial ^ r) = (r * k).factorial :=
    card_ordered_partitions r k (Finset.univ : Finset (Fin (r * k))) (by simp)
  let mkFam : Part → DisjointKFamily n r k := fun B ↦
    have hB := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp
      (Finset.mem_filter.mp B.2).2
    { sets := fun j ↦ (B.1 j).map (shiftEmb s hs).toEmbedding
      card_eq := fun j ↦ by simp [hB.1 j]
      pairwise_disjoint := fun j₁ j₂ hne ↦ by
        rw [Finset.disjoint_left]
        rintro x hx₁ hx₂
        rw [Finset.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨a, ha, rfl⟩
        rcases hx₂ with ⟨b, hb, hba⟩
        have hab : b = a := (shiftEmb s hs).injective hba
        subst hab
        exact Finset.disjoint_left.mp (hB.2.1 j₁ j₂ hne) ha hb }
  have hsub_union : tightBlockEvent n r k s hs ⊆ ⋃ B : Part, twinEvent (mkFam B) := by
    rintro π ⟨emb, hdisj, hsim, hunion⟩
    have hmem_shift : ∀ (a : Fin r) (i : Fin k), ∃ idx : Fin (r * k), s + idx.1 = (emb a i).1 := by
      intro a i
      have h1 : emb a i ∈ Set.range (shiftEmb s hs) := by
        rw [← hunion]; exact Set.mem_iUnion.mpr ⟨a, Set.mem_range_self i⟩
      obtain ⟨idx, hidx⟩ := h1
      exact ⟨idx, congrArg Fin.val hidx⟩
    let B_fn : Fin r → Finset (Fin (r * k)) := fun a ↦
      Finset.univ.image fun i : Fin k ↦
        ⟨(emb a i).1 - s, by
          obtain ⟨idx, hidx⟩ := hmem_shift a i
          have hidx_lt : idx.1 < r * k := idx.2
          omega⟩
    have hB_mem_part : B_fn ∈ Part := by
      rw [Finset.mem_filter, Fintype.mem_piFinset, @decide_eq_true_eq _ (Classical.propDecidable _)]
      refine ⟨fun _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _),
        fun a ↦ ?_, fun a b hab ↦ ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ fun i j hij ↦ ?_, Finset.card_univ, Fintype.card_fin]
        obtain ⟨idx_i, hi⟩ := hmem_shift a i
        obtain ⟨idx_j, hj⟩ := hmem_shift a j
        have hv := congrArg Fin.val hij
        dsimp only [B_fn] at hv
        exact (emb a).injective (Fin.ext (by omega))
      · rw [Finset.disjoint_left]
        intro idx hidx_a hidx_b
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hidx_a
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hidx_b
        obtain ⟨idx_i, hi'⟩ := hmem_shift a i
        obtain ⟨idx_j, hj'⟩ := hmem_shift b j
        have hval_i := congrArg Fin.val hi
        have hval_j := congrArg Fin.val hj
        dsimp only at hval_i hval_j
        exact Set.disjoint_left.mp (hdisj a b hab) ⟨i, rfl⟩ ⟨j, Fin.ext (by omega)⟩
      · ext idx
        have hmem : shiftEmb s hs idx ∈ ⋃ a : Fin r, Set.range (emb a) := by
          rw [hunion]; exact Set.mem_range_self idx
        obtain ⟨a, ha_rng⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨i, hai⟩ := ha_rng
        have hval := congrArg Fin.val hai
        change (emb a i).1 = s + idx.1 at hval
        rw [Finset.mem_biUnion]
        refine ⟨fun _ ↦ Finset.mem_univ idx,
          fun _ ↦ ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Fin.ext ?_⟩⟩⟩
        dsimp only [B_fn]; omega
    let B : Part := ⟨B_fn, hB_mem_part⟩
    rw [Set.mem_iUnion]
    refine ⟨B, fun a b ↦ ?_⟩
    have hemb_eq : ∀ c : Fin r,
        finsetOrderEmb ((mkFam B).sets c) ((mkFam B).card_eq c) = emb c := by
      intro c
      have hset : (mkFam B).sets c = Finset.univ.map (emb c).toEmbedding := by
        ext x
        simp only [mkFam, B, B_fn, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          obtain ⟨idx_i, hi'⟩ := hmem_shift c i
          refine ⟨i, Fin.ext ?_⟩
          simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply]; omega
        · rintro ⟨i, rfl⟩
          obtain ⟨idx_i, hi'⟩ := hmem_shift c i
          refine ⟨⟨(emb c i).1 - s, by have := idx_i.2; omega⟩, ⟨i, rfl⟩, Fin.ext ?_⟩
          simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply]; omega
      have hc2 : #(Finset.univ.map (emb c).toEmbedding) = k := by simp
      have hcongr : finsetOrderEmb ((mkFam B).sets c) ((mkFam B).card_eq c) =
          finsetOrderEmb (Finset.univ.map (emb c).toEmbedding) hc2 := by congr 1
      exact hcongr.trans (finsetOrderEmb_map_emb (emb c) hc2)
    rw [hemb_eq a, hemb_eq b]
    exact hsim a b
  calc
    (Equiv.Perm.uniformMeasure (Fin n)).real (tightBlockEvent n r k s hs)
        ≤ (Equiv.Perm.uniformMeasure (Fin n)).real (⋃ B : Part, twinEvent (mkFam B)) :=
          measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ ∑ B : Part, (Equiv.Perm.uniformMeasure (Fin n)).real (twinEvent (mkFam B)) :=
          measureReal_iUnion_fintype_le _
    _ = (#Part : ℝ) * (1 / ((k.factorial : ℝ) ^ (r - 1))) := by
          rw [Finset.sum_congr rfl fun B _ ↦ prob_twinEvent_eq hr (mkFam B), Finset.sum_const,
            Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) := by
          have hpart_cast : (#Part : ℝ) * ((k.factorial : ℝ) ^ r) = ((r * k).factorial : ℝ) := by
            exact_mod_cast hpart_card
          have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          have hpow_eq : (k.factorial : ℝ) ^ (2 * r - 1) =
              (k.factorial : ℝ) ^ r * (k.factorial : ℝ) ^ (r - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_eq, mul_one_div, div_eq_div_iff (pow_ne_zero _ hk_pos.ne')
            (mul_ne_zero (pow_ne_zero _ hk_pos.ne') (pow_ne_zero _ hk_pos.ne'))]
          calc
            (#Part : ℝ) * ((k.factorial : ℝ) ^ r * (k.factorial : ℝ) ^ (r - 1))
                = ((#Part : ℝ) * (k.factorial : ℝ) ^ r) * (k.factorial : ℝ) ^ (r - 1) := by ring
            _ = ((r * k).factorial : ℝ) * (k.factorial : ℝ) ^ (r - 1) := by rw [hpart_cast]

/-- First-moment upper bound on `P(HasTightRTwins Π_n r k)`. -/
private lemma prob_hasTightRTwins_le {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | HasTightRTwins π r k} ≤
      (n : ℝ) * (((Real.exp 1) ^ 3 * (r : ℝ) ^ 2) / (k : ℝ)) ^ ((r - 1) * k) := by
  let C_r : ℝ := (Real.exp 1) ^ 3 * (r : ℝ) ^ 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  by_cases hrkn : r * k ≤ n
  · let E : ℕ → Set (Equiv.Perm (Fin n)) := fun s ↦
      if hs : s + r * k ≤ n then tightBlockEvent n r k s hs else ∅
    have hsub : {π : Equiv.Perm (Fin n) | HasTightRTwins π r k} ⊆
        ⋃ s ∈ Finset.range (n - r * k + 1), E s := by
      rintro π ⟨s, hs, emb, hdisj, hsim, hunion⟩
      rw [Set.mem_iUnion₂]
      refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [E]
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      exact ⟨emb, hdisj, hsim, hunion⟩
    have hterm_le : ∀ s ∈ Finset.range (n - r * k + 1),
        (Equiv.Perm.uniformMeasure (Fin n)).real (E s) ≤
          ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) := by
      intro s hs_mem
      have hs : s + r * k ≤ n := by rw [Finset.mem_range] at hs_mem; omega
      dsimp only [E]
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      exact prob_tightBlockEvent_le hr hs
    have hcard_le : (#(Finset.range (n - r * k + 1)) : ℝ) ≤ (n : ℝ) := by
      rw [Finset.card_range]
      have : 1 ≤ r * k := Nat.mul_pos (by omega) hk
      exact_mod_cast (by omega : n - r * k + 1 ≤ n)
    have hfac_ratio : ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) ≤
        (C_r / (k : ℝ)) ^ ((r - 1) * k) := by
      have hfac_pow_pos : (0 : ℝ) < (k.factorial : ℝ) ^ (2 * r - 1) :=
        pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (2 * r - 1)
      rw [div_le_iff₀ hfac_pow_pos]
      have hnum : ((r * k).factorial : ℝ) ≤ (r : ℝ) ^ (r * k) * (k : ℝ) ^ (r * k) := by
        have h1 : ((r * k).factorial : ℝ) ≤ ((r * k : ℕ) : ℝ) ^ (r * k) := by
          exact_mod_cast Nat.factorial_le_pow (r * k)
        rwa [Nat.cast_mul, mul_pow] at h1
      have hden : ((k : ℝ) / Real.exp 1) ^ ((2 * r - 1) * k) ≤
          (k.factorial : ℝ) ^ (2 * r - 1) := by
        rw [mul_comm (2 * r - 1) k, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (factorial_ge_pow_div_exp k) (2 * r - 1)
      have hexp_k : (k : ℝ) ^ ((2 * r - 1) * k) =
          (k : ℝ) ^ ((r - 1) * k) * (k : ℝ) ^ (r * k) := by
        rw [← pow_add, ← Nat.add_mul]; congr 2; omega
      have hle_e : (2 * r - 1) * k ≤ 3 * ((r - 1) * k) := by
        have h1 : 2 * r - 1 ≤ 3 * (r - 1) := by omega
        nlinarith
      have hexp_e : (Real.exp 1) ^ ((2 * r - 1) * k) ≤ (Real.exp 1) ^ (3 * ((r - 1) * k)) :=
        pow_le_pow_right₀ he_ge1 hle_e
      have hle_r : r * k ≤ 2 * ((r - 1) * k) := by
        have h1 : r ≤ 2 * (r - 1) := by omega
        nlinarith
      have hexp_r : (r : ℝ) ^ (r * k) ≤ (r : ℝ) ^ (2 * ((r - 1) * k)) :=
        pow_le_pow_right₀ hr_ge1 hle_r
      calc
        ((r * k).factorial : ℝ) ≤ (r : ℝ) ^ (r * k) * (k : ℝ) ^ (r * k) := hnum
        _ ≤ (r : ℝ) ^ (2 * ((r - 1) * k)) * (k : ℝ) ^ (r * k) :=
              mul_le_mul_of_nonneg_right hexp_r (by positivity)
        _ ≤ (r : ℝ) ^ (2 * ((r - 1) * k)) * (k : ℝ) ^ (r * k) *
              ((Real.exp 1) ^ (3 * ((r - 1) * k)) / (Real.exp 1) ^ ((2 * r - 1) * k)) := by
              have hge1 : 1 ≤ (Real.exp 1) ^ (3 * ((r - 1) * k)) /
                  (Real.exp 1) ^ ((2 * r - 1) * k) :=
                (one_le_div (by positivity)).mpr hexp_e
              nlinarith [show (0 : ℝ) ≤ (r : ℝ) ^ (2 * ((r - 1) * k)) * (k : ℝ) ^ (r * k) by
                positivity]
        _ = (C_r / (k : ℝ)) ^ ((r - 1) * k) * ((k : ℝ) / Real.exp 1) ^ ((2 * r - 1) * k) := by
              dsimp only [C_r]
              rw [div_pow, mul_pow, div_pow, hexp_k, ← pow_mul (Real.exp 1) 3,
                ← pow_mul (r : ℝ) 2]
              field_simp [hk_pos.ne', Real.exp_ne_zero 1]
        _ ≤ (C_r / (k : ℝ)) ^ ((r - 1) * k) * (k.factorial : ℝ) ^ (2 * r - 1) :=
              mul_le_mul_of_nonneg_left hden (by positivity)
    calc
      (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | HasTightRTwins π r k}
          ≤ (Equiv.Perm.uniformMeasure (Fin n)).real
              (⋃ s ∈ Finset.range (n - r * k + 1), E s) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ s ∈ Finset.range (n - r * k + 1), (Equiv.Perm.uniformMeasure (Fin n)).real (E s) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Finset.range (n - r * k + 1),
            ((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1)) :=
            Finset.sum_le_sum hterm_le
      _ = (#(Finset.range (n - r * k + 1)) : ℝ) *
            (((r * k).factorial : ℝ) / ((k.factorial : ℝ) ^ (2 * r - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (C_r / (k : ℝ)) ^ ((r - 1) * k) :=
            mul_le_mul hcard_le hfac_ratio (by positivity) (Nat.cast_nonneg n)
  · have hemp : {π : Equiv.Perm (Fin n) | HasTightRTwins π r k} = ∅ := by
      ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, _⟩; omega
    rw [hemp, measureReal_empty]
    positivity

private lemma block_start_add_le' {n s r k : ℕ} (hs : s + r * k ≤ n) (a : Fin r) :
    s + a.1 * k + k ≤ n := by
  have ha : a.1 + 1 ≤ r := a.2
  have hmul : (a.1 + 1) * k ≤ r * k := Nat.mul_le_mul_right k ha
  linarith

/-- The `DisjointKFamily` of `r` consecutive blocks of length `k` starting at `s`. -/
private def consecBlockFamily {n r k : ℕ} (s : ℕ) (hs : s + r * k ≤ n) :
    DisjointKFamily n r k where
  sets a := Finset.univ.map (shiftEmb (s + a.1 * k) (block_start_add_le' hs a)).toEmbedding
  card_eq a := by simp
  pairwise_disjoint a b hab := by
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨i, _, rfl⟩
    rcases hx₂ with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply] at hval
    rcases hab.lt_or_gt with h1 | h2
    · have : (a.1 + 1) * k ≤ b.1 * k := Nat.mul_le_mul_right k h1
      have hi : i.1 < k := i.2
      linarith
    · have : (b.1 + 1) * k ≤ a.1 * k := Nat.mul_le_mul_right k h2
      have hjlt : j.1 < k := j.2
      linarith

private lemma hasBlockTightRTwins_of_mem_consecBlockFamily {n r k s : ℕ} (hs : s + r * k ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ twinEvent (consecBlockFamily s hs)) :
    HasBlockTightRTwins π r k := by
  refine ⟨s, hs, fun a b ↦ ?_⟩
  have hemb : ∀ c : Fin r,
      finsetOrderEmb ((consecBlockFamily s hs).sets c) ((consecBlockFamily s hs).card_eq c) =
        shiftEmb (s + c.1 * k) (block_start_add_le' hs c) := fun c ↦ by
    have hc : #(Finset.univ.map (shiftEmb (s + c.1 * k) (block_start_add_le' hs c)).toEmbedding) =
        k := by simp
    exact finsetOrderEmb_map_emb (shiftEmb (s + c.1 * k) (block_start_add_le' hs c)) hc
  have hsim := hπ a b
  rw [hemb a, hemb b] at hsim
  exact hsim

private lemma prob_twinEvent_consecBlockFamily_inter_eq {n r k s s' : ℕ} (hr : 2 ≤ r)
    (hs : s + r * k ≤ n) (hs' : s' + r * k ≤ n)
    (hdisj : s + r * k ≤ s' ∨ s' + r * k ≤ s) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        (twinEvent (consecBlockFamily s hs) ∩ twinEvent (consecBlockFamily s' hs')) =
      (Equiv.Perm.uniformMeasure (Fin n)).real (twinEvent (consecBlockFamily s hs)) *
        (Equiv.Perm.uniformMeasure (Fin n)).real (twinEvent (consecBlockFamily s' hs')) := by
  let A : Fin 2 → DisjointKFamily n r k := fun idx ↦
    Fin.cases (consecBlockFamily s hs) (fun _ : Fin 1 ↦ consecBlockFamily s' hs') idx
  have hinter_eq : twinEvent (consecBlockFamily s hs) ∩ twinEvent (consecBlockFamily s' hs') =
      ⋂ idx : Fin 2, twinEvent (A idx) := by
    ext π
    simp only [Set.mem_inter_iff, Set.mem_iInter, A]
    refine ⟨fun ⟨h0, h1⟩ idx ↦ Fin.cases h0 (fun _ ↦ h1) idx, fun hall ↦ ⟨hall 0, hall 1⟩⟩
  have htail_eq : (⋂ i : Fin 1, twinEvent (A i.succ)) = twinEvent (consecBlockFamily s' hs') := by
    ext π; simp [A]
  have hdisj_pref : ∀ (j : Fin r) (i : Fin 1) (l : Fin r),
      Disjoint ((A 0).sets ⟨j.1, j.2⟩) ((A i.succ).sets l) := by
    intro j _ l
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [A, consecBlockFamily, Fin.cases_zero, Fin.cases_succ, Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨a, _, rfl⟩
    rcases hx₂ with ⟨b, _, hb_eq⟩
    have hval := congrArg Fin.val hb_eq
    simp only [RelEmbedding.coe_toEmbedding, shiftEmb_apply] at hval
    have hj1 : j.1 * k + k ≤ r * k := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right k j.2
    have hl1 : l.1 * k + k ≤ r * k := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right k l.2
    have ha : a.1 < k := a.2
    have hb : b.1 < k := b.2
    rcases hdisj with h1 | h2 <;> omega
  have h1 := prob_twinEvent_inter_eq (n := n) (r := r) (t := 1) (k := k) (s := r)
    hr (by omega) le_rfl A hdisj_pref
  rw [← hinter_eq, htail_eq] at h1
  rw [prob_twinEvent_eq hr (consecBlockFamily s hs), one_div]
  exact h1

/-- Second-moment upper bound on `P(¬ HasBlockTightRTwins Π_n r k)` when `2 * r * k ≤ n`. -/
private lemma prob_not_hasBlockTightRTwins_le {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hkn : 2 * r * k ≤ n) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) | ¬ HasBlockTightRTwins π r k} ≤
      4 * (r : ℝ) * (k : ℝ) * ((k.factorial : ℝ) ^ (r - 1)) / (n : ℝ) := by
  let P := Equiv.Perm.uniformMeasure (Fin n)
  let I := Finset.range (n - r * k + 1)
  let E : ℕ → Set (Equiv.Perm (Fin n)) := fun s ↦
    if hs : s + r * k ≤ n then twinEvent (consecBlockFamily s hs) else ∅
  have hkn2 : 2 * (r * k) ≤ n := by linarith
  have hkn' : r * k ≤ n := by nlinarith
  have hI_bound : ∀ s ∈ I, s + r * k ≤ n := fun s hsI ↦ by
    rw [Finset.mem_range] at hsI; omega
  have hEt : ∀ s (hs : s + r * k ≤ n), E s = twinEvent (consecBlockFamily s hs) :=
    fun s hs ↦ dite_eq_left_of_eq_true (eq_true hs)
  have hsub : {π : Equiv.Perm (Fin n) | ¬ HasBlockTightRTwins π r k} ⊆
      {π : Equiv.Perm (Fin n) | ∀ s ∈ I, π ∉ E s} := by
    intro π hπ s hsI hmem
    apply hπ
    have hs := hI_bound s hsI
    exact hasBlockTightRTwins_of_mem_consecBlockFamily hs (hEt s hs ▸ hmem)
  let μ : ℝ := ∑ s ∈ I, P.real (E s)
  let S₂ : ℝ := ∑ s ∈ I, ∑ s' ∈ I, P.real (E s ∩ E s')
  have hμ_eq : μ = (#I : ℝ) / ((k.factorial : ℝ) ^ (r - 1)) := by
    have hterm : ∀ s ∈ I, P.real (E s) = 1 / ((k.factorial : ℝ) ^ (r - 1)) := fun s hsI ↦ by
      rw [hEt s (hI_bound s hsI), prob_twinEvent_eq hr]
    dsimp only [μ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hrk_pos : 0 < r * k := Nat.mul_pos (by omega) hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac_pow_pos : (0 : ℝ) < (k.factorial : ℝ) ^ (r - 1) :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (r - 1)
  have hcardI_ge : (n : ℝ) / 2 ≤ (#I : ℝ) := by
    have hnat : n ≤ 2 * #I := by
      dsimp only [I]; rw [Finset.card_range]; omega
    have hreal : (n : ℝ) ≤ 2 * (#I : ℝ) := by exact_mod_cast hnat
    linarith
  have hμ_ge : (n : ℝ) / (2 * ((k.factorial : ℝ) ^ (r - 1))) ≤ μ := by
    rw [hμ_eq, ← div_div]
    exact div_le_div_of_nonneg_right hcardI_ge hfac_pow_pos.le
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  have hvar_le : S₂ - μ ^ 2 ≤ μ * (2 * (r : ℝ) * (k : ℝ)) := by
    have hS₂_swap : S₂ = ∑ s' ∈ I, ∑ s ∈ I, P.real (E s ∩ E s') := Finset.sum_comm
    have hμ2 : μ ^ 2 = ∑ s' ∈ I, ∑ s ∈ I, P.real (E s) * P.real (E s') := by
      rw [sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ ↦ Finset.sum_mul _ _ _
    rw [hS₂_swap, hμ2, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hinner : ∀ s' ∈ I,
        (∑ s ∈ I, (P.real (E s ∩ E s') - P.real (E s) * P.real (E s'))) ≤
          (2 * (r : ℝ) * (k : ℝ)) * (1 / ((k.factorial : ℝ) ^ (r - 1))) := by
      intro s' hs'I
      have hs' := hI_bound s' hs'I
      let P_ind : ℕ → Prop := fun s ↦ s + r * k ≤ s' ∨ s' + r * k ≤ s
      rw [← Finset.sum_filter_add_sum_filter_not I P_ind]
      have hind_zero : ∑ s ∈ I.filter P_ind,
          (P.real (E s ∩ E s') - P.real (E s) * P.real (E s')) = 0 := by
        refine Finset.sum_eq_zero fun s hs_f ↦ ?_
        rw [Finset.mem_filter] at hs_f
        have hs := hI_bound s hs_f.1
        rw [hEt s hs, hEt s' hs', prob_twinEvent_consecBlockFamily_inter_eq hr hs hs' hs_f.2,
          sub_self]
      have hdep_sub : I.filter (fun s ↦ ¬ P_ind s) ⊆ Finset.Ico (s' + 1 - r * k) (s' + r * k) := by
        intro s hs_f
        rw [Finset.mem_filter] at hs_f
        rw [Finset.mem_Ico]
        dsimp only [P_ind] at hs_f
        omega
      have hdep_card : (#(I.filter (fun s ↦ ¬ P_ind s)) : ℝ) ≤ 2 * (r : ℝ) * (k : ℝ) := by
        have h1 : #(I.filter (fun s ↦ ¬ P_ind s)) ≤ 2 * (r * k) := by
          calc
            #(I.filter (fun s ↦ ¬ P_ind s)) ≤ #(Finset.Ico (s' + 1 - r * k) (s' + r * k)) :=
              Finset.card_le_card hdep_sub
            _ = (s' + r * k) - (s' + 1 - r * k) := Nat.card_Ico _ _
            _ ≤ 2 * (r * k) := by omega
        have h2 : (#(I.filter (fun s ↦ ¬ P_ind s)) : ℝ) ≤ ((2 * (r * k) : ℕ) : ℝ) := by
          exact_mod_cast h1
        simpa [Nat.cast_mul, mul_assoc] using h2
      have hdep_le : ∑ s ∈ I.filter (fun s ↦ ¬ P_ind s),
          (P.real (E s ∩ E s') - P.real (E s) * P.real (E s')) ≤
          (2 * (r : ℝ) * (k : ℝ)) * (1 / ((k.factorial : ℝ) ^ (r - 1))) := by
        calc
          ∑ s ∈ I.filter (fun s ↦ ¬ P_ind s),
              (P.real (E s ∩ E s') - P.real (E s) * P.real (E s'))
              ≤ ∑ _s ∈ I.filter (fun s ↦ ¬ P_ind s), (1 / ((k.factorial : ℝ) ^ (r - 1))) := by
                refine Finset.sum_le_sum fun s hs_f ↦ ?_
                have hs := hI_bound s (Finset.mem_filter.mp hs_f).1
                have hmono : P.real (E s ∩ E s') ≤ P.real (E s) :=
                  measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
                have hEs_val : P.real (E s) = 1 / ((k.factorial : ℝ) ^ (r - 1)) := by
                  rw [hEt s hs, prob_twinEvent_eq hr]
                have hnn : 0 ≤ P.real (E s) * P.real (E s') :=
                  mul_nonneg measureReal_nonneg measureReal_nonneg
                linarith
          _ = (#(I.filter (fun s ↦ ¬ P_ind s)) : ℝ) * (1 / ((k.factorial : ℝ) ^ (r - 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (r : ℝ) * (k : ℝ)) * (1 / ((k.factorial : ℝ) ^ (r - 1))) :=
                mul_le_mul_of_nonneg_right hdep_card (by positivity)
      linarith
    calc
      ∑ s' ∈ I, ∑ s ∈ I, (P.real (E s ∩ E s') - P.real (E s) * P.real (E s'))
          ≤ ∑ _s' ∈ I, (2 * (r : ℝ) * (k : ℝ)) * (1 / ((k.factorial : ℝ) ^ (r - 1))) :=
            Finset.sum_le_sum hinner
      _ = (#I : ℝ) * ((2 * (r : ℝ) * (k : ℝ)) * (1 / ((k.factorial : ℝ) ^ (r - 1)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = μ * (2 * (r : ℝ) * (k : ℝ)) := by rw [hμ_eq]; ring
  have hcheb : P.real {π : Equiv.Perm (Fin n) | ¬ HasBlockTightRTwins π r k} ≤
      (S₂ - μ ^ 2) / μ ^ 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (prob_forall_notMem_le_chebyshev I E hμ_pos)
  have h1 : (S₂ - μ ^ 2) / μ ^ 2 ≤ (2 * (r : ℝ) * (k : ℝ)) / μ := by
    rw [sq, div_mul_eq_div_div, div_le_div_iff₀ hμ_pos hμ_pos, div_mul_cancel₀ _ hμ_pos.ne', ← sq]
    exact hvar_le.trans_eq (mul_comm μ _)
  have h2 : (2 * (r : ℝ) * (k : ℝ)) / μ ≤
      (2 * (r : ℝ) * (k : ℝ)) / ((n : ℝ) / (2 * ((k.factorial : ℝ) ^ (r - 1)))) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hμ_ge
  have h3 : (2 * (r : ℝ) * (k : ℝ)) / ((n : ℝ) / (2 * ((k.factorial : ℝ) ^ (r - 1)))) =
      4 * (r : ℝ) * (k : ℝ) * ((k.factorial : ℝ) ^ (r - 1)) / (n : ℝ) := by
    rw [div_div_eq_mul_div]; ring
  exact hcheb.trans (h1.trans (h2.trans_eq h3))

private lemma ttPerm_lt_kPlus_aas {r : ℕ} (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      ttPerm r π <
        ⌊(1 / ((r : ℝ) - 1) + δ / 2) * (Real.log n / Real.log (Real.log n))⌋₊ + 1} := by
  apply aas_of_compl_tendsto_zero
  let c : ℝ := 1 / ((r : ℝ) - 1)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hc_pos : 0 < c := by positivity
  let L : ℕ → ℝ := fun n ↦ Real.log n / Real.log (Real.log n)
  let k_plus : ℕ → ℕ := fun n ↦ ⌊(c + δ / 2) * L n⌋₊ + 1
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  let C_r : ℝ := (Real.exp 1) ^ 3 * (r : ℝ) ^ 2
  have hC_pos : 0 < C_r := by positivity
  let η₁ : ℝ := ((r : ℝ) - 1) * (δ / 2)
  have hη₁_pos : 0 < η₁ := by positivity
  have hlog_ev := eventually_exp_mul_log_sub_ge hc_pos hr1_pos hδ (B := Real.log C_r)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hbound : ∀ᶠ n : ℕ in atTop,
      (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) | ttPerm r π < k_plus n}ᶜ ≤
        Real.exp (-(η₁ / 4) * Real.log n) + Real.exp (-Real.log n) := by
    filter_upwards [hlog_ev,
      tendsto_log_div_log_log_atTop.eventually (eventually_ge_atTop (C_r / (c + δ / 2))),
      hllog_top.eventually (eventually_ge_atTop (Real.log C_r + 3)),
      hlog_top.eventually (eventually_ge_atTop (max (max C_r 1)
        (8 / η₁ * max 1 (-Real.log (η₁ / 8))))),
      eventually_ge_atTop (2 : ℕ)] with n hlog_den hnL hnll hnl hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hk_ge_one : 1 ≤ k_plus n := Nat.le_add_left 1 _
    have hk_pos : (0 : ℝ) < k_plus n := Nat.cast_pos.mpr hk_ge_one
    have hCr_le_k : C_r ≤ (k_plus n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hnL (by positivity : 0 ≤ c + δ / 2)
      rw [mul_div_cancel₀ _ (by positivity)] at h1
      have hgt : (c + δ / 2) * L n < (k_plus n : ℝ) := by
        dsimp only [k_plus]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      linarith
    let M := ⌊Real.log n⌋₊
    have hsub_union : {π : Equiv.Perm (Fin n) | ttPerm r π < k_plus n}ᶜ ⊆
        (⋃ m ∈ Finset.Icc (k_plus n) M, {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}) ∪
        (⋃ m ∈ Finset.Icc (M + 1) (n / r), {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}) := by
      intro π hπ
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, le_ttPerm_iff (by omega) hk_ge_one] at hπ
      obtain ⟨m, hkm, htight⟩ := hπ
      have hmr : m ≤ n / r := by
        rcases htight with ⟨s, hs, _⟩
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      by_cases hmM : m ≤ M
      · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hkm, hmM⟩, htight⟩)
      · exact Set.mem_union_right _
          (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, hmr⟩, htight⟩)
    have hC_le_logn : C_r ≤ Real.log n := (le_max_left C_r 1).trans ((le_max_left _ _).trans hnl)
    have hsum_low : ∑ m ∈ Finset.Icc (k_plus n) M,
        (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | HasTightRTwins π r m} ≤
        Real.exp (-(η₁ / 4) * Real.log n) := by
      have hterm : ∀ m ∈ Finset.Icc (k_plus n) M,
          (Equiv.Perm.uniformMeasure (Fin n)).real
            {π : Equiv.Perm (Fin n) | HasTightRTwins π r m} ≤
            (n : ℝ) * Real.exp (-(1 + η₁ / 2) * Real.log n) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : 1 ≤ m := hk_ge_one.trans hm.1
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hCk : C_r / (k_plus n : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hCr_le_k
        have hident : ((r : ℝ) - 1) * c = 1 := by
          dsimp only [c]; field_simp [hr1_pos.ne']
        have hexp_le : (C_r / (k_plus n : ℝ)) ^ ((r - 1) * k_plus n) ≤
            Real.exp (-(1 + η₁ / 2) * Real.log n) := by
          have h1 : (C_r / (k_plus n : ℝ)) ^ ((r - 1) * k_plus n) =
              Real.exp (-(((r - 1 : ℕ) : ℝ) * (k_plus n : ℝ) *
                (Real.log (k_plus n) - Real.log C_r))) := by
            rw [← Real.rpow_natCast (C_r / (k_plus n : ℝ)),
              Real.rpow_def_of_pos (by positivity), Real.log_div hC_pos.ne' hk_pos.ne',
              Nat.cast_mul]
            congr 1; ring
          rw [hr1_cast] at h1
          rw [h1, Real.exp_le_exp]
          rw [hident] at hlog_den
          dsimp only [η₁, k_plus, L] at *
          linarith
        calc
          (Equiv.Perm.uniformMeasure (Fin n)).real
              {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}
              ≤ (n : ℝ) * (C_r / (m : ℝ)) ^ ((r - 1) * m) :=
                prob_hasTightRTwins_le hr hm1
          _ ≤ (n : ℝ) * (C_r / (k_plus n : ℝ)) ^ ((r - 1) * m) := by
                gcongr; exact Nat.cast_le.mpr hm.1
          _ ≤ (n : ℝ) * (C_r / (k_plus n : ℝ)) ^ ((r - 1) * k_plus n) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
                exact pow_le_pow_of_le_one (by positivity) hCk (Nat.mul_le_mul_left _ hm.1)
          _ ≤ (n : ℝ) * Real.exp (-(1 + η₁ / 2) * Real.log n) :=
                mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)
      have hcard_Icc : (#(Finset.Icc (k_plus n) M) : ℝ) ≤ Real.log n := by
        rw [Nat.card_Icc]
        have hle : M + 1 - k_plus n ≤ M := by omega
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hlogn_pos.le)
      have hlogn_le_exp : Real.log n ≤ Real.exp ((η₁ / 4) * Real.log n) := by
        have hx_ge : max 1 (-Real.log (η₁ / 8)) ≤ (η₁ / 8) * Real.log n := by
          have h1 := (le_max_right (max C_r 1) (8 / η₁ * max 1 (-Real.log (η₁ / 8)))).trans hnl
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η₁ / 8)
          have h3 : (η₁ / 8) * (8 / η₁ * max 1 (-Real.log (η₁ / 8))) =
              max 1 (-Real.log (η₁ / 8)) := by field_simp [hη₁_pos.ne']
          linarith
        have hx_pos : 0 < (η₁ / 8) * Real.log n :=
          lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hx_ge)
        have hll := Real.log_le_self hx_pos.le
        rw [Real.log_mul (by positivity) hlogn_pos.ne'] at hll
        have h4 : -Real.log (η₁ / 8) ≤ (η₁ / 8) * Real.log n := (le_max_right 1 _).trans hx_ge
        have h5 : Real.log (Real.log n) ≤ (η₁ / 4) * Real.log n := by linarith
        conv_lhs => rw [← Real.exp_log hlogn_pos]
        exact Real.exp_le_exp.mpr h5
      calc
        ∑ m ∈ Finset.Icc (k_plus n) M,
            (Equiv.Perm.uniformMeasure (Fin n)).real
              {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}
            ≤ ∑ _m ∈ Finset.Icc (k_plus n) M, (n : ℝ) * Real.exp (-(1 + η₁ / 2) * Real.log n) :=
              Finset.sum_le_sum hterm
        _ = (#(Finset.Icc (k_plus n) M) : ℝ) *
              ((n : ℝ) * Real.exp (-(1 + η₁ / 2) * Real.log n)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.log n * (Real.exp (Real.log n) * Real.exp (-(1 + η₁ / 2) * Real.log n)) := by
              rw [Real.exp_log hn_pos]
              exact mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
        _ ≤ Real.exp ((η₁ / 4) * Real.log n) *
              (Real.exp (Real.log n) * Real.exp (-(1 + η₁ / 2) * Real.log n)) :=
              mul_le_mul_of_nonneg_right hlogn_le_exp (by positivity)
        _ = Real.exp (-(η₁ / 4) * Real.log n) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hsum_high : ∑ m ∈ Finset.Icc (M + 1) (n / r),
        (Equiv.Perm.uniformMeasure (Fin n)).real {π : Equiv.Perm (Fin n) | HasTightRTwins π r m} ≤
        Real.exp (-Real.log n) := by
      have hterm : ∀ m ∈ Finset.Icc (M + 1) (n / r),
          (Equiv.Perm.uniformMeasure (Fin n)).real
            {π : Equiv.Perm (Fin n) | HasTightRTwins π r m} ≤
            (n : ℝ) * Real.exp (-3 * Real.log n) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hlogn_lt_m : Real.log n < (m : ℝ) := by
          have hm1_cast : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
          rw [Nat.cast_add, Nat.cast_one] at hm1_cast
          linarith [Nat.lt_floor_add_one (Real.log n)]
        have hC_div_le : C_r / Real.log n ≤ 1 := (div_le_one hlogn_pos).mpr hC_le_logn
        have hexp_le : (C_r / Real.log n) ^ ((r - 1) * m) ≤ Real.exp (-3 * Real.log n) := by
          have h1 : (C_r / Real.log n) ^ ((r - 1) * m) =
              Real.exp (((r - 1 : ℕ) : ℝ) * (m : ℝ) *
                (Real.log C_r - Real.log (Real.log n))) := by
            rw [← Real.rpow_natCast (C_r / Real.log n),
              Real.rpow_def_of_pos (by positivity), Real.log_div hC_pos.ne' hlogn_pos.ne',
              Nat.cast_mul]
            congr 1; ring
          rw [h1, Real.exp_le_exp]
          have hr1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
          have hlog_neg : Real.log C_r - Real.log (Real.log n) ≤ -3 := by linarith
          have hrm_ge : Real.log n ≤ ((r - 1 : ℕ) : ℝ) * (m : ℝ) := by nlinarith
          nlinarith
        calc
          (Equiv.Perm.uniformMeasure (Fin n)).real
              {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}
              ≤ (n : ℝ) * (C_r / (m : ℝ)) ^ ((r - 1) * m) := prob_hasTightRTwins_le hr hm1
          _ ≤ (n : ℝ) * (C_r / Real.log n) ^ ((r - 1) * m) := by
                gcongr
          _ ≤ (n : ℝ) * Real.exp (-3 * Real.log n) :=
                mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)
      have hcard_high : (#(Finset.Icc (M + 1) (n / r)) : ℝ) ≤ (n : ℝ) := by
        rw [Nat.card_Icc]
        have : n / r ≤ n := Nat.div_le_self n r
        exact_mod_cast (by omega : n / r + 1 - (M + 1) ≤ n)
      calc
        ∑ m ∈ Finset.Icc (M + 1) (n / r),
            (Equiv.Perm.uniformMeasure (Fin n)).real
              {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}
            ≤ ∑ _m ∈ Finset.Icc (M + 1) (n / r), (n : ℝ) * Real.exp (-3 * Real.log n) :=
              Finset.sum_le_sum hterm
        _ = (#(Finset.Icc (M + 1) (n / r)) : ℝ) * ((n : ℝ) * Real.exp (-3 * Real.log n)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((n : ℝ) * Real.exp (-3 * Real.log n)) :=
              mul_le_mul_of_nonneg_right hcard_high (by positivity)
        _ = Real.exp (Real.log n) * (Real.exp (Real.log n) * Real.exp (-3 * Real.log n)) := by
              rw [Real.exp_log hn_pos]
        _ = Real.exp (-Real.log n) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | ttPerm r π < k_plus n}ᶜ
          ≤ (Equiv.Perm.uniformMeasure (Fin n)).real
              ((⋃ m ∈ Finset.Icc (k_plus n) M, {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}) ∪
               (⋃ m ∈ Finset.Icc (M + 1) (n / r),
                 {π : Equiv.Perm (Fin n) | HasTightRTwins π r m})) :=
            measureReal_mono hsub_union (measure_ne_top _ _)
      _ ≤ (Equiv.Perm.uniformMeasure (Fin n)).real
            (⋃ m ∈ Finset.Icc (k_plus n) M, {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}) +
          (Equiv.Perm.uniformMeasure (Fin n)).real
            (⋃ m ∈ Finset.Icc (M + 1) (n / r), {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}) :=
            measureReal_union_le _ _
      _ ≤ (∑ m ∈ Finset.Icc (k_plus n) M,
            (Equiv.Perm.uniformMeasure (Fin n)).real
              {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}) +
          (∑ m ∈ Finset.Icc (M + 1) (n / r),
            (Equiv.Perm.uniformMeasure (Fin n)).real
              {π : Equiv.Perm (Fin n) | HasTightRTwins π r m}) :=
            add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
      _ ≤ Real.exp (-(η₁ / 4) * Real.log n) + Real.exp (-Real.log n) :=
            add_le_add hsum_low hsum_high
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(η₁ / 4) * Real.log n) + Real.exp (-Real.log n))
      atTop (𝓝 0) := by
    have h1 := tendsto_exp_neg_mul_log_zero (by positivity : 0 < η₁ / 4)
    have h2 := tendsto_exp_neg_mul_log_zero zero_lt_one
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

private lemma kMinus_le_bttPerm_aas {r : ℕ} (hr : 2 ≤ r) :
    Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      ⌊(1 / ((r : ℝ) - 1)) * (Real.log n / Real.log (Real.log n))⌋₊ ≤ bttPerm r π} := by
  apply aas_of_compl_tendsto_zero
  let c : ℝ := 1 / ((r : ℝ) - 1)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hc_pos : 0 < c := by positivity
  let L : ℕ → ℝ := fun n ↦ Real.log n / Real.log (Real.log n)
  let k_minus : ℕ → ℕ := fun n ↦ ⌊c * L n⌋₊
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hfac_ev := eventually_factorial_pow_le hc_pos (by omega : 1 ≤ r - 1)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) | k_minus n ≤ bttPerm r π}ᶜ ≤
        (4 * (r : ℝ)) * Real.exp (-(1 / 2) *
          (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
          Real.log (Real.log n)) := by
    filter_upwards [hfac_ev,
      eventually_two_mul_r_mul_floor_le (by omega : 1 ≤ r) hc_pos,
      eventually_ge_atTop (2 : ℕ)] with n ⟨hk1, hkle, hfac_pow⟩ hkn_nat hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hA_eq : ((r - 1 : ℕ) : ℝ) * c = 1 := by
      rw [hr1_cast]; dsimp only [c]; field_simp [hr1_pos.ne']
    have hsub : {π : Equiv.Perm (Fin n) | k_minus n ≤ bttPerm r π}ᶜ ⊆
        {π : Equiv.Perm (Fin n) | ¬ HasBlockTightRTwins π r (k_minus n)} := by
      intro π hπ hbtt
      exact hπ ((le_bttPerm_iff (by omega) hk1 π).mpr ⟨k_minus n, le_rfl, hbtt⟩)
    rw [hA_eq] at hfac_pow
    have h1 : (Real.log n) * Real.exp (1 * Real.log n -
        (1 / 2) * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n))) /
        (n : ℝ) = Real.exp (-(1 / 2) *
          (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
          Real.log (Real.log n)) := by
      have hexp_eq : Real.exp (Real.log (Real.log n)) *
          Real.exp (1 * Real.log n -
            (1 / 2) * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n))) /
          Real.exp (Real.log n) =
          Real.exp (-(1 / 2) *
            (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
            Real.log (Real.log n)) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      rwa [Real.exp_log hlogn_pos, Real.exp_log hn_pos] at hexp_eq
    calc
      (Equiv.Perm.uniformMeasure (Fin n)).real
          {π : Equiv.Perm (Fin n) | k_minus n ≤ bttPerm r π}ᶜ
          ≤ (Equiv.Perm.uniformMeasure (Fin n)).real
              {π : Equiv.Perm (Fin n) | ¬ HasBlockTightRTwins π r (k_minus n)} :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ 4 * (r : ℝ) * (k_minus n : ℝ) * (((k_minus n).factorial : ℝ) ^ (r - 1)) / (n : ℝ) :=
            prob_not_hasBlockTightRTwins_le hr hk1 hkn_nat
      _ ≤ 4 * (r : ℝ) * Real.log n *
            Real.exp (1 * Real.log n -
              (1 / 2) * (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n))) /
            (n : ℝ) := by gcongr
      _ = (4 * (r : ℝ)) * Real.exp (-(1 / 2) *
            (Real.log n * Real.log (Real.log (Real.log n)) / Real.log (Real.log n)) +
            Real.log (Real.log n)) := by
            rw [mul_assoc (4 * (r : ℝ)), mul_div_assoc, h1]
  have hexp_zero := tendsto_exp_neg_lllog_plus_llog_zero (a := 1 / 2) (b := 1) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [neg_div] using hexp_zero.const_mul (4 * (r : ℝ)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- **Theorem `5.2` (`\ref{bttRandom}`, tight twins)**: for every fixed integer `r ≥ 2`, a uniform
random permutation $\Pi_n \in S_n$ satisfies
$$tt^{(r)}(\Pi_n) = \left(\frac{1}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}$$
asymptotically almost surely as $n \to \infty$. -/
theorem ttPerm_aas {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      |(ttPerm r π : ℝ) / (Real.log n / Real.log (Real.log n)) - 1 / ((r : ℝ) - 1)| < ε} := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hc_pos : 0 < 1 / ((r : ℝ) - 1) := by positivity
  have hδ_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  have hlow_aas : Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      ⌊(1 / ((r : ℝ) - 1)) * (Real.log n / Real.log (Real.log n))⌋₊ ≤ ttPerm r π} :=
    (kMinus_le_bttPerm_aas hr).mono fun n π (hπ : π ∈ _) ↦
      (show _ ≤ bttPerm r π from hπ).trans (bttPerm_le_ttPerm (by omega) π)
  exact aas_div_L_near_of_floor_bounds (fun _ ↦ ttPerm r) (1 / ((r : ℝ) - 1)) ε hc_pos hε
    hlow_aas (ttPerm_lt_kPlus_aas hr hδ_pos)

/-- **Theorem `5.2` (`\ref{bttRandom}`, block-tight twins)**: for every fixed integer `r ≥ 2`, a
uniform random permutation $\Pi_n \in S_n$ satisfies
$$btt^{(r)}(\Pi_n) = \left(\frac{1}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}$$
asymptotically almost surely as $n \to \infty$. -/
theorem bttPerm_aas {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      |(bttPerm r π : ℝ) / (Real.log n / Real.log (Real.log n)) - 1 / ((r : ℝ) - 1)| < ε} := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hc_pos : 0 < 1 / ((r : ℝ) - 1) := by positivity
  have hδ_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  have hhigh_aas : Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      bttPerm r π < ⌊(1 / ((r : ℝ) - 1) + min (ε / 2) (1 / 2) / 2) *
        (Real.log n / Real.log (Real.log n))⌋₊ + 1} :=
    (ttPerm_lt_kPlus_aas hr hδ_pos).mono fun n π (hπ : π ∈ _) ↦
      (bttPerm_le_ttPerm (by omega) π).trans_lt (show ttPerm r π < _ from hπ)
  exact aas_div_L_near_of_floor_bounds (fun _ ↦ bttPerm r) (1 / ((r : ℝ) - 1)) ε hc_pos hε
    (kMinus_le_bttPerm_aas hr) hhigh_aas

/-- **Theorem `5.2` (`\ref{bttRandom}`, simultaneous form)**: for every fixed integer `r ≥ 2`,
both $tt^{(r)}(\Pi_n)$ and $btt^{(r)}(\Pi_n)$ simultaneously equal
$\left(\frac{1}{r - 1} + o(1)\right) \frac{\log n}{\log \log n}$ asymptotically almost surely as
$n \to \infty$. -/
theorem ttPerm_and_bttPerm_aas {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Aas fun n : ℕ ↦ {π : Equiv.Perm (Fin n) |
      |(ttPerm r π : ℝ) / (Real.log n / Real.log (Real.log n)) - 1 / ((r : ℝ) - 1)| < ε ∧
      |(bttPerm r π : ℝ) / (Real.log n / Real.log (Real.log n)) - 1 / ((r : ℝ) - 1)| < ε} :=
  (ttPerm_aas hr hε).inter (bttPerm_aas hr hε)

end TightTwinsRandom

end Papers.arxiv_2105_02591
