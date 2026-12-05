module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.BallotEnumeration

/-!
# Generating Function of Symmetrized Ballot Factor Numbers

Formalizes Section 3.2 and Section 4 uniqueness (`arXiv:2102.08508v1`) under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2102.08508».symmBallotFactor_zero_middle` (`d = 0`),
  `Papers.«arxiv-2102.08508».factorEulerian_add_pred_eq_sum_ballot`: $E + E$ recurrence.
* `Papers.«arxiv-2102.08508».ballotFactorGF_mul_flipTX_add`,
  `Papers.«arxiv-2102.08508».toLaurentFirstVar_ballotFactorGF_mul_add`,
  `Papers.«arxiv-2102.08508».eq_ballotFactorGF_of_mul_flipTX_add`: $B(t, x, y)$ functional eqn.

## Source correspondence
* `main.tex` (`arXiv:2102.08508v1`, lines 574–668, 781): Theorem 3.3
  (`\label{recendj}`, `\label{E+E}`) and Theorem 3.4 (`\label{D1}`, `\label{Btxy}`).
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm
open scoped LaurentPolynomial

/-! ### 1. Peak-Factor Characterization across Lowest-Point Cuts -/

section PeakFactorGluing

private def HasSymmPeakFactor {m : ℕ} (j : ℕ) (σ : Perm (Fin m)) : Prop :=
  ∃ p : ℕ, ∃ hp : p + 2 < m,
    (σ ⟨p + 1, by omega⟩ : ℕ) = m - 1 ∧
      (((σ ⟨p, by omega⟩ : ℕ) = 0 ∧ (σ ⟨p + 2, hp⟩ : ℕ) = j - 1) ∨
        ((σ ⟨p, by omega⟩ : ℕ) = j - 1 ∧ (σ ⟨p + 2, hp⟩ : ℕ) = 0))

private instance instDecidableHasSymmPeakFactor {m : ℕ} (j : ℕ) :
    DecidablePred (HasSymmPeakFactor (m := m) j) := fun σ ↦
  decidable_of_iff
    (∃ p : Fin m, ∃ hp : (p : ℕ) + 2 < m,
      (σ ⟨(p : ℕ) + 1, by omega⟩ : ℕ) = m - 1 ∧
        (((σ p : ℕ) = 0 ∧ (σ ⟨(p : ℕ) + 2, hp⟩ : ℕ) = j - 1) ∨
          ((σ p : ℕ) = j - 1 ∧ (σ ⟨(p : ℕ) + 2, hp⟩ : ℕ) = 0)))
    ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨⟨p, by omega⟩, hp, h⟩⟩

private lemma hasSymmPeakFactor_bounds {m u : ℕ} {σ : Perm (Fin m)}
    (h : HasSymmPeakFactor (u + 2) σ) : u + 3 ≤ m := by
  obtain ⟨p, hp, hm1, ⟨_, hu⟩ | ⟨hu, _⟩⟩ := h
  · have hlt := (σ ⟨p + 2, hp⟩).isLt
    have hne : σ ⟨p + 2, hp⟩ ≠ σ ⟨p + 1, by omega⟩ := fun heq ↦ by
      have := congr_arg Fin.val (σ.injective heq); simp at this
    have := mt Fin.ext hne; omega
  · have hlt := (σ ⟨p, by omega⟩).isLt
    have hne : σ ⟨p, by omega⟩ ≠ σ ⟨p + 1, by omega⟩ := fun heq ↦ by
      have := congr_arg Fin.val (σ.injective heq); simp at this
    have := mt Fin.ext hne; omega

private lemma hasSymmPeakFactor_iff_or {m j : ℕ} (hm : 3 ≤ m) (hj2 : 2 ≤ j) (hjm : j + 1 ≤ m)
    (σ : Perm (Fin m)) :
    HasSymmPeakFactor j σ ↔
      HasWordFactor σ [⟨0, by omega⟩, ⟨m - 1, by omega⟩, ⟨j - 1, by omega⟩] ∨
        HasWordFactor σ [⟨j - 1, by omega⟩, ⟨m - 1, by omega⟩, ⟨0, by omega⟩] := by
  rw [hasWordFactor_triple_iff, hasWordFactor_triple_iff]; simp only [Fin.ext_iff]
  exact ⟨fun ⟨p, hp, hm1, h⟩ ↦ h.elim (fun ⟨h0, hj⟩ ↦ Or.inl ⟨p, hp, h0, hm1, hj⟩)
      (fun ⟨hj, h0⟩ ↦ Or.inr ⟨p, hp, hj, hm1, h0⟩),
    fun h ↦ h.elim (fun ⟨p, hp, h0, hm1, hj⟩ ↦ ⟨p, hp, hm1, Or.inl ⟨h0, hj⟩⟩)
      (fun ⟨p, hp, hj, hm1, h0⟩ ↦ ⟨p, hp, hm1, Or.inr ⟨hj, h0⟩⟩)⟩

private lemma not_both_wordFactors {m j : ℕ} (hm : 3 ≤ m) (hj2 : 2 ≤ j) (hjm : j + 1 ≤ m)
    (σ : Perm (Fin m)) :
    ¬ (HasWordFactor σ [⟨0, by omega⟩, ⟨m - 1, by omega⟩, ⟨j - 1, by omega⟩] ∧
      HasWordFactor σ [⟨j - 1, by omega⟩, ⟨m - 1, by omega⟩, ⟨0, by omega⟩]) := by
  rintro ⟨h1, h2⟩
  obtain ⟨p₁, hp₁, ha₁, hb₁, _⟩ := (hasWordFactor_triple_iff σ _ _ _).mp h1
  obtain ⟨p₂, hp₂, ha₂, hb₂, _⟩ := (hasWordFactor_triple_iff σ _ _ _).mp h2
  have hp_eq : p₁ = p₂ := by
    have := congr_arg Fin.val (σ.injective (hb₁.trans hb₂.symm)); simp at this; omega
  subst hp_eq
  have := congr_arg Fin.val (ha₁.symm.trans ha₂); simp at this; omega

/-- Any ballot factor $i n j$ forces at least one descent ($n > j$), so $b_{n,0}(i, j) = 0$. -/
theorem ballotFactorCount_zero_middle (n i j : ℤ) : ballotFactorCount n 0 i j = 0 := by
  by_cases hb : 3 ≤ n ∧ 0 ≤ (0 : ℤ) ∧ 2 * (0 : ℤ) < n ∧
      1 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j < n ∧ i ≠ j
  · lift n to ℕ using (by omega); lift i to ℕ using (by omega); lift j to ℕ using (by omega)
    change ballotFactorCount (n : ℕ) (0 : ℕ) (i : ℕ) (j : ℕ) = 0
    rw [ballotFactorCount_natCast (by omega) 0 (by omega) (by omega) (by omega) (by omega),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨hdes, hwf⟩
    obtain ⟨p, hp, _, hb', hc'⟩ := (hasWordFactor_triple_iff σ _ _ _).mp hwf
    have hgt : σ ⟨p + 2, hp⟩ < σ ⟨p + 1, by omega⟩ := by rw [hb', hc', Fin.lt_def]; simp; omega
    have hpos : 0 < σ.descentCount := Finset.card_pos.mpr
      ⟨⟨p + 1, by omega⟩, (mem_descentSet_iff σ _).mpr ((isDescentAt_iff σ _).mpr ⟨hp, hgt⟩)⟩
    omega
  · exact ballotFactorCount_eq_zero_of_not_bounds hb

/-- Symmetrized ballot factor count vanishes at $d = 0$: $b(n, 0, j) = 0$. -/
theorem symmBallotFactor_zero_middle (n j : ℤ) : symmBallotFactor n 0 j = 0 := by
  rw [symmBallotFactor_def, ballotFactorCount_zero_middle, ballotFactorCount_zero_middle]

private lemma card_filter_hasSymmPeakFactor_eq_symmBallotFactor (m u : ℕ) (z : ℤ) :
    ((ballotPermFinset m).filter fun σ : Perm (Fin m) ↦
      (σ.descentCount : ℤ) = z ∧ HasSymmPeakFactor (u + 2) σ).card =
      symmBallotFactor m z ((u : ℤ) + 2) := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    by_cases hum : u + 3 ≤ m
    · rw [show ((u : ℤ) + 2) = ((u + 2 : ℕ) : ℤ) by omega, symmBallotFactor_def,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
        ballotFactorCount_natCast (by omega) z le_rfl (by omega) (by omega) (by omega),
        ballotFactorCount_natCast (by omega) z (by omega) (by omega) le_rfl (by omega)]
      let A := (ballotPermFinset m).filter fun σ : Perm (Fin m) ↦ σ.descentCount = z ∧
        HasWordFactor σ [⟨1 - 1, by omega⟩, ⟨m - 1, by omega⟩, ⟨u + 2 - 1, by omega⟩]
      let B := (ballotPermFinset m).filter fun σ : Perm (Fin m) ↦ σ.descentCount = z ∧
        HasWordFactor σ [⟨u + 2 - 1, by omega⟩, ⟨m - 1, by omega⟩, ⟨1 - 1, by omega⟩]
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun σ hA hB ↦
        not_both_wordFactors (by omega) (j := u + 2) (by omega) (by omega) σ
          ⟨(Finset.mem_filter.mp hA).2.2, (Finset.mem_filter.mp hB).2.2⟩
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext σ
      simp only [A, B, Finset.mem_filter, Finset.mem_union, Nat.cast_inj,
        hasSymmPeakFactor_iff_or (by omega : 3 ≤ m) (by omega : 2 ≤ u + 2) (by omega)]; tauto
    · rw [symmBallotFactor_eq_zero_of_not_bounds (by omega), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      exact fun σ _ ⟨_, hpk⟩ ↦ hum (hasSymmPeakFactor_bounds hpk)
  · rw [symmBallotFactor_eq_zero_of_not_bounds (by omega), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; intro σ _; omega

private abbrev midValPred (n j : ℕ) (x : Fin n) : Prop :=
  1 ≤ (x : ℕ) ∧ (x : ℕ) < j - 1

private lemma orderEmbOfFin_extremes_and_mid {n m j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) {T : Finset (Fin n)} (hT : T.card = m)
    (h0 : ⟨0, by omega⟩ ∈ T) (hmax : ⟨n - 1, by omega⟩ ∈ T) (hj : ⟨j - 1, by omega⟩ ∈ T) :
    let u := (T.filter (midValPred n j)).card
    ∃ hum : u + 3 ≤ m,
      T.orderEmbOfFin hT ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
        T.orderEmbOfFin hT ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧
        T.orderEmbOfFin hT ⟨u + 1, by omega⟩ = ⟨j - 1, by omega⟩ := by
  intro u
  let e := T.orderEmbOfFin hT
  have hmap : Finset.univ.map e.toEmbedding = T := Finset.map_orderEmbOfFin_univ T hT
  have hex_mem : ∀ x ∈ T, ∃ k : Fin m, e k = x := fun x hx ↦ by
    rw [← hmap, Finset.mem_map] at hx; obtain ⟨k, _, hk⟩ := hx; exact ⟨k, hk⟩
  have hrank : ∀ k : Fin m, (T.filter (· < e k)).card = (k : ℕ) := fun k ↦ by
    rw [← hmap, Finset.filter_map, Finset.card_map,
      show Finset.univ.filter ((· < e k) ∘ e.toEmbedding) = Finset.Iio k
        by ext i; simp [Function.comp, e.lt_iff_lt], Fin.card_Iio]
  obtain ⟨k0, hk0⟩ := hex_mem ⟨0, by omega⟩ h0
  obtain ⟨km, hkm⟩ := hex_mem ⟨n - 1, by omega⟩ hmax
  obtain ⟨kj, hkj⟩ := hex_mem ⟨j - 1, by omega⟩ hj
  have hk0_val : (k0 : ℕ) = 0 := by
    rw [← hrank k0, hk0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; simp [Fin.lt_def]
  have hkm_val : (km : ℕ) = m - 1 := by
    have hfilt : T.filter (· < ⟨n - 1, by omega⟩) = T.erase ⟨n - 1, by omega⟩ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Fin.lt_def]
      refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨fun heq ↦ by subst heq; simp at hlt, hx⟩, fun ⟨hne, hx⟩ ↦ ⟨hx, ?_⟩⟩
      have hv : (x : ℕ) ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      have := x.isLt; simp; omega
    have hr := hrank km; rw [hkm, hfilt, Finset.card_erase_of_mem hmax, hT] at hr; exact hr.symm
  have hkj_val : (kj : ℕ) = u + 1 := by
    have hfilt : T.filter (· < ⟨j - 1, by omega⟩) =
        insert ⟨0, by omega⟩ (T.filter (midValPred n j)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, midValPred]
      refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (eq_or_ne (x : ℕ) 0).elim Or.inl fun h ↦ Or.inr ⟨hx, by omega, by simpa using hlt⟩
      · rcases h with h | ⟨hx, _, hlt⟩
        · exact ⟨by rwa [(Fin.ext h : x = ⟨0, by omega⟩)], by simp [h]; omega⟩
        · exact ⟨hx, by simpa using hlt⟩
    have hnot : (⟨0, by omega⟩ : Fin n) ∉ T.filter (midValPred n j) := by simp [midValPred]
    have hr := hrank kj
    rw [hkj, hfilt, Finset.card_insert_of_notMem hnot] at hr; dsimp only [u]; omega
  have hum : u + 3 ≤ m := by
    have hlt : kj < km := by rw [← e.lt_iff_lt, hkj, hkm, Fin.lt_def]; simp; omega
    have : (kj : ℕ) < (km : ℕ) := hlt
    have := km.isLt; omega
  have hk0' : k0 = ⟨0, by omega⟩ := Fin.ext hk0_val
  have hkm' : km = ⟨m - 1, by omega⟩ := Fin.ext hkm_val
  have hkj' : kj = ⟨u + 1, by omega⟩ := Fin.ext hkj_val
  exact ⟨hum, by rw [← hk0', hk0], by rw [← hkm', hkm], by rw [← hkj', hkj]⟩

private lemma orderEmb_peak_iff {n m j u : ℕ} (hn : 3 ≤ n) (hjn : j + 1 ≤ n) (hum : u + 3 ≤ m)
    (e : Fin m ↪o Fin n) (he0 : e ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hem : e ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩)
    (heu : e ⟨u + 1, by omega⟩ = ⟨j - 1, by omega⟩) (a b c : Fin m) :
    ((e b : ℕ) = n - 1 ∧
      (((e a : ℕ) = 0 ∧ (e c : ℕ) = j - 1) ∨ ((e a : ℕ) = j - 1 ∧ (e c : ℕ) = 0))) ↔
    ((b : ℕ) = m - 1 ∧
      (((a : ℕ) = 0 ∧ (c : ℕ) = u + 1) ∨ ((a : ℕ) = u + 1 ∧ (c : ℕ) = 0))) := by
  have hv0 (x : Fin m) : (e x : ℕ) = 0 ↔ (x : ℕ) = 0 := by
    change (e x : ℕ) = (⟨0, by omega⟩ : Fin n).val ↔ (x : ℕ) = (⟨0, by omega⟩ : Fin m).val
    rw [← Fin.ext_iff, ← he0, e.eq_iff_eq, Fin.ext_iff]
  have hvm (x : Fin m) : (e x : ℕ) = n - 1 ↔ (x : ℕ) = m - 1 := by
    change (e x : ℕ) = (⟨n - 1, by omega⟩ : Fin n).val ↔ (x : ℕ) = (⟨m - 1, by omega⟩ : Fin m).val
    rw [← Fin.ext_iff, ← hem, e.eq_iff_eq, Fin.ext_iff]
  have hvu (x : Fin m) : (e x : ℕ) = j - 1 ↔ (x : ℕ) = u + 1 := by
    change (e x : ℕ) = (⟨j - 1, by omega⟩ : Fin n).val ↔ (x : ℕ) = (⟨u + 1, by omega⟩ : Fin m).val
    rw [← Fin.ext_iff, ← heu, e.eq_iff_eq, Fin.ext_iff]
  rw [hvm, hv0, hvu, hv0, hvu]

private lemma prefixHeight_peak_triple {n : ℕ} (σ : Perm (Fin n)) {p : ℕ} (hp : p + 2 < n)
    (ha : (σ ⟨p, by omega⟩ : ℕ) < n - 1) (hb : (σ ⟨p + 1, by omega⟩ : ℕ) = n - 1)
    (hc : (σ ⟨p + 2, hp⟩ : ℕ) < n - 1) :
    prefixHeight σ ⟨p + 1, by omega⟩ = prefixHeight σ ⟨p, by omega⟩ + 1 ∧
      prefixHeight σ ⟨p + 2, hp⟩ = prefixHeight σ ⟨p, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hs1 := prefixHeight_succ σ ⟨p, by omega⟩
  have hs2 := prefixHeight_succ σ ⟨p + 1, by omega⟩
  have hlt1 : σ ⟨p, by omega⟩ < σ ⟨p + 1, by omega⟩ := by rw [Fin.lt_def]; simp at ha hb ⊢; omega
  have hlt2 : ¬ σ ⟨p + 1, by omega⟩ < σ ⟨p + 2, hp⟩ := by rw [Fin.lt_def]; simp at hb hc ⊢; omega
  simp only [Fin.succ_mk, Fin.castSucc_mk, hlt1, hlt2, ↓reduceIte] at hs1 hs2
  change prefixHeight σ ⟨p + 2, hp⟩ = prefixHeight σ ⟨p + 1, by omega⟩ + -1 at hs2
  exact ⟨hs1, by omega⟩

private abbrev LeftPeakCond (n j : ℕ) (hn : 3 ≤ n) (hj : j + 1 ≤ n)
    {l : ℕ} (S : Finset (Fin n)) (ρ : Perm (Fin l)) : Prop :=
  ⟨0, by omega⟩ ∈ S ∧ ⟨n - 1, by omega⟩ ∈ S ∧ ⟨j - 1, by omega⟩ ∈ S ∧
    HasSymmPeakFactor ((S.filter (midValPred n j)).card + 2) ρ

private abbrev RightPeakCond (n j : ℕ) (hn : 3 ≤ n) (hj : j + 1 ≤ n)
    {l : ℕ} (S : Finset (Fin n)) (τ : Perm (Fin (n - l))) : Prop :=
  ⟨0, by omega⟩ ∈ Sᶜ ∧ ⟨n - 1, by omega⟩ ∈ Sᶜ ∧ ⟨j - 1, by omega⟩ ∈ Sᶜ ∧
    HasSymmPeakFactor ((Sᶜ.filter (midValPred n j)).card + 2) τ

private lemma not_leftPeakCond_and_rightPeakCond {n j l : ℕ} (hn : 3 ≤ n) (hj : j + 1 ≤ n)
    (S : Finset (Fin n)) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) :
    ¬ (LeftPeakCond n j hn hj S ρ ∧ RightPeakCond n j hn hj S τ) :=
  fun ⟨hL, hR⟩ ↦ (Finset.mem_compl.mp hR.1) hL.1

private lemma triple_mem_of_peak {n j : ℕ} (hn : 3 ≤ n) (hjn : j + 1 ≤ n)
    {T : Finset (Fin n)} {x y z : Fin n} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hym : (y : ℕ) = n - 1)
    (hxz : ((x : ℕ) = 0 ∧ (z : ℕ) = j - 1) ∨ ((x : ℕ) = j - 1 ∧ (z : ℕ) = 0)) :
    ⟨0, by omega⟩ ∈ T ∧ ⟨n - 1, by omega⟩ ∈ T ∧ ⟨j - 1, by omega⟩ ∈ T := by
  refine ⟨?_, by rwa [← (Fin.ext hym : y = ⟨n - 1, by omega⟩)], ?_⟩
  · rcases hxz with ⟨h0, _⟩ | ⟨_, h0⟩
    · rwa [← (Fin.ext h0 : x = ⟨0, by omega⟩)]
    · rwa [← (Fin.ext h0 : z = ⟨0, by omega⟩)]
  · rcases hxz with ⟨_, hj⟩ | ⟨hj, _⟩
    · rwa [← (Fin.ext hj : z = ⟨j - 1, by omega⟩)]
    · rwa [← (Fin.ext hj : x = ⟨j - 1, by omega⟩)]

private lemma gluePerm_hasSymmPeakFactor_iff {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) (hρ : IsBallot ρ) (hτ : IsBallot τ) :
    HasSymmPeakFactor j (gluePerm S hS ρ τ) ↔
      LeftPeakCond n j hn hjn S ρ ∨ RightPeakCond n j hn hjn S τ := by
  have hl : l ≤ n := hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin n)
  have hSc : Sᶜ.card = n - l := by rw [Finset.card_compl, Fintype.card_fin, hS]
  set σ := gluePerm S hS ρ τ
  constructor
  · rintro ⟨p, hp, hm1, hside⟩
    have ha_lt : (σ ⟨p, by omega⟩ : ℕ) < n - 1 := by rcases hside with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hc_lt : (σ ⟨p + 2, hp⟩ : ℕ) < n - 1 := by rcases hside with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨hstep1, hstep2⟩ := prefixHeight_peak_triple σ hp ha_lt hm1 hc_lt
    have hno_straddle : p + 2 < l ∨ l ≤ p := by
      by_cases hcut : glueCutIsLeft S hS ρ τ
      · obtain ⟨hln, hmin⟩ := gluePerm_minLowestPoint_of_left (by omega) S hS ρ τ hρ hτ hcut
        obtain ⟨hlt_min, _⟩ := (minLowestPoint_eq_iff (by omega) σ ⟨l, hln⟩).mp hmin
        have hne1 : l ≠ p + 1 := fun heq ↦ by
          have h1 := hlt_min ⟨p, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          have h2 := congr_arg (prefixHeight σ)
            (Fin.ext (by dsimp; omega) : (⟨l, hln⟩ : Fin n) = ⟨p + 1, by omega⟩)
          omega
        have hne2 : l ≠ p + 2 := fun heq ↦ by
          have h1 := hlt_min ⟨p, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          have h2 := congr_arg (prefixHeight σ)
            (Fin.ext (by dsimp; omega) : (⟨l, hln⟩ : Fin n) = ⟨p + 2, hp⟩)
          omega
        omega
      · obtain ⟨hl1, hln1, hmax⟩ := gluePerm_maxLowestPoint_of_right (by omega) S hS ρ τ hρ hτ hcut
        obtain ⟨hle_max, hlt_max⟩ := (maxLowestPoint_eq_iff (by omega) σ ⟨l - 1, hln1⟩).mp hmax
        have hne1 : l - 1 ≠ p + 1 := fun heq ↦ by
          have h1 := hle_max ⟨p, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
          have h2 := congr_arg (prefixHeight σ)
            (Fin.ext (by dsimp; omega) : (⟨l - 1, hln1⟩ : Fin n) = ⟨p + 1, by omega⟩)
          omega
        have hne2 : l - 1 ≠ p := fun heq ↦ by
          have h1 := hlt_max ⟨p + 2, hp⟩ (Fin.lt_def.mpr (by dsimp; omega))
          have h2 := congr_arg (prefixHeight σ)
            (Fin.ext (by dsimp; omega) : (⟨l - 1, hln1⟩ : Fin n) = ⟨p, by omega⟩)
          omega
        omega
    rcases hno_straddle with hlt_l | hge_l
    · left
      obtain ⟨h0_m, hmax_m, hj_m⟩ := triple_mem_of_peak hn hjn
        ((gluePerm_mem_iff_lt S hS ρ τ _).mpr (by dsimp; omega))
        ((gluePerm_mem_iff_lt S hS ρ τ _).mpr (by dsimp; omega))
        ((gluePerm_mem_iff_lt S hS ρ τ _).mpr (by dsimp; omega)) hm1 hside
      obtain ⟨hum, he0, hem, heu⟩ := orderEmbOfFin_extremes_and_mid hn hj2 hjn hS h0_m hmax_m hj_m
      have hg0 : σ ⟨p, by omega⟩ = S.orderEmbOfFin hS (ρ ⟨l - 3 - p + 2, by omega⟩) := by
        rw [gluePerm_apply_lt S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hg1 : σ ⟨p + 1, by omega⟩ = S.orderEmbOfFin hS (ρ ⟨l - 3 - p + 1, by omega⟩) := by
        rw [gluePerm_apply_lt S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hg2 : σ ⟨p + 2, hp⟩ = S.orderEmbOfFin hS (ρ ⟨l - 3 - p, by omega⟩) := by
        rw [gluePerm_apply_lt S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hiff := (orderEmb_peak_iff hn hjn hum (S.orderEmbOfFin hS) he0 hem heu
        (ρ ⟨l - 3 - p + 2, by omega⟩) (ρ ⟨l - 3 - p + 1, by omega⟩)
        (ρ ⟨l - 3 - p, by omega⟩)).mp (by rw [← hg0, ← hg1, ← hg2]; exact ⟨hm1, hside⟩)
      refine ⟨h0_m, hmax_m, hj_m, l - 3 - p, by omega, hiff.1, ?_⟩
      exact hiff.2.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, by omega⟩)
    · right
      obtain ⟨h0_m, hmax_m, hj_m⟩ := triple_mem_of_peak hn hjn
        (Finset.mem_compl.mpr (mt (gluePerm_mem_iff_lt S hS ρ τ _).mp (by dsimp; omega)))
        (Finset.mem_compl.mpr (mt (gluePerm_mem_iff_lt S hS ρ τ _).mp (by dsimp; omega)))
        (Finset.mem_compl.mpr (mt (gluePerm_mem_iff_lt S hS ρ τ _).mp (by dsimp; omega))) hm1 hside
      obtain ⟨hum, he0, hem, heu⟩ := orderEmbOfFin_extremes_and_mid hn hj2 hjn hSc h0_m hmax_m hj_m
      have hg0 : σ ⟨p, by omega⟩ = Sᶜ.orderEmbOfFin hSc (τ ⟨p - l, by omega⟩) := by
        rw [gluePerm_apply_ge S hS ρ τ (by dsimp; omega)]
      have hg1 : σ ⟨p + 1, by omega⟩ = Sᶜ.orderEmbOfFin hSc (τ ⟨p - l + 1, by omega⟩) := by
        rw [gluePerm_apply_ge S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hg2 : σ ⟨p + 2, hp⟩ = Sᶜ.orderEmbOfFin hSc (τ ⟨p - l + 2, by omega⟩) := by
        rw [gluePerm_apply_ge S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hiff := (orderEmb_peak_iff hn hjn hum (Sᶜ.orderEmbOfFin hSc) he0 hem heu
        (τ ⟨p - l, by omega⟩) (τ ⟨p - l + 1, by omega⟩)
        (τ ⟨p - l + 2, by omega⟩)).mp (by rw [← hg0, ← hg1, ← hg2]; exact ⟨hm1, hside⟩)
      refine ⟨h0_m, hmax_m, hj_m, p - l, by omega, hiff.1, ?_⟩
      exact hiff.2.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h2⟩)
  · rintro (⟨h0, hmax, hj', q, hq, hq1, hqside⟩ | ⟨h0, hmax, hj', q, hq, hq1, hqside⟩)
    · obtain ⟨hum, he0, hem, heu⟩ := orderEmbOfFin_extremes_and_mid hn hj2 hjn hS h0 hmax hj'
      have hg0 : σ ⟨l - 3 - q, by omega⟩ = S.orderEmbOfFin hS (ρ ⟨q + 2, hq⟩) := by
        rw [gluePerm_apply_lt S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hg1 : σ ⟨l - 3 - q + 1, by omega⟩ = S.orderEmbOfFin hS (ρ ⟨q + 1, by omega⟩) := by
        rw [gluePerm_apply_lt S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hg2 : σ ⟨l - 3 - q + 2, by omega⟩ = S.orderEmbOfFin hS (ρ ⟨q, by omega⟩) := by
        rw [gluePerm_apply_lt S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hqside' : ((ρ ⟨q + 2, hq⟩ : ℕ) = 0 ∧
            (ρ ⟨q, by omega⟩ : ℕ) = (S.filter (midValPred n j)).card + 1) ∨
          ((ρ ⟨q + 2, hq⟩ : ℕ) = (S.filter (midValPred n j)).card + 1 ∧
            (ρ ⟨q, by omega⟩ : ℕ) = 0) :=
        hqside.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, by omega⟩)
      have hiff := (orderEmb_peak_iff hn hjn hum (S.orderEmbOfFin hS) he0 hem heu
        (ρ ⟨q + 2, hq⟩) (ρ ⟨q + 1, by omega⟩) (ρ ⟨q, by omega⟩)).mpr ⟨hq1, hqside'⟩
      exact ⟨l - 3 - q, by omega, by simpa only [hg0, hg1, hg2] using hiff⟩
    · obtain ⟨hum, he0, hem, heu⟩ := orderEmbOfFin_extremes_and_mid hn hj2 hjn hSc h0 hmax hj'
      have hg0 : σ ⟨l + q, by omega⟩ = Sᶜ.orderEmbOfFin hSc (τ ⟨q, by omega⟩) := by
        rw [gluePerm_apply_ge S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hg1 : σ ⟨l + q + 1, by omega⟩ = Sᶜ.orderEmbOfFin hSc (τ ⟨q + 1, by omega⟩) := by
        rw [gluePerm_apply_ge S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hg2 : σ ⟨l + q + 2, by omega⟩ = Sᶜ.orderEmbOfFin hSc (τ ⟨q + 2, hq⟩) := by
        rw [gluePerm_apply_ge S hS ρ τ (by dsimp; omega)]; congr 2; exact Fin.ext (by dsimp; omega)
      have hqside' : ((τ ⟨q, by omega⟩ : ℕ) = 0 ∧
            (τ ⟨q + 2, hq⟩ : ℕ) = (Sᶜ.filter (midValPred n j)).card + 1) ∨
          ((τ ⟨q, by omega⟩ : ℕ) = (Sᶜ.filter (midValPred n j)).card + 1 ∧
            (τ ⟨q + 2, hq⟩ : ℕ) = 0) :=
        hqside.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h2⟩)
      have hiff := (orderEmb_peak_iff hn hjn hum (Sᶜ.orderEmbOfFin hSc) he0 hem heu
        (τ ⟨q, by omega⟩) (τ ⟨q + 1, by omega⟩) (τ ⟨q + 2, hq⟩)).mpr ⟨hq1, hqside'⟩
      exact ⟨l + q, by omega, by simpa only [hg0, hg1, hg2] using hiff⟩

private lemma card_filter_val_Ico {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ (x : ℕ) ∧ (x : ℕ) < b).card = b - a := by
  refine (Finset.card_bij (fun (x : Fin n) _ ↦ (x : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans
    (Nat.card_Ico a b)
  · intro x hx; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
  · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩

private lemma card_filter_midValPred_eq {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n) :
    (Finset.univ.filter (midValPred n j)).card = j - 2 := by
  simpa [midValPred] using (card_filter_val_Ico (n := n) (a := 1) (b := j - 1) (by omega)).trans
    (by omega)

private lemma card_powersetCard_three_mid {n j m u : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) (hum : u + 3 ≤ m) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter fun T ↦
      ⟨0, by omega⟩ ∈ T ∧ ⟨n - 1, by omega⟩ ∈ T ∧ ⟨j - 1, by omega⟩ ∈ T ∧
        (T.filter (midValPred n j)).card = u).card =
      (j - 2).choose u * (n - j - 1).choose (m - 3 - u) := by
  let P₀ : Finset (Fin n) := {⟨0, by omega⟩, ⟨j - 1, by omega⟩, ⟨n - 1, by omega⟩}
  let P₁ : Finset (Fin n) := Finset.univ.filter (midValPred n j)
  let P₂ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ j ≤ (x : ℕ) ∧ (x : ℕ) < n - 1
  have hP₀_card : P₀.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_singleton]
  have hd01 : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦ by
    simp only [P₀, P₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, midValPred,
      Fin.ext_iff] at hx0 hx1; omega
  have hd02 : Disjoint P₀ P₂ := Finset.disjoint_left.mpr fun x hx0 hx2 ↦ by
    simp only [P₀, P₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Fin.ext_iff] at hx0 hx2; omega
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [P₁, P₂, Finset.mem_filter, midValPred] at hx1 hx2; omega
  have hpart (x : Fin n) : x ∈ P₀ ∨ x ∈ P₁ ∨ x ∈ P₂ := by
    have := x.isLt
    simp only [P₀, P₁, P₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, midValPred, Fin.ext_iff]; omega
  have hP₂_card : P₂.card = n - j - 1 :=
    (card_filter_val_Ico (n := n) (a := j) (b := n - 1) (by omega)).trans (by omega)
  rw [← card_filter_midValPred_eq hj2 hjn, ← hP₂_card, ← Finset.card_powersetCard,
    ← Finset.card_powersetCard, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun ab _ ↦ P₀ ∪ ab.1 ∪ ab.2) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hab
    obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).1
    obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hab).2
    have hd0A : Disjoint P₀ A := hd01.mono_right hA_sub
    have hd0AB : Disjoint (P₀ ∪ A) B :=
      Finset.disjoint_union_left.mpr ⟨hd02.mono_right hB_sub, hd12.mono hA_sub hB_sub⟩
    have hcard : (P₀ ∪ A ∪ B).card = m := by
      rw [Finset.card_union_of_disjoint hd0AB, Finset.card_union_of_disjoint hd0A,
        hP₀_card, hA_card, hB_card]; omega
    have hfilt : (P₀ ∪ A ∪ B).filter (midValPred n j) = A := Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hmem, hmid⟩ ↦ ?_, fun hxA ↦ ⟨Or.inl (Or.inr hxA),
        (Finset.mem_filter.mp (hA_sub hxA)).2⟩⟩
      have hxP₁ : x ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid⟩
      rcases hmem with (hx0 | hxA) | hxB
      · exact absurd hxP₁ (Finset.disjoint_left.mp hd01 hx0)
      · exact hxA
      · exact absurd (hB_sub hxB) (Finset.disjoint_left.mp hd12 hxP₁)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [P₀])),
      Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [P₀])),
      Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [P₀])), by rw [hfilt, hA_card]⟩
  · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    have hA₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h₁).1).1
    have hB₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h₁).2).1
    have hA₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h₂).1).1
    have hB₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h₂).2).1
    have hinter₁ (A B : Finset (Fin n)) (hAs : A ⊆ P₁) (hBs : B ⊆ P₂) :
        (P₀ ∪ A ∪ B) ∩ P₁ = A := Finset.ext fun x ↦ by
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨hm, hx1⟩ ↦ ?_, fun hxA ↦ ⟨Or.inl (Or.inr hxA), hAs hxA⟩⟩
      rcases hm with (hx0 | hxA) | hxB
      · exact absurd hx1 (Finset.disjoint_left.mp hd01 hx0)
      · exact hxA
      · exact absurd (hBs hxB) (Finset.disjoint_left.mp hd12 hx1)
    have hinter₂ (A B : Finset (Fin n)) (hAs : A ⊆ P₁) (hBs : B ⊆ P₂) :
        (P₀ ∪ A ∪ B) ∩ P₂ = B := Finset.ext fun x ↦ by
      simp only [Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨hm, hx2⟩ ↦ ?_, fun hxB ↦ ⟨Or.inr hxB, hBs hxB⟩⟩
      rcases hm with (hx0 | hxA) | hxB
      · exact absurd hx2 (Finset.disjoint_left.mp hd02 hx0)
      · exact absurd hx2 (Finset.disjoint_left.mp hd12 (hAs hxA))
      · exact hxB
    exact Prod.ext ((hinter₁ A₁ B₁ hA₁ hB₁).symm.trans (heq ▸ hinter₁ A₂ B₂ hA₂ hB₂))
      ((hinter₂ A₁ B₁ hA₁ hB₁).symm.trans (heq ▸ hinter₂ A₂ B₂ hA₂ hB₂))
  · intro T hT
    obtain ⟨hTm, h0, hmax, hj', hcard_u⟩ := Finset.mem_filter.mp hT
    have hT_card : T.card = m := (Finset.mem_powersetCard.mp hTm).2
    let A := T ∩ P₁; let B := T ∩ P₂
    have hP₀_sub : P₀ ⊆ T := fun x hx ↦ by
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hT_eq : P₀ ∪ A ∪ B = T := Finset.ext fun x ↦ by
      simp only [A, B, Finset.mem_union, Finset.mem_inter]
      refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim (fun hx ↦ hP₀_sub hx) And.left) And.left,
        fun hxT ↦ ?_⟩
      exact (hpart x).elim (Or.inl ∘ Or.inl) fun h ↦
        h.elim (fun hx1 ↦ Or.inl (Or.inr ⟨hxT, hx1⟩)) (fun hx2 ↦ Or.inr ⟨hxT, hx2⟩)
    have hA_card : A.card = u := by
      have hAe : A = T.filter (midValPred n j) := by ext x; simp [A, P₁]
      rw [hAe, hcard_u]
    have hd0A : Disjoint P₀ A := hd01.mono_right Finset.inter_subset_right
    have hd0AB : Disjoint (P₀ ∪ A) B := Finset.disjoint_union_left.mpr
      ⟨hd02.mono_right Finset.inter_subset_right,
        hd12.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hB_card : B.card = m - 3 - u := by
      have hc := congr_arg Finset.card hT_eq
      rw [Finset.card_union_of_disjoint hd0AB, Finset.card_union_of_disjoint hd0A,
        hP₀_card, hA_card, hT_card] at hc; omega
    exact ⟨(A, B), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, hA_card⟩, Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, hB_card⟩⟩, hT_eq⟩

private lemma card_powersetCard_compl_three_mid {n j l u : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) (hln : l ≤ n) (hum : l + 3 + u ≤ n) :
    ((Finset.powersetCard l (Finset.univ : Finset (Fin n))).filter fun S ↦
      ⟨0, by omega⟩ ∈ Sᶜ ∧ ⟨n - 1, by omega⟩ ∈ Sᶜ ∧ ⟨j - 1, by omega⟩ ∈ Sᶜ ∧
        (Sᶜ.filter (midValPred n j)).card = u).card =
      (j - 2).choose u * (n - j - 1).choose (n - l - 3 - u) := by
  rw [← card_powersetCard_three_mid hn hj2 hjn (m := n - l) (by omega)]
  refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ (fun _ _ _ _ h ↦ compl_inj_iff.mp h) ?_
  · intro S hS; obtain ⟨hSl, hcond⟩ := Finset.mem_filter.mp hS
    have hcard : Sᶜ.card = n - l := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hSl).2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hcond⟩
  · intro T hT; obtain ⟨hTm, hcond⟩ := Finset.mem_filter.mp hT
    have hcard : Tᶜ.card = l := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hTm).2]; omega
    exact ⟨Tᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hcard⟩, by simpa only [compl_compl] using hcond⟩, compl_compl T⟩

private lemma card_ballotEulerian_filter (m : ℕ) (z : ℤ) :
    ((ballotPermFinset m).filter fun σ : Perm (Fin m) ↦ (σ.descentCount : ℤ) = z).card =
      ballotEulerian m z := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz; rw [ballotEulerian_natCast]; congr 1; ext σ; simp [Nat.cast_inj]
  · rw [ballotEulerian_eq_zero_of_lt_zero_right _ (not_le.mp hz), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; intro σ _; omega

private lemma card_ballot_pairs_rightPeak (n l u : ℕ) (d : ℤ) :
    ((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
      (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ) ∧
        HasSymmPeakFactor (u + 2) q.2).card =
      ∑ k ∈ Finset.Iic l,
        ballotEulerian l k * symmBallotFactor ((n - l : ℕ) : ℤ) (d - l + k) ((u : ℤ) + 2) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q ↦ q.1.descentCount) (t := Finset.Iic l)
    fun q _ ↦ Finset.mem_Iic.mpr (by dsimp only; have := q.1.descentCount_le_pred; omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
      (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ) ∧
        HasSymmPeakFactor (u + 2) q.2).filter fun q ↦ q.1.descentCount = k) =
      ((ballotPermFinset l).filter fun ρ ↦ ρ.descentCount = k) ×ˢ
        ((ballotPermFinset (n - l)).filter fun τ ↦
          (τ.descentCount : ℤ) = d - (l : ℤ) + (k : ℤ) ∧ HasSymmPeakFactor (u + 2) τ) := by
    ext ⟨ρ, τ⟩; simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨hρ, hτ⟩, hd, hp⟩, rfl⟩ ↦ ⟨⟨hρ, rfl⟩, ⟨hτ, hd, hp⟩⟩,
      fun ⟨⟨hρ, rfl⟩, ⟨hτ, hd, hp⟩⟩ ↦ ⟨⟨⟨hρ, hτ⟩, hd, hp⟩, rfl⟩⟩
  rw [hprod, Finset.card_product, ballotEulerian_natCast,
    card_filter_hasSymmPeakFactor_eq_symmBallotFactor]

private lemma card_ballot_pairs_leftPeak (n l u : ℕ) (d : ℤ) :
    ((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
      (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ) ∧
        HasSymmPeakFactor (u + 2) q.1).card =
      ∑ k ∈ Finset.Iic l,
        ballotEulerian ((n - l : ℕ) : ℤ) (d - l + k) * symmBallotFactor l k ((u : ℤ) + 2) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q ↦ q.1.descentCount) (t := Finset.Iic l)
    fun q _ ↦ Finset.mem_Iic.mpr (by dsimp only; have := q.1.descentCount_le_pred; omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
      (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ) ∧
        HasSymmPeakFactor (u + 2) q.1).filter fun q ↦ q.1.descentCount = k) =
      ((ballotPermFinset l).filter fun ρ ↦
        (ρ.descentCount : ℤ) = (k : ℤ) ∧ HasSymmPeakFactor (u + 2) ρ) ×ˢ
        ((ballotPermFinset (n - l)).filter fun τ ↦
          (τ.descentCount : ℤ) = d - (l : ℤ) + (k : ℤ)) := by
    ext ⟨ρ, τ⟩; simp only [Finset.mem_filter, Finset.mem_product, Nat.cast_inj]
    exact ⟨fun ⟨⟨⟨hρ, hτ⟩, hd, hp⟩, rfl⟩ ↦ ⟨⟨hρ, rfl, hp⟩, ⟨hτ, hd⟩⟩,
      fun ⟨⟨hρ, rfl, hp⟩, ⟨hτ, hd⟩⟩ ↦ ⟨⟨⟨hρ, hτ⟩, hd, hp⟩, rfl⟩⟩
  rw [hprod, Finset.card_product, card_filter_hasSymmPeakFactor_eq_symmBallotFactor,
    card_ballotEulerian_filter, mul_comm]

end PeakFactorGluing

/-! ### 2. Reversal-Concatenation Recurrence (`\label{recendj}`, Equation `\label{E+E}`) -/

section RecurrenceEndj

private abbrev glueSlice (n l : ℕ) :
    Finset (Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))) :=
  Finset.powersetCard l (Finset.univ : Finset (Fin n)) ×ˢ
    (ballotPermFinset l ×ˢ ballotPermFinset (n - l))

private lemma card_filter_midValPred_mem_Iic {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (T : Finset (Fin n)) : (T.filter (midValPred n j)).card ∈ Finset.Iic (j - 2) :=
  Finset.mem_Iic.mpr <| card_filter_midValPred_eq hj2 hjn ▸
    Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩

private lemma card_sigma_rightPeak {n j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (d : ℤ) :
    ((Finset.Iic n).sigma fun l ↦
      (glueSlice n l).filter fun p ↦
        (p.2.2.descentCount : ℤ) = d - (l : ℤ) + (p.2.1.descentCount : ℤ) ∧
          RightPeakCond n j hn hjn p.1 p.2.2).card =
    ∑ u ∈ Finset.Iic (j - 2), ∑ l ∈ Finset.Iic (n - 3 - u), ∑ k ∈ Finset.Iic l,
      (j - 2).choose u * (n - j - 1).choose (n - l - 3 - u) *
        ballotEulerian l k * symmBallotFactor ((n - l : ℕ) : ℤ) (d - l + k) ((u : ℤ) + 2) := by
  rw [Finset.card_sigma, Finset.sum_congr rfl fun l _ ↦ Finset.card_eq_sum_card_fiberwise
    (f := fun (p : Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))) ↦
      (p.1ᶜ.filter (midValPred n j)).card)
    (t := Finset.Iic (j - 2)) (fun p _ ↦ card_filter_midValPred_mem_Iic hj2 hjn p.1ᶜ),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_le : u ≤ j - 2 := Finset.mem_Iic.mp hu
  rw [← Finset.sum_subset (s₁ := Finset.Iic (n - 3 - u))
    (fun l hl ↦ Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp hl; omega))]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlu : l ≤ n - 3 - u := Finset.mem_Iic.mp hl
    have hprod : (((glueSlice n l).filter fun p ↦
        (p.2.2.descentCount : ℤ) = d - (l : ℤ) + (p.2.1.descentCount : ℤ) ∧
          RightPeakCond n j hn hjn p.1 p.2.2).filter fun p ↦
          (p.1ᶜ.filter (midValPred n j)).card = u) =
        ((Finset.powersetCard l (Finset.univ : Finset (Fin n))).filter fun S ↦
          ⟨0, by omega⟩ ∈ Sᶜ ∧ ⟨n - 1, by omega⟩ ∈ Sᶜ ∧ ⟨j - 1, by omega⟩ ∈ Sᶜ ∧
            (Sᶜ.filter (midValPred n j)).card = u) ×ˢ
        ((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
          (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ) ∧
            HasSymmPeakFactor (u + 2) q.2) := by
      ext ⟨S, ρ, τ⟩; simp only [glueSlice, RightPeakCond, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨⟨hS, hρ, hτ⟩, hd', h0, hm, hj', hpk⟩, rfl⟩ ↦
        ⟨⟨hS, h0, hm, hj', rfl⟩, ⟨⟨hρ, hτ⟩, hd', hpk⟩⟩,
        fun ⟨⟨hS, h0, hm, hj', hcu⟩, ⟨⟨hρ, hτ⟩, hd', hpk⟩⟩ ↦
          ⟨⟨⟨hS, hρ, hτ⟩, hd', h0, hm, hj', hcu.symm ▸ hpk⟩, hcu⟩⟩
    rw [hprod, Finset.card_product,
      card_powersetCard_compl_three_mid hn hj2 hjn (by omega) (by omega),
      card_ballot_pairs_rightPeak, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro l hl hnot
    have hln : l ≤ n := Finset.mem_Iic.mp hl
    have hgt : n - 3 - u < l := not_le.mp (mt Finset.mem_Iic.mpr hnot)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcu
    have hbd := hasSymmPeakFactor_bounds (hcu ▸ (Finset.mem_filter.mp hp).2.2.2.2.2); omega

private lemma card_sigma_leftPeak {n j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (d : ℤ) :
    ((Finset.Iic n).sigma fun l ↦
      (glueSlice n l).filter fun p ↦
        (p.2.2.descentCount : ℤ) = d - (l : ℤ) + (p.2.1.descentCount : ℤ) ∧
          LeftPeakCond n j hn hjn p.1 p.2.1).card =
    ∑ u ∈ Finset.Iic (j - 2), ∑ l ∈ Finset.Icc (u + 3) n, ∑ k ∈ Finset.Iic l,
      (j - 2).choose u * (n - j - 1).choose (l - 3 - u) *
        ballotEulerian ((n - l : ℕ) : ℤ) (d - l + k) * symmBallotFactor l k ((u : ℤ) + 2) := by
  rw [Finset.card_sigma, Finset.sum_congr rfl fun l _ ↦ Finset.card_eq_sum_card_fiberwise
    (f := fun (p : Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))) ↦
      (p.1.filter (midValPred n j)).card)
    (t := Finset.Iic (j - 2)) (fun p _ ↦ card_filter_midValPred_mem_Iic hj2 hjn p.1),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_le : u ≤ j - 2 := Finset.mem_Iic.mp hu
  rw [← Finset.sum_subset (fun l hl ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hl).2)]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hul, hln⟩ := Finset.mem_Icc.mp hl
    have hprod : (((glueSlice n l).filter fun p ↦
        (p.2.2.descentCount : ℤ) = d - (l : ℤ) + (p.2.1.descentCount : ℤ) ∧
          LeftPeakCond n j hn hjn p.1 p.2.1).filter fun p ↦
          (p.1.filter (midValPred n j)).card = u) =
        ((Finset.powersetCard l (Finset.univ : Finset (Fin n))).filter fun S ↦
          ⟨0, by omega⟩ ∈ S ∧ ⟨n - 1, by omega⟩ ∈ S ∧ ⟨j - 1, by omega⟩ ∈ S ∧
            (S.filter (midValPred n j)).card = u) ×ˢ
        ((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
          (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ) ∧
            HasSymmPeakFactor (u + 2) q.1) := by
      ext ⟨S, ρ, τ⟩; simp only [glueSlice, LeftPeakCond, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨⟨hS, hρ, hτ⟩, hd', h0, hm, hj', hpk⟩, rfl⟩ ↦
        ⟨⟨hS, h0, hm, hj', rfl⟩, ⟨⟨hρ, hτ⟩, hd', hpk⟩⟩,
        fun ⟨⟨hS, h0, hm, hj', hcu⟩, ⟨⟨hρ, hτ⟩, hd', hpk⟩⟩ ↦
          ⟨⟨⟨hS, hρ, hτ⟩, hd', h0, hm, hj', hcu.symm ▸ hpk⟩, hcu⟩⟩
    rw [hprod, Finset.card_product, card_powersetCard_three_mid hn hj2 hjn hul,
      card_ballot_pairs_leftPeak, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro l hl hnot
    have hln : l ≤ n := Finset.mem_Iic.mp hl
    have hlt : l < u + 3 := by by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hln⟩)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcu
    have hbd := hasSymmPeakFactor_bounds (hcu ▸ (Finset.mem_filter.mp hp).2.2.2.2.2); omega

/-- Reversal-concatenation convolution identity for the factor Eulerian numbers $E(n, d, j)$ in
$\mathbb{N}$ coordinates ($n \ge 3$, $2 \le j \le n - 1$, $d \le n - 1$). -/
theorem factorEulerian_add_pred_eq_sum_ballot_nat {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) (hd : d + 1 ≤ n) :
    factorEulerian n d j + factorEulerian n ((d : ℤ) - 1) j =
      (∑ u ∈ Finset.Iic (j - 2), ∑ l ∈ Finset.Iic (n - 3 - u), ∑ k ∈ Finset.Iic l,
        (j - 2).choose u * (n - j - 1).choose (n - l - 3 - u) *
          ballotEulerian l k *
          symmBallotFactor ((n - l : ℕ) : ℤ) ((d : ℤ) - l + k) ((u : ℤ) + 2)) +
      (∑ u ∈ Finset.Iic (j - 2), ∑ l ∈ Finset.Icc (u + 3) n, ∑ k ∈ Finset.Iic l,
        (j - 2).choose u * (n - j - 1).choose (l - 3 - u) *
          ballotEulerian ((n - l : ℕ) : ℤ) ((d : ℤ) - l + k) *
          symmBallotFactor l k ((u : ℤ) + 2)) := by
  let E_set (z : ℤ) := Finset.univ.filter fun σ : Perm (Fin n) ↦
    (σ.descentCount : ℤ) = z ∧ HasSymmPeakFactor j σ
  have hEd : (E_set d).card = factorEulerian n d j := by
    rw [factorEulerian_natCast hn hj2 hjn hd]
    congr 1; ext σ; simp [E_set, Nat.cast_inj, hasSymmPeakFactor_iff_or hn hj2 hjn]
  have hEd1 : (E_set ((d : ℤ) - 1)).card = factorEulerian n ((d : ℤ) - 1) j := by
    rcases d with _ | r
    · rw [Nat.cast_zero, zero_sub, factorEulerian_eq_zero_of_not_bounds (by omega),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro σ _ ⟨hdes, _⟩; omega
    · rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega,
        factorEulerian_natCast hn hj2 hjn (by omega)]
      congr 1; ext σ; simp [E_set, Nat.cast_inj, hasSymmPeakFactor_iff_or hn hj2 hjn]
  let B1 := (Finset.Iic n).sigma fun l ↦ (glueSlice n l).filter fun p ↦
    (p.2.2.descentCount : ℤ) = (d : ℤ) - (l : ℤ) + (p.2.1.descentCount : ℤ) ∧
      RightPeakCond n j hn hjn p.1 p.2.2
  let B2 := (Finset.Iic n).sigma fun l ↦ (glueSlice n l).filter fun p ↦
    (p.2.2.descentCount : ℤ) = (d : ℤ) - (l : ℤ) + (p.2.1.descentCount : ℤ) ∧
      LeftPeakCond n j hn hjn p.1 p.2.1
  let RHS_set := (Finset.Iic n).sigma fun l ↦ (glueSlice n l).filter fun p ↦
    (p.2.2.descentCount : ℤ) = (d : ℤ) - (l : ℤ) + (p.2.1.descentCount : ℤ) ∧
      (LeftPeakCond n j hn hjn p.1 p.2.1 ∨ RightPeakCond n j hn hjn p.1 p.2.2)
  have hdisj : Disjoint B1 B2 := Finset.disjoint_left.mpr fun ⟨l, S, ρ, τ⟩ h1 h2 ↦
    not_leftPeakCond_and_rightPeakCond hn hjn S ρ τ
      ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).2.2,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).2.2⟩
  have hunion : B1 ∪ B2 = RHS_set := by
    ext ⟨l, S, ρ, τ⟩
    simp only [B1, B2, RHS_set, Finset.mem_union, Finset.mem_sigma, Finset.mem_filter]; tauto
  rw [← hEd, ← hEd1, ← Finset.card_disjSum, ← card_sigma_rightPeak hn hj2 hjn (d : ℤ),
    ← card_sigma_leftPeak hn hj2 hjn (d : ℤ), ← Finset.card_union_of_disjoint hdisj, hunion]
  classical
  symm
  have hparts {l : ℕ} {p : Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))}
      (h : p ∈ glueSlice n l) : p.1.card = l ∧ IsBallot p.2.1 ∧ IsBallot p.2.2 :=
    ⟨(Finset.mem_powersetCard.mp (Finset.mem_product.mp h).1).2,
      (mem_ballotPermFinset_iff _).mp (Finset.mem_product.mp (Finset.mem_product.mp h).2).1,
      (mem_ballotPermFinset_iff _).mp (Finset.mem_product.mp (Finset.mem_product.mp h).2).2⟩
  have hslice_mem (σ : Perm (Fin n)) {l : ℕ} (hl : l ≤ n)
      (hρ : IsBallot (leftBallotPart σ hl)) (hτ : IsBallot (rightBallotPart σ hl)) :
      (prefixValSet σ l, leftBallotPart σ hl, rightBallotPart σ hl) ∈ glueSlice n l :=
    Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      card_prefixValSet σ hl⟩, Finset.mem_product.mpr
      ⟨(mem_ballotPermFinset_iff _).mpr hρ, (mem_ballotPermFinset_iff _).mpr hτ⟩⟩
  let φ : (x : Σ l : ℕ, Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))) →
      x ∈ RHS_set → Perm (Fin n) ⊕ Perm (Fin n) := fun ⟨l, S, ρ, τ⟩ hx ↦
    have hS : S.card = l := (hparts (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1
    if glueCutIsLeft S hS ρ τ then Sum.inl (gluePerm S hS ρ τ) else Sum.inr (gluePerm S hS ρ τ)
  refine Finset.card_bij φ ?_ ?_ ?_
  · rintro ⟨l, S, ρ, τ⟩ hx
    obtain ⟨hbase, hrel, hor⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2
    dsimp only at hrel
    obtain ⟨hS, hρ, hτ⟩ := hparts hbase
    have hpk := (gluePerm_hasSymmPeakFactor_iff hn hj2 hjn S hS ρ τ hρ hτ).mpr hor
    have hdes := gluePerm_descentCount (by omega) S hS ρ τ
    dsimp only [φ]; split_ifs with hcut
    · rw [Finset.inl_mem_disjSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨by simp only [hcut, ↓reduceIte] at hdes; omega, hpk⟩⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨by simp only [hcut, ↓reduceIte] at hdes; omega, hpk⟩⟩
  · rintro ⟨l₁, S₁, ρ₁, τ₁⟩ hx₁ ⟨l₂, S₂, ρ₂, τ₂⟩ hx₂ heq
    obtain ⟨hS₁, hρ₁, hτ₁⟩ := hparts (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
    obtain ⟨hS₂, hρ₂, hτ₂⟩ := hparts (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
    have hl_eq : l₁ = l₂ ∧ gluePerm S₁ hS₁ ρ₁ τ₁ = gluePerm S₂ hS₂ ρ₂ τ₂ := by
      dsimp only [φ] at heq
      by_cases hc₁ : glueCutIsLeft S₁ hS₁ ρ₁ τ₁ <;> by_cases hc₂ : glueCutIsLeft S₂ hS₂ ρ₂ τ₂
      · simp only [hc₁, hc₂, ↓reduceIte, Sum.inl.injEq] at heq
        obtain ⟨_, hm₁⟩ := gluePerm_minLowestPoint_of_left (by omega) S₁ hS₁ ρ₁ τ₁ hρ₁ hτ₁ hc₁
        obtain ⟨_, hm₂⟩ := gluePerm_minLowestPoint_of_left (by omega) S₂ hS₂ ρ₂ τ₂ hρ₂ hτ₂ hc₂
        rw [heq] at hm₁; exact ⟨congr_arg Fin.val (hm₁.symm.trans hm₂), heq⟩
      · simp only [hc₁, hc₂, ↓reduceIte] at heq; exact absurd heq (by simp)
      · simp only [hc₁, hc₂, ↓reduceIte] at heq; exact absurd heq (by simp)
      · simp only [hc₁, hc₂, ↓reduceIte, Sum.inr.injEq] at heq
        obtain ⟨hl₁, _, hm₁⟩ := gluePerm_maxLowestPoint_of_right (by omega) S₁ hS₁ ρ₁ τ₁ hρ₁ hτ₁ hc₁
        obtain ⟨hl₂, _, hm₂⟩ := gluePerm_maxLowestPoint_of_right (by omega) S₂ hS₂ ρ₂ τ₂ hρ₂ hτ₂ hc₂
        rw [heq] at hm₁
        have hl₁' : 1 ≤ l₁ := hl₁
        have hl₂' : 1 ≤ l₂ := hl₂
        have hv : l₁ - 1 = l₂ - 1 := congr_arg Fin.val (hm₁.symm.trans hm₂)
        exact ⟨by omega, heq⟩
    rcases hl_eq with ⟨rfl, hσ⟩
    obtain ⟨rfl, rfl, rfl⟩ := gluePerm_inj_same_length hS₁ hS₂ hσ; rfl
  · rintro (σ | σ) hσ
    · obtain ⟨_, hdes, hpk⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hσ)
      let l := (minLowestPoint (by omega) σ : ℕ)
      have hl : l ≤ n := (minLowestPoint (by omega) σ).isLt.le
      obtain ⟨hρ, hτ, hcut⟩ := splitAt_minLowestPoint (by omega) σ
      have hglue := gluePerm_splitAt σ hl
      have hdc := gluePerm_descentCount (by omega) (prefixValSet σ l) (card_prefixValSet σ hl)
        (leftBallotPart σ hl) (rightBallotPart σ hl)
      rw [hglue, ite_eq_left_iff.mpr fun h ↦ (h hcut).elim, add_zero] at hdc
      have hor := (gluePerm_hasSymmPeakFactor_iff hn hj2 hjn (prefixValSet σ l)
        (card_prefixValSet σ hl) (leftBallotPart σ hl) (rightBallotPart σ hl) hρ hτ).mp
        (hglue.symm ▸ hpk)
      refine ⟨⟨l, prefixValSet σ l, leftBallotPart σ hl, rightBallotPart σ hl⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_Iic.mpr hl,
          Finset.mem_filter.mpr ⟨hslice_mem σ hl hρ hτ, by dsimp; omega, hor⟩⟩, ?_⟩
      dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h hcut).elim, hglue]
    · obtain ⟨_, hdes, hpk⟩ := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hσ)
      let l := (maxLowestPoint (by omega) σ : ℕ) + 1
      have hl : l ≤ n := (maxLowestPoint (by omega) σ).isLt
      obtain ⟨hρ, hτ, hcut⟩ := splitAt_maxLowestPoint (by omega) σ
      have hglue := gluePerm_splitAt σ hl
      have hdc := gluePerm_descentCount (by omega) (prefixValSet σ l) (card_prefixValSet σ hl)
        (leftBallotPart σ hl) (rightBallotPart σ hl)
      rw [hglue, ite_eq_right_iff.mpr fun h ↦ absurd h hcut] at hdc
      have hor := (gluePerm_hasSymmPeakFactor_iff hn hj2 hjn (prefixValSet σ l)
        (card_prefixValSet σ hl) (leftBallotPart σ hl) (rightBallotPart σ hl) hρ hτ).mp
        (hglue.symm ▸ hpk)
      refine ⟨⟨l, prefixValSet σ l, leftBallotPart σ hl, rightBallotPart σ hl⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_Iic.mpr hl,
          Finset.mem_filter.mpr ⟨hslice_mem σ hl hρ hτ, by dsimp; omega, hor⟩⟩, ?_⟩
      dsimp only [φ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcut, hglue]

/-- Integer-indexed reversal-concatenation recurrence for $E(n, d, j) + E(n, d - 1, j)$ over all
integers $n, d, j$ with $n \ge 3$, $0 \le d \le n - 1$, and $2 \le j \le n - 1$. -/
theorem factorEulerian_add_pred_eq_sum_ballot {n d j : ℤ} (hn : 3 ≤ n) (hd0 : 0 ≤ d)
    (hdn : d ≤ n - 1) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    factorEulerian n d j + factorEulerian n (d - 1) j =
      (∑ u ∈ Finset.Iic (j - 2).toNat, ∑ l ∈ Finset.Iic (n - 3 - (u : ℤ)).toNat,
        ∑ k ∈ Finset.Iic l,
          (j - 2).toNat.choose u * (n - j - 1).toNat.choose (n - (l : ℤ) - 3 - (u : ℤ)).toNat *
            ballotEulerian l k * symmBallotFactor (n - l) (d - l + k) ((u : ℤ) + 2)) +
      (∑ u ∈ Finset.Iic (j - 2).toNat, ∑ l ∈ Finset.Icc (u + 3) n.toNat,
        ∑ k ∈ Finset.Iic l,
          (j - 2).toNat.choose u * (n - j - 1).toNat.choose ((l : ℤ) - 3 - (u : ℤ)).toNat *
            ballotEulerian (n - l) (d - l + k) * symmBallotFactor l k ((u : ℤ) + 2)) := by
  lift n to ℕ using (by omega); lift d to ℕ using hd0; lift j to ℕ using (by omega)
  rw [factorEulerian_add_pred_eq_sum_ballot_nat (by omega) (by omega) (by omega) (by omega),
    show ((j : ℤ) - 2).toNat = j - 2 by omega,
    show ((n : ℤ) - (j : ℤ) - 1).toNat = n - j - 1 by omega, Int.toNat_natCast]
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have := Finset.mem_Iic.mp hu
    rw [show ((n : ℤ) - 3 - (u : ℤ)).toNat = n - 3 - u by omega]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have := Finset.mem_Iic.mp hl
    rw [show ((n : ℤ) - (l : ℤ) - 3 - (u : ℤ)).toNat = n - l - 3 - u by omega,
      show ((n - l : ℕ) : ℤ) = (n : ℤ) - (l : ℤ) by omega]
  · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun l hl ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    have := Finset.mem_Iic.mp hu; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl
    rw [show ((l : ℤ) - 3 - (u : ℤ)).toNat = l - 3 - u by omega,
      show ((n - l : ℕ) : ℤ) = (n : ℤ) - (l : ℤ) by omega]

end RecurrenceEndj

/-! ### 3. Generating Function Identity (`\label{D1}`, Equation `\label{Btxy}`) -/

section GeneratingFunctionBtxy

private lemma coeff_X_zero_mul_fin3 {R : Type*} [CommSemiring R] (d n j : ℕ)
    (F : MvPowerSeries (Fin 3) R) :
    coeff (fin3 d n j) (X 0 * F) = if 1 ≤ d then coeff (fin3 (d - 1) n j) F else 0 := by
  rw [mul_comm, X_def, coeff_mul_monomial]
  rcases d with _ | k
  · have hnle : ¬ Finsupp.single (0 : Fin 3) 1 ≤ fin3 0 n j := fun h ↦ by
      have h0 := h 0; simp at h0
    simp [hnle]
  · have hle : Finsupp.single (0 : Fin 3) 1 ≤ fin3 (k + 1) n j := fun i ↦ by fin_cases i <;> simp
    have hsub : fin3 (k + 1) n j - Finsupp.single 0 1 = fin3 k n j := by
      ext i; fin_cases i <;> simp
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, hsub, mul_one]; simp

private lemma coeff_flipTX_fin3 {R : Type*} [Semiring R] (d n j : ℕ)
    (F : MvPowerSeries (Fin 3) R) :
    coeff (fin3 d n j) (flipTX F) = if d ≤ n then coeff (fin3 (n - d) n j) F else 0 := by
  rw [coeff_flipTX, fin3_apply_zero, fin3_apply_one,
    show Finsupp.tail (fin3 d n j) = fin2 n j from
      Finsupp.ext fun s ↦ by fin_cases s <;> simp [Finsupp.tail, Fin.tail],
    cons_fin2_eq_fin3]

private lemma choose_div_factorial_eq {n j u m : ℕ}
    (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n) (hu : u ≤ j - 2) (hmn : m ≤ n) (hum : u + 3 ≤ m) :
    (((n - m).choose (j - 2 - u) : ℚ) /
        (((n - m).factorial : ℚ) * (((m - 3 - u).factorial * u.factorial : ℕ) : ℚ))) =
      ((((j - 2).choose u : ℚ) * ((n - j - 1).choose (m - 3 - u) : ℚ)) /
        (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ)) := by
  by_cases hle : j - 2 - u ≤ n - m
  · have hle2 : m - 3 - u ≤ n - j - 1 := by omega
    have hrem : (n - m) - (j - 2 - u) = (n - j - 1) - (m - 3 - u) := by omega
    rw [Nat.cast_choose ℚ hle, Nat.cast_choose ℚ hu, Nat.cast_choose ℚ hle2, hrem]; push_cast
    have fnz (k : ℕ) : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have f1 := fnz (n - m); have f2 := fnz (m - 3 - u); have f3 := fnz u; have f4 := fnz (j - 2)
    have f5 := fnz (n - j - 1); have f6 := fnz (j - 2 - u)
    have f7 := fnz ((n - j - 1) - (m - 3 - u))
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle),
      Nat.choose_eq_zero_of_lt (by omega : n - j - 1 < m - 3 - u)]; simp

private lemma antidiag_fin3_sum {α : Type*} [AddCommMonoid α] (d n j : ℕ)
    (f : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) → α) :
    ∑ p ∈ Finset.antidiagonal (fin3 d n j), f p =
      ∑ c ∈ Finset.Iic j, ∑ l ∈ Finset.Iic n, ∑ b ∈ Finset.Iic d,
        f (fin3 (d - b) (n - l) c, fin3 b l (j - c)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']; symm
  refine Finset.sum_bij
    (fun x _ ↦ (fin3 (d - x.2) (n - x.1.2) x.1.1, fin3 x.2 x.1.2 (j - x.1.1))) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · rintro ⟨⟨c, l⟩, b⟩ hx
    obtain ⟨hc_sig, hb⟩ := Finset.mem_sigma.mp hx; obtain ⟨hc, hl⟩ := Finset.mem_sigma.mp hc_sig
    rw [Finset.mem_Iic] at hc hl hb; dsimp only at hc hl hb ⊢
    rw [Finset.mem_antidiagonal, fin3_add, Nat.sub_add_cancel hb, Nat.sub_add_cancel hl,
      Nat.add_sub_of_le hc]
  · rintro ⟨⟨c₁, l₁⟩, b₁⟩ _ ⟨⟨c₂, l₂⟩, b₂⟩ _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    obtain ⟨_, _, rfl⟩ := fin3_inj.mp h1; obtain ⟨rfl, rfl, _⟩ := fin3_inj.mp h2; rfl
  · rintro ⟨p₁, p₂⟩ hp
    have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
    have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
    have h2 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 2
    simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two] at h0 h1 h2
    refine ⟨⟨⟨p₁ 2, p₂ 1⟩, p₂ 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_Iic.mpr (by dsimp; omega), Finset.mem_Iic.mpr (by dsimp; omega)⟩,
      Finset.mem_Iic.mpr (by dsimp; omega)⟩, ?_⟩
    exact Prod.ext ((eq_fin3 p₁).trans (fin3_inj.mpr ⟨by dsimp; omega, by dsimp; omega, rfl⟩)).symm
      ((eq_fin3 p₂).trans (fin3_inj.mpr ⟨rfl, rfl, by dsimp; omega⟩)).symm

private lemma ballotFactorGF_strict_upper {m : Fin 3 →₀ ℕ}
    (hm : coeff m (ballotFactorGF ℚ) ≠ 0) : m 0 + 1 ≤ m 1 ∧ 2 ≤ m 2 ∧ m 2 + 1 ≤ m 1 := by
  rw [eq_fin3 m, coeff_ballotFactorGF, Algebra.algebraMap_self, RingHom.id_apply] at hm
  split_ifs at hm with hb
  · refine ⟨?_, hb.1, hb.2⟩
    by_contra hge; rw [symmBallotFactor_eq_zero_of_not_bounds (by omega)] at hm; simp at hm
  · exact (hm rfl).elim

private lemma flipTX_ballotFactorGF_strict_upper {m : Fin 3 →₀ ℕ}
    (hm : coeff m (flipTX (ballotFactorGF ℚ)) ≠ 0) :
    m 0 + 1 ≤ m 1 ∧ 2 ≤ m 2 ∧ m 2 + 1 ≤ m 1 := by
  rw [eq_fin3 m, coeff_flipTX_fin3] at hm; split_ifs at hm with hdn
  · rw [coeff_ballotFactorGF, Algebra.algebraMap_self, RingHom.id_apply] at hm
    split_ifs at hm with hb
    · refine ⟨?_, hb.1, hb.2⟩
      rcases eq_or_lt_of_le hdn with heq | hlt
      · rw [heq, Nat.sub_self, Nat.cast_zero, symmBallotFactor_zero_middle] at hm; simp at hm
      · omega
    · exact (hm rfl).elim
  · exact (hm rfl).elim

private lemma subst_ballotEulerianGF_support {m : Fin 3 →₀ ℕ}
    (hm : coeff m (subst (substTXAddXY ℚ) (ballotEulerianGF ℚ)) ≠ 0) :
    m 0 ≤ m 1 ∧ m 2 ≤ m 1 := by
  rw [eq_fin3 m, coeff_subst_substTXAddXY, coeff_ballotEulerianGF,
    Algebra.algebraMap_self, RingHom.id_apply] at hm
  have hj : m 2 ≤ m 1 := by
    by_contra hgt; rw [Nat.choose_eq_zero_of_lt (not_le.mp hgt)] at hm; simp at hm
  refine ⟨?_, hj⟩
  rcases eq_or_ne (m 1) 0 with hn0 | hn0
  · by_contra hgt; rw [hn0, Nat.cast_zero, ballotEulerian_zero_of_ne_zero (by omega)] at hm
    simp at hm
  · by_contra hgt; rw [ballotEulerian_eq_zero_of_two_mul_ge (by omega) (by omega)] at hm; simp at hm

private lemma flipTX_subst_ballotEulerianGF_support {m : Fin 3 →₀ ℕ}
    (hm : coeff m (flipTX (subst (substTXAddXY ℚ) (ballotEulerianGF ℚ))) ≠ 0) :
    m 0 ≤ m 1 ∧ m 2 ≤ m 1 := by
  rw [eq_fin3 m, coeff_flipTX_fin3] at hm; split_ifs at hm with hdn
  · exact ⟨hdn, by simpa using (subst_ballotEulerianGF_support hm).2⟩
  · exact (hm rfl).elim

private lemma reindex_min_flip_sum (d l : ℕ) (C : ℚ) (g₁ : ℕ → ℚ) (g₂ : ℤ → ℚ)
    (hg₂_neg : ∀ z : ℤ, z < 0 → g₂ z = 0) :
    ∑ b ∈ Finset.Iic (min d l), g₁ (l - b) * g₂ ((d - b : ℕ) : ℤ) * C =
      ∑ k ∈ Finset.Iic l, g₁ k * g₂ ((d : ℤ) - l + k) * C := by
  symm
  have hflip : ∑ k ∈ Finset.Iic l, g₁ k * g₂ ((d : ℤ) - l + k) * C =
      ∑ b ∈ Finset.Iic l, g₁ (l - b) * g₂ ((d : ℤ) - b) * C := by
    refine Finset.sum_bij (fun k _ ↦ l - k) (fun k _ ↦ Finset.mem_Iic.mpr (Nat.sub_le l k))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Iic.mp hk₁; have := Finset.mem_Iic.mp hk₂; omega)
      (fun b hb ↦ ⟨l - b, Finset.mem_Iic.mpr (Nat.sub_le l b),
        by have := Finset.mem_Iic.mp hb; omega⟩) fun k hk ↦ ?_
    have := Finset.mem_Iic.mp hk
    rw [show l - (l - k) = k by omega,
      show (d : ℤ) - (l : ℤ) + (k : ℤ) = (d : ℤ) - ((l - k : ℕ) : ℤ) by omega]
  rw [hflip, ← Finset.sum_subset (Finset.Iic_subset_Iic.mpr (min_le_right d l))]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    have := Finset.mem_Iic.mp hb; rw [show (d : ℤ) - (b : ℤ) = ((d - b : ℕ) : ℤ) by omega]
  · intro b hb hnot; have := Finset.mem_Iic.mp hb; have := mt Finset.mem_Iic.mpr hnot
    rw [hg₂_neg _ (by omega), mul_zero, zero_mul]

private lemma antidiag_zero_of_strict_upper {A B : MvPowerSeries (Fin 3) ℚ}
    (hA : ∀ m, coeff m A ≠ 0 → m 0 + 1 ≤ m 1 ∧ 2 ≤ m 2 ∧ m 2 + 1 ≤ m 1)
    (hB : ∀ m, coeff m B ≠ 0 → m 0 ≤ m 1 ∧ m 2 ≤ m 1)
    {d n j : ℕ} (h : ¬ (d + 1 ≤ n ∧ 2 ≤ j ∧ j + 1 ≤ n)) :
    ∑ x ∈ Finset.antidiagonal (fin3 d n j), coeff x.1 A * coeff x.2 B = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  by_contra hne
  obtain ⟨ha0, ha2, ha21⟩ := hA x.1 (left_ne_zero_of_mul hne)
  obtain ⟨hb0, hb2⟩ := hB x.2 (right_ne_zero_of_mul hne)
  have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 0
  have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 1
  have h2 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hx) 2
  simp only [Finsupp.add_apply, fin3_apply_zero, fin3_apply_one, fin3_apply_two] at h0 h1 h2
  exact h ⟨by omega, by omega, by omega⟩

private lemma ballotFactorGF_mul_flipTX_add_rat :
    ballotFactorGF ℚ * flipTX (subst (substTXAddXY ℚ) (ballotEulerianGF ℚ)) +
      flipTX (ballotFactorGF ℚ) * subst (substTXAddXY ℚ) (ballotEulerianGF ℚ) =
      (1 + X 0) * factorEulerianGF ℚ := by
  set F₁ : MvPowerSeries (Fin 3) ℚ := ballotFactorGF ℚ
  set G₁ : MvPowerSeries (Fin 3) ℚ := flipTX (subst (substTXAddXY ℚ) (ballotEulerianGF ℚ))
  set F₂ : MvPowerSeries (Fin 3) ℚ := flipTX (ballotFactorGF ℚ)
  set G₂ : MvPowerSeries (Fin 3) ℚ := subst (substTXAddXY ℚ) (ballotEulerianGF ℚ)
  ext m; rw [eq_fin3 m]; generalize m 0 = d, m 1 = n, m 2 = j
  have hrhs : coeff (fin3 d n j) ((1 + X 0) * factorEulerianGF ℚ) =
      if 2 ≤ j ∧ j + 1 ≤ n then
        ((factorEulerian n d j : ℚ) + (factorEulerian n ((d : ℤ) - 1) j : ℚ)) /
          (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ)
      else 0 := by
    rw [add_mul, one_mul, map_add, coeff_X_zero_mul_fin3]
    by_cases hbj : 2 ≤ j ∧ j + 1 ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hbj).elim]
      rcases d with _ | r
      · have hneg : factorEulerian (n : ℤ) (-1) (j : ℤ) = 0 :=
          factorEulerian_eq_zero_of_not_bounds (by omega)
        rw [coeff_factorEulerianGF, ite_eq_left_iff.mpr fun h ↦ (h hbj).elim,
          ite_eq_right_iff.mpr fun _ ↦ by omega, Nat.cast_zero, zero_sub, hneg]
        simp
      · rw [coeff_factorEulerianGF, coeff_factorEulerianGF,
          ite_eq_left_iff.mpr fun h ↦ (h hbj).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 r)).elim, Nat.add_sub_cancel,
          ite_eq_left_iff.mpr fun h ↦ (h hbj).elim,
          show (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) by omega]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, add_div]
    · rw [coeff_factorEulerianGF, ite_eq_right_iff.mpr fun h ↦ absurd h hbj,
        ite_eq_right_iff.mpr fun h ↦ absurd h hbj, zero_add]
      split_ifs
      · rw [coeff_factorEulerianGF, ite_eq_right_iff.mpr fun h ↦ absurd h hbj]
      · rfl
  rw [hrhs, map_add]
  by_cases hall : d + 1 ≤ n ∧ 2 ≤ j ∧ j + 1 ≤ n
  · obtain ⟨hdn, hj2, hjn⟩ := hall
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hj2, hjn⟩).elim, mul_comm F₂ G₂, coeff_mul, coeff_mul]
    have hrec := congr_arg (Nat.cast (R := ℚ))
      (factorEulerian_add_pred_eq_sum_ballot_nat (by omega) hj2 hjn hdn)
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hrec
    rw [hrec, add_div]; congr 1
    · rw [antidiag_fin3_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      have hdrop01 : ∑ c ∈ Finset.Iic j, ∑ l ∈ Finset.Iic n, ∑ b ∈ Finset.Iic d,
          coeff (fin3 (d - b) (n - l) c) F₁ * coeff (fin3 b l (j - c)) G₁ =
          ∑ u ∈ Finset.Iic (j - 2), ∑ l ∈ Finset.Iic n, ∑ b ∈ Finset.Iic d,
            coeff (fin3 (d - b) (n - l) (u + 2)) F₁ * coeff (fin3 b l (j - 2 - u)) G₁ := by
        rw [← Finset.sum_subset (s₁ := Finset.Icc 2 j)
          (fun c hc ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hc).2)]
        · symm; refine Finset.sum_bij (fun u _ ↦ u + 2)
            (fun u hu ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Iic.mp hu; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun c hc ↦ ⟨c - 2, Finset.mem_Iic.mpr (by have := Finset.mem_Icc.mp hc; omega),
              by have := (Finset.mem_Icc.mp hc).1; omega⟩) fun u _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [show j - (u + 2) = j - 2 - u by omega]
        · intro c hc hnot
          have hlt2 : c < 2 := by
            by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, Finset.mem_Iic.mp hc⟩)
          refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          rw [coeff_ballotFactorGF, ite_eq_right_iff.mpr fun _ ↦ by omega, zero_mul]
      rw [hdrop01]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_le : u ≤ j - 2 := Finset.mem_Iic.mp hu
      rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      rw [← Finset.sum_subset (s₁ := Finset.Iic (n - 3 - u))
        (fun l hl ↦ Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp hl; omega))]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlu : l ≤ n - 3 - u := Finset.mem_Iic.mp hl
        rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
        have hsum_b : ∑ b ∈ Finset.Iic d,
            coeff (fin3 (d - b) (n - l) (u + 2)) F₁ * coeff (fin3 b l (j - 2 - u)) G₁ =
            ∑ b ∈ Finset.Iic (min d l),
              (ballotEulerian l (l - b : ℕ) : ℚ) *
                (symmBallotFactor ((n - l : ℕ) : ℤ) ((d - b : ℕ) : ℤ) ((u : ℤ) + 2) : ℚ) *
              ((l.choose (j - 2 - u) : ℚ) /
                ((l.factorial : ℚ) * (((n - l - 3 - u).factorial * u.factorial : ℕ) : ℚ))) := by
          rw [← Finset.sum_subset (Finset.Iic_subset_Iic.mpr (min_le_left d l))]
          · refine Finset.sum_congr rfl fun b hb ↦ ?_
            have := Finset.mem_Iic.mp hb
            rw [coeff_ballotFactorGF, ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim,
              coeff_flipTX_fin3, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
              coeff_subst_substTXAddXY, coeff_ballotEulerianGF]
            simp only [Algebra.algebraMap_self, RingHom.id_apply,
              show n - l - (u + 2) - 1 = n - l - 3 - u by omega, show u + 2 - 2 = u by omega,
              show ((u + 2 : ℕ) : ℤ) = (u : ℤ) + 2 by omega]; ring
          · intro b hb hnot; have := Finset.mem_Iic.mp hb; have := mt Finset.mem_Iic.mpr hnot
            rw [coeff_flipTX_fin3, ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
        have hchoose := choose_div_factorial_eq hj2 hjn hu_le (m := n - l) (by omega) (by omega)
        rw [show n - (n - l) = l by omega] at hchoose
        rw [hsum_b]; simp_rw [hchoose]
        rw [reindex_min_flip_sum d l _ (fun k ↦ (ballotEulerian l k : ℚ))
          (fun z ↦ (symmBallotFactor ((n - l : ℕ) : ℤ) z ((u : ℤ) + 2) : ℚ))
          (fun z hz ↦ by rw [symmBallotFactor_eq_zero_of_not_bounds (by omega), Nat.cast_zero])]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · intro l hl hnot; have := Finset.mem_Iic.mp hl; have := mt Finset.mem_Iic.mpr hnot
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [coeff_ballotFactorGF, ite_eq_right_iff.mpr fun _ ↦ by omega, zero_mul]
    · rw [antidiag_fin3_sum, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      have hdrop01 : ∑ c ∈ Finset.Iic j, ∑ l ∈ Finset.Iic n, ∑ b ∈ Finset.Iic d,
          coeff (fin3 (d - b) (n - l) c) G₂ * coeff (fin3 b l (j - c)) F₂ =
          ∑ u ∈ Finset.Iic (j - 2), ∑ l ∈ Finset.Iic n, ∑ b ∈ Finset.Iic d,
            coeff (fin3 (d - b) (n - l) (j - 2 - u)) G₂ * coeff (fin3 b l (u + 2)) F₂ := by
        rw [← Finset.sum_subset (Finset.Iic_subset_Iic.mpr (by omega : j - 2 ≤ j))]
        · symm; refine Finset.sum_bij (fun u _ ↦ j - 2 - u)
            (fun u _ ↦ Finset.mem_Iic.mpr (Nat.sub_le _ _))
            (fun u₁ hu₁ u₂ hu₂ h ↦ by
              have := Finset.mem_Iic.mp hu₁; have := Finset.mem_Iic.mp hu₂; omega)
            (fun c hc ↦ ⟨j - 2 - c, Finset.mem_Iic.mpr (Nat.sub_le _ _),
              by have := Finset.mem_Iic.mp hc; omega⟩) fun u hu ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              have := Finset.mem_Iic.mp hu; rw [show j - (j - 2 - u) = u + 2 by omega]
        · intro c hc hnot; have := Finset.mem_Iic.mp hc; have := mt Finset.mem_Iic.mpr hnot
          refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          rw [coeff_flipTX_fin3]; split_ifs
          · rw [coeff_ballotFactorGF, ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
          · rw [mul_zero]
      rw [hdrop01]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_le : u ≤ j - 2 := Finset.mem_Iic.mp hu
      rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      rw [← Finset.sum_subset (s₁ := Finset.Icc (u + 3) n)
        (fun l hl ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hl).2)]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        obtain ⟨hul, hln⟩ := Finset.mem_Icc.mp hl
        rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
        have hsum_b : ∑ b ∈ Finset.Iic d,
            coeff (fin3 (d - b) (n - l) (j - 2 - u)) G₂ * coeff (fin3 b l (u + 2)) F₂ =
            ∑ b ∈ Finset.Iic (min d l),
              (symmBallotFactor l (l - b : ℕ) ((u : ℤ) + 2) : ℚ) *
                (ballotEulerian ((n - l : ℕ) : ℤ) ((d - b : ℕ) : ℤ) : ℚ) *
              (((n - l).choose (j - 2 - u) : ℚ) /
                (((n - l).factorial : ℚ) *
                  (((l - 3 - u).factorial * u.factorial : ℕ) : ℚ))) := by
          rw [← Finset.sum_subset (Finset.Iic_subset_Iic.mpr (min_le_left d l))]
          · refine Finset.sum_congr rfl fun b hb ↦ ?_
            have := Finset.mem_Iic.mp hb
            rw [coeff_subst_substTXAddXY, coeff_ballotEulerianGF, coeff_flipTX_fin3,
              ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, coeff_ballotFactorGF,
              ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim]
            simp only [Algebra.algebraMap_self, RingHom.id_apply,
              show l - (u + 2) - 1 = l - 3 - u by omega, show u + 2 - 2 = u by omega,
              show ((u + 2 : ℕ) : ℤ) = (u : ℤ) + 2 by omega]; ring
          · intro b hb hnot; have := Finset.mem_Iic.mp hb; have := mt Finset.mem_Iic.mpr hnot
            rw [coeff_flipTX_fin3, ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
        rw [hsum_b]; simp_rw [choose_div_factorial_eq hj2 hjn hu_le hln hul]
        rw [reindex_min_flip_sum d l _ (fun k ↦ (symmBallotFactor l k ((u : ℤ) + 2) : ℚ))
          (fun z ↦ (ballotEulerian ((n - l : ℕ) : ℤ) z : ℚ))
          (fun z hz ↦ by rw [ballotEulerian_eq_zero_of_lt_zero_right _ hz, Nat.cast_zero])]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · intro l hl hnot
        have hln : l ≤ n := Finset.mem_Iic.mp hl
        have hlt : l < u + 3 := by
          by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hln⟩)
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [coeff_flipTX_fin3]; split_ifs
        · rw [coeff_ballotFactorGF, ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
        · rw [mul_zero]
  · rw [coeff_mul, coeff_mul,
      antidiag_zero_of_strict_upper (fun _ ↦ ballotFactorGF_strict_upper)
        (fun _ ↦ flipTX_subst_ballotEulerianGF_support) hall,
      antidiag_zero_of_strict_upper (fun _ ↦ flipTX_ballotFactorGF_strict_upper)
        (fun _ ↦ subst_ballotEulerianGF_support) hall, add_zero]
    split_ifs with hbj
    · rw [factorEulerian_eq_zero_of_not_bounds (by omega),
        factorEulerian_eq_zero_of_not_bounds (by omega)]; simp
    · rfl

private lemma map_algebraMap_ballotFactorGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (ballotFactorGF ℚ) = ballotFactorGF R := by
  ext m; rw [eq_fin3 m, coeff_map, coeff_ballotFactorGF, coeff_ballotFactorGF]; split_ifs <;> simp

private lemma map_algebraMap_factorEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (factorEulerianGF ℚ) = factorEulerianGF R := by
  ext m; rw [eq_fin3 m, coeff_map, coeff_factorEulerianGF, coeff_factorEulerianGF]
  split_ifs <;> simp

private lemma map_algebraMap_subst_ballotEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (subst (substTXAddXY ℚ) (ballotEulerianGF ℚ)) =
      subst (substTXAddXY R) (ballotEulerianGF R) := by
  ext m; rw [eq_fin3 m, coeff_map, coeff_subst_substTXAddXY, coeff_subst_substTXAddXY,
    coeff_ballotEulerianGF, coeff_ballotEulerianGF]; simp

private lemma map_algebraMap_flipTX_fin3 (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : MvPowerSeries (Fin 3) ℚ) :
    MvPowerSeries.map (algebraMap ℚ R) (flipTX F) =
      flipTX (MvPowerSeries.map (algebraMap ℚ R) F) := by
  ext (m : Fin 3 →₀ ℕ); rw [coeff_map, coeff_flipTX, coeff_flipTX]; split_ifs <;> simp

/-- Trivariate generating function identity $B(t, x, y)\, B(1/t, t x (1 + y)) +
B(1/t, t x, y)\, B(t, x + x y) = (1 + t)\, E(t, x, y)$ over any $\mathbb{Q}$-algebra. -/
theorem ballotFactorGF_mul_flipTX_add (R : Type*) [CommRing R] [Algebra ℚ R] :
    ballotFactorGF R * flipTX (subst (substTXAddXY R) (ballotEulerianGF R)) +
      flipTX (ballotFactorGF R) * subst (substTXAddXY R) (ballotEulerianGF R) =
      (1 + X 0) * factorEulerianGF R := by
  have h := congr_arg (MvPowerSeries.map (algebraMap ℚ R)) ballotFactorGF_mul_flipTX_add_rat
  rw [map_add, map_mul, map_mul, map_mul, map_add, map_one, map_X,
    map_algebraMap_ballotFactorGF, map_algebraMap_flipTX_fin3, map_algebraMap_flipTX_fin3,
    map_algebraMap_ballotFactorGF, map_algebraMap_subst_ballotEulerianGF,
    map_algebraMap_factorEulerianGF] at h
  exact h

/-- Equivalent formulation of `ballotFactorGF_mul_flipTX_add` commuting `flipTX` inside
`subst (substTXAddXY R)` via `flipTX_subst_substTXAddXY`. -/
theorem ballotFactorGF_mul_subst_flipTX_add (R : Type*) [CommRing R] [Algebra ℚ R] :
    ballotFactorGF R * subst (substTXAddXY R) (flipTX (ballotEulerianGF R)) +
      flipTX (ballotFactorGF R) * subst (substTXAddXY R) (ballotEulerianGF R) =
      (1 + X 0) * factorEulerianGF R := by
  rw [← flipTX_subst_substTXAddXY, ballotFactorGF_mul_flipTX_add]

private lemma ballotFactorGF_support_le (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∀ m, coeff m (ballotFactorGF R) ≠ 0 → m 0 ≤ m 1 := fun m hm ↦ by
  rw [← map_algebraMap_ballotFactorGF R, coeff_map] at hm
  exact Nat.le_of_succ_le (ballotFactorGF_strict_upper fun h0 ↦ hm (by simp [h0])).1

private lemma subst_ballotEulerianGF_support_le (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∀ m, coeff m (subst (substTXAddXY R) (ballotEulerianGF R)) ≠ 0 → m 0 ≤ m 1 := fun m hm ↦ by
  rw [← map_algebraMap_subst_ballotEulerianGF R, coeff_map] at hm
  exact (subst_ballotEulerianGF_support fun h0 ↦ hm (by simp [h0])).1

private lemma factorEulerianGF_support_le (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∀ m, coeff m (factorEulerianGF R) ≠ 0 → m 0 ≤ m 1 := fun m hm ↦ by
  rw [eq_fin3 m, coeff_factorEulerianGF] at hm; split_ifs at hm with hb
  · by_contra hgt; rw [factorEulerian_eq_zero_of_not_bounds (by omega)] at hm; simp at hm
  · exact (hm rfl).elim

/-- `ballotFactorGF R` has polynomial slices in the first variable $t$. -/
theorem hasPolynomialFirstVar_ballotFactorGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    HasPolynomialFirstVar (ballotFactorGF R) :=
  hasPolynomialFirstVar_of_le (ballotFactorGF_support_le R)

/-- `subst (substTXAddXY R) (ballotEulerianGF R)` has polynomial slices in $t$. -/
theorem hasPolynomialFirstVar_subst_ballotEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    HasPolynomialFirstVar (subst (substTXAddXY R) (ballotEulerianGF R)) :=
  hasPolynomialFirstVar_of_le (subst_ballotEulerianGF_support_le R)

/-- `factorEulerianGF R` has polynomial slices in $t$. -/
theorem hasPolynomialFirstVar_factorEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    HasPolynomialFirstVar (factorEulerianGF R) :=
  hasPolynomialFirstVar_of_le (factorEulerianGF_support_le R)

private lemma hasPolynomialFirstVar_add {k : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin (k + 1)) R}
    (hF : HasPolynomialFirstVar F) (hG : HasPolynomialFirstVar G) :
    HasPolynomialFirstVar (F + G) :=
  (hasPolynomialFirstVar_def _).mpr fun m' ↦
    (((hasPolynomialFirstVar_def F).mp hF m').union
      ((hasPolynomialFirstVar_def G).mp hG m')).subset fun d hd ↦ by
      rw [Set.mem_ofPred_eq, map_add] at hd; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hd (by rw [hnot.1, hnot.2, add_zero])

private lemma toLaurentFirstVar_add {k : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin (k + 1)) R}
    (hF : HasPolynomialFirstVar F) (hG : HasPolynomialFirstVar G) :
    toLaurentFirstVar (hasPolynomialFirstVar_add hF hG) =
      toLaurentFirstVar hF + toLaurentFirstVar hG := by
  ext m' z; rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_toLaurentFirstVar, coeff_toLaurentFirstVar, coeff_toLaurentFirstVar]
  split_ifs <;> simp

private lemma hasPolynomialFirstVar_mul {k : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin (k + 1)) R}
    (hF : HasPolynomialFirstVar F) (hG : HasPolynomialFirstVar G) :
    HasPolynomialFirstVar (F * G) :=
  (hasPolynomialFirstVar_def _).mpr fun m' ↦ by
    classical
    have hF' := (hasPolynomialFirstVar_def F).mp hF
    have hG' := (hasPolynomialFirstVar_def G).mp hG
    let S : Finset ℕ := (Finset.antidiagonal m').biUnion fun q ↦
      ((hF' q.1).toFinset ×ˢ (hG' q.2).toFinset).image fun ab : ℕ × ℕ ↦ ab.1 + ab.2
    refine S.finite_toSet.subset fun d hd ↦ ?_
    rw [Set.mem_ofPred_eq, coeff_mul] at hd
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hd_eq : p.1 0 + p.2 0 = d := by
      simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
    have htail_eq : Finsupp.tail p.1 + Finsupp.tail p.2 = m' := Finsupp.ext fun i ↦ by
      simpa [Finsupp.tail, Fin.tail] using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) i.succ
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨(Finsupp.tail p.1, Finsupp.tail p.2), Finset.mem_antidiagonal.mpr htail_eq,
      Finset.mem_image.mpr ⟨(p.1 0, p.2 0), Finset.mem_product.mpr ⟨?_, ?_⟩, hd_eq⟩⟩
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.cons_tail]
      exact left_ne_zero_of_mul hpne
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.cons_tail]
      exact right_ne_zero_of_mul hpne

private lemma laurent_nonneg_mul_coeff {R : Type*} [Semiring R] (P Q : R[T;T⁻¹])
    (hP : ∀ w < 0, P.coeff w = 0) (hQ : ∀ w < 0, Q.coeff w = 0) (z : ℤ) :
    (P * Q).coeff z =
      if 0 ≤ z then ∑ ab ∈ Finset.antidiagonal z.toNat, P.coeff ab.1 * Q.coeff ab.2 else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]; simp_rw [Finsupp.sum]
  split_ifs with hz
  · lift z to ℕ using hz; rw [Int.toNat_natCast, ← Finset.sum_product']
    let emb : ℕ × ℕ ↪ ℤ × ℤ := ⟨fun ab ↦ (ab.1, ab.2), fun x y h ↦
      Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Int.ofNat.inj (Prod.mk.inj h).2)⟩
    let U : Finset (ℤ × ℤ) :=
      (P.coeff.support ×ˢ Q.coeff.support) ∪ (Finset.antidiagonal z).map emb
    have hs1 : ∑ p ∈ P.coeff.support ×ˢ Q.coeff.support,
          (if p.1 + p.2 = (z : ℤ) then P.coeff p.1 * Q.coeff p.2 else 0) =
        ∑ p ∈ U, (if p.1 + p.2 = (z : ℤ) then P.coeff p.1 * Q.coeff p.2 else 0) := by
      refine Finset.sum_subset Finset.subset_union_left fun p _ hnot ↦ ?_
      simp only [Finset.mem_product, Finsupp.mem_support_iff] at hnot; push Not at hnot
      by_cases hp1 : P.coeff p.1 = 0 <;> simp [hp1, hnot]
    have hs2 : ∑ ab ∈ Finset.antidiagonal z, P.coeff ab.1 * Q.coeff ab.2 =
        ∑ p ∈ (Finset.antidiagonal z).map emb,
          (if p.1 + p.2 = (z : ℤ) then P.coeff p.1 * Q.coeff p.2 else 0) := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have heq : (ab.1 : ℤ) + (ab.2 : ℤ) = (z : ℤ) := mod_cast Finset.mem_antidiagonal.mp hab
      change _ = if (ab.1 : ℤ) + (ab.2 : ℤ) = (z : ℤ) then P.coeff ab.1 * Q.coeff ab.2 else 0
      rw [ite_eq_left_iff.mpr fun h ↦ (h heq).elim]
    rw [hs1, hs2]; symm
    refine Finset.sum_subset Finset.subset_union_right fun p hpU hnot ↦ ?_
    rcases Finset.mem_union.mp hpU with hp_supp | hp_map
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_supp
      have hge1 : 0 ≤ p.1 := by
        by_contra hlt; exact (Finsupp.mem_support_iff.mp hp1) (hP _ (not_le.mp hlt))
      have hge2 : 0 ≤ p.2 := by
        by_contra hlt; exact (Finsupp.mem_support_iff.mp hp2) (hQ _ (not_le.mp hlt))
      refine ite_eq_right_iff.mpr fun hsum ↦ (hnot (Finset.mem_map.mpr ?_)).elim
      exact ⟨(p.1.toNat, p.2.toNat), Finset.mem_antidiagonal.mpr (by omega),
        Prod.ext (Int.toNat_of_nonneg hge1) (Int.toNat_of_nonneg hge2)⟩
    · exact absurd hp_map hnot
  · refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have ha0 : 0 ≤ a := by
      by_contra hlt; exact (Finsupp.mem_support_iff.mp ha) (hP _ (not_le.mp hlt))
    have hb0 : 0 ≤ b := by
      by_contra hlt; exact (Finsupp.mem_support_iff.mp hb) (hQ _ (not_le.mp hlt))
    exact ite_eq_right_iff.mpr fun _ ↦ by omega

private lemma toLaurentFirstVar_mul {k : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin (k + 1)) R}
    (hF : HasPolynomialFirstVar F) (hG : HasPolynomialFirstVar G) :
    toLaurentFirstVar (hasPolynomialFirstVar_mul hF hG) =
      toLaurentFirstVar hF * toLaurentFirstVar hG := by
  ext m' z
  rw [coeff_toLaurentFirstVar]
  conv_rhs => rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hneg {H : MvPowerSeries (Fin (k + 1)) R} (hH : HasPolynomialFirstVar H)
      (q : Fin k →₀ ℕ) (w : ℤ) (hw : w < 0) : (coeff q (toLaurentFirstVar hH)).coeff w = 0 := by
    rw [coeff_toLaurentFirstVar, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hw)]
  simp_rw [laurent_nonneg_mul_coeff _ _ (hneg hF _) (hneg hG _)]
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, coeff_toLaurentFirstVar]
    rw [coeff_mul, Finset.sum_sigma']; symm
    refine Finset.sum_bij
      (fun x _ ↦ (Finsupp.cons x.2.1 x.1.1, Finsupp.cons x.2.2 x.1.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨⟨q₁, q₂⟩, a, b⟩ hx
      obtain ⟨hq, hab⟩ := Finset.mem_sigma.mp hx
      rw [Finset.mem_antidiagonal] at hq hab ⊢
      ext i; exact Fin.cases (by simpa using hab) (fun s ↦ by simpa using DFunLike.congr_fun hq s) i
    · rintro ⟨⟨q₁, q₂⟩, a₁, b₁⟩ _ ⟨⟨r₁, r₂⟩, a₂, b₂⟩ _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have ha : a₁ = a₂ := by simpa using DFunLike.congr_fun h1 0
      have hb : b₁ = b₂ := by simpa using DFunLike.congr_fun h2 0
      have hq₁ : q₁ = r₁ := Finsupp.ext fun s ↦ by simpa using DFunLike.congr_fun h1 s.succ
      have hq₂ : q₂ = r₂ := Finsupp.ext fun s ↦ by simpa using DFunLike.congr_fun h2 s.succ
      subst ha hb hq₁ hq₂; rfl
    · rintro ⟨p₁, p₂⟩ hp
      have h0 : p₁ 0 + p₂ 0 = z := by
        simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
      have htail : Finsupp.tail p₁ + Finsupp.tail p₂ = m' := Finsupp.ext fun s ↦ by
        simpa [Finsupp.tail, Fin.tail] using
          DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) s.succ
      exact ⟨⟨(Finsupp.tail p₁, Finsupp.tail p₂), (p₁ 0, p₂ 0)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr htail, Finset.mem_antidiagonal.mpr h0⟩,
        Prod.ext (Finsupp.cons_tail p₁) (Finsupp.cons_tail p₂)⟩
  · simp [hz]

private lemma hasPolynomialFirstVar_one_add_X_zero (R : Type*) [CommRing R] :
    HasPolynomialFirstVar ((1 + X 0 : MvPowerSeries (Fin 3) R)) :=
  (hasPolynomialFirstVar_def _).mpr fun m' ↦
    (Finset.finite_toSet {0, 1}).subset fun d hd ↦ by
      rw [Set.mem_ofPred_eq, map_add, coeff_one, coeff_X] at hd
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      have h0 : Finsupp.cons d m' ≠ 0 := fun h ↦ hnot.1 (by simpa using DFunLike.congr_fun h 0)
      have h1 : Finsupp.cons d m' ≠ Finsupp.single 0 1 :=
        fun h ↦ hnot.2 (by simpa using DFunLike.congr_fun h 0)
      simp [h0, h1] at hd

private lemma toLaurentFirstVar_one_add_X_zero (R : Type*) [CommRing R] :
    toLaurentFirstVar (hasPolynomialFirstVar_one_add_X_zero R) =
      MvPowerSeries.C (1 + LaurentPolynomial.T 1) := by
  ext m' z; rw [coeff_toLaurentFirstVar, coeff_C]
  have hcons0 (d : ℕ) : Finsupp.cons d m' = 0 ↔ d = 0 ∧ m' = 0 :=
    ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0,
      Finsupp.ext fun s ↦ by simpa using DFunLike.congr_fun h s.succ⟩,
      fun ⟨hd, hm⟩ ↦ by subst hd hm; ext i; exact Fin.cases (by simp) (by simp) i⟩
  have hcons1 (d : ℕ) : Finsupp.cons d m' = Finsupp.single 0 1 ↔ d = 1 ∧ m' = 0 :=
    ⟨fun h ↦ ⟨by simpa using DFunLike.congr_fun h 0,
      Finsupp.ext fun s ↦ by simpa using DFunLike.congr_fun h s.succ⟩,
      fun ⟨hd, hm⟩ ↦ by subst hd hm; ext i; exact Fin.cases (by simp) (by simp) i⟩
  by_cases hm' : m' = 0
  · subst hm'
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    by_cases hz : 0 ≤ z
    · lift z to ℕ using hz
      rw [Int.toNat_natCast, ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg z)).elim,
        map_add, coeff_one, coeff_X]
      simp only [hcons0, hcons1, and_true]
      rcases z with _ | _ | r
      · simp
      · simp
      · have h1 : (0 : ℤ) ≠ (r : ℤ) + 1 + 1 := by omega
        have h2 : (r : ℤ) + 1 ≠ 0 := by omega
        simp [h1, h2]
    · simp [hz, show (0 : ℤ) ≠ z by omega, show (1 : ℤ) ≠ z by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hz
    · rw [map_add, coeff_one, coeff_X]; simp [hcons0, hcons1, hm']
    · rfl

/-- Laurent-series ring-automorphism formulation of `ballotFactorGF_mul_flipTX_add` under
`toLaurentFirstVar` and `laurentFlipFirstVar`. -/
theorem toLaurentFirstVar_ballotFactorGF_mul_add (R : Type*) [CommRing R] [Algebra ℚ R] :
    toLaurentFirstVar (hasPolynomialFirstVar_ballotFactorGF R) *
        laurentFlipFirstVar R
          (toLaurentFirstVar (hasPolynomialFirstVar_subst_ballotEulerianGF R)) +
      laurentFlipFirstVar R (toLaurentFirstVar (hasPolynomialFirstVar_ballotFactorGF R)) *
        toLaurentFirstVar (hasPolynomialFirstVar_subst_ballotEulerianGF R) =
    MvPowerSeries.C (1 + LaurentPolynomial.T 1) *
      toLaurentFirstVar (hasPolynomialFirstVar_factorEulerianGF R) := by
  have hB := hasPolynomialFirstVar_ballotFactorGF R
  have hS := hasPolynomialFirstVar_subst_ballotEulerianGF R
  have hflipB : laurentFlipFirstVar R (toLaurentFirstVar hB) =
      toLaurentFirstVar (hasPolynomialFirstVar_flipTX (ballotFactorGF R)) :=
    (toLaurentFirstVar_flipTX (ballotFactorGF_support_le R)).symm
  have hflipS : laurentFlipFirstVar R (toLaurentFirstVar hS) =
      toLaurentFirstVar
        (hasPolynomialFirstVar_flipTX (subst (substTXAddXY R) (ballotEulerianGF R))) :=
    (toLaurentFirstVar_flipTX (subst_ballotEulerianGF_support_le R)).symm
  rw [hflipB, hflipS, ← toLaurentFirstVar_mul, ← toLaurentFirstVar_mul,
    ← toLaurentFirstVar_add, ← toLaurentFirstVar_one_add_X_zero, ← toLaurentFirstVar_mul]
  exact (toLaurentFirstVar_inj _ _).mpr (ballotFactorGF_mul_flipTX_add R)

private lemma coeff_mul_eq_self_of_lt_vanish {R : Type*} [CommRing R]
    {H G : MvPowerSeries (Fin 3) R} {d n j : ℕ}
    (hH_lt : ∀ d' n' j', n' < n → coeff (fin3 d' n' j') H = 0)
    (hG_zero : ∀ d₂ j₂, coeff (fin3 d₂ 0 j₂) G = if d₂ = 0 ∧ j₂ = 0 then 1 else 0) :
    coeff (fin3 d n j) (H * G) = coeff (fin3 d n j) H := by
  rw [coeff_mul, Finset.sum_eq_single (fin3 d n j, 0)]
  · rw [← fin3_zero, hG_zero]; simp
  · rintro ⟨p₁, p₂⟩ hp hne
    have hn_sum := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
    simp only [Finsupp.add_apply, fin3_apply_one] at hn_sum
    rcases eq_or_ne (p₂ 1) 0 with hp₂1 | hp₂1
    · have hp₂_ne : ¬ (p₂ 0 = 0 ∧ p₂ 2 = 0) := fun ⟨h0, h2⟩ ↦ by
        have hp₂0 : p₂ = 0 := by rw [eq_fin3 p₂, h0, hp₂1, h2, fin3_zero]
        have hp₁_eq : p₁ = fin3 d n j := by
          have := Finset.mem_antidiagonal.mp hp; rwa [hp₂0, add_zero] at this
        exact hne (Prod.ext hp₁_eq hp₂0)
      have hp₂_f : p₂ = fin3 (p₂ 0) 0 (p₂ 2) := by conv_lhs => rw [eq_fin3 p₂, hp₂1]
      rw [hp₂_f, hG_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hp₂_ne, mul_zero]
    · rw [eq_fin3 p₁, hH_lt _ _ _ (by omega), zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero _)) hnot

/-- Uniqueness of upper-diagonal solutions ($2 d < n$, i.e. `diagonalUpperOp R F = F`) to the
functional equation of `ballotFactorGF_mul_flipTX_add`. -/
theorem eq_ballotFactorGF_of_mul_flipTX_add {R : Type*} [CommRing R] [Algebra ℚ R]
    {F : MvPowerSeries (Fin 3) R} (hF : diagonalUpperOp R F = F)
    (heq : F * flipTX (subst (substTXAddXY R) (ballotEulerianGF R)) +
      flipTX F * subst (substTXAddXY R) (ballotEulerianGF R) =
      (1 + X 0) * factorEulerianGF R) :
    F = ballotFactorGF R := by
  set G₁ : MvPowerSeries (Fin 3) R := flipTX (subst (substTXAddXY R) (ballotEulerianGF R))
  set G₂ : MvPowerSeries (Fin 3) R := subst (substTXAddXY R) (ballotEulerianGF R)
  set Δ : MvPowerSeries (Fin 3) R := F - ballotFactorGF R
  have hΔ_diag (m : Fin 3 →₀ ℕ) (hm : ¬ (2 * m 0 < m 1)) : coeff m Δ = 0 := by
    have h1 := congr_arg (coeff m) hF
    have h2 := congr_arg (coeff m) (diagonalUpperOp_ballotFactorGF R)
    rw [coeff_diagonalUpperOp, ite_eq_right_iff.mpr fun h ↦ absurd h hm] at h1 h2
    simp [Δ, ← h1, ← h2]
  have hflip_sub : flipTX Δ = flipTX F - flipTX (ballotFactorGF R) := by
    ext (m : Fin 3 →₀ ℕ); rw [map_sub, coeff_flipTX, coeff_flipTX, coeff_flipTX]
    split_ifs <;> simp [Δ]
  have hΔ_eq : Δ * G₁ + flipTX Δ * G₂ = 0 := by
    rw [hflip_sub]; linear_combination heq - ballotFactorGF_mul_flipTX_add R
  have hG₂_zero (d j : ℕ) : coeff (fin3 d 0 j) G₂ = if d = 0 ∧ j = 0 then 1 else 0 := by
    rw [coeff_subst_substTXAddXY, coeff_ballotEulerianGF]
    rcases eq_or_ne j 0 with rfl | hj0
    · rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · simp [hd0, ballotEulerian_zero_of_ne_zero (Int.natCast_ne_zero.mpr hd0)]
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0), Nat.cast_zero, zero_mul]; simp [hj0]
  have hG₁_zero (d j : ℕ) : coeff (fin3 d 0 j) G₁ = if d = 0 ∧ j = 0 then 1 else 0 := by
    rw [coeff_flipTX_fin3]
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa using hG₂_zero 0 j
    · simp [hd0]
  have hvanish : ∀ n d j : ℕ, coeff (fin3 d n j) Δ = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d j
      by_cases hlt : 2 * d < n
      · have hc := congr_arg (coeff (fin3 d n j)) hΔ_eq
        have hflip_lt (d' n' j' : ℕ) (hn' : n' < n) : coeff (fin3 d' n' j') (flipTX Δ) = 0 := by
          rw [coeff_flipTX_fin3]
          split_ifs with hle
          · exact ih n' hn' _ _
          · rfl
        rw [map_add, coeff_zero,
          coeff_mul_eq_self_of_lt_vanish (fun d' n' j' hn' ↦ ih n' hn' d' j') hG₁_zero,
          coeff_mul_eq_self_of_lt_vanish hflip_lt hG₂_zero,
          coeff_flipTX_fin3, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
          hΔ_diag (fin3 (n - d) n j) (by simp; omega), add_zero] at hc
        exact hc
      · exact hΔ_diag _ (by simpa using hlt)
  ext m
  have hm := hvanish (m 1) (m 0) (m 2)
  rw [← eq_fin3 m, map_sub] at hm
  exact sub_eq_zero.mp hm

end GeneratingFunctionBtxy

end Papers.arxiv_2102_08508

end
